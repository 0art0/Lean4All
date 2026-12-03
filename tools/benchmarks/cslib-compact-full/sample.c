#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <stdint.h>
#include <stdlib.h>
#include <sys/time.h>
#include <time.h>
#include <ucontext.h>
#include <unistd.h>

static int output = -1;

static void sample(int sig, siginfo_t *info, void *ctx) {
    (void)sig;
    (void)info;
    int saved_errno = errno;
    const ucontext_t *machine = ctx;
    uintptr_t pc = machine->uc_mcontext.gregs[REG_RIP];
    struct timespec time;
    if (clock_gettime(CLOCK_REALTIME, &time) == 0) {
        uint64_t event[] = { (uint64_t)time.tv_sec * 1000000000 + (uint64_t)time.tv_nsec, pc };
        ssize_t unused = write(output, event, sizeof(event));
        (void)unused;
    }
    errno = saved_errno;
}

__attribute__((constructor))
static void start(void) {
    const char *path = getenv("SAMPLE_IP_FILE");
    const char *map_path = getenv("SAMPLE_MAP_FILE");
    if (path == NULL || map_path == NULL) return;
    output = open(path, O_WRONLY | O_CREAT | O_TRUNC | O_CLOEXEC, 0600);
    int maps = open("/proc/self/maps", O_RDONLY | O_CLOEXEC);
    int map_output = open(map_path, O_WRONLY | O_CREAT | O_TRUNC | O_CLOEXEC, 0600);
    if (output < 0 || maps < 0 || map_output < 0) _exit(125);
    char buffer[4096];
    ssize_t count;
    while ((count = read(maps, buffer, sizeof(buffer))) > 0) {
        if (write(map_output, buffer, count) != count) _exit(125);
    }
    close(maps);
    close(map_output);
    struct sigaction action = {0};
    action.sa_sigaction = sample;
    action.sa_flags = SA_SIGINFO | SA_RESTART;
    sigemptyset(&action.sa_mask);
    if (sigaction(SIGPROF, &action, NULL) < 0) _exit(125);
    const struct itimerval timer = { {0, 10000}, {0, 10000} };
    if (setitimer(ITIMER_PROF, &timer, NULL) < 0) _exit(125);
}
