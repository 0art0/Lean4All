# Configuration files can put several load-path bindings on one line.
/^-[RQ] / {
  for (i = 1; i <= NF; i += 3) {
    binding = $i " " $(i + 1) " " $(i + 2)
    if (!seen[binding]++) print binding
  }
  next
}
{ print }
