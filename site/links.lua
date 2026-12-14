-- Pandoc filter used by .github/workflows/pages.yml.
-- The README links to files and folders of the repository with relative
-- paths, which work on GitHub but not on GitHub Pages (folders are not
-- listed, and Markdown files are not rendered). This filter rewrites them
-- to absolute GitHub URLs, so README.md itself can keep relative links.

local repo = os.getenv("GITHUB_REPOSITORY") or "tabareau/Rocq4All"
local base = "https://github.com/" .. repo

local function is_dir(path)
  local ok = pcall(pandoc.system.list_directory, path)
  return ok
end

function Link(el)
  local target = el.target
  if target:match("^%a[%w+.-]*:") or target:match("^#") or target == "" then
    return nil -- absolute URL, mailto:, or in-page anchor
  end
  local path, anchor = target:match("^([^#]*)(#?.*)$")
  path = path:gsub("^%./", ""):gsub("/$", "")
  local kind = is_dir(path) and "tree" or "blob"
  el.target = base .. "/" .. kind .. "/HEAD/" .. path .. anchor
  return el
end
