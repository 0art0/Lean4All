-- Pandoc filter used by .github/workflows/pages.yml.
-- Turns the README's title and first paragraph into the page's hero:
-- the first level-1 heading becomes the `title` metadata and the paragraph
-- right after it becomes `lead`. Both are removed from the body, so the
-- table of contents starts at the README's sections.

function Pandoc(doc)
  local blocks = doc.blocks
  for i, block in ipairs(blocks) do
    if block.t == "Header" and block.level == 1 then
      doc.meta.title = pandoc.MetaInlines(block.content)
      local after = {}
      local j = i + 1
      if blocks[j] and blocks[j].t == "Para" then
        doc.meta.lead = pandoc.MetaInlines(blocks[j].content)
        j = j + 1
      end
      for k = 1, i - 1 do table.insert(after, blocks[k]) end
      for k = j, #blocks do table.insert(after, blocks[k]) end
      doc.blocks = after
      return doc
    end
  end
  return doc
end
