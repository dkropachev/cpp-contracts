`lifetime-v4.json.gz` contains the complete historical IR from the accepted
lifetime implementation's final static-member regression. It preserves all 17
function rows, one examined profile and five unexamined profiles. This is a
report-reader fixture, not current extraction or proof evidence.

The original JSON SHA256 is
`d3b60ba796a33bc1b2f76ce6e4e48bd3a77b8126df0140fa28a0eaf26a6b6909`.
It was retained as `static/ir.json` by `ad3-static-checks-v1`, whose implementation
was published at 17b143985aeb1e9b55d946d1c44e9f00863d8ac5 and merged in 6385537.
The gzip timestamp is zero. Tests validate the installed v4 dialect and corrupt
copies; reading the fixture never invokes the frontend, checker or backend.
