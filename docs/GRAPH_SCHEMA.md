# Graph Schema v3

## Migration

Schema v2 remains readable for migration, but newly generated graphs use
`schema_version: 3` and must be validated with the v3 JSON Schemas.

## Changes

- Proof graphs contain claim and inference nodes only; `refs` edges point to
  nodes in the matching Declaration DAG profile.
- Every `refs` edge carries `provenance`: `authored`, `elaborated`, or
  `automation_default`.
- Raw schema v3 uses integer `schema_version` values.
- InfoTree records carry preorder `node_id`, tactic parent ids, source text,
  liveness, and identifier references.
- Declaration records carry auxiliary parent/kind metadata and transitive
  axiom fields.
- Warnings are exported separately and may be linked to a declaration and range.

## v2 compatibility

Validators accept v2 for migration diagnostics. New commands regenerate v3.
When a v2 graph is read, the validator reports the rebuild requirement rather
than silently rewriting graph semantics.
