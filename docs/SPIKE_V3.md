# M0 Spike V3: Lean 4.36.0

## Среда

- Toolchain: Lean `4.36.0`, Lake `5.0.0-src+611c117`.
- Проверено по источникам toolchain и на fixture `tests/fixtures/m0_have_exact/`.
- Команда проверки: `lake env lean Spike.lean`.

## Результаты

| Утверждение | Результат | Реализация |
|---|---|---|
| TacticInfo откатанных веток | Иначе: откатанная ветка не обязана иметь отдельный узел; fixture сохраняет только выбранный путь elaboration | `live` + сырые узлы сохраняются, но отсутствие root-assignment помечается `unknown/false` |
| MetavarKind natural/synthetic/syntheticOpaque | Подтверждено API `Lean.MVarId`/`MetavarContext`; реализуется через декларацию mvar и API kind | Для `syntheticOpaque` пишется hole вместо рекурсивной подстановки |
| TermInfo для идентификаторов | Подтверждено для идентификаторов и dot-нотации в term nodes | Вводится `ident_ref` с const/fvar resolution |
| Родитель tactic/корневой блок | Частично подтверждено через `ctx.parentDecl?`; прямой родитель tactic требует явного preorder-стека | Реализован preorder `node_id`, родительские поля и declaration context |
| Sorry и нестандартные аксиомы | Подтверждено имена `sorryAx`, `Lean.ofReduceBool` и `Lean.trustCompiler`; warning текст Lean содержит `declaration uses 'sorry'` | Транзитивное поле и witness считаются из type/value/const refs |
| Служебные имена | Подтверждено APIs `Name.isInternal`, `Lean.isAuxRecursor`, `Lean.Meta.isMatcherCore`, `Lean.Meta.isEqnReservedNameSuffix` | Для aux declarations добавляются `aux_parent`/`aux_kind`; графовые правила дополнительно используют общие суффиксы |
| Генератор имён mvar при откате | Иначе: в наличии данные восстановить историю фронтенда нельзя по одному mvar id | Совпадения проверяются только после нормализации к root mctx |
| ContextInfo.mctx/parentDecl | Подтверждено; statement binders term-mode остаются отдельными от tactic fvar | Для tactic block дополняются `root_tactic_id` и declaration context |
| Meta.isProp и ppExpr в ctx.runMetaM | Подтверждено в core; при сбое pretty-printer возможен IO/term exception | Используется `try/catch`, запись `error` не роняет модуль |
| Исполняемый Extractor/Lake | Подтверждено сочетание `lake env lean --run`; отдельный executable Lake-package остаётся отдельной возможностью сборки | Python фиксирует toolchain и совместимость через Lean `Lean.versionString` |

## Ограничения

- В этой реализации узлы отката могут отсутствовать в `TacticInfo`; недостижимые ветки не могут быть восстановлены из Environment.
- Точный `source_text` берётся из синтаксиса и исходного диапазона; для synthetic syntax используется pretty-print родителя.
- Транзитивные аксиомы дополнительно считаются на стороне Python по declarations/const_refs, чтобы сохранялась совместимость с разными утилитами Lean.
