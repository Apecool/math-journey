# reading 台账

> 约定：这里只放**链接 + 注解**，不放电子书副本。例外只有两种：来源可能消失、或确需离线读——存副本时必须注明下载日期与所绑版本。
> 列格式：来源 | 讲什么 | 版本/日期 | 一句话收获 | 状态（未读 / 在读 / 已读 / 已入卡）
> 读到的值得记的事实直接进 math-vocab.txt，本表只留 "→ 已入卡" 标记，不在两处重复维护。

| # | 来源 | 讲什么 | 版本/日期 | 一句话收获 | 状态 |
|---|------|--------|-----------|------------|------|
| 1 | [TPiL4 目录](https://lean-lang.org/theorem_proving_in_lean4/) | 主教材 | 书面基于 4.33.0；ch1–3 已在 4.36 实测零漂移（2026-12-24 审计） | 活文档，永远读在线版，不存快照 | 在读 |
| 2 | [ch2 Dependent Type Theory](https://lean-lang.org/theorem_proving_in_lean4/dependent_type_theory.html) | 类型、def、求值、隐式参数（§2.9） | 同上 | def 是透明的——δ-展开是 rfl 能过的根源 | 已读 → 已入卡 |
| 3 | [ch3 Propositions and Proofs](https://lean-lang.org/theorem_proving_in_lean4/propositions_and_proofs.html) | 命题=类型、连接词、show…from、经典逻辑 | 同上 | 正文只用 term 风格；intro/apply/exact 的正式出处是 ch5 | 已读 → 已入卡 |
| 4 | [ch4 Quantifiers and Equality](https://lean-lang.org/theorem_proving_in_lean4/quantifiers_and_equality.html) | ∀/∃/Eq/rfl/定义相等的正式讨论 | 同上 | rfl 语义的权威出处（下一站） | 未读 |
| 5 | [ch5 Tactics](https://lean-lang.org/theorem_proving_in_lean4/tactics.html) | tactic 证明（intro/apply/exact） | 同上 | tactic = 往洞里搭 λ 项的界面 | 未读 |
| 6 | [Reference: Recursive Definitions](https://lean-lang.org/doc/reference/latest/Definitions/Recursive-Definitions) | `Nat.add` 等结构递归的官方定义 | latest | "加法对第二个参数递归"的一手出处——rfl 方向性争议的裁决依据 | 已读 → 已入卡 |
| 7 | [Release notes v4.34.0](https://lean-lang.org/doc/reference/latest/releases/v4.34.0/) | 内核修 3 个可靠性问题；grind 上场；`if_pos/if_neg` 改名 `ite_eq_*`（留弃用别名） | 2026 发布 | 对 ch1–3 无感知；改名有弃用别名不破老代码 | 已读（筛过） |
| 8 | [Release notes v4.35.0](https://lean-lang.org/doc/reference/latest/releases/v4.35.0/) | `recall` 进 core；`constructor` 多匹配警告；`Decidable` 改基于 Bool | 2026 发布 | 初学者有感的三条全在这版；`decide` 更快、Bool 等式可 rfl | 已读 → 已入卡 |
| 9 | [Release notes v4.36.0](https://lean-lang.org/doc/reference/latest/releases/v4.36.0/) | 跨模块内核归约增强；Lean Beam（AI agent 的 CLI/MCP） | 2026-11-16 | 多文件项目里 rfl/decide 更顺；本地即 4.36 | 已读（筛过） |
| 10 | Stillwell《Mathematics and Its History》 | 数学史主线：公理化这条线的"为什么"侧 | 记版本+阅读日期（Springer UTM 版权书） | ch1 √2 不可公度 → 已形式化（formal/ 的 sqrt2 两件套）；ch2 希腊几何：现阶段懂了就行（见 ai-log 12-24 判断） | 在读（ch1–2 完） |
| 11 | Kline《古今数学思想》全三册（[微信读书电子版](https://weread.qq.com/book-detail?senderVid=5501621&v=e9832700813ab7e34g017108)，上科版 2013/2014） | 数学史主线旗舰：公理化这条线的完整纵深 | 第一册 340 页/31.5 万字；全套 95.5 万字 | ch1–4 与 Stillwell ch1–2 重叠约八成 → 用 kline_ch1-4_dossier.md 代偿（自带 §5 验伪清单，自查 ~30 分钟）；**真正价值在第三册（19 世纪严格化/公理化运动）→ 路线走到那时亲读，不外包** | 在读 |

## 使用规则（三条）

1. **新条目先记"为什么读"再记链接**——三个月后链接还活着，但你不会记得当初为什么收藏。
2. **读完的产出不入本表**：可验证的进 formal/，可背诵的进 math-vocab.txt，思考进 ai-log.md。本表只是地图，不是仓库。
3. **链接失效时**：靠"一句话收获"列决定是否值得找回（搜标题 / 存档站），找不到就标注 DEAD 并保留收获列。
