# Curry–Howard 对应表（Theorem Proving in Lean 4, ch1–3）

**总纲**：命题 = 类型，证明 = 项（程序）。于是——

- "p 可证" = "类型 p 可居留"（能造出一个 `h : p`）
- "证明检查" = "类型检查"（kernel 只做定义等价判断）
- 每个逻辑连接词 = 一个类型构造子；每条推理规则 = 一种构造/使用项的方式：
  **引入规则 = 怎么造出这个类型的项，消去规则 = 怎么把它用掉**
- 配套代码：[curry_howard.lean](curry_howard.lean)（每行表格都有 `[行 n]` 标注的可编译示例）

## 对应表

| 行 | 逻辑 | 类型 | 引入（造证明） | 消去（用证明） | 一句话直觉 |
|---|---|---|---|---|---|
| 0 | 命题 `p` | 类型（`p : Prop`） | — | — | 证明 `p` ＝ 交出一个类型为 `p` 的项 |
| 0′ | 证明 | 项（程序） | — | — | 证明就是程序，写完交给类型检查器验收 |
| 1 | 蕴含 `p → q` | 函数类型 | λ 抽象 `fun h => e` | 函数应用 `f a` | 把 `p` 的证明加工成 `q` 的证明的机器 |
| 2 | 合取 `p ∧ q` | 积类型 `And`（字段 `left`/`right` 的记录） | 配对 `⟨hp, hq⟩` | 投影 `h.left` / `h.right` | 一手握一个证明 |
| 3 | 析取 `p ∨ q` | 和类型 `Or`（构造子 `inl`/`inr` 的不交并） | 注入 `Or.inl hp` / `Or.inr hq` | 分情况 `Or.elim h f g` | 左兜或右兜；用的时候两条出路都得会走 |
| 4 | 否定 `¬p` | **定义**：`Not p := p → False` | 同 →：造一个"喂 `p` 就爆炸"的函数 | 应用到 `hp : p`，得 `False` | 否定不是原语，是"导向荒谬"的缩写 |
| 5 | 恒真 `⊤` | `True`（恰 1 个构造子） | `True.intro` | **无**（零信息可提取） | 单位类型：有且仅有一种造法 |
| 6 | 恒假 `⊥` | `False`（0 个构造子） | **不可能**（"假"＝不可居留） | `False.elim h : C`（爆炸原理） | 空类型：没有居民；但捡到一个就能变出任何东西 |
| 7 | 等价 `p ↔ q` | `Iff`（一对蕴含组成的记录） | `⟨f, g⟩` | `h.mp` / `h.mpr`（按方向取用） | 两条单行道的打包 |
| — | **以下三行教材 ch4 正式展开，此处按同一精神预告** | | | | |
| 8 | 全称 `∀ x, P x` | 依值函数 Π | `fun x => e` | 应用 `f a` | 对每个 `x` 都要交得出证明 |
| 9 | 存在 `∃ x, P x` | 依值对 Σ（`Exists`） | `⟨w, pf⟩`（见证人＋证明） | 拆包（模式匹配） | 拿出一个具体见证人 |
| 10 | 相等 `a = b` | `Eq`（唯一构造子 `rfl`） | `rfl`（两边定义相等时） | `Eq.subst`（沿等式运输证明） | 引入只有自反；消去即替换规则 |

## 表格之外的三条对位

1. **推理规则 ↔ 构造/使用项**：蕴含引入（→I）＝ λ 抽象（tactic `intro`）；分离规则（→E）＝ 函数应用（tactic `apply` 造子目标、`exact` 交卷）。tactic 不是另一套逻辑，只是往"洞"里搭 λ 项的界面——elaborate 完与 term 风格是**同一个项**（上一文件已用 `#print` 实测：`by intro h; apply And.intro; · exact h.right; · exact h.left` 的证明项就是 `fun p q h => ⟨h.right, h.left⟩`）。
2. **可证 ↔ 可居留**：定理"存在证明"翻译为"类型存在项"。`¬(p ∧ ¬p)` 可证，因为 `fun h => h.right h.left` 居住了 `p ∧ ¬p → False`——证明就是这段两行小程序。
3. **连接词的"信息量" ↔ 类型的"居民形状"**：`True` 恰 1 种居民、`False` 0 种、`p ∧ q` 的居民是二元组、`p ∨ q` 的居民是带标签的并、`p → q` 的居民是函数。逻辑里哪些是"定义"、哪些是"原语"，看 `#print` 一目了然：`Not` 是 `def`（可 δ-展开），`And`/`Or`/`True`/`False`/`Iff` 是 `structure`/`inductive`（由构造子的形状决定推理规则）。

## 附录：core 的真实定义（`#print` 实测输出，Lean 4.33.0）

```text
structure And (a b : Prop) : Prop
fields:
  And.left : a
  And.right : b
constructor:
  And.intro {a b : Prop} (left : a) (right : b) : a ∧ b

inductive Or : Prop → Prop → Prop
constructors:
Or.inl : ∀ {a b : Prop}, a → a ∨ b
Or.inr : ∀ {a b : Prop}, b → a ∨ b

@[implicit_reducible] def Not : Prop → Prop :=
fun a => a → False          -- ← 否定是 def（可 δ-展开），不是原语

inductive True : Prop
constructors:
True.intro : True           -- ← 恰一个构造子：有且仅有一种造法

inductive False : Prop      -- ← 构造子列表为空：没有任何项能居留，
constructors:               --    这正是"假"的类型学含义
（无）

structure Iff (a b : Prop) : Prop
fields:
  Iff.mp : a → b
  Iff.mpr : b → a
constructor:
  Iff.intro {a b : Prop} (mp : a → b) (mpr : b → a) : a ↔ b
```

读法：哪些连接词是"定义"（`Not`）、哪些是"由构造子形状决定规则的原语"（`And`/`Or`/`True`/`False`/`Iff`），`#print` 一目了然。**一个类型的全部推理规则，就写在它的构造子列表里**：构造子给出引入规则，对构造子做模式匹配给出消去规则。
