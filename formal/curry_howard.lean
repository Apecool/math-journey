/-
  Curry–Howard 对应表 · 可执行版
  ─────────────────────────────────────────────────────────────
  与 curry_howard.md 中的表格逐行对应（注释里的 [行 n]）。
  教材：Theorem Proving in Lean 4, ch1–3
        https://lean-lang.org/theorem_proving_in_lean4/
  验证：Lean 4.33.0（与教材一致），仅 core，无需 Mathlib。
  运行：lean curry_howard.lean   （预期：无 error，仅有 #print 信息）
-/

variable (p q r : Prop)

-- ═════════ [行 1] 蕴含 p → q ↔ 函数类型 ═════════════════════

-- 引入规则（→I）＝ λ 抽象
example : p → p := fun h => h
example : p → q → p := fun hp _ => hp

-- 消去规则（→E，分离规则 modus ponens）＝ 函数应用
example (h : p → q) (hp : p) : q := h hp

-- tactic 镜像：intro 记下 "fun h =>"，exact 把项填进洞——搭的是同一个 λ 项
example : p → p := by
  intro h
  exact h

-- ═════════ [行 2] 合取 p ∧ q ↔ 积类型 And ═══════════════════
#print And     -- structure And：字段 left / right

example (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩     -- 引入＝配对（⟨_, _⟩ ≡ And.intro）
example (h : p ∧ q) : p := h.left                 -- 消去＝投影
example (h : p ∧ q) : q := h.right

-- ═════════ [行 3] 析取 p ∨ q ↔ 和类型 Or ════════════════════
#print Or      -- inductive Or：构造子 inl / inr

example (hp : p) : p ∨ q := Or.inl hp             -- 引入＝注入（选左边）
example (hq : q) : p ∨ q := Or.inr hq             -- 引入＝注入（选右边）
example (h : p ∨ q) (k : p → r) (l : q → r) : r :=
  Or.elim h k l                                   -- 消去＝分情况讨论

-- ═════════ [行 4] 否定 ¬p ↔ Not p := p → False（定义！）══════
#print Not     -- def Not (a : Prop) : Prop := a → False

example (hpq : p → q) (hnq : ¬q) : ¬p :=          -- 引入＝造"喂 p 就爆炸"的函数
  fun hp => hnq (hpq hp)
example (hnp : ¬p) (hp : p) : False := hnp hp     -- 消去＝应用，撞出 False

-- ═════════ [行 5] 恒真 ⊤ ↔ True：恰一个构造子 ════════════════
#print True    -- inductive True：唯一构造子 intro

example : True := True.intro
-- 消去：无。True 不携带信息，对它无事可做（没有 h.xxx 可取）。

-- ═════════ [行 6] 恒假 ⊥ ↔ False：零构造子 ═══════════════════
#print False   -- inductive False：没有任何构造子

-- 引入：不可能——"假"的含义就是该类型不可居留
-- 消去：爆炸原理 ex falso quodlibet——荒谬可推出一切
example (h : False) : r := False.elim h
example (h : False) : q ∧ ¬q := False.elim h

-- ═════════ [行 7] 等价 p ↔ q ↔ Iff：一对蕴含的记录 ═══════════
#print Iff     -- structure Iff：字段 mp / mpr（一对蕴含）

example (f : p → q) (g : q → p) : p ↔ q := ⟨f, g⟩ -- 引入＝一对函数
example (h : p ↔ q) (hp : p) : q := h.mp hp       -- 消去＝正向取用
example (h : p ↔ q) (hq : q) : p := h.mpr hq      -- 消去＝反向取用

-- ═════════ [行 0/8] 命题=类型、证明=项；可证=可居留 ═══════════
-- "证明检查"就是"类型检查"：下例被接受 ⟺ 右侧项的类型与左侧命题定义相等
example : ¬(p ∧ ¬p) := fun h => h.right h.left
-- 读法：h.left : p 喂给 h.right : ¬p，撞出 False。证明就是这段小程序。

-- ═════════ [行 9–11] ch4 预告（表格中已标注）═════════════════
-- ∀ ↔ 依值函数 Π：引入＝fun，消去＝应用
example : ∀ (n : Nat), n + 0 = n := fun _ => rfl

-- ∃ ↔ 依值对 Σ：引入＝见证人＋其证明
example : ∃ n : Nat, n > 0 := ⟨1, by decide⟩

-- 相等 a = b ↔ Eq：引入规则只有自反 rfl；消去＝沿等式运输（替换规则）
example {α : Type} {a b : α} (P : α → Prop) (h : a = b) (hpa : P a) : P b :=
  Eq.subst h hpa
example : 1 + 1 = 2 := rfl
