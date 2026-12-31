/-
  Theorem Proving in Lean 4 · 第 1–3 章练习解答
  https://lean-lang.org/theorem_proving_in_lean4/

  约定：每个定理写两遍——
    · term 风格：λ（fun）+ 匿名构造子 ⟨⟩（第 3 章正文的做法）
    · tactic 风格：只用 intro / apply / exact（第 5 章《Tactics》的做法）

  验证环境：Lean 4.33.0（与本书版本一致），仅 core，无需 Mathlib。
  运行方式：lean tpil_ch2_ch3_proofs.lean
-/

-- ==============================================================
-- §1 逻辑核心（ch3《Propositions and Proofs》）
-- ==============================================================

-- 1.1 合取的交换性 ---------------------------------------------
-- term 风格：λ 引入前提，⟨_, _⟩ 构造结论（⟨a, b⟩ 是 And.intro a b
-- 的匿名构造子写法）
example (p q : Prop) : p ∧ q → q ∧ p :=
  fun h => ⟨h.right, h.left⟩

-- tactic 风格：intro 引入前提；apply And.intro 把目标 q ∧ p
-- 拆成两个子目标 q 与 p，再分别 exact 交卷
example (p q : Prop) : p ∧ q → q ∧ p := by
  intro h
  apply And.intro
  · exact h.right
  · exact h.left

-- 1.2 析取的交换性 ---------------------------------------------
-- term 风格：Or.elim 做分情况讨论，两个 λ 就是两个分支
example (p q : Prop) : p ∨ q → q ∨ p :=
  fun h => Or.elim h (fun hp => Or.inr hp) (fun hq => Or.inl hq)

-- tactic 风格：apply Or.elim h 生成两个"分支目标"；
-- 它们是蕴含式，所以各自再 intro 一次
example (p q : Prop) : p ∨ q → q ∨ p := by
  intro h
  apply Or.elim h
  · intro hp
    exact Or.inr hp
  · intro hq
    exact Or.inl hq

-- 1.3 矛盾律 ---------------------------------------------------
-- ¬A 只是 A → False 的记法（Not 是 def Not A := A → False）
-- term 风格：h.right : ¬p 是一个函数，作用在 h.left : p 上得 False
example (p : Prop) : ¬(p ∧ ¬p) :=
  fun h => h.right h.left
-- （等价写法：fun ⟨hp, hnp⟩ => hnp hp，λ 的参数处用匿名模式匹配）

-- tactic 风格：intro 能穿透 ¬（目标先 δ-展开成 Π 类型）；
-- apply h.right 把目标 False 倒推成子目标 p
example (p : Prop) : ¬(p ∧ ¬p) := by
  intro h
  apply h.right
  exact h.left

-- 1.4 蕴含与合取 -----------------------------------------------
-- term 风格：两层 λ（柯里化）：h 吃 p → q → r，hpq 吃 p ∧ q
example (p q r : Prop) : (p → q → r) → (p ∧ q → r) :=
  fun h hpq => h hpq.left hpq.right

-- tactic 风格：apply h 一次性欠下两个子目标 p、q
example (p q r : Prop) : (p → q → r) → (p ∧ q → r) := by
  intro h hpq
  apply h
  · exact hpq.left
  · exact hpq.right

-- ==============================================================
-- §2 等式与定义（ch2：def 是透明的，可被 δ-展开）
-- ==============================================================

def double (n : Nat) : Nat := 2 * n

-- 2.1 为什么这里【不能】直接 rfl（放出来跑，报错如下）：
-- example (n : Nat) : double n = n + n := by rfl
--   error: Tactic `rfl` failed: The left-hand side
--     double n
--   is not definitionally equal to the right-hand side
--     n + n
-- 也不能直接 omega（omega 不展开 def，把 double n 当不透明原子）：
-- example (n : Nat) : double n = n + n := by omega
--   error: omega could not prove the goal:
--   a possible counterexample may satisfy the constraints
--     2*a - b ≥ 1   -- a := ↑n, b := ↑(double n)
-- 原因见 §3：Nat.mul 对第二个参数递归，2 * n 对变量 n 卡住。

-- 2.2 term 风格：引用库引理 Nat.two_mul : 2 * n = n + n。
-- 类型检查器接受这一行，是因为 double n 可 δ-展开为 2 * n，
-- 引理的结论与目标定义相等（δ 一种规约就够了）。
example (n : Nat) : double n = n + n := Nat.two_mul n

-- 2.3 tactic 风格（omega 路线）：先 simp only [double] 让算术
-- 可见，再交给线性算术判定程序
example (n : Nat) : double n = n + n := by
  simp only [double]
  omega

-- 2.4 tactic 风格（simp 路线）：展开 double 后由 Nat.two_mul 收尾
example (n : Nat) : double n = n + n := by simp [double, Nat.two_mul]

-- ==============================================================
-- §3 实验：rfl 的边界（Lean 4.33.0 实测）
--   背景：core 中 Nat.add / Nat.mul 都对【第二个】参数做结构
--   递归（#print Nat.add 可见 Nat.brecOn 作用在第二个参数上）。
--   所以只有"字面量在递归位置（右边）"时才有定义层面的计算。
-- ==============================================================

-- 3.1 能过：字面量恰好在递归参数的位置上
example (n : Nat) : n + 0 = n := by rfl
example (n : Nat) : n + 2 = Nat.succ (Nat.succ n) := by rfl
example : double 5 = 10 := by rfl            -- 内核对字面量有专用算术

-- 3.2 不能过：递归参数是变量，化简卡住（stuck term）
-- example (n : Nat) : 0 + n = n := by rfl
--   error: Tactic `rfl` failed: The left-hand side
--     0 + n is not definitionally equal to the right-hand side n
example (n : Nat) : 0 + n = n := Nat.zero_add n  -- 引理式修复
-- example (n : Nat) : 2 * n = n + n := by rfl    -- 同理卡在变量 n
--   （n * 2 也只化到 (0 + n) + n，里面的 0 + n 照样卡住）
example (n : Nat) : n * 2 = n + n := by omega    -- 判定程序修复
example (a b : Nat) : a + b = b + a := by omega  -- 只有归纳才能证的等式，rfl 永远失败

-- 3.3 函数相等需要 funext：rfl 化简后仍卡在 x + f x 上
example (f : Nat → Nat) : (fun x => x + f x) = (fun x => f x + x) := by
  funext x
  omega

-- ==============================================================
-- §4 两种风格是同一个证明项：tactic 块最终 elaborate 成 λ 项
-- ==============================================================

theorem tac_and_comm (p q : Prop) : p ∧ q → q ∧ p := by
  intro h
  apply And.intro
  · exact h.right
  · exact h.left

#print tac_and_comm
-- 输出（与 §1.1 的 term 风格完全相同）：
--   theorem tac_and_comm : ∀ (p q : Prop), p ∧ q → q ∧ p :=
--   fun p q h => ⟨h.right, h.left⟩
