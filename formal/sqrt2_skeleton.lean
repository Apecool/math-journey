/-
  √2 的不可公度性 —— 骨架练习版（和 sqrt2_reference.lean 配对）
  ─────────────────────────────────────────────────────────────────
  出处：Stillwell, Mathematics and Its History, ch1（正方形边与对角线
        不可公度——希腊无限递降论证的原型现场）。
  练习目标：把 ch1-3 学的命题逻辑/类型检查，第一次用在一条"真"定理上，
        顺便被迫补齐 ch4（∃/∀/Eq）、ch5（induction/obtain/by_contra）、
        ch8（Nat 的归纳原理）——桥梁项目的意义就在"拉练"二字。

  DoD：lean sqrt2_skeleton.lean 除 sorry 警告外零 error；
       逐墙替换 sorry 后，最终零输出 exit 0。
  用法：注释是提示不是答案；卡住超过一晚，再对照 reference（也先别抄，
       reference 是未复核草稿，以你的本地内核为唯一裁判）。

  依赖结构（自下而上，别跳）：
    parity      ← omega 白送（示范：mod-2 二分本身就是线性事实）
    墙① odd_mul_odd         ← 非线性恒等式：奇数平方展开
    墙② even_of_sq_even     ← 墙①+parity 的组装
    墙③ sqrt2_irrational    ← 墙②+强归纳+无限递降
  整条线只有一个知识点：omega 是线性算术判定程序，凡两个变量相乘
  （k*k、M₀*M₀ 的展开、单调性）它一律停——三堵墙就是它的能力边界图。
-/

-- ── 墙 0（已示范）────────────────────────────────────────────
theorem parity (m : Nat) : m % 2 = 0 ∨ m % 2 = 1 := by omega

-- ── 墙 ①：奇数的平方 ≡ 1 (mod 2) ────────────────────────────
-- 陈述已经把"≡1 (mod 2)"显式展开成等式，你要证的只是恒等式。
-- 提示：
--   · omega 不行：右边有 k*k（变量×变量）
--   · 路线A：simp [Nat.mul_add, Nat.add_mul, Nat.mul_assoc,
--            Nat.mul_comm, Nat.mul_left_comm]（乘法交换半环正规化）
--   · 路线B：by grind（4.36 新自动化，先试无妨）
--   · 路线C（最有收获）：Nat.succ_mul / Nat.mul_succ 手工归纳展开
theorem odd_mul_odd (k : Nat) : (2*k+1)*(2*k+1) = 2*(2*(k*k+k))+1 := by
  sorry

-- ── 墙 ②：m*m 偶 ⟹ m 偶（心脏）─────────────────────────────
-- 提示：
--   · rcases parity m 分两支；m%2=0 直接 exact
--   · m%2=1 分支：obtain ⟨k, hk⟩ : ∃ k, m = 2*k+1 :=
--        ⟨m / 2, by omega⟩   -- omega 从 m%2=1 给出 m = 2*(m/2)+1
--   · subst hk 消掉 m（m 是局部变量，k 是新变量，方向安全）
--   · rw [odd_mul_odd k] at h 之后，mod 算术又变回线性，omega 收尾
theorem even_of_sq_even {m : Nat} (h : m*m % 2 = 0) : m % 2 = 0 := by
  sorry

-- ── 墙 ③：主定理——无限递降 ─────────────────────────────────
-- 陈述：不存在非平凡的自然数解 m² = 2n²（"√2 不能写成两整数之比"）。
-- 骨架（每一步都有 hint）：
--   intro ⟨M, N, hN, hsq⟩
--   have gen : ∀ N₀ : Nat, ∀ M₀ : Nat, N₀ ≠ 0 → M₀*M₀ = 2*N₀*N₀ → False := by
--     intro N₀
--     intro ⟨M, N, hN, hsq⟩
--     rw [Nat.mul_assoc] at hsq   -- ⚠️ 必做：2*N*N 是 (2*N)*N，omega 把
--          它当不透明原子；2*(N*N) 才会拆成常数×原子。括号决定成败
--     have gen : ∀ N₀ : Nat, ∀ M₀ : Nat, N₀ ≠ 0 →
--                 M₀*M₀ = 2*(N₀*N₀) → False := by
--     induction N₀ using Nat.strongRecOn with    -- 强归纳：一切更小处无解
--     | ind N₀ IH =>
--       intro M₀ hN₀ hsq₀
--       ① M₀ 偶：even_of_sq_even（喂它的 hsq₀ 换算 m*m%2=0 由 omega 做）
--       ② obtain ⟨k, hk⟩ : ∃ k, M₀ = 2*k := ⟨M₀/2, by omega⟩；subst
--          hsq₀ 变成 (2k)² = 2N₀² —— 又是非线性，用墙①同款 simp 组
--          收进原子 k*k 后：4A = 2B 是【方程】，omega 能除 2 得 N₀² = 2k²
--       ③ k < N₀：rcases Nat.lt_or_ge k N₀ 分情况（⚠️ by_contra 是
--          Mathlib 的 tactic，裸 core 没有！）；坏分支里 Nat.mul_le_mul
--          给 N₀*N₀ ≤ k*k（乘法单调性必须手写，omega 不做），
--          再 omega + Nat.mul_eq_zero 推出 N₀ = 0 矛盾
--       ④ k ≠ 0：否则 N₀² = 0，同上矛盾
--       ⑤ 递降：新解 (M', N') = (N₀, k) 更小，
--          exact IH k hklt N₀ hk0 hNN —— 归纳假设关门
--   exact gen N M hN hsq
theorem sqrt2_irrational : ¬ ∃ m n : Nat, n ≠ 0 ∧ m*m = 2*n*n := by
  sorry
