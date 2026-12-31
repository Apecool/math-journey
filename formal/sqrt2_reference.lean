/-
  √2 的不可公度性 —— Stillwell《Mathematics and Its History》ch1 × TPiL4 的桥梁项目
  ─────────────────────────────────────────────────────────────────────
  出处：Stillwell, Mathematics and Its History, ch1（毕达哥拉斯定理章：
        正方形边与对角线不可公度——"√2 是无理数"的希腊原型，数与形
        第一次分裂的历史现场）。证明结构 = 希腊人的无限递降（descent）。
  起草：AI（z.ai，2026-12-24）。
  验证：Lean 4.36.0（沙盒 tools/lean-4.36.0），裸 core，无 Mathlib，
        lean sqrt2_reference.lean 零输出 exit 0 → kernel-checked。
        首版 7 处报错的修复记录见文末"调试笔记"——三个坑（by_contra
        不在裸 core、simp 的线性收尾、omega 原子化对括号敏感）都是
        教材不会讲、只能跟内核对撞才知道的事。
  方法上需要：TPiL4 ch4（∃/∀/Eq）+ ch5（induction/obtain）+ ch8（Nat 归纳）。
  路线：奇偶二分（omega）→ 奇数平方展开（非线性墙①）→
        平方偶⟹底偶（墙②）→ 强归纳上的无限递降（墙③）。
        线性算术全部交给 omega；凡两变量相乘处 omega 必停——
        那三处就是必须手写的部分。
-/

-- ── 墙 0：奇偶二分。mod 2 的二分法本身是线性事实，omega 直出 ──
theorem parity (m : Nat) : m % 2 = 0 ∨ m % 2 = 1 := by omega

-- ── 墙 ①：奇数的平方 ≡ 1 (mod 2)。纯恒等式，但含 k*k，omega 无能为力。
-- 展开 (2k+1)² = 4k²+4k+1 = 2(2(k²+k))+1，把非线性项收进原子 k*k。
-- simp 的交换半环正规化把两边排成同形，但线性尾巴它不合并——omega 补刀 ──
theorem odd_mul_odd (k : Nat) : (2*k+1)*(2*k+1) = 2*(2*(k*k+k))+1 := by
  simp [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  omega

-- ── 墙 ②：m*m 偶 ⟹ m 偶。√2 证明的心脏。
-- 奇分支里把 m 装配成 2k+1（omega 从 m%2=1 给出 m = 2*(m/2)+1），
-- subst 消掉 m，rw 墙①的展开，剩下的 mod 算术又变回线性，omega 收 ──
theorem even_of_sq_even {m : Nat} (h : m*m % 2 = 0) : m % 2 = 0 := by
  rcases parity m with h0 | h1
  · exact h0
  · obtain ⟨k, hk⟩ : ∃ k, m = 2*k+1 := ⟨m / 2, by omega⟩
    subst hk
    rw [odd_mul_odd k] at h
    omega

-- ── 墙 ③：主定理。无限递降：任何解 (M,N) 都能缩出一个更小的解，
-- 强归纳下无处可退。对 N 强归纳（把 ∀ M 放进 motive 以便递降时换角色）──
theorem sqrt2_irrational : ¬ ∃ m n : Nat, n ≠ 0 ∧ m*m = 2*n*n := by
  intro ⟨M, N, hN, hsq⟩
  -- 关键一步：omega 的原子化对括号敏感——(2*N)*N 和 2*(N*N) 是两个
  -- 不同的原子，不先正规化，下游所有线性推理都接不上。表面写法
  -- 2*N*N 是 (2*N)*N；rw 一步把它变成 2*(N*N)。
  rw [Nat.mul_assoc] at hsq
  have gen : ∀ N₀ : Nat, ∀ M₀ : Nat, N₀ ≠ 0 → M₀*M₀ = 2*(N₀*N₀) → False := by
    intro N₀
    induction N₀ using Nat.strongRecOn with
    | ind N₀ IH =>
      intro M₀ hN₀ hsq₀
      -- ① M₀ 偶：hsq₀ 对原子 A=M₀² 而言是线性等式 A = 2B
      have hM0 : M₀ % 2 = 0 := even_of_sq_even (by omega)
      obtain ⟨k, hk⟩ : ∃ k, M₀ = 2*k := ⟨M₀ / 2, by omega⟩
      subst hk
      -- ② (2k)² = 4k²：非线性，用墙①同款 simp 收进原子 k*k
      have e1 : (2*k)*(2*k) = 2*(2*(k*k)) := by
        simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      rw [e1] at hsq₀
      -- 4A = 2B 是【方程】：等式两边可除 2（线性！），得 N₀² = 2k²
      have hNN : N₀*N₀ = 2*(k*k) := by omega
      -- ③ k < N₀：否则 N₀² ≤ k²（Nat.mul_le_mul——乘法单调性必须
      --    手写，omega 不做）⟹ 4k² = 2N₀² ≥ 4N₀² ⟹ N₀² = 0 ⟹ N₀ = 0
      --    注意：by_contra 不在裸 core，用 Nat.lt_or_ge 分情况 + exfalso
      have hklt : k < N₀ := by
        rcases Nat.lt_or_ge k N₀ with h | hge
        · exact h
        · exfalso
          have hkk : N₀*N₀ ≤ k*k := Nat.mul_le_mul hge hge
          have hB : N₀*N₀ = 0 := by omega
          rcases Nat.mul_eq_zero.mp hB with h' | h'
          · exact hN₀ h'
          · exact hN₀ h'
      -- ④ k ≠ 0：否则 N₀² = 2·0 = 0，同上矛盾
      have hk0 : k ≠ 0 := by
        intro h
        rw [h] at hNN
        have hB : N₀*N₀ = 0 := by omega
        rcases Nat.mul_eq_zero.mp hB with h' | h'
        · exact hN₀ h'
        · exact hN₀ h'
      -- ⑤ 递降完成：新解 (M', N') = (N₀, k) 更小，喂给归纳假设
      exact IH k hklt N₀ hk0 hNN
  exact gen N M hN hsq

/-
  调试笔记（首版 7 处报错的根因，供复盘中学习）：
  1. `by_contra` 是 Mathlib tactic，裸 core 没有。分情况用
     `Nat.lt_or_ge` + `exfalso` 替代。判断一个 tactic 在不在裸 core，
     只能拿内核试——这正是"内核当裁判"的含义。
  2. simp 用 AC+分配律正规化乘法后，会停在"差一步线性重排"的地方
     （k*2 + (k*2+1) = k*4+1 这种尾巴不合并）；omega 正好补这一步。
     simp→omega 是裸 core 下处理多项式恒等式的标准接力。
  3. omega 的原子化对括号敏感：2*N*N 解析成 (2*N)*N，omega 把整个
     乘积当一个不透明原子；2*(N*N) 才会被拆成常数×原子。表面同一条
     数学等式，写法不同，omega 的成败就不同。动手前先
     rw [Nat.mul_assoc] 正规化，是和 omega 配作的必要仪式。
-/
