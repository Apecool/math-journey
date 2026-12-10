/- T0.5 基线样例 · AI 工作流闭环
- 起草：Hermes Agent（GLM），2026-12-10，prompt 记录见 notes/ai-log.md
- 裁判：Lean 4.36.0 内核 —— 本文件 `lean` 编译零输出即 kernel-checked
- 命题与 T1.1 DoD 同款（∀ n, n + 0 = n 的归纳证明），作为工作流验证用
-/

/-- `n + 0 = n`，对 `n` 归纳。基线：AI 起草、内核验证（T0.5）。 -/
theorem add_zero (n : Nat) : n + 0 = n := by
  induction n with
  | zero => rfl
  | succ k ih => rfl

-- 内核复核：`n + 0` 定义上就归约到 `n`，rfl 直接闭合
example (n : Nat) : n + 0 = n := rfl
