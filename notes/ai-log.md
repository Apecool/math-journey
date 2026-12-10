# AI 工程日志

> 每周一段：AI 哪里帮了 / 坑了。格式：日期 · 场景 · 结果 · 坑/经验。

## 2026-12-10 · T0.5 基线：AI 起草 → 内核验证（第一条闭环记录）

- **场景**：验证"AI 起草 Lean、内核当裁判"的工作流。命题取 T1.1 DoD 同款 `n + 0 = n`（归纳证明 + rfl 复核两条路径）。
- **prompt 基线**（原文记录，供阶段三对比）：
  > "写 Lean 4 代码：定理 `add_zero (n : Nat) : n + 0 = n`，用 `induction n` 显式归纳结构（zero / succ 两分支），并在同一文件里加一个 `rfl` 直接闭合的 `example` 复核同一命题。文件头注释写明起草者与验证方式。目标 Lean 4.36.0，裸 lean（无 Mathlib import）。"
- **结果**：`lean formal/first-ai-loop.lean` 一次通过，零输出，exit 0 → kernel-checked。
- **坑/经验**：
  1. 命令行喂给 `lean --stdin` 的内容里，`#check Nat.add_comm` 正常，但 `example : Nat.add_comm := rfl` 会报 type expected——`Nat.add_comm` 是 ∀ 量化的命题，不能裸当类型用。写 DoD 验证命令时用 `#check` 形式最稳。
  2. 裸 `lean file.lean` 编译零输出 = 成功，这个"没消息就是好消息"的心智和编译器错误完全相反，第一次用容易以为没跑。
  3. AI 起草这类基础引理一次过；真正的考验在阶段三的多引理依赖结构。基线先立此存照。
