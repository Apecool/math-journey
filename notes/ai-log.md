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

## 2026-12-23 · 双风格训练：term 与 tactic 是同一个证明

- **场景**：ch3 全部命题逻辑习题（∧/∨ 交换、矛盾律、蕴含柯里化）+ ch2 等式练习，每题双风格各写一遍（λ + 匿名构造子 vs intro/apply/exact），并回答 intro/apply/exact/rfl 的语义问题。
- **结果**：4 题 × 2 风格 + 等式三条路线全部一次过内核；`#print` 实证 tactic 块 elaborate 出的证明项与手写 λ 版逐字相同（`fun p q h => ⟨h.right, h.left⟩`）——tactic 不是另一套逻辑，是搭 λ 项的界面。产出：tpil_ch2_ch3_proofs.lean（归 formal/）。
- **坑/经验**：
  1. **教材注释也会错**：练习注释写"允许用 rfl 或 omega"，4.36 实测两条路都失败——rfl 卡在变量上，omega 把 `double n` 当不透明原子并直接给出反例。内核是唯一裁判；教材注释、网上教程、AI 先验都只是参考，冲突时以编译结果为准。
  2. **rfl 的方向性是版本相关事实**：现行 core 的 `Nat.add`/`Nat.mul` 对第二个参数递归，故 `n + 0 = n` 能 rfl、`0 + n = n` 不能；旧教程说法正好相反（老版本对第一参递归）。记录这类事实必须绑版本号，Anki 卡面同理。一手裁决工具：`#print Nat.add`。
  3. **omega 不展开 def**：`simp only [double]` 先让算术可见、再交 omega，是标准搭配；直接 omega 会输。
  4. AI 的价值在"用实验代替记忆"（#print、双版本 A/B 编译）；AI 的坑在先验会自然写出看起来显然的 `by rfl`——没有内核把关就会带病入库。AI 起草 + 内核验证的分工在这类"记忆与事实脱节"的题目上收益最大。

## 2026-12-24 · 对应表沉淀 + 4.33→4.36 版本审计 + Anki 化

- **场景**：把 ch1–3 压缩成 Curry–Howard 对应表（md 表格 + 可执行 .lean，`#print` 作证据）；审计 4.34/4.35/4.36 三份 release notes 并把全部测试在 4.36 重跑；产出 58 张 Anki 卡。
- **结果**：ch1–3 范围内核行为 4.33→4.36 **零漂移**（rfl 方向表、omega 行为、`#print` 输出逐字节一致），教材可放心用 4.36 读。对初学者有实际感知的新东西只有三条：`constructor` 多匹配警告 + `constructor!`（4.35）；`recall` 进 core（4.35，重述定理并核对类型）；`grind` 持续增强（一行自动归纳过 `0 + n = n`——rfl 原则上做不到的事）。产出：curry_howard.md/.lean、tpil_ch1-3_pitfalls.md、math-vocab.txt。
- **坑/经验**：
  1. **`#print` 是"证据文化"的入口**：连接词哪些是 def（`Not`）哪些是 inductive/structure（`And`/`Or`/`True`/`False`/`Iff`）、`Iff` 的消去投影就叫 `mp`/`mpr`——一个类型的全部推理规则写在构造子列表里。读教材时随手 `#print`，比背教程二手结论可靠。
  2. **Anki 选卡标准**：只收跨版本稳定的内核事实；版本相关条目卡面必须带版本注记。分工：Anki 记陈述，`recall` 做核对层，内核当最终裁判。
  3. AI 帮了什么：把三份 release notes 筛成影响 ch1–3 的 5 条（人读容易陷进 grind/bv_decide 的细节泥潭）；AI 的坑：release notes 里涉及 defeq/内核的条目"读起来没影响"不等于没影响，必须实测确认，不能凭描述推断。

## 2026-12-24（续） · Stillwell × TPiL 交叉点：√2 无理性形式化（第一个桥梁项目）

- **场景**：ch1–3 + Stillwell ch1–2 读完，决定这个阶段值得留什么产出。结论：两本书的唯一可形式化交点是 √2 不可公度（Stillwell ch1 的希腊递降论证），于是起草桥梁项目——骨架练习版 + 参考答案双件，顺带验证"AI 起草 → 内核验证"流程在真定理（非课堂练习）上的表现。
- **结果**：参考答案在裸 core 4.36 下 kernel-checked（零输出 exit 0，~75 行）；骨架版（陈述+提示+sorry）编译通过，留作自做练习。产出：sqrt2_reference.lean / sqrt2_skeleton.lean（归 formal/）。
- **坑/经验**：
  1. **"懂了就行"是工程判断，不是偷懒**：Stillwell ch2（希腊几何、三大作图）在当前工具箱下完全不可形式化——需要域论/欧氏几何库，强行产出只会得到一堆 sorry。判据：可验证、可复用、逼你跨平台期，三条全无的阅读只配台账一行。
  2. **AI 首版草稿 7 处报错，全部是有信息量的坑**：by_contra 是 Mathlib tactic 裸 core 没有；simp 做完交换半环正规化会停在"差一步线性重排"（simp→omega 接力是裸 core 处理多项式恒等式的标准姿势）；最值钱的一条——**omega 的原子化对括号敏感**，2*N*N 是 (2*N)*N（整个当不透明原子），2*(N*N) 才拆成常数×原子，同样的数学等式写法不同成败不同。这三条教材都不讲，只能跟内核对撞才知道。
  3. 沙盒 shell 中途故障，工作流自动降级为"起草-本地验证"分工——起草期间内核验证缺位，恢复后一次补验。基线（T0.5）设计的意义在这里显形：验证责任永远在内核，AI 只负责可被推翻的草稿。
