# 指定长度的顶点不交彩虹奇圈

本项目用 Lean 4 证明论文 *Vertex-disjoint rainbow odd cycles of prescribed lengths* 的定理 1.1。两个精确阈值的联合陈述见 [ExactThresholds.lean](PrescribedRainbowCycles/ExactThresholds.lean) 中的 `PrescribedRainbowCycles.Extremal.exact_thresholds`。[论文 PDF](paper/manuscript.pdf) 和 [LaTeX 源码](paper/manuscript.tex) 与本次发布一同提供。论文版本和符号对应见[定理对应说明](THEOREM_ALIGNMENT.md)。

对固定非空奇数长度列表（k≥1、各长度≥3），充分大的 n 满足 f(n)=⌈(n+k)/2⌉、g(n)=⌊n/2⌋+k。图为任意边着色的有限简单图；f 要求各圈分别 rainbow 且顶点不交，g 还要求全部圈的边并集 rainbow。阈值是最小整数强迫阈值。

主定理位于 `PrescribedRainbowCycles/ExactThresholds.lean`。`Challenge.lean` 的八个声明占位符仅描述比较目标，不能当作证明；`Solution.lean` 和实际证明模块无未完成证明。原五个 goals、sharpness 和整数最小性均保留。

安装固定的 Lean 4.36.0 后，在本目录运行：

```sh
python3 scripts/check-sources.py
python3 scripts/fetch-mathlib-cache.py
python3 scripts/check-locked-dependencies.py
lake build
python3 verify.py
```

数学结果作者依论文顺序为 Shuyan Chen、Luyi Li。Shuyan Chen 负责 Lean 4 形式化及维护，Codex 辅助证明开发、调试和自动验证。17 个数学模块包括对应 11 月 30 日修订稿的 `ManuscriptRefinements`。项目代码采用 Apache-2.0，论文版权见[单独声明](paper/COPYRIGHT.md)。见[引用信息](CITATION.cff)和[署名说明](ATTRIBUTION.md)。

Linux 上的 Comparator 和独立内核复核命令见[英文说明](README.md)。本地构建与公理审计的范围见[验证摘要](VERIFICATION_SUMMARY.md)。
