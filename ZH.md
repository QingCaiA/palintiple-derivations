# 对称反转倍数的 Hoey 正向与反向派生条件

将对称反转倍数的各位数字按正序或逆序指定为新乘法的进位串，目标乘数就必须等于原数的进制。本文分别给出两种顺序下目标进制的充要条件。目标参数和进位串确定后，目标数的各位唯一。

[Holt 在 2014 年 11 月 30 日公开的初稿第 5 节](https://arxiv.org/pdf/1412.0231v1.pdf#page=12)明确提出了这个问题。[2016 年期刊版第 7 节](https://math.colgate.edu/~integers/q27/q27.pdf#page=15)仍将它列为未解。

## 两种进位顺序的充要条件

设一个 $b$ 进制正整数是其数字反转后所得整数的 $n$ 倍，$1<n<b$，两端数字均非零。把数字从个位往高位写成 $d_0,\ldots,d_k$，把进入第 $i$ 列的进位记作 $c_i$。原数满足 $c_{k-i}=c_i$。

现在寻找另一个满足数字反转乘法的数。它多一位，乘数记为 $N$，进制记为 $B$。要求它的进位 $C_1,\ldots,C_{k+1}$ 刚好依次为原数的各位数字，或恰好按相反次序排列。取 $M=b^2-1$，下表的 $u$ 均为正整数。

| 指定进位，从个位一侧开始 | 存在的充要条件 |
|---|---|
| $d_0,\ldots,d_k$ | $N=b$ 且 $B=nb+Mu$ |
| $d_k,\ldots,d_0$ | $N=b$、$B>b$ 且 $nB=b+Mu$ |

[总定理 `classification`](Palintiples.lean)（[必要性](Palintiples/Hoey.lean) · [充分性](Palintiples/Sufficient.lean)）没有预设 $N=b$。对固定的目标参数与进位串，目标各位唯一。反向情形中，如果 $0\le t<M$ 且 $nt\bmod M=b$，那么最小余数 $B=t$ 可用当且仅当 $n$ 不整除 $b$。见[边界判据](Palintiples/Residue.lean)。

证明的关键是只用目标乘法最外面的两对列。若进位串首尾为不同的 $A,D$，且各向内走一步分别减一，那么消去进制后，$A(N-A)$ 与 $D(N-D)$ 模 $N^2-1$ 同余。两者都小于模数，所以相等，进而 $N=A+D$。在这两类派生中 $A+D=b$。详见[通用边界定理](Palintiples/Boundary.lean)。

## 一并核验的结构结果

* [高阶补零](Palintiples/Padding.lean)要求原数字占据连续的进位块，其他位置全部补零。在这个明确定义下，目标只能多一位或两位，正反两个方向都成立。原文没有穷举所有可能的高阶定义。
* [循环置换派生](Palintiples/Cyclic.lean)允许把任意非全零的数字串作为下一轮的进位，并无限继续。对指定的单步循环移位，证明给出了所有可行进制、最小进制和唯一数字。这个推广对应 2023 和 2025 年的两个较新问题。
* [局部对称](Palintiples/Sharp.lean)给出未能延伸为全局对称时的指数型障碍，并证明仅前四对匹配而整体不对称的最小乘数为 163。
* [置换下的进位分类](Palintiples/Spectrum.lean)对交换两端、作用两次回到原位的置换，给出全部可能进位的整除判据及同时实现它们的构造。具体范围和量词见[逐项说明](RESULTS.md)。
* [四项等价问题的修正](Palintiples/Correction.lean)揭示，进位全为 $0$ 或 $n-1$ 时还可能属于移位对称类。加上 $c_k=0$ 即可恢复与对称性的等价。[原论文表 1 的旧例](Palintiples/Examples.lean)和一整个两位数反例族均已验证。

## 先例与验证边界

在 [vidvudsc/maths 的 2026 年 11 月 27 日提交](https://github.com/vidvudsc/maths/tree/2a48bf166d34b71f8991eedb55eaa80cb961900e/symmetric-palintiple-conjecture)中，原先考虑的对称进位猜想已有数学证明和 Lean 源码。本仓库将它作为基础结果重新证明。Hoey 构造的充分性和预期参数已见 Holt 原文。本轮主张的是充要条件、排除其他乘数和反向边界判据。

对 Hoey 完备性本身，核实到一篇直接尝试的论文及其多个版本。Kendrick 关于图变换的研究与其相关，没有算成第二篇直接尝试。逐项查新见[优先权报告](PRIORITY.md)。未检出相同结果不能证明全球首创，也不代表通过了同行评议。

使用 Lean 4.36.0 和自带标准库。干净目录构建 44 项任务成功，767 个项目声明通过公理白名单审计。`leanchecker --fresh` 从空环境重放成功。可查看[完整记录和输入散列](verification.txt)，或在新克隆的仓库根目录执行下列命令。

```sh
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker --fresh -v Palintiples
```
