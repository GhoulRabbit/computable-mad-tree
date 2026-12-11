# A computable tree whose computable paths form a maximal almost disjoint family

Zirun Nie · Qiuzhen College, Tsinghua University · Version 2 · 2026-12-12 · [Version 1, 2026-12-05](https://github.com/GhoulRabbit/computable-mad-tree/tree/a791c185e548d69bf3d34a2b4152b65991b90265)

[Article page](https://ghoulrabbit.github.io/computable-mad-tree/) · [Read the paper (PDF)](paper.pdf) · [TeX source](paper.tex) · [Lean proofs](lean/) · [Verification record](lean/verification.txt)

## Version 2

The Lean development proves the existence of a primitive recursive prefix tree whose computable paths form an infinite MAD family. It constructs the enumerable rows from program codes and proves maximality even for infinite computably enumerable test sets.

[MadTree.lean](lean/MadTree.lean) states the two final results. The proof also gives single-query extraction of a binary DNC function from each noncomputable path and a coding map in the other direction. The extension to arbitrary special effectively closed classes is proved in Section 4 of the paper. The first version and its fixed citation remain available above.

第 2 版从程序编号出发构造可计算二叉树，给出可计算路径的精确刻画，并把极大性的检验范围扩大到所有无限可枚举集。10 个 Lean 模块经独立重编，核查了 25 个声明的公理依赖。任意特殊有效闭类的推广见论文定理 1.2 和第 4 节。


## Is there an effectively closed (Π⁰₁) class whose computable members form an infinite maximal almost disjoint family among the computable sets?

Yes. We construct a computable binary tree whose computable paths form such a family. Its degree spectrum consists exactly of the computable degree and all PA degrees.

[André Nies, Tianyuan Workshop Problem 2.3 (2026)](https://arxiv.org/pdf/2608.26628#page=4) · [Logan McDonald, Question 5.3 (2026)](https://arxiv.org/pdf/2607.17512#page=44)

## 可计算二叉树的可计算路径，能否在所有可计算集之中构成一个无穷极大几乎不交族？

可以。论文构造了这样的树，并使其全部路径的图灵度恰好是可计算度和所有 PA 度。

**Subject areas** · Mathematical logic · computability theory · effectively closed classes · almost disjoint families

**Citation** · Zirun Nie, *A computable tree whose computable paths form a maximal almost disjoint family*, preprint, version 2, 2026. [Article](https://ghoulrabbit.github.io/computable-mad-tree/) · [Citation file](CITATION.cff).
