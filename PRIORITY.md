# 查新记录与结论边界

核查日期为 2026 年 12 月 13 日。先按原问题和目标图查找，证明成形后再按精确量词、反例、方法和公开代码复核。论文日期默认用首次可核实的预印本提交日，仓库按公开提交固定版本。本文未经同行评审，检索没有确认全球优先权。

## 1　问题来源、日期与量词

目前能核实的较早来源是 Jun Yan 在 Warwick 的[报告第 4 页](https://warwick.ac.uk/fac/sci/maths/people/staff/yan/distribution_of_colours_in_rainbow_h-free_colourings.pdf#page=4)与[第 30–31 页](https://warwick.ac.uk/fac/sci/maths/people/staff/yan/distribution_of_colours_in_rainbow_h-free_colourings.pdf#page=31)。封面标注 2023 年 5 月 19 日。报告以连通图定义问题，最后单列四边形和全体退化度二图。未核实幻灯片第一次上传的日期，也未查到同一天专门点名所有仙人掌、三角形链或任意双环的独立提问。

Zhuo Wu 和 Jun Yan 的[合著预印本](https://arxiv.org/abs/2309.05606)提交于 2023 年 9 月 11 日。[第 1–2 页](https://arxiv.org/pdf/2309.05606v1#page=2)定义 1.3 与问题 1.5 针对给定简单图和正整数 $k$，求最小 $N$，从该阶起每个 $n$ 的每个合法非负整数向量，都有某个符合全部计数且无彩虹 $H$ 的染色。包含零项，拷贝为子图，所有边两两异色。引理 1.4 的方向是 $H_1\subseteq H_2$ 时 $g(H_1,k)\ge g(H_2,k)$，从单环下界不能推出双环下界。定理 1.9 提供退化度二的线性下界和三角形尺度的上界。[引理 4.3](https://arxiv.org/pdf/2309.05606v1#page=7)的切割构造避免任意彩虹环。

[Gyárfás 等，2019-03-11](https://arxiv.org/abs/1903.04380)和 [Feffer、Fu、Yan，2019-10-30](https://arxiv.org/abs/1910.13623)研究三角形的可实现配额。[Yan 单作，2023-03-19](https://arxiv.org/abs/2303.10748)后来撤回并并入合著稿。三角形问题的较早年份不作为仙人掌子问题的题龄。

## 2　最接近的同模型工作

下列独立仓库均已核对公开版本。这些项目属于同一系列，不能视为独立外部验证。

| 公开版本 | 旧结论或方法 | 对照 |
|---|---|---|
| [有环伪森林，2026-12-12](https://github.com/QingCaiA/rainbow-cycle-budgets/tree/f1f600d2068642ab07b578e3c26c176befe33749) | 各分量至多一环，允许多分量。同时避开禁点与禁色的环、分层接叶 | 旧供给可在剩余集合中任找环，未固定它通过哪个已有顶点 |
| [蝴蝶及风车，2026-12-12](https://github.com/QingCaiA/rainbow-windmill-budgets/tree/45f0090aa2c9331c2f289942dd245c82855d8043) | 两个三角形共一点的匹配阶，固定更多叶的较弱下界 | 已包含距离零且两环长均为三的情形 |
| [固定风车，2026-12-12](https://github.com/QingCaiA/rainbow-friendship-order/tree/706e1e1bccb0d3ab5ae3b02979e114d9d438e67c) | 任意固定数量共心三角形的匹配阶。用完全命中三角形的短表、星高分层、观察点加权求和 | 三叶风车的阶不作为新结果。本文允许短表漏掉三角形，用根和星两种例外界保留单个对数 |
| [退化度二分离，2026-12-12](https://github.com/QingCaiA/rainbow-degeneracy-two/tree/a07deded2c46a91e369bf4df8b7b286421236b9c) | 两侧为森林，一侧跨部度上限为 2 的必要条件，没有这种划分时有线性上界 | 本文在较大宿主上把跨部度降为 1。三角形链中间两个割点的冲突用到该限制 |
| [书图，2026-12-13 北京时间](https://github.com/QingCaiA/rainbow-book-quotas/tree/63770dba3aa99f14d206d3d3ae99503dfb4b5ed1) | 共享一条边的多页图，从第三页起为 $k^{4/3}$ 阶。使用分组和逐行两色分摊 | 本轮的目标限定为环不共边的图。这里的整包分配使每个外点的整行同色。指数换算沿用该项目的部分代码 |
| [五点 2-树及局部边数界，2026-12-13 北京时间](https://github.com/QingCaiA/rainbow-triangle-trees/tree/154a10f63f0315b2ee85d79184d6afc6b8335e7e) | 对 $m$ 点的内部调色板给出 $m+\lfloor m/2\rfloor-1$ 上界，覆盖五点起的 2-树 | 在七点上该式为九，三角形链的九条边不违反这一总数。本题的证据是两个割点在同一三角形上的位置约束 |

## 3　逐条检验外部候选先例

| 本文主张 | 核查的相近来源和量词差异 |
|---|---|
| 任意混合环长的花束、指定路径相连的双环 | [Liu、Lu、Luo，2024-11-13](https://arxiv.org/abs/2411.08475)的友谊图反 Ramsey 数只控制实际用色总数。[Chen、Ning，2023-02-02](https://arxiv.org/abs/2302.00851)靠最小颜色度找共点或共边的多片彩虹三角形，与跨片全异的计数向量模型不同 |
| 多个指定根和禁用集合 | [Chen、Li，2026-12-01](https://arxiv.org/abs/2612.12595)含若干点不交奇环并图全异的结论，但需要至少 $\lfloor n/2\rfloor$ 加环数的最小颜色度。[Chen、Lin，2026-10-17](https://arxiv.org/abs/2610.24427)的指定点环谱假定一个图系统和局部 Ore 条件 |
| 可带树、多个花束的嵌入 | [Böttcher、Kohayakawa、Procacci，2010-07-21](https://arxiv.org/abs/1007.3767)与 [Sudakov、Volec，2015-04-23](https://arxiv.org/abs/1504.06176)使用全局颜色类大小上界等假设。将固定目标补孤立点后，相关彩虹结论用到线性规模的色类上限。本题允许较大色类超过任意固定倍的宿主阶数 |
| 三角形链、两片森林和增长阶分离 | [Maezawa、Saito，2025-02-02，定理 2](https://arxiv.org/pdf/2502.00667#page=5)讨论用色数充分大时禁某彩虹图蕴含禁另一彩虹图的预序。它不要求在每个配额下构造一个具有同色跨行的染色。[Cao、Lu、Zhang，2026-08-05](https://arxiv.org/abs/2608.04845)研究随机宿主上的熵，与完全图的逐色计数不同 |
| 术语重合 | [Aharoni、Briggs、Holzman、Jiang，2020-07-19](https://arxiv.org/abs/2007.09719)研究从圈族中取彩虹奇圈，仙人掌出现在极端结构里。[奇仙人掌彩虹连通数，2019](https://arxiv.org/abs/1912.11906)要求每对顶点间存在彩虹路径。两者均非本题 |

各项均未查到覆盖所报新增范围的更早定理。对方法的判断更保守。短列表、取极大不交族、按星形邻域计数、分层、等阶小团和双色量级预算均有前身。这里需要特别比较的是短环端点延长失败的双向计数、按单色星反查例外、长度二时改换末端连接点、以同一个 $t$ 兼作整行宽度和保留小团的边数。未找到这些步骤在同一配额问题中的更早对应证明。

## 4　形式化与可复查的检索范围

- GitHub 公开代码按扩展名复查。`rainbowColorThreshold extension:lean` 返回 5 个文件，`"rainbow H-free" extension:lean` 返回 6 个，均属 Google DeepMind [formal-papers-2023 的同题项目](https://github.com/google-deepmind/formal-papers-2023/tree/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2309.05606)。检查了 [DegeneracyTwo](https://github.com/google-deepmind/formal-papers-2023/blob/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2309.05606/Papers/arxiv_2309_05606/DegeneracyTwo.lean) 和 [Triangle](https://github.com/google-deepmind/formal-papers-2023/blob/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2309.05606/Papers/arxiv_2309_05606/Triangle.lean)。三角形阶、退化度二一般上界均已有形式化。
- `"rainbow" "cactus" extension:lean` 的 2 个命中包括[边不交路径矩阵项目](https://arxiv.org/abs/2608.15992)及游戏资料。将 cactus 改为 bowtie、friendship、barbell 分别有 13、3、0 个命中。抽查 [Erdős 811](https://github.com/6l5uar/erdos-811/blob/e11092399de5a6ebe5d1db57aa4ef1a9587b1af2/lean/Erdos811/Core.lean) 时核对到其局部均衡条件。另见 Chen、Li [论文末页所列 Lean 证明](https://arxiv.org/pdf/2612.12595#page=8)。这些项目不参与本库证明。
- `"rainbow H-free" "distribution" extension:tex` 和 `"g(H,k)" "rainbow" extension:tex` 本次均为 0。`"prescribed" "rainbow" "cactus" extension:tex` 返回 2 条，其中 [ProveIt 汇编](https://github.com/VladimirReshetnikov/ProveIt/blob/734ca6d57353663146439e54b2dacb56b54c7079/docs/theorems/proveit_consequential_results.tex)的仙人掌条目涉及生成树。`"SplitOne" "rainbow" extension:lean` 的两个结果来自[另一项目的代码](https://github.com/GrigoryEvko/gtz/tree/1b22e99938286eae2be3ce3a22f36fe370e5c6af/Gtz/Ties)。命中数只记录当时索引，最近发布的同系列项目另行直接读版本。
- 检索网页、arXiv 题名和全文、作者资料、GitHub、Zenodo 公开索引。英文词组用两种拼写，包括 `prescribed colour class sizes`、`distribution sequence`、`G-sequence`、`multiplicities`、`rainbow H-free`、`globally bounded`、`forbidden colours`、`rooted cycles`、`rainbow embedding`、`bouquet`、`cactus`、`figure eight`、`bowtie`、`barbell`、`dumbbell`、`triangular snake`、`triangle chain`、`friendship`、`one-sided crossing degree`、`degeneracy two`、`anti-Ramsey`。中文搜索覆盖指定颜色边数、配额、彩虹圈、仙人掌、三角形链和友谊图。
- 从母文的引用和题名反查后续工作。[OpenAlex 的母文记录](https://openalex.org/W4386655748)在本次请求返回的被引计数为 0，按被引关系取列表和 Semantic Scholar 接口遇到 HTTP 429。[OpenCitations 的 DOI 查询](https://api.opencitations.net/index/v2/citations/doi:10.48550/arxiv.2309.05606)返回空数组。不能从这些返回值推断没有后续研究。未穷尽全部会议录、学位论文、非英语文献、未索引和未公开工作。

**结论**　可核验的增量包括混合花束和双环等类的匹配下界、带例外集合的根与连接引理、单侧跨部度一的统一构造，以及同为七点三环仙人掌的阶分离。未将旧上界、旧风车阶或已有通用技巧列为首创。数学结果、方法与形式化的优先权均有待进一步独立核查。
