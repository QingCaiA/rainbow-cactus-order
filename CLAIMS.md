# 定理、证明与核验记录

下表定理均位于 `Rainbow` 命名空间。第二列跳至源码，第三列跳至实际打印的类型及其传递公理。全部显式命名的公共定理见 [Audit.lean](Audit.lean)，全库核验见[记录](verification/check.txt)。

| 数学含义 | Lean 声明 | 核验 |
|---|---|---|
| 正面总定理。每个固定有环 Pattern 的最小最终阈值都有两侧界 | [`Graph.pattern_order`](Rainbow/Positive.lean#L15) | [L1218](verification/check.txt#L1218) |
| 两环长度、连接长度独立，允许长度零 | [`Graph.two_cycles`](Rainbow/Positive.lean#L57) | [L1239](verification/check.txt#L1239) |
| 同一根上任意多个给定长度的环 | [`Graph.bouquet_order`](Rainbow/Positive.lean#L36) | [L1226](verification/check.txt#L1226) |
| 连接路径长度不等于 2，两端允许多个环 | [`Graph.end_order`](Rainbow/Positive.lean#L44) | [L1230](verification/check.txt#L1230) |
| 末端只挂一环，含二边路径情形 | [`Graph.single_order`](Rainbow/Positive.lean#L51) | [L1235](verification/check.txt#L1235) |
| 森林每条边替换为至少三条边的路径，在原顶点挂任意花束 | [`Graph.garden_order`](Rainbow/Positive.lean#L69) | [L1251](verification/check.txt#L1251) |
| 任给非负实数倍数，三角形链阈值乘该倍数最终小于风车阈值 | [`Graph.separation`](Rainbow/Results.lean#L65) | [L1336](verification/check.txt#L1336) |
| 三角形链最小最终阈值的显式上界，k ≥ 28 | [`Graph.chain_upper`](Rainbow/Results.lean#L53) | [L1329](verification/check.txt#L1329) |
| 不能作单侧跨部度一森林划分的图的上界 | [`Graph.nonsplit_upper`](Rainbow/Results.lean#L44) | [L1325](verification/check.txt#L1325) |
| 对合法配额先给出单个染色，再对所有彩虹子图限制其结构 | [`Graph.split_realization`](Rainbow/Results.lean#L26) | [L1317](verification/check.txt#L1317) |
| 同阶数的正面比较对象，复核已知三叶风车结论 | [`Graph.flower_order`](Rainbow/Results.lean#L61) | [L1334](verification/check.txt#L1334) |
| 七点共心图的三个环、无向边覆盖及零长度路径证书 | [`Graph.flower_cert`](Rainbow/Seven.lean#L75) | [L1450](verification/check.txt#L1450) |
| 同为七个点、三次接环的链图及无向边覆盖 | [`Graph.chain_cactus`](Rainbow/ThreeChain.lean#L86) | [L1569](verification/check.txt#L1569) |
| 排除链图的两个相邻割点 | [`Graph.chain_free`](Rainbow/ThreeChain.lean#L102) | [L1573](verification/check.txt#L1573) |
| 同一个配额向量的同时强迫性质，含可实现性 | [`pattern_forcing`](Rainbow/Pattern.lean#L82) | [L1193](verification/check.txt#L1193) |
| 有小色类质量余量时的有限嵌入 | [`pattern_force`](Rainbow/Pattern.lean#L58) | [L1185](verification/check.txt#L1185) |
| 三类主体结构的统一嵌入 | [`Frame.place`](Rainbow/Pattern.lean#L46) | [L1180](verification/check.txt#L1180) |
| 在保留主体的前提下添加树 | [`fringe_place`](Rainbow/Fringe.lean#L115) | [L925](verification/check.txt#L925) |
| 从细分森林接出多处花束 | [`garden_place`](Rainbow/Garden.lean#L97) | [L945](verification/check.txt#L945) |
| 避开禁用色和已有顶点的长路径 | [`strong_paths`](Rainbow/Garden.lean#L35) | [L934](verification/check.txt#L934) |
| 指定两端、禁止有界个颜色，长度至少三 | [`free_bridge`](Rainbow/FreeBridge.lean#L158) | [L879](verification/check.txt#L879) |
| 在二边连接后安放一个指定长度的环 | [`two_bridge_cycle`](Rainbow/Twins.lean#L152) | [L1683](verification/check.txt#L1683) |
| 路径及指定末端环与首端花束的拼接 | [`one_stem_place`](Rainbow/TwoStem.lean#L142) | [L1724](verification/check.txt#L1724) |
| 保留路径上所有像并延伸两端 | [`stem_place`](Rainbow/Stem.lean#L130) | [L1559](verification/check.txt#L1559) |
| 指定根处增添一环，避开占用的顶点和颜色 | [`extend_petal`](Rainbow/Bouquet.lean#L150) | [L522](verification/check.txt#L522) |
| 许多可用根，或足够多同时有许多小色邻点的可用根 | [`root_choice`](Rainbow/Roots.lean#L98) | [L1394](verification/check.txt#L1394) |
| 每个根各自缺某个长度时的小色质量上界 | [`no_roots`](Rainbow/Roots.lean#L58) | [L1379](verification/check.txt#L1379) |
| 将根的供给失败转换成含两类例外集的局部短表 | [`block_lists`](Rainbow/Roots.lean#L22) | [L1375](verification/check.txt#L1375) |
| 每个根至多需要再加入一种超大辐色 | [`choose_block`](Rainbow/BigSpoke.lean#L117) | [L489](verification/check.txt#L489) |
| 相邻长度之间可闭合路径端点的损失 | [`end_step`](Rainbow/Grow.lean#L68) | [L1019](verification/check.txt#L1019) |
| 根处未命中三角形的外点数 | [`thin_bound`](Rainbow/Grow.lean#L122) | [L1024](verification/check.txt#L1024) |
| 沿单色星反向数例外叶子 | [`radial_bound`](Rainbow/Radial.lean#L133) | [L1268](verification/check.txt#L1268) |
| 双向例外下的列表计数 | [`sparse_lists`](Rainbow/ListBound.lean#L17) | [L1058](verification/check.txt#L1058) |
| 保留单个对数的带例外质量估计 | [`Layer.lists_mass`](Rainbow/MassBound.lean#L105) | [L1122](verification/check.txt#L1122) |
| 合并各层后统一支付观察点例外 | [`Layer.cross_square`](Rainbow/Cross.lean#L32) | [L644](verification/check.txt#L644) |
| 分层行估计中去掉根处例外 | [`Layer.Links.band_row`](Rainbow/Row.lean#L109) | [L1430](verification/check.txt#L1430) |
| 用两种例外界同时筛选小色边 | [`Layer.screen`](Rainbow/Screen.lean#L93) | [L1439](verification/check.txt#L1439) |
| 构造参数的整数取整与全部不等式 | [`module_sizes_of_ge`](Rainbow/ModuleSize.lean#L40) | [L1149](verification/check.txt#L1149) |
| 等额分组与二叉切割的精确计数 | [`bundle_plan`](Rainbow/Bundle.lean#L114) | [L585](verification/check.txt#L585) |
| 按配额实现具有同色跨行的双块染色 | [`module_realize`](Rainbow/ModuleColor.lean#L137) | [L1142](verification/check.txt#L1142) |
| 任意合法向量的带结构实现 | [`twin_realization`](Rainbow/Results.lean#L15) | [L1313](verification/check.txt#L1313) |
| 将双块结构拉回到目标图 | [`Graph.copy_split_one`](Rainbow/SplitOne.lean#L49) | [L1501](verification/check.txt#L1501) |
| 两种尺度的严格渐近比较，含取整误差 | [`smaller`](Rainbow/ModuleSize.lean#L96) | [L1158](verification/check.txt#L1158) |
| 沿用的两档配额构造 | [`eventual_strong`](Rainbow/Budget.lean#L316) | [L577](verification/check.txt#L577) |
| 沿用的任意含环图上界 | [`cyclic_upper`](Rainbow/Threshold.lean#L139) | [L1601](verification/check.txt#L1601) |

## 定义与读法

1. [Graph.Universal 和 Graph.Copy](Rainbow/Graph.lean) 在无向邻接关系上表述配额与彩虹子图。[Graph.Covers](Rainbow/EmbedGraph.lean) 和单向代表将其与内部边对表示对应。边颜色覆盖整个拷贝，计数函数按两个方向计边。
2. [Frame 和 Pattern](Rainbow/Pattern.lean) 给出正面范围。构造条件只涉及目标图。[EndBouquets](Rainbow/Stem.lean)、[OneEndBouquets](Rainbow/TwoStem.lean)、[Grove](Rainbow/Grove.lean)、[Garden](Rainbow/Garden.lean) 的新顶点条件排除意外重叠。接树阶段使用 [ForestOver](Rainbow/EmbedDefs.lean)。
3. [RootSupply](Rainbow/Root.lean) 先指定根，再对禁点、禁色和目标环长全称量化。[TriangleOrder](Rainbow/Positive.lean) 展开为正整数除数、充分大的调色板以及最小阈值与双侧界。
4. [Cactus](Rainbow/ThreeChain.lean) 的下标计接入的环数，两个七点图都以同一定义证明。本文没有声称每个仙人掌都满足正面条件，也没有把上界判据的逆命题列为结论。
