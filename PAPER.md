# Rainbow cacti with prescribed colour counts

**QingCaiA · 13 December 2026**

Research and formalization with OpenAI Codex · [Lean statement index](CLAIMS.md) · [Prior work](PRIORITY.md)

## 1. A change between two and three cycles

For a finite simple graph $H$, let $g(H,k)$ be the least $N$ for which at every $n\ge N$ every vector of $k$ nonnegative integers of sum $\binom n2$ is the colour histogram of some edge colouring of $K_n$ with no rainbow $H$. Set it to infinity if necessary. Edges of a copy must all have different colours, even in different blocks. There are no constraints on other edges of the host. This is [Wu and Yan, Definition 1.3 and Question 1.5](https://arxiv.org/pdf/2309.05606v1#page=2). Write $f(k)=\sqrt{k^3/\ln k}$.

**Theorem A.** Take two cycles of arbitrary fixed lengths at least three. Identify one vertex of each, or join them by a simple path of any fixed positive length with new internal vertices. Then

$$
 f(k)/L_H < g(H,k)\le 801 f(k)
$$

for some positive integer $L_H$ and all sufficiently large $k$.

The same conclusion holds for each fixed cyclic pattern below.

* Begin with a path of length $d\ge0$. At its ends attach simple cycles of arbitrary lengths, introducing new vertices except for the attachment point. For $d=0$ there is just one centre. For $d=2$ we require one end to carry precisely one cycle, allowing any number at the other end. For all other $d$ both multiplicities are arbitrary.
* Alternatively start with a forest, replacing each edge by an internally disjoint path of at least three edges. Any number of cycles can be attached at each original vertex.
* After either construction, add isolated vertices or new leaves at any vertices, repeatedly.

The precise sufficient condition is [Pattern](Rainbow/Pattern.lean). Theorems [two_cycles and garden_order](Rainbow/Positive.lean) work with undirected adjacency and an explicit construction certificate. In particular, `two_cycles` uses independent integers for the two cycle lengths and their distance. The upper estimate is inherited. The principal positive result is a matching lower bound.

**Theorem B.** For every $k\ge28$ and every $n\ge100k^{4/3}$, every admissible vector has a realization with a set $Y$ such that neither part has an internal rainbow cycle and, for each $x$ outside $Y$, all edges from $x$ to $Y$ have the same colour. In particular, if $H$ admits no partition into two induced forests with crossing degree at most one on the first side, then $g(H,k)<100k^{4/3}+1$. [Formal statements](Rainbow/Results.lean)

![The two triples of triangles. Filled vertices are shared by two or more triangles.](cacti.svg)

Consider the graph $C$ formed by the triangles $012,234,456$ and the graph $F$ formed by $012,034,056$. In the realization above every rainbow triangle has exactly one vertex in $Y$. Two triangles sharing just a vertex in a globally rainbow copy must have this vertex in $Y$, since otherwise two different edges at that vertex go to $Y$. In $C$ this puts both 2 and 4 in $Y$, contradicting the middle triangle. Hence $g(C,k)<100k^{4/3}+1$. For the flower $F$ the known order also follows from the bouquet part of Theorem A. Since $k/(\ln k)^3$ tends to infinity, [separation](Rainbow/Results.lean) gives, for each real $M\ge0$, eventually

$$
 M g(C,k)<g(F,k).
$$

[Chain](Rainbow/ThreeChain.lean) and [Flower](Rainbow/Seven.lean) each have seven vertices and a certificate with three cycle attachments. Thus the threshold order varies even with both parameters fixed. We do not determine the exact order for $C$.

## 2. A root that survives exclusions

The finite lower-bound arguments concern a symmetric colouring on a vertex set $S$ of size $n$. Ignore the diagonal. In the empty case use Lean's convention $\ln 0=0$. Write $B$ for a palette of small colours. Each such colour has at most $b$ undirected edges, each colour at most $A$, and

$$
 1\le b\le A\le b^2,\qquad n^2\le b^3.
$$

Let $M_B$ count the ordered pairs of distinct endpoints joined in $B$. For $h\ge3$ call a vertex an available root if for all sets of at most $h$ forbidden vertices other than itself and at most $h$ forbidden colours it lies on a rainbow cycle of every specified length $3\le l\le h$ avoiding both sets. See [RootSupply](Rainbow/Root.lean).

We prove that if no root is available, then

$$
 M_B\le R_h b^2+T_h A(1+\ln n). \tag{1}
$$

The coefficients in [no_roots](Rainbow/Roots.lean) are `quadratic (rootRate h)` and `logarithmic (rootRate h)`. Each failed root $v$ supplies its own $U_v,F_v,l_v$. Put the colours from $v$ to $U_v$ on its list along with $F_v$.

A peeling fact from the [earlier cycle argument](Rainbow/Peel.lean) will be used several times. Within any set, a subset of vertices each seeing at most $q$ colours internally has size at most $1+3qb/2$. Count the support of each colour. A colour supported on $m$ points contributes at most $\min(m^2,2b^2)$ ordered edges. Summing the sharper bound $3bm/2$ gives the assertion. Consequently a peeling round that keeps vertices with more than $2h$ remaining incident colours after ignoring at most $h$ forbidden colours loses at most $5hb$ vertices. Starting with a rainbow path of length $m$ ending at a vertex surviving $j$ rounds, where $m+j\le h$, one can take $j$ more steps, each time moving out one layer and avoiding the used vertices, the used colours and a reserved closing colour. When closing the path below we impose $m+j+1\le h$. [Return](Rainbow/Return.lean)

### A large unlisted star

At most one unlisted colour can have degree greater than $s b$ at $v$, where $s=5h^2+2(h+2)$. Otherwise let $X$ be one of the two neighbourhoods and $Y$ the vertices surviving $l_v-3$ rounds in the other. Both neighbourhoods miss $U_v$. If some edge from $X$ to $Y$ avoids both spoke colours and $F_v$, start at $v$, take these two steps and use the peeling fact inside the second neighbourhood to close back to $v$. This gives a forbidden rooted cycle. Thus $|X||Y|\le2(h+2)A$, contradicting $|X|>sb$ and $|Y|>2(h+2)b$. Add the exceptional colour if there is one. The resulting list $D_v$ has size at most $2h+1$. [BigSpoke](Rainbow/BigSpoke.lean)

Let $E_v$ be the set of other vertices occurring on rainbow triangles through $v$ avoiding $D_v$. Such a triangle has **both** other vertices in $E_v$. We need two different bounds.

### A fixed root

Work on $S\setminus U_v$. Let $Y_m$ consist of endpoints of rainbow paths of length $m$ starting at $v$ avoiding $D_v$, with a fresh, permitted closing edge back to $v$. For each $y\in Y_m\setminus Y_{m+1}$ choose one witnessing path. Give $y$ the colour list $L_y$ of that path together with $D_v$. Exclude the vertices of the path and those $z$ whose spoke $vz$ has a colour of the path or of $vy$. There are at most $h+1+(h+1)sb$ exclusions per vertex for $m\le h$.

For two distinct endpoints $y,z$ surviving each other's exclusions, extension towards $z$ fails, so $c(y,z)\in L_y$ or $c(y,z)=c(v,z)$. Test the same edge in reverse. The second alternative is impossible because $c(v,z)\notin L_z$ and the two closing colours differ. Thus both endpoints list the joining colour. A set with colour lists of length at most $q$ and at most $d$ excluded vertices per point under this two-sided condition has size at most $1+2d+2qb$. Indeed, the two exceptional directions cost at most $2d$ per point on average and a colour on $m$ lists contributes at most $\min(m^2,2b^2)\le2bm$ ordered pairs. [ListBound](Rainbow/ListBound.lean)

This bounds each loss by $O_h(b)$. Since $Y_{l_v-1}$ is empty and $E_v\subseteq Y_2$, summation gives $|E_v|=O_h(b)$. No nesting of the $Y_m$ is required. [Grow](Rainbow/Grow.lean)

### A fixed monochromatic star

Fix a centre $w$ and a colour $i$. Let $R$ consist of its $i$-leaves $y$ with $w\in E_y$. Each supplies a rainbow triangle $w,x_y,y$ missing $D_y$. Peel $h$ times inside $R$, independently of the individual forbidden sets, using parameter $10h$. The survivors $T$ omit at most $50h^2 b$ leaves.

For $y,z\in T$ distinct, $c(y,z)$ lies in $D_y$ or among the three colours of the chosen triangle at $y$. Otherwise begin $w,x_y,y,z$, extend inside $R$ another $l_y-4$ steps and close in colour $i$. The higher peeling parameter leaves room to avoid $U_y,D_y$, all used vertices and colours, and $i$. The first three vertices are outside $U_y$ by the list construction, and so is $z$. Re-index the cycle to start at $y$. For $l_y=3$ the triangle itself suffices. Thus each survivor sees at most $2h+4$ colours inside $T$. The peeling fact now gives

$$
 |R|\le(50h^2+3h+7)b.
$$

This controls a column of the exception relation restricted to a star. A row bound alone would not give it. [Radial](Rainbow/Radial.lean) · [Rotate](Rainbow/Rotate.lean)

## 3. From exceptional triangles to a mass estimate

Here we describe the transfer to the [earlier weighted argument, Sections 2–6](https://github.com/QingCaiA/rainbow-friendship-order/blob/706e1e1bccb0d3ab5ae3b02979e114d9d438e67c/PROOF.md). The complete modified inequalities are proved in this repository. The distinction between the two kinds of exception is essential to retaining just one logarithm.

Take $q$ as in [rootRate](Rainbow/Roots.lean). The lists have length at most $q$, each $|E_v|\le qb/4$, every monochromatic star has at most $qb$ exceptional leaves as above, and unlisted degrees are bounded by $(4q+8)b$. A rainbow triangle avoiding $D_v$ must have both other vertices in $E_v$. This is the interface [Lists](Rainbow/SmallRow.lean).

**Rows.** In any subset where all colours of a palette have degrees at most $s\ge b$, the total degree at a vertex $v$ in that palette is at most $2qs$. Set aside listed spokes and $E_v$. For the remaining $a$ neighbours, an ordered pair either has the same spoke colour, has joining colour equal to a spoke, or has joining colour in $D_v$. Hence $a^2\le3as+2qA$, giving $4a\le3qs$. This pays for the excluded vertices. In particular the degree in small colours at any vertex is at most $2qb$. For $L\ge b$ the unlisted spokes whose colour has degree greater than $A/L$ at $v$ number at most $(8q+16)L$. For their set of size $a$ with $j$ spoke colours, $jA\le La$. Joining pairs with different spokes and second endpoint outside $E_v$ use only those colours or the list. Pairs with equal spoke colours cost at most $(4q+8)La$, and the exceptional second endpoints cost at most $qLa$. Thus $a^2\le (5q+8)La+2(j+q)A$. [Medium](Rainbow/Medium.lean)

**Screening.** Write $h_v$ for the largest number of leaves of a single colour from $v$ on whose own lists that colour is absent. There are $O_q(L)$ points of height at most $L$ for $L\ge b$. On their set of size $m$, at most $mq/L$ colours appear on more than $L$ lists. Every other colour has degree at most $2L$, so apply the row bound to those and the cap to the frequent colours. [Rank](Rainbow/Rank.lean)

Count a small edge towards every endpoint not listing its colour. Edges listed at both ends cost $O_q(b^2)$ by [Double](Rainbow/Double.lean), using $n^2\le b^3$. Discard sources with $h_v<100q^2b$ and small colours on more than $b/(100q^2)$ lists, at cost $O_q(b^2)$. For each remaining source choose its witnessing star of colour $r$ and leaf set $R$. Retain only targets $u$ listing $r$. The number discarded in this last step is $O_q(A/h_v)$.

Indeed, for a rejected target the small colour $a=c(v,u)$ and the star colour both miss $D_u$. In $R$ exclude the leaves listing $a$, small neighbours of $u$, the set $E_u$ and leaves $y$ with $v\in E_y$. The last two charges use the two separate bounds of Section 2. Also exclude leaves mentioning any colour in $D_u$ that occurs on at most $|R|/(10q)$ lists in $R$. For at least half the leaves, $c(u,y)$ must be $r$ or a colour mentioned more often. Otherwise the rainbow triangle at both $u$ and $y$ forces the joining colour onto both lists, contradicting the exclusions. This common palette has size at most $10q^2+1$, proving the charge by the global cap. [Screen](Rainbow/Screen.lean) · [Prune](Rainbow/Prune.lean)

**Summation.** Use doubling bands $X_L$ of heights in $[L,2L)$, starting at $100q^2b$. There are $p\le4(1+\ln n)$ of them, and each costs $O_q(A)$ for the last discard. Let $z_v$ count retained targets of $v$, $Z=\sum_v z_v$, and $m_X(u)$ count sources in $X$ retaining $u$. Then $L m_{X_L}(u)\le2qA$ and $b m_S(u)\le2qA$ by charging each source's star to colours in $D_u$. [Loads](Rainbow/Loads.lean)

For clarity, set $m=m_S$, $z(T)=\sum_{v\in T}z_v$ and

$$
 O_u=\{w\ne u:c(w,u)\in D_w\setminus(D_u\cup B),\ w\notin E_u\}.
$$

Write $Q(T)$ for the ordered sum of $z_wz_v$ over the diagonal and pairs in $T^2$ with joining colour small or listed at both ends. Suppressing constants depending on $q$, the modified estimates are

$$
\begin{aligned}
Z^2 &\le O_q(b^2+(p+1)A) Z +2\sum_u m(u)z(O_u),\\
z(T)^2 &\le p Q(T)+O_q(pAZ),\\
\sum_u m(u)Q(O_u)&\le O_q(AZ^2)\quad (Z\ge b^2).
\end{aligned}
$$

**Testing a band from $w$.** Let $O'_u$ be $O_u$ before deleting $E_u$. Define $P_u$ by $w\ne u$, $c(w,u)\in D_u$ and $d_{c(w,u)}(w)>b$, where $d_i(w)$ counts neighbours joined to $w$ in colour $i$. Then $z(P_u)=O_q(A)$, because each such $w$ has weight at most $2qb$ and contributes more than $b$ ordered pairs in the palette $D_u$. The [row inequality](Rainbow/Row.lean) is

$$
\sum_{\substack{v\in X_L,\ v\ne w\\c(w,v)\notin D_w\cup B}} z_v
\le O_q(A) + \sum_{u:w\in P_u\cup O'_u}m_{X_L}(u).
$$

When $h_w\le 2L$ we can omit $O'_u$ on the right. To see this, count retained pairs $(v,u)$ on the left. Pairs with $c(v,u)\in D_w$ cost at most $2qA$. Form a common pool of targets for $w,L$.

* Include $w$, its small neighbours, $E_w$ and its neighbours in unlisted colours of degree greater than $A/L$.
* For listed colours of degree at most $b$ include all their neighbours. For higher listed degrees include neighbours not listing the colour if $h_w\le2L$.

This pool has size $O_q(L)$ by the row bounds and the definition of height. Its cost is $O_q(A)$ by $Lm_{X_L}(u)\le2qA$. In particular this pays for the new exceptions at the target end. Outside the pool, listed colours on $wu$ are covered by $P_u$ or by the permitted $O'_u$. Otherwise the triangle has all three colours outside $D_w$ and $u\notin E_w$. Since $vu$ is small while $wv,wu$ are not, the two latter colours agree. This leaves at most $A/L$ choices per source and costs $O_q(A)$ in total.

**Weighted pairs.** For the first inequality multiply the row bound by $z_w$ and sum over $w$ and the bands. Each ordered pair outside the diagonal and the doubly listed pairs has a direction missing the list at its first endpoint. Small joining edges cost $O_q(b^2Z)$ by the small degree bound. Doubly listed edges satisfy the same estimate. For a colour of total list weight $a$ the weighted count is at most $\min(a^2,2A(2qb)^2)=O_q(b^2 a)$, and the sum of the list weights is at most $qZ$. The diagonal costs at most $2qbZ$. The $P_u$ contribution is $O_q(AZ)$. In [Cross](Rainbow/Cross.lean) we first sum the charges over bands using $\sum_L m_{X_L}(u)=m(u)$. Only now remove $w\in E_u$ from $O'_u$. The combined expense is at most a constant times $\sum_u m(u)qb(2qb)=O_q(b^2Z)$. Paying this error separately for every band would spoil the estimate.

For the second inequality use both endpoints inside $X_L\cap T$. The stronger row estimate with $P_u$ alone shows that the square of its weight is bounded by $Q(X_L\cap T)+O_q(Az(X_L))$. Sum over $L$ and apply Cauchy–Schwarz across the bands to get the [local square estimate](Rainbow/Local.lean).

For the third inequality, at each $u$ the diagonal costs $O_q(bZ)$ and joining colours from $D_u$ cost $O_q(Ab^2)$ before weighting by $m(u)$. On any remaining pair $w,v\in O_u$ counted by $Q$, both spokes miss $D_u$ and both endpoints lie outside $E_u$. The triangle must repeat a colour. Equal spokes put each spoke colour on the opposite endpoint's list. If a spoke matches the joining edge, that edge is not small, so its colour is on both lists. Thus $c(v,u)\in D_w$ or $c(w,u)\in D_v$. In the first case there are at most $2qA$ ordered pairs $(v,u)$ for each $w$, with $z_v\le 2qb$ and $m(u)\le2qA/b$. The reverse case gives the same bound. The resulting $O_q(A^2Z)$ fits the estimate since $A\le b^2\le Z$. [Observer](Rainbow/Observer.lean)

If $Z\ge b^2$, use the last two inequalities to bound $\sum m(u)z(O_u)^2$ by $O_q(pAZ^2)$. Multiply the first by $2Z$ and use $4Zt\le Z^2+4t^2$ with $t=z(O_u)$ and $\sum m(u)=Z$. Absorb one $Z^3$ and divide by $Z^2$. Restoring all discarded mass proves (1). [Finish](Rainbow/Finish.lean) · [MassBound](Rainbow/MassBound.lean)

## 4. Connecting the roots

Let $T$ consist of all available roots. Within $S\setminus T$ there are none, since supply in a subset transfers to the whole host. By (1), for any fixed $d$, if

$$
 M_B > \big[R_h+2(5h^2+2)d+2h+4\big]b^2+T_h A(1+\ln n)
$$

then either $|T|>(5h^2+2)b$, or more than $h$ vertices of $T$ have more than $db$ neighbours in small colours in $S$. Otherwise vertices of $T$ cost at most twice $|T|db+hn$, and $n\le b^2$. This proves [root_choice](Rainbow/Roots.lean). In the application we use supply parameter $h+1$, reducing the first cutoff to $(5h^2+2)b$ and using $d=$ `linkRate (h+1)`.

In the first case, peeling inside $T$ for $h$ rounds leaves a vertex. Embed the required forest in $T$ by moving up one layer for each new vertex. Only the second case calls for a separate path argument.

**Paths of at least three edges.** Suppose $v,w$ have sufficiently many small neighbours, each more than a constant depending only on $h$ times $b$. Among the small neighbours of $w$ call $y$ useful if it can connect to $w$ via some other small neighbour $x$ in two steps, with $x$ avoiding any prescribed bounded set and both colours different and avoiding a prescribed bounded palette. The excluded set can include $y$. At most $O_h(b)$ neighbours fail. To see this, at each failure pick witnessing forbidden sets. For two failures $y,z$, test $z$ as the intermediate point at $y$. Exclude forbidden vertices, spokes of forbidden colours, and the reverse exception where $c(y,z)=c(w,z)$. The last case costs at most $b$ vertices charged to $z$ since $c(w,z)$ is small. Apply the two-sided list bound from Section 2 to the remaining pairs. [Connect](Rainbow/Connect.lean)

Length three follows by counting choices for $v,u,y,w$ across the two neighbourhoods. Each equality of two path colours excludes at most $b$ choices on one side for each point of the other side. For longer paths first reach a deep layer of useful vertices at $w$ by two steps $v,u,y$, take the required extra steps within this neighbourhood and finish in two steps. Forbidden colours cost at most $hb$ small neighbours per endpoint. Forbidden middle edges at the first jump cost at most $2hA$ ordered pairs, absorbed by the product of the available set sizes. Peeling with twice the parameter leaves room for the excluded colours. See [free_bridge](Rainbow/FreeBridge.lean). Deleting used vertices other than the start first and choosing a fresh end yields [strong_paths](Rainbow/Garden.lean), which works sequentially on a forest.

**The two-edge difficulty.** If some third vertex distinguishes the two roots, we have a rainbow two-edge path. If they are twins, remove $v$ and build a cycle of the requested length at $w$. Take its first neighbour $y$ in a deep layer of the useful set. Walk inside this set, finish back to $w$, then invoke usefulness at $y$ again, avoiding the entire cycle and its colours. This gives $y,x,w$. Replace the last edge by $xv$, of the same colour. The path now ends at the cycle vertex $y$ when read from $v$. Rotating the cycle provides a rooted copy at $y$. This argument delivers the chosen terminal cycle without requiring $y$ to be an available root. [Twins](Rainbow/Twins.lean) · [TwoStem](Rainbow/TwoStem.lean)

Length one requires only an edge between two roots. Length zero uses one root. After placing the skeleton, for each new ring exclude all occupied vertices except its root and all used colours. The [gluing proof](Rainbow/Bouquet.lean) keeps all old vertex images fixed and proves injectivity of colours over the union. To accommodate arbitrary tree attachments, work initially $h$ layers deep in $S$, then move outwards as leaves are attached. This initial reduction costs at most $40h^3 b^2$ in small mass by [peel](Rainbow/Peel.lean) and [layer_mass](Rainbow/Embed.lean). The checked sufficient estimate is [pattern_force](Rainbow/Pattern.lean).

## 5. Forcing by a prescribed vector

Take $h=2|V(H)|+3$, $R=$ `fixedCost h`, $T=$ `logCost h`, $P=18R+1$ and $L=24P(3T+1)$. Set

$$
 n=\lfloor f(k)/L\rfloor,\qquad b=\lfloor k/P\rfloor,\qquad A=\lfloor n^2/k\rfloor+1.
$$

Allocate $b$ edges each to $\lfloor k/2\rfloor$ labels and split the remainder as evenly as possible among the rest. The inherited [integer budget proof](Rainbow/Budget.lean) verifies the caps, $n^2\le b^3$ and the strict excess over $Rb^2+TA(1+\ln n)$ even for the undirected small total, for all sufficiently large $k$. The vector is realizable. Every realization has the required copy, even when the bounded target is specified afterwards.

One bad order forces the least eventual threshold to be strictly larger than $f(k)/L$. The cut construction from [Wu and Yan, Lemma 4.3 and Section 4](https://arxiv.org/pdf/2309.05606v1#page=7), in its [inherited formal version](Rainbow/Upper.lean), realizes every vector without any rainbow cycle from $\lceil800f(k)\rceil$ onwards. Rounding gives Theorem A. This proof uses no monotonicity assumption about feasibility at an individual order.

## 6. A smaller upper bound by equal packets

Fix $k\ge28$ and $n\ge100k^{4/3}$. Take the least $r$ with $r^3\ge k$, set $t=\binom r2$ and $x=n-t$. The inequalities verified in [ModuleSize](Rainbow/ModuleSize.lean) include $r\ge4$, $t\le k$, $x\ge8kr$ and $xt\ge k^2$.

We will use a monochromatic clique $Y$ of order $t$ and a clique $X$ of order $x$ coloured by monochromatic binary cuts. A packet of colour $i$ pays for all $t$ edges from a single vertex of $X$ to $Y$. The issue is how to pay in whole packets for an arbitrary prescribed histogram.

1. A largest balance pays for $Y$, since $k\binom t2<\binom n2$. We need a cut plan for $X$ and exactly $x$ packets.
2. Successively cut off $k$ cliques of order $r$ in $X$, leaving their internal edges uncoloured. If the larger side of a cut has size $a$, then $a\ge7kr$, so $kar<\binom a2$. Some balance pays for the $ar$ crossing edges in a single colour.
3. Colour the remaining large clique by monochromatic stars. There is a reserve of $kt+xt\ge k^2$ unpaid edges outside this clique. The [stars lemma](Rainbow/UpperCuts.lean) proves this reserve suffices at every step.
4. The remaining total is $kt+xt$. As long as it exceeds $kt$, a balance permits removing a packet of $t$ edges. After $x$ packets the remaining $kt$ edges fit the reserved cliques. The inherited equal-clique lemma `Cuts.clusters` handles **every** histogram of this total on $k$ cliques of order $r$.

Thus [bundle_plan](Rainbow/Bundle.lean) gives counts $e_i=f_i+tg_i+\mathbf{1}_{i=j}\binom t2$ with a cut plan of counts $f_i$, nonnegative $g_i$ summing to $x$, and one colour $j$. [module_realize](Rainbow/ModuleColor.lean) assigns the packets and checks every count. Each rainbow subgraph pulled back to the two parts has acyclic induced graphs and at most one edge into $Y$ from any one vertex outside. This proves Theorem B and its application in Section 1.

[Scope and provenance](NOTICE.md) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) · This note has not been peer reviewed.
