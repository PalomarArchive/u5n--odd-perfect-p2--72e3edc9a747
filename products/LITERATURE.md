# 文献边界与检索记录

以 2026 年 12 月 22 日 UTC 可访问的资料为限。下表对比已定位的具体定理。数据库检索无法排除同日预印本、未索引稿件或证明中隐含的更优估计，因此不据此断言全球优先权。

## 三个可直接比较的指数

记 $P_i$ 为第 $i$ 大的不同素因子，$D=P_1P_2$，$T=P_1P_2P_3$，$C=2^{11}\cdot3\cdot1536^3$。对照 [Bradley Arthur Taylor，Zenodo 24944828](https://zenodo.org/records/24944828) 的 [v2.0.0 源稿第 1 节](https://github.com/batchatco/opn-prime-factors/blob/v2.0.0/paper/main.tex)。核对的文件 Git blob 为 `3ce3d284754ed43818a85bce53ed219f9edd026b`。

| 对象 | Taylor 的整数界 | 本仓库的整数界 | 指数变化 | 差值 |
|---|---|---|---|---|
| $P_2$ | 定理 1.1，$P_2^{21}<24576 N^4$ | $P_2^{11}\le2^{22}N^2$ | $4/21\to 2/11$ | $2/231$ |
| $D$ | 定理 1.2，$D^{25}<C N^{12}$ | $D^{15}\le2^{60}N^7$ | $12/25\to7/15$ | $1/75$ |
| $T$ | 定理 1.4，$T^{25}<5^{25}N^{14}$ | $T^{75}\le2^{400}N^{41}$ | $14/25\to41/75$ | $1/75$ |

## 把既有定理放在一起

截至本次检索，未找到其他作者覆盖全部情形的 $2/11$、$7/15$ 或 $41/75$ 同等或更强上界。这里的“未找到”只陈述检索结果。三个指数的文献地位不同。

- **第二大素因子。** 本文作者已于 12 月 21 日在[独立仓库](https://github.com/u5n/odd-perfect-p2/tree/f4ee75b9ad9db4d25c190906399f4d12ab637a74)公开 $2/11$。本项目将它用于乘积界。附录 A 对应旧结果。
- **两素数。** Taylor 第 4 节的 2b 子情形 $s=2$ 已有 $7/15$。另见 [Bibby–Vyncke–Zelinsky 定理 31](https://math.colgate.edu/~integers/v115/v115.pdf)，排除指定例外后有更好的 $4/9$。例外构型仍需处理。对 $b=P_2,c=P_1$，在 $b^2\parallel N,c\parallel N,c\mid F(b)$ 时，令 $F(b)=cu$, $N=b^2cM$，$\sigma(M)=b^2t$。[Huang 第 3 节](https://hexagonmath.org/2612.05683v1)的初等部分在 $b>2ut$ 时给出 $M\ll u^6t^8$。用 $b^4ct\ll N$ 和 $u\ll b^2/c$ 消去 $u,t$，得 $b^{18}c^{13}\ll N^7$，再乘方并用 $c\ll b^2$，得 $(bc)^{44}\ll N^{21}$。其余分支更小。本文的 $7/15$ 比这一间接指数 $21/44$ 小 $7/660$。
- **三素数。** 把 Taylor 第 6 节、[Xin 定理 5.1](https://zenodo.org/records/25191348) 和 Huang 引理 3.1、命题 3.2 结合即可得到 $11/20$。关键的 3b 支中取 $a=P_3$，$F(a)=bd$。当 $b>2ut$ 时，引理 3.1 给出 $a\ll ud^2$，于是 $c\ll a^3$。这使得
$$
 T^{40}=(a^5b^6c^2)^{11}(c/a^3)^5(c/b^2)^{13}\ll N^{22}.
$$
  全部分支见[英文稿第 8 节](paper/prime-products.pdf#page=9)。这个推导是对已有论证的组合，并非原文明确陈述的定理。它已强于 $5/9$。本文保留 $5/9$ 为推论，主定理 $41/75$ 又比 $11/20$ 小 $1/300$。文献比较由书面论证和精确算术支持，三个本项目的上界各有独立的 Lean 证明。

### 含乘法常数的比较

与 Taylor 明示的界相比，$N\ge2^{400}$ 是统一的充分条件。对两个乘积，指数差 $1/75$ 足以吸收 $16$ 和 $2^{16/3}$，Taylor 的乘法常数均大于一。对第二大素因子直接比较 $4^{231}$ 与 $24576^{11}N^2$。见 [verify.py](verify.py)。[Ochem–Rao](https://www.lirmm.fr/~ochem/opn/opn.pdf) 给出的 $N>10^{1500}$ 超过上述阈值。Lean 主定理没有使用外部下界。

## 单个素因子的其他界

| 对象 | 经典基线 | 检索到的 2026 年进展 | 本次判断 |
|---|---|---|---|
| $P_1$ | [Acquaah–Konyagin，2012](https://doi.org/10.1142/S1793042112500935) 的 $P_1<(3N)^{1/3}$，另见 [Zelinsky 式 (1)](https://arxiv.org/pdf/1810.11734) | [Taylor，v2.0.0](https://github.com/batchatco/opn-prime-factors/tree/v2.0.0) 报告在 Lean 中重证该界。Xin 对非一次分量给出五次幂界 | [Huang 的另一预印本](https://doi.org/10.5281/zenodo.25506833) 在使用有效 abc 输入时报告 $9/28$，本项目仅引用其初等分支作比较 |
| $P_2$ | [Zelinsky，2019](https://doi.org/10.1142/S1793042119500659)，[预印本](https://arxiv.org/abs/1810.11734) 给出 $P_2<(2N)^{1/5}$ | [Taylor，12 月 7 日，Zenodo 24944828，定理 1.1](https://zenodo.org/records/24944828) 给出 $P_2^{21}<24576N^4$ | $2/11$ 比 $4/21$ 小 $2/231$，比 $1/5$ 小 $1/55$ |
| $P_3$ | [Bibby–Vyncke–Zelinsky，2021，Integers 21 A115，正文第 2 页](https://math.colgate.edu/~integers/v115/v115.pdf) 给出 $P_3<(2N)^{1/6}$ | [Taylor，定理 1.3、推论 1.5](https://github.com/batchatco/opn-prime-factors/blob/v2.0.0/paper/main.tex) 给出 $P_3^7<24N$，再结合 BVZ 的结果得到 $P_3^7<2N$ | 本仓库没有进一步降低单个 $P_3$ 的指数 |

**方法边界。** [Taylor 的源稿第 2、3 节](https://github.com/batchatco/opn-prime-factors/blob/v2.0.0/paper/main.tex) 已使用至多两个供给分量和剩余部分的分步估计。[逐引理证明](PROOF.md) 第 4 节以奇偶性和双向整数不等式重证所需变体。[Xin，定理 5.1 及式 (5.2)](https://zenodo.org/records/25191348) 对供给分量 $s^e$ 与 $F(p)$ 的公共部分已有相近的二次同余，给出含 $s$ 的估计 $s^j\le s a^2$。本次直接证明不含 $s$ 的 $s^j\le64a^3$，并同时处理 $q+1=kp$ 的混合供给。需要重点核对的增量是把局部估计与余下分量的约数和乘积结合，在同一个 $M$ 上同时保留 $w^{16}M^2\le2^{16}N^3$ 与 $w\le2^{32}M^4$。双乘积证明另用模数 $F(p)+u$ 捕捉 $F(p)=qu$ 的商，三乘积证明在两个平方分量和一个一次分量的构型中强制中间素数整除剩余约数和。见证明第 8.2 和 9.2–9.3 节。

## 2026 年的相关工作

| 来源及状态 | 核对结果 | 与本次结论的关系 |
|---|---|---|
| [Ochem–Zelinsky，arXiv:2607.19746，7 月 22 日，定理 1](https://arxiv.org/pdf/2607.19746) | 在恰有一个偶指数大于 2 时，该分量的底数为 3，指数至少 $23\,000\,000\,000$ | 给出 $3^{23\,000\,000\,000}\mid N$，此篇未排除该指数类，参看 Singh 的后续存档 |
| [Singh，Zenodo 24691019，11 月 30 日](https://zenodo.org/records/24691019) 及[伴随仓库](https://github.com/savirsingh/restrained-odd-perfect-numbers) | 报告排除恰一个偶指数大于 2，结合 Steuerwald 得至少两个。仓库说明含 630 个由 Lean 原生编译器求值的整数比较 | 已超出只给单个指数下界的表述。本仓库没有使用这一计算 |
| [Nazarov，Zenodo 25257677，12 月 15 日](https://zenodo.org/records/25257677) | 令 $h$ 计数指数至少 4 的非欧拉素因子。预印本报告 $3\nmid N$ 时 $h\ge6$，$\gcd(N,15)=1$ 时 $h\ge7$，$v_3(N)\in\{2,4,6\}$ 时 $h\ge3$ | 作者标注为初稿，整体验证和独立评审尚待完成 |
| [Xin，Zenodo 25191348，12 月 14 日](https://zenodo.org/records/25191348) | 核对原文第 5、6 节。报告 $\operatorname{rad}(N)\le 2^{10}N^{13/22}$ 和 $p^2\parallel N\Rightarrow p^5<64N$，并报告两者已形式化 | $13/22<22/37$，但乘法常数不同。根基指数与本仓库的素因子乘积指数是不同的问题。第 8 节的文献比较使用第二条，主定理证明独立 |
| [Alderliefste，Hexagon 2612.00265v3，定理 1.1、1.2](https://hexagonmath.org/pdf/2612.00265v3) | 设 $\mathcal P$ 为非空有限奇素数集，$B=\prod_{\ell\in\mathcal P}\ell$，$h=\#\mathcal P$。每个非欧拉指数 $a$ 都满足 $\gcd(a+1,B)>1$。一般界为最小素因子小于 $\min\{(e^hB)^{9000},B^{16000}\}$，其证明引入 Dirichlet GRH | 原文采用 [Alpöge 与 Claude 公告](https://alpo.ge/remark.pdf) 及相应形式化结果。六个数值界无需 GRH，见下表。指数集 $\{2,4\}$ 已包含在第一行 |
| [Wallisch，arXiv:2612.17714，12 月 8 日，定理 B 与命题 6.1](https://arxiv.org/pdf/2612.17714) | 对奇本原非亏数，若 $p^a\parallel N$、$M=N/p^a$，则 $a+1\le\tau(M)$，等价于 $(a+1)^2\le\tau(N)$。奇完全数满足 $a+2\le\tau(M)$。一般类中 $N=945,p=3$ 可取等 | 另在非欧拉 $p$、$M=s^eT$（$s^e$ 为欧拉分量）、$d=\tau(T)$、$k=d(e+1)/2$、$\gcd(p-1,k)=1$ 下，$p\ge5$ 时 $a\le d-1+v_p(k)$，$p=3$ 时 $3^a\le4^d3^{v_3(k)}$。这些控制指数大小 |
| [Mantovanelli，arXiv:2607.04365v2，11 月 13 日撤稿](https://arxiv.org/abs/2607.04365v2) 与[作者仓库说明](https://github.com/Mantovanelli1110/opn-small-prime-closure-certificates) | 用定义 7.4 调用引理 7.3 时，没有建立剩余支撑素数均至少为 59，也没有建立其数目至多为 18。数值证书在这些前提下的运算正确也不能补足前提 | 最小素因子为 5、7、11、13、17 的排除仍未证明。本次对剩余部分只用完全性导出的界，未借用撤稿证书 |
| [Taylor，Hexagon 2612.01892v1](https://hexagonmath.org/2612.01892v1) | 根基指数 $73/122$，显式常数 $2^{100049}$。作者区分了形式化主定理和依赖 $abc$ 的五次形式推论 | 这里用到了相同的约数和初等事实，没有使用任何根基指数作为前提 |

Alderliefste 定理 1.1 的数值界如下，每一列均为严格小于 $e^g$。例如 $e^{58}<10^{26}$。

| $\mathcal P$ | $3,5$ | $3,7$ | $5,7$ | $3,5,7$ | $3,5,7,11$ | $3,5,7,11,13$ |
|---|---:|---:|---:|---:|---:|---:|
| $g$ | 58 | 83 | 98 | 125 | 184 | 270 |

## 两项跨领域输入的条件边界

OpenAI 预印本路径标注 12 月 11 日，[仓库变更记录](https://github.com/openai/math/blob/main/history.md) 将第 383、384 组列在 12 月 12 日。以下是对外部陈述的条件分析。本次只核对了公开文稿说明和形式化声明的范围，没有重放这两个外部项目。

**以第 384 组的临界线结论为条件。** [Lean 范围说明](https://github.com/openai/math/blob/main/lean/docs/384.md) 和 [ExtendedRiemannHypothesis.lean](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/ExtendedRiemannHypothesis.lean) 涵盖每个数域的 Dedekind zeta 函数在开临界带内的零点，并单列本原 Dirichlet 特征的 GRH。非本原特征只多出有限个欧拉因子 $1-\chi(\ell)\ell^{-s}$，在 $\Re s>0$ 内不产生零点。因此在接受这一输入时，它能提供 Alderliefste 所用的临界线假设。该文已经使用同等强度的输入，仅更换 GRH 来源并不降低指数 16000。若要求指定分圆域的显式 Chebotarev 数值，还需给出带判别式与误差常数的计数不等式。

**以第 383 组的 $abc$ 结论为条件。** [Lean 范围说明](https://github.com/openai/math/blob/main/lean/docs/383.md) 与 [EffectiveABC.lean](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/EffectiveABC.lean) 说明了正互素三元组 $a+b=c$ 的显式 $c\le K_\epsilon\operatorname{rad}(abc)^{1+\epsilon}$，并对正有理 $\epsilon$ 给出计算最优常数的办法。对于固定无平方因子齐次整系数五次式 $f$、互素输入及 $0\ne n=|f(x,y)|$，令 $H=\max(|x|,|y|)$。按 [Klurman 定理 2.3](https://doi.org/10.1142/S1793042116500378) 在 [Taylor 文末推论](https://hexagonmath.org/pdf/2612.01892v1) 中的用法，设
$\operatorname{rad}(n)\ge c_{f,\epsilon}H^{3-\epsilon}$。若另假设 $\operatorname{rad}(n)\le6^{15/37}n^{22/37}$，结合该界与 $n\le\|f\|_1H^5$，当 $n$ 完全时
$$
 H^{1/37-\epsilon}\le 6^{15/37}\|f\|_1^{22/37}/c_{f,\epsilon}.
$$
例如取 $\epsilon=1/74$，将右端取 74 次幂即得条件高度界。若另采用 Xin 报告的根基界，同样的比较把左端指数换成 $1/22-\epsilon$，右端分子换成 $2^{10}\|f\|_1^{13/22}$。这里还没有从三元组常数计算出具体形式的 $c_{f,1/74}$。第 383 组另有 [EffectiveVojta](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/EffectiveVojta.lean) 的例外集与常数计算声明，可考虑对射影直线上的五个零点具体化。未完成这种具体化前，不把上式称作全显式数值界。

## 其他相关记录与检索限制

- [Yu，Zenodo 24804197](https://zenodo.org/records/24804197) 在允许有限种奇素数整除多数 $v_q(N)+1$ 并容许例外的条件下，报告对充分大的最小素因子 $y$ 有 $P_1>y^C$。这是受限指数情形下的素因子间距下界。
- [Petrosian，Zenodo 24730894](https://zenodo.org/records/24730894) 报告 $\Omega\ge(75\omega-141)/28$，$3\nmid N$ 时 $\Omega\ge(78\omega-69)/29$。这是 $\Omega$ 对 $\omega$ 的线性不等式，核对的是作者摘要。
- [Nazarov，Zenodo 25311808](https://zenodo.org/records/25311808) 对归一化二次分圆因子的局部系统做有限分类，报告至多七个顶点时无封闭系统。摘要明确限定在该局部模型。

- [Nielsen 2015，推论 1.8](https://mathdept.byu.edu/~pace/BestBound_web.pdf) 给出 $\omega(N)\ge10$，而 [Nielsen 较早的结果](https://arxiv.org/abs/math/0602485) 在 $3\nmid N$ 时给出 $\omega(N)\ge12$。[Ochem 的项目页](https://www.lirmm.fr/~ochem/opn/) 另列后续计算 $N>10^{2200}$、$\Omega(N)\ge121$、$\Omega(N)\ge2\omega(N)+55$。这些是作者报告的进展，这里没有复核其计算树。
- [Zhu–Li，Zenodo 22005604，8 月 18 日](https://zenodo.org/records/22005604) 的[官方摘要](https://zenodo.org/api/records/22005604) 报告赋值网络、割恒等式及其证书模型下的候选下界 $E\ge53$、$\Lambda\ge77$。作者明确标为未同行评议，未完成证明助手形式化。
- [Hughes，Zenodo 24681176，11 月 30 日，v3](https://zenodo.org/records/24681176) 的[官方摘要](https://zenodo.org/api/records/24681176) 报告排除所有非欧拉指数均为同一 $r-1$ 的情形，其中 $r$ 为 $3$ 到 $167$ 的奇素数。$r\le83$ 报告为 Lean 4 内核证明，$89\le r\le167$ 为证书与书面可靠性论证。以上两份记录均通过 Zenodo 官方接口核对元数据和摘要，未复核全文。除本项目外，未独立重放所列文献的证明或计算附件。
## 本轮检索范围

检索 [arXiv](https://arxiv.org/search/?query=odd+perfect+numbers&searchtype=all)、[Hexagon](https://hexagonmath.org/)、[Zenodo](https://zenodo.org/search?q=%22odd%20perfect%22)、[GitHub](https://github.com/search?q=%22odd+perfect%22&type=repositories)，并以 DataCite、Crossref、OpenAlex 和 [Lemmata](https://lemmata.iol.berlin/) 交叉核对。检索覆盖 odd perfect number、prime divisors、second largest、prime products、姓名、旧指数和候选指数。之前也检查了 [openai/math](https://github.com/openai/math) 与 [anthropics/formal-math](https://github.com/anthropics/formal-math)。元数据检索会漏掉只出现在正文中的不等式，因此另查了上文所列相关原稿的逐个分支。

[Zenodo 25504055](https://zenodo.org/records/25504055) 的第 7 节仍把命题 O 列为未解决环节，不能据此把所有奇完全数上界视作空真。这里没有独立重放外部项目的计算附件，也无法排除索引滞后、尚未公开的结果或未发现的推论。
