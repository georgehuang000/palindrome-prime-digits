# A084352 及 17／18 进制分界的已有工作

2026-12-02 初查，2026-12-03 复核。待比较的命题是：固定阈值 3，在整数进制 $b\ge2$ 中，对每一对等长素数 $p,q$，若 $pq$ 为该进制回文，则这两个因子的全部数码中至少一个至多为 3。允许 $p=q$，允许一位数回文。研究笔记给出的成立范围是 $2\le b\le17$。另一个待查命题是十进制中只有 $3\times3$ 的最小数码等于 3。

## 2026-12-03 复核

### 2009 年书页与可读的同名文章

Earls 在 OEIS A168466 列出了章名 *Brilliant Numbers and a Few Sequences*、书名 *Mathematical Bliss*、出版社 Pleroma Publications、2009 年、页码 8–11 和 ASIN B002ACVZ6O。按该章名找到作者于 2008 年 11 月 14 日在 *Yankee Pot Roast* 发表的同名全文。[作者书目](https://oeis.org/A168466/internal) · [2008 年全文](https://www.yankeepotroast.org/archives/2008/11/brilliant_numbe.html)

逐段对照，2008 年文章先按十进制定义两个等长质数的乘积，列举其中的回文数，询问长达 50 位、100 位的例子。随后依次讨论以 2 为底的费马伪素数和十进制补数拼接。作者的三条书目对应同样的顺序：回文 brilliant 数在第 9–10 页，费马伪素数在第 10 页，十进制补数拼接在第 10–11 页。伪素数段落中的 2 指费马同余的底。2008 年全文没有讨论因子数码最小值或 17／18 分界。这样的对应能定位主题，书版是否增删仍需逐页核对。[回文数页码](https://oeis.org/A084350) · [伪素数页码](https://oeis.org/A086837) · [补数页码](https://oeis.org/A084629)

关于数码最小值，Earls 在 2003 年 6 月 22 日署名的 A084352 条目明确提出十进制上界 3 的猜想，并举出 989 的两个质因子 23 和 43。该条目没有写出其他进制的分类；第 9–10 页的引文出现在母序列 A084350 的书目中。[A084352 官方原始记录](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A084/A084352.seq) · [A084350 官方原始记录](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A084/A084350.seq)

Wayback Machine 保存的旧 Amazon 商品页有作者的 2009 年介绍，可以补查版本线索；该存档没有可用于逐字比对的第 9–10 页内文。[旧书商品页存档](https://web.archive.org/web/20111227082100/http://www.amazon.com:80/Mathematical-Bliss-Jason-Earls/dp/B002ACVZ6O)

### 直接讨论数码最小值的 2026 年书章

Earls 的 *A Few Million Calculations: Probing the Secrets of Numbers*（Lulu，2026 年 4 月 19 日，ISBN 9781105393525）在公开目录中列有 *Digit Minima of Factors of Palindromic Brilliants*。书名、作者、出版日期和 ISBN 可与 Google Books 交叉核对。目录足以确认主题相同，尚不能判断他在书中证明了十进制唯一取等、试验了其他进制，或给出了准确的分类。[公开目录](https://www.booktopia.com.au/a-few-million-calculations-jason-earls/book/9781105393525.html) · [Google Books 书目](https://books.google.com/books?id=2xUS0gEACAAJ)

本轮直接查询 Google Books 的可读状态，返回 `preview=noview`。以 ISBN 查 Open Library、以 ISBN 或书名查 Internet Archive 均返回零条。本轮尚未取得该章正文和 2009 年第 9–10 页的书版。后续最能改变结论的证据是 2026 年该章对进制范围、18 进制反例或十进制等号情形的具体表述。[Google Books 预览状态](https://books.google.com/books?bibkeys=ISBN:9781105393525&jscmd=viewapi) · [Open Library 查询](https://openlibrary.org/search.json?isbn=9781105393525&limit=3) · [Internet Archive 查询](https://archive.org/advancedsearch.php?q=isbn%3A9781105393525+OR+title%3A%22A+Few+Million+Calculations%22&output=json&rows=3)

**对研究稿的影响。** 可陈述本稿给出所有进制的完整分类和可复核的 Lean 证明。对上界 3 的十进制猜想应归功于 Earls。在目前读到的先前正文中没有发现 17／18 分界；这项结论的发表优先权仍悬而未决。

## 2026-12-02 初查时能从原始来源确认的内容

| 来源 | 可复核的段落及其与本稿的关系 |
|---|---|
| Jason Earls，OEIS A084352，2003 | 数据原文的 `%N` 定义了十进制回文 brilliant numbers 的两个素因子中的最小数码，`%C` 记录上界 3 的猜想，`%e` 直接举出 $989=23\cdot43$。条目把 $9$ 对应的值列为 3。有限项和 989 均为先前资料。该记录未给出等号唯一性或改变进制的分类。[OEIS 条目](https://oeis.org/A084352) · [官方数据原文](https://github.com/oeis/oeisdata/blob/main/seq/A084/A084352.seq) |
| Jason Earls，OEIS A084189 和其母序列 A046376 | A084189 的第二条 `%C` 追溯到一道旧 JRM 问题，询问有无大于 343 的回文合数，其所有素因子都回文且数码全大于 3。A084189 只看两个回文素因子的情形，允许它们位数不同，给出另一条十进制上界 3 猜想。A046376 的例子 $35653=101\cdot353$ 说明其因子回文条件。A084352 要求等长，允许因子本身不回文，例如 23 和 43。精确检索引述原句只定位到 OEIS，所引 JRM 旧题的卷号、页码和作者待查。[A084189 原文](https://github.com/oeis/oeisdata/blob/main/seq/A084/A084189.seq) · [A046376](https://oeis.org/A046376) |
| Left to Solve 项目的十进制陈述、证明及读者稿 | 在上游 issues/PR 搜索 `repo:lefttosolve2/open-math-agents A084352` 返回 3 项。#16951 提交了陈述。#34022 的正文及链接的 Lean 证明给出“若数码都至少为 4，则乘积有偶数位，会强制一个因子为 11”的十进制论证。#182712 是 @georgehuang000 登记的英文解说稿。以上材料可用作方法归属。[陈述 #16951](https://github.com/lefttosolve2/open-math-agents/pull/16951) · [证明 #34022](https://github.com/lefttosolve2/open-math-agents/pull/34022) · [解说稿协调记录 #182712](https://github.com/lefttosolve2/open-math-agents/issues/182712) |
| Dario Alpern 等，*Brilliant numbers* | “Maximal and minimal 2-brilliant numbers”表的一位数和三位数行已有 $9=3\cdot3$ 和 $989=23\cdot43$。该网页也有二进制的 brilliant numbers 表。它考察具有给定位数的极值；等长素因子和非十进制这两个想法单独来看均有先例。[原始记录表](https://www.alpertron.com.ar/BRILLIANT.HTM) |
| Aleksandr Tuxanidy、Daniel Panario，*Infinitude of palindromic almost-prime numbers*，2023 年预印本，2024 年期刊版 | 作者版 第 4.2 节（PDF 第 8 页），在式 (11) 前明确使用“每个偶数位的 $b$ 进制回文都被 $b+1$ 整除”。这是本稿用到的标准事实。该文主定理讨论任意给定进制下具有至多六个素因子的回文数之无穷性。二者控制的量分别是因子的数码和因子的数目。[作者全文，第 4.2 节原句](https://arxiv.org/html/2307.16637v2#S4.SS2.p1.2) · [PDF 第 8 页](https://arxiv.org/pdf/2307.16637#page=8) · [论文元数据](https://arxiv.org/abs/2307.16637) |

## Earls《Mathematical Bliss》第 9–10 页

1. **书与页码。** Earls 在 2009 年 11 月亲自补充的 A084350 书目列出 *Mathematical Bliss*，Pleroma Publications，2009，pp. 9–10。A086837 的书目又指明第 10 页涉及 brilliant Sarrus numbers。A121313 的作者补注给出该书的 ASIN **B002ACVZ6O**，故可跨目录定位。相邻条目中对其他主题的页码均不能代替这两页原文。[A084350 书目](https://github.com/oeis/oeisdata/blob/main/seq/A084/A084350.seq) · [A086837 书目](https://oeis.org/A086837) · [书籍标识的出处](https://oeis.org/A121313)
2. **公共馆藏。** Internet Archive 精确查询 `title:"Mathematical Bliss" AND creator:"Earls"` 得到 `numFound=0`。Open Library 题名加作者组合也返回 `numFound=0`。这只表明当前查询未命中两个目录的开放记录。[Internet Archive 查询](https://archive.org/advancedsearch.php?q=title%3A%22Mathematical%20Bliss%22%20AND%20creator%3A%22Earls%22&output=json&rows=10) · [Open Library 查询](https://openlibrary.org/search.json?title=Mathematical%20Bliss&author=Jason%20Earls&limit=5)
3. **作者及商业预览。** 署名作者资料页列出书名。在 Google Books、WorldCat、Lulu、作者姓名、出版社及 ASIN 的定向检索结果中，没有定位到提供这两页的作者版或合法公开预览。以该 ASIN 直接访问美国 Amazon 商品和 Kindle sample，当次 HTTP 均为 404。Google Books 的 API 和搜索页面此轮均返回 HTTP 429；该渠道的馆藏状态未知。[作者资料页](https://bewilderingstories.com/bios/earls_bio.html) · [美国 Amazon 商品标识](https://www.amazon.com/dp/B002ACVZ6O) · [Kindle sample 地址](https://read.amazon.com/sample/B002ACVZ6O)

**核查状态。** 已看见作者所写的书目，没有取得第 9–10 页的页面图像或正文。现阶段无法核定这两页有无十进制等号唯一性、不同进制的试算或 17／18 分界。后续复核可用 ASIN 和两处作者页码向有馆藏的图书馆或作者索取合法查阅；本轮没有联系他人。

## 查找一般进制分界时用过的标识

| 组合 | 已得到的结果与界限 |
|---|---|
| `"palindromic brilliant numbers" "base" "17"`、`"palindromic brilliant" "base 18"`、`"brilliant numbers" palindrome minimum digit equal-length prime factors` | 在检索结果中逐项核对 OEIS、Left to Solve 和相关原始研究。上述可读材料讨论十进制 A084352、其他 brilliant numbers 表或任意进制回文的素因子数。没有找到明载固定数码上界 3 恰在进制 17 后失效的命题。 |
| `"palindromic semiprimes" "prime factors" "smallest digit"`、`"palindromic" "base 18" "base 17" brilliant`、`"minimum digit" "palindromic brilliant" 3 only 9` | 加入 semiprime、最小数码、等长和只在 9 达到等词，避免漏掉采用不同术语的记录。命中的相邻结果已列在上表。 |
| `"144171977" "144270943"`、`"HHB966D669BHH"`、`"29131" "29483" palindrome` | 用笔记中 18、19 进制证人的十进制质因子和 18 进制乘积反查，本次没有定位到发表同一证人的原始材料。这类检索易漏掉其他反例或使用不同数字字母编码的工作。 |

可在稿中陈述“在上述可核的公开记录中未找到这一分界”，并归属原猜想、十进制长度论证和偶数位整除引理。17／18 的数学证明可以逐步验证。全球发表优先权仍有书页和未索引文献的空白。
