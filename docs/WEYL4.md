# 一个最大乘积重叠恰等于 4/5 的双 qutrit 秩四投影

## 命题与取等向量

下文两个指标均从 0 起，按模 3 计算。用 $|i,j\rangle$ 代表矩阵单位 $E_{ij}$，用 Frobenius 范数把 $\mathbb C^{3\times3}$ 等距识别为 $\mathbb C^3\otimes\mathbb C^3$。定义
\[
 X=\sum_{i=0}^2 |i\rangle\langle i+1|,\qquad
 Z=\operatorname{diag}(1,\omega,\omega^2),\qquad \omega=e^{2\pi i/3}.
\]
令 $P_{\rm W}$ 为 $\mathcal E=\mathrm{span}_{\mathbb C}\{Z,Z^*,X,X^*\}$ 上的正交投影。前两个方向张成无迹对角空间，另两个方向是正反循环移位。四个方向两两正交，范数都为 $\sqrt3$。令 $s_j=\sum_i|i,i+j\rangle$。矩阵有实有理表示
\[
 P_{\rm W}=\sum_i |ii\rangle\langle ii|-\tfrac13 s_0s_0^*
                         +\tfrac13(s_1s_1^*+s_2s_2^*).
\]
**结论为**
\[
        p_{\max}(P_{\rm W})=\frac45 .
\]
取 $z=1+i\sqrt{11}$，$v=(6,z,z)^T/\sqrt{60}$。向量 $v$ 已归一，两个因子都取 $v$。直接计算给出
\[
 \langle v\otimes v,P_{\rm W}(v\otimes v)\rangle
     =\frac{2}{3\cdot60^2}\big(|36-z^2|^2+|12z+z^2|^2\big)
     =\frac{2(2160+2160)}{10800}=\frac45 .
\]
后面证明上界。这一例子排除了普适下界 $5/6$。它没有证明所有秩四投影都有 $p_{\max}\ge4/5$。

## 1　从最大奇异值到标量不等式

交换两次最大化可得
\[
 p_{\max}(P_{\rm W})
 =\max_{\substack{M\in\mathcal E\\ \|M\|_F=1}}\|M\|_{\rm op}^2 .
\]
具体地，对任一乘积单位向量，正交投影的平方范数等于与像空间单位向量的最大内积模方。固定像空间向量 $M$ 后，另一极大值依定义为最大奇异值平方，第二因子的共轭不影响单位球。

写
\[
 N=\begin{pmatrix}
 a+b&c&d\\d&a\omega+b\omega^2&c\\c&d&a\omega^2+b\omega
 \end{pmatrix},\qquad M=N/\sqrt3,\qquad
 A=|a|^2+|b|^2,\quad B=|c|^2+|d|^2,\quad A+B=1 .
\]
定义 $U=|ab|,\ V=|cd|,\ F=a^3+b^3+c^3+d^3$ 及
\[
                 \Delta=\frac12-AB-|ab-cd|^2 .
\]
由 $1+\omega+\omega^2=0$，沿第一行展开得 $\det N=F$。对二阶子式则有
\[
 \|\operatorname{adj}N\|_F^2
  =3\big[|a|^4+|b|^4+|c|^4+|d|^4+AB+|ab+cd|^2\big]
  =3(1-AB-|ab-cd|^2).
\]
一种展开方法是利用 $\mathrm{tr}N=0$，故 $\operatorname{adj}N=N^2-(\mathrm{tr}N^2)I/2$。九个 Weyl 矩阵 $Z^iX^j$ 正交。单位矩阵的系数为 $-(ab+cd)$，四个平方项来自单独的基方向，四个混合项的相位因子为 $1+\omega$ 或 $1+\omega^2$，模长均为 1。[证书](src/cert_p4_weyl.py) 还以各条二阶子式直接展开，保留四个复变量与四个形式共轭变量的每个系数。

因此 $MM^*$ 的迹为 1，二阶基本对称函数为 $(1/2+\Delta)/3$，行列式为 $|F|^2/27$。于是
\[
 27\det\big(\tfrac45 I-MM^*\big)=\frac{18}{125}+\frac{36}{5}\Delta-|F|^2 . \tag{W1}
\]
由于 $MM^*\succeq0$ 且迹为 1，若有特征值大于 $4/5$，其余两个一定小于 $1/5$，左端为负。因此只需证明 (W1) 右端非负。

## 2　先排除远离取等的情形

记 $C=18/125,\ D=36/5$，$s=A-1/2$，并置
\[
 \epsilon=A^2/4-U^2,\qquad \eta=B^2/4-V^2 .
\]
由算术几何平均，$\epsilon,\eta\ge0$。普通 Cauchy 估计给出
\[
 |F|^2\le |a|^4+|b|^4+|c|^4+|d|^4
       =\tfrac14+s^2+2(\epsilon+\eta)\le1.                         \tag{W2}
\]
当 $\Re(ab\,\overline{cd})\ge0$（包括零乘积），有
$\Delta\ge 1/2-AB-(A^2+B^2)/4\ge1/8$。此时 $C+D/8=261/250>1$，已足够。

以下设 $\Re(ab\,\overline{cd})<0$，写 $ab=Ue^{i\alpha}$、$cd=Ve^{i\beta}$，令 $h=|\cos((\alpha-\beta)/2)|$，故 $1-2h^2>0$。直接展开得
\[
 \Delta=s^2+ABh^2+\epsilon+\eta+(1-2h^2)(AB/2-2UV).                \tag{W3}
\]
最后一项非负。结合 (W2)，
\[
 C+D\Delta-|F|^2 \ge
 -53/500+(D-1)s^2+DABh^2+(D-2)(\epsilon+\eta).
\]
取 $\sigma=2/15,\ \kappa=4/15$。若 $|s|\ge\sigma$，用 $(D-1)\sigma^2>53/500$。若 $|s|\le\sigma$ 且 $h\ge\kappa$，用 $D(1/4-\sigma^2)\kappa^2>53/500$。两者均严格正。

## 3　小区域的加权 Cauchy 与精确余项

现在 $|s|\le\sigma,\ h\le\kappa$，于是 $m=11/30\le A,B\le19/30=M_0$。乘以一个公共相位使 $F$ 为非负实数。此举保持 $h$，以下的 $\alpha,\beta$ 取相位调整后的值。由平面 Cauchy，
\[
 \big[\Re(a^3+b^3)\big]^2
     \le |a|^6+|b|^6+2U^3\cos(3\alpha)
     = A^3-3AU^2+2U^3\cos(3\alpha).
\]
例如写 $a=|a|e^{i\phi}$，把实部写成
$\Re[e^{3i\phi}(|a|^3+|b|^3 e^{-3i\alpha})]$ 即得。另一对同理。将两个实部按 $A^3,B^3$ 加权，令 $S=A^3+B^3=1/4+3s^2$，得到
\[
 |F|^2\le S\left[\tfrac12+3\left(\frac{\epsilon}{A^2}+\frac{\eta}{B^2}\right)
       +2(U/A)^3\cos(3\alpha)+2(V/B)^3\cos(3\beta)\right].
\]
对 $0\le x\le1/2$ 有
\[
 0\le1/8-x^3\le \tfrac34(1/4-x^2),
 \qquad x^3-1/8+\tfrac34(1/4-x^2)=(x-1/2)^2(x+1/4).
\]
将两处三次方换成 $1/8$，用此式上估绝对误差。再用
$\cos(3\alpha)+\cos(3\beta)\le2|\cos(3(\alpha-\beta)/2)|=2(3h-4h^3)$，可得
\[
 |F|^2\le S\left[\frac{1+3h-4h^3}{2}
                       +\frac92\left(\frac{\epsilon}{A^2}+\frac{\eta}{B^2}\right)\right].     \tag{W4}
\]
另一方面，由 $(BU-AV)^2\ge0$，
\[
 AB/2-2UV\ge (B/A)\epsilon+(A/B)\eta.
\]
因此 (W3) 右端至少为
\[
 s^2+(1/4-s^2)h^2+\left(1+(1-2\kappa^2)m/M_0\right)(\epsilon+\eta).
\]
把此下界与 (W4) 代入 (W1)。无 $s,\epsilon,\eta$ 的部分恰有分解
\[
 C+D h^2/4-(1+3h-4h^3)/8=(h-1/10)^2(19/10+h/2).
\]
$\epsilon+\eta$ 和 $s^2$ 的系数分别至少为
\[
 \begin{aligned}
 D\big(1+(1-2\kappa^2)m/M_0\big)
       -\frac{9(1/4+3\sigma^2)}{2m^2}&=\frac{357889}{574750}>0,\\
 D(1-\kappa^2)-\tfrac32(1+3\kappa)&=\frac{997}{250}>0 .
 \end{aligned}
\]
综上 (W1) 非负。结合开头的取等向量，命题得证。

## 4　偏转置条件与普适常数

对第二因子作偏转置。按 $i+j\bmod 3$ 分组，每组以 $(k,k),(k+1,k-1),(k-1,k+1)$ 为序，$3P_{\rm W}^{\Gamma}$ 由三个相同的块组成
\[
 \begin{pmatrix}2&1&1\\1&1&-1\\1&-1&1\end{pmatrix},
 \qquad \chi(x)=(x-2)(x^2-2x-2).
\]
故 $\lambda_{\min}(P_{\rm W}^\Gamma)=(1-\sqrt3)/3<0$，且对于 $t\ge0$，
\[
 (I_9+tP_{\rm W})^\Gamma\succeq0 \quad\Longleftrightarrow\quad
                 t\le3/(\sqrt3-1).
\]
这包括整个秩四 APPT 区间，因而本例适用于题设的 PPT 限制。如果额外要求投影本身 PPT，则本例不属于那个更小的类。

由 [MARGIN4.md](MARGIN4.md) 的普适严格下界、秩四正交投影集合的紧致性及 $p_{\max}$ 的连续性，
\[
              \boxed{\quad 373/500<\min_{\mathrm{rank}\,P=4}p_{\max}(P)\le4/5.\quad}
\]
对任意给定的投影，这里只计算乘积重叠。它本身不构成 APPT 与 ASEP 不等的反例。

## 5　独立复算

- [有理证书](src/cert_p4_weyl.py) 在 $\mathbb Z[\omega]$ 上作稀疏多项式运算，在 $\mathbb Z[i\sqrt{11}]$ 上计算取等向量。另核验 $3P$ 的全部投影方程、偏转置块、特征多项式、各分区的有理端点与平方恒等式。[输出](logs/cert_p4_weyl.log) 含 8 次删改拒绝。
- [独立算术程序](src/audit_weyl.py) 用 $\mathbb Z[\sqrt{-3}]$ 表示 $2N$。将四个变量及四个形式共轭变量分开，分别对每个变量取三点，以 Gram 矩阵迹的平方与平方的迹重算所有二阶子式平方和，共 $3^8=6561$ 个点。行列式则在 $4^4=256$ 个点按六项排列重算。这两条恒等式的单变量次数至多分别为 2、3，故网格足够。另有 [类型审计输出](logs/audit_weyl.log)。
- [九维对抗检查](src/check_p4_weyl.py) 使用原实投影、复 Weyl 基、局部酉变换、交替极值、精确取等方向及其邻域的独立数值运算。[数值结果](logs/check_p4_weyl.log) 不用于证明全局上界。
