# 独立引理　秩 4 投影的乘积重叠大于 13/18

证明对 $\mathbb C^3\otimes\mathbb C^3$ 上所有秩 4 的正交投影 $P$ 成立。以下所有严格不等式的有理算术核验见 `src/cert_p4.py`，与四条射线的主证书独立。

## 1　利用一个正交乘积向量选行

反设所有单位乘积向量对 $P$ 的期望都不超过 $p=13/18$，记 $l=1-p$。像空间 $E$ 不含乘积向量。$E^\perp$ 的射影维数为 4，而 $\mathbb P^2\times\mathbb P^2$ 在 $\mathbb P^8$ 中的 Segre 像维数也是 4。由复射影维数定理，存在单位乘积 $|00\rangle\in E^\perp$，只需非空，不要求交点孤立或简单。

以九行四列等距矩阵 $U$ 表示 $P=UU^*$。令 $C,D$ 分别为对应于 $01,02$ 与 $10,20$ 的两行，置
\[
 X=CC^*,\quad Z=DD^*,\quad Y=CD^*,\qquad
 u=\mathrm{tr}X,\quad v=\mathrm{tr}Z.
\]
交换因子后令 $u\le v$。由反设 $0\preceq X,Z\preceq pI_2$。$C$ 的秩恰为 2，因为若小于 2，则 $E$ 在余下两行 $2\otimes3$ 的截面维数至少为 3。该截面的射影维数至少 2，与维数为 3 的 $\mathbb P^1\times\mathbb P^2$ 在 $\mathbb P^5$ 内有交，违反无乘积假设。

令 $L=U\ker C$，视为 $2\otimes3$ 中的二维子空间。$P$ 在余下两行的压缩有分解
\[
 \Gamma=\Pi_L+\sum_{i=1}^2(1-x_i)|f_i\rangle\langle f_i|,\qquad
 \sigma=\mathrm{tr}_{A}\Pi_L,\qquad
 \tau=\sum_i(1-x_i)\mathrm{tr}_A |f_i\rangle\langle f_i| .
\]
这里 $\Gamma$ 表示压缩，和偏转置无关。$x_1\le x_2$ 为 $X$ 的两个特征值。对 $C^*C$ 取正交本征基并用 $U^*U=I$ 得到此式，$f_i$ 是与 $L$ 正交的单位正交向量。$\mathrm{tr}\sigma=2$，$h=\mathrm{tr}\tau=2-u$，两个权重均至少为 $l$。

## 2　双线性收缩核与对称化

取 $L$ 的正交归一基 $K_0,K_1$，其两个行向量记为 $k_{i\alpha}\in\mathbb C^3$，行指标 $i$ 在两行内重标为 0,1。线性映射 $e_i\otimes e_\alpha\mapsto k_{i\alpha}$ 有非零核，其核不能包含乘积张量，否则 $L$ 中某个非零矩阵有非零左零向量，秩至多 1。将任一核向量作 Schmidt 分解，在收缩行与基指标上独立酉变换并调相，使
\[
 k_{01}=\sqrt r\,w,\qquad k_{10}=\sqrt s\,w,\qquad \|w\|=1 .
\]
核向量的两个 Schmidt 系数皆非零。由于 $L\subset E$，每个基向量对任意归一行的收缩范数平方至多 $p$，故 $l\le r,s\le p$，并且 $\|k_{00}\|^2=1-s,\ \|k_{11}\|^2=1-r$。

两组输入分别取 $(1,x e^{i\theta})$ 和 $(1,y e^{i\theta})$，$x,y>0$。收缩范数平方上界为 $p(1+x^2)(1+y^2)$。对相位积分消去不同次数的交叉项，得到
\[
 (s-l)+(p-s)x^2+(p-r)y^2+(r-l)x^2 y^2\ge2\sqrt{rs}\,xy .
\]
除以 $2xy$ 后独立取 $xy,x/y$ 的下确界，端点允许极限。故
\[
 \sqrt{rs}\le\sqrt{(r-l)(s-l)}+\sqrt{(p-r)(p-s)}.
\]
写 $m=(r+s)/2,\ z=(r-s)^2/4$。函数
$f_m(z)=\sqrt{(m-l)^2-z}+\sqrt{(p-m)^2-z}-\sqrt{m^2-z}$
在其非负根号定义域严格递减，因为第一个根号的下降至少抵消第三个根号的下降，第二个仍在下降。由 $f_m(z)\ge0$ 得 $l\le m\le 2p-1$。

设 $\varepsilon=m-\sqrt{rs}$，$e=3/250$。若 $\varepsilon\ge e$，则 $z\ge z_0=2me-e^2$。此时 $A=(m-l)^2-z_0,\ B=(p-m)^2-z_0$ 均非负，且 $\sqrt A+\sqrt B\ge m-e$。认证器的 `skew` 覆盖了全部 $m$，在每个闭盒中或者 $A,B$ 至少一个上界为负，或者 $C_0=(m-e)^2-A-B$ 的下界为正且其平方大于 $4A_{\rm up}B_{\rm up}$。所以 $\varepsilon<3/250$。

用 $S_{i\alpha}=(k_{i\alpha}+k_{\alpha i})/2$ 对称化，$S_\alpha$ 为叠起两行的向量，$R=\sum_\alpha |S_\alpha\rangle\langle S_\alpha|$。直接展开得
\[
 \rho=\mathrm{tr}_A R=\sigma-\varepsilon ww^*,\quad
 \mathrm{tr}R=2-\varepsilon,\quad
 \mathrm{tr}(\Pi_L R)\ge2-2\varepsilon+(r+s)\varepsilon/2 .
\]
末项只保留 $\sum_\alpha|\langle K_\alpha,S_\alpha\rangle|^2$，两个内积是 $1+\sqrt s\,(\sqrt r-\sqrt s)/2$ 和 $1-\sqrt r\,(\sqrt r-\sqrt s)/2$。

## 3　可分的二次向量平均

令 $\xi$ 为 $\mathbb C^2$ 上的 Haar 单位向量，$w(\xi)=\sum_{ij}\xi_i\xi_j S_{ij}$。复球面三阶矩给出
\[
 W=12\,\mathbb E\,|\bar\xi\otimes w(\xi)\rangle\langle\bar\xi\otimes w(\xi)|
   = I_2\otimes\rho+2R .
\]
具体地，六个配对的公共分母为 $2\cdot3\cdot4=24$。首因子相互配对的两项给出 $2I_2\otimes\rho$，其余四项借 $S_{ij}=S_{ji}$ 给出 $4R$。所以 $\mathrm{tr}W=8-4\varepsilon$，且 $\mathrm{tr}(\Gamma W)\le p\,\mathrm{tr}W$。又 $\sigma+\tau\preceq2pI$，这是两行乘积期望的和。由 $\Gamma\succeq\Pi_L$ 得
\[
 \mathrm{tr}(\Gamma W)-p\,\mathrm{tr}W
 \ge 4-8p+\mathrm{tr}\big[\sigma(\sigma+\tau)\big]-(4-2p-r-s)\varepsilon
 \ge 4-8p+\mathrm{tr}\big[\sigma(\sigma+\tau)\big]-2\varepsilon .              \tag{P}
\]

## 4　偏迹下界

首先，对于任意单位 $b$，令 $q_i=\langle f_i|I\otimes bb^*|f_i\rangle$。由正交性 $\sum_i q_i\le2-\langle b|\sigma|b\rangle$，所以
\[
                 \tau \preceq h I-l\sigma .                           \tag{P1}
\]
当 $u>1$ 时，$X$ 可逆且 $x_i\ge u-p$。$L$ 在 $B$ 的原始第 0 列上的质量为
$\sigma_{00}=\mathrm{tr}(D(I-C^*X^{-1}C)D^*)=v-\mathrm{tr}(X^{-1}YY^*)$。
因为 $\begin{pmatrix}X&Y\\Y^*&Z\end{pmatrix}\preceq I$，可写 $Y=(I-X)^{1/2}K(I-Z)^{1/2}$，其中 $K$ 为压缩算子。记 $z_1\le z_2$ 为 $Z$ 的特征值，$\phi(t)=1/t-1$，则
\[
 \mathrm{tr}(X^{-1}YY^*)\le\sum_{i=1}^2\phi(x_i)(1-z_i)
 \le \phi(u-p)(1-u+p)+\phi(p)(1-p).
\]
第一个不等式可在两特征基中展开，$|K_{ij}|^2$ 的行列和都至多 1，两组非负权重按同序相配时最大。第二个不等式先将 $z_1+z_2\ge u$ 降至 $u$，按次序把质量移到 $z_2=p$。对 $x_1+x_2=u$，$\phi$ 递减且凸，较大权重乘 $\phi(x_1)$，故最坏值取在 $x_1=u-p,\ x_2=p$。因此
\[
       \sigma_{00}\ge4-\frac1{u-p}-\frac1p,\qquad
       (\sigma+\tau)_{00}=v\ge u .                                    \tag{P2}
\]

记 $Z_0=\sigma+\tau/2$，$M=(2+h/2)/3$，$d=M-\lambda_{\min}(Z_0)$。设 $D$ 为 $d$ 和 $(\sigma_{00}+u)/2-M$ 的较大值。三维无迹偏差用 Cauchy 得
\[
 \mathrm{tr}[\sigma(\sigma+\tau)]
 =\mathrm{tr}Z_0^2-\tfrac14\mathrm{tr}\tau^2
 \ge 3M^2+\tfrac32 D^2-\tfrac14\mathrm{tr}\tau^2 .
\]
(P1) 给出 $\lambda_{\max}(\tau)\le U=\min\{h,(h-l(M-d))/(1-l/2)\}$。若最大特征值不超过 $h/2$，则 $\mathrm{tr}\tau^2\le h^2/2$，否则把其余两个合并。因此
\[
 \mathrm{tr}\tau^2\le\min\{h^2,\ h^2/2+2(U-h/2)_+^2\}.
\]
只用 $h^2$ 的粗界给出 $4/3+2h/3-h^2/6+3d^2/2$，在 $h\in[2-2p,2]$ 上非减。它覆盖 $u\le1$ 或 $d\ge2/5$。`trace_bound` 对 $[1,2p]\times[0,2/5]$ 的 $(u,d)$ 递归闭盒核验，使用 (P2) 的单调下界、$M$ 和 $h$ 的端点及上述两个纯度上界，逐盒严格证得
\[
              \mathrm{tr}[\sigma(\sigma+\tau)]>8p-4+2(3/250).
\]
代回 (P) 矛盾。由此 $p_{\max}(P)>13/18$。

## 5　单乘积的独立回归

令 $t=10447/10000,\ x=((8p-4)t-1)/7=4822/39375$。对满足上述重叠的单位乘积 $q$，同时核验 $0\le x\le1$ 和 $x[1+t(1-p)]\le1+t$。后者来自 $\langle q|(I+tP)^{-1}|q\rangle=1-t\langle q|P|q\rangle/(1+t)$。因此 $M=I+tP-xqq^*\succeq0$，且以 $p$ 代入的 $(\mathrm{tr}M)^2-8\mathrm{tr}(M^2)$ 下界为 $750241/3543750000>0$。由 [Gurvits–Barnum 可分球](https://arxiv.org/abs/quant-ph/0204159) 和加回乘积投影即可。此处特意保留独立回归，四条主结论使用更强的见证证明。
