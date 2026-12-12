# Mirror Markov

**予想6.1〜6.3の Lean 4 再構成**

Lean で検証済み · 形式証明の公開版 · [公開版 v0.2.0](https://github.com/51mns/Mirror-Markov/releases/tag/v0.2.0) · [English](README.md)

## 英文プレプリント

[PDF](paper/mirror.pdf) · [TeX原稿](paper/mirror.tex) · [反例の検算と再現手順](paper/README.md)

根の安定性と係数正性、最大次数多項式による一意性、原論文v1の固定枝に関する符号の修正を扱います。赤い枝の反例を整数多項式で再現できます。

## 定理の範囲

研究・方針：なしみるく。AI支援で形式化。査読前。
[原論文 v1, §6](https://arxiv.org/html/2602.14802v1#S6) を対象に、当時の証明資料から再構成しました。

- **原文6.1**：固定値5の赤い枝で、印刷された符号の式を両立させられない反例。
- **修正版6.1**：実際の変異符号（青＋、赤−）を使い、固定値が5以上の枝上のすべての正規化式を、
  非負整数係数の同じ多項式が満たす。q=1では元の固定値に戻る。添字は実在する連続した枝の節点を採用。
- **6.2**：固定された元の木の初期節点と全有限経路について、各多項式の0次から最高次までの係数が正。
- **6.3**：固定された元の木で、最大次数の多項式を共有する三つ組は同一。

## 証明と再現

[最終定理の入口](MirrorMarkovFull.lean)・[証明の流れ](RESEARCH-NOTE.md)・
[再現手順](README.md#reproduce)・[検証ログ](VERIFICATION.txt)。

原論文の定義4.1〜4.2で与えられる多項式の変異を対象にしています。
各経路の多項式の存在を示す原論文の定理4.4自体は再証明していません。
この範囲は古典Markov数の一意性とは別です。

## 引用と研究一覧

[引用情報](CITATION.cff) · [AIMath Research](https://github.com/51mns/AIMath-Research) · [Local TP2](https://github.com/51mns/Local-TP2)
