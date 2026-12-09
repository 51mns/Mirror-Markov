# Mirror Markov：原文6.1の反例をLeanで検証

**研究・方針：なしみるく。** AI支援で形式化した再構成版です。査読前。

[Bittmann ほかの原論文 v1](https://arxiv.org/html/2602.14802v1#S6) の6.1に印刷された符号では、
固定値5の赤い枝にある2つの三つ組を同時に満たす値がありません。
定義4.1–4.2に沿う4回の変異を係数ごとに検証し、q=2での矛盾をLeanで確認しました。
符号を変えると、この2例は同じ多項式 q(2+3q) と一致します。

- 主結果：[Counterexample61.lean](Counterexample61.lean) の `printed_sign_counterexample` と `no_common_ratio`
- [数値例と式](RESEARCH-NOTE.md)・[再現手順](README.md#reproduce)・[検証ログ](verification.txt)
- 6.2・6.3は補題のみ。6.2の全係数の正値性、6.3の三つ組の一意性、
  6.1修正版の全枝での成立は、この公開版の検証範囲外です。
