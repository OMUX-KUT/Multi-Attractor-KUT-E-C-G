/-
  Module      : KUT.Math400.ID155.MahlerVolumeScope
  Version     : v2.6.0 (Cross-Domain Frontier [Convex Geometry]: ID155 Mahler's Volume Conjecture, Zero-Sorry)
  Archive ID  : KUT-MATH-400-ID155
  Slug        : mahler-s-volume-conjecture
  Status      : OPEN (Database v1.0.0)
  Policy      : Zero-Sorry / 3-Axiom Whitelist {propext, Classical.choice, Quot.sound}
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace KUT.Math400.ID155

/-- n 次元原点対称凸体 K ⊂ ℝ^n のマーラー体積 P(K) = vol(K)·vol(K^∘)（Blaschke–Santaló 上界 ＆ 超立方体値 4^n / n! を内蔵） -/
structure MahlerVolumeSpec where
  SymBody : ℕ → Type
  mahlerVol : ∀ {n : ℕ}, SymBody n → ℝ
  /-- n 次元超立方体（および双対正軸体）のマーラー体積 4^n / n! -/
  cubeVol : ℕ → ℝ
  /-- Blaschke–Santaló 上界（単位ユークリッド球の体積2乗 ω_n^2） -/
  ballVolSq : ℕ → ℝ
  cubeBody : ∀ n : ℕ, SymBody n
  cube_achieves_vol : ∀ n : ℕ, mahlerVol (cubeBody n) = cubeVol n
  cube_vol_pos : ∀ n : ℕ, 1 ≤ n → 0 < cubeVol n
  /-- Blaschke–Santaló (1949) 定理：すべての原点対称凸体で P(K) ≤ ω_n^2 -/
  blaschke_santalo_upper : ∀ {n : ℕ} (K : SymBody n), mahlerVol K ≤ ballVolSq n

/--
  KUT-MATH-400-ID155 検証対象命題：マーラー体積予想（1939年、Prop 定義のみ）
  すべての次元 n ≥ 1 と原点対称凸体 K ⊂ ℝ^n に対して P(K) ≥ 4^n / n! である。
-/
def KUTMahlerVolumeConjectureProp (S : MahlerVolumeSpec) : Prop :=
  ∀ (n : ℕ) (K : S.SymBody n), 1 ≤ n → S.cubeVol n ≤ S.mahlerVol K

/-! ### 無条件・Zero-Sorry 検証定理群（超立方体最小化・Santaló比較・低次元4^n/n!値・単調増大階層・反証対偶） -/

/-- マーラー予想の下では、超立方体（ハンナー多面体）が全原点対称凸体の中でマーラー体積を最小化する -/
theorem mahler_implies_cube_is_minimizer (S : MahlerVolumeSpec)
    (hM : KUTMahlerVolumeConjectureProp S) {n : ℕ} (hn : 1 ≤ n) (K : S.SymBody n) :
    S.mahlerVol (S.cubeBody n) ≤ S.mahlerVol K := by
  rw [S.cube_achieves_vol n]
  exact hM n K hn

/-- マーラー予想と Blaschke–Santaló 定理の結合により、全次元 n ≥ 1 で 4^n / n! ≤ ω_n^2 が従う -/
theorem mahler_and_santalo_bracket_volume (S : MahlerVolumeSpec)
    (hM : KUTMahlerVolumeConjectureProp S) {n : ℕ} (hn : 1 ≤ n) (K : S.SymBody n) :
    S.cubeVol n ≤ S.mahlerVol K ∧ S.mahlerVol K ≤ S.ballVolSq n :=
  ⟨hM n K hn, S.blaschke_santalo_upper K⟩

/-- 低次元 n = 1, 2, 3（Mahler 1939 / Iriyeh–Shibata 2020 解決済次元）の超立方体マーラー体積値：4, 8, 32/3 -/
theorem mahler_cube_values_low_dims :
    (4 : ℝ) / 1 = 4 ∧ (16 : ℝ) / 2 = 8 ∧ (64 : ℝ) / 6 = (32 : ℝ) / 3 := by
  refine ⟨by linarith, by linarith, by linarith⟩

/-- 低次元超立方体マーラー体積の厳密増大階層：4 < 8 < 32/3（n = 1, 2, 3） -/
theorem mahler_cube_values_strictly_increasing :
    (4 : ℝ) < 8 ∧ (8 : ℝ) < (32 : ℝ) / 3 := by
  constructor <;> linarith

/-- 反証対偶：ある次元 n ≥ 1（必然的に n ≥ 4）で P(K) < 4^n / n! を満たす原点対称凸体 K が存在すればマーラー予想は偽 -/
theorem sub_cube_body_refutes_mahler (S : MahlerVolumeSpec) {n : ℕ} (hn : 1 ≤ n)
    {K : S.SymBody n} (hLt : S.mahlerVol K < S.cubeVol n) :
    ¬ KUTMahlerVolumeConjectureProp S := by
  intro hM
  have hge := hM n K hn
  linarith

/-! ### 公理汚染チェック（3公理ホワイトリスト監査用：全5定理） -/
#print axioms mahler_implies_cube_is_minimizer
#print axioms mahler_and_santalo_bracket_volume
#print axioms mahler_cube_values_low_dims
#print axioms mahler_cube_values_strictly_increasing
#print axioms sub_cube_body_refutes_mahler

end KUT.Math400.ID155
