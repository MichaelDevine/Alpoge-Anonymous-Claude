module

public import Proofs.Metric.DistNnrealFinset21

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs1824.AuxNs4092

open aux_sym_4249 aux_sym_4249.aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_10207.AuxNs1824
open scoped NNReal

variable {𝔏 : Type*} [aux_sym_7861 𝔏] {X : Type*} [MetricSpace X]

theorem aux_lem_6252 {p q : aux_sym_6440 𝔏} (hp : auxDef_1821 p) (hq : auxDef_1821 q) : auxDef_1821 (p ⊞₂ q) := by
  have h1 := aux_sym_10020.aux_lem_27896 (aux_sym_6440.const (1 : ℝ) : aux_sym_6440 𝔏) p q
  have h2 := aux_sym_10020.aux_lem_27896 (aux_sym_6440.const (-1 : ℝ) : aux_sym_6440 𝔏) p q
  simp only [aux_sym_6440.aux_eq_lem_2372] at h1 h2
  unfold auxDef_1821 at hp hq ⊢
  exact le_antisymm (by linarith) (by linarith)

theorem aux_le_lem_3726 (x y : aux_sym_6440 𝔏) : aux_sym_2804 (x ⊞₂ y) ≤ aux_sym_2804 x + aux_sym_2804 y := by
  have h1 : dist (x ⊞₂ y) x = aux_sym_2804 y := by
    rw [dist_comm]
    exact aux_sym_10020.dist_eq_lem_127 x y
  have h2 := dist_triangle (x ⊞₂ y) x 0
  change dist (x ⊞₂ y) 0 ≤ dist x 0 + aux_sym_2804 y
  linarith

theorem dist_le_lem_281 (S : AuxNs6320 𝔏 X) {Λ : X} (hΛ : Λ ∈ S.AuxStruct50) {y y' x : aux_sym_6440 𝔏} (hy : auxDef_1821 y)
    (hy' : auxDef_1821 y') (hx : auxDef_1821 x) :
    |S.aux_sym_5421 Λ y (S.R Λ x) - S.aux_sym_5421 Λ y' (S.R Λ x)| ≤ dist y y' * aux_sym_2804 x := by
  have hm := S.fld_336 Λ hΛ x hx
  have h := S.aux_sym_2541 _ hm _ (S.fld_853 hΛ) y y' hy hy'
  rw [S.dist_fld_6 Λ hΛ x hx] at h
  have e : S.aux_sym_5421 Λ y (S.R Λ x) - S.aux_sym_5421 Λ y' (S.R Λ x) =
      (S.b y (S.R Λ x) - S.b y' (S.R Λ x)) - (S.b y Λ - S.b y' Λ) := by
    unfold AuxNs6320.aux_sym_5421
    ring
  rw [e]
  exact h

theorem dist_le_lem_374 (S : AuxNs6320 𝔏 X) {Λ : X} (hΛ : Λ ∈ S.AuxStruct50) {y x x' : aux_sym_6440 𝔏} (hy : auxDef_1821 y)
    (hx : auxDef_1821 x) (hx' : auxDef_1821 x') :
    |S.aux_sym_5421 Λ y (S.R Λ x) - S.aux_sym_5421 Λ y (S.R Λ x')| ≤ aux_sym_2804 y * dist x x' := by
  have hm := S.fld_336 Λ hΛ x hx
  have hm' := S.fld_336 Λ hΛ x' hx'
  have h := S.aux_sym_2541 _ hm _ hm' y 0 hy aux_sym_6440.aux_sym_8397
  rw [S.aux_sym_4556 _ hm, S.aux_sym_4556 _ hm', sub_zero, sub_zero] at h
  have hd := S.dist_fld_7 Λ hΛ x x' hx hx'
  have e : S.aux_sym_5421 Λ y (S.R Λ x) - S.aux_sym_5421 Λ y (S.R Λ x') = S.b y (S.R Λ x) - S.b y (S.R Λ x') := by
    unfold AuxNs6320.aux_sym_5421
    ring
  rw [e]
  calc _ ≤ dist y 0 * dist (S.R Λ x) (S.R Λ x') := h
    _ ≤ dist y 0 * dist x x' := mul_le_mul_of_nonneg_left hd dist_nonneg

theorem le_of_dist_nnreal_lem_2 (S : AuxNs6320 𝔏 X) {aux_sym_7570 : Set (aux_sym_6440 𝔏)} {Y : Finset (aux_sym_6440 𝔏)}
    {P : Finset (aux_sym_6440 𝔏 × aux_sym_6440 𝔏)} {e ε κ r r' : ℝ} {Λ : X} (hΛ : Λ ∈ S.AuxStruct50)
    (hst : S.AuxNs99 aux_sym_7570 Y P e ε Λ) (hL : aux_sym_688 Y P r) (aux_sym_1012 : finsetDef_281 Y r' κ aux_sym_7570) {A : ℝ≥0}
    {ρ θ : ℝ} {u₀ u₁ z₁ w₁ z₂ w₂ : aux_sym_6440 𝔏} (h_step_1139 : A • u₀ ∈ Y) (h_step_22970 : auxDef_1821 u₀) (hu₁ : auxDef_1821 u₁)
    (hz₁ : auxDef_1821 z₁) (hw₁ : auxDef_1821 w₁) (hz₂ : z₂ ∈ aux_sym_7570) (hw₂ : auxDef_1821 w₂) (h_step_464 : A • w₂ ∈ aux_sym_7570)
    (hdu : dist u₁ u₀ ≤ θ) (h_step_24935 : dist z₁ z₂ ≤ θ) (h_step_54001 : dist w₁ w₂ ≤ θ) (h_step_13830 : aux_sym_2804 u₀ ≤ ρ)
    (hnz : aux_sym_2804 z₁ ≤ ρ) (h_step_36821 : aux_sym_2804 w₁ ≤ ρ) (he : e + 2 * κ ≤ 1) (hκ : 0 ≤ κ) :
    |S.aux_sym_5421 Λ z₁ (S.R Λ (A • (u₁ ⊞₂ w₁))) - S.aux_sym_5421 Λ z₁ (S.R Λ (A • w₁))| ≤
      2 * (r' + 1) * √(e + 2 * κ) + κ + r' * √(2 * (e + κ)) + A * θ * (6 * ρ + 4 * θ) := by
  have hθ : 0 ≤ θ := dist_nonneg.trans hdu
  have hρ : 0 ≤ ρ := (aux_sym_10020.aux_sym_6881 _).trans h_step_13830
  have hA : (0 : ℝ) ≤ A := A.2
  have h_step_48718 : auxDef_1821 z₂ := (aux_sym_1012 z₂ hz₂).1
  have ha₁ : auxDef_1821 (A • (u₁ ⊞₂ w₁)) := AuxNs6320.of_nnreal_lem_359 (aux_lem_6252 hu₁ hw₁) A
  have hb₁ : auxDef_1821 (A • (u₀ ⊞₂ w₂)) := AuxNs6320.of_nnreal_lem_359 (aux_lem_6252 h_step_22970 hw₂) A
  have hc₁ : auxDef_1821 (A • w₁) := AuxNs6320.of_nnreal_lem_359 hw₁ A
  have hc₂ : auxDef_1821 (A • w₂) := AuxNs6320.of_nnreal_lem_359 hw₂ A
  have h_step_32308 : aux_sym_2804 u₁ ≤ ρ + θ := by
    have := dist_triangle u₁ u₀ 0
    change dist u₀ 0 ≤ ρ at h_step_13830
    change dist u₁ 0 ≤ ρ + θ
    linarith
  have h_step_47455 : aux_sym_2804 z₂ ≤ ρ + θ := by
    have := dist_triangle z₂ z₁ 0
    rw [dist_comm] at h_step_24935
    change dist z₁ 0 ≤ ρ at hnz
    change dist z₂ 0 ≤ ρ + θ
    linarith
  have h_step_23045 : aux_sym_2804 (A • (u₁ ⊞₂ w₁)) ≤ A * (2 * ρ + θ) := by
    rw [aux_sym_10020.aux_eq_lem_14871]
    exact mul_le_mul_of_nonneg_left (by linarith [aux_le_lem_3726 u₁ w₁]) hA
  have h_step_53036 : dist (A • (u₁ ⊞₂ w₁)) (A • (u₀ ⊞₂ w₂)) ≤ A * (2 * θ) := by
    rw [aux_sym_10020.dist_eq_of_nnreal_lem]
    exact mul_le_mul_of_nonneg_left ((aux_sym_10020.dist_lem_19 _ _ _ _).trans (by linarith)) hA
  have hnc : aux_sym_2804 (A • w₁) ≤ A * ρ := by
    rw [aux_sym_10020.aux_eq_lem_14871]
    exact mul_le_mul_of_nonneg_left h_step_36821 hA
  have hdc : dist (A • w₁) (A • w₂) ≤ A * θ := by
    rw [aux_sym_10020.dist_eq_of_nnreal_lem]
    exact mul_le_mul_of_nonneg_left h_step_54001 hA
  have aux_sym_5369 : dist z₁ z₂ * aux_sym_2804 (A • (u₁ ⊞₂ w₁)) ≤ θ * (A * (2 * ρ + θ)) :=
    mul_le_mul h_step_24935 h_step_23045 (aux_sym_10020.aux_sym_6881 _) hθ
  have aux_sym_4354 : aux_sym_2804 z₂ * dist (A • (u₁ ⊞₂ w₁)) (A • (u₀ ⊞₂ w₂)) ≤ (ρ + θ) * (A * (2 * θ)) :=
    mul_le_mul h_step_47455 h_step_53036 dist_nonneg (by linarith)
  have aux_sym_10335 : dist z₁ z₂ * aux_sym_2804 (A • w₁) ≤ θ * (A * ρ) := mul_le_mul h_step_24935 hnc (aux_sym_10020.aux_sym_6881 _) hθ
  have aux_sym_4995 : aux_sym_2804 z₂ * dist (A • w₁) (A • w₂) ≤ (ρ + θ) * (A * θ) :=
    mul_le_mul h_step_47455 hdc dist_nonneg (by linarith)
  have hsum : θ * (A * (2 * ρ + θ)) + (ρ + θ) * (A * (2 * θ)) + θ * (A * ρ) + (ρ + θ) * (A * θ) =
      A * θ * (6 * ρ + 4 * θ) := by ring
  have aux_sym_10280 := dist_le_lem_281 S hΛ hz₁ h_step_48718 ha₁
  have E2 := dist_le_lem_374 S hΛ h_step_48718 ha₁ hb₁
  have aux_sym_2639 := dist_le_lem_281 S hΛ hz₁ h_step_48718 hc₁
  have aux_sym_6929 := dist_le_lem_374 S hΛ h_step_48718 hc₁ hc₂
  have h_step_31071 := AuxNs6320.AuxNs99.drop S hΛ hst hL aux_sym_1012 h_step_1139 h_step_22970 hz₂ hw₂ h_step_464 he hκ
  rw [abs_le] at aux_sym_10280 E2 aux_sym_2639 aux_sym_6929 h_step_31071 ⊢
  constructor <;> linarith [aux_sym_10280.1, aux_sym_10280.2, E2.1, E2.2, aux_sym_2639.1, aux_sym_2639.2, aux_sym_6929.1, aux_sym_6929.2, h_step_31071.1, h_step_31071.2]

end aux_sym_10207.AuxNs1824.AuxNs4092
