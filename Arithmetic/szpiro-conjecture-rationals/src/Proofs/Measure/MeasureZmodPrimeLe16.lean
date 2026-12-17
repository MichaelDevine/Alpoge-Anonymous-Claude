module
public import Proofs.Measure.MeasureZmodEventuallyDefs2
public import Proofs.Measure.MeasurePrimeEventuallyDefs2
public import Proofs.Measure.MeasureZmodEventuallyDefs5
public import Proofs.Measure.MeasureZmodPrimeLe24

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1721
variable [aux_sym_5167.aux_sym_2357.AuxNs34]
open aux_sym_10020
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {s : Sc} {n C₀ : ℕ} (h : aux_sym_5167.aux_sym_2357.aux_sym_25 s n C₀ p)
  {T : AuxStruct14 W n s.lam (aux_sym_5167.aux_sym_2357.aux_sym_36 s)} {j : ℕ} (hj : j < n) {q q' : ℕ} [NeZero q] [NeZero q']
  (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J) {δ : ℝ} {yo : (aux_sym_1797 → ZMod q) → W.M.F} (hS : AuxStruct242 T j δ yo)
  (hP : AuxStruct325 T s j δ q' yo)
  (aux_sym_1480 : ∀ Y : aux_sym_1797 → ZMod q', AuxNs2909 Y →
    ∃ E : aux_sym_1797 → ZMod (p ^ n), AuxNs2909 E ∧ aux_sym_297 (fun ω => E ω ≠ aux_sym_4713 _ (aux_sym_1850 Y) ω) ≤ 2 * s.J⁻¹ ^ 5)
include h hq hS hP aux_sym_1480
theorem _root_.aux_sym_5167.aux_sym_2357.zmod_dist_le_lem_12 {Δ : Type} {X₁ : aux_sym_1797 → ZMod q} {A : aux_sym_1797 → Δ} {Z : aux_sym_1797 → ℤ} (hX : AuxNs2909 X₁) (hi : Indep X₁ A)
    (aux_sym_5944 : auxDef_10189 Z A) {m : ℝ} (hm : ∀ ω, |(Z ω : ℝ)| ≤ m) (aux_sym_1714 : m / q' ≤ s.J⁻¹ ^ 5) :
    ∃ (X : aux_sym_1797 → ZMod q) (E : aux_sym_1797 → ZMod (p ^ n)), AuxNs2909 X ∧ AuxNs2909 E ∧ Indep X (aux_sym_352 E A) ∧ Indep E (aux_sym_352 X₁ A) ∧
      dist (yo (aux_sym_76 X₁ fun ω => p * Z ω) ⊞₂ aux_sym_11024 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam • T.G j (aux_sym_76 E Z))
        (yo X ⊞₂ aux_sym_11024 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam • T.G j (aux_sym_76 E Z)) ≤ 3 * δ + 1 ∧
      dist (yo X₁ ⊞₂ aux_sym_11024 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam • T.G j E) (yo X ⊞₂ aux_sym_11024 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam • T.G j E) ≤ δ := by
  obtain ⟨Y, hY, iY⟩ := aux_lem_9289 (ZMod q') (hX.1.aux_sym_352 hi.2.1)
  obtain ⟨E₀, h_step_35869, aux_sym_8290⟩ := aux_sym_1480 Y hY
  obtain ⟨E, hE, h_step_38355, aux_sym_891⟩ := aux_lem_16378 (V := aux_sym_4713 (p ^ n) (aux_sym_1850 Y)) iY (by aux_lem_18450) h_step_35869
  have hat := aux_sym_891.trans aux_sym_8290
  have h_step_22336 : Indep X₁ (aux_sym_352 (aux_sym_352 E Y) A) := (h_step_38355.aux_lem_58 hi).2
  obtain ⟨h_step_15480, iX⟩ := of_zmod_lem_109 (V := fun ω => -(p * aux_sym_1850 Y ω)) hX h_step_22336 (by aux_lem_18450)
  set X := aux_sym_76 X₁ fun ω => -(p * aux_sym_1850 Y ω) with h_step_47152
  have h_step_25425 : Indep Y A := aux_lem_22720 iY (aux_sym_2975 _ _)
  have h_step_107 : Indep E (aux_sym_352 X₁ A) := aux_lem_28188 h_step_38355 (aux_sym_10186 _ _)
  obtain ⟨h_step_42144, -⟩ := of_zmod_lem_109 hY h_step_25425 aux_sym_5944
  obtain ⟨h_step_52253, -⟩ := of_zmod_lem_109 hE (aux_lem_22720 h_step_107 (aux_sym_2975 _ _)) aux_sym_5944
  have wrap := (aux_le_lem_4354 hY (aux_lem_22720 h_step_25425 aux_sym_5944) hm).trans aux_sym_1714
  obtain ⟨aux_sym_4813, aux_sym_9858⟩ := h.aux_sym_182 4
  obtain ⟨-, aux_sym_7098⟩ := h.aux_sym_182 3
  have h_step_13597 : auxDef_10189 (aux_sym_76 Y Z) (aux_sym_352 (aux_sym_352 E Y) A) := fun ω ω' e => by
    simp only [aux_sym_352, Prod.mk.injEq] at e
    simp only [aux_sym_76, e.1.2, aux_sym_5944 ω ω' e.2]
  have h_step_4021 : aux_sym_7357 s (aux_sym_76 E Z) (aux_sym_1850 (aux_sym_76 Y Z)) := by
    refine ⟨h_step_52253, (aux_le_lem_2945 hat wrap fun ω h₁ h₂ => not_not.2 ?_).trans (by linarith)⟩
    simp only [aux_sym_4713, not_not] at h₁ h₂ ⊢
    rw [h₂, aux_sym_76, h₁, Int.cast_add]
  have h_step_51496 := hP X (aux_sym_76 Y Z) (aux_sym_76 E Z) (aux_lem_10183 h_step_15480 h_step_42144 (aux_lem_22720 iX h_step_13597)) h_step_4021
  have h_step_30883 := hP X Y E (aux_lem_10183 h_step_15480 hY (aux_lem_22720 iX (by aux_lem_18450))) ⟨hE, hat.trans (by linarith)⟩
  have back : (aux_sym_76 X fun ω => p * aux_sym_1850 Y ω) = X₁ := funext fun ω => by simp [h_step_47152, aux_sym_76]
  rw [back] at h_step_30883
  refine ⟨X, E, h_step_15480, hE, aux_lem_22720 iX (by aux_lem_18450), h_step_107, ?_, h_step_30883⟩
  have u₁ := (of_zmod_lem_109 (V := fun ω => p * Z ω) hX hi fun ω ω' e => by simp only [aux_sym_5944 ω ω' e]).1
  have aux_sym_2424 := (of_zmod_lem_109 (V := fun ω => p * aux_sym_1850 (aux_sym_76 Y Z) ω) h_step_15480 iX fun ω ω' e => by
    simp only [aux_sym_1850, h_step_13597 ω ω' e]).1
  have up := aux_sym_3679 h.aux_le_lem_2037 hq hS.eqv hS.up u₁ aux_sym_2424 ((aux_le_lem_3747 fun ω aux_sym_8036 hw => aux_sym_8036 (by
    simp only [aux_sym_76, h_step_47152] at hw ⊢
    rw [hw]; push_cast; ring)).trans (wrap.trans (by linarith)))
  have := h.aux_le_lem_2674 h.aux_le_lem_9615.2
  have := dist_lem_17 (yo (aux_sym_76 X₁ fun ω => p * Z ω)) (yo (aux_sym_76 X fun ω => p * aux_sym_1850 (aux_sym_76 Y Z) ω))
    (aux_sym_11024 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam • T.G j (aux_sym_76 E Z))
  linarith [dist_triangle (yo (aux_sym_76 X₁ fun ω => p * Z ω) ⊞₂ aux_sym_11024 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam • T.G j (aux_sym_76 E Z))
    (yo (aux_sym_76 X fun ω => p * aux_sym_1850 (aux_sym_76 Y Z) ω) ⊞₂ aux_sym_11024 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam • T.G j (aux_sym_76 E Z))
    (yo X ⊞₂ aux_sym_11024 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam • T.G j (aux_sym_76 E Z))]
include hj
theorem _root_.aux_sym_5167.aux_sym_2357.dist_le_of_zmod_lem_15 {m : ℝ} (aux_sym_1714 : m / q' ≤ s.J⁻¹ ^ 5) {X₁ : aux_sym_1797 → ZMod q} {V : aux_sym_1797 → ℤ} (hX : AuxNs2909 X₁) (hi : Indep X₁ V)
    (hV : ∀ ω, (p : ℤ) ^ (j + 1) ∣ V ω ∧ |(V ω : ℝ)| ≤ m) : dist (yo (aux_sym_76 X₁ V)) (yo X₁) ≤ 4 * δ + 1 := by
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have div : ∀ ω, (p : ℤ) * (V ω / p) = V ω := fun ω =>
    Int.mul_ediv_cancel' ((dvd_pow_self _ j.succ_ne_zero).trans (hV ω).1)
  have small : ∀ ω, |((V ω / p : ℤ) : ℝ)| ≤ m := fun ω => by
    refine le_trans ?_ (hV ω).2
    exact_mod_cast Int.abs_ediv_le_abs _ _
  have h_step_6602 : auxDef_10189 (fun ω => V ω / p) V := by aux_lem_18450
  obtain ⟨X, E, -, aux_sym_1326, -, h_step_38355, d₁, d₀⟩ := aux_sym_5167.aux_sym_2357.zmod_dist_le_lem_12 h hq hS hP aux_sym_1480 hX hi h_step_6602 small aux_sym_1714
  have aux_sym_1626 : T.G j (aux_sym_76 E fun ω => V ω / p) = T.G j E := by
    refine T.zmod_fld_2 j hj.le _ _ (of_zmod_lem_109 aux_sym_1326 (aux_lem_22720 h_step_38355 (aux_sym_2975 _ _)) h_step_6602).1 aux_sym_1326 fun ω => ?_
    have : (p : ℤ) ^ j ∣ V ω / p := by
      rw [← mul_dvd_mul_iff_left hp, div, ← pow_succ']
      exact (hV ω).1
    simpa [aux_sym_76] using (Int.castRingHom (ZMod (p ^ n))).map_dvd this
  simp only [aux_sym_1626, div] at d₁
  have aux_sym_2841 := T.aux_sym_10068 j hj.le
  have cancel := (dist_eq_lem_62 h_step_38355 ((aux_sym_2841.aux_sym_3123 E aux_sym_1326).smul (aux_sym_11024 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam)) (of_nnreal_lem_320 aux_sym_2841.eqv aux_sym_1326 (aux_lem_22342 _) _)
    ((hS.eqv.aux_sym_35 (of_zmod_lem_109 hX hi (aux_lem_22342 V)).1).mono (by aux_lem_18450)) ((hS.eqv.aux_sym_35 hX).mono (aux_sym_10186 _ _))).1
  rw [← cancel, aux_sym_7494 _ (yo (aux_sym_76 X₁ V)), aux_sym_7494 _ (yo X₁)]
  linarith [dist_triangle_right (yo (aux_sym_76 X₁ V) ⊞₂ aux_sym_11024 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam • T.G j E) (yo X₁ ⊞₂ aux_sym_11024 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam • T.G j E)
    (yo X ⊞₂ aux_sym_11024 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam • T.G j E)]
theorem _root_.aux_sym_5167.aux_sym_2357.dist_le_of_zmod_lem_21 (aux_sym_1714 : (p : ℝ) ^ n / q' ≤ s.J⁻¹ ^ 5) {X₁ : aux_sym_1797 → ZMod q} {E' : aux_sym_1797 → ZMod (p ^ n)}
    (hu : AuxNs2909 (aux_sym_352 X₁ E')) : dist (yo (aux_sym_76 X₁ fun ω => -(p * aux_sym_1850 E' ω)) ⊞₂ aux_sym_11024 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam • T.G j E')
      (yo X₁ ⊞₂ aux_sym_11024 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam • T.G j E') ≤ 4 * δ + 1 := by
  obtain ⟨hX, h_step_8013, hi⟩ := aux_sym_3104.1 hu
  have h_step_6602 : auxDef_10189 (fun ω => -aux_sym_1850 E' ω) E' := by aux_lem_18450
  obtain ⟨X, E, h_step_15480, aux_sym_1326, iX, h_step_38355, d₁, d₀⟩ := aux_sym_5167.aux_sym_2357.zmod_dist_le_lem_12 h hq hS hP aux_sym_1480 hX hi h_step_6602
    (m := (p : ℝ) ^ n) (fun ω => by simpa using le_of_zmod_lem_42 E' ω) aux_sym_1714
  simp only [mul_neg] at d₁
  set R := aux_sym_11024 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam
  have aux_sym_2841 := T.aux_sym_10068 j hj.le
  have h_step_30314 : Indep E E' := aux_lem_22720 h_step_38355 (aux_sym_2975 _ _)
  obtain ⟨uD, aux_sym_10537⟩ := of_zmod_lem_109 aux_sym_1326 h_step_30314 h_step_6602
  have h_step_2443 : ∀ {L}, AuxNs2909 L → AuxNs3846 (R • T.G j L) := fun hL => (aux_sym_2841.aux_sym_3123 _ hL).smul R
  have aux_sym_6904 : ∀ {L}, AuxNs2909 L → aux_sym_34 L (R • T.G j L) := fun hL => of_nnreal_lem_320 aux_sym_2841.eqv hL (aux_lem_22342 _) R
  have flat : R • T.G j (aux_sym_76 E fun ω => -aux_sym_1850 E' ω) ⊞₂ R • T.G j E' = R • T.G j E ⊞₂ R • T.G j E' := by
    have := T.fld_1174 j hj.le _ _ (aux_lem_10183 uD h_step_8013 aux_sym_10537)
    rw [show (fun ω => aux_sym_76 E (fun ω => -aux_sym_1850 E' ω) ω + E' ω) = E from funext fun ω => by simp [aux_sym_76, zmod_eq_lem_6]] at this
    rw [← aux_sym_7451, ← aux_sym_7451, this]
  have move : ∀ {X₂ : aux_sym_1797 → ZMod q}, AuxNs2909 X₂ → Indep E (aux_sym_352 X₂ E') →
      (yo X₂ ⊞₂ R • T.G j (aux_sym_76 E fun ω => -aux_sym_1850 E' ω)) ⊞₂ R • T.G j E' = R • T.G j E ⊞₂ (yo X₂ ⊞₂ R • T.G j E') ∧
      (yo X₂ ⊞₂ R • T.G j E) ⊞₂ R • T.G j E' = R • T.G j E ⊞₂ (yo X₂ ⊞₂ R • T.G j E') := fun {X₂} aux_sym_2424 i₂ => by
    have aux_sym_10730 := (hS.eqv.aux_sym_35 aux_sym_2424).mono (aux_sym_10186 X₂ E')
    have fb := (aux_sym_6904 h_step_8013).mono (aux_sym_2975 X₂ E')
    have i₃ := (of_zmod_lem_109 aux_sym_1326 i₂ (aux_lem_5839 h_step_6602 (aux_sym_2975 _ _))).2
    constructor
    · rw [aux_sym_7494 (yo X₂), ← (dist_eq_lem_62 i₃ (h_step_2443 uD) (aux_sym_6904 uD) aux_sym_10730 fb).2, aux_eq_lem_14527 i₃ (h_step_2443 uD) (aux_sym_6904 uD) aux_sym_10730 fb, flat,
        aux_eq_lem_14527 i₂ (h_step_2443 aux_sym_1326) (aux_sym_6904 aux_sym_1326) aux_sym_10730 fb]
    · rw [aux_sym_7494 (yo X₂), ← (dist_eq_lem_62 i₂ (h_step_2443 aux_sym_1326) (aux_sym_6904 aux_sym_1326) aux_sym_10730 fb).2]
  have u₁ := (of_zmod_lem_109 (V := fun ω => -(p * aux_sym_1850 E' ω)) hX hi (by aux_lem_18450)).1
  have i₁ : Indep E (aux_sym_352 (aux_sym_76 X₁ fun ω => -(p * aux_sym_1850 E' ω)) E') := aux_lem_22720 h_step_38355 (by aux_lem_18450)
  have h_step_28884 : Indep E (aux_sym_352 X E') := (iX.aux_lem_58 h_step_30314).2
  have e₁ := (dist_lem_17 _ _ (R • T.G j E')).trans d₁
  have e₀ := (dist_lem_17 _ _ (R • T.G j E')).trans d₀
  rw [(move u₁ i₁).1, (move h_step_15480 h_step_28884).1] at e₁
  rw [(move hX h_step_38355).2, (move h_step_15480 h_step_28884).2] at e₀
  have fb := (aux_sym_6904 h_step_8013).mono (aux_sym_2975 X₁ E')
  rw [← (dist_eq_lem_62 h_step_38355 (h_step_2443 aux_sym_1326) (aux_sym_6904 aux_sym_1326) (aux_sym_459 ((hS.eqv.aux_sym_35 u₁).mono (by aux_lem_18450)) fb)
    (aux_sym_459 ((hS.eqv.aux_sym_35 hX).mono (aux_sym_10186 _ _)) fb)).1]
  exact (dist_triangle_right _ _ _).trans ((add_le_add e₁ e₀).trans_eq (by ring))
end aux_sym_4249.aux_sym_1256.AuxNs1721
