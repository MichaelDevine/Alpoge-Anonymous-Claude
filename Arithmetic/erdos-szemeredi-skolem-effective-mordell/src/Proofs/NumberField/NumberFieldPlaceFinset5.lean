module
public import Proofs.NumberField.NumberFieldPlaceMvpoly108

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField

private lemma of_finset_lem_341 {ι R : Type} [Field R] {y : ι → R} {I : Finset ι}
    (h : finsetCardSumDef_4 y I) {c : R} (hc : c ≠ 0) :
    finsetCardSumDef_4 (fun i => c * y i) I := by
  obtain ⟨hcard, aux_sym_8036, hsum, aux_sym_2099⟩ := h
  refine ⟨hcard, fun i hi => mul_ne_zero hc (aux_sym_8036 i hi), ?_, fun J aux_sym_5952 h_step_9750 => ?_⟩
  · rw [← Finset.mul_sum, hsum, mul_zero]
  · rw [← Finset.mul_sum]
    exact mul_ne_zero hc (aux_sym_2099 J aux_sym_5952 h_step_9750)

private lemma of_number_field_place_lem_9 {K : Type} [Field K] [NumberField K]
    {T : Finset (FinitePlace K)} {k : ℕ} {γ : Fin k → Kˣ}
    (hγ : ∀ i, placeFinsetDef_5 T (γ i : K)) (n : Fin k → ℤ) :
    placeFinsetDef_5 T (auxDef_10911 γ n : K) := by
  refine ⟨Units.ne_zero _, fun v aux_sym_6589 => ?_⟩
  simp only [auxDef_10911, Units.coe_prod, Units.val_zpow_eq_zpow_val, map_prod, map_zpow₀]
  exact Finset.prod_eq_one fun i _ => by rw [(hγ i).2 v aux_sym_6589, one_zpow]

private lemma of_number_field_place_lem_23 {K : Type} [Field K] [NumberField K]
    {T : Finset (FinitePlace K)} {u w : Kˣ} (hu : placeFinsetDef_5 T (u : K))
    (hw : placeFinsetDef_5 T (w : K)) : placeFinsetDef_5 T ((u / w : Kˣ) : K) := by
  refine ⟨Units.ne_zero _, fun v aux_sym_6589 => ?_⟩
  rw [Units.val_div_eq_div_val, map_div₀, hu.2 v aux_sym_6589, hw.2 v aux_sym_6589, div_one]

theorem aux_lem_28419 (A : ℕ → ℕ → ℕ) : auxDef_3715 A := by
  intro h_step_11423 h_step_18378 K _ _ d hd T r k a β hβ n hn
  set y : Fin r → K := fun j => a j * (auxDef_10911 (β j) n : K) with hy
  obtain ⟨P, aux_sym_2099, hdisj, hcov⟩ := h_step_11423 K (Fin r) y hn
  refine ⟨P, aux_sym_2099, hdisj, fun j hj => hcov j (mul_ne_zero hj (Units.ne_zero _)), ?_⟩
  intro I hI j₀ aux_sym_1391 j hj
  set x : Fin r → K := fun j' =>
    ((auxDef_10911 (β j') n / auxDef_10911 (β j₀) n : Kˣ) : K) with hx
  have hx₀ : x j₀ = 1 := by simp [hx]
  have h_step_36801 : ∀ j' ∈ I, placeFinsetDef_5 T (x j') := fun j' _ =>
    of_number_field_place_lem_23 (of_number_field_place_lem_9 (hβ j') n)
      (of_number_field_place_lem_9 (hβ j₀) n)
  have hax : (fun j' => a j' * x j') =
      fun j' => ((auxDef_10911 (β j₀) n : K))⁻¹ * y j' := by
    funext j'
    simp only [hx, hy, Units.val_div_eq_div_val]
    ring
  have h_step_40673 : finsetCardSumDef_4 (fun j' => a j' * x j') I := by
    rw [hax]
    exact of_finset_lem_341 (aux_sym_2099 I hI) (inv_ne_zero (Units.ne_zero _))
  exact h_step_18378 K d hd T r a x I j₀ aux_sym_1391 hx₀ h_step_36801 h_step_40673 j hj

end aux_sym_5167.AuxNs191.AuxNs380
