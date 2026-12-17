module
public import Proofs.NumberField.NumberFieldPlaceMvpoly108

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField

private lemma of_number_field_place_lem_13 {K : Type} [Field K] [NumberField K]
    {T T' : Finset (FinitePlace K)} (hT : T ⊆ T') {x : K} (hx : placeFinsetDef_5 T x) :
    placeFinsetDef_5 T' x :=
  ⟨hx.1, fun v aux_sym_6589 => hx.2 v fun h => aux_sym_6589 (hT h)⟩

private lemma of_finset_lem_141 {ι K : Type} [Field K] {y z : ι → K} {I : Finset ι}
    {c : K} (hc : c ≠ 0) (hz : ∀ j ∈ I, z j = c * y j) (hy : finsetCardSumDef_4 y I) :
    finsetCardSumDef_4 z I := by
  obtain ⟨hcard, aux_sym_8036, hsum, hsub⟩ := hy
  have aux_sym_5952 : ∀ J ⊆ I, ∑ j ∈ J, z j = c * ∑ j ∈ J, y j := fun J hJI => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => hz j (hJI hj)
  refine ⟨hcard, fun j hj => ?_, ?_, fun J hJI h_step_9750 => ?_⟩
  · rw [hz j hj]
    exact mul_ne_zero hc (aux_sym_8036 j hj)
  · rw [aux_sym_5952 I subset_rfl, hsum, mul_zero]
  · rw [aux_sym_5952 J hJI.subset]
    exact mul_ne_zero hc (hsub J hJI h_step_9750)

private lemma prod_eq_lem_87 {K : Type} [Field K] {k : ℕ} (γ δ : Fin k → Kˣ) (n : Fin k → ℤ) :
    auxDef_10911 γ n / auxDef_10911 δ n = ∏ i, (γ i / δ i) ^ n i := by
  unfold auxDef_10911
  rw [← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ => (div_zpow (γ i) (δ i) (n i)).symm

theorem aux_lem_2066 : auxDef_11539 := by
  classical
  intro h_step_17281 hfinite K _ _ r k a β I j₀ aux_sym_1391
  choose T hT using fun j : Fin r => h_step_17281 K (Fin k) fun i => β j i / β j₀ i
  refine (hfinite K (Finset.univ.biUnion T) r a I j₀ aux_sym_1391).subset ?_
  rintro ρ ⟨n, aux_sym_2099, rfl⟩
  refine ⟨?_, fun j hj => ?_, fun j hj => ?_, ?_⟩
  · simp [finsetDef_98, aux_sym_1391]
  · simp [finsetDef_98, hj]
  · simp only [finsetDef_98, hj, ↓reduceIte, prod_eq_lem_87]
    exact of_number_field_place_lem_13 (Finset.subset_biUnion_of_mem T (Finset.mem_univ j)) (hT j n)
  · refine of_finset_lem_141 (c := ((auxDef_10911 (β j₀) n)⁻¹ : Kˣ)) (Units.ne_zero _)
      (fun j hj => ?_) aux_sym_2099
    simp only [finsetDef_98, hj, ↓reduceIte, Units.val_div_eq_div_val, Units.val_inv_eq_inv_val]
    ring

end aux_sym_5167.AuxNs191.AuxNs380
