import Proofs.ArtinGalois.EffectiveFormCoreArithmeticNs156

noncomputable section
namespace Arithmetic2.EffectiveForm.CoreArithmeticNs3548
open CoreArithmeticNs3662
open scoped NNReal Classical IntermediateField

section Ord
variable (CoreArithmeticNs2082 : LinearRecurrenceNs64) {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] (P : Place k F)
include CoreArithmeticNs2082

theorem artin_galois_eq_zero_lem_10 : P.nat_deg_exists_lem 1 = 0 := by
  have := CoreArithmeticNs2082.val_fld_270 k F P 1 one_ne_zero
  rwa [map_one] at this

theorem artin_galois_ne_zero_lem_4 {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : P.nat_deg_exists_lem (a * b) = P.nat_deg_exists_lem a + P.nat_deg_exists_lem b :=
  CoreArithmeticNs2082.val_eq_lem_308 k F P a b ha hb

theorem artin_galois_eq_lem_18 {a : F} (ha : a ≠ 0) (n : ℕ) : P.nat_deg_exists_lem (a ^ n) = n * P.nat_deg_exists_lem a := by
  induction n with
  | zero => rw [pow_zero, artin_galois_eq_zero_lem_10 CoreArithmeticNs2082 P]; simp
  | succ n ih =>
    rw [pow_succ, artin_galois_ne_zero_lem_4 CoreArithmeticNs2082 P (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem artin_galois_eq_lem_9850 {a : F} (ha : a ≠ 0) : P.nat_deg_exists_lem a⁻¹ = -P.nat_deg_exists_lem a := by
  have := artin_galois_ne_zero_lem_4 CoreArithmeticNs2082 P ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, artin_galois_eq_zero_lem_10 CoreArithmeticNs2082 P] at this
  linarith

theorem sum_prod_ne_zero_lem_10 {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : P.nat_deg_exists_lem (a / b) = P.nat_deg_exists_lem a - P.nat_deg_exists_lem b := by
  rw [div_eq_mul_inv, artin_galois_ne_zero_lem_4 CoreArithmeticNs2082 P ha (inv_ne_zero hb), artin_galois_eq_lem_9850 CoreArithmeticNs2082 P hb]
  ring

end Ord

section Div
variable {k F : Type} [Field k] [Field F] [Algebra k F] {r : ℕ}

def nz (a : Fin r → F) : Finset (Fin r) :=
  @Finset.filter _ (fun i => a i ≠ 0) (fun _ => Classical.propDecidable _) Finset.univ

theorem artin_galois_iff_lem_468 {a : Fin r → F} {i : Fin r} : i ∈ nz a ↔ a i ≠ 0 := by
  simp only [nz, Finset.mem_filter, Finset.mem_univ, true_and]

def artinGaloisDef_498 (a : Fin r → F) (h : ∃ i, a i ≠ 0) (P : Place k F) : ℤ :=
  (nz a).sup' (let ⟨i, hi⟩ := h; ⟨i, artin_galois_iff_lem_468.2 hi⟩) fun i => -P.nat_deg_exists_lem (a i)

theorem artin_galois_le_lem_2886 (a : Fin r → F) (h) (P : Place k F) {i : Fin r} (hi : a i ≠ 0) :
    -P.nat_deg_exists_lem (a i) ≤ artinGaloisDef_498 a h P :=
  Finset.le_sup' (fun i => -P.nat_deg_exists_lem (a i)) (artin_galois_iff_lem_468.2 hi)

theorem artin_galois_le_lem_260 (a : Fin r → F) (h) (P : Place k F) {m : ℤ} (hm : ∀ i, a i ≠ 0 → -P.nat_deg_exists_lem (a i) ≤ m) :
    artinGaloisDef_498 a h P ≤ m :=
  Finset.sup'_le _ _ fun i hi => hm i (artin_galois_iff_lem_468.1 hi)

theorem supp_prop_lem_4 (CoreArithmeticNs2082 : LinearRecurrenceNs64) [MatrixLinearNs232 k F] (a : Fin r → F) (h) :
    (Function.support (artinGaloisDef_498 (k := k) a h)).Finite := by
  have hfin : ∀ i : Fin r, {P : Place k F | a i ≠ 0 ∧ P.nat_deg_exists_lem (a i) ≠ 0}.Finite := fun i => by
    by_cases hi : a i = 0
    · exact Set.finite_empty.subset fun P hP => absurd hi hP.1
    · exact (CoreArithmeticNs2082.val_fld_6160 k F (a i) hi).subset fun P hP => hP.2
  refine (Set.finite_iUnion hfin).subset fun P hP => ?_
  rw [Set.mem_iUnion]
  by_contra hno
  have hz : ∀ i, a i ≠ 0 → P.nat_deg_exists_lem (a i) = 0 := fun i hi => by
    by_contra h'
    exact hno ⟨i, show a i ≠ 0 ∧ P.nat_deg_exists_lem (a i) ≠ 0 from ⟨hi, h'⟩⟩
  apply hP
  obtain ⟨i0, h_step_hyp_4400⟩ := id h
  apply le_antisymm
  · exact artin_galois_le_lem_260 a h P fun i hi => by rw [hz i hi]; simp
  · have := artin_galois_le_lem_2886 a h P h_step_hyp_4400
    rw [hz i0 h_step_hyp_4400] at this
    simpa using this

theorem supp_sum_mem_lem_62 {α : Type} (D : α →₀ ℤ) {S : Finset α} (h : D.support ⊆ S) :
    (D.sum fun _ n => n) = ∑ P ∈ S, D P :=
  Finsupp.sum_of_support_subset D h _ fun _ _ => rfl

theorem artin_galois_eq_lem_1320 {α : Type} (D : α →₀ ℤ) :
    ∃ ψ : α →₀ ℝ, (∀ P, ψ P = (D P : ℝ)) ∧ ψ.sum (fun _ x => x) = ((D.sum fun _ n => n : ℤ) : ℝ) :=
  ⟨Finsupp.mapRange (Int.cast : ℤ → ℝ) Int.cast_zero D, fun P => Finsupp.mapRange_apply ..,
    by rw [Finsupp.sum_mapRange_index (fun _ => rfl)]; simp only [Finsupp.sum, Int.cast_sum]⟩

end Div

theorem supp_lt_lem_16 {Ω : Type} [Field Ω] (b : Valuation Ω ℝ≥0) {a : Ω} (h : a ≠ 0) : 0 < (b a : ℝ) :=
  NNReal.coe_pos.2 (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff b).2 h))

section Height
variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

def IsLogExistsPred8 : CoreArithmeticNs172 L t := ⟨⊥, inferInstance⟩

theorem log_eq_lem_28 (IsExpNormAbsExistsPred2 : ArtinGaloisStruct332 L t) (N : CoreArithmeticNs172 L t) (π : ArtinGaloisDefsNs6 L t → Place L N.1)
    (h_step_hyp_30152 : ∀ b (a : N.1), matrixLinearDef_900 (b.1 a) = (π b).nat_deg_exists_lem a * b.tensor_liouville_prop_lem_2 N) {r : ℕ} (a : Fin r → N.1)
    (h : ∃ i, a i ≠ 0) (b : ArtinGaloisDefsNs6 L t) :
    Real.log (⨆ i, (b.1 (a i : Ω) : ℝ)) = (artinGaloisDef_498 a h (π b) : ℝ) * b.tensor_liouville_prop_lem_2 N := by
  obtain ⟨hu, -, -⟩ := IsExpNormAbsExistsPred2.deriv_norm_eventually_lem N b
  obtain ⟨ideal_zmod_eventually_lem, h_eq_hyp_8402⟩ := id h
  haveI : Nonempty (Fin r) := ⟨ideal_zmod_eventually_lem⟩
  obtain ⟨i, hi⟩ : ∃ i, (b.1 (a i : Ω) : ℝ) = ⨆ i, (b.1 (a i : Ω) : ℝ) := exists_eq_ciSup_of_finite
  have coeff_ne_zero_of_val_lem : ∀ j, a j ≠ 0 → (a j : Ω) ≠ 0 := fun j hj h0 => hj (Subtype.ext h0)
  have hpos : ∀ j, a j ≠ 0 → 0 < (b.1 (a j : Ω) : ℝ) := fun j hj => supp_lt_lem_16 b.1 (coeff_ne_zero_of_val_lem j hj)
  have hmax : ∀ j, (b.1 (a j : Ω) : ℝ) ≤ b.1 (a i : Ω) := fun j => by
    rw [hi]
    exact le_ciSup (f := fun j => (b.1 (a j : Ω) : ℝ)) (Set.finite_range _).bddAbove j
  have hai : a i ≠ 0 := by
    intro h0
    have := (hpos ideal_zmod_eventually_lem h_eq_hyp_8402).trans_le (hmax ideal_zmod_eventually_lem)
    rw [h0] at this
    simp at this
  have diff_on_diff_exists_lem_8 : ∀ j, a j ≠ 0 → Real.log (b.1 (a j : Ω) : ℝ) = -((π b).nat_deg_exists_lem (a j) : ℝ) * b.tensor_liouville_prop_lem_2 N :=
    fun j _ => by
      have := h_step_hyp_30152 b (a j)
      unfold matrixLinearDef_900 at this
      linarith
  rw [← hi, diff_on_diff_exists_lem_8 i hai]
  have hD : artinGaloisDef_498 a h (π b) = -(π b).nat_deg_exists_lem (a i) := by
    apply le_antisymm
    · apply artin_galois_le_lem_260
      intro j hj
      have h1 := Real.log_le_log (hpos j hj) (hmax j)
      rw [diff_on_diff_exists_lem_8 j hj, diff_on_diff_exists_lem_8 i hai] at h1
      have h2 : -((π b).nat_deg_exists_lem (a j) : ℝ) ≤ -((π b).nat_deg_exists_lem (a i) : ℝ) := le_of_mul_le_mul_right h1 hu
      exact_mod_cast h2
    · exact artin_galois_le_lem_2886 a h (π b) hai
  rw [hD]
  push_cast
  ring

end Height

end CoreArithmeticNs3548
end Arithmetic2.EffectiveForm
