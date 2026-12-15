module
public import Proofs.PolynomialRings.WittSubspaceNs58LogLePred30

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs1664.WittSubspaceNs58
open NumberField AbcStatement Filter

variable {U : Ultrafilter ℕ} {J : ℕ → ℝ} {F : ℕ → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]

private def IsTensorLiouvilleEventuallyPred2 (U : Ultrafilter ℕ) (J : ℕ → ℝ) (a : ∀ i, F i) : Prop :=
  ∃ C : ℝ, ∀ᶠ i in U, ht (a i) ≤ C * J i

private def wittSubspaceDef_80 (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)]
    [∀ i, NumberField (F i)] (hL : IsLogLePred30) (matrix_eq_zero_lem_168 : ∀ᶠ i in U, 1 ≤ J i) : Subring (∀ i, F i) where
  carrier := {a | IsTensorLiouvilleEventuallyPred2 U J a}
  mul_mem' := by
    rintro a b ⟨C, hC⟩ ⟨D, hD⟩
    refine ⟨C + D, ?_⟩
    filter_upwards [hC, hD] with i h_step_hyp_44032 h_le_hyp_12454
    have := ((hL.1 (F i)).2.2 (a i) (b i)).2.2.1
    simp only [Pi.mul_apply]
    linarith
  one_mem' := ⟨0, Eventually.of_forall fun i => by simp [(hL.1 (F i)).2.1]⟩
  add_mem' := by
    rintro a b ⟨C, hC⟩ ⟨D, hD⟩
    refine ⟨C + D + 1, ?_⟩
    filter_upwards [hC, hD, matrix_eq_zero_lem_168] with i h_step_hyp_44032 h_le_hyp_12454 hJi
    have := ((hL.1 (F i)).2.2 (a i) (b i)).2.1
    simp only [Pi.add_apply]
    linarith
  zero_mem' := ⟨0, Eventually.of_forall fun i => by simp [(hL.1 (F i)).1]⟩
  neg_mem' := by
    rintro a ⟨C, hC⟩
    refine ⟨C, ?_⟩
    filter_upwards [hC] with i h_step_hyp_44032
    simpa [((hL.1 (F i)).2.2 (a i) (a i)).2.2.2.1] using h_step_hyp_44032

private def mvpolyPolyIdealDef_90 (hL : IsLogLePred30) (matrix_eq_zero_lem_168 : ∀ᶠ i in U, 1 ≤ J i) : Ideal (wittSubspaceDef_80 U J F hL matrix_eq_zero_lem_168) where
  carrier := {a | ∀ᶠ i in U, (a : ∀ i, F i) i = 0}
  add_mem' := by
    intro a b ha hb
    filter_upwards [ha, hb] with i hai matrix_linear_eq_lem_7622
    simp [hai, matrix_linear_eq_lem_7622]
  zero_mem' := Eventually.of_forall fun i => by simp
  smul_mem' := by
    intro c a ha
    filter_upwards [ha] with i hai
    simp [hai]

private lemma tensor_liouville_iff_lem_68 {hL : IsLogLePred30} {matrix_eq_zero_lem_168 : ∀ᶠ i in U, 1 ≤ J i} (a : wittSubspaceDef_80 U J F hL matrix_eq_zero_lem_168) :
    a ∈ mvpolyPolyIdealDef_90 (F := F) hL matrix_eq_zero_lem_168 ↔ ∀ᶠ i in U, (a : ∀ i, F i) i = 0 := Iff.rfl

private lemma tensor_liouville_prop_lem_84 (hL : IsLogLePred30) (matrix_eq_zero_lem_168 : ∀ᶠ i in U, 1 ≤ J i) :
    IsField (wittSubspaceDef_80 U J F hL matrix_eq_zero_lem_168 ⧸ mvpolyPolyIdealDef_90 (F := F) hL matrix_eq_zero_lem_168) where
  exists_pair_ne := by
    refine ⟨0, 1, Ideal.Quotient.zero_ne_one_iff.mpr ((Ideal.ne_top_iff_one _).mpr fun h => ?_)⟩
    obtain ⟨i, hi⟩ := ((tensor_liouville_iff_lem_68 _).mp h).exists
    exact one_ne_zero (α := F i) (by simpa using hi)
  mul_comm := mul_comm
  mul_inv_cancel := by
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hna : ∀ᶠ i in U, (a : ∀ i, F i) i ≠ 0 := by
      refine Ultrafilter.eventually_not.mpr fun h => hx ?_
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ((tensor_liouville_iff_lem_68 a).mpr h)
    obtain ⟨C, hC⟩ := a.2
    have hb : IsTensorLiouvilleEventuallyPred2 U J (fun i => ((a : ∀ i, F i) i)⁻¹) := by
      refine ⟨C, ?_⟩
      filter_upwards [hC] with i h_step_hyp_44032
      rw [((hL.1 (F i)).2.2 ((a : ∀ i, F i) i) 0).2.2.2.2]
      exact h_step_hyp_44032
    refine ⟨Ideal.Quotient.mk _ ⟨_, hb⟩, ?_⟩
    rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq, tensor_liouville_iff_lem_68]
    filter_upwards [hna] with i hi
    simp [hi]

private def tensorLiouvilleDef_88 (hL : IsLogLePred30) (matrix_eq_zero_lem_168 : ∀ᶠ i in U, 1 ≤ J i) (i : ℕ)
    (x : wittSubspaceDef_80 U J F hL matrix_eq_zero_lem_168 ⧸ mvpolyPolyIdealDef_90 (F := F) hL matrix_eq_zero_lem_168) : F i :=
  ((Ideal.Quotient.mk_surjective x).choose : ∀ i, F i) i

private lemma ideal_eventually_lem_2 (hL : IsLogLePred30) (matrix_eq_zero_lem_168 : ∀ᶠ i in U, 1 ≤ J i) (a : wittSubspaceDef_80 U J F hL matrix_eq_zero_lem_168) :
    ∀ᶠ i in U, tensorLiouvilleDef_88 hL matrix_eq_zero_lem_168 i (Ideal.Quotient.mk _ a) = (a : ∀ i, F i) i := by
  have h := (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk (mvpolyPolyIdealDef_90 (F := F) hL matrix_eq_zero_lem_168) a)).choose_spec
  rw [Ideal.Quotient.eq, tensor_liouville_iff_lem_68] at h
  filter_upwards [h] with i hi
  exact sub_eq_zero.mp (by simpa [tensorLiouvilleDef_88] using hi)

theorem tensor_liouville_eventually_lem_44 : IsPolynomialRingsEqPred20 := by
  intro hL U J F _ _ matrix_eq_zero_lem_168
  have h1 : ∀ᶠ i in U, (1 : ℝ) ≤ J i := matrix_eq_zero_lem_168.eventually_ge_atTop 1
  have hmax : (mvpolyPolyIdealDef_90 (U := U) (F := F) hL h1).IsMaximal :=
    Ideal.Quotient.maximal_of_isField _ (tensor_liouville_prop_lem_84 hL h1)
  letI : Field (wittSubspaceDef_80 U J F hL h1 ⧸ mvpolyPolyIdealDef_90 (F := F) hL h1) := Ideal.Quotient.field _
  haveI : CharZero (wittSubspaceDef_80 U J F hL h1 ⧸ mvpolyPolyIdealDef_90 (F := F) hL h1) := by
    refine charZero_of_inj_zero fun n hn => ?_
    rw [← map_natCast (Ideal.Quotient.mk (mvpolyPolyIdealDef_90 (F := F) hL h1)), Ideal.Quotient.eq_zero_iff_mem, tensor_liouville_iff_lem_68] at hn
    obtain ⟨i, hi⟩ := hn.exists
    exact_mod_cast (by simpa using hi : ((n : F i)) = 0)
  refine ⟨MatrixLinearNs2800.mk (wittSubspaceDef_80 U J F hL h1 ⧸ mvpolyPolyIdealDef_90 (F := F) hL h1) (tensorLiouvilleDef_88 hL h1) ?_ ?_ ?_ ?_ ?_⟩
  · have := ideal_eventually_lem_2 (F := F) hL h1 1
    rw [map_one] at this
    simpa using this
  · intro x y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h := ideal_eventually_lem_2 (F := F) hL h1 (a + b)
    rw [map_add] at h
    filter_upwards [h, ideal_eventually_lem_2 (F := F) hL h1 a, ideal_eventually_lem_2 (F := F) hL h1 b] with i hi ha hb
    rw [hi, ha, hb]
    rfl
  · intro x y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h := ideal_eventually_lem_2 (F := F) hL h1 (a * b)
    rw [map_mul] at h
    filter_upwards [h, ideal_eventually_lem_2 (F := F) hL h1 a, ideal_eventually_lem_2 (F := F) hL h1 b] with i hi ha hb
    rw [hi, ha, hb]
    rfl
  · intro x
    exact (Ideal.Quotient.mk_surjective x).choose.2
  · intro a C ha
    refine ⟨Ideal.Quotient.mk _ ⟨a, C, ha⟩, ?_⟩
    exact ideal_eventually_lem_2 (F := F) hL h1 ⟨a, C, ha⟩

end Arithmetic2.V.MatrixLinearNs1664.WittSubspaceNs58
