module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace24

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_6479.AuxNs370
open NumberField aux_sym_4157 Filter

variable {U : Ultrafilter ℕ} {J : ℕ → ℝ} {F : ℕ → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]

private def eventuallyDef_8 (U : Ultrafilter ℕ) (J : ℕ → ℝ) (a : ∀ i, F i) : Prop :=
  ∃ C : ℝ, ∀ᶠ i in U, ht (a i) ≤ C * J i

private def subringDef_5 (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)]
    [∀ i, NumberField (F i)] (hL : aux_decl_646) (aux_sym_5952 : ∀ᶠ i in U, 1 ≤ J i) : Subring (∀ i, F i) where
  carrier := {a | eventuallyDef_8 U J a}
  mul_mem' := by
    rintro a b ⟨C, hC⟩ ⟨D, hD⟩
    refine ⟨C + D, ?_⟩
    filter_upwards [hC, hD] with i h_step_38903 h_step_44711
    have := ((hL.1 (F i)).2.2 (a i) (b i)).2.2.1
    simp only [Pi.mul_apply]
    linarith
  one_mem' := ⟨0, Eventually.of_forall fun i => by simp [(hL.1 (F i)).2.1]⟩
  add_mem' := by
    rintro a b ⟨C, hC⟩ ⟨D, hD⟩
    refine ⟨C + D + 1, ?_⟩
    filter_upwards [hC, hD, aux_sym_5952] with i h_step_38903 h_step_44711 hJi
    have := ((hL.1 (F i)).2.2 (a i) (b i)).2.1
    simp only [Pi.add_apply]
    linarith
  zero_mem' := ⟨0, Eventually.of_forall fun i => by simp [(hL.1 (F i)).1]⟩
  neg_mem' := by
    rintro a ⟨C, hC⟩
    refine ⟨C, ?_⟩
    filter_upwards [hC] with i h_step_38903
    simpa [((hL.1 (F i)).2.2 (a i) (a i)).2.2.2.1] using h_step_38903

private def idealDef_48 (hL : aux_decl_646) (aux_sym_5952 : ∀ᶠ i in U, 1 ≤ J i) : Ideal (subringDef_5 U J F hL aux_sym_5952) where
  carrier := {a | ∀ᶠ i in U, (a : ∀ i, F i) i = 0}
  add_mem' := by
    intro a b ha hb
    filter_upwards [ha, hb] with i hai aux_sym_6026
    simp [hai, aux_sym_6026]
  zero_mem' := Eventually.of_forall fun i => by simp
  smul_mem' := by
    intro c a ha
    filter_upwards [ha] with i hai
    simp [hai]

private lemma eventually_iff_lem_23 {hL : aux_decl_646} {aux_sym_5952 : ∀ᶠ i in U, 1 ≤ J i} (a : subringDef_5 U J F hL aux_sym_5952) :
    a ∈ idealDef_48 (F := F) hL aux_sym_5952 ↔ ∀ᶠ i in U, (a : ∀ i, F i) i = 0 := Iff.rfl

private lemma of_eventually_lem_3 (hL : aux_decl_646) (aux_sym_5952 : ∀ᶠ i in U, 1 ≤ J i) :
    IsField (subringDef_5 U J F hL aux_sym_5952 ⧸ idealDef_48 (F := F) hL aux_sym_5952) where
  exists_pair_ne := by
    refine ⟨0, 1, Ideal.Quotient.zero_ne_one_iff.mpr ((Ideal.ne_top_iff_one _).mpr fun h => ?_)⟩
    obtain ⟨i, hi⟩ := ((eventually_iff_lem_23 _).mp h).exists
    exact one_ne_zero (α := F i) (by simpa using hi)
  mul_comm := mul_comm
  mul_inv_cancel := by
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hna : ∀ᶠ i in U, (a : ∀ i, F i) i ≠ 0 := by
      refine Ultrafilter.eventually_not.mpr fun h => hx ?_
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ((eventually_iff_lem_23 a).mpr h)
    obtain ⟨C, hC⟩ := a.2
    have hb : eventuallyDef_8 U J (fun i => ((a : ∀ i, F i) i)⁻¹) := by
      refine ⟨C, ?_⟩
      filter_upwards [hC] with i h_step_38903
      rw [((hL.1 (F i)).2.2 ((a : ∀ i, F i) i) 0).2.2.2.2]
      exact h_step_38903
    refine ⟨Ideal.Quotient.mk _ ⟨_, hb⟩, ?_⟩
    rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq, eventually_iff_lem_23]
    filter_upwards [hna] with i hi
    simp [hi]

private def idealEventuallyDef (hL : aux_decl_646) (aux_sym_5952 : ∀ᶠ i in U, 1 ≤ J i) (i : ℕ)
    (x : subringDef_5 U J F hL aux_sym_5952 ⧸ idealDef_48 (F := F) hL aux_sym_5952) : F i :=
  ((Ideal.Quotient.mk_surjective x).choose : ∀ i, F i) i

private lemma ideal_eventually_eq_lem (hL : aux_decl_646) (aux_sym_5952 : ∀ᶠ i in U, 1 ≤ J i) (a : subringDef_5 U J F hL aux_sym_5952) :
    ∀ᶠ i in U, idealEventuallyDef hL aux_sym_5952 i (Ideal.Quotient.mk _ a) = (a : ∀ i, F i) i := by
  have h := (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk (idealDef_48 (F := F) hL aux_sym_5952) a)).choose_spec
  rw [Ideal.Quotient.eq, eventually_iff_lem_23] at h
  filter_upwards [h] with i hi
  exact sub_eq_zero.mp (by simpa [idealEventuallyDef] using hi)

theorem aux_lem_10791 : auxDef_384 := by
  intro hL U J F _ _ aux_sym_5952
  have h1 : ∀ᶠ i in U, (1 : ℝ) ≤ J i := aux_sym_5952.eventually_ge_atTop 1
  have hmax : (idealDef_48 (U := U) (F := F) hL h1).IsMaximal :=
    Ideal.Quotient.maximal_of_isField _ (of_eventually_lem_3 hL h1)
  letI : Field (subringDef_5 U J F hL h1 ⧸ idealDef_48 (F := F) hL h1) := Ideal.Quotient.field _
  haveI : CharZero (subringDef_5 U J F hL h1 ⧸ idealDef_48 (F := F) hL h1) := by
    refine charZero_of_inj_zero fun n hn => ?_
    rw [← map_natCast (Ideal.Quotient.mk (idealDef_48 (F := F) hL h1)), Ideal.Quotient.eq_zero_iff_mem, eventually_iff_lem_23] at hn
    obtain ⟨i, hi⟩ := hn.exists
    exact_mod_cast (by simpa using hi : ((n : F i)) = 0)
  refine ⟨AuxNs6563.mk (subringDef_5 U J F hL h1 ⧸ idealDef_48 (F := F) hL h1) (idealEventuallyDef hL h1) ?_ ?_ ?_ ?_ ?_⟩
  · have := ideal_eventually_eq_lem (F := F) hL h1 1
    rw [map_one] at this
    simpa using this
  · intro x y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h := ideal_eventually_eq_lem (F := F) hL h1 (a + b)
    rw [map_add] at h
    filter_upwards [h, ideal_eventually_eq_lem (F := F) hL h1 a, ideal_eventually_eq_lem (F := F) hL h1 b] with i hi ha hb
    rw [hi, ha, hb]
    rfl
  · intro x y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h := ideal_eventually_eq_lem (F := F) hL h1 (a * b)
    rw [map_mul] at h
    filter_upwards [h, ideal_eventually_eq_lem (F := F) hL h1 a, ideal_eventually_eq_lem (F := F) hL h1 b] with i hi ha hb
    rw [hi, ha, hb]
    rfl
  · intro x
    exact (Ideal.Quotient.mk_surjective x).choose.2
  · intro a C ha
    refine ⟨Ideal.Quotient.mk _ ⟨a, C, ha⟩, ?_⟩
    exact ideal_eventually_eq_lem (F := F) hL h1 ⟨a, C, ha⟩

end aux_sym_5167.V.aux_sym_6479.AuxNs370
