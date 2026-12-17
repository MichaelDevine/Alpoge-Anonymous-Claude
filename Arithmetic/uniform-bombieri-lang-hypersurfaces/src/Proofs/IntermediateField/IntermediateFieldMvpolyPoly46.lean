import Mathlib
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation8
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation14
import Proofs.IntermediateField.IntermediateFieldPolySubmoduleEq2

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.X.AuxNs3452

open Polynomial aux_sym_8266.E

abbrev aux_sym_8288 (z : ℕ) : Type := {i : Fin 10 // i.val < z}

abbrev auxDef_12360 (z : ℕ) : Type := {i : aux_sym_8288 z // i.1.val + 1 < z}

noncomputable def aux_sym_3101 {aux_sym_9700 : Type} [Field aux_sym_9700] (z : ℕ) (η : Fin 10 → aux_sym_9700) :
    MvPolynomial (aux_sym_8288 z) ℤ →ₐ[ℤ] aux_sym_9700 :=
  MvPolynomial.aeval fun i => η i.1

noncomputable def aux_sym_4529 (z : ℕ) : Subring (MvPolynomial (aux_sym_8288 z) ℤ) :=
  (MvPolynomial.rename (R := ℤ) (Subtype.val : auxDef_12360 z → aux_sym_8288 z)).range.toSubring

theorem mvpoly_aeval_mem_of_alg_hom_lem_2 {R aux_sym_9700 ι' S : Type} [CommRing R] [Field aux_sym_9700] [Algebra R aux_sym_9700] [SetLike S aux_sym_9700]
    [SubringClass S aux_sym_9700] (T : S)
    (x : ι' → aux_sym_9700) (hx : ∀ i, x i ∈ T) (p : MvPolynomial ι' R)
    (hC : ∀ r : R, algebraMap R aux_sym_9700 r ∈ T) : MvPolynomial.aeval x p ∈ T := by
  induction p using MvPolynomial.induction_on with
  | C r => rw [MvPolynomial.aeval_C]; exact hC r
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, MvPolynomial.aeval_X]; exact mul_mem hp (hx i)

theorem aux_injective_lem_293 {aux_sym_9700 : Type} [Field aux_sym_9700] [CharZero aux_sym_9700] (z : ℕ) (η : Fin 10 → aux_sym_9700)
    (hAI : AlgebraicIndependent ℚ (fun i : aux_sym_8288 z => η i.1)) : Function.Injective (aux_sym_3101 z η) := by
  intro a b hab
  have h1 := (algebraicIndependent_iff_injective_aeval.1 hAI)
  have h2 : ∀ p : MvPolynomial (aux_sym_8288 z) ℤ,
      aux_sym_3101 z η p = MvPolynomial.aeval (fun i : aux_sym_8288 z => η i.1)
        (MvPolynomial.map (algebraMap ℤ ℚ) p) := fun p => by
    rw [MvPolynomial.aeval_map_algebraMap]; rfl
  rw [h2, h2] at hab
  exact MvPolynomial.map_injective _ (RingHom.injective_int (algebraMap ℤ ℚ)) (h1 hab)

theorem aux_mem_lem_609 {aux_sym_9700 : Type} [Field aux_sym_9700] [CharZero aux_sym_9700] (z : ℕ) (η : Fin 10 → aux_sym_9700) (i : Fin 10)
    (hi : i.val + 1 < z) : η i ∈ intermediateFieldDef_78 z η :=
  IntermediateField.subset_adjoin ℚ _ ⟨i, hi, rfl⟩

theorem mem_of_mvpoly_lem_10 {aux_sym_9700 : Type} [Field aux_sym_9700] [CharZero aux_sym_9700] (z : ℕ) (η : Fin 10 → aux_sym_9700)
    (w : Fin 10) (hw : w.val + 1 = z) (x : MvPolynomial (aux_sym_8288 z) ℤ) :
    aux_sym_3101 z η x ∈ Algebra.adjoin (intermediateFieldDef_78 z η) {η w} := by
  refine mvpoly_aeval_mem_of_alg_hom_lem_2 (R := ℤ) (Algebra.adjoin (intermediateFieldDef_78 z η) {η w}) _ (fun i => ?_) x
    (fun r => by rw [eq_intCast]; exact intCast_mem _ r)
  by_cases hi : i.1.val + 1 < z
  · exact Subalgebra.algebraMap_mem _ (⟨η i.1, aux_mem_lem_609 z η i.1 hi⟩ : intermediateFieldDef_78 z η)
  · have : i.1 = w := Fin.ext (by have := i.2; omega)
    rw [this]; exact Algebra.self_mem_adjoin_singleton _ _

theorem mem_of_mvpoly_lem_76 {aux_sym_9700 : Type} [Field aux_sym_9700] [CharZero aux_sym_9700] (z : ℕ) (η : Fin 10 → aux_sym_9700)
    (d : MvPolynomial (aux_sym_8288 z) ℤ) (hd : d ∈ aux_sym_4529 z) : aux_sym_3101 z η d ∈ intermediateFieldDef_78 z η := by
  have hd' : d ∈ (MvPolynomial.rename (R := ℤ) (Subtype.val : auxDef_12360 z → aux_sym_8288 z)).range := hd
  obtain ⟨d', rfl⟩ := hd'
  rw [aux_sym_3101, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_rename]
  have h1 : ∀ i : auxDef_12360 z, ((fun i : aux_sym_8288 z => η i.1) ∘ Subtype.val) i ∈ intermediateFieldDef_78 z η :=
    fun i => aux_mem_lem_609 z η i.1.1 i.2
  have h2 : ∀ r : ℤ, algebraMap ℤ aux_sym_9700 r ∈ intermediateFieldDef_78 z η := fun r => by
    rw [eq_intCast]; exact intCast_mem _ r
  exact mvpoly_aeval_mem_of_alg_hom_lem_2 (R := ℤ) (S := IntermediateField ℚ aux_sym_9700) (intermediateFieldDef_78 z η) _ h1 d' h2

def auxDef_10794 {aux_sym_9700 : Type} [Field aux_sym_9700] [CharZero aux_sym_9700] (z : ℕ) (η : Fin 10 → aux_sym_9700) : Set aux_sym_9700 :=
  {k | ∃ d ∈ aux_sym_4529 z, ∃ x ∈ aux_sym_4529 z, aux_sym_3101 z η d ≠ 0 ∧ aux_sym_3101 z η x = aux_sym_3101 z η d * k}

noncomputable def auxDef_4397 {aux_sym_9700 : Type} [Field aux_sym_9700] [CharZero aux_sym_9700] (z : ℕ) (η : Fin 10 → aux_sym_9700) :
    IntermediateField ℚ aux_sym_9700 where
  carrier := auxDef_10794 z η
  mul_mem' := by
    rintro a b ⟨d1, aux_sym_1538, x1, hx1, h_step_5507, h1⟩ ⟨d2, aux_sym_5488, aux_sym_9368, hx2, h_step_19546, h2⟩
    refine ⟨d1 * d2, (aux_sym_4529 z).mul_mem aux_sym_1538 aux_sym_5488, x1 * aux_sym_9368, (aux_sym_4529 z).mul_mem hx1 hx2, ?_, ?_⟩
    · rw [map_mul]; exact mul_ne_zero h_step_5507 h_step_19546
    · rw [map_mul, map_mul, h1, h2]; ring
  one_mem' := ⟨1, (aux_sym_4529 z).one_mem, 1, (aux_sym_4529 z).one_mem, by simp, by simp⟩
  add_mem' := by
    rintro a b ⟨d1, aux_sym_1538, x1, hx1, h_step_5507, h1⟩ ⟨d2, aux_sym_5488, aux_sym_9368, hx2, h_step_19546, h2⟩
    refine ⟨d1 * d2, (aux_sym_4529 z).mul_mem aux_sym_1538 aux_sym_5488, x1 * d2 + aux_sym_9368 * d1,
      (aux_sym_4529 z).add_mem ((aux_sym_4529 z).mul_mem hx1 aux_sym_5488) ((aux_sym_4529 z).mul_mem hx2 aux_sym_1538), ?_, ?_⟩
    · rw [map_mul]; exact mul_ne_zero h_step_5507 h_step_19546
    · rw [map_add, map_mul, map_mul, map_mul, h1, h2]; ring
  zero_mem' := ⟨1, (aux_sym_4529 z).one_mem, 0, (aux_sym_4529 z).zero_mem, by simp, by simp⟩
  algebraMap_mem' := by
    intro r
    refine ⟨(r.den : MvPolynomial (aux_sym_8288 z) ℤ), natCast_mem (aux_sym_4529 z) _,
      (r.num : MvPolynomial (aux_sym_8288 z) ℤ), intCast_mem (aux_sym_4529 z) _, ?_, ?_⟩
    · rw [map_natCast]; exact_mod_cast r.den_nz
    · rw [map_natCast, map_intCast, eq_ratCast]
      have hd : (r.den : aux_sym_9700) ≠ 0 := by exact_mod_cast r.den_nz
      rw [Rat.cast_def]
      field_simp
  inv_mem' := by
    rintro k ⟨d, hd, x, hx, aux_sym_6653, h⟩
    by_cases hk : k = 0
    · rw [hk, inv_zero]; exact ⟨1, (aux_sym_4529 z).one_mem, 0, (aux_sym_4529 z).zero_mem, by simp, by simp⟩
    · refine ⟨x, hx, d, hd, ?_, ?_⟩
      · rw [h]; exact mul_ne_zero aux_sym_6653 hk
      · rw [h]; field_simp

theorem aux_ne_zero_lem_583 {aux_sym_9700 : Type} [Field aux_sym_9700] [CharZero aux_sym_9700] (z : ℕ) (η : Fin 10 → aux_sym_9700)
    (k : aux_sym_9700) (hk : k ∈ intermediateFieldDef_78 z η) :
    ∃ d ∈ aux_sym_4529 z, ∃ x ∈ aux_sym_4529 z, aux_sym_3101 z η d ≠ 0 ∧ aux_sym_3101 z η x = aux_sym_3101 z η d * k := by
  have hle : intermediateFieldDef_78 z η ≤ auxDef_4397 z η := by
    rw [intermediateFieldDef_78, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, hi, rfl⟩
    have hi' : i.val + 1 < z := hi
    refine ⟨1, (aux_sym_4529 z).one_mem, MvPolynomial.rename Subtype.val
      (MvPolynomial.X (⟨⟨i, by omega⟩, hi'⟩ : auxDef_12360 z)), ⟨_, rfl⟩, by simp, ?_⟩
    simp [aux_sym_3101]
  exact hle hk

theorem intermediate_field_lem_35 {aux_sym_9700 : Type} [Field aux_sym_9700] [CharZero aux_sym_9700] (z : ℕ) (η : Fin 10 → aux_sym_9700)
    (w : Fin 10) (hw : w.val + 1 = z) (hfin : FiniteDimensional (intermediateFieldDef_16 z η) aux_sym_9700) :
    FiniteDimensional (IntermediateField.adjoin (intermediateFieldDef_78 z η) {η w}) aux_sym_9700 := by
  set E := IntermediateField.adjoin (intermediateFieldDef_78 z η) {η w}
  have hle : intermediateFieldDef_16 z η ≤ E.restrictScalars ℚ := by
    rw [intermediateFieldDef_16, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, hi, rfl⟩
    change η i ∈ E
    by_cases hi' : i.val + 1 < z
    · exact E.algebraMap_mem (⟨η i, aux_mem_lem_609 z η i hi'⟩ : intermediateFieldDef_78 z η)
    · have : i = w := Fin.ext (by simp [auxDef_428] at hi; omega)
      rw [this]; exact IntermediateField.mem_adjoin_simple_self _ _
  let _ := (IntermediateField.inclusion hle).toAlgebra
  have : IsScalarTower (intermediateFieldDef_16 z η) (E.restrictScalars ℚ) aux_sym_9700 := .of_algebraMap_eq' rfl
  have h2 : FiniteDimensional (E.restrictScalars ℚ) aux_sym_9700 :=
    Module.Finite.of_restrictScalars_finite (intermediateFieldDef_16 z η) _ aux_sym_9700
  exact h2


open scoped IntermediateField.algebraAdjoinAdjoin in
theorem mvpoly_of_poly_eval_lem {aux_sym_9700 : Type} [Field aux_sym_9700] [CharZero aux_sym_9700] (z : ℕ) (η : Fin 10 → aux_sym_9700)
    (w : Fin 10) (hw : w.val + 1 = z)
    (hAI : AlgebraicIndependent ℚ (fun i : aux_sym_8288 z => η i.1))
    (hfin : FiniteDimensional (intermediateFieldDef_16 z η) aux_sym_9700)
    (P : (MvPolynomial (aux_sym_8288 z) ℤ)[X]) (hP : Irreducible P) (aux_sym_8921 : 1 ≤ P.natDegree) (φ : aux_sym_9700)
    (hφ : (P.map (aux_sym_3101 z η).toRingHom).eval φ = 0) (N : MvPolynomial (aux_sym_8288 z) ℤ)
    (hN : ∀ (v : AddValuation aux_sym_9700 (WithTop ℤ)) (π : aux_sym_9700),
      aux_sym_8266.G.algHomDef_258 (κ := intermediateFieldDef_78 z η) (η w) v π → 0 < v (aux_sym_3101 z η N) → 0 ≤ v φ) :
    auxDef_12868 z (MvPolynomial.rename Subtype.val N)
      (MvPolynomial.rename Subtype.val P.leadingCoeff) := by
  classical
  let ι : MvPolynomial (aux_sym_8288 z) ℤ →+* Algebra.adjoin (intermediateFieldDef_78 z η) {η w} :=
    (aux_sym_3101 z η).toRingHom.codRestrict _ (mem_of_mvpoly_lem_10 z η w hw)
  have h_step_55741 : ∀ x, ((ι x : Algebra.adjoin (intermediateFieldDef_78 z η) {η w}) : aux_sym_9700) = aux_sym_3101 z η x := fun x => rfl
  have hι : Function.Injective ι := fun a b h =>
    aux_injective_lem_293 z η hAI (by rw [← h_step_55741, ← h_step_55741, h])
  have aux_sym_5944 : ∀ d ∈ (aux_sym_4529 z).toSubmonoid, d ≠ 0 → IsUnit (ι d) := by
    intro d hd aux_sym_6653
    have hmem := mem_of_mvpoly_lem_76 z η d hd
    let k : intermediateFieldDef_78 z η := ⟨aux_sym_3101 z η d, hmem⟩
    have hk : k ≠ 0 := fun h => aux_sym_6653 (aux_injective_lem_293 z η hAI (by
      rw [map_zero]; exact congrArg Subtype.val h))
    refine isUnit_iff_exists_inv.2 ⟨algebraMap (intermediateFieldDef_78 z η) _ k⁻¹, ?_⟩
    apply Subtype.ext
    rw [Subalgebra.coe_mul, h_step_55741, Subalgebra.coe_algebraMap, Subalgebra.coe_one]
    have e : aux_sym_3101 z η d = algebraMap (intermediateFieldDef_78 z η) aux_sym_9700 k := rfl
    rw [e, ← map_mul, mul_inv_cancel₀ hk, map_one]
  have hlift : ∀ a : Algebra.adjoin (intermediateFieldDef_78 z η) {η w},
      ∃ d ∈ (aux_sym_4529 z).toSubmonoid, d ≠ 0 ∧ ∃ x, ι x = ι d * a := by
    have key : ∀ p : Polynomial (intermediateFieldDef_78 z η), ∃ d ∈ aux_sym_4529 z, d ≠ 0 ∧ ∃ x,
        aux_sym_3101 z η x = aux_sym_3101 z η d * Polynomial.aeval (η w) p := by
      intro p
      induction p using Polynomial.induction_on' with
      | add f g hf hg =>
        obtain ⟨d1, h_step_37447, aux_sym_1538, x1, hx1⟩ := hf
        obtain ⟨d2, h_step_9077, aux_sym_5488, aux_sym_9368, hx2⟩ := hg
        refine ⟨d1 * d2, (aux_sym_4529 z).mul_mem h_step_37447 h_step_9077, mul_ne_zero aux_sym_1538 aux_sym_5488, x1 * d2 + aux_sym_9368 * d1, ?_⟩
        rw [map_add, map_mul, map_mul, map_mul, hx1, hx2, map_add]; ring
      | monomial n k =>
        obtain ⟨d, hd, x, hx, aux_sym_6653, h⟩ := aux_ne_zero_lem_583 z η k k.2
        refine ⟨d, hd, fun h0 => aux_sym_6653 (by rw [h0, map_zero]),
          x * MvPolynomial.X ⟨w, by omega⟩ ^ n, ?_⟩
        rw [map_mul, map_pow, h, Polynomial.aeval_monomial]
        simp only [aux_sym_3101, MvPolynomial.aeval_X]
        rw [IntermediateField.algebraMap_apply]
        ring
    rintro ⟨a, ha⟩
    have ha' := ha
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha'
    obtain ⟨p, hp⟩ := ha'
    obtain ⟨d, hd, aux_sym_6653, x, hx⟩ := key p
    refine ⟨d, hd, aux_sym_6653, x, Subtype.ext ?_⟩
    rw [Subalgebra.coe_mul, h_step_55741, h_step_55741, hx]
    exact congrArg _ hp
  have hK := intermediate_field_lem_35 z η w hw hfin
  have hφ' : Polynomial.aeval φ (P.map ι) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    rw [Polynomial.eval_map] at hφ
    exact hφ
  obtain ⟨x, y, d, h_step_29461, aux_sym_6653, hxy⟩ := ne_zero_of_intermediate_field_poly_lem hK _ rfl ι hι (aux_sym_4529 z).toSubmonoid aux_sym_5944
    hlift P hP aux_sym_8921 φ hφ' N (fun v π aux_sym_6589 h_step_54789 => hN v π aux_sym_6589 h_step_54789)
  have h_step_11800 : ∀ p : MvPolynomial (aux_sym_8288 z) ℤ, (MvPolynomial.rename Subtype.val p).vars ⊆ aux_sym_5967 z := by
    intro p i hi
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (MvPolynomial.vars_rename _ p hi)
    simp [aux_sym_5967, j.2]
  refine ⟨MvPolynomial.rename Subtype.val x, MvPolynomial.rename Subtype.val y, h_step_11800 x, h_step_11800 y, ?_, ?_⟩
  · rw [← map_mul, ← map_mul, ← map_add, hxy]
    exact fun h => aux_sym_6653 (MvPolynomial.rename_injective _ Subtype.val_injective (by rw [h, map_zero]))
  · rw [← map_mul, ← map_mul, ← map_add, hxy]
    have hd' : d ∈ (MvPolynomial.rename (R := ℤ) (Subtype.val : auxDef_12360 z → aux_sym_8288 z)).range := h_step_29461
    obtain ⟨d', rfl⟩ := hd'
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_rename]
    intro i hi
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (MvPolynomial.vars_rename _ d' hi)
    simp only [aux_sym_5967, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp]
    have := j.2; omega

end aux_sym_8266.X.AuxNs3452
