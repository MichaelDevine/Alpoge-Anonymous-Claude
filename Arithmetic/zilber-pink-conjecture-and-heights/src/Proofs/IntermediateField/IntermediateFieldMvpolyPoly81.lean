import Mathlib
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation8
import Proofs.MvPolynomial.MvpolyFinsetCoeffEq6
import Proofs.IntermediateField.IntermediateFieldPolyFinrankLe3

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.E

namespace AuxNs5968

open MvPolynomial aux_sym_8266.G

section AuxNs3910

variable {aux_sym_9700 : Type} [Field aux_sym_9700] [CharZero aux_sym_9700]

theorem aux_lem_28381 (z : ℕ) (η : Fin 10 → aux_sym_9700) : CharZero (intermediateFieldDef_78 z η) := inferInstance

noncomputable def intermediateFieldPolyDef (z : ℕ) (η : Fin 10 → aux_sym_9700) (w : Fin 10) :
    Fin 10 → Polynomial (intermediateFieldDef_78 z η) := fun i =>
  if i = w then Polynomial.X else
    if h : i.val + 1 < z then
      Polynomial.C ⟨η i, IntermediateField.subset_adjoin _ _ ⟨i, h, rfl⟩⟩ else 0

theorem poly_le_lem_46 (z : ℕ) (η : Fin 10 → aux_sym_9700) (w : Fin 10) (i : Fin 10) :
    (intermediateFieldPolyDef z η w i).natDegree ≤ 1 := by
  unfold intermediateFieldPolyDef
  split_ifs <;> simp

theorem poly_aeval_eq_of_mvpoly_lem_18 (z : ℕ) (η : Fin 10 → aux_sym_9700) (w : Fin 10) (hw : w.val + 1 = z)
    (b : MvPolynomial (Fin 10) ℤ) (hb : b.vars ⊆ aux_sym_5967 z) :
    Polynomial.aeval (η w) (aeval (intermediateFieldPolyDef z η w) b) = aeval η b := by
  have := hom_congr_vars (f₁ := (Polynomial.aeval (η w)).toRingHom.comp
      (aeval (intermediateFieldPolyDef z η w)).toRingHom) (f₂ := (aeval η).toRingHom) (p₁ := b) (p₂ := b)
    (RingHom.ext_int _ _) ?_ rfl
  · simpa using this
  · intro i hi _
    have hi' : i.val < z := by
      have := hb hi
      simpa [aux_sym_5967] using this
    simp only [RingHom.coe_comp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Function.comp_apply,
      aeval_X]
    unfold intermediateFieldPolyDef
    by_cases h_step_6445 : i = w
    · subst h_step_6445; simp
    · rw [if_neg h_step_6445, dif_pos (by
        have : i.val ≠ w.val := fun h => h_step_6445 (Fin.ext h)
        omega)]
      simp

theorem mvpoly_poly_le_lem_28 (z : ℕ) (η : Fin 10 → aux_sym_9700) (w : Fin 10)
    (b : MvPolynomial (Fin 10) ℤ) :
    (aeval (intermediateFieldPolyDef z η w) b).natDegree ≤ b.totalDegree := by
  conv_lhs => rw [b.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  rw [aeval_monomial, Finsupp.prod]
  refine le_trans (Polynomial.natDegree_mul_le) ?_
  rw [show (algebraMap ℤ (Polynomial (intermediateFieldDef_78 z η))) (b.coeff d) =
      Polynomial.C (algebraMap ℤ (intermediateFieldDef_78 z η) (b.coeff d)) from rfl, Polynomial.natDegree_C, zero_add]
  refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  refine le_trans (Finset.sum_le_sum fun i _ => Polynomial.natDegree_pow_le) ?_
  refine le_trans (Finset.sum_le_sum fun i _ =>
    Nat.mul_le_mul_left (d i) (poly_le_lem_46 z η w i)) ?_
  simp only [mul_one]
  exact le_totalDegree hd

theorem aeval_ne_zero_lem_28 (z : ℕ) (η : Fin 10 → aux_sym_9700)
    (hind : AlgebraicIndependent ℚ (fun i : {i : Fin 10 // i.val < z} => η i.1))
    (b : MvPolynomial (Fin 10) ℤ) (hb : b.vars ⊆ aux_sym_5967 z) (aux_sym_989 : b ≠ 0) : aeval η b ≠ 0 := by
  obtain ⟨b', rfl⟩ := exists_rename_eq_of_vars_subset_range b
    (Subtype.val : {i : Fin 10 // i.val < z} → Fin 10) Subtype.val_injective (by
      intro i hi
      have := hb hi
      simp only [aux_sym_5967, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact ⟨⟨i, this⟩, rfl⟩)
  rw [aeval_rename, ← aeval_map_algebraMap ℚ]
  intro h0
  have h1 : MvPolynomial.map (algebraMap ℤ ℚ) b' = 0 := by
    apply hind
    rw [map_zero]
    exact h0
  have h2 : b' = 0 := by
    apply MvPolynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
    rw [h1, map_zero]
  exact aux_sym_989 (by rw [h2, map_zero])

theorem aux_lem_14226 (z : ℕ) (η : Fin 10 → aux_sym_9700) (w : Fin 10) (hw : w.val + 1 = z)
    (hind : AlgebraicIndependent ℚ (fun i : {i : Fin 10 // i.val < z} => η i.1)) :
    Transcendental (intermediateFieldDef_78 z η) (η w) := by
  have h := hind.transcendental_adjoin (s := {i | i.1.val + 1 < z}) (i := ⟨w, by omega⟩)
    (by simp [hw])
  have h_step_5657 : ((fun i : {i : Fin 10 // i.val < z} => η i.1) '' {i | i.1.val + 1 < z}) =
      η '' {i : Fin 10 | i.val + 1 < z} := by
    ext y
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨i.1, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, by simp at hi; omega⟩, hi, rfl⟩
  rw [h_step_5657] at h
  exact (IntermediateField.transcendental_adjoin_iff).mpr h

theorem intermediate_field_eq_lem_39 (z : ℕ) (η : Fin 10 → aux_sym_9700) (w : Fin 10) (hw : w.val + 1 = z) :
    (IntermediateField.adjoin (intermediateFieldDef_78 z η) {η w}).restrictScalars ℚ = intermediateFieldDef_16 z η := by
  unfold intermediateFieldDef_78
  refine (IntermediateField.adjoin_adjoin_left (F := ℚ) (S := η '' {i : Fin 10 | i.val + 1 < z}) {η w}).trans ?_
  unfold intermediateFieldDef_16
  congr 1
  ext y
  simp only [Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff, auxDef_428]
  constructor
  · rintro (⟨i, hi, rfl⟩ | rfl)
    · exact ⟨i, by omega, rfl⟩
    · exact ⟨w, by omega, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    by_cases h : i.val + 1 < z
    · exact Or.inl ⟨i, h, rfl⟩
    · right
      have : i = w := Fin.ext (by omega)
      rw [this]

theorem intermediate_field_finrank_lem_2 (z : ℕ) (η : Fin 10 → aux_sym_9700) (w : Fin 10) (hw : w.val + 1 = z) :
    Module.finrank (IntermediateField.adjoin (intermediateFieldDef_78 z η) {η w}) aux_sym_9700 =
      Module.finrank (intermediateFieldDef_16 z η) aux_sym_9700 := by
  rw [← intermediate_field_eq_lem_39 z η w hw]
  rfl

end AuxNs3910

end AuxNs5968


open MvPolynomial aux_sym_8266.G AuxNs5968 in
theorem aux_lem_10949 (h5 : mvpolyCoeffSumDef_2) : mvpolyCoeffAevalDef_5 := by
  classical
  intro F _ _ aux_sym_9700 _ _ z δ γ β ξ m η v hz hδ hγ hβ h_step_35581 hgen h_step_37899 h_step_48919 aux_sym_10642
  obtain ⟨b, ⟨aux_sym_7635, hi1⟩, hb, A, -, hrel⟩ := h5 z δ γ β m 1 v hz hδ hγ hβ h_step_35581 (by simp) h_step_37899
    (le_trans AuxNs4928.mvpoly_le_lem_54 (Nat.one_le_two_pow)) h_step_48919
  have hex : ∃ n, ∃ h : n < auxDef_13698 δ + 1, b ⟨n, h⟩ ≠ 0 := ⟨aux_sym_7635, aux_sym_7635.2, hi1⟩
  obtain ⟨h_step_4325, h_step_26199⟩ := Nat.find_spec hex
  have aux_sym_8976 : ∀ n (h : n < auxDef_13698 δ + 1), n < Nat.find hex → b ⟨n, h⟩ = 0 := fun n h hn => by
    by_contra hc
    exact Nat.find_min hex hn ⟨h, hc⟩
  let bN : ℕ → MvPolynomial (Fin 10) ℤ := fun n => if h : n < auxDef_13698 δ + 1 then b ⟨n, h⟩ else 0
  let x := aeval η v
  let c : ℕ → aux_sym_9700 := fun n => aeval η (bN n)
  refine ⟨fun i => bN (i.val + Nat.find hex), ?_, ?_, ?_⟩
  · simp only [bN, Fin.val_zero, zero_add, dif_pos h_step_4325]
    exact h_step_26199
  · intro i
    by_cases h : i.val + Nat.find hex < auxDef_13698 δ + 1
    · simp only [bN, dif_pos h]; exact hb _
    · simp only [bN, dif_neg h]
      refine ⟨by simp, by simp, fun mon => by simp⟩
  · have hS : ∑ n ∈ Finset.range (auxDef_13698 δ + 1), c n * x ^ n = 0 := by
      have h1 := congrArg (aeval η) hrel
      rw [map_sum, map_sum] at h1
      simp only [map_mul, map_pow, one_pow, mul_one] at h1
      have hR : ∑ j ∈ aux_sym_6156 z, aeval η (A j) * aeval η (m j) = 0 :=
        Finset.sum_eq_zero (fun j hj => by
          rw [hgen.2.2.2.1 j (Finset.mem_filter.mp hj).2, mul_zero])
      rw [hR] at h1
      rw [← h1, ← Fin.sum_univ_eq_sum_range (fun n => c n * x ^ n)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [c, bN, x, dif_pos i.2, Fin.eta]
    have h_step_7295 : ∑ n ∈ Finset.range (Nat.find hex), c n * x ^ n = 0 :=
      Finset.sum_eq_zero fun n hn => by
        have hn' := Finset.mem_range.mp hn
        simp only [c, bN, dif_pos (show n < auxDef_13698 δ + 1 by omega), aux_sym_8976 n (by omega) hn', map_zero,
          zero_mul]
    have h_step_30432 : ∑ n ∈ Finset.range (Nat.find hex),
        c (auxDef_13698 δ + 1 + n) * x ^ (auxDef_13698 δ + 1 + n) = 0 :=
      Finset.sum_eq_zero fun n _ => by
        simp only [c, bN, dif_neg (show ¬ (auxDef_13698 δ + 1 + n < auxDef_13698 δ + 1) by omega), map_zero,
          zero_mul]
    have s1 := Finset.sum_range_add (fun n => c n * x ^ n) (Nat.find hex) (auxDef_13698 δ + 1)
    have s2 := Finset.sum_range_add (fun n => c n * x ^ n) (auxDef_13698 δ + 1) (Nat.find hex)
    rw [add_comm (Nat.find hex) (auxDef_13698 δ + 1)] at s1
    have hT : ∑ n ∈ Finset.range (auxDef_13698 δ + 1),
        c (Nat.find hex + n) * x ^ (Nat.find hex + n) = 0 := by
      linear_combination s2 - s1 - h_step_7295 + hS + h_step_30432
    have aux_sym_7858 : x ^ Nat.find hex *
        ∑ n ∈ Finset.range (auxDef_13698 δ + 1), c (n + Nat.find hex) * x ^ n = 0 := by
      rw [Finset.mul_sum, ← hT]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [add_comm (Nat.find hex) n, pow_add]
      ring
    have aux_sym_755 := (mul_eq_zero.mp aux_sym_7858).resolve_left (pow_ne_zero _ aux_sym_10642)
    rw [← aux_sym_755, ← Fin.sum_univ_eq_sum_range (fun n => c (n + Nat.find hex) * x ^ n)]

open MvPolynomial aux_sym_8266.G AuxNs5968 in
theorem aux_lem_20351 (h5 : mvpolyCoeffAevalDef_5) : mvpolyAevalDef_44 := by
  classical
  intro F _ _ aux_sym_9700 _ _ z δ γ ξ m η v w hw hδ hγ h_step_35581 hgen h_step_37899 aux_sym_10642 nu π h_step_40064
  have hz : z ≤ 10 := by have := w.2; omega
  obtain ⟨b, aux_sym_989, hb, hsum⟩ := h5 F aux_sym_9700 z δ γ (aux_sym_1060 v + 1) ξ m η v hz hδ hγ (by omega) h_step_35581 hgen
    h_step_37899 (le_of_lt (Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by norm_num) (by omega)))) aux_sym_10642
  set x := aeval η v with hx
  by_cases hneg : nu x ≤ 0
  · exact le_trans hneg (by exact_mod_cast (Nat.zero_le _))
  have hpos : 0 ≤ nu x := le_of_lt (not_le.mp hneg)
  have : CharZero (intermediateFieldDef_78 z η) := aux_lem_28381 z η
  have aux_sym_6778 := aux_lem_14226 z η w hw hgen.2.1
  have hfr := intermediate_field_finrank_lem_2 z η w hw
  have : FiniteDimensional (IntermediateField.adjoin (intermediateFieldDef_78 z η) {η w}) aux_sym_9700 := by
    have := hgen.2.2.2.2.1
    exact Module.finite_of_finrank_pos (by rw [hfr]; exact Module.finrank_pos)
  have hrep : ∀ i, Polynomial.aeval (η w) (aeval (intermediateFieldPolyDef z η w) (b i)) = aeval η (b i) :=
    fun i => poly_aeval_eq_of_mvpoly_lem_18 z η w hw (b i) (hb i).1
  have hA : nu x ≤ nu (aeval η (b 0)) := by
    rw [Fin.sum_univ_succ] at hsum
    have h0 : aeval η (b 0) = -∑ i : Fin (auxDef_13698 δ), aeval η (b i.succ) * x ^ (i.succ : ℕ) := by
      rw [eq_neg_iff_add_eq_zero, ← hsum]
      simp
    rw [h0, nu.map_neg]
    refine nu.map_le_sum fun i _ => ?_
    rw [nu.map_mul, nu.map_pow, ← hrep]
    refine le_trans ?_ (le_add_of_nonneg_left (aux_sym_9730 h_step_40064 _))
    rw [Fin.val_succ, succ_nsmul]
    exact le_add_of_nonneg_left (nsmul_nonneg hpos _)
  have aux_sym_8036 : aeval η (b 0) ≠ 0 := aeval_ne_zero_lem_28 z η hgen.2.1 (b 0) (hb 0).1 aux_sym_989
  have aux_sym_706 : aeval (intermediateFieldPolyDef z η w) (b 0) ≠ 0 := by
    intro h; apply aux_sym_8036; rw [← hrep, h, map_zero]
  have hB := intermediate_field_poly_le_lem aux_sym_6778 h_step_40064 _ aux_sym_706
  rw [hrep] at hB
  refine le_trans hA (le_trans hB ?_)
  rw [WithTop.coe_le_coe, Nat.cast_le, hfr]
  have hd : (aeval (intermediateFieldPolyDef z η w) (b 0)).natDegree ≤ δ ^ 14 * γ :=
    le_trans (mvpoly_poly_le_lem_28 z η w _) (hb 0).2.1
  have hr : Module.finrank (intermediateFieldDef_16 z η) aux_sym_9700 ≤ δ ^ 10 := hgen.2.2.2.2.2.1
  calc (aeval (intermediateFieldPolyDef z η w) (b 0)).natDegree * Module.finrank (intermediateFieldDef_16 z η) aux_sym_9700
      ≤ δ ^ 14 * γ * δ ^ 10 := Nat.mul_le_mul hd hr
    _ = δ ^ 24 * γ := by ring

end aux_sym_8266.E
