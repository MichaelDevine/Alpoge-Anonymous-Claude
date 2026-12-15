import Mathlib
import Proofs.PolynomialRings.EPolynomialRingsLe
import Proofs.PolynomialRings.GCoeffSumMem
import Proofs.ArtinGalois.EArtinGaloisLe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.E

namespace ArtinGaloisNs2746

open MvPolynomial AbelianHeightsNs446.G

section CoreArithmeticNs2294

variable {MvpolyPolyStruct378 : Type} [Field MvpolyPolyStruct378] [CharZero MvpolyPolyStruct378]

theorem poly_eq_lem_290 (z : ℕ) (η : Fin 10 → MvpolyPolyStruct378) : CharZero (IsMvpolyPolyAbsLtPred2 z η) := inferInstance

noncomputable def polyDef_32 (z : ℕ) (η : Fin 10 → MvpolyPolyStruct378) (w : Fin 10) :
    Fin 10 → Polynomial (IsMvpolyPolyAbsLtPred2 z η) := fun i =>
  if i = w then Polynomial.X else
    if h : i.val + 1 < z then
      Polynomial.C ⟨η i, IntermediateField.subset_adjoin _ _ ⟨i, h, rfl⟩⟩ else 0

theorem nat_deg_le_lem_66 (z : ℕ) (η : Fin 10 → MvpolyPolyStruct378) (w : Fin 10) (i : Fin 10) :
    (polyDef_32 z η w i).natDegree ≤ 1 := by
  unfold polyDef_32
  split_ifs <;> simp

theorem poly_eq_of_mvpoly_lem_114 (z : ℕ) (η : Fin 10 → MvpolyPolyStruct378) (w : Fin 10) (hw : w.val + 1 = z)
    (b : MvPolynomial (Fin 10) ℤ) (hb : b.vars ⊆ IsPolynomialRingsLtPred94 z) :
    Polynomial.aeval (η w) (aeval (polyDef_32 z η w) b) = aeval η b := by
  have := hom_congr_vars (f₁ := (Polynomial.aeval (η w)).toRingHom.comp
      (aeval (polyDef_32 z η w)).toRingHom) (f₂ := (aeval η).toRingHom) (p₁ := b) (p₂ := b)
    (RingHom.ext_int _ _) ?_ rfl
  · simpa using this
  · intro i hi _
    have hi' : i.val < z := by
      have := hb hi
      simpa [IsPolynomialRingsLtPred94] using this
    simp only [RingHom.coe_comp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Function.comp_apply,
      aeval_X]
    unfold polyDef_32
    by_cases h_step_hyp_7348 : i = w
    · subst h_step_hyp_7348; simp
    · rw [if_neg h_step_hyp_7348, dif_pos (by
        have : i.val ≠ w.val := fun h => h_step_hyp_7348 (Fin.ext h)
        omega)]
      simp

theorem nat_deg_tot_deg_le_of_mvpoly_poly_lem_16 (z : ℕ) (η : Fin 10 → MvpolyPolyStruct378) (w : Fin 10)
    (b : MvPolynomial (Fin 10) ℤ) :
    (aeval (polyDef_32 z η w) b).natDegree ≤ b.totalDegree := by
  conv_lhs => rw [b.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  rw [aeval_monomial, Finsupp.prod]
  refine le_trans (Polynomial.natDegree_mul_le) ?_
  rw [show (algebraMap ℤ (Polynomial (IsMvpolyPolyAbsLtPred2 z η))) (b.coeff d) =
      Polynomial.C (algebraMap ℤ (IsMvpolyPolyAbsLtPred2 z η) (b.coeff d)) from rfl, Polynomial.natDegree_C, zero_add]
  refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  refine le_trans (Finset.sum_le_sum fun i _ => Polynomial.natDegree_pow_le) ?_
  refine le_trans (Finset.sum_le_sum fun i _ =>
    Nat.mul_le_mul_left (d i) (nat_deg_le_lem_66 z η w i)) ?_
  simp only [mul_one]
  exact le_totalDegree hd

theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_110 (z : ℕ) (η : Fin 10 → MvpolyPolyStruct378)
    (hind : AlgebraicIndependent ℚ (fun i : {i : Fin 10 // i.val < z} => η i.1))
    (b : MvPolynomial (Fin 10) ℤ) (hb : b.vars ⊆ IsPolynomialRingsLtPred94 z) (polynomial_rings_eq_lem_496 : b ≠ 0) : aeval η b ≠ 0 := by
  obtain ⟨b', rfl⟩ := exists_rename_eq_of_vars_subset_range b
    (Subtype.val : {i : Fin 10 // i.val < z} → Fin 10) Subtype.val_injective (by
      intro i hi
      have := hb hi
      simp only [IsPolynomialRingsLtPred94, Finset.mem_filter, Finset.mem_univ, true_and] at this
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
  exact polynomial_rings_eq_lem_496 (by rw [h2, map_zero])

theorem artin_galois_prop_lem_1384 (z : ℕ) (η : Fin 10 → MvpolyPolyStruct378) (w : Fin 10) (hw : w.val + 1 = z)
    (hind : AlgebraicIndependent ℚ (fun i : {i : Fin 10 // i.val < z} => η i.1)) :
    Transcendental (IsMvpolyPolyAbsLtPred2 z η) (η w) := by
  have h := hind.transcendental_adjoin (s := {i | i.1.val + 1 < z}) (i := ⟨w, by omega⟩)
    (by simp [hw])
  have h_step_hyp_6472 : ((fun i : {i : Fin 10 // i.val < z} => η i.1) '' {i | i.1.val + 1 < z}) =
      η '' {i : Fin 10 | i.val + 1 < z} := by
    ext y
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨i.1, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, by simp at hi; omega⟩, hi, rfl⟩
  rw [h_step_hyp_6472] at h
  exact (IntermediateField.transcendental_adjoin_iff).mpr h

theorem artin_galois_eq_lem_10296 (z : ℕ) (η : Fin 10 → MvpolyPolyStruct378) (w : Fin 10) (hw : w.val + 1 = z) :
    (IntermediateField.adjoin (IsMvpolyPolyAbsLtPred2 z η) {η w}).restrictScalars ℚ = polynomialRingsDef_314 z η := by
  unfold IsMvpolyPolyAbsLtPred2
  refine (IntermediateField.adjoin_adjoin_left (F := ℚ) (S := η '' {i : Fin 10 | i.val + 1 < z}) {η w}).trans ?_
  unfold polynomialRingsDef_314
  congr 1
  ext y
  simp only [Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff, IsAbsLtPred4]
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

theorem finrank_eq_lem_300 (z : ℕ) (η : Fin 10 → MvpolyPolyStruct378) (w : Fin 10) (hw : w.val + 1 = z) :
    Module.finrank (IntermediateField.adjoin (IsMvpolyPolyAbsLtPred2 z η) {η w}) MvpolyPolyStruct378 =
      Module.finrank (polynomialRingsDef_314 z η) MvpolyPolyStruct378 := by
  rw [← artin_galois_eq_lem_10296 z η w hw]
  rfl

end CoreArithmeticNs2294

end ArtinGaloisNs2746


open MvPolynomial AbelianHeightsNs446.G ArtinGaloisNs2746 in
theorem artin_galois_eq_lem_3354 (h5 : IsMvpolyPolyCoeffExistsPred) : MvpolyPolyTotDegStruct38 := by
  classical
  intro F _ _ MvpolyPolyStruct378 _ _ z δ γ β ξ m η v hz hδ hγ hβ h_eq_hyp_6180 hgen h_step_hyp_42908 h_eq_hyp_8556 abs_sum_le_lem_246
  obtain ⟨b, ⟨core_arithmetic_le_lem_4728, hi1⟩, hb, A, -, hrel⟩ := h5 z δ γ β m 1 v hz hδ hγ hβ h_eq_hyp_6180 (by simp) h_step_hyp_42908
    (le_trans ArtinGaloisCoreNs6.mvpoly_poly_le_lem_42 (Nat.one_le_two_pow)) h_eq_hyp_8556
  have hex : ∃ n, ∃ h : n < mvpolyPolyDef_1386 δ + 1, b ⟨n, h⟩ ≠ 0 := ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_4728.2, hi1⟩
  obtain ⟨h_step_hyp_4920, h_ne_zero_hyp_938⟩ := Nat.find_spec hex
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ n (h : n < mvpolyPolyDef_1386 δ + 1), n < Nat.find hex → b ⟨n, h⟩ = 0 := fun n h hn => by
    by_contra hc
    exact Nat.find_min hex hn ⟨h, hc⟩
  let bN : ℕ → MvPolynomial (Fin 10) ℤ := fun n => if h : n < mvpolyPolyDef_1386 δ + 1 then b ⟨n, h⟩ else 0
  let x := aeval η v
  let c : ℕ → MvpolyPolyStruct378 := fun n => aeval η (bN n)
  refine ⟨fun i => bN (i.val + Nat.find hex), ?_, ?_, ?_⟩
  · simp only [bN, Fin.val_zero, zero_add, dif_pos h_step_hyp_4920]
    exact h_ne_zero_hyp_938
  · intro i
    by_cases h : i.val + Nat.find hex < mvpolyPolyDef_1386 δ + 1
    · simp only [bN, dif_pos h]; exact hb _
    · simp only [bN, dif_neg h]
      refine ⟨by simp, by simp, fun mon => by simp⟩
  · have hS : ∑ n ∈ Finset.range (mvpolyPolyDef_1386 δ + 1), c n * x ^ n = 0 := by
      have h1 := congrArg (aeval η) hrel
      rw [map_sum, map_sum] at h1
      simp only [map_mul, map_pow, one_pow, mul_one] at h1
      have hR : ∑ j ∈ IsPolynomialRingsLePred120 z, aeval η (A j) * aeval η (m j) = 0 :=
        Finset.sum_eq_zero (fun j hj => by
          rw [hgen.2.2.2.1 j (Finset.mem_filter.mp hj).2, mul_zero])
      rw [hR] at h1
      rw [← h1, ← Fin.sum_univ_eq_sum_range (fun n => c n * x ^ n)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [c, bN, x, dif_pos i.2, Fin.eta]
    have h_eq_hyp_1262 : ∑ n ∈ Finset.range (Nat.find hex), c n * x ^ n = 0 :=
      Finset.sum_eq_zero fun n hn => by
        have hn' := Finset.mem_range.mp hn
        simp only [c, bN, dif_pos (show n < mvpolyPolyDef_1386 δ + 1 by omega), polynomial_rings_le_of_mvpoly_poly_lem_152 n (by omega) hn', map_zero,
          zero_mul]
    have h_step_hyp_34514 : ∑ n ∈ Finset.range (Nat.find hex),
        c (mvpolyPolyDef_1386 δ + 1 + n) * x ^ (mvpolyPolyDef_1386 δ + 1 + n) = 0 :=
      Finset.sum_eq_zero fun n _ => by
        simp only [c, bN, dif_neg (show ¬ (mvpolyPolyDef_1386 δ + 1 + n < mvpolyPolyDef_1386 δ + 1) by omega), map_zero,
          zero_mul]
    have s1 := Finset.sum_range_add (fun n => c n * x ^ n) (Nat.find hex) (mvpolyPolyDef_1386 δ + 1)
    have s2 := Finset.sum_range_add (fun n => c n * x ^ n) (mvpolyPolyDef_1386 δ + 1) (Nat.find hex)
    rw [add_comm (Nat.find hex) (mvpolyPolyDef_1386 δ + 1)] at s1
    have hT : ∑ n ∈ Finset.range (mvpolyPolyDef_1386 δ + 1),
        c (Nat.find hex + n) * x ^ (Nat.find hex + n) = 0 := by
      linear_combination s2 - s1 - h_eq_hyp_1262 + hS + h_step_hyp_34514
    have matrix_linear_eq_lem_9940 : x ^ Nat.find hex *
        ∑ n ∈ Finset.range (mvpolyPolyDef_1386 δ + 1), c (n + Nat.find hex) * x ^ n = 0 := by
      rw [Finset.mul_sum, ← hT]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [add_comm (Nat.find hex) n, pow_add]
      ring
    have matrix_linear_eq_lem_662 := (mul_eq_zero.mp matrix_linear_eq_lem_9940).resolve_left (pow_ne_zero _ abs_sum_le_lem_246)
    rw [← matrix_linear_eq_lem_662, ← Fin.sum_univ_eq_sum_range (fun n => c (n + Nat.find hex) * x ^ n)]

open MvPolynomial AbelianHeightsNs446.G ArtinGaloisNs2746 in
theorem artin_galois_le_lem_2294 (h5 : MvpolyPolyTotDegStruct38) : MvpolyPolyTotDegStruct18 := by
  classical
  intro F _ _ MvpolyPolyStruct378 _ _ z δ γ ξ m η v w hw hδ hγ h_eq_hyp_6180 hgen h_step_hyp_42908 abs_sum_le_lem_246 nu π h_step_hyp_45388
  have hz : z ≤ 10 := by have := w.2; omega
  obtain ⟨b, polynomial_rings_eq_lem_496, hb, hsum⟩ := h5 F MvpolyPolyStruct378 z δ γ (mvpolyPolySuppDef_6 v + 1) ξ m η v hz hδ hγ (by omega) h_eq_hyp_6180 hgen
    h_step_hyp_42908 (le_of_lt (Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by norm_num) (by omega)))) abs_sum_le_lem_246
  set x := aeval η v with hx
  by_cases hneg : nu x ≤ 0
  · exact le_trans hneg (by exact_mod_cast (Nat.zero_le _))
  have hpos : 0 ≤ nu x := le_of_lt (not_le.mp hneg)
  have : CharZero (IsMvpolyPolyAbsLtPred2 z η) := poly_eq_lem_290 z η
  have matrix_linear_mem_lem_1702 := artin_galois_prop_lem_1384 z η w hw hgen.2.1
  have hfr := finrank_eq_lem_300 z η w hw
  have : FiniteDimensional (IntermediateField.adjoin (IsMvpolyPolyAbsLtPred2 z η) {η w}) MvpolyPolyStruct378 := by
    have := hgen.2.2.2.2.1
    exact Module.finite_of_finrank_pos (by rw [hfr]; exact Module.finrank_pos)
  have hrep : ∀ i, Polynomial.aeval (η w) (aeval (polyDef_32 z η w) (b i)) = aeval η (b i) :=
    fun i => poly_eq_of_mvpoly_lem_114 z η w hw (b i) (hb i).1
  have hA : nu x ≤ nu (aeval η (b 0)) := by
    rw [Fin.sum_univ_succ] at hsum
    have h0 : aeval η (b 0) = -∑ i : Fin (mvpolyPolyDef_1386 δ), aeval η (b i.succ) * x ^ (i.succ : ℕ) := by
      rw [eq_neg_iff_add_eq_zero, ← hsum]
      simp
    rw [h0, nu.map_neg]
    refine nu.map_le_sum fun i _ => ?_
    rw [nu.map_mul, nu.map_pow, ← hrep]
    refine le_trans ?_ (le_add_of_nonneg_left (polynomial_rings_le_lem_1720 h_step_hyp_45388 _))
    rw [Fin.val_succ, succ_nsmul]
    exact le_add_of_nonneg_left (nsmul_nonneg hpos _)
  have coeff_ne_zero_of_val_lem : aeval η (b 0) ≠ 0 := polynomial_rings_ne_zero_of_mvpoly_poly_lem_110 z η hgen.2.1 (b 0) (hb 0).1 polynomial_rings_eq_lem_496
  have core_arithmetic_eq_zero_lem_46 : aeval (polyDef_32 z η w) (b 0) ≠ 0 := by
    intro h; apply coeff_ne_zero_of_val_lem; rw [← hrep, h, map_zero]
  have hB := artin_galois_prop_lem_460 matrix_linear_mem_lem_1702 h_step_hyp_45388 _ core_arithmetic_eq_zero_lem_46
  rw [hrep] at hB
  refine le_trans hA (le_trans hB ?_)
  rw [WithTop.coe_le_coe, Nat.cast_le, hfr]
  have hd : (aeval (polyDef_32 z η w) (b 0)).natDegree ≤ δ ^ 14 * γ :=
    le_trans (nat_deg_tot_deg_le_of_mvpoly_poly_lem_16 z η w _) (hb 0).2.1
  have hr : Module.finrank (polynomialRingsDef_314 z η) MvpolyPolyStruct378 ≤ δ ^ 10 := hgen.2.2.2.2.2.1
  calc (aeval (polyDef_32 z η w) (b 0)).natDegree * Module.finrank (polynomialRingsDef_314 z η) MvpolyPolyStruct378
      ≤ δ ^ 14 * γ * δ ^ 10 := Nat.mul_le_mul hd hr
    _ = δ ^ 24 * γ := by ring

end AbelianHeightsNs446.E
