module
public import Proofs.AbelianHeights.IMatrixDeriv4

@[expose] public section

open Corollaries UpperHalfPlane Matrix Finset
open scoped MatrixGroups Classical

namespace AbelianHeightsNs304.I
open A
noncomputable section
variable {O : ValuationSubring ℂ} {p l : ℕ} [Fact p.Prime]

theorem witt_subspace_le_of_fin_place_ideal_lem_2 {x : ℂ} (h : x ∈ O) : O.valuation x ≤ 1 := (O.valuation_le_one_iff _).2 h
theorem val_ne_zero_lem_46 {x : ℂ} (h : O.valuation x ≤ 1) : x ∈ O := (O.valuation_le_one_iff _).1 h
theorem val_eq_lem_256 {n : ℕ} (n0 : n ≠ 0) (h : (n : ℂ)⁻¹ ∈ O) : O.valuation n = 1 :=
  le_antisymm (witt_subspace_le_of_fin_place_ideal_lem_2 (natCast_mem O n)) (by
    have := witt_subspace_le_of_fin_place_ideal_lem_2 h
    rwa [map_inv₀, inv_le_one₀ (by simpa [zero_lt_iff] using n0)] at this)
theorem matrix_linear_le_lem_16 (h : (6 * p : ℂ)⁻¹ ∈ O) : O.valuation 2 = 1 ∧ O.valuation 3 = 1 ∧ O.valuation p = 1 :=
  ⟨val_eq_lem_256 (n := 2) (by simp) (combinatorics_graph_mem_lem_18 h).1, val_eq_lem_256 (n := 3) (by simp) (combinatorics_graph_mem_lem_18 h).2.1,
    val_eq_lem_256 (Fact.out : p.Prime).ne_zero (combinatorics_graph_mem_lem_18 h).2.2⟩
theorem zmod_ne_zero_lem_30 {P : MatrixLinearNs718} (c : P.c₄ ∈ O) : P.c₆ ∈ O := val_ne_zero_lem_8 (n := 2) (by simp) (by
  rw [← core_arithmetic_eq_lem_692, core_arithmetic_eq_lem_8390]; exact sub_mem (pow_mem c 3) (natCast_mem O 1728))
theorem polynomial_rings_mem_of_zmod_lem (h : (6 * p : ℂ)⁻¹ ∈ O) {τ : ℍ} (c : discrMatrixDef τ ∈ O) {a : Fin 2 → ZMod p} (ha : a ≠ 0) : matrixDerivDef_4 p a τ ∈ O := by
  obtain ⟨P, rfl⟩ := core_arithmetic_eq_lem_3526 τ
  have c := val_ne_zero_lem_8 (n := 3) (by simp) (core_arithmetic_eq_lem_8390 P ▸ c)
  rw [abelian_heights_eq_lem_1064]
  exact mul_mem (mul_mem (mul_mem (mul_mem (natCast_mem O 12) (natCast_mem O p)) c) (zmod_ne_zero_lem_30 c)) (mvpolyPolyDef_596 h c ha)
theorem det_prime_val_ne_zero_lem (h : (6 * p : ℂ)⁻¹ ∈ O) : O.valuation (12 * p) = 1 := by
  rw [show (12 * p : ℂ) = 2 * 2 * 3 * p by ring]; simp only [map_mul, matrix_linear_le_lem_16 h, mul_one]

theorem val_le_of_det_prime_lem (hl : l.Prime) (h : (6 * p : ℂ)⁻¹ ∈ O) {P : MatrixLinearNs718} (combinatoricsGraphDef_634 : O.valuation P.c₄ = 1)
    (polynomial_rings_prop_lem_1164 : O.valuation P.c₆ = 1) {τ : ℍ} (hj : discrMatrixDef τ ∈ O) {N : matrixZmodDef_32 p} (hN : N.det ≠ 0) {ε : O.ValueGroup} (e1 : ε < 1)
    (el : O.valuation l ≤ ε) (H : ∀ a, a ≠ 0 → O.valuation (matrixDerivDef_4 p (N *ᵥ a) τ - matrixDerivDef_4 p a P.τ ^ l) ≤ ε) :
    O.valuation (discrMatrixDef τ - discrMatrixDef P.τ ^ l) ≤ ε := by
  let I : Ideal O := { carrier := {x | O.valuation x ≤ ε}
                       zero_mem' := by simp
                       add_mem' := fun a b => Valuation.map_add_le O.valuation a b
                       smul_mem' := fun c x b => (map_mul _ _ _).trans_le (mul_le_of_le_one_of_le (witt_subspace_le_of_fin_place_ideal_lem_2 c.2) b) }
  have : Nontrivial (O ⧸ I) := Ideal.Quotient.nontrivial_iff.2 ((Ideal.ne_top_iff_one I).2 fun z =>
    e1.not_ge ((map_one O.valuation).ge.trans z))
  have := Fact.mk hl
  have : CharP (O ⧸ I) l := (CharP.charP_iff_prime_eq_zero hl).2 (Ideal.Quotient.eq_zero_iff_mem.2 el)
  have matrix_linear_eq_lem_5414 : discrMatrixDef P.τ ∈ O := core_arithmetic_eq_lem_8390 P ▸ pow_mem (val_ne_zero_lem_46 combinatoricsGraphDef_634.le) 3
  have nz : ∀ {a}, a ≠ 0 → N *ᵥ a ≠ 0 := fun h z => h (eq_zero_of_mulVec_eq_zero hN z)
  let f := (frobenius (O ⧸ I) l).comp (Ideal.Quotient.mk I)
  have k : ∀ {a} (ha : a ≠ 0), Ideal.Quotient.mk I ⟨_, polynomial_rings_mem_of_zmod_lem h hj (nz ha)⟩ = f ⟨_, polynomial_rings_mem_of_zmod_lem h matrix_linear_eq_lem_5414 ha⟩ := fun ha =>
    Ideal.Quotient.eq.2 (H _ ha)
  have r : ∀ {a b} (h1 : a ≠ 0) (h2 : b ≠ 0) (h3 : a + b ≠ 0) (h4 : a - b ≠ 0), PolynomialRingsNs756 p (f ⟨_, matrix_linear_eq_lem_5414⟩) (f ⟨_, polynomial_rings_mem_of_zmod_lem h matrix_linear_eq_lem_5414 h1⟩)
      (f ⟨_, polynomial_rings_mem_of_zmod_lem h matrix_linear_eq_lem_5414 h2⟩) (f ⟨_, polynomial_rings_mem_of_zmod_lem h matrix_linear_eq_lem_5414 h3⟩) (f ⟨_, polynomial_rings_mem_of_zmod_lem h matrix_linear_eq_lem_5414 h4⟩) ∧ PolynomialRingsNs756 p (Ideal.Quotient.mk I ⟨_, hj⟩)
      (f ⟨_, polynomial_rings_mem_of_zmod_lem h matrix_linear_eq_lem_5414 h1⟩) (f ⟨_, polynomial_rings_mem_of_zmod_lem h matrix_linear_eq_lem_5414 h2⟩) (f ⟨_, polynomial_rings_mem_of_zmod_lem h matrix_linear_eq_lem_5414 h3⟩) (f ⟨_, polynomial_rings_mem_of_zmod_lem h matrix_linear_eq_lem_5414 h4⟩) := by
    intro a b h1 h2 h3 h4
    refine ⟨PolynomialRingsNs756.map f (Subtype.ext (matrix_linear_iff_lem_120 _ h1 h2 h3 h4)), ?_⟩
    rw [← k h1, ← k h2, ← k h3, ← k h4]
    have := matrix_linear_iff_lem_120 τ (nz h1) (nz h2) (mulVec_add N a b ▸ nz h3) (mulVec_sub N a b ▸ nz h4)
    rw [← mulVec_add, ← mulVec_sub] at this
    exact PolynomialRingsNs756.map _ (Subtype.ext this)
  have n : ∀ {a : Fin 2 → ZMod p} (i), a i ≠ 0 → a ≠ 0 := fun i h z => h (congrFun z i)
  have r1 := r (a := ![1, 0]) (b := ![0, 1]) (n 0 (by simp)) (n 1 (by simp)) (n 0 (by simp)) (n 0 (by simp))
  have r2 := r (a := ![1, 0]) (b := ![1, 1]) (n 0 (by simp)) (n 1 (by simp)) (n 1 (by simp)) (n 1 (by simp))
  refine Ideal.Quotient.eq.1 (abelian_heights_eq_lem_2138 r1.1 r1.2 r2.1 r2.2 ?_).symm
  have s := combinatorics_graph_prop_of_zmod_lem_38 h (val_ne_zero_lem_46 combinatoricsGraphDef_634.le) (a := ![0, 1]) (b := ![1, 1]) (n 1 (by simp)) (n 1 (by simp))
    (fun z => by simpa using congrFun z 0) fun z => by simpa using congrFun z 0
  rw [ValuationSubring.mem_nonunits_iff, not_lt] at s
  have s := le_antisymm (witt_subspace_le_of_fin_place_ideal_lem_2 (sub_mem (mvpolyPolyDef_596 h (val_ne_zero_lem_46 combinatoricsGraphDef_634.le) (n 1 (by simp))) (mvpolyPolyDef_596 h (val_ne_zero_lem_46 combinatoricsGraphDef_634.le) (n 1 (by simp))))) s
  have u : IsUnit ((6 * p) ^ 3 * (⟨_, polynomial_rings_mem_of_zmod_lem h matrix_linear_eq_lem_5414 (n (a := ![0, 1]) 1 (by simp))⟩ -
      ⟨_, polynomial_rings_mem_of_zmod_lem h matrix_linear_eq_lem_5414 (n (a := ![1, 1]) 1 (by simp))⟩) * (⟨_, matrix_linear_eq_lem_5414⟩ * (⟨_, matrix_linear_eq_lem_5414⟩ - 1728)) : O) := by
    rw [ValuationSubring.valuation_eq_one_iff]
    change O.valuation ((6 * p) ^ 3 * (matrixDerivDef_4 p _ _ - matrixDerivDef_4 p _ _) * (discrMatrixDef _ * (discrMatrixDef _ - 1728))) = 1
    rw [core_arithmetic_eq_lem_692, core_arithmetic_eq_lem_8390, abelian_heights_eq_lem_1064, abelian_heights_eq_lem_1064, ← mul_sub, show (6 : ℂ) = 2 * 3 by norm_num, show (12 : ℂ) = 2 * 2 * 3 by norm_num]
    simp only [map_mul, map_pow, matrix_linear_le_lem_16 h, combinatoricsGraphDef_634, polynomial_rings_prop_lem_1164, s, mul_one, one_pow]
  simpa only [map_mul, map_sub, map_pow, map_ofNat, map_natCast] using u.map f

theorem schemes_curves_mem_of_poly_lem {n : ℕ} (n0 : 0 < n) {c t : ℂ} (h : O.valuation (t - c ^ n) < 1) :
    ∃ a, a ^ n = t ∧ O.valuation (a - c) < 1 := by
  by_contra! k
  have e := (IsAlgClosed.splits (Polynomial.X ^ n - Polynomial.C t)).eval_eq_prod_roots c
  rw [Polynomial.leadingCoeff_X_pow_sub_C n0, one_mul] at e
  rw [Valuation.map_sub_swap, show c ^ n - t = _ by simpa using e, map_multiset_prod, Multiset.map_map] at h
  refine h.not_ge (Multiset.one_le_prod_of_one_le fun x hx => ?_)
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
  exact (k a ((Polynomial.mem_nthRoots n0).1 ha)).trans_eq (Valuation.map_sub_swap _ _ _)

theorem matrixDef_10 {τ : ℍ} {a b : ℂ} (a0 : a ≠ 0) (matrix_linear_eq_lem_4104 : b ≠ 0) (ha : a ^ 3 = discrMatrixDef τ) (hb : b ^ 2 = discrMatrixDef τ - 1728) :
    ∃ Q : MatrixLinearNs718, Q.τ = τ ∧ Q.c₄ = a ∧ Q.c₆ = b := by
  obtain ⟨P, rfl⟩ := core_arithmetic_eq_lem_3526 τ
  rw [core_arithmetic_eq_lem_692] at hb
  rw [core_arithmetic_eq_lem_8390] at ha
  have u := core_arithmetic_ne_zero_lem_572 P
  have matrix_linear_eq_lem_662 : abelianHeightsDef_246 P.τ = P.c₄ * P.u ^ 2 := by simp only [MatrixLinearNs718.c₄]; field_simp
  have core_arithmetic_eq_lem_18972 : abelianHeightsDef_328 P.τ = P.c₆ * P.u ^ 3 := by simp only [MatrixLinearNs718.c₆]; field_simp
  have polynomial_rings_le_lem_1608 : P.c₄ ≠ 0 := fun z => a0 (by simpa [z] using ha)
  have polynomial_rings_le_lem_1080 : P.c₆ ≠ 0 := fun z => matrix_linear_eq_lem_4104 (by simpa [z] using hb)
  refine ⟨⟨P.τ, P.u * (P.c₆ * a / (b * P.c₄)), ?_⟩, rfl, ?_, ?_⟩
  · rw [← P.matrix_linear_eq_lem_10600]; field_simp; grind
  · rw [MatrixLinearNs718.c₄, matrix_linear_eq_lem_662]; field_simp; grind
  · rw [MatrixLinearNs718.c₆, core_arithmetic_eq_lem_18972]; field_simp; grind

theorem core_arithmetic_eventually_of_cont_lem {a c : ℂ} (hc : O.valuation c = 1) (h : O.valuation (a - c) < 1) : O.valuation a = 1 := by
  rw [← hc, ← sub_add_cancel a c]; exact Valuation.map_add_eq_of_lt_right _ (hc ▸ h)
theorem core_arithmetic_prop_lem_1956 {a b c d : ℂ} (ha : O.valuation a ≤ 1) (hd : O.valuation d ≤ 1) (h : O.valuation (a - c) < 1)
    (k : O.valuation (b - d) < 1) : O.valuation (a * b - c * d) < 1 := by
  rw [show a * b - c * d = a * (b - d) + d * (a - c) by ring]
  exact Valuation.map_add_lt _ (by rw [map_mul]; exact (mul_le_of_le_one_left' ha).trans_lt k)
    (by rw [map_mul]; exact (mul_le_of_le_one_left' hd).trans_lt h)

theorem norm_le_of_inf_place_lem (h : (6 * p : ℂ)⁻¹ ∈ O) {P : MatrixLinearNs718} (combinatoricsGraphDef_634 : O.valuation P.c₄ = 1) (polynomial_rings_prop_lem_1164 : O.valuation P.c₆ = 1) {τ : ℍ}
    (hj : O.valuation (discrMatrixDef τ - discrMatrixDef P.τ) < 1) : ∃ Q : MatrixLinearNs718, Q.τ = τ ∧
      O.valuation (Q.c₄ - P.c₄) = O.valuation (discrMatrixDef τ - discrMatrixDef P.τ) ∧
      O.valuation (Q.c₆ - P.c₆) = O.valuation (discrMatrixDef τ - discrMatrixDef P.τ) := by
  obtain ⟨a, ha, sum_le_lem_288⟩ := schemes_curves_mem_of_poly_lem (n := 3) (by simp) (core_arithmetic_eq_lem_8390 P ▸ hj)
  obtain ⟨b, hb, nb⟩ := schemes_curves_mem_of_poly_lem (O := O) (n := 2) (c := P.c₆) (t := discrMatrixDef τ - 1728) (by simp) (by
    rwa [← core_arithmetic_eq_lem_692, sub_sub_sub_cancel_right])
  have matrixLinearDef_96 := core_arithmetic_eventually_of_cont_lem combinatoricsGraphDef_634 sum_le_lem_288
  have ub := core_arithmetic_eventually_of_cont_lem polynomial_rings_prop_lem_1164 nb
  obtain ⟨Q, e, rfl, rfl⟩ := matrixDef_10 (fun z => by simp [z] at matrixLinearDef_96) (fun z => by simp [z] at ub) ha hb
  refine ⟨Q, e, ?_, ?_⟩
  · rw [← ha, core_arithmetic_eq_lem_8390, show Q.c₄ ^ 3 - P.c₄ ^ 3 = (Q.c₄ - P.c₄) * (Q.c₄ ^ 2 + Q.c₄ * P.c₄ + P.c₄ ^ 2) by ring, map_mul,
      core_arithmetic_eventually_of_cont_lem (a := _ + _) (c := 3 * P.c₄ ^ 2) (by simp only [map_mul, map_pow, matrix_linear_le_lem_16 h, combinatoricsGraphDef_634, one_pow, mul_one]), mul_one]
    rw [show Q.c₄ ^ 2 + Q.c₄ * P.c₄ + P.c₄ ^ 2 - 3 * P.c₄ ^ 2 = (Q.c₄ + P.c₄ + P.c₄) * (Q.c₄ - P.c₄) by ring, map_mul]
    exact (mul_le_of_le_one_left' (Valuation.map_add_le _ (Valuation.map_add_le _ matrixLinearDef_96.le combinatoricsGraphDef_634.le) combinatoricsGraphDef_634.le)).trans_lt sum_le_lem_288
  · rw [← sub_sub_sub_cancel_right _ _ (1728 : ℂ) |>.trans (rfl : discrMatrixDef τ - discrMatrixDef P.τ = _), ← hb, core_arithmetic_eq_lem_692, sq_sub_sq, map_mul,
      core_arithmetic_eventually_of_cont_lem (a := _ + _) (c := 2 * P.c₆) (by simp only [map_mul, matrix_linear_le_lem_16 h, polynomial_rings_prop_lem_1164, mul_one]), one_mul]
    rwa [two_mul, add_sub_add_right_eq_sub]

theorem core_arithmetic_eq_lem_236 (Φ : MatrixLinearNs1182) (hl : l.Prime) (core_arithmetic_eq_lem_23628 : ¬l ∣ 6 * p) (polynomial_rings_eq_lem_1228 : O.valuation l < 1) (h : (6 * p : ℂ)⁻¹ ∈ O)
    {P P' : MatrixLinearNs718} (combinatoricsGraphDef_634 : O.valuation P.c₄ = 1) (polynomial_rings_prop_lem_1164 : O.valuation P.c₆ = 1) (h_step_hyp_322 : O.valuation P'.c₄ = 1)
    (h_step_hyp_6756 : O.valuation P'.c₆ = 1) {M : matrixZmodDef_32 p} (hM : M.det = l)
    (hx : ∀ a, a ≠ 0 → O.valuation (matrixDerivDef_4 p (M *ᵥ a) P'.τ - matrixDerivDef_4 p a P.τ ^ l) < 1)
    (hj : O.valuation (discrMatrixDef P'.τ - discrMatrixDef P.τ ^ l) ≤ O.valuation l) :
    ∃ S : Finset (Option (Fin l)), ∏ B ∈ S, O.valuation (discrMatrixDef (mvpolyPolyAbsDef_84 l B P.τ) - discrMatrixDef P'.τ) ≤ O.valuation l ∧
      ∀ B ∈ S, O.valuation (discrMatrixDef (mvpolyPolyAbsDef_84 l B P.τ) - discrMatrixDef P'.τ) < 1 ∧ ∃ (Q : MatrixLinearNs718) (X : MatrixLinearNs2774), CoreArithmeticNs3616 X P.τ Q.τ ∧
        X.det = l ∧ zmodZmodDef p X = M ∧ discrMatrixDef Q.τ = discrMatrixDef (mvpolyPolyAbsDef_84 l B P.τ) ∧
        O.valuation (Q.c₄ - P'.c₄) = O.valuation (discrMatrixDef Q.τ - discrMatrixDef P'.τ) ∧
        O.valuation (Q.c₆ - P'.c₆) = O.valuation (discrMatrixDef Q.τ - discrMatrixDef P'.τ) ∧
        ∀ a, a ≠ 0 → O.valuation (Q.x p a - P'.x p a) < 1 ∧ ∃ b, b ≠ 0 ∧ matrixDerivDef_4 p a Q.τ = matrixDerivDef_4 p b (mvpolyPolyAbsDef_84 l B P.τ) := by
  have matrix_linear_eq_lem_5414 : discrMatrixDef P.τ ∈ O := core_arithmetic_eq_lem_8390 P ▸ pow_mem (val_ne_zero_lem_46 combinatoricsGraphDef_634.le) 3
  have convexMeasureDef_642 : (l : ZMod p) ≠ 0 := fun z => core_arithmetic_eq_lem_23628 (((Nat.prime_dvd_prime_iff_eq Fact.out hl).1
    ((ZMod.natCast_eq_zero_iff _ _).1 z)) ▸ dvd_mul_left _ _)
  have h_le_hyp_2858 : ∀ B, (zmodZmodDef p (matrixAbsDef_12 l B)).det = l := fun B => by rw [H.det_zmod_eq_lem, (det_eq_lem_114 hl.pos B P.τ).2]; simp
  have nz : ∀ {N : matrixZmodDef_32 p} {a}, N.det = l → a ≠ 0 → N *ᵥ a ≠ 0 := fun e h z =>
    h (eq_zero_of_mulVec_eq_zero (e ▸ convexMeasureDef_642) z)
  have h_mvpoly_poly_hyp_78 := abelian_heights_mem_of_prime_lem_6 Φ hl matrix_linear_eq_lem_5414
  obtain ⟨u, hu, g⟩ := generic (O := O) (fun B a => matrixDerivDef_4 p a P.τ ^ l - matrixDerivDef_4 p (zmodZmodDef p (matrixAbsDef_12 l B) *ᵥ a) (mvpolyPolyAbsDef_84 l B P.τ))
    (univ.filter (· ≠ 0))
  have k := witt_subspace_le_of_fin_place_ideal_lem_2 (mvpoly_poly_mem_of_prime_zmod_lem hl core_arithmetic_eq_lem_23628 (val_ne_zero_lem_46 combinatoricsGraphDef_634.le) (fun o => o.elim (∑ a ∈ univ.filter (· ≠ 0), u a * matrixDerivDef_4 p a P.τ ^ l) u) (by
    rintro (_ | a)
    exacts [sum_mem fun a ha => mul_mem (hu a) (pow_mem (polynomial_rings_mem_of_zmod_lem h matrix_linear_eq_lem_5414 (mem_filter.1 ha).2) _), hu a]))
  rw [map_div₀, div_le_one₀ (by simpa [zero_lt_iff] using hl.ne_zero)] at k
  obtain ⟨δ, hδ⟩ : ∃ δ : Option (Fin l) → O.ValueGroup, ∀ B, δ B = O.valuation (∑ a ∈ univ.filter (· ≠ 0),
    u a * (matrixDerivDef_4 p a P.τ ^ l - matrixDerivDef_4 p (zmodZmodDef p (matrixAbsDef_12 l B) *ᵥ a) (mvpolyPolyAbsDef_84 l B P.τ))) := ⟨_, fun _ => rfl⟩
  have k' : ∏ B, δ B ≤ O.valuation l := by
    refine le_of_eq_of_le ?_ k
    simp only [hδ, ← map_prod, mvpolyPolyZmodDef, map_sub, map_mul, map_sum, MvPolynomial.eval_X, MvPolynomial.eval_C, map_pow,
      MvPolynomial.eval_prod, Option.elim, mul_sub, sum_sub_distrib, matrixDerivDef_4, sub_self, zero_mul, sub_zero]
  simp only [← hδ] at g
  have g' : ∀ B a, a ≠ 0 → O.valuation (matrixDerivDef_4 p (zmodZmodDef p (matrixAbsDef_12 l B) *ᵥ a) (mvpolyPolyAbsDef_84 l B P.τ) - matrixDerivDef_4 p a P.τ ^ l) ≤ δ B :=
    fun B a ha => (Valuation.map_sub_swap _ _ _).trans_le (g B a (mem_filter.2 ⟨mem_univ _, ha⟩))
  have t : ∀ B, δ B < 1 → O.valuation (discrMatrixDef (mvpolyPolyAbsDef_84 l B P.τ) - discrMatrixDef P'.τ) ≤ max (δ B) (O.valuation l) := fun B b => by
    rw [← sub_sub_sub_cancel_right _ _ (discrMatrixDef P.τ ^ l)]
    exact Valuation.map_sub_le _ (val_le_of_det_prime_lem hl h combinatoricsGraphDef_634 polynomial_rings_prop_lem_1164 (h_mvpoly_poly_hyp_78 B) (h_le_hyp_2858 B ▸ convexMeasureDef_642) (max_lt b polynomial_rings_eq_lem_1228) (le_max_right _ _)
      fun a ha => (g' B a ha).trans (le_max_left _ _)) (hj.trans (le_max_right _ _))
  obtain ⟨S, s1, s2⟩ : ∃ S : Finset (Option (Fin l)), ∏ B ∈ S, max (δ B) (O.valuation l) ≤ O.valuation l ∧
      ∀ B ∈ S, δ B < 1 := by
    by_cases c : ∃ B, δ B ≤ O.valuation l
    · obtain ⟨B, b⟩ := c
      exact ⟨{B}, by simpa using b, by simpa using b.trans_lt polynomial_rings_eq_lem_1228⟩
    · push Not at c
      refine ⟨univ.filter (δ · < 1), le_trans ?_ k', fun B b => (mem_filter.1 b).2⟩
      simp only [fun B => max_eq_left (c B).le]
      exact prod_le_prod_of_subset_of_one_le (subset_univ _) fun B _ b => by simpa using b
  refine ⟨S, (prod_le_prod fun B b => t B (s2 B b)).trans s1, fun B b => ?_⟩
  have t1 := (t B (s2 B b)).trans_lt (max_lt (s2 B b) polynomial_rings_eq_lem_1228)
  have val_eq_of_prime_lem_22 : IsUnit (zmodZmodDef p (matrixAbsDef_12 l B)).det := (h_le_hyp_2858 B ▸ convexMeasureDef_642).isUnit
  obtain ⟨γ, hγ⟩ := CoreArithmeticNs172.zmod_eq_of_det_lem_12 (Fact.out : p.Prime).pos (M := M * (zmodZmodDef p (matrixAbsDef_12 l B))⁻¹) (by
    rw [det_mul, hM, ← h_le_hyp_2858 B, ← det_mul, mul_nonsing_inv _ val_eq_of_prime_lem_22, det_one])
  have core_arithmetic_le_lem_5014 : zmodZmodDef p γ.1 * zmodZmodDef p (matrixAbsDef_12 l B) = M := by rw [zmodZmodDef, hγ, nonsing_inv_mul_cancel_right _ _ val_eq_of_prime_lem_22]
  have coreArithmeticDef_1900 := ((core_arithmetic_eq_lem_20694.1.2 (mvpolyPolyAbsDef_84 l B P.τ) _).2 ⟨γ, rfl⟩).symm
  obtain ⟨Q, e, core_arithmetic_exists_lem_1208, core_arithmetic_eq_lem_8902⟩ := norm_le_of_inf_place_lem h h_step_hyp_322 h_step_hyp_6756 (coreArithmeticDef_1900 ▸ t1)
  refine ⟨t1, Q, γ.1 * matrixAbsDef_12 l B, e ▸ H.det_eq_lem_206 (H.matrix_linear_eq_lem_12986 γ _) (det_eq_lem_114 hl.pos B _).1,
    by rw [det_mul, γ.2, (det_eq_lem_114 hl.pos B P.τ).2, one_mul], (H.zmod_le_lem_74 _ _ _).trans core_arithmetic_le_lem_5014, e ▸ coreArithmeticDef_1900, e ▸ core_arithmetic_exists_lem_1208, e ▸ core_arithmetic_eq_lem_8902,
    fun a ha => ?_⟩
  obtain ⟨a, rfl⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det M).2 (hM ▸ convexMeasureDef_642).isUnit) a
  have a0 : a ≠ 0 := fun z => ha (by rw [z, mulVec_zero])
  have ex : matrixDerivDef_4 p (M *ᵥ a) Q.τ = matrixDerivDef_4 p (zmodZmodDef p (matrixAbsDef_12 l B) *ᵥ a) (mvpolyPolyAbsDef_84 l B P.τ) := by
    rw [matrixDerivDef_4, matrixDerivDef_4, e, ← core_arithmetic_le_lem_5014, ← mulVec_mulVec, core_arithmetic_prop_lem_1950.2.1]
  refine ⟨?_, _, nz (h_le_hyp_2858 B) a0, ex⟩
  rw [coreArithmeticDef_1900] at core_arithmetic_exists_lem_1208 core_arithmetic_eq_lem_8902
  have n := Valuation.map_sub_lt _ ((g' B a a0).trans_lt (s2 B b)) (hx a a0)
  have u4 := core_arithmetic_eventually_of_cont_lem h_step_hyp_322 (core_arithmetic_exists_lem_1208 ▸ t1)
  have h_eq_hyp_2792 := core_arithmetic_eventually_of_cont_lem h_step_hyp_6756 (core_arithmetic_eq_lem_8902 ▸ t1)
  have n' := Valuation.map_sub_lt _ n (show O.valuation (12 * p * P'.x p (M *ᵥ a) * (Q.c₄ * Q.c₆ - P'.c₄ * P'.c₆)) < 1 by
    rw [map_mul, map_mul, det_prime_val_ne_zero_lem h, one_mul]
    exact (mul_le_of_le_one_left' (witt_subspace_le_of_fin_place_ideal_lem_2 (mvpolyPolyDef_596 h (val_ne_zero_lem_46 h_step_hyp_322.le) ha))).trans_lt (core_arithmetic_prop_lem_1956 u4.le h_step_hyp_6756.le (core_arithmetic_exists_lem_1208 ▸ t1) (core_arithmetic_eq_lem_8902 ▸ t1)))
  rw [← ex, abelian_heights_eq_lem_1064 Q, abelian_heights_eq_lem_1064 P'] at n'
  refine lt_of_eq_of_lt ?_ n'
  rw [← one_mul (O.valuation (_ - _)), ← show O.valuation (12 * p * Q.c₄ * Q.c₆) = 1 by
    rw [map_mul, map_mul, det_prime_val_ne_zero_lem h, u4, h_eq_hyp_2792, one_mul, one_mul], ← map_mul]
  congr 1; ring

end
end AbelianHeightsNs304.I
