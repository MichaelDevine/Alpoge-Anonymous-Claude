import Mathlib
import Proofs.PolynomialRings.MatrixLinearNs184PolyNatDeg
import Proofs.MatrixLinear.MatrixLinearNs184CoeffEq530
import Proofs.WittSubspace.MatrixLinearNs184SetupAlgebraicNumbers

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MatrixLinearNs184

open Polynomial

variable {L : Type} [Field L]

namespace C

theorem poly_eq_lem_130 (G : L[X][X]) (y : L) :
    G.eval (Polynomial.C y) = (Bivariate.swap G).map (evalRingHom y) := by
  have hc : (evalRingHom y).comp (Polynomial.C : L →+* L[X]) = RingHom.id L :=
    RingHom.ext fun a => by simp
  induction G using Polynomial.induction_on' with
  | add p q hp hq => rw [eval_add, map_add, Polynomial.map_add, hp, hq]
  | monomial n f =>
    rw [Bivariate.swap_monomial, Polynomial.map_mul, Polynomial.map_map, hc, Polynomial.map_id,
      eval_monomial, Polynomial.map_C]
    simp

theorem poly_nat_deg_le_lem_22 (G : L[X][X]) (y : L) :
    (G.eval (Polynomial.C y)).natDegree ≤ polyNatDegDef G := by
  rw [poly_eq_lem_130]
  exact natDegree_map_le

theorem poly_ne_zero_lem_56 {m : ℕ} {towerBound : L[X][X]} (h : MatrixLinearNs232 m towerBound) (y : L) :
    towerBound.eval (Polynomial.C y) ≠ 0 := by
  rw [poly_eq_lem_130]
  exact matrix_linear_ne_zero_lem_60 (matrix_linear_iff_lem_774.mpr h) y

theorem poly_card_nat_deg_mem_lem_4 {p : L[X]} (hp : p ≠ 0) {S : Finset L} (hS : ∀ a, a ∈ S ↔ p.eval a = 0)
    (IsPolyCoeffNatDegLePred6 : p.natDegree ≤ S.card) :
    p.natDegree = S.card ∧ p = Polynomial.C p.leadingCoeff * ∏ a ∈ S, (X - Polynomial.C a) := by
  have hle : S.val ≤ p.roots := by
    rw [Multiset.le_iff_subset S.nodup]
    intro a ha
    exact (mem_roots hp).2 ((hS a).1 ha)
  have h1 : S.card ≤ Multiset.card p.roots := by
    simpa using Multiset.card_le_card hle
  have h2 : Multiset.card p.roots ≤ p.natDegree := card_roots' p
  have heq : S.val = p.roots := Multiset.eq_of_le_of_card_le hle (by simp only [Finset.card_val]; omega)
  have hr : Multiset.card p.roots = p.natDegree := by omega
  refine ⟨by omega, ?_⟩
  symm
  rw [Finset.prod_eq_multiset_prod, heq]
  exact C_leadingCoeff_mul_prod_multiset_X_sub_C hr

theorem det_le_of_matrix_lem_36 {k d : ℕ} (M : Matrix (Fin k) (Fin k) L[X][X])
    (hM : ∀ i j, polyNatDegDef (M i j) ≤ d) : polyNatDegDef M.det ≤ k * d := by
  unfold polyNatDegDef
  rw [Matrix.det_apply, map_sum]
  refine natDegree_sum_le_of_forall_le _ _ (fun σ _ => ?_)
  rw [Units.smul_def, map_zsmul, map_prod, zsmul_eq_mul]
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ i, (Bivariate.swap (M (σ i) i)).natDegree ≤ ∑ _i : Fin k, d :=
        Finset.sum_le_sum (fun i _ => hM _ _)
    _ = k * d := by simp

theorem combinatorics_graph_le_of_coeff_lem_6 {m1 log_sum_prod_exists_lem : ℕ} (F G : L[X][X][X]) (d : ℕ)
    (hF : ∀ k, polyNatDegDef (F.coeff k) ≤ d) (hG : ∀ k, polyNatDegDef (G.coeff k) ≤ d) (i j : Fin (m1 + log_sum_prod_exists_lem)) :
    polyNatDegDef (sylvester F G m1 log_sum_prod_exists_lem i j) ≤ d := by
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    · exact hG _
    · simp [polyNatDegDef]
  | right j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    · exact hF _
    · simp [polyNatDegDef]

end C

theorem IsMvpolyPolyPrimeLePred54 {m : ℕ} {h_step_hyp_4888 h_step_hyp_38168 : L[X][X]} (h1 : MatrixLinearNs232 m h_step_hyp_4888) (h2 : MatrixLinearNs232 m h_step_hyp_38168) :
    ∃ P Q : L[X], P.natDegree ≤ 3 * m ^ 2 ∧ Q.natDegree ≤ 3 * m ^ 2 ∧
      ∀ x : L, Full h_step_hyp_4888 h_step_hyp_38168 x → Q.eval x ≠ 0 ∧ P.eval x = Q.eval x * absDef_232 h_step_hyp_4888 h_step_hyp_38168 x := by
  classical
  obtain ⟨F, h_step_hyp_33128⟩ : ∃ F : L[X][X][X], F = h_step_hyp_4888.map (Polynomial.C : L[X] →+* L[X][X]) := ⟨_, rfl⟩
  obtain ⟨G, h_step_hyp_17858⟩ : ∃ G : L[X][X][X],
      G = h_step_hyp_38168.map (Polynomial.mapRingHom (Polynomial.C : L →+* L[X])) := ⟨_, rfl⟩
  obtain ⟨R, h_eq_hyp_7114⟩ : ∃ R : L[X][X], R = resultant F G (natDegDef_22 h_step_hyp_4888) (natDegDef_22 h_step_hyp_38168) := ⟨_, rfl⟩
  obtain ⟨n, h_step_hyp_60768⟩ : ∃ n : ℕ, n = natDegDef_22 h_step_hyp_4888 * polyNatDegDef h_step_hyp_38168 := ⟨_, rfl⟩
  have hm : 1 ≤ m := le_trans h1.2.1 h1.2.2.1
  have matrix_linear_eq_zero_lem_508 : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ hm
  have hnpos : 0 < n := h_step_hyp_60768 ▸ Nat.mul_pos h1.2.2.2.1 h2.2.1
  have hF : ∀ k, polyNatDegDef (F.coeff k) ≤ polyNatDegDef h_step_hyp_4888 := by
    intro k
    rw [h_step_hyp_33128, coeff_map]
    unfold polyNatDegDef
    rw [Bivariate.swap_C, natDegree_map_eq_of_injective C_injective]
    exact (C.coeff_nat_deg_iff_lem_6.mp le_rfl) k
  have hG : ∀ k, polyNatDegDef (G.coeff k) ≤ polyNatDegDef h_step_hyp_4888 := by
    intro k
    rw [h_step_hyp_17858, coeff_map, coe_mapRingHom]
    unfold polyNatDegDef
    rw [Bivariate.swap_map_C, natDegree_C]
    exact Nat.zero_le _
  have hR : polyNatDegDef R ≤ (natDegDef_22 h_step_hyp_4888 + natDegDef_22 h_step_hyp_38168) * polyNatDegDef h_step_hyp_4888 := by
    rw [h_eq_hyp_7114]
    exact C.det_le_of_matrix_lem_36 _ (C.combinatorics_graph_le_of_coeff_lem_6 F G _ hF hG)
  have hbound : (natDegDef_22 h_step_hyp_4888 + natDegDef_22 h_step_hyp_38168) * polyNatDegDef h_step_hyp_4888 ≤ 2 * m ^ 2 := by
    calc (natDegDef_22 h_step_hyp_4888 + natDegDef_22 h_step_hyp_38168) * polyNatDegDef h_step_hyp_4888 ≤ (m + m) * m :=
          Nat.mul_le_mul (Nat.add_le_add h1.2.2.2.2 h2.2.2.2.2) h1.2.2.1
      _ = 2 * m ^ 2 := by ring
  have hQ : ∀ k, (R.coeff k).natDegree ≤ 2 * m ^ 2 := fun k =>
    (C.coeff_nat_deg_iff_lem_6.mp (hR.trans hbound)) k
  refine ⟨Polynomial.C (n : L) * X * R.coeff n + R.coeff (n - 1), R.coeff n, ?_, ?_, ?_⟩
  · have e1 : (Polynomial.C (n : L) * X * R.coeff n).natDegree ≤ 1 + 2 * m ^ 2 :=
      natDegree_mul_le.trans (add_le_add ((natDegree_C_mul_le _ _).trans natDegree_X_le) (hQ n))
    have e2 := hQ (n - 1)
    refine (natDegree_add_le _ _).trans (max_le (by omega) (by omega))
  · have := hQ n
    omega
  intro x hx
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨linear_recurrence_eq_lem_96, core_arithmetic_eq_zero_lem_46⟩ : ∃ linear_recurrence_eq_lem_96 : L[X], linear_recurrence_eq_lem_96 = convex_measure_eq_lem_120 h_step_hyp_4888 x := ⟨_, rfl⟩
  have h_ne_zero_hyp_1668 : linear_recurrence_eq_lem_96 ≠ 0 := core_arithmetic_eq_zero_lem_46 ▸ C.matrix_linear_ne_zero_lem_60 h1 x
  obtain ⟨S1, h_step_hyp_51464⟩ : ∃ S1 : Finset L, S1 = matrix_linear_nonempty_lem_12 h_step_hyp_4888 x := ⟨_, rfl⟩
  have hS1 : ∀ y, y ∈ S1 ↔ linear_recurrence_eq_lem_96.eval y = 0 := fun y => by
    rw [h_step_hyp_51464, core_arithmetic_eq_zero_lem_46]
    unfold matrix_linear_nonempty_lem_12
    rw [Multiset.mem_toFinset, mem_roots (core_arithmetic_eq_zero_lem_46 ▸ h_ne_zero_hyp_1668), IsRoot.def]
  have h_card_hyp_100 : S1.card = natDegDef_22 h_step_hyp_4888 := h_step_hyp_51464 ▸ hx1
  obtain ⟨-, h_step_hyp_42144⟩ := C.poly_card_nat_deg_mem_lem_4 h_ne_zero_hyp_1668 hS1
    (by rw [h_card_hyp_100, core_arithmetic_eq_zero_lem_46]; unfold convex_measure_eq_lem_120; exact natDegree_map_le)
  obtain ⟨g, hg⟩ : ∃ g : L → L[X], ∀ y, g y = convex_measure_eq_lem_120 (Bivariate.swap h_step_hyp_38168) y := ⟨_, fun _ => rfl⟩
  have hgne : ∀ y, g y ≠ 0 := fun y => (hg y) ▸ C.matrix_linear_ne_zero_lem_60 (C.matrix_linear_iff_lem_774.mpr h2) y
  obtain ⟨CoreArithmeticNs2740, h_step_hyp_54950⟩ : ∃ CoreArithmeticNs2740 : L → Finset L, ∀ y, CoreArithmeticNs2740 y = matrix_linear_nonempty_lem_12 (Bivariate.swap h_step_hyp_38168) y :=
    ⟨_, fun _ => rfl⟩
  have hS2 : ∀ y x', x' ∈ CoreArithmeticNs2740 y ↔ (g y).eval x' = 0 := fun y x' => by
    rw [h_step_hyp_54950, hg]
    unfold matrix_linear_nonempty_lem_12
    rw [Multiset.mem_toFinset, mem_roots (hg y ▸ hgne y), IsRoot.def]
  have h_step_hyp_8424 : ∀ y ∈ S1, (CoreArithmeticNs2740 y).card = polyNatDegDef h_step_hyp_38168 := by
    intro y hy
    rw [h_step_hyp_54950]
    exact hx2 y (h_step_hyp_51464 ▸ hy)
  have h_mem_hyp_894 : ∀ y ∈ S1,
      g y = Polynomial.C (g y).leadingCoeff * ∏ a ∈ CoreArithmeticNs2740 y, (X - Polynomial.C a) := fun y hy =>
    (C.poly_card_nat_deg_mem_lem_4 (hgne y) (hS2 y)
      (by rw [h_step_hyp_8424 y hy, hg]; unfold convex_measure_eq_lem_120; exact natDegree_map_le)).2
  have hc : (evalRingHom x).comp (Polynomial.C : L →+* L[X]) = RingHom.id L :=
    RingHom.ext fun a => by simp
  have hF' : F.map (Polynomial.mapRingHom (evalRingHom x)) = linear_recurrence_eq_lem_96.map Polynomial.C := by
    rw [h_step_hyp_33128, core_arithmetic_eq_zero_lem_46]
    unfold convex_measure_eq_lem_120
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1
    exact RingHom.ext fun a => by simp
  have hG' : G.map (Polynomial.mapRingHom (evalRingHom x)) = h_step_hyp_38168 := by
    rw [h_step_hyp_17858, Polynomial.map_map]
    have : (Polynomial.mapRingHom (evalRingHom x)).comp
        (Polynomial.mapRingHom (Polynomial.C : L →+* L[X])) = RingHom.id L[X] :=
      RingHom.ext fun c => by simp [hc]
    rw [this, Polynomial.map_id]
  have h_step_hyp_25648 : R.map (evalRingHom x) = resultant (linear_recurrence_eq_lem_96.map Polynomial.C) h_step_hyp_38168 (natDegDef_22 h_step_hyp_4888) (natDegDef_22 h_step_hyp_38168) := by
    have h := resultant_map_map F G (natDegDef_22 h_step_hyp_4888) (natDegDef_22 h_step_hyp_38168) (Polynomial.mapRingHom (evalRingHom x))
    rw [hF', hG', coe_mapRingHom] at h
    rw [h, h_eq_hyp_7114]
  have h_poly_hyp_24 : linear_recurrence_eq_lem_96.map Polynomial.C = Polynomial.C (Polynomial.C linear_recurrence_eq_lem_96.leadingCoeff) *
      ∏ a ∈ S1, (X - Polynomial.C (Polynomial.C a)) := by
    conv_lhs => rw [h_step_hyp_42144]
    simp [Polynomial.map_prod]
  have h_poly_nat_deg_mem_hyp : (∏ a ∈ S1, (X - Polynomial.C (Polynomial.C a) : L[X][X])).natDegree = natDegDef_22 h_step_hyp_4888 := by
    rw [natDegree_finsetProd_X_sub_C_eq_card, h_card_hyp_100]
  have h_step_hyp_54514 : R.map (evalRingHom x) =
      Polynomial.C (linear_recurrence_eq_lem_96.leadingCoeff ^ natDegDef_22 h_step_hyp_38168) * ∏ a ∈ S1, g a := by
    rw [h_step_hyp_25648, h_poly_hyp_24, resultant_C_mul_left]
    conv_lhs => rw [← h_poly_nat_deg_mem_hyp]
    rw [resultant_prod_left S1 (fun a => (X - Polynomial.C (Polynomial.C a) : L[X][X])) h_step_hyp_38168 (natDegDef_22 h_step_hyp_38168)
      (by simp) le_rfl, map_pow]
    congr 1
    refine Finset.prod_congr rfl (fun a _ => ?_)
    rw [natDegree_X_sub_C, resultant_X_sub_C_left (g := h_step_hyp_38168) (n := natDegDef_22 h_step_hyp_38168) (r := Polynomial.C a) le_rfl, hg,
      C.poly_eq_lem_130]
    rfl
  obtain ⟨T, h_step_hyp_60652⟩ : ∃ T : Finset (L × L),
      T = (S1 ×ˢ S1.biUnion CoreArithmeticNs2740).filter (fun p => p.2 ∈ CoreArithmeticNs2740 p.1) := ⟨_, rfl⟩
  have hT : ∀ p, p ∈ T ↔ p.1 ∈ S1 ∧ p.2 ∈ CoreArithmeticNs2740 p.1 := by
    intro p
    rw [h_step_hyp_60652, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨h_eq_hyp_8490, _⟩, h2'⟩
      exact ⟨h_eq_hyp_8490, h2'⟩
    · rintro ⟨h_eq_hyp_8490, h2'⟩
      exact ⟨⟨h_eq_hyp_8490, Finset.mem_biUnion.2 ⟨_, h_eq_hyp_8490, h2'⟩⟩, h2'⟩
  obtain ⟨c, h_step_hyp_53444⟩ : ∃ c : L, c = linear_recurrence_eq_lem_96.leadingCoeff ^ natDegDef_22 h_step_hyp_38168 * ∏ a ∈ S1, (g a).leadingCoeff :=
    ⟨_, rfl⟩
  have h_ne_zero_hyp_144 : c ≠ 0 := by
    rw [h_step_hyp_53444]
    exact mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.2 h_ne_zero_hyp_1668))
      (Finset.prod_ne_zero_iff.2 fun a _ => leadingCoeff_ne_zero.2 (hgne a))
  have hres : R.map (evalRingHom x) = Polynomial.C c * ∏ p ∈ T, (X - Polynomial.C p.2) := by
    rw [h_step_hyp_54514, Finset.prod_congr rfl h_mem_hyp_894, Finset.prod_mul_distrib,
      Finset.prod_finset_product T S1 CoreArithmeticNs2740 hT (f := fun p => X - Polynomial.C p.2), h_step_hyp_53444,
      map_mul, map_prod, mul_assoc]
  have hTcard : T.card = n := by
    rw [Finset.card_eq_sum_ones, Finset.sum_finset_product T S1 CoreArithmeticNs2740 hT]
    simp only [Finset.sum_const, smul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl h_step_hyp_8424, Finset.sum_const, smul_eq_mul, h_card_hyp_100, h_step_hyp_60768]
  have h_step_hyp_18768 : (∏ p ∈ T, (X - Polynomial.C p.2) : L[X]).Monic :=
    monic_prod_of_monic _ _ (fun p _ => monic_X_sub_C _)
  have IsPolyCoeffNatDegLePred6 : (∏ p ∈ T, (X - Polynomial.C p.2) : L[X]).natDegree = n := by
    rw [natDegree_finsetProd_X_sub_C_eq_card, hTcard]
  have hnext : (∏ p ∈ T, (X - Polynomial.C p.2) : L[X]).nextCoeff = -∑ p ∈ T, p.2 :=
    prod_X_sub_C_nextCoeff (s := T) (fun p => p.2)
  have h_step_hyp_40776 : ∀ k, (R.coeff k).eval x = (R.map (evalRingHom x)).coeff k := fun k => by
    rw [coeff_map, coe_evalRingHom]
  have hQx : (R.coeff n).eval x = c := by
    rw [h_step_hyp_40776, hres, coeff_C_mul, ← IsPolyCoeffNatDegLePred6, h_step_hyp_18768.coeff_natDegree, mul_one]
  have hPx : (R.coeff (n - 1)).eval x = c * (-∑ p ∈ T, p.2) := by
    rw [h_step_hyp_40776, hres, coeff_C_mul, ← hnext, nextCoeff_of_natDegree_pos (by omega), IsPolyCoeffNatDegLePred6]
  have hsum : ∑ p ∈ T, p.2 = ∑ y ∈ matrix_linear_nonempty_lem_12 h_step_hyp_4888 x, ∑ x' ∈ matrix_linear_nonempty_lem_12 (Bivariate.swap h_step_hyp_38168) y, x' := by
    rw [Finset.sum_finset_product T S1 CoreArithmeticNs2740 hT, h_step_hyp_51464]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [h_step_hyp_54950]
  refine ⟨by rw [hQx]; exact h_ne_zero_hyp_144, ?_⟩
  rw [absDef_232, ← hsum, ← h_step_hyp_60768]
  simp only [eval_add, eval_mul, eval_C, eval_X]
  rw [hQx, hPx]
  ring

end MatrixLinearNs184
