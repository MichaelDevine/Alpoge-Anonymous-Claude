import Mathlib
import Proofs.PolynomialRings.MatrixLinearNs184PolyNatDeg
import Proofs.MatrixLinear.MatrixLinearNs184CoeffEq530

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MatrixLinearNs184

open Polynomial

namespace C.PolynomialRingsNs46

variable {L : Type} [Field L]

theorem nat_deg_le_lem_236 (h : L[X]) : (C h : L[X][X]) ∈ box h.natDegree 0 := by
  refine ⟨?_, ?_⟩
  · show (Bivariate.swap (C h)).natDegree ≤ h.natDegree
    rw [Bivariate.swap_C]
    exact natDegree_map_le
  · show (C h : L[X][X]).natDegree ≤ 0
    rw [natDegree_C]

theorem nat_deg_le_lem_120 (q : L[X]) : (q.map C : L[X][X]) ∈ box 0 q.natDegree := by
  refine ⟨?_, ?_⟩
  · show (Bivariate.swap (q.map C)).natDegree ≤ 0
    rw [Bivariate.swap_map_C, natDegree_C]
  · show (q.map C).natDegree ≤ q.natDegree
    exact natDegree_map_le

theorem nat_deg_le_lem_144 : (1 : L[X][X]) ∈ box 0 0 := by
  refine ⟨?_, ?_⟩
  · show (Bivariate.swap (1 : L[X][X])).natDegree ≤ 0
    rw [map_one, natDegree_one]
  · show (1 : L[X][X]).natDegree ≤ 0
    rw [natDegree_one]

theorem polynomial_rings_mem_lem_280 {p q : ℕ} {G : L[X][X]} (hG : G ∈ box p q) (n : ℕ) :
    G ^ n ∈ box (n * p) (n * q) := by
  induction n with
  | zero =>
    simp only [pow_zero, zero_mul]
    exact nat_deg_le_lem_144
  | succ n ih =>
    rw [pow_succ, add_mul, one_mul, add_mul, one_mul]
    exact MatrixLinearNs184.C.matrix_linear_mem_lem_1666 ih hG

noncomputable def IsMvpolyPolySuppLePred16 (m : ℕ) (constantZero WittSubspaceNs1172 q : L[X]) : L[X] :=
  ∑ i ∈ Finset.range (m + 1), C (q.coeff i) * constantZero ^ i * WittSubspaceNs1172 ^ (m - i)

theorem nat_deg_le_lem_30 {m E : ℕ} {constantZero WittSubspaceNs1172 : L[X]} (h0 : constantZero.natDegree ≤ E)
    (h1 : WittSubspaceNs1172.natDegree ≤ E) (q : L[X]) : (IsMvpolyPolySuppLePred16 m constantZero WittSubspaceNs1172 q).natDegree ≤ m * E := by
  unfold IsMvpolyPolySuppLePred16
  refine natDegree_sum_le_of_forall_le _ _ (fun i hi => ?_)
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  calc (C (q.coeff i) * constantZero ^ i * WittSubspaceNs1172 ^ (m - i)).natDegree
      ≤ (C (q.coeff i) * constantZero ^ i).natDegree + (WittSubspaceNs1172 ^ (m - i)).natDegree := natDegree_mul_le
    _ ≤ (0 + i * E) + (m - i) * E :=
        add_le_add (natDegree_mul_le.trans
          (add_le_add (natDegree_C _).le (natDegree_pow_le_of_le i h0)))
          (natDegree_pow_le_of_le _ h1)
    _ = m * E := by rw [zero_add, ← add_mul, Nat.add_sub_cancel' hi']

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1354 {m : ℕ} {constantZero WittSubspaceNs1172 q : L[X]} (hq : q.natDegree ≤ m) (x : L)
    (hx : WittSubspaceNs1172.eval x ≠ 0) :
    (IsMvpolyPolySuppLePred16 m constantZero WittSubspaceNs1172 q).eval x = WittSubspaceNs1172.eval x ^ m * q.eval (constantZero.eval x / WittSubspaceNs1172.eval x) := by
  unfold IsMvpolyPolySuppLePred16
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hq), Finset.mul_sum, eval_finsetSum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have deriv_coeff_nat_deg_le_lem_6 : WittSubspaceNs1172.eval x ^ m = WittSubspaceNs1172.eval x ^ i * WittSubspaceNs1172.eval x ^ (m - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hi']
  simp only [eval_mul, eval_C, eval_pow]
  rw [deriv_coeff_nat_deg_le_lem_6, div_pow]
  field_simp

noncomputable def subst (m : ℕ) (constantZero WittSubspaceNs1172 h_le_hyp_9050 h_step_hyp_36096 : L[X]) (G : L[X][X]) : L[X][X] :=
  ∑ j ∈ Finset.range (m + 1),
    C (IsMvpolyPolySuppLePred16 m constantZero WittSubspaceNs1172 (G.coeff j)) * (h_le_hyp_9050.map C) ^ j * (h_step_hyp_36096.map C) ^ (m - j)

theorem polynomial_rings_mem_of_nat_deg_lem {m E : ℕ} {constantZero WittSubspaceNs1172 h_le_hyp_9050 h_step_hyp_36096 : L[X]} (h0 : constantZero.natDegree ≤ E)
    (h1 : WittSubspaceNs1172.natDegree ≤ E) (h_deriv_hyp_28 : h_le_hyp_9050.natDegree ≤ E) (h_eq_hyp_8490 : h_step_hyp_36096.natDegree ≤ E)
    (G : L[X][X]) : subst m constantZero WittSubspaceNs1172 h_le_hyp_9050 h_step_hyp_36096 G ∈ box (m * E) (m * E) := by
  rw [← MatrixLinearNs184.C.submodule_iff_lem_196]
  refine Submodule.sum_mem _ (fun j hj => ?_)
  rw [MatrixLinearNs184.C.submodule_iff_lem_196]
  have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have a1 : (C (IsMvpolyPolySuppLePred16 m constantZero WittSubspaceNs1172 (G.coeff j)) : L[X][X]) ∈ box (m * E) 0 :=
    MatrixLinearNs184.C.matrix_linear_subset_lem_60 (nat_deg_le_lem_30 h0 h1 _) le_rfl (nat_deg_le_lem_236 _)
  have a2 : (h_le_hyp_9050.map C) ^ j ∈ box 0 (j * E) :=
    MatrixLinearNs184.C.matrix_linear_subset_lem_60 (by simp) (Nat.mul_le_mul_left _ h_deriv_hyp_28) (polynomial_rings_mem_lem_280 (nat_deg_le_lem_120 h_le_hyp_9050) j)
  have a3 : (h_step_hyp_36096.map C) ^ (m - j) ∈ box 0 ((m - j) * E) :=
    MatrixLinearNs184.C.matrix_linear_subset_lem_60 (by simp) (Nat.mul_le_mul_left _ h_eq_hyp_8490)
      (polynomial_rings_mem_lem_280 (nat_deg_le_lem_120 h_step_hyp_36096) (m - j))
  have := MatrixLinearNs184.C.matrix_linear_mem_lem_1666 (MatrixLinearNs184.C.matrix_linear_mem_lem_1666 a1 a2) a3
  refine MatrixLinearNs184.C.matrix_linear_subset_lem_60 (by simp) ?_ this
  have : 0 + j * E + (m - j) * E = (j + (m - j)) * E := by ring
  rw [this, Nat.add_sub_cancel' hj']

theorem polynomial_rings_eq_lem_124 {m : ℕ} {constantZero WittSubspaceNs1172 h_le_hyp_9050 h_step_hyp_36096 : L[X]} {G : L[X][X]} (hG : G ∈ box m m)
    (x y : L) (hx : WittSubspaceNs1172.eval x ≠ 0) (hy : h_step_hyp_36096.eval y ≠ 0) :
    evalEval x y (subst m constantZero WittSubspaceNs1172 h_le_hyp_9050 h_step_hyp_36096 G) = WittSubspaceNs1172.eval x ^ m * h_step_hyp_36096.eval y ^ m *
      evalEval (constantZero.eval x / WittSubspaceNs1172.eval x) (h_le_hyp_9050.eval y / h_step_hyp_36096.eval y) G := by
  have h_step_hyp_59642 : G.natDegree < m + 1 := Nat.lt_succ_of_le hG.2
  have matrix_linear_eq_lem_10524 : ∀ j, (G.coeff j).natDegree ≤ m := fun j => (MatrixLinearNs184.C.coeff_nat_deg_iff_lem_6.mp hG.1) j
  unfold subst
  rw [evalEval_finsetSum]
  conv_rhs => rw [evalEval, eval_eq_sum_range' h_step_hyp_59642, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [evalEval_mul, evalEval_mul, evalEval_C, evalEval_pow, evalEval_pow, evalEval_map_C,
    evalEval_map_C, polynomial_rings_eq_of_mvpoly_poly_lem_1354 (matrix_linear_eq_lem_10524 j) x hx, eval_mul, eval_pow, eval_C]
  have deriv_coeff_nat_deg_le_lem_6 : h_step_hyp_36096.eval y ^ m = h_step_hyp_36096.eval y ^ j * h_step_hyp_36096.eval y ^ (m - j) := by
    rw [← pow_add, Nat.add_sub_cancel' hj']
  rw [deriv_coeff_nat_deg_le_lem_6, div_pow]
  field_simp


theorem nat_deg_eq_zero_lem_22 : polyNatDegDef (1 : L[X][X]) = 0 := by
  unfold polyNatDegDef
  rw [map_one, natDegree_one]

theorem polynomial_rings_eq_zero_lem_54 (u : (L[X][X])ˣ) : polyNatDegDef (u : L[X][X]) = 0 ∧ natDegDef_22 (u : L[X][X]) = 0 := by
  have h := congrArg (fun G : L[X][X] => (polyNatDegDef G, natDegDef_22 G)) u.mul_inv
  simp only [Prod.mk.injEq] at h
  rw [MatrixLinearNs184.C.matrix_linear_ne_zero_lem_618 u.ne_zero u⁻¹.ne_zero, MatrixLinearNs184.C.nat_deg_mem_lem_2 u.ne_zero u⁻¹.ne_zero, nat_deg_eq_zero_lem_22] at h
  have h2 : natDegDef_22 (1 : L[X][X]) = 0 := natDegree_one
  rw [h2] at h
  omega

theorem polynomial_rings_ne_zero_lem_124 (u : (L[X][X])ˣ) (x y : L) : evalEval x y (u : L[X][X]) ≠ 0 := by
  intro h
  have := congrArg (evalEval x y) u.mul_inv
  rw [evalEval_mul, h, zero_mul, evalEval_one] at this
  exact zero_ne_one this

theorem polynomial_rings_eq_zero_of_irred_lem_2 {f : L[X][X]} (hf : Irreducible f) : 1 ≤ polyNatDegDef f + natDegDef_22 f := by
  by_contra h
  have hX : polyNatDegDef f = 0 := by omega
  have hY : natDegDef_22 f = 0 := by omega
  have h1 : f = C (f.coeff 0) := eq_C_of_natDegree_eq_zero hY
  have h2 : (f.coeff 0).natDegree = 0 :=
    Nat.le_zero.mp (MatrixLinearNs184.C.coeff_nat_deg_iff_lem_6.mp (le_of_eq hX) 0)
  have h3 : f.coeff 0 = C ((f.coeff 0).coeff 0) := eq_C_of_natDegree_eq_zero h2
  have hc : (f.coeff 0).coeff 0 ≠ 0 := by
    intro hc
    apply hf.ne_zero
    rw [h1, h3, hc, C_0, C_0]
  apply hf.not_isUnit
  rw [h1, h3]
  exact isUnit_C.mpr (isUnit_C.mpr (Ne.isUnit hc))

theorem card_ne_zero_of_irred_lem (s : Multiset L[X][X]) (hs : ∀ f ∈ s, Irreducible f) :
    s.prod ≠ 0 ∧ Multiset.card s ≤ polyNatDegDef s.prod + natDegDef_22 s.prod := by
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨by simp, by simp⟩
  | cons a s ih =>
    have ha : Irreducible a := hs a (Multiset.mem_cons_self a s)
    obtain ⟨h0, hle⟩ := ih (fun f hf => hs f (Multiset.mem_cons_of_mem hf))
    refine ⟨?_, ?_⟩
    · rw [Multiset.prod_cons]
      exact mul_ne_zero ha.ne_zero h0
    · rw [Multiset.prod_cons, Multiset.card_cons, MatrixLinearNs184.C.matrix_linear_ne_zero_lem_618 ha.ne_zero h0,
        MatrixLinearNs184.C.nat_deg_mem_lem_2 ha.ne_zero h0]
      have := polynomial_rings_eq_zero_of_irred_lem_2 ha
      omega

theorem polynomial_rings_le_lem_94 {f G : L[X][X]} (hG : G ≠ 0) (h : f ∣ G) :
    polyNatDegDef f ≤ polyNatDegDef G ∧ natDegDef_22 f ≤ natDegDef_22 G := by
  obtain ⟨r, rfl⟩ := h
  have hf : f ≠ 0 := left_ne_zero_of_mul hG
  have hr : r ≠ 0 := right_ne_zero_of_mul hG
  rw [MatrixLinearNs184.C.matrix_linear_ne_zero_lem_618 hf hr, MatrixLinearNs184.C.nat_deg_mem_lem_2 hf hr]
  omega

theorem polynomial_rings_le_of_card_lem_4 {m : ℕ} {f : L[X][X]} (hf : f ≠ 0) (hb : polyNatDegDef f ≤ m)
    (P : Finset (L × L)) (hP : ∀ z ∈ P, z ∈ polyAbsDef f)
    (hinj : Set.InjOn Prod.fst (↑P : Set (L × L))) (hc : m < P.card) : 1 ≤ natDegDef_22 f := by
  classical
  by_contra h
  have hY : natDegDef_22 f = 0 := by omega
  have h1 : f = C (f.coeff 0) := eq_C_of_natDegree_eq_zero hY
  have IsPolyCoeffNatDegLePred6 : (f.coeff 0).natDegree ≤ m := MatrixLinearNs184.C.coeff_nat_deg_iff_lem_6.mp hb 0
  have hz : f.coeff 0 = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (P.image Prod.fst)
    · intro x hx
      obtain ⟨z, h_step_hyp_8818, rfl⟩ := Finset.mem_image.mp hx
      have := hP z h_step_hyp_8818
      change evalEval z.1 z.2 f = 0 at this
      rw [h1, evalEval_C] at this
      exact this
    · rw [Finset.card_image_of_injOn hinj]
      omega
  apply hf
  rw [h1, hz, C_0]

theorem card_ne_zero_lem_16 {f : L[X][X]} (hf : f ≠ 0) : Bivariate.swap f ≠ 0 := by
  intro h
  apply hf
  rw [← Bivariate.swap_swap_apply f, h, map_zero]

theorem polynomial_rings_le_of_card_lem {m : ℕ} {f : L[X][X]} (hf : f ≠ 0) (hb : natDegDef_22 f ≤ m)
    (P : Finset (L × L)) (hP : ∀ z ∈ P, z ∈ polyAbsDef f)
    (hinj : Set.InjOn Prod.snd (↑P : Set (L × L))) (hc : m < P.card) : 1 ≤ polyNatDegDef f := by
  classical
  have key := polynomial_rings_le_of_card_lem_4 (m := m) (card_ne_zero_lem_16 hf)
    (by rw [MatrixLinearNs184.C.matrix_linear_eq_lem_12712]; exact hb) (P.image Prod.swap) ?_ ?_ ?_
  · rwa [MatrixLinearNs184.C.matrix_linear_iff_lem_50] at key
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    rw [MatrixLinearNs184.C.matrix_linear_iff_lem_618, Prod.swap_swap]
    exact hP w hw
  · intro a ha b hb' hab
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb')
    have : z = w := hinj (Finset.mem_coe.mpr hz) (Finset.mem_coe.mpr hw) hab
    rw [this]
  · rw [Finset.card_image_of_injective _ Prod.swap_injective]
    exact hc

theorem polynomial_rings_eq_zero_of_card_lem_4 (G : L[X][X]) (hG : G ≠ 0) :
    ∃ S : Finset L, S.card ≤ polyNatDegDef G ∧ ∀ x : L, G.map (evalRingHom x) = 0 → x ∈ S := by
  classical
  have hlc : G.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hG
  refine ⟨G.leadingCoeff.roots.toFinset, ?_, fun x hx => ?_⟩
  · exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      (MatrixLinearNs184.C.coeff_nat_deg_iff_lem_6.mp le_rfl G.natDegree))
  · rw [Multiset.mem_toFinset, mem_roots hlc, IsRoot.def]
    have := congrArg (fun P : L[X] => P.coeff G.natDegree) hx
    simpa [coeff_map] using this

theorem coeff_eq_lem_538 (G : L[X][X]) (y : L) (i : ℕ) :
    (G.eval (C y)).coeff i = ((Bivariate.swap G).coeff i).eval y := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a =>
    rw [Bivariate.swap_monomial, coeff_mul_C, coeff_map, eval_monomial, ← C_pow, coeff_mul_C]
    simp

end C.PolynomialRingsNs46

theorem PolynomialRingsNs2174 {L : Type} [Field L] {m E : ℕ} {G : L[X][X]} (hG : G ∈ box m m)
    (constantZero WittSubspaceNs1172 h_le_hyp_9050 h_step_hyp_36096 : L[X]) (h0 : constantZero.natDegree ≤ E) (h1 : WittSubspaceNs1172.natDegree ≤ E)
    (h_deriv_hyp_28 : h_le_hyp_9050.natDegree ≤ E) (h_eq_hyp_8490 : h_step_hyp_36096.natDegree ≤ E) :
    ∃ IsPrimeAbsMemPred ∈ box (m * E) (m * E), ∀ x y : L, WittSubspaceNs1172.eval x ≠ 0 → h_step_hyp_36096.eval y ≠ 0 →
      evalEval x y IsPrimeAbsMemPred = WittSubspaceNs1172.eval x ^ m * h_step_hyp_36096.eval y ^ m *
        evalEval (constantZero.eval x / WittSubspaceNs1172.eval x) (h_le_hyp_9050.eval y / h_step_hyp_36096.eval y) G :=
  ⟨C.PolynomialRingsNs46.subst m constantZero WittSubspaceNs1172 h_le_hyp_9050 h_step_hyp_36096 G, C.PolynomialRingsNs46.polynomial_rings_mem_of_nat_deg_lem h0 h1 h_deriv_hyp_28 h_eq_hyp_8490 G,
    fun x y hx hy => C.PolynomialRingsNs46.polynomial_rings_eq_lem_124 hG x y hx hy⟩

theorem ArtinGaloisNs1898 {L : Type} [Field L] {m : ℕ} {CoreArithmeticNs1748 : L[X][X]} (h_eq_hyp_1070 : CoreArithmeticNs1748 ≠ 0) (prod_prop_lem : CoreArithmeticNs1748 ∈ box m m) :
    (∃ F : Finset L[X][X], F.card ≤ 2 * m ∧
      (∀ f ∈ F, Irreducible f ∧ f ∣ CoreArithmeticNs1748 ∧ f ∈ box m m) ∧
      (∀ f ∈ F, ∀ g ∈ F, Associated f g → f = g) ∧
      (∀ g : L[X][X], Irreducible g → g ∣ CoreArithmeticNs1748 → ∃ f ∈ F, Associated g f) ∧
      polyAbsDef CoreArithmeticNs1748 ⊆ ⋃ f ∈ F, polyAbsDef f ∧
      (∀ f ∈ F, ∀ P : Finset (L × L), (↑P : Set (L × L)) ⊆ polyAbsDef f →
        Set.InjOn Prod.fst (↑P : Set (L × L)) → Set.InjOn Prod.snd (↑P : Set (L × L)) →
        m < P.card → MatrixLinearNs232 m f)) ∧
    (∃ S : Finset L, S.card ≤ m ∧ ∀ x : L, CoreArithmeticNs1748.map (evalRingHom x) = 0 → x ∈ S) ∧
    (∃ S : Finset L, S.card ≤ m ∧ ∀ y : L, CoreArithmeticNs1748.eval (C y) = 0 → y ∈ S) := by
  classical
  set s := UniqueFactorizationMonoid.factors CoreArithmeticNs1748 with hs
  have hirr : ∀ f ∈ s, Irreducible f := UniqueFactorizationMonoid.irreducible_of_factor
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod h_eq_hyp_1070
  obtain ⟨hp0, h_mvpoly_poly_ne_zero_hyp_4⟩ := C.PolynomialRingsNs46.card_ne_zero_of_irred_lem s hirr
  have h_det_hyp_82 := (C.PolynomialRingsNs46.polynomial_rings_eq_zero_lem_54 u)
  have h_step_hyp_26510 : polyNatDegDef s.prod + natDegDef_22 s.prod = polyNatDegDef CoreArithmeticNs1748 + natDegDef_22 CoreArithmeticNs1748 := by
    rw [← hu, MatrixLinearNs184.C.matrix_linear_ne_zero_lem_618 hp0 u.ne_zero, MatrixLinearNs184.C.nat_deg_mem_lem_2 hp0 u.ne_zero, h_det_hyp_82.1, h_det_hyp_82.2]
    omega
  let F : Finset L[X][X] := s.toFinset.image (fun q => Quot.out (Associates.mk q))
  have h_step_hyp_888 : ∀ f ∈ F, ∃ q ∈ s, f = Quot.out (Associates.mk q) := by
    intro f hf
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hf
    exact ⟨q, Multiset.mem_toFinset.mp hq, rfl⟩
  have h_mem_hyp_1384 : ∀ q ∈ s, Quot.out (Associates.mk q) ∈ F := by
    intro q hq
    exact Finset.mem_image.mpr ⟨q, Multiset.mem_toFinset.mpr hq, rfl⟩
  have h_step_hyp_2004 : ∀ f ∈ F, Irreducible f ∧ f ∣ CoreArithmeticNs1748 ∧ f ∈ box m m := by
    intro f hf
    obtain ⟨q, hq, rfl⟩ := h_step_hyp_888 f hf
    have h_step_hyp_62192 := Associates.mk_quot_out q
    have hI : Irreducible (Quot.out (Associates.mk q)) := h_step_hyp_62192.irreducible_iff.mpr (hirr q hq)
    have hD : Quot.out (Associates.mk q) ∣ CoreArithmeticNs1748 :=
      (h_step_hyp_62192.dvd_iff_dvd_left).mpr (UniqueFactorizationMonoid.dvd_of_mem_factors hq)
    have IsPolyCoeffNatDegLePred6 := C.PolynomialRingsNs46.polynomial_rings_le_lem_94 h_eq_hyp_1070 hD
    exact ⟨hI, hD, IsPolyCoeffNatDegLePred6.1.trans prod_prop_lem.1, IsPolyCoeffNatDegLePred6.2.trans prod_prop_lem.2⟩
  refine ⟨⟨F, ?_, h_step_hyp_2004, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · calc F.card ≤ s.toFinset.card := Finset.card_image_le
      _ ≤ Multiset.card s := Multiset.toFinset_card_le _
      _ ≤ 2 * m := by
        have := prod_prop_lem.1
        have := prod_prop_lem.2
        omega
  · intro f hf g hg hfg
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨q', -, rfl⟩ := Finset.mem_image.mp hg
    have h : Associates.mk q = Associates.mk q' := Associates.mk_eq_mk_iff_associated.mpr
      (((Associates.mk_quot_out q).symm.trans hfg).trans (Associates.mk_quot_out q'))
    simp only [h]
  · intro g hg hdvd
    obtain ⟨q, hq, hgq⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd h_eq_hyp_1070 hg hdvd
    exact ⟨Quot.out (Associates.mk q), h_mem_hyp_1384 q hq, hgq.trans (Associates.mk_quot_out q).symm⟩
  · intro z hz
    change evalEval z.1 z.2 CoreArithmeticNs1748 = 0 at hz
    rw [← hu, evalEval_mul, mul_eq_zero] at hz
    rcases hz with hz | hz
    · rw [evalEval_multiset_prod, Multiset.prod_eq_zero_iff] at hz
      obtain ⟨q, hq, polynomial_rings_eq_lem_1442⟩ := Multiset.mem_map.mp hz
      refine Set.mem_iUnion₂.mpr ⟨Quot.out (Associates.mk q), h_mem_hyp_1384 q hq, ?_⟩
      obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := (Associates.mk_quot_out q).symm
      change evalEval z.1 z.2 (Quot.out (Associates.mk q)) = 0
      rw [← core_arithmetic_eq_lem_15176, evalEval_mul, polynomial_rings_eq_lem_1442, zero_mul]
    · exact absurd hz (C.PolynomialRingsNs46.polynomial_rings_ne_zero_lem_124 u z.1 z.2)
  · intro f hf P hP h1 h2 hc
    obtain ⟨hI, -, hb⟩ := h_step_hyp_2004 f hf
    have hP' : ∀ z ∈ P, z ∈ polyAbsDef f := fun z hz => hP (Finset.mem_coe.mpr hz)
    exact ⟨hI, C.PolynomialRingsNs46.polynomial_rings_le_of_card_lem hI.ne_zero hb.2 P hP' h2 hc, hb.1,
      C.PolynomialRingsNs46.polynomial_rings_le_of_card_lem_4 hI.ne_zero hb.1 P hP' h1 hc, hb.2⟩
  · obtain ⟨S, hS, h_sum_hyp_82⟩ := C.PolynomialRingsNs46.polynomial_rings_eq_zero_of_card_lem_4 CoreArithmeticNs1748 h_eq_hyp_1070
    exact ⟨S, hS.trans prod_prop_lem.1, h_sum_hyp_82⟩
  · obtain ⟨S, hS, h_sum_hyp_82⟩ := C.PolynomialRingsNs46.polynomial_rings_eq_zero_of_card_lem_4 (Bivariate.swap CoreArithmeticNs1748) (C.PolynomialRingsNs46.card_ne_zero_lem_16 h_eq_hyp_1070)
    refine ⟨S, hS.trans (by rw [MatrixLinearNs184.C.matrix_linear_eq_lem_12712]; exact prod_prop_lem.2), fun y hy => h_sum_hyp_82 y ?_⟩
    ext i
    rw [coeff_map, coe_evalRingHom, ← C.PolynomialRingsNs46.coeff_eq_lem_538, hy]

end MatrixLinearNs184
