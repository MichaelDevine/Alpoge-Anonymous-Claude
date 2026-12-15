import Proofs.AbelianHeights.TowerConstantsMvpolyPolyPred112

noncomputable section
open scoped Classical

namespace ExplicitBounds.CountingFieldsBounds.TowerConstants.MatrixLinearSystemNs2
open Arithmetic2 Arithmetic2.V Arithmetic2.V.WittSubspaceNs878 MvPolynomial Arithmetic2.V.EffectiveForm

variable {ι : Type} [Fintype ι]

theorem mvpoly_poly_eq_of_supp_lem {κ : Type} (φ : ι → MvPolynomial κ ℤ) (p : MvPolynomial ι ℤ) (j : κ) :
    pderiv j (aeval φ p) = ∑ l, aeval φ (pderiv l p) * pderiv j (φ l) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p m h =>
    simp only [map_mul, aeval_X, Derivation.leibniz, h, smul_eq_mul, pderiv_X, Pi.single_apply]
    simp [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, apply_ite (bind₁ φ), ite_mul,
      Finset.sum_ite_eq]

omit [Fintype ι] in
theorem polynomial_rings_eq_of_mvpoly_poly_lem_1288 {κ : Type} (φ : ι → MvPolynomial κ ℤ) (x : κ → ℚ) (p : MvPolynomial ι ℤ) :
    aeval x (aeval φ p) = aeval (fun l => aeval x (φ l)) p := by
  rw [← AlgHom.comp_apply, comp_aeval]

theorem mvpoly_poly_deriv_eq_lem_156 {κ : Type} (x : κ → ℚ) (j m : κ) :
    aeval x (pderiv m (X j : MvPolynomial κ ℤ)) = if m = j then 1 else 0 := by
  by_cases h : m = j
  · subst h; simp
  · simp [pderiv_X_of_ne (Ne.symm h), h]

theorem mvpoly_poly_deriv_eq_lem_274 {κ : Type} (x : κ → ℚ) (j m : κ) (c : ℤ) :
    aeval x (pderiv m (X j + C c : MvPolynomial κ ℤ)) = if m = j then 1 else 0 := by
  rw [map_add, pderiv_C, add_zero, mvpoly_poly_deriv_eq_lem_156]

theorem mvpoly_poly_deriv_eq_lem_272 {κ : Type} [Fintype κ] (x u : κ → ℚ) (j : κ) :
    ∑ m, u m * aeval x (pderiv m (X j : MvPolynomial κ ℤ)) = u j := by
  simp only [mvpoly_poly_deriv_eq_lem_156, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]

theorem mvpoly_poly_deriv_eq_lem_200 {κ : Type} [Fintype κ] (x u : κ → ℚ) (j : κ) (c : ℤ) :
    ∑ m, u m * aeval x (pderiv m (X j + C c : MvPolynomial κ ℤ)) = u j := by
  simp only [mvpoly_poly_deriv_eq_lem_274, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]

theorem deriv_sum_eq_of_mvpoly_poly_lem_46 {κ : Type} [Fintype κ] (φ : ι → MvPolynomial κ ℤ) (x : κ → ℚ) (y : ι → ℚ)
    (coord : ι → κ) (hy : ∀ l, aeval x (φ l) = y l)
    (hφ : ∀ l m, aeval x (pderiv m (φ l)) = if m = coord l then 1 else 0) (u : κ → ℚ)
    (p : MvPolynomial ι ℤ) :
    ∑ m, u m * aeval x (pderiv m (aeval φ p)) = mvpolyPolyDerivDef_50 y (u ∘ coord) p := by
  have zmodDef_48 : ∀ q, aeval x (aeval φ q) = aeval y q := fun q => by
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_1288]; simp only [hy]
  simp only [mvpoly_poly_eq_of_supp_lem, map_sum, map_mul, zmodDef_48, hφ, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, mvpolyPolyDerivDef_50, Function.comp_apply]

theorem mvpoly_poly_tot_deg_le_lem_208 {κ : Type} (j : κ) (c : ℤ) :
    (X j + C c : MvPolynomial κ ℤ).totalDegree ≤ 1 ∧ mvpolyPolySuppDef_48 (X j + C c : MvPolynomial κ ℤ) ≤
        1 + c.natAbs := by
  constructor
  · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_X]
    · rw [totalDegree_C]; omega
  · refine (mvpoly_poly_supp_le_lem_46 _ _).trans ?_
    have h1 : (X j : MvPolynomial κ ℤ) = monomial (Finsupp.single j 1) 1 := rfl
    rw [h1, C_apply, mvpoly_poly_supp_eq_zero_lem_6, mvpoly_poly_supp_eq_zero_lem_6]
    simp

theorem mvpoly_poly_prop_lem_158 {κ : Type} {N : ℕ} (hN : 2 ≤ N) (j : κ) : WittSubspaceNs940.ConvexMeasurePermNs N 1 (X j : MvPolynomial κ
    ℤ) := by
  have h1 : (X j : MvPolynomial κ ℤ) = monomial (Finsupp.single j 1) 1 := rfl
  refine ⟨by rw [totalDegree_X], ?_⟩
  show mvpolyPolySuppDef_48 (X j : MvPolynomial κ ℤ) ≤ _
  rw [h1, mvpoly_poly_supp_eq_zero_lem_6]
  simp; omega

theorem polynomial_rings_prop_of_mvpoly_poly_lem_112 {κ : Type} {N c : ℕ} (hN : 2 ≤ N) {P : MvPolynomial κ ℤ}
    (h : Bounded2 c P) :
    WittSubspaceNs940.ConvexMeasurePermNs N c P :=
  ⟨h.1, h.2.trans (Nat.pow_le_pow_left hN c)⟩

section System
variable {Φ : Type} [Fintype Φ] {s : ℕ} (e : Fin s ↪ ι) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ)

abbrev MatrixLinearNs2764 := {l : ι // l ∉ Set.range e}

abbrev CoreArithmeticNs1740 := {i : Φ // aeval y (ξ i) ≠ 0}

abbrev Variants := MatrixLinearNs2764 e ⊕ Unit ⊕ CoreArithmeticNs1740 y ξ

def shift (l : ι) : ℤ := if y l = 0 then 1 else 0

omit [Fintype ι] in
theorem polynomial_rings_ne_zero_lem_426 (l : ι) : y l + shift y l ≠ 0 := by
  unfold shift; split_ifs with h <;> simp [h]

omit [Fintype ι] in
theorem convex_measure_le_lem_2008 (l : ι) : (shift y l).natAbs ≤ 1 := by
  unfold shift; split_ifs <;> simp

theorem card_eq_lem_10 : Fintype.card ι = s + Fintype.card (MatrixLinearNs2764 e) := by
  have := Fintype.card_congr ((Equiv.sumCongr (Equiv.ofInjective e e.injective)
    (Equiv.refl (MatrixLinearNs2764 e))).trans (Equiv.sumCompl fun l => l ∈ Set.range e))
  rw [Fintype.card_sum, Fintype.card_fin] at this
  exact this.symm

variable {r : ℕ} (E : Fin r ≃ Variants e y ξ)

def artinGaloisDef_50 (l : ι) : Fin s ⊕ Fin r :=
  if h : l ∈ Set.range e then .inl ((Equiv.ofInjective e e.injective).symm ⟨l, h⟩) else .inr
      (E.symm (.inl ⟨l, h⟩))

omit [Fintype ι] [Fintype Φ] in
theorem matrix_linear_mem_lem_22 (a : Fin s) : artinGaloisDef_50 e y ξ E (e a) = .inl a := by
  have h : e a ∈ Set.range e := ⟨a, rfl⟩
  rw [artinGaloisDef_50, dif_pos h]
  exact congrArg Sum.inl (Equiv.ofInjective_symm_apply e.injective a)

omit [Fintype ι] [Fintype Φ] in
theorem abs_eq_lem_960 (l : MatrixLinearNs2764 e) : artinGaloisDef_50 e y ξ E l = .inr (E.symm (.inl l)) := by
  rw [artinGaloisDef_50, dif_neg l.2]

def value_2 : Variants e y ξ → ℚ
  | .inl l => y l + shift y l
  | .inr (.inl _) => 2
  | .inr (.inr i) => aeval y (ξ i)

def core_arithmetic_nonempty_lem : Fin s ⊕ Fin r → ℚ := Sum.elim (fun a => y (e a)) fun k => value_2 e y ξ (E k)

def subst (l : ι) : MvPolynomial (Fin s ⊕ Fin r) ℤ := X (artinGaloisDef_50 e y ξ E l) + C (-shift y l)

omit [Fintype ι] [Fintype Φ] in
theorem polynomial_rings_eq_of_mvpoly_poly_lem_232 (hy : ∀ a, y (e a) ≠ 0) (l : ι) : aeval (core_arithmetic_nonempty_lem e y ξ E) (subst e y ξ E l) =
    y l := by
  by_cases h : l ∈ Set.range e
  · obtain ⟨a, rfl⟩ := h
    simp [subst, matrix_linear_mem_lem_22, core_arithmetic_nonempty_lem, shift, hy a]
  · have := abs_eq_lem_960 e y ξ E ⟨l, h⟩
    simp only at this
    simp [subst, this, core_arithmetic_nonempty_lem, value_2]

omit [Fintype ι] [Fintype Φ] in
theorem abelian_heights_eq_of_mvpoly_poly_lem_84 (hy : ∀ a, y (e a) ≠ 0) (P : MvPolynomial ι ℤ) :
    aeval (core_arithmetic_nonempty_lem e y ξ E) (aeval (subst e y ξ E) P) = aeval y P := by
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_1288]; simp only [polynomial_rings_eq_of_mvpoly_poly_lem_232 e y ξ E hy]

omit [Fintype Φ] in
theorem deriv_sum_eq_of_mvpoly_poly_lem_150 (hy : ∀ a, y (e a) ≠ 0) (u : Fin s ⊕ Fin r → ℚ) (P : MvPolynomial ι ℤ) :
    ∑ m, u m * aeval (core_arithmetic_nonempty_lem e y ξ E) (pderiv m (aeval (subst e y ξ E) P)) =
        mvpolyPolyDerivDef_50 y (u ∘ artinGaloisDef_50 e y ξ E) P :=
  deriv_sum_eq_of_mvpoly_poly_lem_46 _ _ _ _ (polynomial_rings_eq_of_mvpoly_poly_lem_232 e y ξ E hy) (fun _ _ => mvpoly_poly_deriv_eq_lem_274 _ _ _ _) u P

variable (ρ : ι → MvPolynomial ι ℤ)

def mvpolyPolyDef_636 : Variants e y ξ → MvPolynomial (Fin s ⊕ Fin r) ℤ
  | .inl l => aeval (subst e y ξ E) (ρ l)
  | .inr (.inl u) => X (.inr (E.symm (.inr (.inl u)))) + C (-2)
  | .inr (.inr i) => X (.inr (E.symm (.inr (.inr i)))) - aeval (subst e y ξ E) (ξ i)

omit [Fintype Φ] in
theorem deriv_sum_eq_lem_76 (hy : ∀ a, y (e a) ≠ 0) (u : Fin s ⊕ Fin r → ℚ) (l : MatrixLinearNs2764 e) :
    ∑ m, u m * aeval (core_arithmetic_nonempty_lem e y ξ E) (pderiv m (mvpolyPolyDef_636 e y ξ E ρ (.inl l))) =
      mvpolyPolyDerivDef_50 y (u ∘ artinGaloisDef_50 e y ξ E) (ρ l) :=
  deriv_sum_eq_of_mvpoly_poly_lem_150 e y ξ E hy u (ρ l)

omit [Fintype ι] [Fintype Φ] in
theorem deriv_sum_eq_lem_26 (u : Fin s ⊕ Fin r → ℚ) (t : Unit) :
    ∑ m, u m * aeval (core_arithmetic_nonempty_lem e y ξ E) (pderiv m (mvpolyPolyDef_636 e y ξ E ρ (.inr (.inl t)))) =
      u (.inr (E.symm (.inr (.inl t)))) :=
  mvpoly_poly_deriv_eq_lem_200 _ _ _ _

omit [Fintype Φ] in
theorem deriv_sum_eq_lem_4 (hy : ∀ a, y (e a) ≠ 0) (u : Fin s ⊕ Fin r → ℚ) (i : CoreArithmeticNs1740 y ξ) :
    ∑ m, u m * aeval (core_arithmetic_nonempty_lem e y ξ E) (pderiv m (mvpolyPolyDef_636 e y ξ E ρ (.inr (.inr i)))) =
      u (.inr (E.symm (.inr (.inr i)))) - mvpolyPolyDerivDef_50 y (u ∘ artinGaloisDef_50 e y ξ E) (ξ i) := by
  simp only [mvpolyPolyDef_636, map_sub, mul_sub, Finset.sum_sub_distrib, mvpoly_poly_deriv_eq_lem_272,
      deriv_sum_eq_of_mvpoly_poly_lem_150 e y ξ E hy]

def mvpolyPolyDef_14 (ρ : ι → MvPolynomial ι ℤ) : (ι → ℚ) →ₗ[ℚ] (Fin s → ℚ) × (MatrixLinearNs2764 e → ℚ) where
  toFun v := (fun a => v (e a), fun l => mvpolyPolyDerivDef_50 y v (ρ l))
  map_add' v w := by
    ext <;> simp [mvpolyPolyDerivDef_50, add_mul, Finset.sum_add_distrib]
  map_smul' c v := by
    ext <;> simp [mvpolyPolyDerivDef_50, Finset.mul_sum, mul_assoc]

theorem inj_prop_of_mvpoly_poly_lem_2 {ρ : ι → MvPolynomial ι ℤ} (hT : IsMvpolyPolyPropPred238 (Finset.univ.map e) ρ y) :
    Function.Injective (mvpolyPolyDef_14 e y ρ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v core_arithmetic_eq_lem_15176
  refine hT.2 v (fun l hl => ?_) fun i hi => ?_
  · obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hl
    have := congrFun (congrArg Prod.fst core_arithmetic_eq_lem_15176) a
    simpa [mvpolyPolyDef_14] using this
  · have hi' : i ∉ Set.range e := fun ⟨a, ha⟩ => hi (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, ha⟩)
    have := congrFun (congrArg Prod.snd core_arithmetic_eq_lem_15176) ⟨i, hi'⟩
    simp only [mvpolyPolyDef_14, LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_zero, Pi.zero_apply] at this
    exact this

theorem surj_prop_of_mvpoly_poly_lem_10 {ρ : ι → MvPolynomial ι ℤ} (hT : IsMvpolyPolyPropPred238 (Finset.univ.map e) ρ y) :
    Function.Surjective (mvpolyPolyDef_14 e y ρ) := by
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp
      (inj_prop_of_mvpoly_poly_lem_2 e y hT)
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin, card_eq_lem_10 e]

theorem polynomial_rings_ne_zero_lem_140 {ρ : ι → MvPolynomial ι ℤ} (hT : IsMvpolyPolyPropPred238 (Finset.univ.map e) ρ y) :
    ∃ v : Fin s → ι → ℚ, (∀ a b, v a (e b) = if a = b then 1 else 0) ∧ ∀ a (l : MatrixLinearNs2764 e),
        mvpolyPolyDerivDef_50 y (v a) (ρ l) = 0 := by
  choose v core_arithmetic_eq_lem_15176 using fun a : Fin s => surj_prop_of_mvpoly_poly_lem_10 e y hT
      ((fun b => if a = b then 1 else 0), 0)
  refine ⟨v, fun a b => ?_, fun a l => ?_⟩
  · have := congrFun (congrArg Prod.fst (core_arithmetic_eq_lem_15176 a)) b
    simpa [mvpolyPolyDef_14] using this
  · have := congrFun (congrArg Prod.snd (core_arithmetic_eq_lem_15176 a)) l
    simp only [mvpolyPolyDef_14, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
    exact this

omit [Fintype ι] in
theorem lin_indep_prop_lem_96 {v : Fin s → ι → ℚ}
    (core_arithmetic_eq_lem_15176 : ∀ a b, v a (e b) = if a = b then 1 else 0) :
    LinearIndependent ℚ v := by
  refine LinearIndependent.of_comp (LinearMap.funLeft ℚ ℚ e) ?_
  convert (Pi.basisFun ℚ (Fin s)).linearIndependent using 1
  funext a b
  rw [Function.comp_apply, LinearMap.funLeft_apply, Pi.basisFun_apply]
  simp only [core_arithmetic_eq_lem_15176]
  by_cases h : a = b
  · subst h; simp
  · simp [h]

omit [Fintype Φ] in
theorem matrix_det_ne_zero_of_mvpoly_poly_lem (hy : ∀ a, y (e a) ≠ 0) (hT : IsMvpolyPolyPropPred238 (Finset.univ.map e) ρ y) :
    aeval (core_arithmetic_nonempty_lem e y ξ E) (PolynomialRingsNs1930.WittSubspaceNs138.matrixDetDerivDef
        fun k => mvpolyPolyDef_636 e y ξ E ρ (E k)) ≠ 0 := by
  rw [PolynomialRingsNs1930.WittSubspaceNs138.matrixDetDerivDef, AlgHom.map_det]
  intro hd
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  set u : Fin s ⊕ Fin r → ℚ := Sum.elim 0 w
  have artin_galois_le_lem_3434 : ∀ q, ∑ m, u m * aeval (core_arithmetic_nonempty_lem e y ξ E) (pderiv m (mvpolyPolyDef_636 e y ξ E ρ q)) = 0 := by
    intro q
    have := congrFun hw (E.symm q)
    rw [Fintype.sum_sum_type]
    simpa [Matrix.mulVec, dotProduct, u, mul_comm] using this
  have core_arithmetic_eq_lem_15176 : u ∘ artinGaloisDef_50 e y ξ E = 0 := by
    refine hT.2 _ (fun l hl => ?_) fun i hi => ?_
    · obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hl
      simp [matrix_linear_mem_lem_22, u]
    · have hi' : i ∉ Set.range e := fun ⟨a, ha⟩ =>
          hi (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, ha⟩)
      have := artin_galois_le_lem_3434 (.inl ⟨i, hi'⟩)
      rw [deriv_sum_eq_lem_76 e y ξ E ρ hy] at this
      exact this
  apply hw0
  funext k
  obtain ⟨q, rfl⟩ := E.symm.surjective k
  rcases q with l | t | i
  · have := congrFun core_arithmetic_eq_lem_15176 l
    simpa [abs_eq_lem_960, u] using this
  · have := artin_galois_le_lem_3434 (.inr (.inl t))
    rw [deriv_sum_eq_lem_26] at this
    simpa [u] using this
  · have := artin_galois_le_lem_3434 (.inr (.inr i))
    rw [deriv_sum_eq_lem_4 e y ξ E ρ hy, core_arithmetic_eq_lem_15176] at this
    simpa [mvpolyPolyDerivDef_50, u] using this

def matrixAbsDef_10 (v : Fin s → ι → ℚ) (a : Fin s) : Variants e y ξ → ℚ
  | .inl l => v a l
  | .inr (.inl _) => 0
  | .inr (.inr i) => mvpolyPolyDerivDef_50 y (v a) (ξ i)

def tangent_2 (v : Fin s → ι → ℚ) : Matrix (Fin s) (Fin s ⊕ Fin r) ℚ :=
  Matrix.of fun a => Sum.elim (fun b => if a = b then 1 else 0) fun k =>
      matrixAbsDef_10 e y ξ v a (E k)

omit [Fintype Φ] in
theorem matrix_linear_eq_lem_4266 {v : Fin s → ι → ℚ} (core_arithmetic_eq_lem_15176 : ∀ a b, v a (e b) = if a = b then 1 else 0)
    (a : Fin s) :
    tangent_2 e y ξ E v a ∘ artinGaloisDef_50 e y ξ E = v a := by
  funext l
  by_cases h : l ∈ Set.range e
  · obtain ⟨b, rfl⟩ := h
    simp [tangent_2, matrix_linear_mem_lem_22, core_arithmetic_eq_lem_15176]
  · have h' : artinGaloisDef_50 e y ξ E l = .inr (E.symm (.inl ⟨l, h⟩)) := abs_eq_lem_960 e y ξ E ⟨l, h⟩
    simp [tangent_2, h', matrixAbsDef_10]

omit [Fintype Φ] in
theorem matrix_linear_eq_lem_62 (hy : ∀ a, y (e a) ≠ 0) {v : Fin s → ι → ℚ}
    (core_arithmetic_eq_lem_15176 : ∀ a b, v a (e b) = if a = b then 1 else 0)
    (h_val_lt_hyp_10 : ∀ a (l : MatrixLinearNs2764 e), mvpolyPolyDerivDef_50 y (v a) (ρ l) = 0) :
    PolynomialRingsNs1930.AbelianHeightsNs338.ConvexMeasureConeNs6
        (fun k => mvpolyPolyDef_636 e y ξ E ρ (E k)) (core_arithmetic_nonempty_lem e y ξ E) (tangent_2 e y ξ E v) := by
  refine ⟨fun a b => by simp [tangent_2], fun a k => ?_⟩
  have key : ∀ q, ∑ m, tangent_2 e y ξ E v a m * aeval (core_arithmetic_nonempty_lem e y ξ E)
      (pderiv m (mvpolyPolyDef_636 e y ξ E ρ q)) = 0 := by
    rintro (l | t | i)
    · rw [deriv_sum_eq_lem_76 e y ξ E ρ hy, matrix_linear_eq_lem_4266 e y ξ E core_arithmetic_eq_lem_15176]
      exact h_val_lt_hyp_10 a l
    · rw [deriv_sum_eq_lem_26]
      simp [tangent_2, matrixAbsDef_10]
    · rw [deriv_sum_eq_lem_4 e y ξ E ρ hy, matrix_linear_eq_lem_4266 e y ξ E core_arithmetic_eq_lem_15176]
      simp [tangent_2, matrixAbsDef_10]
  simpa [mul_comm] using key (E k)

omit [Fintype ι] [Fintype Φ] in
theorem matrix_linear_eq_lem_5678 {N : ℕ} (hN : 2 ≤ N) (l : ι) : WittSubspaceNs940.ConvexMeasurePermNs N 1 (subst e y ξ E l) := by
  obtain ⟨h1, h2⟩ := mvpoly_poly_tot_deg_le_lem_208 (artinGaloisDef_50 e y ξ E l) (-shift y l)
  refine ⟨h1, h2.trans ?_⟩
  have := convex_measure_le_lem_2008 y l
  rw [Int.natAbs_neg, pow_one]
  omega

omit [Fintype ι] [Fintype Φ] in
theorem matrix_linear_prop_lem_324 {N b c : ℕ} (hN : 2 ≤ N) (hρ : ∀ i, WittSubspaceNs940.ConvexMeasurePermNs N b (ρ i))
    (hξ : ∀ i, Bounded2 c (ξ i))
    (q : Variants e y ξ) : WittSubspaceNs940.ConvexMeasurePermNs N (2 * (b + c) + 2) (mvpolyPolyDef_636 e y ξ E ρ q) := by
  rcases q with l | t | i
  · have h := (WittSubspaceNs940.polynomial_rings_lt_lem_240 ι N b 1 (ρ l) (ρ l) hN).2.2.2.2.2 _ (subst e y ξ E) (hρ l)
        (matrix_linear_eq_lem_5678 e y ξ E hN)
    exact (WittSubspaceNs940.polynomial_rings_lt_lem_240 _ N _ (2 * (b + c) + 2) _ 0 hN).1 h (by omega)
  · simp only [mvpolyPolyDef_636]
    obtain ⟨h1, h2⟩ := mvpoly_poly_tot_deg_le_lem_208 (Sum.inr (E.symm (.inr (.inl t))) : Fin s ⊕ Fin r) (-2)
    refine ⟨h1.trans (by omega), h2.trans ?_⟩
    calc 1 + (-2 : ℤ).natAbs ≤ 2 ^ 2 := by norm_num
      _ ≤ N ^ 2 := Nat.pow_le_pow_left hN 2
      _ ≤ N ^ (2 * (b + c) + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  · have hs := (WittSubspaceNs940.polynomial_rings_lt_lem_240 ι N c 1 (ξ i) (ξ i) hN).2.2.2.2.2 _ (subst e y ξ E)
        (polynomial_rings_prop_of_mvpoly_poly_lem_112 hN (hξ i))
      (matrix_linear_eq_lem_5678 e y ξ E hN)
    have hn := (WittSubspaceNs940.polynomial_rings_lt_lem_240 _ N 0 (c + c * 1) (aeval (subst e y ξ E) (ξ i)) 0 hN).2.1 hs
    have hsum := (WittSubspaceNs940.polynomial_rings_lt_lem_240 _ N 1 (c + c * 1) (X (.inr (E.symm (.inr (.inr i)))))
      (-aeval (subst e y ξ E) (ξ i)) hN).2.2.1 (mvpoly_poly_prop_lem_158 hN _) hn
    simp only [mvpolyPolyDef_636]
    rw [sub_eq_add_neg]
    exact (WittSubspaceNs940.polynomial_rings_lt_lem_240 _ N _ (2 * (b + c) + 2) _ 0 hN).1 hsum (by omega)

omit [Fintype Φ] in
theorem matrix_linear_eq_zero_lem_632 (hy : ∀ a, y (e a) ≠ 0) (hT : IsMvpolyPolyPropPred238 (Finset.univ.map e) ρ y)
    (q : Variants e y ξ) :
    aeval (core_arithmetic_nonempty_lem e y ξ E) (mvpolyPolyDef_636 e y ξ E ρ q) = 0 := by
  rcases q with l | t | i
  · simp only [mvpolyPolyDef_636]
    rw [abelian_heights_eq_of_mvpoly_poly_lem_84 e y ξ E hy]
    refine hT.1 l fun hl => l.2 ?_
    obtain ⟨a, -, ha⟩ := Finset.mem_map.mp hl
    exact ⟨a, ha⟩
  · norm_num [mvpolyPolyDef_636, core_arithmetic_nonempty_lem, value_2]
  · simp only [mvpolyPolyDef_636]
    rw [map_sub, abelian_heights_eq_of_mvpoly_poly_lem_84 e y ξ E hy]
    simp [core_arithmetic_nonempty_lem, value_2]

omit [Fintype ι] [Fintype Φ] in
theorem abs_ne_zero_lem_314 (hy : ∀ a, y (e a) ≠ 0) (k : Fin s ⊕ Fin r) : core_arithmetic_nonempty_lem e y ξ E k ≠ 0 := by
  rcases k with a | k
  · exact hy a
  · obtain ⟨q, rfl⟩ := E.symm.surjective k
    rcases q with l | t | i
    · simpa [core_arithmetic_nonempty_lem, value_2] using polynomial_rings_ne_zero_lem_426 y l
    · norm_num [core_arithmetic_nonempty_lem, value_2]
    · simpa [core_arithmetic_nonempty_lem, value_2] using i.2

omit [Fintype ι] [Fintype Φ] in
theorem polynomial_rings_exists_of_mvpoly_poly_lem_54 {c : ℕ} (hξ : ∀ i, Bounded2 c (ξ i)) (k : Fin s ⊕ Fin r) :
    ∃ P : MvPolynomial ι ℤ, Bounded2 (c + 2) P ∧ core_arithmetic_nonempty_lem e y ξ E k = aeval y P := by
  rcases k with a | k
  · exact ⟨X (e a), (WittSubspaceNs940.polynomial_rings_lt_lem_240 ι 2 1 (c + 2) (X (e a)) 0 le_rfl).1 (mvpoly_poly_prop_lem_158 le_rfl _)
        (by omega),
      by simp [core_arithmetic_nonempty_lem]⟩
  · obtain ⟨q, rfl⟩ := E.symm.surjective k
    rcases q with l | t | i
    · refine ⟨X (l : ι) + C (shift y l), ?_, ?_⟩
      swap
      · simp only [map_add, aeval_X, aeval_C]
        simp [core_arithmetic_nonempty_lem, value_2]
      obtain ⟨h1, h2⟩ := mvpoly_poly_tot_deg_le_lem_208 (l : ι) (shift y l)
      have := convex_measure_le_lem_2008 y l
      refine ⟨h1.trans (by omega), h2.trans ?_⟩
      calc 1 + (shift y l).natAbs ≤ 2 ^ 1 := by omega
        _ ≤ 2 ^ (c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    · refine ⟨C 2, ⟨by rw [totalDegree_C]; omega, ?_⟩, by simp [core_arithmetic_nonempty_lem, value_2]⟩
      show mvpolyPolySuppDef_48 (C 2 : MvPolynomial ι ℤ) ≤ 2 ^ (c + 2)
      rw [C_apply, mvpoly_poly_supp_eq_zero_lem_6]
      calc (2 : ℤ).natAbs = 2 ^ 1 := rfl
        _ ≤ 2 ^ (c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    · exact ⟨ξ i, (WittSubspaceNs940.polynomial_rings_lt_lem_240 ι 2 c (c + 2) (ξ i) 0 le_rfl).1 (hξ i)
          (by omega), by simp [core_arithmetic_nonempty_lem, value_2]⟩

end System

end ExplicitBounds.CountingFieldsBounds.TowerConstants.MatrixLinearSystemNs2

namespace ExplicitBounds.CountingFieldsBounds.TowerConstants
open Arithmetic2 Arithmetic2.V Arithmetic2.V.WittSubspaceNs878 CountingFieldsBounds.TowerConstants.MatrixLinearSystemNs2

theorem matrix_linear_eq_lem_6488 : MatrixLinearSystemNs2 := by
  intro N b c s ι Φ _ _ e ρ y ξ hN hρ hT hξ hy
  obtain ⟨v, h_eq_hyp_7886, h_val_lt_hyp_10⟩ := polynomial_rings_ne_zero_lem_140 e y hT
  let E := (Fintype.equivFin (Variants e y ξ)).symm
  refine ⟨v, Fintype.card (Variants e y ξ), fun k => mvpolyPolyDef_636 e y ξ E ρ (E k), core_arithmetic_nonempty_lem e y ξ E,
    tangent_2 e y ξ E v, fun i => .inr (E.symm (.inr (.inr i))), lin_indep_prop_lem_96 e h_eq_hyp_7886,
    Fintype.card_pos_iff.mpr ⟨.inr (.inl ())⟩, ?_,
    fun k => ⟨matrix_linear_prop_lem_324 e y ξ E ρ hN hρ hξ (E k), matrix_linear_eq_zero_lem_632 e y ξ E ρ hy hT (E k)⟩,
    matrix_det_ne_zero_of_mvpoly_poly_lem e y ξ E ρ hy hT, abs_ne_zero_lem_314 e y ξ E hy, matrix_linear_eq_lem_62 e y ξ E ρ hy h_eq_hyp_7886 h_val_lt_hyp_10,
    fun a => rfl, fun i => ⟨by simp [core_arithmetic_nonempty_lem, value_2], fun a => by simp [tangent_2, matrixAbsDef_10]⟩,
    polynomial_rings_exists_of_mvpoly_poly_lem_54 e y ξ E hξ⟩
  have h1 := card_eq_lem_10 e
  have h2 : Fintype.card (CoreArithmeticNs1740 y ξ) ≤ Fintype.card Φ := Fintype.card_subtype_le _
  simp only [Variants, Fintype.card_sum, Fintype.card_unit]
  omega

end ExplicitBounds.CountingFieldsBounds.TowerConstants

end
