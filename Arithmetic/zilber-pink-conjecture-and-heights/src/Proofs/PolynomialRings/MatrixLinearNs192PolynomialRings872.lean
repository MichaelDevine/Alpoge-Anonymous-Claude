import Proofs.ArtinGalois.MatrixLinearNs192SumEq12

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs192
open MatrixLinearNs2372 Matrix MvPolynomial ArtinGaloisNs298
open CoreArithmeticNs1418 (ContainsSpecialLinear E PolynomialRingsNs2300 PolynomialRingsNs232 Le matrix_linear_eq_lem_192 matrix_linear_prop_of_surj_lem_4 core_arithmetic_le_lem_4468 core_arithmetic_le_lem_5820 abs_le_lem_1444)
open MatrixLinearNs2372.CurveReduction (MatrixLinearNs1270)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem polynomial_rings_prop_lem_872 {κ : Type} {K : Subfield ℂ} {f : (Option κ → ℂ) → ℂ} (h : MatrixLinearNs1980 K f) {x : κ → ℂ} (hx : ∀ i, x i ∈ K) {y t : ℂ}
    (h0 : f (fun o => o.elim y x) = 0) (h1 : f (fun o => o.elim t x) ≠ 0) : IsAlgebraic K y := by
  obtain ⟨_, o, e⟩ := h
  obtain ⟨Q, rfl⟩ := schemes_curves_iff_lem.1 o
  let u : Option κ → Polynomial K := fun o => o.elim Polynomial.X fun i => Polynomial.C ⟨x i, hx i⟩
  have ev : ∀ t : ℂ, Polynomial.aeval t (aeval u Q) = f fun o => o.elim t x := fun t => by
    rw [e, eval_map, ← AlgHom.comp_apply, comp_aeval, aeval_def]
    congr 1
    ext (_ | i) <;> simp [u]; rfl
  exact ⟨aeval u Q, fun z => h1 (by rw [← ev, z, map_zero]), (ev y).trans h0⟩
theorem mvpoly_poly_tot_deg_exists_lem_4 {σ : Type} {K : Subfield ℂ} {f : (σ → ℂ) → ℂ} (h : MatrixLinearNs1980 K f) (n : ℕ) : MatrixLinearNs1980 K fun x => f x ^ n := by
  simpa using MatrixLinearNs1980.sum_prod_mem_of_mvpoly_poly_lem (Finset.range n) fun _ => h
theorem sum_prod_eq_of_mvpoly_poly_lem_6 {κ : Type} [Fintype κ] [DecidableEq κ] {δ : ℕ} {P : MvPolynomial κ ℂ} (h : P.totalDegree ≤ δ) :
    ∃ a : (κ → Fin (δ + 1)) → ℂ, ∀ x, eval x P = ∑ m, a m * ∏ i, x i ^ (m i : ℕ) := by
  choose k linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 using fun i : Fin (P.totalDegree + 1) => (⟨i, Nat.le_of_lt_succ i.2 |>.trans h,
    homogeneousComponent_isHomogeneous i P⟩ : ∃ k ≤ δ, (homogeneousComponent i P).IsHomogeneous k)
  refine ⟨fun m => ∑ i : Fin (P.totalDegree + 1), (homogeneousComponent i P).coeff
    (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)), fun x => ?_⟩
  conv_lhs => rw [← sum_homogeneousComponent P, map_sum, Finset.sum_range]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => ArtinGaloisNs298.PolynomialRingsNs58.sum_eq_lem_1664 (linear_recurrence_eq_lem_500 i) (linear_recurrence_eq_lem_486 i) x
theorem mvpoly_poly_exists_lem_194 {σ : Type} {Z : ℕ} {f : MvPolynomial σ ℤ} (linear_recurrence_eq_lem_96 : f ≠ 0) (b : MatrixLinearNs2108 Z f) {u : σ → ℂ}
    (h : ∀ t : ℂ, aeval (t • u) f = 0) (s : ℂ) : ∃ f : MvPolynomial σ ℤ, f ≠ 0 ∧ MatrixLinearNs2108 Z f ∧ (∃ k, f.IsHomogeneous k) ∧
      aeval (s • u) f = 0 := by
  classical
  have hs : ∀ (k : ℕ) (t : ℂ), aeval (t • u) (homogeneousComponent k f) = t ^ k * aeval u (homogeneousComponent k f) :=
    fun k t => by rw [← sum_prod_le_of_norm_lem, ← sum_prod_le_of_norm_lem, artin_galois_eq_zero_of_mvpoly_poly_lem_26 ((homogeneousComponent_isHomogeneous k f).map _)]
  obtain ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((sum_homogeneousComponent f).trans_ne linear_recurrence_eq_lem_96)
  have z : (∑ i ∈ Finset.range (f.totalDegree + 1), Polynomial.monomial i (aeval u (homogeneousComponent i f))) = 0 :=
    Polynomial.funext fun t => by
      rw [Polynomial.eval_zero, ← h t]
      conv_rhs => rw [← sum_homogeneousComponent f, map_sum]
      simp only [Polynomial.eval_finset_sum, Polynomial.eval_monomial, hs, mul_comm]
  have z' := congrArg (Polynomial.coeff · k) z
  simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', linear_recurrence_eq_lem_486, if_true,
    Polynomial.coeff_zero] at z'
  refine ⟨_, linear_recurrence_eq_lem_500, ⟨(homogeneousComponent_isHomogeneous k f).totalDegree_le.trans
    ((Nat.le_of_lt_succ (Finset.mem_range.1 linear_recurrence_eq_lem_486)).trans b.1), fun m => ?_⟩, ⟨k, homogeneousComponent_isHomogeneous k f⟩,
    by rw [hs, z', mul_zero]⟩
  rw [coeff_homogeneousComponent]
  split_ifs
  exacts [b.2 m, by rw [abs_zero]; positivity]

section
variable {A κ : Type} [Fintype κ] {Y : Set A} {θ : A → κ → ℂ}
theorem mvpoly_poly_iff_of_card_lem_2 {V : Set A} {δ R : ℕ} (h : PolynomialRingsNs2300 Y θ Set.univ δ V) (h1 : δ + 1 ≤ R) (h2 : (δ + 1) ^ Fintype.card κ ≤ R) :
    ∃ μ ≤ R * R, ∃ (n : ℕ) (e : Fin n → κ) (a : Fin μ → ℂ) (𝒢 : Set (MvPolynomial (Fin μ ⊕ Fin n) ℤ)),
      (∀ F ∈ 𝒢, MatrixLinearNs1270 F R (2 ^ R)) ∧ ∀ T ∈ Y, ∀ x, ConvexMeasureNs1122 (θ T) x →
        (T ∈ V ↔ ∀ F ∈ 𝒢, aeval (Sum.elim a fun i => x (e i)) F = 0) := by
  classical
  obtain ⟨𝒢, g1, rfl⟩ := h
  obtain ⟨μ, m1, a, 𝒢', log_sum_prod_exists_lem, -, val_fld_1812⟩ := ArtinGaloisNs298.PolynomialRingsNs58.polynomial_rings_exists_lem_18 (Fintype.equivFin κ).symm 𝒢 (fun P h => (g1 P h).1) h1 h2
  refine ⟨μ, m1.trans (Nat.mul_le_mul h2 h2), _, _, a, 𝒢', fun F h => (log_sum_prod_exists_lem F h).1, fun T t x ⟨s, s0, sum_eq_lem_1098⟩ =>
    ((and_iff_right t).trans (forall₂_congr fun P h => ?_)).trans (val_fld_1812 x).symm⟩
  obtain ⟨k, -, y⟩ := (g1 P h).1
  change _ ↔ eval x P = 0
  simp [sum_eq_lem_1098, artin_galois_eq_zero_of_mvpoly_poly_lem_26 y, s0]
end

theorem core_arithmetic_eq_lem_7898 {M : ℕ} (hM : 0 < M) : MatrixLinearNs1842.hasDerivDef_8 M ^ (8 * M ^ 2) = 1 := by
  have h0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [MatrixLinearNs1842.hasDerivDef_8, ← matrix_linear_le_lem_2392, show ((8 * M ^ 2 : ℕ) : ℂ) * (1 / (8 * M ^ 2)) = 1 by push_cast; field_simp, ex, mul_one]
  exact Complex.exp_two_pi_mul_I
def matrix_linear_le_lem_32 {α₀ α β : Type} {j M : ℕ} (c : tensorLiouvilleDef_74 g r M) (a₀ : α₀ → ℂ) (a : α → ℂ) (b : β → ℂ) (p : Fin j → ArtinGaloisNs1088 (g + r)) :
    (α₀ ⊕ α) ⊕ β ⊕ Fin j × tensorLiouvilleDef_74 g r M → ℂ := Sum.elim (Sum.elim a₀ a) (Sum.elim b fun x => F.linear_recurrence_le_lem (co M) c (p x.1) x.2)
theorem mvpoly_poly_log_height_le_lem_8 (tac_step_4 : CoreArithmeticNs2920) (matrixLinearDef_936 : F.MvpolyPolyIdealStruct104) {α₀ α β : Type} [Fintype α₀] [Fintype α] [Fintype β] {R j M : ℕ} (h_le_hyp_9428 : CoreArithmeticNs1418.ContainsSpecialLinear R)
    (hM : 0 < M) (coreArithmeticDef_2492 : DetStruct g r M (IsCoreArithmeticIffPred24 g M)) (eq : MatrixLinearNs2038 g r M R) (c0 : 8 * M ^ 2 ≤ R) (c1 : Fintype.card (α₀ ⊕ α) ≤ R)
    (c2 : Fintype.card β + j * Fintype.card (tensorLiouvilleDef_74 g r M) + 1 ≤ R) (K : Subfield ℂ) [Countable K] [IsAlgClosed K]
    (c : tensorLiouvilleDef_74 g r M) (a₀ : α₀ → ℂ) (a : α → ℂ) (b : β → ℂ) {p : Fin j → ArtinGaloisNs1088 (g + r)}
    (hp : ∀ i, p i ∈ absDef_574 g r ∧ co M (p i) c ≠ 0) : (∃ f : MvPolynomial (α₀ ⊕ α) ℤ, MatrixLinearNs1270 f (E 2 R) (2 ^ E 2 R) ∧
      aeval (Sum.elim a₀ a) f = 0 ∧ ∃ y, aeval (Sum.elim a₀ y) f ≠ 0) ∨ ∃ a' b' p', AlgebraicIndependent K a' ∧
      (∀ i, p' i ∈ absDef_574 g r ∧ co M (p' i) c ≠ 0) ∧ (∀ f, SmoothHypersurfaces R f → f (matrix_linear_le_lem_32 c a₀ a b p) = 0 → f (matrix_linear_le_lem_32 c a₀ a' b' p') = 0) ∧
      ∀ f, MatrixLinearNs1980 K f → f (matrix_linear_le_lem_32 c a₀ a' b' p') = 0 → f (matrix_linear_le_lem_32 c a₀ a b p) = 0 := by
  refine (artin_galois_eq_lem_374 tac_step_4 matrixLinearDef_936 h_le_hyp_9428 c1 (β := Option (β ⊕ Fin j × tensorLiouvilleDef_74 g r M)) (by simpa using c2) K a₀ a
    fun o => o.elim (MatrixLinearNs1842.hasDerivDef_8 M) (Sum.elim b fun x => F.linear_recurrence_le_lem (co M) c (p x.1) x.2)).imp_right ?_
  rintro ⟨a', b', h1, h2, h3⟩
  have ArtinGaloisNs1956 : 1 ≤ R := le_trans (by norm_num) h_le_hyp_9428
  have matrix_linear_mem_lem_1776 : b' none ^ (8 * M ^ 2) - 1 = 0 := h2 _ (SmoothHypersurfaces.core_arithmetic_prop_lem_12 (((ArtinGaloisNs1654.polynomialRingsDef_42 (Sum.inr none)).pow _).mono c0)
    (ArtinGaloisNs1654.mvpoly_poly_eq_lem.mono (Nat.zero_le _)) ArtinGaloisNs1956) (sub_eq_zero.2 (core_arithmetic_eq_lem_7898 hM))
  have matrix_linear_ne_zero_lem_38 : MatrixLinearNs1842.hasDerivDef_8 M - b' none = 0 := h3 _ ((MatrixLinearNs1980.polynomialRingsDef_42 (Sum.inr none)).core_arithmetic_prop_lem_12 (MatrixLinearNs1980.const (artin_galois_le_lem_1376 K (artin_galois_iff_lem_484.2
    (IsAlgebraic.of_pow (by positivity : 0 < 8 * M ^ 2) (by rw [sub_eq_zero.1 matrix_linear_mem_lem_1776]; exact isAlgebraic_one)))))) (sub_self _)
  obtain ⟨𝓔, e1, e2⟩ := eq c
  choose p' p1 p2 core_arithmetic_ne_zero_lem_70 using fun i => e2 (fun k => b' (some (Sum.inr (i, k)))) (fun f hf => by
    have key := h2 _ (SmoothHypersurfaces.comp (d := 1) (e1 f hf).1 (σ := (α₀ ⊕ α) ⊕ Option (β ⊕ Fin j × tensorLiouvilleDef_74 g r M))
      (e := fun x o => o.elim (x (Sum.inr none)) fun k => x (Sum.inr (some (Sum.inr (i, k)))))
      (fun o => by cases o <;> exact ArtinGaloisNs1654.polynomialRingsDef_42 _) (by omega) le_rfl)
    simp only [Sum.elim_inr, Option.elim_none, Option.elim_some, ← sub_eq_zero.1 matrix_linear_ne_zero_lem_38] at key
    exact key ((e1 f hf).2 _ (hp i).1 (hp i).2)) (by
    obtain ⟨⟨U, u1, core_arithmetic_eq_lem_20322⟩, wittMvpolyPolyDef_84⟩ := coreArithmeticDef_2492.off _ (hp i).1
    have nz : ∀ k, co M (p i) k ≠ 0 → b' (some (Sum.inr (i, k))) ≠ 0 := fun k h z =>
      div_ne_zero h (hp i).2 (h3 _ (MatrixLinearNs1980.polynomialRingsDef_42 (Sum.inr (some (Sum.inr (i, k))))) z)
    exact ⟨⟨U, u1, Finset.prod_ne_zero_iff.2 fun x hx => nz _ (Finset.prod_ne_zero_iff.1 core_arithmetic_eq_lem_20322 x hx)⟩,
      fun o => (wittMvpolyPolyDef_84 o).imp fun x => nz _⟩)
  have s1 : matrix_linear_le_lem_32 c a₀ a' (fun i => b' (some (Sum.inl i))) p' = fun i => Sum.elim (Sum.elim a₀ a') b' (Sum.map id some i) := by
    ext (i | i | i)
    exacts [rfl, rfl, congrFun (core_arithmetic_ne_zero_lem_70 i.1) i.2]
  have s2 : matrix_linear_le_lem_32 c a₀ a b p = fun i => Sum.elim (Sum.elim a₀ a) (fun o : Option _ => o.elim (MatrixLinearNs1842.hasDerivDef_8 M)
      (Sum.elim b fun x : Fin j × tensorLiouvilleDef_74 g r M => F.linear_recurrence_le_lem (co M) c (p x.1) x.2)) (Sum.map id some i) := by
    ext (i | i) <;> rfl
  refine ⟨a', fun i => b' (some (Sum.inl i)), p', h1, fun i => ⟨p1 i, p2 i⟩, fun f hf => ?_, fun f hf => ?_⟩ <;> rw [s1, s2]
  exacts [h2 _ (hf.core_arithmetic_eq_lem_22754 (Sum.map id some)), h3 _ (artin_galois_eq_lem_3240 hf (Sum.map id some))]
end OptimalSubvarieties.MatrixLinearNs192
