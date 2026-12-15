import Proofs.ArtinGalois.PolynomialRingsNs1370ConvexMeasureNs2114
import Proofs.ArtinGalois.CArtinGaloisEq
import Proofs.ArtinGalois.PolynomialRingsNsPrimeDvd10
import Proofs.AbelianHeights.PolynomialRingsNsClosed2
import Proofs.ArtinGalois.DMatrixLinearEq
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs2890.W
open MvPolynomial IntermediateField PolynomialRingsNs ArtinGaloisNs2890.PolynomialRingsNs1370
open ArtinGaloisNs3042 (linear_recurrence_le_lem mvpoly_poly_eq_lem_4 polyIdealPrimeDef)
noncomputable section
variable {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω]

abbrev core_arithmetic_eq_lem_154 (κ : Type) [Field κ] [Algebra κ Ω] (s : Set Ω) : Set Ω := (AlgebraicIndependent.matroid κ Ω).closure s
theorem matrix_linear_iff_lem_780 {s : Set Ω} {a : Ω} : a ∈ core_arithmetic_eq_lem_154 κ s ↔ IsAlgebraic (adjoin κ s) a := by
  rw [isAlgebraic_adjoin_iff, core_arithmetic_eq_lem_154, AlgebraicIndependent.matroid_closure_eq]; rfl
theorem abs_le_lem_2022 {s t : Set Ω} (h : s ⊆ core_arithmetic_eq_lem_154 κ t) : core_arithmetic_eq_lem_154 κ s ⊆ core_arithmetic_eq_lem_154 κ t := Matroid.closure_subset_closure_of_subset_closure h
theorem matrix_linear_subset_lem_32 {s : Set Ω} {a : Ω} (h : a ∈ adjoin κ s) : a ∈ core_arithmetic_eq_lem_154 κ s := matrix_linear_iff_lem_780.2 (isAlgebraic_algebraMap (⟨a, h⟩ : adjoin κ s))
theorem polynomial_rings_iff_lem_288 (s : Set Ω) : s ⊆ core_arithmetic_eq_lem_154 κ s := fun _ h => matrix_linear_subset_lem_32 (subset_adjoin _ _ h)
theorem polynomial_rings_iff_lem_366 {a : Ω} : a ∈ core_arithmetic_eq_lem_154 κ ∅ ↔ IsAlgebraic κ a := by
  rw [matrix_linear_iff_lem_780, adjoin_empty]
  exact ⟨fun h => h.restrictScalars κ, fun h => h.tower_top _⟩
theorem IsCoreArithmeticEqPred2 {a b c d e : Ω} (hc : c ∉ core_arithmetic_eq_lem_154 κ ∅) (hd : d ∉ core_arithmetic_eq_lem_154 κ {c}) (h : {e, d, c} ⊆ core_arithmetic_eq_lem_154 κ {a, b}) : e ∈ core_arithmetic_eq_lem_154 κ {d, c} :=
  by_contra fun n => by
    have := ((Matroid.eRk_mono _ h).trans_eq (Matroid.eRk_closure_eq _ _)).trans ((Matroid.eRk_le_encard _ _).trans
      (Set.encard_insert_le _ _))
    rw [Matroid.eRk_insert_eq_add_one ⟨Set.mem_univ _, n⟩, Matroid.eRk_insert_eq_add_one ⟨Set.mem_univ _, hd⟩,
      ← insert_empty_eq c, Matroid.eRk_insert_eq_add_one ⟨Set.mem_univ _, hc⟩, Matroid.eRk_empty, Set.encard_singleton] at this
    exact absurd this (by decide)
theorem matrix_linear_ne_zero_lem_240 {s : Set Ω} : mvpoly_poly_eq_lem_4 κ s = 1 ↔ ∃ u ∈ adjoin κ s, Transcendental κ u ∧ s ⊆ core_arithmetic_eq_lem_154 κ {u} := by
  have k : ∀ u a : adjoin κ s, IsAlgebraic (Algebra.adjoin κ (Set.range fun _ : Unit => u)) a ↔ a.1 ∈ core_arithmetic_eq_lem_154 κ {u.1} := fun u a => by
    have e := (Algebra.adjoin κ {u}).equivMapOfInjective (adjoin κ s).val Subtype.val_injective
    rw [matrix_linear_iff_lem_780, isAlgebraic_adjoin_iff, Set.range_const, show Algebra.adjoin κ {u.1} = (Algebra.adjoin κ {u}).map (adjoin κ s).val by
      rw [AlgHom.map_adjoin, Set.image_singleton]; rfl]
    exact (isAlgebraic_ringHom_iff_of_comp_eq ((Algebra.adjoin κ {u}).equivMapOfInjective (adjoin κ s).val Subtype.val_injective)
      (adjoin κ s).val Subtype.val_injective (by ext; rfl)).symm
  have t : ∀ u : adjoin κ s, AlgebraicIndependent κ (fun _ : Unit => u) ↔ Transcendental κ u.1 := fun u =>
    algebraicIndependent_unique_type_iff.trans (transcendental_algebraMap_iff (A := Ω) Subtype.val_injective).symm
  constructor
  · intro h
    obtain ⟨ι, v, core_arithmetic_eq_lem_15176⟩ := exists_isTranscendenceBasis' κ (adjoin κ s)
    obtain ⟨e⟩ := Cardinal.eq.1 ((core_arithmetic_eq_lem_15176.cardinalMk_eq_trdeg.trans h).trans Cardinal.mk_unit.symm)
    have w := (isTranscendenceBasis_equiv e.symm).2 core_arithmetic_eq_lem_15176
    exact ⟨_, (v (e.symm ())).2, (t _).1 w.1, fun a ha => (k _ ⟨a, subset_adjoin _ _ ha⟩).1 (w.isAlgebraic.isAlgebraic _)⟩
  · rintro ⟨u, hu, h1, h2⟩
    exact ((((t ⟨u, hu⟩).2 h1).isTranscendenceBasis_iff_isAlgebraic.2
      ⟨fun a => (k _ a).2 (abs_le_lem_2022 h2 (matrix_linear_subset_lem_32 a.2))⟩).cardinalMk_eq_trdeg).symm.trans Cardinal.mk_unit

theorem conj [IsAlgClosed Ω] {a b : Ω} (h : ∀ p : Polynomial κ, Polynomial.aeval a p = 0 ↔ Polynomial.aeval b p = 0) :
    ∃ σ : Ω ≃ₐ[κ] Ω, σ a = b := by
  have e : ∀ (c : Ω) (P : MvPolynomial Unit κ), aeval (fun _ => c) P = Polynomial.aeval c (aeval (fun _ => Polynomial.X) P) :=
    fun c P => by rw [comp_aeval_apply]; simp
  exact (ArtinGaloisNs3042.D.polynomial_rings_eq_lem_90 (y := fun _ : Unit => a) (y' := fun _ => b) (Ideal.ext fun P => by
    simp only [polyIdealPrimeDef, RingHom.mem_ker, e, h])).imp fun σ h => congrFun h ()
theorem polynomial_rings_eq_lem_4600 [IsAlgClosed Ω] [CharZero κ] {a : Ω} (h : (Set.range fun σ : Ω ≃ₐ[κ] Ω => σ a).Finite) : IsAlgebraic κ a :=
  by_contra fun n => Set.infinite_range_of_injective (f := fun c : κ => a + algebraMap κ Ω c)
    (fun _ _ e => (algebraMap κ Ω).injective (add_left_cancel e)) (h.subset (by
      rintro _ ⟨c, rfl⟩
      have m : Transcendental κ (a + algebraMap κ Ω c) := fun e => n (by simpa using e.sub (isAlgebraic_algebraMap c))
      exact conj fun p => ⟨fun e => by simp [_root_.transcendental_iff.1 n p e], fun e => by simp [_root_.transcendental_iff.1 m p e]⟩))
theorem polynomial_rings_exists_lem [IsAlgClosed Ω] [CharZero κ] {a : Ω} (h : ∀ σ : Ω ≃ₐ[κ] Ω, σ a = a) : a ∈ (algebraMap κ Ω).range := by
  classical
  have i := (polynomial_rings_eq_lem_4600 ((Set.finite_singleton a).subset (by rintro _ ⟨σ, rfl⟩; exact h σ))).isIntegral
  refine minpoly.natDegree_eq_one_iff.1 (le_antisymm ?_ (minpoly.natDegree_pos i))
  rw [← Polynomial.card_rootSet_eq_natDegree (K := Ω) (minpoly.irreducible i).separable (IsAlgClosed.splits _)]
  have k : ∀ b : (minpoly κ a).rootSet Ω, b.1 = a := fun b => by
    have e := minpoly.eq_of_irreducible_of_monic (minpoly.irreducible i) (Polynomial.aeval_eq_zero_of_mem_rootSet b.2) (minpoly.monic i)
    obtain ⟨σ, hσ⟩ := conj (κ := κ) (a := a) (b := b) fun p => by rw [← minpoly.dvd_iff, ← minpoly.dvd_iff, ← e]
    exact hσ.symm.trans (h σ)
  exact Fintype.card_le_one_iff.2 fun b c => Subtype.ext ((k b).trans (k c).symm)

variable (κ) in
def PolynomialRingsNs1390 (x : Fin 3 → Ω) : Prop := ∀ A : MatrixLinearNs2040 κ 2, PolynomialRingsNs232 A → aeval x A ≠ 0
variable {x y : Fin 3 → Ω} {f : ArtinGaloisNs82 κ 2} {q q' A : MatrixLinearNs2040 Ω 2} {b : ℕ}
theorem PolynomialRingsNs1390.polynomial_rings_ne_zero_lem_320 (h : AlgebraicIndependent κ x) : PolynomialRingsNs1390 κ x := fun _ a => (map_ne_zero_iff _ h).2 a.1
theorem PolynomialRingsNs1390.matrix_linear_ne_zero_of_matrix_lem_2 (h : PolynomialRingsNs1390 κ x) (i) : x i ≠ 0 := by simpa using h _ (PolynomialRingsNs232.tot_deg_eq_lem_24 (isHomogeneous_X κ i) (X_ne_zero i)).1
theorem PolynomialRingsNs1390.smul (h : PolynomialRingsNs1390 κ x) {c : Ω} (hc : c ≠ 0) : PolynomialRingsNs1390 κ (c • x) := fun A a => by
  rw [matrix_linear_eq_lem_5798 a.2]; exact mul_ne_zero (pow_ne_zero _ hc) (h A a)
theorem matrix_linear_subset_lem_42 (h : x 0 ≠ 0) : linear_recurrence_le_lem x ⊆ core_arithmetic_eq_lem_154 κ {x 1 / x 0, x 2 / x 0} := by
  have m : ∀ i, x i / x 0 ∈ adjoin κ {x 1 / x 0, x 2 / x 0} := fun i => by
    fin_cases i
    · exact (div_self h).symm ▸ one_mem _
    · exact subset_adjoin _ _ (.inl rfl)
    · exact subset_adjoin _ _ (.inr rfl)
  rintro _ ⟨i, j, rfl⟩
  exact matrix_linear_subset_lem_32 (div_div_div_cancel_right₀ h (x i) (x j) ▸ div_mem (m i) (m j))
theorem PolynomialRingsNs1390.polynomial_rings_subset_lem_6 (h : PolynomialRingsNs1390 κ x) (u : Ω) : ¬ linear_recurrence_le_lem x ⊆ core_arithmetic_eq_lem_154 κ {u} := fun c => by
  have ind : AlgebraicIndependent κ fun i : Fin 2 => x i.succ / x 0 := algebraicIndependent_iff.2 fun P e => by
    obtain ⟨G, g1, g2⟩ := mvpoly_poly_eq_lem_2456 (rename Fin.succ P) 0 le_rfl
    have matrixLinearDef_936 : G = 0 := by_contra fun n => h.smul (inv_ne_zero (h.matrix_linear_ne_zero_of_matrix_lem_2 0)) G (PolynomialRingsNs232.tot_deg_eq_lem_24 g1 n).1 (by
      rw [g2 _ _ (inv_mul_cancel₀ (h.matrix_linear_ne_zero_of_matrix_lem_2 0)), aeval_rename, ← e]
      exact congrArg (aeval · P) (funext fun i => (div_eq_inv_mul _ _).symm))
    have := g2 _ (Fin.cons 1 X : Fin 3 → MvPolynomial (Fin 2) κ) rfl
    rwa [matrixLinearDef_936, map_zero, aeval_rename, show (Fin.cons 1 X : Fin 3 → MvPolynomial (Fin 2) κ) ∘ Fin.succ = X from rfl,
      aeval_X_left_apply, eq_comm] at this
  have := (Matroid.Indep.encard_le_eRk_of_subset (M := AlgebraicIndependent.matroid κ Ω) ind.to_subtype_range
    (by rintro _ ⟨i, rfl⟩; exact c ⟨_, _, rfl⟩)).trans ((Matroid.eRk_closure_eq _ _).trans_le (Matroid.eRk_le_encard _ _))
  rw [ind.injective.encard_range, Set.encard_singleton] at this
  simp at this
theorem abelian_heights_eq_lem_336 {Ω' σ : Type} [Field Ω'] (j : Ω →+* Ω') {A : MvPolynomial σ Ω} (h : PolynomialRingsNs232 A) :
    PolynomialRingsNs232 (MvPolynomial.map j A) ∧ (MvPolynomial.map j A).totalDegree = A.totalDegree :=
  PolynomialRingsNs232.tot_deg_eq_lem_24 (h.2.map j) ((map_ne_zero_iff _ (map_injective j j.injective)).2 h.1)
abbrev witt_subspace_eq_lem_6 (σ : Ω →ₐ[κ] Ω) : MatrixLinearNs2040 Ω 2 →+* MatrixLinearNs2040 Ω 2 := MvPolynomial.map (σ : Ω →+* Ω)
theorem mvpoly_poly_prime_eq_lem_8 (σ : Ω →ₐ[κ] Ω) (f : ArtinGaloisNs82 κ 2) (r : MatrixLinearNs2040 Ω 2) : witt_subspace_eq_lem_6 σ (up Ω f r) = up Ω f (witt_subspace_eq_lem_6 σ r) := by
  simp only [up, map_bind₁, MvPolynomial.map_map, AlgHom.comp_algebraMap]
theorem prime_bij_eq_lem {σ : Ω →ₐ[κ] Ω} (hσ : Function.Bijective σ) (h : Prime q) : Prime (witt_subspace_eq_lem_6 σ q) :=
  (MulEquiv.prime_iff (mapEquiv _ (RingEquiv.ofBijective (σ : Ω →+* Ω) hσ))).2 h
theorem coeff_eq_of_bij_lem {σ : Ω →ₐ[κ] Ω} (hσ : Function.Bijective σ) (h : IsSumExistsPred2 f b q) : IsSumExistsPred2 f b (witt_subspace_eq_lem_6 σ q) :=
  ⟨prime_bij_eq_lem hσ h.1, (abelian_heights_eq_lem_336 _ h.2.1).1, fun i => (h.2.2 i).elim fun r ⟨a, c, d⟩ =>
    ⟨_, (abelian_heights_eq_lem_336 _ a).1, (abelian_heights_eq_lem_336 _ a).2.trans_le c, mvpoly_poly_prime_eq_lem_8 σ _ r ▸ _root_.map_dvd (witt_subspace_eq_lem_6 σ) d⟩⟩
theorem mvpoly_poly_sum_exists_lem_34 (h : Associated q q') (α β) : q'.coeff α / q'.coeff β = q.coeff α / q.coeff β := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨c, hc, e⟩ := isUnit_iff_eq_C_of_isReduced.1 u.isUnit
  rw [e, mul_comm, coeff_C_mul, coeff_C_mul, mul_div_mul_left _ _ hc.ne_zero]
theorem polynomial_rings_exists_lem_254 (σ : Ω →ₐ[κ] Ω) (h0 : q ≠ 0) (h : ∀ c ∈ coeff_eq_lem_6 q, σ c = c) : ∃ c, c ≠ 0 ∧ witt_subspace_eq_lem_6 σ q = C c * q := by
  obtain ⟨β, hβ⟩ := MvPolynomial.ne_zero_iff.1 h0
  have n := (_root_.map_ne_zero σ).2 hβ
  refine ⟨σ (q.coeff β) / q.coeff β, div_ne_zero n hβ, MvPolynomial.ext _ _ fun α => ?_⟩
  have := h _ ⟨α, β, rfl⟩
  rw [map_div₀, div_eq_iff n] at this
  rw [coeff_map, coeff_C_mul]
  exact this.trans (by ring)
variable (κ) in
def CoreArithmeticNs2824 (s : Set Ω) (A : MatrixLinearNs2040 Ω 2) : Prop := ∀ σ : Ω →ₐ[κ] Ω, (∀ a ∈ s, σ a = a) → ∃ c, c ≠ 0 ∧ witt_subspace_eq_lem_6 σ A = C c * A
theorem polynomial_rings_eq_lem_2306 {s : Set Ω} (h0 : q ≠ 0) (h : coeff_eq_lem_6 q ⊆ s) : CoreArithmeticNs2824 κ s q := fun σ e => polynomial_rings_exists_lem_254 σ h0 fun c hc => e c (h hc)
theorem polynomial_rings_eq_lem_376 (σ : Ω →ₐ[κ] Ω) (y : Fin 3 → Ω) (q : MatrixLinearNs2040 Ω 2) : eval (σ ∘ y) (witt_subspace_eq_lem_6 σ q) = σ (eval y q) :=
  (map_eval (σ : Ω →+* Ω) y q).symm

variable [IsAlgClosed κ]
variable (Ω) in
def complexAnalyticDef_134 {N : ℕ} (f : ArtinGaloisNs82 κ N) : ArtinGaloisNs82 Ω N where
  F i := MvPolynomial.map (algebraMap κ Ω) (f.F i)
  d := f.d
  d_pos := f.d_pos
  hom i := (f.hom i).map (algebraMap κ Ω)
  prop_fld_1726 y h := by_contra fun c => f.matrix_linear_ne_zero_lem_514 c (funext fun i => by rw [ArtinGaloisNs82.matrix_linear_exists_lem_20, aeval_def, ← eval_map, h, Pi.zero_apply])
theorem mvpoly_poly_eq_lem_1046 (f : ArtinGaloisNs82 κ 2) (y : Fin 3 → Ω) : (complexAnalyticDef_134 Ω f).matrix_linear_exists_lem_20 y = f.matrix_linear_exists_lem_20 y := funext fun i => aeval_map_algebraMap Ω y (f.F i)
theorem mvpoly_poly_matrix_eq_lem_52 (f : ArtinGaloisNs82 κ 2) : (complexAnalyticDef_134 Ω f).matrix_linear_eq_lem_128 = MvPolynomial.map (algebraMap κ Ω) f.matrix_linear_eq_lem_128 := by
  rw [ArtinGaloisNs82.matrix_linear_eq_lem_128, ArtinGaloisNs82.matrix_linear_eq_lem_128, RingHom.map_det]
  exact congrArg Matrix.det (Matrix.ext fun i j => pderiv_map (f := f.F i))
theorem polynomial_rings_eq_of_mvpoly_poly_lem_64 (f : ArtinGaloisNs82 κ 2) (y : Fin 3 → Ω) (r : MatrixLinearNs2040 Ω 2) : eval y (up Ω f r) = eval (f.matrix_linear_exists_lem_20 y) r :=
  ((complexAnalyticDef_134 Ω f).matrix_linear_eq_lem_7390 y r).trans (by rw [mvpoly_poly_eq_lem_1046]; rfl)
theorem polynomial_rings_eq_lem_6264 (f g : ArtinGaloisNs82 κ 2) (r : MatrixLinearNs2040 Ω 2) : up Ω (f.matrixLinearDef_6 g) r = up Ω f (up Ω g r) :=
  (congrArg (bind₁ · r) (funext fun _ => map_bind₁ _ _ _)).trans ((complexAnalyticDef_134 Ω f).matrix_linear_eq_lem_8762 (complexAnalyticDef_134 Ω g) r)
omit [IsAlgClosed κ] in
theorem tensor_liouville_eq_lem_944 (f : ArtinGaloisNs82 κ 2) (r : MatrixLinearNs2040 Ω 2) : up Ω (f.pow 0) r = r := by simp [up, ArtinGaloisNs82.pow, ArtinGaloisNs82.mvpoly_poly_eq_lem]
theorem PolynomialRingsNs1390.matrix_linear_exists_lem_20 (h : PolynomialRingsNs1390 κ x) (f : ArtinGaloisNs82 κ 2) : PolynomialRingsNs1390 κ (f.matrix_linear_exists_lem_20 x) := fun A a => f.matrix_linear_eq_lem_7390 x A ▸ h _ (f.tot_deg_ne_zero_lem_4 a).1
theorem PolynomialRingsNs1390.polynomial_rings_eq_lem_3134 (h : PolynomialRingsNs1390 κ (f.matrix_linear_exists_lem_20 x)) : PolynomialRingsNs1390 κ x := fun A a e => by
  obtain ⟨U, u, V, d⟩ := f.convex_measure_prop_lem_2 a
  exact h U u (by rw [← f.matrix_linear_eq_lem_7390, d, map_mul, e, zero_mul])
variable [CharZero κ]
theorem PolynomialRingsNs1390.matrix_linear_eq_lem_128 (h : PolynomialRingsNs1390 κ x) (f : ArtinGaloisNs82 κ 2) : eval x (complexAnalyticDef_134 Ω f).matrix_linear_eq_lem_128 ≠ 0 := by
  rw [mvpoly_poly_matrix_eq_lem_52, eval_map]
  exact h _ (PolynomialRingsNs232.tot_deg_eq_lem_24 f.matrix_det_deriv_eq_lem_26 f.matrix_linear_ne_zero_lem_274).1
variable [IsAlgClosed Ω]
omit [IsAlgClosed κ] in
theorem polynomialRingsDef_124 (s : Set Ω) (h : PolynomialRingsNs232 q) (hA : PolynomialRingsNs232 A) (c : IsRelPrime q A) (hs : CoreArithmeticNs2824 κ s q) (hs' : CoreArithmeticNs2824 κ s A)
    (e : eval y q = 0) (e' : eval y A = 0) : linear_recurrence_le_lem y ⊆ core_arithmetic_eq_lem_154 κ s := by
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap κ Ω).injective
  rintro _ ⟨i, j, rfl⟩
  by_cases n : y j = 0
  · exact matrix_linear_subset_lem_32 (by rw [n, div_zero]; exact zero_mem _)
  refine matrix_linear_iff_lem_780.2 (polynomial_rings_eq_lem_4600 (((abs_eq_zero_of_prime_lem_2 h hA c j).image (· i)).subset ?_))
  rintro _ ⟨σ, rfl⟩
  have k : ∀ G : MatrixLinearNs2040 Ω 2, PolynomialRingsNs232 G → CoreArithmeticNs2824 κ s G → eval y G = 0 →
      eval ((σ.restrictScalars κ).toAlgHom ∘ ((y j)⁻¹ • y)) G = 0 := fun G g a e => by
    obtain ⟨c, c0, d⟩ := a (σ.restrictScalars κ).toAlgHom fun c hc => σ.commutes ⟨c, subset_adjoin _ _ hc⟩
    have := polynomial_rings_eq_lem_376 (σ.restrictScalars κ).toAlgHom ((y j)⁻¹ • y) G
    rw [d, map_mul, eval_C, show eval ((y j)⁻¹ • y) G = 0 from (matrix_linear_eq_lem_5798 g.2 _ _).trans (mul_eq_zero_of_right _ e),
      map_zero] at this
    exact (mul_eq_zero.1 this).resolve_left c0
  exact ⟨_, ⟨by simp [n], k q h hs e, k A hA hs' e'⟩,
    by simp [div_eq_inv_mul]⟩

theorem polynomial_rings_ne_zero_lem_88 (d2 : 2 ≤ f.d) (b : ℕ) (h : PolynomialRingsNs1390 κ x) : ∃ G : MatrixLinearNs2040 Ω 2, G ≠ 0 ∧ ∀ q, IsSumExistsPred2 f b q → eval x q = 0 → q ∣ G := by
  classical
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap κ Ω).injective
  obtain ⟨g, hg⟩ : ∃ g, g = f.pow (b * b * b) := ⟨_, rfl⟩
  have fin : {z : Fin 3 → Ω | g.matrix_linear_exists_lem_20 z = g.matrix_linear_exists_lem_20 x}.Finite := by
    choose p p1 p2 using fun i => g.matrix_linear_eq_lem_13818 (X i)
    refine (Set.Finite.pi' fun i => ((p i).map (aeval (g.matrix_linear_exists_lem_20 x)).toRingHom).roots.finite_toSet).subset fun z hz i =>
      (Polynomial.mem_roots ((p1 i).map _).ne_zero).2 ?_
    have := congrArg (aeval z).toRingHom (p2 i)
    rw [Polynomial.hom_eval₂, map_zero] at this
    rw [Polynomial.IsRoot, Polynomial.eval_map, ← hz, ← this]
    congr 1
    · exact RingHom.ext fun A => (g.matrix_linear_eq_lem_7390 z A).symm
    · exact (aeval_X _ _).symm
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin 3 → Ω), ∀ z, z ∈ S ↔ ∃ w, g.matrix_linear_exists_lem_20 w = g.matrix_linear_exists_lem_20 x ∧ (w 0)⁻¹ • w = z :=
    ⟨(fin.image _).toFinset, fun z => Set.Finite.mem_toFinset _⟩
  have logSuppCoeffDef : ∀ w, g.matrix_linear_exists_lem_20 w = g.matrix_linear_exists_lem_20 x → PolynomialRingsNs1390 κ w := fun w e => .polynomial_rings_eq_lem_3134 (f := g) (e ▸ h.matrix_linear_exists_lem_20 g)
  have key : ∀ q, IsSumExistsPred2 f b q → eval x q = 0 → ∀ q', IsSumExistsPred2 f b q' → (∀ z ∈ S, eval z q = 0 → eval z q' = 0) → q ∣ q' := by
    intro q m e q' m' sub
    have dg : ∀ q : MatrixLinearNs2040 Ω 2, IsSumExistsPred2 f b q → q.totalDegree ≤ b := fun q m => (m.2.2 0).elim fun r ⟨a, c, d⟩ =>
      (totalDegree_le_of_dvd_of_isDomain (tensor_liouville_eq_lem_944 f r ▸ d) a.1).trans c
    obtain ⟨P', a'⟩ := C.artin_galois_eq_of_prime_lem_122 m.2.1 m.1
    obtain ⟨r, r1, r2, matrix_linear_le_lem_238⟩ := m.2.2 (b * b * b)
    obtain ⟨H, h1, h2, h3⟩ := prime_exists_of_mvpoly_poly_lem ((complexAnalyticDef_134 Ω g).matrix_linear_exists_lem_20 P'.y) r r1.1 (((complexAnalyticDef_134 Ω g).matrix_linear_eq_lem_7390 _ _).symm.trans
      ((P'.polynomial_rings_iff_lem_186 ((complexAnalyticDef_134 Ω g).matrix_linear_eq_lem_4342 r1.2)).2 (a'.dvd.trans (hg ▸ matrix_linear_le_lem_238))))
    obtain ⟨P, a⟩ := C.artin_galois_eq_of_prime_lem_122 (r1.polynomial_rings_eq_lem_88 h2) h1
    obtain ⟨o⟩ := C.artin_galois_eq_lem_1870 (complexAnalyticDef_134 Ω g) (P' := P') (P := P) (((P'.polynomial_rings_iff_lem_186 ((complexAnalyticDef_134 Ω g).matrix_linear_eq_lem_4342
      (r1.polynomial_rings_eq_lem_88 h2).2)).1 (((complexAnalyticDef_134 Ω g).matrix_linear_eq_lem_7390 _ _).trans h3)).trans (_root_.map_dvd _ a.symm.dvd))
    have z0 : ∀ {G G' : MatrixLinearNs2040 Ω 2} {z}, G ∣ G' → eval z G = 0 → eval z G' = 0 := fun d e =>
      zero_dvd_iff.1 (e ▸ _root_.map_dvd (eval _) d)
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := P'.polynomial_rings_eq_lem_5426 (fun c => h.matrix_linear_ne_zero_of_matrix_lem_2 0 (congrFun c 0)) (z0 a'.symm.dvd e)
    have le := o.matrix_card_le_lem_14 (tensor_liouville_le_lem_2 o.φ v) (S.filter fun z => eval z q = 0) fun w hw => by
      obtain ⟨z, hz⟩ := w.polynomial_rings_exists_lem_780 P'.polynomial_rings_ne_zero_lem_176
      obtain ⟨c, hc⟩ := (hw ▸ o.polynomial_rings_prop_lem_22 hz).convex_measure_mem_lem_14 (o.polynomial_rings_prop_lem_22 core_arithmetic_eq_lem_15176)
      obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c g.d_pos
      rw [mvpoly_poly_eq_lem_1046, mvpoly_poly_eq_lem_1046, ← g.artin_galois_eq_lem_66] at hc
      have p := logSuppCoeffDef _ hc.symm
      have n := inv_ne_zero (p.matrix_linear_ne_zero_of_matrix_lem_2 0)
      have ce : w.CoreArithmeticNs2600 P'.y (((t • z) 0)⁻¹ • t • z) := by
        obtain ⟨-, c, hc⟩ := hz
        refine ⟨fun e => (p.smul n).matrix_linear_ne_zero_of_matrix_lem_2 0 (congrFun e 0), (((t • z) 0)⁻¹ * t) • c, fun i => ?_⟩
        convert (hc i).smul (((t • z) 0)⁻¹ * t) using 1
        simp [Algebra.smul_def, mul_sub, mul_assoc]
      refine ⟨_, Finset.mem_filter.2 ⟨(hS _).2 ⟨_, hc.symm, rfl⟩, (ce.polynomial_rings_iff_lem_258 m.2.1.2).1 ((Place.polynomial_rings_iff_lem_258 m.2.1.2).2 ?_)⟩, ce,
        (p.smul n).matrix_linear_eq_lem_128 g⟩
      rw [(P'.polynomial_rings_iff_lem_186 m.2.1.2).2 a'.dvd]
      exact w.matrix_linear_eq_lem_12404 _
    have e1 := o.polynomial_rings_eq_lem_7218
    have e2 : P.e ≤ b := (totalDegree_le_of_dvd_of_isDomain (a.dvd.trans h2) r1.1).trans r2
    have matrix_linear_eq_lem_9940 : P'.e ≤ b := (totalDegree_le_of_dvd_of_isDomain a'.dvd m.1.ne_zero).trans (dg q m)
    have matrix_linear_eq_lem_662 : b * b * b < (complexAnalyticDef_134 Ω g).d := by rw [hg]; exact (Nat.lt_pow_self d2).trans_eq (f.abs_eq_lem_504 _).symm
    have one : ∀ z : S.filter fun z => eval z q = 0, z.1 0 = 1 := fun z => by
      obtain ⟨w, a, c⟩ := (hS _).1 (Finset.mem_filter.1 z.2).1
      exact c ▸ inv_mul_cancel₀ ((logSuppCoeffDef w a).matrix_linear_ne_zero_of_matrix_lem_2 0)
    refine a'.symm.dvd.trans (P'.abelian_heights_dvd_of_card_lem m'.2.1.2 Finset.univ (fun z : S.filter fun z => eval z q = 0 => z.1) ?_
      (fun z c => one_ne_zero ((one z).symm.trans (congrFun c 0))) (fun i j n c e => n (Subtype.ext ?_))
      (fun z _ => z0 a'.symm.dvd (Finset.mem_filter.1 z.2).2) fun z _ => (Finset.mem_filter.1 z.2).elim (sub _))
    · rw [Finset.card_univ, Fintype.card_coe]
      refine (Nat.mul_le_mul (dg q' m') matrix_linear_eq_lem_9940).trans_lt (lt_of_lt_of_le (Nat.lt_of_mul_lt_mul_right (a := b) ?_) le)
      exact matrix_linear_eq_lem_662.trans_le ((Nat.le_mul_of_pos_right _ P'.polynomial_rings_lt_lem_40).trans (e1.ge.trans (Nat.mul_le_mul_left _ e2)))
    · rw [e, show c = 1 by simpa [one] using (congrFun e 0).symm, one_smul]
  have ch : ∀ Z : Finset (Fin 3 → Ω), ∃ G : MatrixLinearNs2040 Ω 2, G ≠ 0 ∧ ∀ q, IsSumExistsPred2 f b q → eval x q = 0 →
      (S.filter fun z => eval z q = 0) = Z → q ∣ G := fun Z => by
    by_cases e : ∃ q', IsSumExistsPred2 f b q' ∧ (S.filter fun z => eval z q' = 0) = Z
    · obtain ⟨q', m', e⟩ := e
      exact ⟨q', m'.1.ne_zero, fun q m a c => key q m a q' m' fun z hz d =>
        (Finset.mem_filter.1 ((c.trans e.symm).subset (Finset.mem_filter.2 ⟨hz, d⟩))).2⟩
    · exact ⟨1, one_ne_zero, fun q m _ c => absurd ⟨q, m, c⟩ e⟩
  choose G g1 g2 using ch
  exact ⟨∏ Z ∈ S.powerset, G Z, Finset.prod_ne_zero_iff.2 fun Z _ => g1 Z, fun q m a => (g2 _ q m a rfl).trans
    (Finset.dvd_prod_of_mem _ (Finset.mem_powerset.2 (Finset.filter_subset _ _)))⟩

theorem polynomial_rings_eq_lem_2404 : IsArtinGaloisExistsPred328 := fun _ _ _ _ _ _ _ _ _ d b _ h => polynomial_rings_ne_zero_lem_88 d b (.polynomial_rings_ne_zero_lem_320 h)

end
end ArtinGaloisNs2890.W
