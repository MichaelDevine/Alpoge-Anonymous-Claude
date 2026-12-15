import Proofs.PolynomialRings.WCoreArithmeticEq
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs2890.W
open MvPolynomial IntermediateField PolynomialRingsNs ArtinGaloisNs2890.PolynomialRingsNs1370
open ArtinGaloisNs3042 (linear_recurrence_le_lem mvpoly_poly_eq_lem_4 polyIdealPrimeDef)
noncomputable section
variable {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω]
variable {x y : Fin 3 → Ω} {f : ArtinGaloisNs82 κ 2} {q q' A : MatrixLinearNs2040 Ω 2} {b : ℕ} {s : Set Ω} {u : Ω}

theorem matrixLinearDef_10 {G G' : MatrixLinearNs2040 Ω 2} (d : G ∣ G') (e : eval y G = 0) : eval y G' = 0 := zero_dvd_iff.1 (e ▸ _root_.map_dvd (eval y) d)
theorem abs_dvd_of_prime_lem {G : MatrixLinearNs2040 Ω 2} (h : G ≠ 0) : {a : Associates (MatrixLinearNs2040 Ω 2) | a ∣ Associates.mk G}.Finite := by
  haveI := UniqueFactorizationMonoid.fintypeSubtypeDvd _ (Associates.mk_ne_zero.2 h)
  exact Finite.of_fintype {a // a ∣ Associates.mk G}
theorem mvpoly_poly_coeff_eq_lem_162 (σ τ : Ω →ₐ[κ] Ω) (q : MatrixLinearNs2040 Ω 2) : witt_subspace_eq_lem_6 σ (witt_subspace_eq_lem_6 τ q) = witt_subspace_eq_lem_6 (σ * τ) q := MvPolynomial.map_map _ _ _
theorem coeff_mem_lem_224 (σ : Ω →ₐ[κ] Ω) (q : MatrixLinearNs2040 Ω 2) (α β) : (witt_subspace_eq_lem_6 σ q).coeff α / (witt_subspace_eq_lem_6 σ q).coeff β = σ (q.coeff α / q.coeff β) := by
  rw [coeff_map, coeff_map, map_div₀]; rfl
theorem CoreArithmeticNs2824.discr_finrank_dvd_lem (h : CoreArithmeticNs2824 κ s A) (σ : Ω →ₐ[κ] Ω) (e : ∀ a ∈ s, σ a = a) : Associated (witt_subspace_eq_lem_6 σ A) A := by
  obtain ⟨c, c0, d⟩ := h σ e
  exact d ▸ associated_unit_mul_left _ _ (c0.isUnit.map C)
theorem CoreArithmeticNs2824.up (h : CoreArithmeticNs2824 κ s A) (f : ArtinGaloisNs82 κ 2) : CoreArithmeticNs2824 κ s (up Ω f A) := fun σ e => (h σ e).imp fun c h =>
  ⟨h.1, by rw [mvpoly_poly_prime_eq_lem_8, h.2, map_mul, algHom_C, algebraMap_eq]⟩
theorem mvpoly_poly_eq_lem_856 (s : Set Ω) (A : MatrixLinearNs2040 κ 2) : CoreArithmeticNs2824 κ s (MvPolynomial.map (algebraMap κ Ω) A) := fun σ _ =>
  ⟨1, one_ne_zero, by rw [MvPolynomial.map_map, AlgHom.comp_algebraMap, map_one, one_mul]⟩
theorem core_arithmetic_eq_lem_4674 (σ : Ω →ₐ[κ] Ω) (f : ArtinGaloisNs82 κ 2) (y : Fin 3 → Ω) : σ ∘ f.matrix_linear_exists_lem_20 y = f.matrix_linear_exists_lem_20 (σ ∘ y) :=
  funext fun _ => comp_aeval_apply _ _ _
theorem polynomial_rings_mem_lem_292 (σ : Ω →ₐ[κ] Ω) {a : Ω} (h : a ∈ core_arithmetic_eq_lem_154 κ {u}) : σ a ∈ core_arithmetic_eq_lem_154 κ {σ u} := by
  rw [matrix_linear_iff_lem_780, ← Set.image_singleton, ← adjoin_map]
  exact (matrix_linear_iff_lem_780.1 h).ringHom_of_comp_eq (equivMap _ σ) σ (equivMap _ σ).injective (by ext; rfl)
theorem polynomial_rings_subset_lem_46 (σ : Ω →ₐ[κ] Ω) (h : coeff_eq_lem_6 q ⊆ core_arithmetic_eq_lem_154 κ {u}) : coeff_eq_lem_6 (witt_subspace_eq_lem_6 σ q) ⊆ core_arithmetic_eq_lem_154 κ {σ u} := by
  rintro _ ⟨α, β, rfl⟩
  rw [coeff_mem_lem_224]
  exact polynomial_rings_mem_lem_292 σ (h ⟨α, β, rfl⟩)
theorem coeff_mem_lem_38 (q : MatrixLinearNs2040 Ω 2) : (coeff_eq_lem_6 q).Finite := by
  classical
  have h : ∀ α, q.coeff α ∈ insert 0 (q.coeffs : Set Ω) := fun α => (em _).imp_right (coeff_mem_coeffs α)
  exact ((q.coeffs.finite_toSet.insert 0).image2 (· / ·) (q.coeffs.finite_toSet.insert 0)).subset
    fun _ ⟨α, β, e⟩ => ⟨_, h α, _, h β, e.symm⟩
theorem polynomial_rings_eq_lem_1326 (h : AlgebraicIndependent κ x) : x 0 ∉ core_arithmetic_eq_lem_154 κ (linear_recurrence_le_lem x) := fun c => by
  have n := (PolynomialRingsNs1390.polynomial_rings_ne_zero_lem_320 h).matrix_linear_ne_zero_of_matrix_lem_2 0
  have := (Matroid.Indep.encard_le_eRk_of_subset (M := AlgebraicIndependent.matroid κ Ω) h.to_subtype_range (by
    rintro _ ⟨i, rfl⟩
    exact abs_le_lem_2022 (matrix_linear_subset_lem_42 n) (mul_div_cancel₀ (x i) n ▸ matrix_linear_iff_lem_780.2 ((matrix_linear_iff_lem_780.1 c).mul (matrix_linear_iff_lem_780.1 (polynomial_rings_iff_lem_288 _ ⟨i, 0, rfl⟩)))))).trans
    ((Matroid.eRk_closure_eq _ _).trans_le ((Matroid.eRk_le_encard _ _).trans (Set.encard_insert_le _ _)))
  rw [h.injective.encard_range, Set.encard_singleton, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at this
  exact absurd this (by decide)
theorem core_arithmetic_eq_lem_304 {M : Type} [Field M] [Algebra M Ω] {t : Ω} (ht : Transcendental M t) (y : Fin 3 → M) (P : MatrixLinearNs2040 M 2)
    (h : aeval (t • algebraMap M Ω ∘ y) P = 0) (n : ℕ) : eval y (homogeneousComponent n P) = 0 := by
  rw [← poly_coeff_ne_zero_of_mvpoly_lem_2, ← Polynomial.coeff_map, _root_.transcendental_iff.1 ht ((mvpolyPolyDef_874 P).map (eval y)), Polynomial.coeff_zero]
  rw [← h]
  clear h
  induction P using MvPolynomial.induction_on with
  | C a => simp [mvpolyPolyDef_874]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, Polynomial.map_mul, hp]; simp [mvpolyPolyDef_874]; exact .inl (mul_comm _ _)
theorem polynomial_rings_exists_lem_500 {H T : Type} (c : H → T) (fin : (Set.range c).Finite) (θ : H → H) (h : ∀ a b, c (θ a) = c (θ b) → c a = c b)
    (b : H) : ∃ a, c (θ a) = c b := by
  haveI := fin.to_subtype
  obtain ⟨a, e⟩ := Finite.surjective_of_injective (f := fun t : Set.range c => ⟨c (θ t.2.choose), _, rfl⟩) (fun t t' e =>
    Subtype.ext (t.2.choose_spec.symm.trans ((h _ _ (congrArg Subtype.val e)).trans t'.2.choose_spec))) ⟨_, b, rfl⟩
  exact ⟨_, congrArg Subtype.val e⟩

variable [CharZero κ] [IsAlgClosed Ω]
theorem computable_abs_exists_lem {G : MatrixLinearNs2040 Ω 2} (h : G ≠ 0) (d : ∀ σ : Ω →ₐ[κ] Ω, Function.Bijective σ → (∀ a ∈ s, σ a = a) → witt_subspace_eq_lem_6 σ q ∣ G) :
    coeff_eq_lem_6 q ⊆ core_arithmetic_eq_lem_154 κ s := by
  rintro _ ⟨α, β, rfl⟩
  refine matrix_linear_iff_lem_780.2 (polynomial_rings_eq_lem_4600 (((abs_dvd_of_prime_lem h).image fun a => (Quot.out a).coeff α / (Quot.out a).coeff β).subset ?_))
  rintro _ ⟨σ, rfl⟩
  exact ⟨_, Associates.mk_dvd_mk.2 (d (σ.restrictScalars κ).toAlgHom σ.bijective fun c hc => σ.commutes ⟨c, subset_adjoin _ _ hc⟩),
    (mvpoly_poly_sum_exists_lem_34 (Associates.mk_eq_mk_iff_associated.1 (Quot.out_eq _).symm) α β).trans (coeff_mem_lem_224 _ q α β)⟩
theorem prime_exists_lem_40 (hq : Prime q) (h : PolynomialRingsNs232 q) (hA : PolynomialRingsNs232 A) (hs : CoreArithmeticNs2824 κ s q) (hs' : CoreArithmeticNs2824 κ s A) (e : eval y q = 0) (e' : eval y A = 0)
    (n : ¬ linear_recurrence_le_lem y ⊆ core_arithmetic_eq_lem_154 κ s) : q ∣ A := by_contra fun c => n (polynomialRingsDef_124 s h hA (hq.irreducible.isRelPrime_iff_not_dvd.2 c) hs hs' e e')
omit [CharZero κ] in
theorem poly_eq_lem_2 (hq : Prime q) (h : PolynomialRingsNs232 q) {t : Ω} (ht : t ∉ core_arithmetic_eq_lem_154 κ s) : ∃ y, eval y q = 0 ∧ ¬ linear_recurrence_le_lem y ⊆ core_arithmetic_eq_lem_154 κ s := by
  have d : 0 < q.totalDegree := Nat.pos_of_ne_zero fun e => hq.not_unit (by
    rw [totalDegree_eq_zero_iff_eq_C.1 e] at hq ⊢
    exact (Ne.isUnit fun c => hq.ne_zero (by rw [c, map_zero])).map C)
  have l : ((∑ i : Fin 3, C (t ^ i.1) * X i : MatrixLinearNs2040 Ω 2) ^ q.totalDegree).IsHomogeneous q.totalDegree := by
    simpa only [one_mul] using (IsHomogeneous.sum Finset.univ _ _ fun (i : Fin 3) _ => (isHomogeneous_X Ω i).C_mul (t ^ i.1)).pow q.totalDegree
  by_contra! c
  generalize hp : (∑ i : Fin 3, C (t ^ i.1) * X i : MatrixLinearNs2040 Ω 2) ^ q.totalDegree = p at l
  refine absurd (X_injective (ArtinGaloisNs82.inj_eq_lem_200 ⟨![q, p, p], _, d, fun i => by fin_cases i; exacts [h.2, l, l], fun y e =>
    funext fun j => by_contra fun n => ht (abs_le_lem_2022 (c y (e 0)) (matrix_linear_iff_lem_780.2 ⟨∑ i : Fin 3, Polynomial.monomial i.1
      ⟨y i / y j, subset_adjoin _ _ ⟨i, j, rfl⟩⟩, fun z => n ?_, ?_⟩))⟩
    ((bind₁_X_right ![q, p, p] 1).trans (bind₁_X_right ![q, p, p] 2).symm))) (show (1 : Fin 3) ≠ 2 by decide)
  · simpa [Polynomial.coeff_monomial, Fin.val_inj, Subtype.ext_iff] using congrArg (·.coeff j.1) z
  · have := pow_eq_zero_iff d.ne' |>.1 ((map_pow _ _ _).symm.trans ((congrArg (eval y) hp).trans (e 1)))
    simp only [map_sum, map_mul, eval_C, eval_X, Polynomial.aeval_monomial] at this ⊢
    rw [← zero_div (y j), ← this, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => (mul_comm _ _).trans (mul_div_assoc _ _ _).symm
variable [IsAlgClosed κ]
omit [CharZero κ] [IsAlgClosed Ω] in
theorem const (h : PolynomialRingsNs232 q) (c : coeff_eq_lem_6 q ⊆ core_arithmetic_eq_lem_154 κ ∅) : ∃ A : MatrixLinearNs2040 κ 2, PolynomialRingsNs232 A ∧ Associated (MvPolynomial.map (algebraMap κ Ω) A) q := by
  obtain ⟨β, hβ⟩ := MvPolynomial.ne_zero_iff.1 h.1
  obtain ⟨A, e⟩ : C (q.coeff β)⁻¹ * q ∈ Set.range (MvPolynomial.map (algebraMap κ Ω)) := mem_range_map_iff_coeffs_subset.2 fun a ha => by
    obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 ha
    rw [coeff_C_mul, ← div_eq_inv_mul]
    exact minpoly.mem_range_of_degree_eq_one κ _ (IsAlgClosed.degree_eq_one_of_irreducible κ
      (minpoly.irreducible (polynomial_rings_iff_lem_366.1 (c ⟨α, β, rfl⟩)).isIntegral))
  have a : Associated (MvPolynomial.map (algebraMap κ Ω) A) q := e ▸ associated_unit_mul_left _ _ ((inv_ne_zero hβ).isUnit.map C)
  exact ⟨A, (PolynomialRingsNs232.tot_deg_eq_lem_24 (.of_map (algebraMap κ Ω).injective (h.polynomial_rings_eq_lem_88 a.dvd).2) fun z =>
    a.ne_zero_iff.2 h.1 (by rw [z, map_zero])).1, a⟩
omit [IsAlgClosed κ] in
theorem prime_eq_zero_lem_12 (hq : Prime q) (h : PolynomialRingsNs232 q) (c : ¬ coeff_eq_lem_6 q ⊆ core_arithmetic_eq_lem_154 κ ∅) (e : eval y q = 0) (n : ¬ linear_recurrence_le_lem y ⊆ core_arithmetic_eq_lem_154 κ (coeff_eq_lem_6 q)) : PolynomialRingsNs1390 κ y :=
  fun A a z => c (computable_abs_exists_lem (abelian_heights_eq_lem_336 _ a).1.1 fun σ _ k => (_root_.map_dvd (witt_subspace_eq_lem_6 σ) (prime_exists_lem_40 hq h (abelian_heights_eq_lem_336 _ a).1 (polynomial_rings_eq_lem_2306 h.1 subset_rfl)
    (mvpoly_poly_eq_lem_856 _ A) e ((eval_map _ _ _).trans z) n)).trans ((mvpoly_poly_eq_lem_856 ∅ A).discr_finrank_dvd_lem σ k).dvd)
theorem deriv_sum_eq_lem_42 (h : PolynomialRingsNs1390 κ x) {p p' : MatrixLinearNs2040 Ω 2} (hp : Prime p) (hp' : Prime p') (e : eval x p = 0) (e' : eval x p' = 0) (hq : Prime q)
    (matrixMatrixDef_222 : PolynomialRingsNs232 q) (hu : coeff_eq_lem_6 q ⊆ core_arithmetic_eq_lem_154 κ {u}) (d : p ∣ up Ω f q) (d' : p' ∣ up Ω f q) : Associated p p' := by_contra fun n => by
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap κ Ω).injective
  obtain ⟨r, hr⟩ := (hp.irreducible.isRelPrime_iff_not_dvd.2 fun c => n (hp.associated_of_dvd hp' c)).mul_dvd d d'
  obtain ⟨c, hc⟩ := deriv_exists_of_mvpoly_poly_lem hq hq.squarefree dvd_rfl
  have j := h.matrix_linear_eq_lem_128 f
  rw [ArtinGaloisNs82.matrix_linear_eq_lem_128, RingHom.map_det] at j
  have g := Matrix.eq_zero_of_vecMul_eq_zero j (v := fun i => eval (f.matrix_linear_exists_lem_20 x) (pderiv i q)) (funext fun i => by
    have := congrArg (eval x) ((complexAnalyticDef_134 Ω f).deriv_sum_eq_lem_40 q i)
    rw [show (complexAnalyticDef_134 Ω f).pull = up Ω f from rfl, hr] at this
    simpa [e, e', polynomial_rings_eq_of_mvpoly_poly_lem_64, Matrix.vecMul, dotProduct, Derivation.leibniz] using this.symm)
  exact hc (prime_exists_lem_40 (s := coeff_eq_lem_6 q) hq matrixMatrixDef_222 (PolynomialRingsNs232.tot_deg_eq_lem_24 matrixMatrixDef_222.2.pderiv fun z => hc (z ▸ dvd_zero q)).1 (polynomial_rings_eq_lem_2306 matrixMatrixDef_222.1 subset_rfl)
    (fun σ k => (polynomial_rings_exists_lem_254 σ matrixMatrixDef_222.1 k).imp fun c h => ⟨h.1, by rw [← pderiv_map, h.2, pderiv_C_mul]⟩)
    (polynomial_rings_eq_of_mvpoly_poly_lem_64 f x q ▸ matrixLinearDef_10 d e) (congrFun g c) fun k => (h.matrix_linear_exists_lem_20 f).polynomial_rings_subset_lem_6 u (k.trans (abs_le_lem_2022 hu)))

theorem polynomial_rings_subset_lem_2 (d2 : 2 ≤ f.d) (h : PolynomialRingsNs1390 κ x) (m : IsSumExistsPred2 f b q) (e : eval x q = 0) : coeff_eq_lem_6 q ⊆ core_arithmetic_eq_lem_154 κ (linear_recurrence_le_lem x) := by
  obtain ⟨G, matrixLinearDef_936, g⟩ := polynomial_rings_ne_zero_lem_88 d2 b (h.smul (inv_ne_zero (h.matrix_linear_ne_zero_of_matrix_lem_2 0)))
  refine computable_abs_exists_lem matrixLinearDef_936 fun σ a k => g _ (coeff_eq_of_bij_lem a m) ?_
  rw [show (x 0)⁻¹ • x = σ ∘ ((x 0)⁻¹ • x) from funext fun i => (k _ ⟨i, 0, (div_eq_inv_mul _ _).symm⟩).symm, polynomial_rings_eq_lem_376,
    show eval ((x 0)⁻¹ • x) q = 0 from (matrix_linear_eq_lem_5798 m.2.1.2 _ _).trans (mul_eq_zero_of_right _ e), map_zero]
omit [CharZero κ] [IsAlgClosed Ω] in
theorem artin_galois_ne_lem_114 (h : PolynomialRingsNs1390 κ x) (matrixMatrixDef_222 : PolynomialRingsNs232 q) (e : eval x q = 0) : ¬ coeff_eq_lem_6 q ⊆ core_arithmetic_eq_lem_154 κ ∅ := fun c =>
  (const matrixMatrixDef_222 c).elim fun A a => h A a.1 ((eval_map _ _ _).symm.trans (matrixLinearDef_10 a.2.symm.dvd e))
theorem polynomial_rings_exists_lem_654 (d2 : 2 ≤ f.d) (h : AlgebraicIndependent κ x) (m : IsSumExistsPred2 f b q) (e : eval x q = 0) :
    ∃ u ∈ coeff_eq_lem_6 q, u ∉ core_arithmetic_eq_lem_154 κ ∅ ∧ coeff_eq_lem_6 q ⊆ core_arithmetic_eq_lem_154 κ {u} := by
  have n := artin_galois_ne_lem_114 (.polynomial_rings_ne_zero_lem_320 h) m.2.1 e
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := Set.not_subset.1 n
  refine ⟨u, u1, core_arithmetic_eq_lem_20322, fun d hd => by_contra fun c => ?_⟩
  obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := poly_eq_lem_2 m.1 m.2.1 fun k => polynomial_rings_eq_lem_1326 h (abs_le_lem_2022 (polynomial_rings_subset_lem_2 d2 (.polynomial_rings_ne_zero_lem_320 h) m e) k)
  have p := prime_eq_zero_lem_12 m.1 m.2.1 n core_arithmetic_le_lem_1694 y2
  have w := (polynomial_rings_subset_lem_2 d2 p m core_arithmetic_le_lem_1694).trans (abs_le_lem_2022 (matrix_linear_subset_lem_42 (p.matrix_linear_ne_zero_of_matrix_lem_2 0)))
  exact y2 fun a ha => abs_le_lem_2022 (Set.pair_subset (polynomial_rings_iff_lem_288 _ hd) (polynomial_rings_iff_lem_288 _ u1))
    (IsCoreArithmeticEqPred2 core_arithmetic_eq_lem_20322 c (Set.insert_subset (matrix_linear_subset_lem_42 (p.matrix_linear_ne_zero_of_matrix_lem_2 0) ha) (Set.pair_subset (w hd) (w u1))))
theorem core_arithmetic_prop_of_tendsto_lem_2 (coreArithmeticDef_926 : PrimeBijStruct) (hq : Prime q) (hq' : Prime q') (d : q ∣ up Ω f q') : coeff_eq_lem_6 q' ⊆ adjoin κ (coeff_eq_lem_6 q) := by
  rintro _ ⟨α, β, rfl⟩
  obtain ⟨p, p1, -, p2⟩ := (coreArithmeticDef_926.1 Ω 2 (complexAnalyticDef_134 Ω f)).1 q hq
  obtain ⟨c, hc⟩ := polynomial_rings_exists_lem (κ := adjoin κ (coeff_eq_lem_6 q)) (a := q'.coeff α / q'.coeff β) fun σ =>
    (coeff_mem_lem_224 (σ.restrictScalars κ).toAlgHom q' α β).symm.trans (mvpoly_poly_sum_exists_lem_34 ((p1.associated_of_dvd hq' ((p2 _).1 d)).symm.trans
      (p1.associated_of_dvd (prime_bij_eq_lem σ.bijective hq') ((p2 _).1 (((polynomial_rings_eq_lem_2306 hq.ne_zero subset_rfl).discr_finrank_dvd_lem _ fun c hc =>
        σ.commutes ⟨c, subset_adjoin _ _ hc⟩).symm.dvd.trans ((_root_.map_dvd _ d).trans (mvpoly_poly_prime_eq_lem_8 _ f q').dvd))))) α β)
  exact hc ▸ c.2

theorem polynomial_rings_exists_of_bij_lem (coreArithmeticDef_926 : PrimeBijStruct) (d2 : 2 ≤ f.d) (b : ℕ) (h : AlgebraicIndependent κ x) {φ : Ω →ₐ[κ] Ω} (hφ : φ ∘ x = f.matrix_linear_exists_lem_20 x)
    (bi : Function.Bijective φ) : ∃ l, 0 < l ∧ ∀ q, IsSumExistsPred2 f b q → eval x q = 0 → q ∣ up Ω (f.pow l) (witt_subspace_eq_lem_6 (φ ^ l) q) := by
  obtain ⟨G, matrixLinearDef_936, g⟩ := polynomial_rings_ne_zero_lem_88 d2 b (.polynomial_rings_ne_zero_lem_320 h)
  have ex : ∀ q, IsSumExistsPred2 f b q → eval x q = 0 → ∃ q', (IsSumExistsPred2 f b q' ∧ eval x q' = 0) ∧ q ∣ up Ω f (witt_subspace_eq_lem_6 φ q') := fun q m e => by
    obtain ⟨p, p1, core_arithmetic_ne_zero_lem_70, p2⟩ := (coreArithmeticDef_926.1 Ω 2 (complexAnalyticDef_134 Ω f)).1 q m.1
    have k : witt_subspace_eq_lem_6 φ (witt_subspace_eq_lem_6 (AlgEquiv.ofBijective φ bi).symm.toAlgHom p) = p :=
      MvPolynomial.ext _ _ fun α => by rw [coeff_map, coeff_map]; exact (AlgEquiv.ofBijective φ bi).apply_symm_apply _
    have d : q ∣ up Ω f p := (p2 p).2 dvd_rfl
    refine ⟨_, ⟨coeff_eq_of_bij_lem (AlgEquiv.ofBijective φ bi).symm.bijective ⟨p1, core_arithmetic_ne_zero_lem_70 m.2.1, fun i => (m.2.2 (1 + i)).imp fun r a =>
      ⟨a.1, a.2.1, (p2 _).1 (a.2.2.trans (by rw [ArtinGaloisNs82.abs_eq_lem_24, polynomial_rings_eq_lem_6264, ArtinGaloisNs82.matrix_linear_eq_lem_90]; exact dvd_rfl))⟩⟩, bi.1 ?_⟩, k.symm ▸ d⟩
    rw [← polynomial_rings_eq_lem_376, k, hφ, ← polynomial_rings_eq_of_mvpoly_poly_lem_64, matrixLinearDef_10 d e, map_zero]
  let S := {a : Associates (MatrixLinearNs2040 Ω 2) // ∃ q, (IsSumExistsPred2 f b q ∧ eval x q = 0) ∧ Associates.mk q = a}
  haveI : Finite S := (abs_dvd_of_prime_lem matrixLinearDef_936).subset (by rintro _ ⟨q, m, rfl⟩; exact Associates.mk_dvd_mk.2 (g q m.1 m.2))
  choose r r1 r2 using fun a : S => a.2
  have T : ∀ a : S, ∃ a' : S, r a ∣ up Ω f (witt_subspace_eq_lem_6 φ (r a')) := fun a => (ex _ (r1 a).1 (r1 a).2).elim fun q' k =>
    ⟨⟨_, q', k.1, rfl⟩, k.2.trans (_root_.map_dvd _ (_root_.map_dvd _ (Associates.mk_eq_mk_iff_associated.1 (r2 ⟨_, q', k.1, rfl⟩).symm).dvd))⟩
  choose T hT using T
  have inj : Function.Injective T := fun a a' e => by
    have m := coeff_eq_of_bij_lem bi (r1 (T a)).1
    obtain ⟨u, -, -, hu⟩ := polynomial_rings_exists_lem_654 d2 (h.map' bi.1) m (by rw [polynomial_rings_eq_lem_376, (r1 _).2, map_zero])
    exact Subtype.ext ((r2 a).symm.trans ((Associates.mk_eq_mk_iff_associated.2 (deriv_sum_eq_lem_42 (.polynomial_rings_ne_zero_lem_320 h) (r1 a).1.1 (r1 a').1.1
      (r1 a).2 (r1 a').2 m.1 m.2.1 hu (hT a) (e ▸ hT a'))).trans (r2 a')))
  obtain ⟨e, he⟩ : ∃ e : Equiv.Perm S, ∀ a, e a = T a := ⟨.ofBijective T (Finite.injective_iff_bijective.1 inj), fun _ => rfl⟩
  have it : ∀ n a, r a ∣ up Ω (f.pow n) (witt_subspace_eq_lem_6 (φ ^ n) (r ((e ^ n) a))) := fun n a => by
    induction n with
    | zero => rw [tensor_liouville_eq_lem_944, pow_zero, pow_zero]; exact (MvPolynomial.map_id _).symm.dvd
    | succ n ih =>
      rw [ArtinGaloisNs82.pow, polynomial_rings_eq_lem_6264, pow_succ, ← mvpoly_poly_coeff_eq_lem_162, ← mvpoly_poly_prime_eq_lem_8, pow_succ', Equiv.Perm.mul_apply, he]
      exact ih.trans (_root_.map_dvd _ (_root_.map_dvd _ (hT _)))
  refine ⟨orderOf e, orderOf_pos e, fun q m z => ?_⟩
  have a := Associates.mk_eq_mk_iff_associated.1 (r2 ⟨_, q, ⟨m, z⟩, rfl⟩)
  have := it (orderOf e) ⟨_, q, ⟨m, z⟩, rfl⟩
  rw [pow_orderOf_eq_one] at this
  exact a.symm.dvd.trans (this.trans (_root_.map_dvd _ (_root_.map_dvd _ a.dvd)))
omit [IsAlgClosed κ] [CharZero κ] [IsAlgClosed Ω] in
theorem prime_bij_exists_lem {φ : Ω →ₐ[κ] Ω} (bi : Function.Bijective φ) (l : ℕ) : Function.Bijective (φ ^ l : Ω →ₐ[κ] Ω) :=
  AlgHom.coe_pow φ l ▸ bi.iterate l

theorem pull (h : AlgebraicIndependent κ x) {φ : Ω →ₐ[κ] Ω} (hφ : φ ∘ x = f.matrix_linear_exists_lem_20 x) (bi : Function.Bijective φ) (hq : Prime q)
    (matrixMatrixDef_222 : PolynomialRingsNs232 q) (e : eval x q = 0) (hu : coeff_eq_lem_6 q ⊆ core_arithmetic_eq_lem_154 κ {u}) (al : coeff_eq_lem_6 q ⊆ core_arithmetic_eq_lem_154 κ (Set.range x)) (d : q ∣ up Ω f (witt_subspace_eq_lem_6 φ q))
    (hy : f.matrix_linear_exists_lem_20 y = f.matrix_linear_exists_lem_20 x) : ∃ σ : Ω ≃ₐ[κ] Ω, σ ∘ x = y ∧ ∀ c ∈ coeff_eq_lem_6 q, σ (φ c) = φ c := by
  obtain ⟨Φ, rfl⟩ : ∃ Φ : Ω ≃ₐ[κ] Ω, φ = Φ.toAlgHom := ⟨.ofBijective φ bi, rfl⟩
  obtain ⟨τ, hτ⟩ := ArtinGaloisNs3042.D.polynomial_rings_eq_lem_90 (k := κ) (y := x) (y' := y) (((RingHom.injective_iff_ker_eq_bot _).1 h).trans
    (eq_bot_iff.2 fun P hP => by_contra fun n => by
      obtain ⟨p, p1, p2⟩ := f.matrix_linear_eq_lem_13818 P
      refine Ideal.comap_ne_bot_of_root_mem n hP p1.ne_zero p2 (eq_bot_iff.2 fun A a => ?_)
      exact (map_eq_zero_iff _ (h.map' bi.1)).1 (by rw [hφ, ← hy, ← f.matrix_linear_eq_lem_7390]; exact a)).symm)
  haveI := (coeff_mem_lem_38 q).to_subtype
  obtain ⟨σ, hσ⟩ := polynomial_rings_exists_lem_500 (H := {σ : Ω ≃ₐ[κ] Ω // σ ∘ x = x}) (fun σ (c : coeff_eq_lem_6 q) => σ.1 c)
    ((Set.Finite.pi' fun c : coeff_eq_lem_6 q => Polynomial.rootSet_finite (minpoly (adjoin κ (Set.range x)) c.1) Ω).subset (by
      rintro _ ⟨σ, rfl⟩ c
      refine (Polynomial.mem_rootSet_of_ne (minpoly.ne_zero (matrix_linear_iff_lem_780.1 (al c.2)).isIntegral)).2 ?_
      exact (Polynomial.aeval_algHom_apply (⟨σ.1.toAlgHom.toRingHom, fun a => (adjoin_le_iff (T := fixedField (MulAction.stabilizer _ x))).2
        (by rintro _ ⟨i, rfl⟩ g; exact congrFun g.2 i) a.2 ⟨σ.1, σ.2⟩⟩ : Ω →ₐ[adjoin κ (Set.range x)] Ω) c.1 _).trans
        (by rw [minpoly.aeval, map_zero])))
    (fun σ => ⟨Φ⁻¹ * (τ * (σ.1 * Φ)), funext fun i => Φ.symm_apply_eq.2 (by
      have := core_arithmetic_eq_lem_4674 (τ * σ.1).toAlgHom f x
      rw [show (τ * σ.1).toAlgHom ∘ x = y from (congrArg (τ ∘ ·) σ.2).trans hτ, hy, ← hφ] at this
      exact congrFun this i)⟩) (fun a b k => funext fun ⟨_, α, β, rfl⟩ => by
      have linear_recurrence_eq_lem_486 : ∀ c ∈ coeff_eq_lem_6 (witt_subspace_eq_lem_6 Φ.toAlgHom q), (a.1⁻¹ * b.1).toAlgHom c = c := by
        rintro _ ⟨α, β, rfl⟩
        rw [coeff_mem_lem_224]
        exact a.1.symm_apply_eq.2 (τ.injective (Φ⁻¹.injective (congrFun k ⟨_, α, β, rfl⟩))).symm
      have linear_recurrence_eq_lem_500 : (a.1⁻¹ * b.1).toAlgHom ∘ x = x := funext fun i => a.1.symm_apply_eq.2 ((congrFun b.2 i).trans (congrFun a.2 i).symm)
      have p := prime_bij_eq_lem bi hq
      have := mvpoly_poly_sum_exists_lem_34 (deriv_sum_eq_lem_42 (u := Φ u) (.polynomial_rings_ne_zero_lem_320 h) hq (prime_bij_eq_lem (σ := (a.1⁻¹ * b.1).toAlgHom) (a.1⁻¹ * b.1).bijective hq) e
        (by have := polynomial_rings_eq_lem_376 (a.1⁻¹ * b.1).toAlgHom x q; rwa [linear_recurrence_eq_lem_500, e, map_zero] at this) p (abelian_heights_eq_lem_336 _ matrixMatrixDef_222).1
        (polynomial_rings_subset_lem_46 Φ.toAlgHom hu) d
        ((_root_.map_dvd _ d).trans (((polynomial_rings_eq_lem_2306 p.ne_zero subset_rfl).up f).discr_finrank_dvd_lem _ linear_recurrence_eq_lem_486).dvd)) α β
      rw [coeff_mem_lem_224] at this
      exact (a.1.symm_apply_eq.1 this).symm) ⟨1, rfl⟩
  exact ⟨τ * σ.1, (congrArg (τ ∘ ·) σ.2).trans hτ, fun c hc => Φ.symm_apply_eq.1 (congrFun hσ ⟨c, hc⟩)⟩

omit [CharZero κ] in
theorem bij_eq_lem_26 {φ : Ω →ₐ[κ] Ω} (h : ArtinGaloisNs2840.Lift f.F x φ) : Function.Bijective φ := ⟨φ.injective, fun a => by
  haveI : IsAlgClosed φ.fieldRange := .of_ringEquiv Ω _ (AlgEquiv.ofInjectiveField φ).toRingEquiv
  have k : a ∈ core_arithmetic_eq_lem_154 κ φ.fieldRange := abs_le_lem_2022 (by
    rintro _ ⟨i, rfl⟩
    obtain ⟨p, p1, p2⟩ := f.matrix_linear_eq_lem_13818 (X i)
    refine matrix_linear_iff_lem_780.2 (IsIntegral.isAlgebraic ⟨p.map (aeval fun j => (⟨φ (x j), subset_adjoin _ _ ⟨_, rfl⟩⟩ :
      adjoin κ (φ.fieldRange : Set Ω))).toRingHom, p1.map _, ?_⟩)
    have := congrArg (aeval x).toRingHom p2
    rw [Polynomial.hom_eval₂, map_zero] at this
    rw [Polynomial.eval₂_map, ← this]
    congr 1
    · refine ringHom_ext (fun c => ?_) fun j => ?_
      · exact (congrArg (algebraMap (adjoin κ (φ.fieldRange : Set Ω)) Ω) (aeval_C _ c)).trans (((aeval x).comp f.pull).commutes c).symm
      · exact (congrArg (algebraMap (adjoin κ (φ.fieldRange : Set Ω)) Ω) (aeval_X _ j)).trans ((h.app j).trans (congrArg (aeval x) (bind₁_X_right _ j)).symm)
    · exact (aeval_X _ _).symm) (matrix_linear_iff_lem_780.2 (h.alg a))
  rw [matrix_linear_iff_lem_780, adjoin_self] at k
  obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one _ _
    (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible k.isIntegral))
  exact c.2⟩

theorem polynomial_rings_eq_lem_3144 : IsArtinGaloisEqPred338 := fun coreArithmeticDef_926 _ _ _ _ _ _ _ _ _ _ d b _ h => ⟨fun _ m e => ⟨fun _ c => matrix_linear_iff_lem_780.1 (polynomial_rings_subset_lem_2 d (.polynomial_rings_ne_zero_lem_320 h) m e c),
  matrix_linear_ne_zero_lem_240.2 ((polynomial_rings_exists_lem_654 d h m e).imp fun _ k => ⟨subset_adjoin _ _ k.1, mt polynomial_rings_iff_lem_366.2 k.2.1, k.2.2⟩)⟩,
  fun _ a bi => (polynomial_rings_exists_of_bij_lem coreArithmeticDef_926 d b h (funext a) bi).imp fun l k => ⟨k.1, fun q m e => ⟨k.2 q m e, fun _ ⟨α, β, c⟩ =>
    core_arithmetic_prop_of_tendsto_lem_2 coreArithmeticDef_926 m.1 (prime_bij_eq_lem (prime_bij_exists_lem bi l) m.1) (k.2 q m e) ⟨α, β, c ▸ (coeff_mem_lem_224 _ q α β).symm⟩⟩⟩⟩
theorem polynomial_rings_eq_lem_1482 : IsMatrixLePred6 := fun _ _ _ _ _ _ _ _ _ _ _ _ _ h hq matrixMatrixDef_222 e t d _ hy => (matrix_linear_ne_zero_lem_240.1 t).elim fun _ k =>
  pull h.ind (funext h.app) (bij_eq_lem_26 h) hq matrixMatrixDef_222 e k.2.2 (fun c _ => matrix_linear_iff_lem_780.2 (h.alg c)) d hy

end
end ArtinGaloisNs2890.W
