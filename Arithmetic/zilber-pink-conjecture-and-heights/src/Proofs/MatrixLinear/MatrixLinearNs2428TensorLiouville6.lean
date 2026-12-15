import Proofs.CoreArithmetic.PolynomialRingsNs642MatrixEq772Part3
import Proofs.CoreArithmetic.CoreArithmeticNs1418CoreArithmeticEqPart2
import Proofs.PolynomialRings.FClosureMvpolyPolyEq

set_option autoImplicit false
noncomputable section
namespace CoreArithmeticNs1418.U.MatrixLinearNs2428
open MatrixLinearNs2372 MvPolynomial

variable {κ : Type} {K : Subfield ℂ}

theorem tensorLiouvilleDef_6 {F : Type} [Field F] [Algebra F ℂ] {P : MvPolynomial κ F} {n : ℕ} (h : P.IsHomogeneous n) (s : ℂ)
    (x : κ → ℂ) : aeval (s • x) P = s ^ n * aeval x P := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← h.degree_eq_sum_deg_support hm]
  ring

theorem hom (P : MvPolynomial κ K) (c : κ) : ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous P.totalDegree ∧
    (∀ m, Q.coeff m ∈ K) ∧ ∀ x : κ → ℂ, x c ≠ 0 → (eval x Q = 0 ↔ aeval (fun i => x i / x c) P = 0) := by
  refine ⟨map K.subtype (∑ k ∈ Finset.range (P.totalDegree + 1), X c ^ (P.totalDegree - k) * homogeneousComponent k P),
    (IsHomogeneous.sum _ _ _ fun k hk => ?_).map _, fun m => by rw [coeff_map]; exact Subtype.prop _, fun x hx => ?_⟩
  · convert (isHomogeneous_X_pow c _).mul (homogeneousComponent_isHomogeneous k P)
    exact (Nat.sub_add_cancel (Finset.mem_range_succ_iff.1 hk)).symm
  · rw [← mul_eq_zero_iff_left (b := aeval _ P) (pow_ne_zero P.totalDegree hx)]
    refine Eq.congr_left ?_
    nth_rw 5 [← sum_homogeneousComponent P]
    rw [eval_map, show eval₂ K.subtype x = aeval x from rfl, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [map_mul, map_pow, aeval_X, ← pow_sub_mul_pow _ (Finset.mem_range_succ_iff.1 hk), mul_assoc,
      ← tensorLiouvilleDef_6 (homogeneousComponent_isHomogeneous k P)]
    congr 3
    exact funext fun i => (mul_div_cancel₀ _ hx).symm

theorem lift {P : MvPolynomial κ ℂ} (h : ∀ m, P.coeff m ∈ K) :
    ∃ Q : MvPolynomial κ K, Q.totalDegree = P.totalDegree ∧ ∀ x, aeval x Q = eval x P := by
  obtain ⟨Q, rfl⟩ : P ∈ Set.range (map K.subtype) := mem_range_map_iff_coeffs_subset.2 fun z hz =>
    let ⟨m, _, e⟩ := mem_coeffs_iff.1 hz; ⟨⟨_, h m⟩, e.symm⟩
  exact ⟨Q, by rw [totalDegree, totalDegree, support_map_of_injective _ K.subtype.injective],
    fun x => (eval_map _ _ _).symm⟩

theorem submodule_iff_lem_6 {S : Set ℂ} {x : κ → ℂ} (hx : ∀ i, x i ∈ S) {P : MvPolynomial κ K} {e : ℕ} (h : P.totalDegree ≤ e) :
    aeval x P ∈ Submodule.span K (insert 1 S) ^ e := by
  rw [aeval_def, eval₂_eq]
  refine sum_mem fun m hm => ?_
  rw [← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (SetLike.le_def.1 (pow_le_pow_right' (Submodule.one_le.2
    (Submodule.subset_span (Set.mem_insert _ _))) ((le_totalDegree hm).trans h)) ?_)
  rw [Finsupp.sum]
  induction m.support using Finset.cons_induction with
  | empty => exact Submodule.one_le.1 (pow_zero _).ge
  | cons i s hi ih =>
    rw [Finset.prod_cons, Finset.sum_cons, pow_add]
    exact Submodule.mul_mem_mul
      (Submodule.pow_mem_pow _ (Submodule.subset_span (Set.mem_insert_of_mem _ (hx i))) _) ih

theorem ev {v : ℕ} (P : MvPolynomial (Fin (v + 1)) K) (y : Fin v → ℂ) (z : ℂ) :
    (finSuccEquiv K v P).eval₂ (aeval y : _ →ₐ[K] ℂ) z = aeval (Fin.cons z y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [finSuccEquiv_apply]
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    cases i using Fin.cases <;> simp [finSuccEquiv_X_zero, finSuccEquiv_X_succ]

theorem deg_ne_lem {v : ℕ} (P : MvPolynomial (Fin (v + 1)) K) (k : ℕ) :
    ((finSuccEquiv K v P).coeff k).totalDegree ≤ P.totalDegree := by
  by_cases h : (finSuccEquiv K v P).coeff k = 0
  exacts [by simp [h], le_of_add_le_left (totalDegree_coeff_finSuccEquiv_add_le P k h)]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1040 {v n : ℕ} {P : MvPolynomial (Fin (v + 1)) ℂ} (h0 : P ≠ 0) (h : P.IsHomogeneous n)
    (hK : ∀ m, P.coeff m ∈ K) : ∃ Q : MvPolynomial (Fin v) K, Q ≠ 0 ∧ Q.totalDegree ≤ n ∧
      ∀ y, aeval y Q = eval (Fin.cons 1 y) P := by
  obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := lift hK
  have e : ∀ y, aeval y ((finSuccEquiv K v Q).eval 1) = eval (Fin.cons 1 y) P := fun y => by
    rw [← core_arithmetic_exists_lem_182, ← ev, Polynomial.eval₂_at_one]; rfl
  refine ⟨_, fun z => h0 ((mul_eq_zero.1 (MvPolynomial.funext fun x => ?_)).resolve_left (X_ne_zero 0)), ?_, e⟩
  · rw [map_mul, eval_X, map_zero, mul_eq_zero, or_iff_not_imp_left]
    intro hx
    have := tensorLiouvilleDef_6 h (x 0) (Fin.cons 1 fun i => x i.succ / x 0)
    rw [aeval_eq_eval, aeval_eq_eval, ← e, z, map_zero, mul_zero] at this
    convert this using 3
    funext i
    cases i using Fin.cases <;> simp [mul_div_cancel₀ _ hx]
  · rw [Polynomial.eval_eq_sum_range]
    exact totalDegree_finsetSum_le fun k _ => by
      rw [one_pow, mul_one]; exact (deg_ne_lem Q k).trans (witt_subspace_eq_lem_336.trans_le h.totalDegree_le)

theorem convexMeasureDef_16 (x : SchemesCurvesNs450) (val_mem_lem_44 : PolynomialRingsNs1328) (mvpolyPolyDef_720 : IsMatrixNormExistsPred10) (schemes_curves_mem_lem_344 : IsAbsEqZeroPred34) (nm : IsMatrixLinearIffPred134) : IsMatrixLinearEqPred290 := by
  classical
  rintro matrixLinearDef_1292 int - g M M' e R V V' l l' d hR mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 hV hV' rfl artin_galois_eq_lem_6832 hD ⟨Θ, ⟨⟨D, polynomial_rings_exists_lem_690, hΘ⟩, -⟩, ⟨τ₁, t1, t2⟩, hP⟩
  obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := int g M M' l'.1.1 (dvd_trans (by norm_num) l.1.2.1) d
  choose ι hι using core_arithmetic_le_lem_4728
  obtain ⟨a1, -, -, a2, -⟩ := x.val_fld_3636 g M _ l.1
  have sV : V' ⊆ absDef_314 g := let ⟨_, _, e⟩ := hV'.1; e ▸ fun _ h => h.1
  have par : ∀ W ⊆ V', ∀ τ ∈ abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) W, ∃ τ' ∈ W, ConvexMeasureNs1122 (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ') (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) := by
    rintro W hW _ ⟨γ, hγ, τ, hτ, rfl⟩
    exact ⟨τ, hτ, (a1 γ).1 hγ τ (sV (hW hτ))⟩
  have sub : V' ⊆ abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) V' := fun τ h => ⟨1, one_mem _, τ, h, by
    rw [(x.val_fld_4024 g).1, show combinatoricsGraphDef_32 (1 : IsMultiplicativeSpectrumPoint g).1 = 1 by simp [combinatoricsGraphDef_32], ((x.val_fld_4024 g).2.2.1 τ).1]⟩
  obtain ⟨c0, c1⟩ := Function.ne_iff.1 (a2 τ₁ (sV t1))
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ : ∃ v, v = matrixLinearDef_510 M (abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) V') := ⟨_, rfl⟩
  have m := x.val_fld_3482 g M _ l.1
  have linear_recurrence_eq_lem_486 := x.val_fld_2068 _ _ (((F.artin_galois_eq_lem_3040 _ _ _ _ _ m).2 c0).1 _ hV ⟨τ₁, sub t1, c1⟩).1
  rw [← (x.val_fld_4112 _ _ _ _ _ m).2 _ c0 hV ⟨τ₁, sub t1, c1⟩] at linear_recurrence_eq_lem_486
  obtain ⟨j, hj⟩ := (linear_recurrence_eq_lem_486.1 v).1 core_arithmetic_eq_lem_15176.le
  have artinGaloisDef_324 : ∀ N, Fintype.card (MatrixLinearNs1568 g N) = N ^ (2 * g) := fun N => by simp [two_mul]
  have core_arithmetic_le_lem_4402 : Fintype.card (MatrixLinearNs1568 g M) ≤ R := (artinGaloisDef_324 M).trans_le ((Nat.pow_le_pow_left (Nat.le_of_dvd l'.1.1 d) _).trans polynomial_rings_eq_lem_4406)
  have val_fld_2500 : v ≤ R := (core_arithmetic_eq_lem_15176.trans_le linear_recurrence_eq_lem_486.2.1).trans core_arithmetic_le_lem_4402
  rw [← core_arithmetic_eq_lem_15176] at hD
  choose e' P p1 p2 core_arithmetic_ne_zero_lem_70 matrix_linear_le_lem_512 using fun c => hD (Fin.cons c0 (Fin.cons c j))
  obtain ⟨K, hK, K1, K2, PolynomialRingsNs1298⟩ : ∃ K : Subfield ℂ, (K : Set ℂ).Countable ∧ hasDerivDef_8 M' ∈ K ∧ (∀ m, Θ.coeff m ∈ K) ∧
      ∀ c m, (P c).coeff m ∈ K :=
    ⟨.closure (insert (hasDerivDef_8 M') (Set.range Θ.coeff ∪ ⋃ c, Set.range (P c).coeff)),
      Cardinal.le_aleph0_iff_set_countable.1 ((Subfield.cardinalMk_closure_le_max _).trans (max_le
        (Cardinal.le_aleph0_iff_set_countable.2 (((Set.countable_range _).union
          (Set.countable_iUnion fun _ => Set.countable_range _)).insert _)) le_rfl)),
      Subfield.subset_closure (.inl rfl), fun m => Subfield.subset_closure (.inr (.inl ⟨m, rfl⟩)),
      fun c m => Subfield.subset_closure (.inr (.inr (Set.mem_iUnion.2 ⟨c, m, rfl⟩)))⟩
  obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := (x.val_fld_3504 _ _ _ _ _ (x.val_fld_3482 g M' _ l'.1)).1 V' K hV' hK
  have q0 : matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M q c0 ≠ 0 := fun h => c1 (by
    simpa [hι] using (core_arithmetic_exists_lem_182 t1).2 _ ⟨1, map K.subtype (X (ι c0)), (isHomogeneous_X _ _).map _,
      fun m => by rw [coeff_map]; exact Subtype.prop _, rfl⟩ (by simpa [hι] using h))
  have gen : ∀ Q : MvPolynomial (MatrixLinearNs1568 g M') K, aeval (artin_galois_eq_lem_56 M' (ι c0) q) Q = 0 →
      ∀ τ ∈ V', matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c0 ≠ 0 → aeval (artin_galois_eq_lem_56 M' (ι c0) τ) Q = 0 := fun Q h τ hτ h0 =>
    let ⟨Q', h1, h2, h3⟩ := hom Q (ι c0)
    (h3 _ (hι c0 τ ▸ h0)).1 ((core_arithmetic_exists_lem_182 hτ).2 _ ⟨_, Q', h1, h2, rfl⟩ ((h3 _ (hι c0 q ▸ q0)).2 h))
  have rr : ∀ τ, artin_galois_eq_lem_56 M' (ι c0) τ ∘ ι ∘ j = artin_galois_eq_lem_56 M c0 τ ∘ j := fun τ => funext fun i => by simp [artin_galois_eq_lem_56, hι]
  have matrixLinearDef_666 : ∀ N (c : MatrixLinearNs1568 g N) τ, artin_galois_eq_lem_56 N c τ = (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 N τ c)⁻¹ • matrix_linear_eq_zero_of_mvpoly_poly_lem_124 N τ := fun _ _ _ =>
    funext fun _ => div_eq_inv_mul _ _
  have ind : ∀ Q : MvPolynomial (Fin v) K, aeval (artin_galois_eq_lem_56 M c0 q ∘ j) Q = 0 → Q = 0 := fun Q h =>
    map_injective _ K.subtype.injective ((hj _ (by
      rintro _ ⟨τ, ⟨h1, h2⟩, rfl⟩
      obtain ⟨τ', h3, s, s0, h4⟩ := par _ le_rfl τ h1
      have := gen (rename (ι ∘ j) Q) (by rwa [aeval_rename, rr]) τ' h3 fun z => h2 (by simp [h4, z])
      rw [aeval_rename, rr] at this
      rw [aeval_rename, show F.linear_recurrence_le_lem (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M) c0 τ = artin_galois_eq_lem_56 M c0 τ' from funext fun c => by
        simp [F.linear_recurrence_le_lem, artin_galois_eq_lem_56, h4, mul_div_mul_left _ _ s0]]
      exact (eval_map _ _ _).trans this)).trans (map_zero _).symm)
  have g1 := ((matrixLinearDef_1292 K _ 1 v e).2 ((matrixLinearDef_1292 K ∅ 1 v e).1 (Finset.univ.image (artin_galois_eq_lem_56 M c0 q ∘ j))
    (Finset.card_image_le.trans (by simp)))).2.1 (Finset.univ.image (artin_galois_eq_lem_56 M c0 q)) (by
      simp only [Finset.forall_mem_image]
      intro c _
      obtain ⟨n, n1, polynomial_rings_not_lem_24⟩ := (core_arithmetic_ne_zero_lem_70 c).1
      obtain ⟨Q, h1, h2, h3⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_1040 (p2 c) polynomial_rings_not_lem_24 (PolynomialRingsNs1298 c)
      replace h2 := h2.trans (n1.trans (Nat.cast_le.1 (p1 c)))
      refine ⟨(finSuccEquiv K v Q).map (aeval (artin_galois_eq_lem_56 M c0 q ∘ j) : _ →ₐ[K] ℂ), (Polynomial.map_ne_zero_iff
        ((injective_iff_map_eq_zero _).2 ind)).2 (by simpa using h1), Polynomial.natDegree_map_le.trans
        ((natDegree_finSuccEquiv Q).trans_le ((degreeOf_le_totalDegree _ _).trans h2)), ?_, fun k => ?_⟩
      · have := tensorLiouvilleDef_6 polynomial_rings_not_lem_24 (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M q c0)⁻¹ (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M q ∘ Fin.cons c0 (Fin.cons c j))
        rw [aeval_eq_eval, aeval_eq_eval, matrix_linear_le_lem_512 c q (sub witt_subspace_eq_lem_336), mul_zero] at this
        rw [Polynomial.eval_map, ev, h3, ← this]
        congr 2
        funext i
        refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;> simp [matrixLinearDef_666, q0]
      · rw [Polynomial.coeff_map]
        exact submodule_iff_lem_6 (by simp) ((deg_ne_lem Q k).trans h2))
  have g2 := ((matrixLinearDef_1292 K _ _ v 3).2 g1).2.2.1 (Finset.univ.image (artin_galois_eq_lem_56 M' (ι c0) q)) (by
    simp only [Finset.forall_mem_image]
    intro c _
    obtain ⟨k, a, b, h⟩ := core_arithmetic_le_lem_2850 c
    have : artin_galois_eq_lem_56 M' (ι c0) q c ^ 4 = ∑ m, (⟨_, K1⟩ ^ k m / 2 ^ g : K) •
        (artin_galois_eq_lem_56 M c0 q (b m) ^ 3 * artin_galois_eq_lem_56 M' (ι c0) q (a m)) := by
      rw [artin_galois_eq_lem_56, div_pow, eq_div_of_mul_eq (pow_ne_zero g two_ne_zero) ((mul_comm _ _).trans (h q (sV witt_subspace_eq_lem_336))),
        Finset.sum_div, Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Algebra.smul_def, map_div₀, map_pow, map_pow, map_ofNat, artin_galois_eq_lem_56, artin_galois_eq_lem_56, hι c0]
      change _ = hasDerivDef_8 M' ^ _ / _ * _
      ring
    rw [this]
    exact sum_mem fun m _ => Submodule.smul_mem _ _ (Submodule.mul_mem_mul (Submodule.pow_mem_pow _
      (Submodule.subset_span (by simp)) _) (Submodule.subset_span (by simp))))
  obtain ⟨T, T1, MatrixLinearNs352⟩ := lift K2
  have PolynomialRingsNs1402 : ∀ τ, aeval (artin_galois_eq_lem_56 M' (ι c0) τ) T = (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c0)⁻¹ ^ D * eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M' τ) Θ := fun τ => by
    rw [MatrixLinearNs352, matrixLinearDef_666, ← hι]; exact tensorLiouvilleDef_6 hΘ _ _
  obtain ⟨Q, CoreArithmeticNs3418, CoreArithmeticNs1878, IsValProdExistsPred⟩ := ((matrixLinearDef_1292 K _ _ v R).2 g2).2.2.2
    (Fin.cons (aeval (artin_galois_eq_lem_56 M' (ι c0) q) T) (artin_galois_eq_lem_56 M c0 q ∘ j)) fun i => by
      refine Fin.cases ?_ (fun i => ?_) i
      · exact submodule_iff_lem_6 (by simp) (T1.trans_le (hΘ.totalDegree_le.trans polynomial_rings_exists_lem_690))
      · rw [Fin.cons_succ, ← aeval_X (R := K) (artin_galois_eq_lem_56 M c0 q ∘ j) i]
        exact submodule_iff_lem_6 (by simp) ((totalDegree_X _).trans_le (le_trans (by norm_num) hR))
  obtain ⟨G, CoreArithmeticNs3954, G2⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd (finSuccEquiv K v Q)
    (by simpa using CoreArithmeticNs3418) 0
  rw [map_zero, sub_zero] at CoreArithmeticNs3954 G2
  have ArtinGaloisNs2546 := (deg_ne_lem Q (0 + (finSuccEquiv K v Q).rootMultiplicity 0)).trans CoreArithmeticNs1878
  nth_rw 1 [CoreArithmeticNs3954] at ArtinGaloisNs2546
  rw [Polynomial.coeff_X_pow_mul] at ArtinGaloisNs2546
  rw [← ev, CoreArithmeticNs3954, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at IsValProdExistsPred
  have ArtinGaloisNs678 : ∀ τ, aeval (artin_galois_eq_lem_56 M' (ι c0) τ) (G.eval₂ (rename (ι ∘ j) : _ →ₐ[K] _) T) =
      G.eval₂ (aeval (artin_galois_eq_lem_56 M c0 τ ∘ j) : _ →ₐ[K] ℂ) (aeval (artin_galois_eq_lem_56 M' (ι c0) τ) T) := fun τ =>
    (Polynomial.hom_eval₂ G _ (aeval (artin_galois_eq_lem_56 M' (ι c0) τ) : _ →ₐ[K] ℂ).toRingHom T).trans
      (congrArg (G.eval₂ · _) (RingHom.ext fun p => (aeval_rename _ _ p).trans (by rw [rr]; rfl)))
  have CoreArithmeticNs2394 := gen _ ((ArtinGaloisNs678 q).trans ((mul_eq_zero.1 IsValProdExistsPred).resolve_left (pow_ne_zero _ fun h => mul_ne_zero
    (pow_ne_zero D (inv_ne_zero c1)) t2 ((PolynomialRingsNs1402 τ₁).symm.trans (gen T h τ₁ t1 c1)))))
  obtain ⟨H, H1, -, H2⟩ := hom (rename j (G.coeff 0)) c0
  replace H1 := H1.mul (isHomogeneous_X ℂ c0)
  refine ⟨_, ⟨⟨_, (Nat.succ_le_succ ((totalDegree_rename_le _ _).trans ArtinGaloisNs2546)).trans (matrix_linear_prop_of_surj_lem_4 hR ?_), H1⟩,
    fun _ => trivial⟩, ⟨q, sub witt_subspace_eq_lem_336, ?_⟩, fun W hW abelianHeightsDef_260 complexAnalyticDef_38 τ hτ => ?_⟩
  · have : (Finset.univ.image (artin_galois_eq_lem_56 M c0 q)).card ≤ R := Finset.card_image_le.trans core_arithmetic_le_lem_4402
    have : (Finset.univ.image (artin_galois_eq_lem_56 M' (ι c0) q)).card ≤ R := Finset.card_image_le.trans ((artinGaloisDef_324 M').trans_le polynomial_rings_eq_lem_4406)
    have := le_refl R
    rw [Nat.succ_eq_add_one]
    repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | exact CoreArithmeticNs1418.CoreArithmeticNs580.log_sqrt_eq_lem (by with_reducible assumption) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14
  · rw [map_mul, eval_X]
    exact mul_ne_zero (fun h => G2 (Polynomial.X_dvd_iff.2 (ind _ ((aeval_rename _ _ _).symm.trans
      ((H2 _ q0).1 h))))) q0
  obtain ⟨W', u1, core_arithmetic_eq_lem_20322, rfl, -, wittMvpolyPolyDef_84⟩ := PolynomialRingsNs642.core_arithmetic_exists_lem_1226 x val_mem_lem_44 mvpolyPolyDef_720 schemes_curves_mem_lem_344 nm int l l' d hW (.inl hV'.1) abelianHeightsDef_260
  obtain ⟨τ', h3, s, -, h4⟩ := par _ core_arithmetic_eq_lem_20322 τ hτ
  refine (h4 ▸ tensorLiouvilleDef_6 H1 s (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ')).trans (mul_eq_zero_of_right _ ?_)
  rw [map_mul, aeval_X, mul_eq_zero, or_iff_not_imp_right]
  refine fun h0 => (H2 _ h0).2 ((aeval_rename _ _ _).trans ?_)
  have := CoreArithmeticNs2394 τ' (core_arithmetic_eq_lem_20322 h3) h0
  rwa [ArtinGaloisNs678, PolynomialRingsNs1402, hP W' u1 core_arithmetic_eq_lem_20322 (wittMvpolyPolyDef_84.trans_lt (complexAnalyticDef_38.trans_eq artin_galois_eq_lem_6832.symm)) τ' h3, mul_zero, Polynomial.eval₂_at_zero] at this

end CoreArithmeticNs1418.U.MatrixLinearNs2428
