import Proofs.PolynomialRings.TSubmodule184

set_option autoImplicit false
noncomputable section
namespace MixedShimura.M
open MvPolynomial MixedShimura.T
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open MatrixLinearNs2372.F (Closed2 IsMvpolyPolyCoeffExistsPred32 ArtinGaloisNs80)
open OptimalSubvarieties (Over artin_galois_eq_zero_of_mvpoly_poly_lem_26 schemes_curves_iff_lem mvpoly_poly_mem_lem_214 artin_galois_prop_of_mvpoly_poly_lem_398 matrix_linear_eq_lem_13820 artinGaloisDef_56 polynomialRingsDef_528)
open OptimalSubvarieties.C (polynomial_rings_prop_of_mvpoly_poly_lem_910 mvpolyPolyDef_182 supp_iff_lem_56 polynomial_rings_le_lem_372 polynomial_rings_iff_lem_504)
variable {A κ κ' ι ι' : Type} {X W : Set A} {K : Subfield ℂ} {φ : A → κ → ℂ} {ψ : A → ι → ℂ}

theorem mvpoly_poly_mem_lem_44 {𝓕 : Set (A → ℂ)} : Closed2 X 𝓕 W ↔ W ⊆ X ∧ ∀ p ∈ X, (∀ f ∈ 𝓕, (∀ q ∈ W, f q = 0) → f p = 0) → p ∈ W :=
  ⟨fun ⟨_, s, e⟩ => ⟨fun _ h => (e.le h).1, fun _ m h => e.ge ⟨m, fun f a => h f (s a) fun _ w => (e.le w).2 f a⟩⟩,
    fun ⟨s, h⟩ => ⟨{f ∈ 𝓕 | ∀ q ∈ W, f q = 0}, fun _ h => h.1, subset_antisymm (fun q m => ⟨s m, fun _ a => a.2 q m⟩)
      fun p m => h p m.1 fun f a b => m.2 f ⟨a, b⟩⟩⟩
theorem mvpoly_poly_coeff_mem_lem_88 {τ : Type} {s : Finset τ} {f : τ → MvPolynomial κ ℂ} (h : ∀ i ∈ s, Over K (f i)) : Over K (∑ i ∈ s, f i) :=
  fun m => by rw [coeff_sum]; exact sum_mem fun i a => h i a m
theorem mvpoly_poly_prod_iff_lem {τ : Type} {s : Finset τ} {f : τ → MvPolynomial κ ℂ} (h : ∀ i ∈ s, Over K (f i)) : Over K (∏ i ∈ s, f i) :=
  Finset.prod_induction f (Over K) (fun _ _ => OptimalSubvarieties.Over.mul) (schemes_curves_iff_lem.2 ⟨1, map_one _⟩) h
theorem polynomial_rings_prop_of_diff_lem {P : MvPolynomial κ ℂ} {n : ℕ} (h : P.IsHomogeneous n) {x y : κ → ℂ} : ConvexMeasureNs1122 x y → (eval y P = 0 ↔ eval x P = 0) := by
  rintro ⟨s, s0, rfl⟩
  rw [artin_galois_eq_zero_of_mvpoly_poly_lem_26 h, mul_eq_zero_iff_left (pow_ne_zero _ s0)]
theorem witt_subspace_eq_lem_2502 {P : MvPolynomial κ ℂ} {n : ℕ} (h : P.IsHomogeneous n) (u : κ → ℂ) (v : ι → ℂ) (j) :
    eval (submoduleDef_184 u v) (rename (·, j) P) = v j ^ n * eval u P := by
  rw [eval_rename, show (submoduleDef_184 u v ∘ (·, j)) = v j • u from funext fun _ => mul_comm _ _, artin_galois_eq_zero_of_mvpoly_poly_lem_26 h]
theorem witt_subspace_eq_lem_2414 {P : MvPolynomial ι ℂ} {n : ℕ} (h : P.IsHomogeneous n) (u : κ → ℂ) (v : ι → ℂ) (i) :
    eval (submoduleDef_184 u v) (rename (i, ·) P) = u i ^ n * eval v P := by
  rw [eval_rename, show (submoduleDef_184 u v ∘ (i, ·)) = u i • v from rfl, artin_galois_eq_zero_of_mvpoly_poly_lem_26 h]
theorem polynomial_rings_eq_lem_960 {u : κ → ℂ} {v : ι → ℂ} {i j} (h : submoduleDef_184 u v (i, j) ≠ 0) :
    (fun c => submoduleDef_184 u v (Sum.elim (·, j) (i, ·) c) / submoduleDef_184 u v (i, j)) = Sum.elim ((u i)⁻¹ • u) ((v j)⁻¹ • v) := by
  funext c
  rcases c with c | c
  · exact (mul_div_mul_right _ _ (right_ne_zero_of_mul h)).trans (div_eq_inv_mul _ _)
  · exact (mul_div_mul_left _ _ (left_ne_zero_of_mul h)).trans (div_eq_inv_mul _ _)
theorem polynomial_rings_eq_lem_4870 {u u' : κ → ℂ} {v v' : ι → ℂ} (h : ConvexMeasureNs1122 (submoduleDef_184 u v) (submoduleDef_184 u' v')) (a : submoduleDef_184 u' v' ≠ 0) : ConvexMeasureNs1122 u u' ∧ ConvexMeasureNs1122 v v' := by
  obtain ⟨s, s0, e⟩ := h
  obtain ⟨⟨i, j⟩, a⟩ := Function.ne_iff.1 a
  have e : ∀ i j, u' i * v' j = s * (u i * v j) := fun i j => congrFun e (i, j)
  obtain ⟨hi, hj⟩ := mul_ne_zero_iff.1 a
  have z := mul_ne_zero_iff.1 (right_ne_zero_of_mul ((e i j).symm.trans_ne a))
  exact ⟨⟨s * v j / v' j, div_ne_zero (mul_ne_zero s0 z.2) hj, funext fun k => by
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj, e]; ring⟩,
    s * u i / u' i, div_ne_zero (mul_ne_zero s0 z.1) hi, funext fun k => by
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi, mul_comm, e]; ring⟩
theorem polyDef_2 (nz : ∀ p ∈ X, φ p ≠ 0 ∧ ψ p ≠ 0) (s : W ⊆ X) (h : ∀ p ∈ X, ∀ a b : ℂ, a ≠ 0 → b ≠ 0 → (∀ Q, Over K Q →
    (∀ q ∈ W, ∀ a b : ℂ, a ≠ 0 → b ≠ 0 → eval (Sum.elim (a • φ q) (b • ψ q)) Q = 0) →
      eval (Sum.elim (a • φ p) (b • ψ p)) Q = 0) → p ∈ W) : Closed2 X (IsMvpolyPolyCoeffExistsPred32 (fun p => submoduleDef_184 (φ p) (ψ p)) K) W :=
  mvpoly_poly_mem_lem_44.2 ⟨s, fun p m z => by
    obtain ⟨⟨i, j⟩, c⟩ := Function.ne_iff.1 (polynomial_rings_ne_zero_lem_20 (nz p m).1 (nz p m).2)
    refine h p m _ _ (inv_ne_zero (left_ne_zero_of_mul c)) (inv_ne_zero (right_ne_zero_of_mul c)) fun Q o w => ?_
    obtain ⟨n, G, g1, g2, coreArithmeticDef_2204⟩ := OptimalSubvarieties.IsMvpolyPolySuppLePred16 (polynomial_rings_prop_of_mvpoly_poly_lem_910 o (Sum.elim (·, j) (i, ·))) (i, j)
    have e : ∀ q, submoduleDef_184 (φ q) (ψ q) (i, j) ≠ 0 → (eval (submoduleDef_184 (φ q) (ψ q)) G = 0 ↔
        eval (Sum.elim ((φ q i)⁻¹ • φ q) ((ψ q j)⁻¹ • ψ q)) Q = 0) := fun q c => by
      rw [coreArithmeticDef_2204 _ c, mul_eq_zero_iff_left (pow_ne_zero _ c), eval_rename, ← polynomial_rings_eq_lem_960 c]; rfl
    have := z _ ⟨_, _, (isHomogeneous_X ℂ (i, j)).mul g1, (mvpoly_poly_mem_lem_214 K _).mul g2, rfl⟩ fun q a => by
      simp only [map_mul, eval_X]
      exact mul_eq_zero.2 (or_iff_not_imp_left.2 fun c => (e q c).2
        (w q a _ _ (inv_ne_zero (left_ne_zero_of_mul c)) (inv_ne_zero (right_ne_zero_of_mul c))))
    simp only [map_mul, eval_X] at this
    exact (e p c).1 ((mul_eq_zero.1 this).resolve_left c)⟩
theorem matrix_linear_mem_of_submodule_lem_36 (F : κ' → MvPolynomial κ ℂ) (G : ι' → MvPolynomial ι ℂ) (P : MvPolynomial (κ' × ι') ℂ) (u v) :
    eval (Sum.elim u v) (bind₁ (fun c => rename Sum.inl (F c.1) * rename Sum.inr (G c.2)) P) =
      eval (submoduleDef_184 (fun i => eval u (F i)) fun j => eval v (G j)) P := by
  simp only [matrix_linear_eq_lem_13820, map_mul, eval_rename]; rfl
theorem polynomial_rings_prop_of_matrix_det_lem_6 {φ' : A → κ' → ℂ} {ψ' : A → ι' → ℂ} (F : κ' → MvPolynomial κ ℂ) (G : ι' → MvPolynomial ι ℂ) (o : ∀ i, Over K (F i))
    (o' : ∀ i, Over K (G i)) (h : ∀ p ∈ X, (φ p ≠ 0 ∧ ψ p ≠ 0) ∧ ∀ a : ℂ, a ≠ 0 → ConvexMeasureNs1122 (φ' p) (fun i => eval (a • φ p) (F i)) ∧
      ConvexMeasureNs1122 (ψ' p) fun i => eval (a • ψ p) (G i)) (c : Closed2 X (IsMvpolyPolyCoeffExistsPred32 (fun p => submoduleDef_184 (φ' p) (ψ' p)) K) W) :
    Closed2 X (IsMvpolyPolyCoeffExistsPred32 (fun p => submoduleDef_184 (φ p) (ψ p)) K) W := by
  obtain ⟨s, c⟩ := mvpoly_poly_mem_lem_44.1 c
  refine polyDef_2 (fun p m => (h p m).1) s fun p m a b a0 matrix_linear_eq_lem_4104 z => c p m ?_
  rintro _ ⟨n, P, hP, h_step_hyp_18344, rfl⟩ w
  have e := fun q m a b a0 matrix_linear_eq_lem_4104 => polynomial_rings_prop_of_diff_lem hP (polynomial_rings_mem_lem_270 ((h q m).2 a a0).1 ((h q m).2 b matrix_linear_eq_lem_4104).2)
  exact (e p m a b a0 matrix_linear_eq_lem_4104).1 ((matrix_linear_mem_of_submodule_lem_36 F G P _ _).symm.trans (z _ (artin_galois_prop_of_mvpoly_poly_lem_398 h_step_hyp_18344 _ fun c => (polynomial_rings_prop_of_mvpoly_poly_lem_910 (o _) _).mul
    (polynomial_rings_prop_of_mvpoly_poly_lem_910 (o' _) _)) fun q u a b a0 matrix_linear_eq_lem_4104 => (matrix_linear_mem_of_submodule_lem_36 F G P _ _).trans ((e q (s u) a b a0 matrix_linear_eq_lem_4104).2 (w q u))))
theorem polynomial_rings_eq_lem_1472 (u : κ → ℂ) {a : ℂ} (h : a ≠ 0) : ConvexMeasureNs1122 u fun i => eval (a • u) (.X i) := ⟨a, h, funext fun _ => eval_X _⟩

theorem artin_galois_exists_lem_240 : IsLogNcardNormLePred := fun A A' κ κ' _ _ X X' θ θ' 𝒯 h_step_hyp_59978 m m' => by
  classical
  refine ⟨⟨((𝒯 ×ˢ h_step_hyp_59978) ×ˢ Finset.univ).image fun t : _ × κ × κ' => insert t.2.1 t.1.1 ×ˢ insert t.2.2 t.1.2,
    fun p h => polynomial_rings_ne_zero_lem_20 (m.ne _ h.1) (m'.ne _ h.2), fun p h => ?_, fun x _ ⟨_, t, t0⟩ z => ?_⟩, fun K W s => ⟨fun c => ?_, fun ⟨𝓡, o, h⟩ =>
      polyDef_2 (fun p h => ⟨m.ne _ h.1, m'.ne _ h.2⟩) s fun p u a b a0 matrix_linear_eq_lem_4104 z => (h _ u.1 _ u.2 a b a0 matrix_linear_eq_lem_4104).1 fun f v =>
        z f (o f v) fun q w a b a0 matrix_linear_eq_lem_4104 => (h _ (s w).1 _ (s w).2 a b a0 matrix_linear_eq_lem_4104).2 w f v⟩⟩
  · obtain ⟨T, t, t0⟩ := m.polynomial_rings_prop_of_mvpoly_poly_lem_412 _ h.1
    obtain ⟨T', t', t1⟩ := m'.polynomial_rings_prop_of_mvpoly_poly_lem_412 _ h.2
    obtain ⟨i, a⟩ := Function.ne_iff.1 (m.ne _ h.1)
    obtain ⟨j, b⟩ := Function.ne_iff.1 (m'.ne _ h.2)
    refine ⟨_, Finset.mem_image_of_mem _ (a := ((T, T'), i, j)) (by simp [t, t']), Finset.prod_ne_zero_iff.2 fun c u => ?_⟩
    obtain ⟨u, v⟩ := Finset.mem_product.1 u
    exact mul_ne_zero ((Finset.mem_insert.1 u).elim (fun e => e ▸ a) (Finset.prod_ne_zero_iff.1 t0 _))
      ((Finset.mem_insert.1 v).elim (fun e => e ▸ b) (Finset.prod_ne_zero_iff.1 t1 _))
  · obtain ⟨⟨⟨T, T'⟩, i, j⟩, u, rfl⟩ := Finset.mem_image.1 t
    obtain ⟨u, v⟩ := Finset.mem_product.1 (Finset.mem_product.1 u).1
    replace t0 := fun a b c d => Finset.prod_ne_zero_iff.1 t0 (a, b) (Finset.mem_product.2 ⟨c, d⟩)
    have c := t0 i j (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
    obtain ⟨p, hp, a⟩ := m.image (fun k => x (k, j)) (Function.ne_iff.2 ⟨i, c⟩) ⟨T, u, Finset.prod_ne_zero_iff.2 fun k w =>
      t0 k j (Finset.mem_insert_of_mem w) (Finset.mem_insert_self _ _)⟩ fun n P hP w => (eval_rename (·, j) x P).symm.trans
        (z n _ hP.rename_isHomogeneous fun q y => (witt_subspace_eq_lem_2502 hP _ _ j).trans (mul_eq_zero_of_right _ (w _ y.1)))
    obtain ⟨p', hp', b⟩ := m'.image (fun k => x (i, k)) (Function.ne_iff.2 ⟨j, c⟩) ⟨T', v, Finset.prod_ne_zero_iff.2 fun k w =>
      t0 i k (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem w)⟩ fun n P hP w => (eval_rename (i, ·) x P).symm.trans
        (z n _ hP.rename_isHomogeneous fun q y => (witt_subspace_eq_lem_2414 hP _ _ i).trans (mul_eq_zero_of_right _ (w _ y.2)))
    refine ⟨(p, p'), ⟨hp, hp'⟩, OptimalSubvarieties.C.matrix_linear_eq_lem_12252 (polynomial_rings_mem_lem_270 a b) (OptimalSubvarieties.C.matrix_linear_eq_lem_3008 ⟨_, c, funext fun k => ?_⟩)⟩
    have := z _ _ (((isHomogeneous_X ℂ (k.1, j)).mul (isHomogeneous_X ℂ (i, k.2))).sub
      ((isHomogeneous_X ℂ (i, j)).mul (isHomogeneous_X ℂ k))) fun q _ => by simp only [map_sub, map_mul, eval_X]; ring
    simp only [map_sub, map_mul, eval_X, sub_eq_zero] at this
    exact this
  · refine ⟨{Q | Over K Q ∧ ∀ q ∈ W, ∀ a b : ℂ, a ≠ 0 → b ≠ 0 → eval (Sum.elim (a • θ q.1) (b • θ' q.2)) Q = 0}, fun _ h => h.1,
      fun p u p' v a b a0 matrix_linear_eq_lem_4104 => ⟨fun z => (mvpoly_poly_mem_lem_44.1 c).2 _ ⟨u, v⟩ ?_, fun w f h => h.2 _ w a b a0 matrix_linear_eq_lem_4104⟩⟩
    rintro _ ⟨n, P, hP, h_step_hyp_18344, rfl⟩ w
    have e := fun (q : A × A') a b a0 matrix_linear_eq_lem_4104 => polynomial_rings_prop_of_diff_lem hP (polynomial_rings_mem_lem_270 (polynomial_rings_eq_lem_1472 (θ q.1) (a := a) a0) (polynomial_rings_eq_lem_1472 (θ' q.2) (a := b) matrix_linear_eq_lem_4104))
    exact (e (p, p') a b a0 matrix_linear_eq_lem_4104).1 ((matrix_linear_mem_of_submodule_lem_36 .X .X P _ _).symm.trans (z _ ⟨artin_galois_prop_of_mvpoly_poly_lem_398 h_step_hyp_18344 _ fun c => (polynomial_rings_prop_of_mvpoly_poly_lem_910 (mvpoly_poly_mem_lem_214 _ _) _).mul
      (polynomial_rings_prop_of_mvpoly_poly_lem_910 (mvpoly_poly_mem_lem_214 _ _) _), fun q u a b a0 matrix_linear_eq_lem_4104 => (matrix_linear_mem_of_submodule_lem_36 .X .X P _ _).trans ((e q a b a0 matrix_linear_eq_lem_4104).2 (w q u))⟩))

theorem polynomial_rings_eq_lem_3244 [Fintype κ] [Fintype ι] (hR : OptimalSubvarieties.IsFinrankSubmoduleAbsLePred) {x : κ → ℂ} {y : ι → ℂ} (x0 : x ≠ 0) (sumDef_200 : y ≠ 0) :
    artinGaloisDef_56 K (submoduleDef_184 x y) = artinGaloisDef_56 K y + artinGaloisDef_56 (polynomialRingsDef_528 K y) x := by
  have z0 := polynomial_rings_ne_zero_lem_20 x0 sumDef_200
  obtain ⟨i, a⟩ := Function.ne_iff.1 x0
  obtain ⟨j, b⟩ := Function.ne_iff.1 sumDef_200
  obtain ⟨-, e1, e2, -⟩ := hR _ _ K _ _ z0 sumDef_200
  replace e2 := e2.1 fun c₀ c => polynomial_rings_iff_lem_504 ((mul_div_mul_left _ _ a).subst (motive := (· ∈ _)) (polynomial_rings_le_lem_372 K (submoduleDef_184 x y) (i, c₀) (i, c)))
  have matrix_linear_eq_lem_9940 := OptimalSubvarieties.artin_galois_le_lem_2340 hR (K := polynomialRingsDef_528 K y) x0 z0 fun c₀ c => polynomial_rings_iff_lem_504 (polynomial_rings_mem_lem_10 (fun _ _ => polynomial_rings_le_lem_372 _ _ _ _)
    (fun _ _ => (le_sup_left : polynomialRingsDef_528 K y ≤ _) (polynomial_rings_le_lem_372 _ _ _ _)) c c₀)
  have matrix_linear_eq_lem_662 := OptimalSubvarieties.artin_galois_le_lem_2340 hR (K := polynomialRingsDef_528 K y) z0 x0 fun c₀ c =>
    polynomial_rings_iff_lem_504 ((mul_div_mul_right _ _ b).subst (motive := (· ∈ _)) (polynomial_rings_le_lem_372 _ (submoduleDef_184 x y) (c₀, j) (c, j)))
  omega
theorem den {v : ι → ℂ} {a : ℂ} (a0 : a ≠ 0) {P : MvPolynomial κ ℂ} (o : Over (polynomialRingsDef_528 K v) P) :
    ∃ R, Over K R ∧ ∀ u, eval (Sum.elim u (a • v)) R = 0 ↔ eval u P = 0 := by
  classical
  let S := ((eval (a • v)).comp (map K.subtype)).range
  have le : polynomialRingsDef_528 K v ≤ Subfield.closure S := sup_le (fun t h => Subfield.subset_closure ⟨C ⟨t, h⟩, by simp⟩)
    (Subfield.closure_le.2 (by
      rintro _ ⟨c₀, c, rfl⟩
      rw [← mul_div_mul_left _ _ a0]
      exact div_mem (Subfield.subset_closure ⟨.X c, by simp⟩) (Subfield.subset_closure ⟨.X c₀, by simp⟩)))
  have : ∀ m, ∃ b ∈ S, b ≠ 0 ∧ b * P.coeff m ∈ S := fun m => by
    obtain ⟨y, hy, z, hz, e⟩ := Subfield.mem_closure_iff.1 (le (o m))
    rw [Subring.closure_eq] at hy hz
    by_cases h : z = 0
    · exact ⟨1, one_mem _, one_ne_zero, by rw [← e, h, div_zero, mul_zero]; exact zero_mem _⟩
    · exact ⟨z, hz, h, by rwa [← e, mul_div_cancel₀ _ h]⟩
  choose b mvpoly_poly_eq_lem_1986 matrix_linear_eq_lem_4104 polynomial_rings_eq_lem_4406 using this
  have : ∀ m ∈ P.support, (∏ n ∈ P.support, b n) * P.coeff m ∈ S := fun m h => by
    rw [← Finset.prod_erase_mul _ _ h, mul_assoc]
    exact mul_mem (prod_mem fun n _ => mvpoly_poly_eq_lem_1986 n) (polynomial_rings_eq_lem_4406 m)
  choose! q hq using this
  refine ⟨∑ m ∈ P.support, rename Sum.inr (map K.subtype (q m)) * rename Sum.inl (monomial m 1), mvpoly_poly_coeff_mem_lem_88 fun m _ =>
    (polynomial_rings_prop_of_mvpoly_poly_lem_910 (schemes_curves_iff_lem.2 ⟨_, rfl⟩) _).mul (polynomial_rings_prop_of_mvpoly_poly_lem_910 (OptimalSubvarieties.C.witt_subspace_prop_lem_50 K m) _), fun u => ?_⟩
  rw [← mul_eq_zero_iff_left (b := eval u P) (Finset.prod_ne_zero_iff.2 fun n (_ : n ∈ P.support) => matrix_linear_eq_lem_4104 n), prod_iff_lem_20 u, Finset.mul_sum, map_sum,
    Finset.sum_congr rfl fun m h => ?_]
  rw [map_mul, eval_rename, eval_rename, supp_iff_lem_56, one_mul, ← mul_assoc, ← hq m h]; rfl
theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_150 {p q : A} (h : q ∈ MatrixLinearNs2372.F.core_arithmetic_eq_lem_236 X (fun p => submoduleDef_184 (φ p) (ψ p)) K p) (e : ψ q = ψ p) (z : submoduleDef_184 (φ q) (ψ q) ≠ 0)
    {P : MvPolynomial κ ℂ} {n : ℕ} (hP : P.IsHomogeneous n) (o : Over (polynomialRingsDef_528 K (ψ p)) P) (w : eval (φ p) P = 0) : eval (φ q) P = 0 := by
  obtain ⟨⟨i, j⟩, c⟩ := Function.ne_iff.1 z
  have c' := (OptimalSubvarieties.C.tensor_liouville_ne_zero_lem_2 h c).1
  obtain ⟨R, h_eq_hyp_798, coreArithmeticDef_1016⟩ := den (inv_ne_zero (right_ne_zero_of_mul c')) o
  have := OptimalSubvarieties.C.tensor_liouville_eq_zero_of_mvpoly_poly_lem h c (Sum.elim (·, j) (i, ·)) h_eq_hyp_798 (by
    rw [polynomial_rings_eq_lem_960 c', coreArithmeticDef_1016, artin_galois_eq_zero_of_mvpoly_poly_lem_26 hP, w, mul_zero])
  rwa [polynomial_rings_eq_lem_960 c, e, coreArithmeticDef_1016, polynomial_rings_prop_of_diff_lem hP ⟨_, inv_ne_zero (left_ne_zero_of_mul c), rfl⟩] at this
end MixedShimura.M
