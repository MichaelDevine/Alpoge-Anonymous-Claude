import Proofs.MatrixLinear.CoreArithmeticNs1734ArtinGalois34
import Proofs.ArtinGalois.TensorLiouvilleNs180CoreArithmeticNs82
import Proofs.MatrixLinear.LMatrixLinearMemPart2
import Proofs.MatrixLinear.MatrixLinearNs1452MatrixLinearExists
import Proofs.MatrixLinear.MatrixLinearNs1124CoreArithmeticExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1124
open Matrix PureShimura.L PureShimura.CoreArithmeticNs1734
open PolynomialRingsNs1684 (ArtinGaloisNs1828)

variable {n l : ℕ} {L : MatrixMatrixSumStruct n} {D : PolynomialRingsNs280} {𝔱 : MatrixLinearNs1520 D.n} {x : IsPolynomialRingsEqPred490 D.n ℝ}
theorem lin_indep_eq_of_matrix_lem (h : (matrix_linear_mem_lem_2370 L ℚ).det ≠ 0) : MatrixLinearNs1928 L.c := ⟨fun _ _ => matrix_eq_lem_1910, fun _ _ => matrix_linear_eq_lem_4996, fun K _ _ y e => eq_zero_of_mulVec_eq_zero (M := matrix_linear_mem_lem_2370 L K) (by
  rw [show matrix_linear_mem_lem_2370 L K = (algebraMap ℚ K).mapMatrix (matrix_linear_mem_lem_2370 L ℚ) by ext; simp [matrix_linear_mem_lem_2370], ← RingHom.map_det]
  exact (map_ne_zero _).2 h) (funext fun i => by simpa using (matrix_linear_eq_lem_12614 _ y).trans (e (Pi.single i 1)))⟩
theorem IsConvexMeasureExistsPred2 (h : x ∈ D.X) : x ∈ matrix_linear_nonempty_lem_12 D.L := connectedComponentIn_subset _ _ h
theorem core_arithmetic_eq_lem_5738 (h : x ∈ D.X) : MatrixLinearNs1928 D.L.c := lin_indep_eq_of_matrix_lem (det_ne_zero_lem_14 (IsConvexMeasureExistsPred2 h))
theorem artin_galois_eq_lem_9362 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {g : CoreArithmeticNs1920 n R} (h : MatrixLinearNs2814 L g) : MatrixLinearNs2814 L (g.map φ) := fun y => by
  rw [pi_eq_sum_univ' y]
  simp only [mulVec_sum, mulVec_smul, sum_mem_lem_2116, matrix_linear_eq_zero_lem_1314, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  have := congrArg (Matrix.map · φ) (h (Pi.single i 1))
  simp only [Matrix.map_mul] at this
  rw [show Pi.single i 1 = φ ∘ Pi.single i 1 from funext fun a => by simp [Pi.single_apply, apply_ite φ], ← matrix_ne_zero_lem_2]
  exact (congrArg _ (matrix_sum_eq_lem_132 (c := L.c) φ _).symm).trans (this.trans (congrArg (· * _) (matrix_sum_eq_lem_132 (c := L.c) φ _)))
theorem matrixLinearDef_184 (h : LinearRecurrenceNs158 D 𝔱 x) : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, matrixSumDef_6 D.L.c ℚ a *ᵥ b = 0 := fun a p b q => (h.2 b).1 q a p
theorem matrix_linear_prop_lem_2132 (h : LinearRecurrenceNs158 D 𝔱 x) (z) (e : ∀ a ∈ 𝔱, matrixSumDef_6 D.L.c ℚ a *ᵥ z ∈ 𝔱) : z ∈ 𝔱 := (h.2 z).2 fun a p => by_contra fun q => by
  have m : ad D.L ℚ a *ᵥ z ∈ 𝔱 := e a p
  have linear_recurrence_eq_lem_476 : (ad D.L ℚ a *ᵥ z) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ ad D.L ℚ a *ᵥ z = 0 := by
    rw [matrix_eq_lem_1636, (h.2 _).1 m a p, mulVec_zero, dotProduct_zero, neg_zero]
  generalize ad D.L ℚ a *ᵥ z = w at q m linear_recurrence_eq_lem_476
  have linear_recurrence_eq_lem_486 : ad D.L ℝ x *ᵥ matrix_linear_prop_of_prime_lem_26 w = 0 := by
    rw [matrix_eq_lem_1910, neg_eq_zero]
    exact matrix_linear_mem_of_submodule_lem_232 (W := ⊥) (fun b r => by rw [matrix_linear_eq_lem_6016, (h.2 b).1 r w m]; exact funext fun _ => Rat.cast_zero) x h.1.2.2
  have := (IsConvexMeasureExistsPred2 h.1.1).2.dotProduct_mulVec_pos (x := matrix_linear_prop_of_prime_lem_26 w) fun t => q (funext fun i => Rat.cast_eq_zero.1 (congrFun t i))
  rw [neg_mulVec, ← mulVec_mulVec, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, linear_recurrence_eq_lem_486, mulVec_zero, smul_zero, add_zero,
    one_mulVec, star_trivial, dotProduct_neg, show matrix_linear_prop_of_prime_lem_26 w ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ matrix_linear_prop_of_prime_lem_26 w = (w ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ w : ℚ) by
      simp [matrix_linear_prop_of_prime_lem_26, matrix_linear_mem_lem_2370, mulVec, dotProduct], linear_recurrence_eq_lem_476] at this
  simp at this
theorem sum_eq_lem_2258 {F : Type} [Field F] [CharZero F] {g : CoreArithmeticNs1920 n F} (h : MatrixLinearNs1928 L.c) (a : MatrixLinearNs956 L g) :
    g.map (algebraMap F (AlgebraicClosure F)) ∈ ComplexAnalyticNs122 _ L.c :=
  Submonoid.closure_le.2 (by rintro _ ⟨x, b, rfl⟩; exact h.derivSumDef b) a
theorem matrix_linear_eq_lem_436 (h : LinearRecurrenceNs158 D 𝔱 x) {δ} (hm : MatrixLinearNs2814 D.L δ) (u : δ.det ≠ 0) (fx : ∀ a ∈ 𝔱, δ *ᵥ a = a)
    (polynomial_rings_eq_lem_3886 : ∀ m : ℕ, 0 < m → ∀ a, δ ^ m *ᵥ a = a → a ∈ 𝔱) (F : Type) [Field F] [CharZero F] (g : CoreArithmeticNs1920 D.n F) (i : MatrixLinearNs956 D.L g)
    (r : g * δ.map (algebraMap ℚ F) = δ.map (algebraMap ℚ F) * g) (a) (m : a ∈ 𝔱) : g *ᵥ (algebraMap ℚ F ∘ a) = algebraMap ℚ F ∘ a := by
  have q := core_arithmetic_eq_lem_5738 h.1.1
  obtain ⟨t, t1, t2, matrix_linear_le_lem_2088⟩ := q.sum_exists_lem_6 𝔱 (matrixLinearDef_184 h) (matrix_linear_prop_lem_2132 h)
  replace i := sum_eq_lem_2258 q i
  obtain ⟨k, _, _, _, ψ, i⟩ : ∃ (k : Type) (_ : Field k) (_ : CharZero k) (_ : IsAlgClosed k) (ψ : F →+* k), g.map ψ ∈ ComplexAnalyticNs122 k D.L.c :=
    ⟨_, _, inferInstance, inferInstance, _, i⟩
  have e : ψ.comp (algebraMap ℚ F) = algebraMap ℚ k := Subsingleton.elim _ _
  have := q.matrix_linear_eq_of_det_lem (t := algebraMap ℚ k ∘ t) (δ := δ.map (algebraMap ℚ k)) (v := algebraMap ℚ k ∘ a) (by rw [← matrix_sum_eq_lem_132]; exact matrix_linear_le_lem_2088.map _)
    (fun u v a b => q.core_arithmetic_eq_lem_6160 (matrixLinearDef_184 h) u (linear_recurrence_exists_of_matrix_lem_2 t2 (by rwa [matrix_sum_eq_lem_132])) v (linear_recurrence_exists_of_matrix_lem_2 t2 (by rwa [matrix_sum_eq_lem_132]))) (artin_galois_eq_lem_9362 _ hm)
    ((algebraMap ℚ k).map_det δ ▸ (map_ne_zero _).2 u :)
    (fun v a => by rw [← matrix_linear_iff_of_matrix_lem_26, ← matrix_exists_lem_150]; exact complexAnalyticDef_134 (fun v b => matrix_linear_iff_of_matrix_lem_26.2 (fx v (t2 v b))) v (by rwa [matrix_sum_eq_lem_132]))
    (fun j ideal_zmod_eventually_lem v a => by
      rw [← matrix_sum_eq_lem_132]
      exact complexAnalyticDef_134 (fun v b => matrixLinearDef_184 h t t1 v (polynomial_rings_eq_lem_3886 j ideal_zmod_eventually_lem v (matrix_linear_iff_of_matrix_lem_26.1 b))) v (by rwa [matrix_exists_lem_150, Matrix.map_pow])) i
    (by rw [← e]; exact Matrix.map_mul.symm.trans ((congrArg (Matrix.map · ψ) r.symm).trans Matrix.map_mul))
    (by rw [← matrix_sum_eq_lem_132, deriv_norm_integral_le_lem_2, matrixLinearDef_184 h t t1 a m])
  rw [← e, ← matrix_linear_iff_of_matrix_lem_26, ← matrix_exists_lem_150] at this
  exact matrix_linear_iff_of_matrix_lem_26.1 ((deriv_norm_integral_le_lem_2 ψ).1 this)
theorem matrix_linear_eq_of_det_lem : IsFinrankNatDegExistsPred4 := fun D 𝔱 x h => ⟨fun δ a b => matrix_linear_eq_lem_436 h a.1.1 a.2.1 a.2.2 b, by
  have q := core_arithmetic_eq_lem_5738 h.1.1
  obtain ⟨t, t1, t2, matrix_linear_le_lem_2088⟩ := q.sum_exists_lem_6 𝔱 (matrixLinearDef_184 h) (matrix_linear_prop_lem_2132 h)
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) t
  choose z hz using hb
  have matrix_linear_eq_lem_4104 : ((b : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero b)
  have e : submoduleDef_248 z = ((b : ℤ) : ℚ) • t := funext fun i => (hz i).trans (zsmul_eq_mul _ _)
  refine ⟨z, e ▸ 𝔱.smul_mem _ t1, ?_⟩
  rw [e, matrix_linear_eq_zero_lem_1314]
  refine (Fintype.card_fin _).ge.trans ((matrix_linear_le_lem_2088.smul matrix_linear_eq_lem_4104).deg_ne_lem (fun v p => t2 v ?_) ((eq_or_ne t 0).imp (fun p => ?_) fun p => ⟨t, p, ?_⟩))
  · rwa [smul_mulVec, smul_eq_zero_iff_right matrix_linear_eq_lem_4104] at p
  · rw [p, core_arithmetic_eq_lem_10324, map_zero, smul_zero]
  · rw [smul_mulVec, q.deriv_mem_lem_10, smul_zero]⟩
theorem schemes_curves_eq_lem_2448 : IsSchemesCurvesExistsPred72 := fun D 𝔱 x h => by
  obtain ⟨t, t1, t2, matrix_linear_le_lem_2088⟩ := (core_arithmetic_eq_lem_5738 h.1.1).sum_exists_lem_6 𝔱 (matrixLinearDef_184 h) (matrix_linear_prop_lem_2132 h)
  refine ⟨t, t1, fun F _ _ g a b => IsMultiplicativeSpectrumPoint.matrix_linear_eq_of_mvpoly_poly_lem_274 (A := matrixSumDef_6 D.L.c F (algebraMap ℚ F ∘ t)) (by rw [← matrix_sum_eq_lem_132]; exact matrix_linear_le_lem_2088.map _) ?_ fun v p =>
    matrix_linear_iff_of_matrix_lem_26.1 (linear_recurrence_eq_zero_of_matrix_lem_4 (fun y r => matrix_linear_iff_of_matrix_lem_26.2 (b y r)) (linear_recurrence_exists_of_matrix_lem_2 t2 (by rwa [matrix_sum_eq_lem_132])))⟩
  have := a.2 (artinGaloisDef_34 F t)
  rw [b t t1] at this
  exact this.symm
theorem matrix_linear_eq_zero_of_matrix_det_lem_8 (artinGaloisDef_260 : TensorLiouvilleNs180.IsDetSeparableNormNeZeroPred2) : IsMatrixLinearIffPred126 := fun D y hy d δ F _ _ hk tr i c => by
  obtain ⟨-, ⟨hm, -⟩, β, -, -, e, -⟩ := hk
  have u : δ.det ≠ 0 := left_ne_zero_of_mul ((det_mul δ β).symm.trans_ne (by rw [e, det_one]; exact one_ne_zero))
  obtain ⟨s, M, M0, f, z⟩ := (core_arithmetic_eq_lem_5738 hy).matrix_linear_eq_zero_of_matrix_det_lem_8 hm u (artinGaloisDef_260 D y hy δ hm u tr).2.1
  have tensorPower : ∀ {R : Type} [CommRing R] {g : CoreArithmeticNs1920 D.n R} {a} (m : ℕ), g *ᵥ a = a → g ^ m *ᵥ a = a := fun m p => by
    induction m with
    | zero => rw [pow_zero, one_mulVec]
    | succ m ih => rw [pow_succ, ← mulVec_mulVec, p, ih]
  have hp : ∀ m : ℕ, MatrixLinearNs2814 D.L (δ ^ m) := fun m => by
    induction m with
    | zero => exact fun x => by simp
    | succ m ih => rw [pow_succ]; exact ih.mul hm
  have c' : ∀ a ∈ LinearMap.ker (δ ^ M - 1).mulVecLin, ∀ b ∈ LinearMap.ker (δ ^ M - 1).mulVecLin, ad D.L ℚ a *ᵥ b = 0 :=
    fun a p b q => c M M0 a b (matrix_linear_iff_of_matrix_lem_26.1 p) (matrix_linear_iff_of_matrix_lem_26.1 q)
  have h : LinearRecurrenceNs158 D (LinearMap.ker (δ ^ M - 1).mulVecLin) y := ⟨⟨hy, fun a p b q => c' a p b q ▸ zero_mem _,
    matrix_linear_iff_lem_1258.2 fun φ => matrix_linear_iff_of_matrix_lem_26.2 (tensorPower M ((matrix_iff_lem_134 φ δ y).symm.trans (congrArg _ tr)))⟩, fun b => ⟨fun q a p => c' a p b q, z b⟩⟩
  have k := fun a p => matrix_linear_eq_lem_436 h (hp M) (by rw [det_pow]; exact pow_ne_zero _ u) (fun a => matrix_linear_iff_of_matrix_lem_26.1)
    (fun m m0 a p => f (M * m) (mul_pos M0 m0) a (matrix_linear_iff_of_matrix_lem_26.2 (by rwa [pow_mul]))) F (δ.map (algebraMap ℚ F)) i
    (by rw [← Matrix.map_mul, ← Matrix.map_mul, ← pow_succ, ← pow_succ']) a p
  refine ⟨_, h, fun m m0 => ⟨fun a => ⟨fun p => f m m0 a (matrix_linear_iff_of_matrix_lem_26.2 p), fun p => tensorPower m ?_⟩, fun x => ?_⟩⟩
  · exact matrix_linear_iff_of_matrix_lem_26.1 ((deriv_norm_integral_le_lem_2 (algebraMap ℚ F)).1 (by rw [matrix_exists_lem_150, matrix_linear_iff_of_matrix_lem_26]; exact k a p))
  · obtain ⟨a, w, p, q⟩ := prod_mem_of_submodule_lem_12 (s m) x
    exact ⟨a, f m m0 a p, w, q⟩

open MatrixLinearNs1452
variable {H : ArtinGaloisNs1828 n l} {F : Type} [Field F] [CharZero F] {g : CoreArithmeticNs1920 n F}
theorem submoduleZmodDef_2 (σ : Std H) (R : Type) [CommRing R] [Algebra ℚ R] : MatrixLinearNs2206 H R ∧ MatrixLinearNs2.CoreArithmeticNs654 H R ∧ MatrixLinearNs556 H R :=
  have u : ∀ c : ℕ, IsUnit (c.factorial : R) := fun c =>
    map_natCast (algebraMap ℚ R) _ ▸ (Nat.cast_ne_zero.2 c.factorial_ne_zero).isUnit.map (algebraMap ℚ R)
  let ⟨c, _, a⟩ := σ.submoduleZmodDef_2; let ⟨d, b⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_614 (H := H)
  ⟨(a c le_rfl R (u c)).1, (a c le_rfl R (u c)).2, b d le_rfl R (u d)⟩
theorem core_arithmetic_le_lem_658 (σ : Std H) : G H ⊤ (⊤ : Subring F) ≤ ComplexAnalyticNs122 F H.L.c := by
  have γ := (submoduleZmodDef_2 σ (ArtinGaloisNs2232 F)).1
  have p : ∀ {η g}, η ∈ G H ⊤ (⊤ : Subring (ArtinGaloisNs2232 F)) → (absDef_32 F).toRingHom.mapMatrix η = 1 → (abelian_heights_eq_lem_14 F).toRingHom.mapMatrix η = g →
    g ∈ ComplexAnalyticNs122 F H.L.c := fun a b c => ⟨_, (γ.matrix_linear_prop_lem_1686 a).1, (γ.matrix_linear_prop_lem_1686 a).2, b, c⟩
  obtain ⟨s, h0, h1⟩ : ∃ s, absDef_32 F s = 0 ∧ abelian_heights_eq_lem_14 F s = 1 := ⟨_, (coeff_eq_lem_880 .X).trans Polynomial.eval_X, (core_arithmetic_ne_zero_lem_306 .X).trans Polynomial.eval_X⟩
  refine sup_le (polynomial_rings_le_lem_1844 fun ν u _ _ => ?_) (core_arithmetic_le_lem_1444 fun i a b z _ => p (matrix_linear_le_lem_2054 a b (a := s * algebraMap F _ z) trivial) ?_ ?_)
  · obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := core_arithmetic_eq_lem_15770 (1 + s * (algebraMap F _ u - 1)) (by simp [h0]) (by simp [h1])
    exact p (matrix_linear_ne_zero_lem_222 (matrix_linear_ne_zero_lem_494 ν (u := v) trivial trivial))
      (by rw [convex_measure_eq_of_matrix_lem_154, ← core_arithmetic_eq_lem_22838 (H := H) ν]; exact congrArg _ (Units.ext (by simp [core_arithmetic_eq_lem_15176, h0])))
      (by rw [convex_measure_eq_of_matrix_lem_154]; exact congrArg _ (Units.ext (by simp [core_arithmetic_eq_lem_15176, h1])))
  · rw [matrix_eq_lem_446 _ γ.two, ← matrix_linear_ne_zero_lem_14 (H := H) i]; exact congrArg _ (by simp [h0])
  · rw [matrix_eq_lem_446 _ γ.two]; exact congrArg _ (by simp [h1])
theorem core_arithmetic_mem_lem_136 (σ : Std H) {A : Type} [AddCommGroup A] (χ : (Fin l → ℤ) →+ A) (mvpoly_poly_eq_lem_1152 : ∀ i, H.wt i ≠ 0 → ∀ m : ℕ, 0 < m → m • χ (H.wt i) ≠ 0)
    (h : g ∈ G H ⊤ (⊤ : Subring F)) (e : ∀ a b, g a b ≠ 0 → χ (H.wt a) = χ (H.wt b)) : g ∈ T H ⊤ := by
  obtain ⟨γ, δ, -⟩ := submoduleZmodDef_2 σ F
  obtain ⟨g', -, u, -⟩ := γ.matrix_linear_exists_lem_162 h
  have o : ∀ i, (1 : CoreArithmeticNs1920 n F)ᵀ i = Pi.single i 1 := fun i => funext fun a => (Pi.single_apply i 1 a).symm
  have := linear_recurrence_eq_of_matrix_lem_30 (lin_indep_eq_of_matrix_lem σ.matrix_linear_mem_lem_2370).inj (P := 1) (P' := 1) (mul_one _) (fun i => χ (H.wt i))
    (fun i p => mvpoly_poly_eq_lem_1152 i fun q => p (by rw [q, map_zero])) (fun i a b p => by
      rw [one_mul, mul_one, o] at p
      have q : H.L.c i a b ≠ 0 := fun q => p ((congrFun₂ (deriv_coeff_nat_deg_eq_lem_10 (H := H) i) a b).trans (by simp [q]))
      exact ⟨by rw [H.matrixLinearDef_1292 i b a q, map_add], fun z => (MatrixLinearNs2.matrix_linear_ne_zero_lem_756 (by_contra fun w => mvpoly_poly_eq_lem_1152 i w 1 one_pos (by rwa [one_smul])) q).1⟩)
    (core_arithmetic_le_lem_658 σ h) fun a b p => by rw [one_mul, mul_one]; exact by_contra fun q => p (e a b q)
  refine δ.tor (γ.matrix_linear_prop_lem_1686 h).2 u (δ.polynomial_rings_exists_lem (γ.matrix_linear_prop_lem_1686 h).2 (Matrix.ext fun a b => ?_)) fun _ => trivial
  rw [MatrixLinearNs2.MatrixLinearNs342, mul_diagonal]
  split_ifs with p
  · have := congrFun (this b (by rw [p, map_zero])) a
    rw [o, mulVec_single_one] at this
    rw [mul_one, diagonal_apply]
    refine this.trans ((Pi.single_apply _ _ _).trans ?_)
    split_ifs with q r
    exacts [rfl, (r (q ▸ p)).elim, rfl]
  · rw [mul_zero, diagonal_apply]
    split_ifs with q r
    exacts [(p (q ▸ r)).elim, rfl, rfl]
theorem artin_galois_eq_zero_of_matrix_lem_8 : IsMatrixLinearNeZeroPred14 := fun n l H σ F _ _ t ht mvpoly_poly_eq_lem_1152 g hg e => by
  obtain ⟨u, -, rfl⟩ := MatrixLinearNs2.coeff_iff_lem_50.1 ht
  refine core_arithmetic_mem_lem_136 σ (AddMonoidHom.mk' (fun v => Additive.ofMul (MatrixLinearNs2.complex_analytic_eq_lem_4 u v)) (MatrixLinearNs2.matrix_linear_eq_lem_9764 u)) (fun i p m m0 q => mvpoly_poly_eq_lem_1152 i p m m0 ?_) hg
    fun a b p => Units.ext (mul_left_cancel₀ p ?_)
  · rw [MatrixLinearNs2.artin_galois_eq_lem_1714, diagonal_apply_eq]; exact congrArg Units.val q
  · have := congrFun₂ e a b
    rw [MatrixLinearNs2.artin_galois_eq_lem_1714, mul_diagonal, diagonal_mul] at this
    exact (mul_comm _ _).trans this.symm

end PureShimura.MatrixLinearNs1124
