import Proofs.PolynomialRings.CoreArithmeticNs2522MvpolyPolyEq
import Proofs.MatrixLinear.CoreArithmeticNs2522MvpolyPolyMvpoly
import Proofs.PolynomialRings.CoreArithmeticNs2522PolynomialRings1450
import Proofs.PolynomialRings.CoreArithmeticNs2522MatrixIff8

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix Arithmetic2.AbelianHeights MvPolynomial MeasureTheory

variable {g M : ℕ} {L F : Type} [Field L] [Field F] [Algebra L F] {ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F}
  {τ : Matrix (Fin g) (Fin g) ℂ}

section
variable {ι : Type} {θ : (Fin g → ℂ) → ι → ℂ}

private theorem artin_galois_iff_of_mvpoly_poly_lem_64 {i : L →+* ℂ} {P : MvPolynomial ι L} :
    P ∈ RingHom.ker (eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) fun c z => θ z c) ↔
      ∀ z, eval (θ z) (map i P) = 0 := by
  rw [RingHom.mem_ker, funext_iff]
  refine forall_congr' fun z => Eq.congr_left ?_
  rw [eval_map]
  exact eval₂_comp_left (Pi.evalRingHom (fun _ => ℂ) z) _ _ P

private theorem artin_galois_ne_zero_of_mvpoly_poly_lem_2 [Fintype ι] (hθ : Differentiable ℂ θ) {G : MvPolynomial ι ℂ}
    (h : ¬ ∀ z, eval (θ z) G = 0) : ∀ᵐ z, eval (θ z) G ≠ 0 := by
  rw [ae_iff]
  simpa only [ne_eq, not_not] using abs_eq_zero_of_diff_lem_4 (f := fun z => eval (θ z) G)
    (fun z => (AnalyticOnNhd.eval_mvPolynomial G _ trivial).differentiableAt.comp z (hθ z)) fun e => h (congrFun e)

private theorem mvpoly_poly_eq_zero_lem_108 [Fintype ι] (hθ : Differentiable ℂ θ) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℂ K) (x : ι → K),
      ∀ G : MvPolynomial ι ℂ, aeval x G = 0 ↔ ∀ z, eval (θ z) G = 0 := by
  let I := RingHom.ker (eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ)) fun c z => θ z c)
  have mem (G) : G ∈ I ↔ ∀ z, eval (θ z) G = 0 := by rw [artin_galois_iff_of_mvpoly_poly_lem_64, MvPolynomial.map_id]
  have : I.IsPrime := by
    refine ⟨(Ideal.ne_top_iff_one _).2 fun e => by simpa using (mem 1).1 e 0, fun {P Q} e => ?_⟩
    simp only [mem, map_mul, mul_eq_zero] at e ⊢
    by_contra o
    rw [not_or] at o
    obtain ⟨z, h₁, h₂⟩ := ((artin_galois_ne_zero_of_mvpoly_poly_lem_2 hθ o.1).and (artin_galois_ne_zero_of_mvpoly_poly_lem_2 hθ o.2)).exists
    exact (e z).elim h₁ h₂
  let π := (IsScalarTower.toAlgHom ℂ (_ ⧸ I) (FractionRing (_ ⧸ I))).comp (Ideal.Quotient.mkₐ ℂ I)
  refine ⟨_, inferInstance, inferInstance, fun c => π (X c), fun G => ?_⟩
  rw [← comp_aeval_apply, aeval_X_left_apply, ← mem]
  exact (FaithfulSMul.algebraMap_eq_zero_iff (_ ⧸ I) _).trans Ideal.Quotient.eq_zero_iff_mem

private theorem artin_galois_eq_lem_14 {F' : Type} [Field F'] [Algebra L F'] (ρ : MvPolynomial ι L →ₐ[L] F)
    (ρ' : MvPolynomial ι L →ₐ[L] F') (h : RingHom.ker ρ = RingHom.ker ρ') {o : ι} (S : IntermediateField L F)
    (hS : S = .adjoin L (Set.range fun c => ρ (X c) / ρ (X o))) :
    ∃ φ : S →ₐ[L] F', (∀ k P Q, k.1 = ρ P / ρ Q → φ k = ρ' P / ρ' Q) ∧
      ∀ k : S, ∃ PQ : MvPolynomial ι L × MvPolynomial ι L, ρ PQ.2 ≠ 0 ∧ k.1 = ρ PQ.1 / ρ PQ.2 := by
  have : (RingHom.ker ρ).IsPrime := RingHom.ker_isPrime ρ
  let R := MvPolynomial ι L ⧸ RingHom.ker ρ
  let m : R →ₐ[L] F := Ideal.kerLiftAlg ρ
  let m' : R →ₐ[L] F' := (Ideal.kerLiftAlg ρ').comp (Ideal.quotientEquivAlgOfEq L h).toAlgHom
  have hm : Function.Injective m := Ideal.kerLiftAlg_injective ρ
  have hm' : Function.Injective m' :=
    (Ideal.kerLiftAlg_injective ρ').comp (Ideal.quotientEquivAlgOfEq L h).injective
  let a : FractionRing R →ₐ[L] F := IsFractionRing.liftAlgHom hm
  let a' : FractionRing R →ₐ[L] F' := IsFractionRing.liftAlgHom hm'
  let r (P Q : MvPolynomial ι L) : FractionRing R :=
    algebraMap R _ (Ideal.Quotient.mk _ P) / algebraMap R _ (Ideal.Quotient.mk _ Q)
  have ha (P Q) : a (r P Q) = ρ P / ρ Q := by
    simp only [a, r, map_div₀, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
    rfl
  have ha' (P Q) : a' (r P Q) = ρ' P / ρ' Q := by
    simp only [a', r, map_div₀, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
    rfl
  have hle : S ≤ a.fieldRange := by
    rw [hS, IntermediateField.adjoin_le_iff]
    rintro _ ⟨c, rfl⟩
    exact ⟨_, ha _ _⟩
  refine ⟨(a'.comp (AlgEquiv.ofInjectiveField a).symm.toAlgHom).comp (IntermediateField.inclusion hle),
    fun k P Q e => (congrArg a' ((AlgEquiv.symm_apply_eq (AlgEquiv.ofInjectiveField a)).mpr
      (Subtype.ext (e.trans (ha P Q).symm)))).trans (ha' P Q), fun k => ?_⟩
  obtain ⟨t, ht⟩ := hle k.2
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := R) t
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective p
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact ⟨(p, q), fun e => nonZeroDivisors.ne_zero hq (Ideal.Quotient.eq_zero_iff_mem.2 e), ht.symm.trans (ha p q)⟩

private theorem artin_galois_eq_of_mvpoly_poly_lem_368 {K : Type} [Field K] [Algebra ℂ K] {x : Option ι → K} (x₀ : x none ≠ 0)
    (free : ∀ (H : MvPolynomial (Option ι) ℂ) n, H.IsHomogeneous n → aeval x H = 0 → H = 0) :
    AlgebraicIndependent ℂ fun j => x (some j) / x none := by
  have key (G : MvPolynomial ι ℂ) : ∃ (n : ℕ) (H : MvPolynomial (Option ι) ℂ), H.IsHomogeneous n ∧
      aeval (fun o : Option ι => o.elim 1 X) H = G ∧
        aeval x H = x none ^ n * aeval (fun j => x (some j) / x none) G := by
    induction G using MvPolynomial.induction_on with
    | C a => exact ⟨0, C a, isHomogeneous_C _ _, by simp, by simp⟩
    | add P Q hP hQ =>
      obtain ⟨n, H, h₁, h₂, h₃⟩ := hP
      obtain ⟨m, H', k₁, k₂, k₃⟩ := hQ
      refine ⟨n + m, H * X none ^ m + X none ^ n * H',
        (h₁.mul (isHomogeneous_X_pow _ _)).add ((isHomogeneous_X_pow _ _).mul k₁), by simp [← h₂, ← k₂], ?_⟩
      simp only [map_add, map_mul, map_pow, aeval_X, h₃, k₃]
      ring
    | mul_X P j hP =>
      obtain ⟨n, H, h₁, h₂, h₃⟩ := hP
      refine ⟨n + 1, H * X (some j), h₁.mul (isHomogeneous_X _ _), by simp [← h₂], ?_⟩
      simp only [map_mul, aeval_X, h₃]
      field_simp
      ring
  refine algebraicIndependent_iff.2 fun G hG => ?_
  obtain ⟨n, H, h₁, h₂, h₃⟩ := key G
  rw [← h₂, free H n h₁ (by rw [h₃, hG, mul_zero]), map_zero]

end

private theorem mvpoly_poly_ne_zero_lem_188 (hM : M ≠ 0) (h₂ : Even M) (h : MatrixLinearNs1282 τ) :
    ∃ f : Option (Fin g) → CoreArithmeticNs3768 g M, ∀ w : Option (Fin g) → ℂ, (∀ o, w o ≠ 0) →
      ∀ (H : MvPolynomial (Option (Fin g)) ℂ) n, H.IsHomogeneous n →
        (∀ z, eval (fun o => w o * matrixDef_362 M τ z (f o)) H = 0) → H = 0 := by
  obtain ⟨f, free⟩ := MatrixLinearNs122.mvpoly_poly_eq_zero_lem_158 (p := core_arithmetic_nonempty_lem 2 τ) (matrixDef_10 2 τ) (MatrixLinearNs122.abelian_heights_eq_lem_124 h even_two id)
    (fun n Q => witt_subspace_ne_zero_lem_184 g 2 n τ Q h) fun a => Function.ne_iff.1 (polynomial_rings_eq_lem_1196 g τ h a)
  obtain ⟨m, rfl⟩ := h₂.two_dvd
  have m₀ : 0 < m := Nat.pos_of_ne_zero (right_ne_zero_of_mul hM)
  let e (b : MatrixLinearNs1568 (Fin g) 2) : MatrixLinearNs1568 (Fin g) (2 * m) := (fun i => ⟨b.1 i * m, Nat.mul_lt_mul_of_pos_right (b.1 i).2 m₀⟩,
    fun i => ⟨b.2 i * m, Nat.mul_lt_mul_of_pos_right (b.2 i).2 m₀⟩)
  have he (b) : IsConvexMeasureExistsPred2 (e b) = IsConvexMeasureExistsPred2 b := by
    ext i <;> simp only [e, IsConvexMeasureExistsPred2, Nat.cast_mul, mul_div_mul_right _ _ (Nat.cast_ne_zero (R := ℝ).2 m₀.ne')]
  refine ⟨e ∘ f, fun w w₀ H n hH zero => ?_⟩
  let v (o : Option (Fin g)) : ℂ := w o * coreArithmeticDef_2526 (e (f o))
  have v₀ (o) : v o ≠ 0 := mul_ne_zero (w₀ o) (matrix_linear_ne_zero_lem_362 _)
  have k := free (aeval (fun o => C (v o) * X o) H) (1 * n)
    (hH.aeval _ fun o => (isHomogeneous_X _ o).C_mul _) fun a => by
      obtain ⟨d, d₀, hd⟩ := convex_measure_eq_lem_4886 (M := 2 * m) h a
      have z := zero (convex_measure_exists_lem_240 τ a)
      rw [show (fun o => w o * matrixDef_362 (2 * m) τ (convex_measure_exists_lem_240 τ a) ((e ∘ f) o)) =
          d • fun o => v o * core_arithmetic_nonempty_lem 2 τ a (f o) from funext fun o => by
        simp only [Function.comp_apply, hd, v, witt_subspace_ne_zero_lem_248 h, he, Pi.smul_apply, smul_eq_mul]
        ring, mvpoly_poly_eq_lem_864 hH] at z
      rw [← aeval_eq_eval, comp_aeval_apply]
      simpa using (mul_eq_zero.1 z).resolve_left (pow_ne_zero _ d₀)
  have l := congrArg (aeval fun o => (C (v o)⁻¹ * X o : MvPolynomial (Option (Fin g)) ℂ)) k
  rw [comp_aeval_apply, map_zero] at l
  simpa [← mul_assoc, ← C_mul, v₀] using l

theorem artin_galois_prop_of_norm_lem_12 (hM : 0 < M) (h₂ : Even M) {δ : ℕ} (hδ : IsMvpolyPolyPropPred12 hM ρ δ) {s : L →+* ℂ}
    {σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M} {ε : CoreArithmeticNs3768 g M → ℂ} (h : Siegel τ) (hε : ∀ c, ‖ε c‖ = 1)
    (ker : RingHom.ker ρ = mvpolyPolyIdealDef_146 L s τ M σ ε) {k : mvpolyPolyDef_804 hM ρ} {c : ℂ}
    (hc : ∀ᵐ z, mvpolyPolyDef_1036 s τ σ ε ρ (k : F) z = c) : IsAlgebraic L k := by
  have ε₀ (c) : ε c ≠ 0 := norm_ne_zero_iff.1 ((hε c).trans_ne one_ne_zero)
  have hθ : Differentiable ℂ fun z c => ε c * matrixDef_362 M τ z (σ c) :=
    differentiable_pi.2 fun c => (diff_eq_lem_16 h (σ c)).const_mul _
  obtain ⟨K, _, _, x, hx⟩ := mvpoly_poly_eq_zero_lem_108 hθ
  let _ := s.toAlgebra
  let _ : Algebra L K := ((algebraMap ℂ K).comp s).toAlgebra
  have : IsScalarTower L ℂ K := .of_algebraMap_eq' rfl
  have up (P : MvPolynomial (CoreArithmeticNs3768 g M) L) : aeval x (map s P) = aeval x P := aeval_map_algebraMap ℂ x P
  have mem (P) : ρ P = 0 ↔ aeval x (map s P) = 0 := by
    rw [← RingHom.mem_ker, ker, hx]
    exact artin_galois_iff_of_mvpoly_poly_lem_64 (θ := fun z c => ε c * matrixDef_362 M τ z (σ c))
  obtain ⟨φ, hφ, rep⟩ := artin_galois_eq_lem_14 ρ (aeval x) (Ideal.ext fun P => (mem P).trans (up P).congr_left)
    (mvpolyPolyDef_804 hM ρ) rfl
  have x₀ (b) : x b ≠ 0 := fun e => convex_measure_ne_zero_lem_208 h (σ b) (funext fun z => by
    simpa [ε₀] using (hx (X b)).1 ((aeval_X _ _).trans e) z)
  have value : φ k = algebraMap ℂ K c := by
    obtain ⟨p, q⟩ := (rep k).choose_spec
    have q₀ := mt (mem _).2 p
    have e : aeval x (map s (rep k).choose.1 - C c * map s (rep k).choose.2) = 0 := by
      by_contra n
      obtain ⟨z, ⟨z₁, z₂⟩, z₃⟩ :=
        (((artin_galois_ne_zero_of_mvpoly_poly_lem_2 hθ (mt (hx _).2 n)).and (artin_galois_ne_zero_of_mvpoly_poly_lem_2 hθ (mt (hx _).2 q₀))).and hc).exists
      rw [mvpolyPolyDef_1036, dite_eq_left (rep k), mvpolyPolyDef_88, mvpolyPolyDef_88, ← eval_map, ← eval_map,
        div_eq_iff z₂] at z₃
      exact z₁ (by rw [map_sub, map_mul, eval_C, z₃, sub_self])
    rw [map_sub, map_mul, aeval_C, sub_eq_zero] at e
    rw [hφ k _ _ q, ← up, ← up, e, mul_div_cancel_right₀ _ q₀]
  obtain ⟨f, free⟩ := mvpoly_poly_ne_zero_lem_188 hM.ne' h₂ h
  have ind := artin_galois_eq_of_mvpoly_poly_lem_368 (x := fun o => x (σ.symm (f o))) (x₀ _) fun H n hH e =>
    free (fun o => ε (σ.symm (f o))) (fun o => ε₀ _) H n hH fun z => by
      simpa [eval_rename, Function.comp_def] using
        (hx (rename (fun o => σ.symm (f o)) H)).1 ((aeval_rename _ _ _).trans e) z
  let a (j : Fin (g + 1)) : CoreArithmeticNs3768 g M → L := Pi.single (σ.symm (f (finSuccEquiv g j))) 1
  have ratio (j) : φ (mvpolyPolyDef_894 hM ρ (a j)) = x (σ.symm (f (finSuccEquiv g j))) / x (IsMatrixLinearLtPred38 hM) := by
    rw [← aeval_X (R := L) x, ← aeval_X (R := L) x (IsMatrixLinearLtPred38 hM)]
    refine hφ _ _ _ ?_
    simp [mvpolyPolyDef_894, a, Pi.single_apply, apply_ite, IsDiffMatrixMatrixEventuallyPred]
  let u (j : Fin g) : mvpolyPolyDef_804 hM ρ := mvpolyPolyDef_894 hM ρ (a j.succ) / mvpolyPolyDef_894 hM ρ (a 0)
  have hu : φ ∘ u = fun j => x (σ.symm (f (some j))) / x (σ.symm (f none)) := funext fun j => by
    simp only [Function.comp_apply, u, map_div₀, ratio, finSuccEquiv_zero, finSuccEquiv_succ,
      div_div_div_cancel_right₀ (x₀ _)]
  have : IsScalarTower L L (mvpolyPolyDef_804 hM ρ) := .of_algebraMap_eq fun _ => rfl
  obtain ⟨fin, -⟩ := hδ L (mvpolyPolyDef_804 hM ρ) a (by simp [IntermediateField.adjoin_univ])
    (.of_comp φ (hu ▸ ind.restrictScalars s.injective))
  rw [← isAlgebraic_algHom_iff φ φ.injective, value]
  refine IsAlgebraic.algebraMap (by_contra fun t => ?_)
  have both : AlgebraicIndependent L (Sum.elim u fun _ : Unit => k) := by
    refine .of_comp φ ?_
    convert ((algebraicIndependent_unique_type_iff (x := fun _ : Unit => c)).2 t).sumElim_comp ind using 1
    rw [Sum.comp_elim, hu]
    exact congrArg _ (funext fun _ => value)
  have tr := both.transcendental_adjoin (s := Set.range .inl) (i := .inr ()) (by simp)
  rw [← Set.range_comp, Sum.elim_comp_inl] at tr
  exact tr (IntermediateField.isAlgebraic_adjoin_iff.1 (.of_finite _ _))

theorem artin_galois_mem_of_ideal_lem_2 (hM : 0 < M) {i : L →+* ℂ} (h : Siegel τ) (ker : IsMvpolyPolyPropPred40 L i τ M F ρ)
    (artin_galois_prop_of_submodule_lem_10 : Ideal.map (map i) (mvpolyPolyIdealDef_176 L i τ M) = mvpolyPolyIdealDef_176 ℂ (RingHom.id ℂ) τ M)
    {k : mvpolyPolyDef_804 hM ρ} (hk : IsAlgebraic L k) : k ∈ Set.range (algebraMap L (mvpolyPolyDef_804 hM ρ)) := by
  obtain ⟨K, _, _, x, hx⟩ := mvpoly_poly_eq_zero_lem_108 (θ := matrixDef_362 M τ)
    (differentiable_pi.2 (diff_eq_lem_16 h))
  let _ := i.toAlgebra
  let _ : Algebra L K := ((algebraMap ℂ K).comp i).toAlgebra
  have : IsScalarTower L ℂ K := .of_algebraMap_eq' rfl
  have up (P : MvPolynomial (CoreArithmeticNs3768 g M) L) : aeval x (map i P) = aeval x P := aeval_map_algebraMap ℂ x P
  have mem (P) : ρ P = 0 ↔ aeval x (map i P) = 0 := by
    rw [← RingHom.mem_ker, ker, hx]
    exact artin_galois_iff_of_mvpoly_poly_lem_64 (θ := matrixDef_362 M τ)
  obtain ⟨φ, hφ, rep⟩ := artin_galois_eq_lem_14 ρ (aeval x) (Ideal.ext fun P => (mem P).trans (up P).congr_left)
    (mvpolyPolyDef_804 hM ρ) rfl
  obtain ⟨⟨P, Q⟩, p, q⟩ := rep k
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one ℂ (φ k) (IsAlgClosed.degree_eq_one_of_irreducible ℂ
    (minpoly.irreducible ((hk.algHom φ).tower_top ℂ).isIntegral))
  rw [hφ k _ _ q, ← up, ← up, eq_div_iff (mt (mem _).2 p)] at hc
  obtain ⟨a, ha⟩ := matrix_linear_exists_of_mvpoly_poly_lem_14 i (I := mvpolyPolyIdealDef_176 L i τ M) (P := P) (Q := Q) (c := c) (by
    rw [artin_galois_prop_of_submodule_lem_10]
    refine (artin_galois_iff_of_mvpoly_poly_lem_64 (θ := matrixDef_362 M τ)).2 ?_
    rw [MvPolynomial.map_id, ← hx, map_sub, map_mul, aeval_C, hc, sub_self])
  rw [← ker, RingHom.mem_ker, map_sub, map_mul, sub_eq_zero] at ha
  refine ⟨a, Subtype.ext ?_⟩
  rw [q, ha, mul_div_cancel_right₀ _ p]
  exact (ρ.commutes a).symm

end CoreArithmeticNs2522
