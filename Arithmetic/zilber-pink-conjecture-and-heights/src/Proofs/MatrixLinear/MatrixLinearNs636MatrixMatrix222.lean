import Proofs.MatrixLinear.MatrixLinearNs636ProdMemMatrix
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs826.MatrixLinearNs636
open Matrix Filter Topology PureShimura.L Polynomial
variable {D : PolynomialRingsNs280} {U : MatrixLinearNs1520 D.n} {F K : Type} [Field F] [CommRing K] [Algebra ℚ F] [Algebra F K] [Algebra ℚ K] {π : CoreArithmeticNs1920 D.n F}
  {α : CoreArithmeticNs1920 D.n ℚ} {y : IsPolynomialRingsEqPred490 D.n ℝ} {x : IsPolynomialRingsEqPred490 D.n ℚ}

theorem matrixMatrixDef_222 (q : ℚ) : algebraMap F K (algebraMap ℚ F q) = algebraMap ℚ K q :=
  DFunLike.congr_fun (Subsingleton.elim ((algebraMap F K).comp (algebraMap ℚ F)) (algebraMap ℚ K)) q
theorem submodule_matrix_mem_lem_20 (a : CoreArithmeticNs1920 D.n ℚ) : (algebraMap F K).mapMatrix (mvpolyPolyMvpolyDef_106 F a) = mvpolyPolyMvpolyDef_106 K a := Matrix.ext fun _ _ => matrixMatrixDef_222 _
theorem IsMatrixLinearLePred72 (h : ∀ x, π *ᵥ x ∈ Submodule.span F ((algebraMap ℚ F ∘ ·) '' (U : Set (IsPolynomialRingsEqPred490 D.n ℚ)))) (W : Submodule K (IsPolynomialRingsEqPred490 D.n K))
    (hW : ∀ x ∈ U, algebraMap ℚ K ∘ x ∈ W) : ∀ x, (algebraMap F K).mapMatrix π *ᵥ x ∈ W :=
  top (W.comap (mulVecLin _)) (algebraMap F K) fun x => by
    show (algebraMap F K).mapMatrix π *ᵥ (algebraMap F K ∘ x) ∈ W
    rw [sum_eq_lem_322]
    refine Submodule.span_le (p := (W.restrictScalars F).comap ((Algebra.linearMap F K).compLeft _)) |>.2 ?_ (h x)
    rintro _ ⟨z, hz, rfl⟩
    show algebraMap F K ∘ algebraMap ℚ F ∘ z ∈ W
    rw [show algebraMap F K ∘ algebraMap ℚ F ∘ z = algebraMap ℚ K ∘ z from funext fun _ => matrixMatrixDef_222 _]
    exact hW z hz
theorem matrix_linear_eq_lem_5128 (h : MatrixLinearNs2678 D α y x) : ∃ P : ℚ[X], α = aeval (ad D.L ℚ x) P := by
  have := h.2.2.2.2.le (Algebra.self_mem_adjoin_singleton ℚ α)
  rw [Algebra.adjoin_singleton_eq_range_aeval] at this
  exact this.imp fun _ => Eq.symm
theorem matrix_linear_eq_lem_10436 (h : MatrixLinearNs2678 D α y x) : ∃ P : ℚ[X], ad D.L ℚ x = aeval α P := by
  have := h.2.2.2.2.ge (Algebra.self_mem_adjoin_singleton ℚ _)
  rw [Algebra.adjoin_singleton_eq_range_aeval] at this
  exact this.imp fun _ => Eq.symm
theorem integrable_prime_eq_zero_lem_2 {c} (h : c ∈ MatrixLinearNs6 D K) (P : ℚ[X]) : aeval c P ∈ MatrixLinearNs6 D K :=
  Algebra.adjoin_le (S := (MatrixLinearNs6 D K).restrictScalars ℚ) (Set.singleton_subset_iff.2 h) (aeval_mem_adjoin_singleton ℚ c)
theorem core_arithmetic_mem_lem_864 (h : MatrixLinearNs2678 D α y x) : mvpolyPolyMvpolyDef_106 K α ∈ MatrixLinearNs6 D K := by
  obtain ⟨P, rfl⟩ := matrix_linear_eq_lem_5128 h
  rw [← aeval_algHom_apply, matrix_linear_mem_lem_1034]
  exact integrable_prime_eq_zero_lem_2 (matrix_linear_mem_lem_1954 _) P
theorem matrix_linear_eq_of_mvpoly_poly_lem_274 {p c c' : CoreArithmeticNs1920 D.n K} (ψ χ : CoreArithmeticNs1920 D.n K →ₗ[K] CoreArithmeticNs1920 D.n K) (h : ∀ m, ψ (p * c ^ m) = χ (p * c' ^ m)) (P : ℚ[X]) :
    ψ (p * aeval c P) = χ (p * aeval c' P) := by
  induction P using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add, mul_add, ha, hb]
  | monomial m a => simp only [aeval_monomial, ← Algebra.smul_def, mul_smul_comm, LinearMap.map_smul_of_tower, h]

theorem matrix_linear_eq_lem_4822 (el : IsAbsExistsPred82) (primeDef_224 : IsMatrixLinearLePred110) : IsFinrankInjEqZeroPred := by
  intro D U F K _ _ _ _ _ π t s h1 h2 c hc S hS O hO p 𝒜 B
  have cF : LinearRecurrenceNs142 π := ⟨h1, fun x => (h2 x).1, fun x => (h2 x).2.1⟩
  have IsTensorLiouvilleLePred : LinearRecurrenceNs142 p := cF.map (algebraMap F K)
  have G : ∀ W : Submodule K (IsPolynomialRingsEqPred490 D.n K), (∀ x ∈ W, ∀ y ∈ W, ad D.L K x *ᵥ y ∈ W) → (∀ α ∈ 𝒜, ∀ y ∈ S, ∀ x, MatrixLinearNs2678 D α y x →
      algebraMap ℚ K ∘ x ∈ W) → ∀ x, p *ᵥ x ∈ W := fun W a b => IsMatrixLinearLePred72 (fun x => (h2 x).2.2) W
    (gen el t s hc hS hO W a fun α y hy x e o => b α ⟨⟨y, hy, x, e⟩, o⟩ y hy x e)
  refine ⟨fun z az hz zp => ?_, fun ℰ δ δ' ρ h_eq_hyp_8010 mδ nd hρ tr => ?_⟩
  · have mvpolyPolyDef_1280 := (isUnit_iff_isUnit_det _).2 az.1
    have := G (LinearMap.eqLocus (mulVecLin (z * p)) (mulVecLin p)) (fun x a y b => ?_) fun α a y _ x e => inj_eq_lem_48 (D := D) ?_
    · refine mulVec_injective (funext fun x => ?_)
      have : (z * p) *ᵥ p *ᵥ x = p *ᵥ p *ᵥ x := this x
      rwa [mulVec_mulVec, mulVec_mulVec, mul_assoc, IsTensorLiouvilleLePred.id] at this
    · have a : (z * p) *ᵥ x = p *ᵥ x := a
      have b : (z * p) *ᵥ y = p *ᵥ y := b
      show (z * p) *ᵥ _ = p *ᵥ _
      rw [← mulVec_mulVec] at a b ⊢
      rw [IsTensorLiouvilleLePred.matrix_linear_le_of_matrix_lem_2, MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 az.2, a, b]
    · obtain ⟨P, hP⟩ := matrix_linear_eq_lem_10436 e
      have m := core_arithmetic_mem_lem_864 (K := K) e
      have := matrix_linear_eq_of_mvpoly_poly_lem_274 (p := p) (c := mvpolyPolyMvpolyDef_106 K α) (c' := mvpolyPolyMvpolyDef_106 K α) (LinearMap.mulLeft K z) (LinearMap.mulRight K z) (fun k => by
        show z * _ = _ * z
        induction k with
        | zero => rw [pow_zero, mul_one, zp]
        | succ k ih => rw [pow_succ', IsTensorLiouvilleLePred.mul m, ← mul_assoc, show z * (p * mvpolyPolyMvpolyDef_106 K α) = p * mvpolyPolyMvpolyDef_106 K α * z from hz α a, mul_assoc, ih, ← mul_assoc]) P
      rw [aeval_algHom_apply, ← hP, matrix_linear_mem_lem_1034, IsTensorLiouvilleLePred.l] at this
      show ad D.L K ((z * p) *ᵥ _) = ad D.L K (p *ᵥ _)
      rw [← mulVec_mulVec]
      exact mvpolyPolyDef_1280.mul_right_cancel ((az.2 _).symm.trans this)
  rcases Nat.eq_zero_or_pos D.n with n0 | n0
  · haveI : IsEmpty (Fin D.n) := by rw [n0]; infer_instance
    exact ⟨1, ⟨by simp, fun _ => Subsingleton.elim _ _⟩, Subsingleton.elim _ _, Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
  let ι := {w : List (CoreArithmeticNs1920 D.n ℚ) // (∀ α ∈ w, α ∈ 𝒜) ∧ w.length ≤ D.n ^ 2}
  have submodule_eq_lem_196 : ∀ w : List (CoreArithmeticNs1920 D.n ℚ), (∀ α ∈ w, α ∈ 𝒜) → mvpolyPolyMvpolyDef_106 F w.prod ∈ MatrixLinearNs6 D F := fun w a => by
    rw [map_list_prod]
    exact list_prod_mem fun b hb => by
      obtain ⟨α, m, rfl⟩ := List.mem_map.1 hb
      obtain ⟨⟨y, -, x, e⟩, -⟩ := a α m
      exact core_arithmetic_mem_lem_864 e
  have rc : ∀ α ∈ 𝒜, ∃ c ∈ MatrixLinearNs6 D K, ρ α = p * c := fun α a => by
    obtain ⟨y, hy, x, e⟩ := a.1
    obtain ⟨x', h⟩ := hρ α a y hy x e
    obtain ⟨P, hP⟩ := matrix_linear_eq_lem_5128 e
    exact ⟨_, integrable_prime_eq_zero_lem_2 (matrix_linear_mem_lem_1954 x') P, (h P).1 hP⟩
  have core_arithmetic_iff_lem_702 : ∀ w : List (CoreArithmeticNs1920 D.n ℚ), (∀ α ∈ w, α ∈ 𝒜) → ∃ c ∈ MatrixLinearNs6 D K, p * (w.map ρ).prod = p * c := fun w => by
    induction w with
    | nil => exact fun _ => ⟨1, one_mem _, rfl⟩
    | cons α w ih =>
      intro a
      obtain ⟨c, c1, c2⟩ := rc α (a α List.mem_cons_self)
      obtain ⟨d, d1, d2⟩ := ih fun y hy => a y (List.mem_cons_of_mem _ hy)
      exact ⟨c * d, mul_mem c1 d1, by
        rw [List.map_cons, List.prod_cons, c2, ← mul_assoc, ← mul_assoc, IsTensorLiouvilleLePred.id, mul_assoc, IsTensorLiouvilleLePred.mul c1, d2, ← IsTensorLiouvilleLePred.mul c1]⟩
  let a := fun w : List (CoreArithmeticNs1920 D.n ℚ) => π * mvpolyPolyMvpolyDef_106 F w.prod
  let a' := fun w : List (CoreArithmeticNs1920 D.n ℚ) => p * (w.map ρ).prod
  have am : ∀ w v, (∀ α ∈ w, α ∈ 𝒜) → a w * a v = a (w ++ v) ∧ a' w * a' v = a' (w ++ v) := fun w v m =>
    ⟨by simp only [a]; rw [List.prod_append, map_mul, cF.mul (submodule_eq_lem_196 w m)], by
      obtain ⟨c, c1, c2⟩ := core_arithmetic_iff_lem_702 w m
      simp only [a']
      rw [List.map_append, List.prod_append, ← mul_assoc p, c2, ← IsTensorLiouvilleLePred.mul c1, mul_assoc]⟩
  have red : ∀ B₁ ≤ MatrixLinearNs6 D F, (∀ x, ad D.L F (π *ᵥ x) ∈ B₁) → ∀ c ∈ MatrixLinearNs6 D F, ∃ b ∈ B₁, π * b = π * c := fun B₁ le h c hc =>
    cF.propIndicator ((Subalgebra.toSubmodule B₁).map (LinearMap.mulLeft F π)) ⟨1, one_mem B₁, mul_one π⟩
      (fun x => ⟨_, h x, by rw [← cF.l]; exact (mul_assoc _ _ _).symm.trans (congrArg (· * _) h1)⟩)
      (fun _ _ _ _ ⟨u, u1, core_arithmetic_eq_lem_20322⟩ ⟨v, v1, v2⟩ => ⟨u * v, B₁.mul_mem u1 v1, by rw [← core_arithmetic_eq_lem_20322, ← v2]; exact cF.mul (le u1) v⟩) hc
  have sp : ∀ c ∈ MatrixLinearNs6 D F, π * c ∈ Submodule.span F (Set.range fun w : ι => a w.1) := fun c m => by
    obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := red (Algebra.adjoin F (mvpolyPolyMvpolyDef_106 F '' 𝒜)) (Algebra.adjoin_le (by
      rintro _ ⟨α, ⟨⟨y, -, x, e⟩, -⟩, rfl⟩; exact core_arithmetic_mem_lem_864 e)) (IsMatrixLinearLePred72 (K := F) (fun x => (h2 x).2.2)
        ((Subalgebra.toSubmodule (Algebra.adjoin F (mvpolyPolyMvpolyDef_106 F '' 𝒜))).comap (matrixDef_478 D.L F)) (gen el t s hc hS hO _ (fun x hx y hy => by
          show ad D.L F _ ∈ Algebra.adjoin F (mvpolyPolyMvpolyDef_106 F '' 𝒜)
          rw [matrix_linear_eq_lem_4996]; exact sub_mem (mul_mem hx hy) (mul_mem hy hx)) fun α y hy x e o => by
          show ad D.L F _ ∈ Algebra.adjoin F (mvpolyPolyMvpolyDef_106 F '' 𝒜)
          rw [← matrix_linear_mem_lem_1034]
          exact matrix_linear_mem_lem_2752 _ (fun b k => by
            rw [show b = α from k]
            exact Algebra.subset_adjoin (Set.mem_image_of_mem _ (show α ∈ 𝒜 from ⟨⟨y, hy, x, e⟩, o⟩)))
            (e.2.2.2.2.ge (Algebra.self_mem_adjoin_singleton ℚ _)))) c m
    rw [← polynomial_rings_eq_lem_4406]
    refine Submodule.span_le (p := (Submodule.span F (Set.range fun w : ι => a w.1)).comap (LinearMap.mulLeft F π)) |>.2 ?_ (prod_mem_of_matrix_sum_lem _ _ mvpoly_poly_eq_lem_1986)
    rintro _ ⟨w, abelianHeightsDef_260, complexAnalyticDef_38, rfl⟩
    rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, ← sq] at complexAnalyticDef_38
    exact Submodule.subset_span ⟨⟨w, abelianHeightsDef_260, complexAnalyticDef_38⟩, congrArg (π * ·) (map_list_prod (mvpolyPolyMvpolyDef_106 F) w)⟩
  have discrDef_14 : mvpolyPolyMvpolyDef_106 F δ ∈ MatrixLinearNs6 D F := matrix_linear_mem_lem_2752 _ (by rintro _ ⟨x, -, rfl⟩; rw [matrix_linear_mem_lem_1034]; exact matrix_linear_mem_lem_1954 _) mδ
  obtain ⟨⟨η, h_norm_le_hyp_56⟩, h_norm_le_hyp_86⟩ := (LinearMap.injective_iff_surjective (f := LinearMap.mulLeft F (⟨_, discrDef_14⟩ : MatrixLinearNs6 D F))).1
    (fun u v e => Subtype.ext ((h_eq_hyp_8010.map (mvpolyPolyMvpolyDef_106 F)).mul_left_cancel (congrArg Subtype.val e))) 1
  replace h_norm_le_hyp_86 : mvpolyPolyMvpolyDef_106 F δ * η = 1 := congrArg Subtype.val h_norm_le_hyp_86
  have IsMatrixPrimeNormExistsPred4 : B ≤ MatrixLinearNs6 D F := Algebra.adjoin_le (by rintro _ ⟨x, rfl⟩; exact matrix_linear_mem_lem_1954 _)
  let matrixDef_876 := Submodule.span K (Set.range fun w : ι => (a w.1).map (algebraMap F K))
  have linear_recurrence_eq_lem_486 : ∀ c ∈ MatrixLinearNs6 D F, (algebraMap F K).mapMatrix (π * c) ∈ matrixDef_876 := fun c m =>
    Submodule.span_le (p := (matrixDef_876.restrictScalars F).comap (Algebra.ofId F K).mapMatrix.toLinearMap) |>.2
      (by rintro _ ⟨w, rfl⟩; exact Submodule.subset_span (R := K) ⟨w, rfl⟩) (sp c m)
  have linear_recurrence_eq_lem_500 : matrixDef_876 * matrixDef_876 ≤ matrixDef_876 := by
    rw [Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨w, rfl⟩, _, ⟨v, rfl⟩, rfl⟩
    have := linear_recurrence_eq_lem_486 _ (mul_mem (submodule_eq_lem_196 w.1 w.2.1) (submodule_eq_lem_196 v.1 v.2.1))
    rwa [cF.mul (submodule_eq_lem_196 w.1 w.2.1), map_mul] at this
  have linear_recurrence_eq_lem_320 : ∀ c ∈ MatrixLinearNs6 D K, p * c ∈ matrixDef_876 := fun c m => IsTensorLiouvilleLePred.propIndicator matrixDef_876 (by simpa using linear_recurrence_eq_lem_486 1 (one_mem _))
    (top (matrixDef_876.comap (LinearMap.mulLeft K p ∘ₗ matrixDef_478 D.L K)) (algebraMap F K) fun x => by
      have := linear_recurrence_eq_lem_486 _ (matrix_linear_mem_lem_1954 x)
      rwa [map_mul, matrix_sum_eq_lem_132] at this) (fun _ _ _ _ u v => linear_recurrence_eq_lem_500 (Submodule.mul_mem_mul u v)) m
  have core_arithmetic_eq_lem_2118 : ∀ ε ∈ ℰ, ∀ w : List (CoreArithmeticNs1920 D.n ℚ), (∀ α ∈ w, α ∈ 𝒜) → w.length ≤ 3 * D.n ^ 2 →
      (ε.map (algebraMap F K) * δ' * a' w).trace = algebraMap F K (ε * mvpolyPolyMvpolyDef_106 F δ * a w).trace := fun ε m w u v => by
    have := tr ε m w u v
    rwa [show (δ * w.prod).map (algebraMap ℚ F) = mvpolyPolyMvpolyDef_106 F δ * mvpolyPolyMvpolyDef_106 F w.prod from map_mul (mvpolyPolyMvpolyDef_106 F) _ _, mul_assoc _ p, ← mul_assoc (ε * π),
      mul_assoc ε π, cF.polynomialRingsDef_124 discrDef_14, ← mul_assoc ε, mul_assoc _ π] at this
  obtain ⟨ψ, polynomial_rings_eq_lem_7434, norm_abs_exists_lem_14⟩ := primeDef_224 F K ι (ℰ × ι) D.n (fun w => a w.1) (fun w => a' w.1) (fun m => m.1.1 * mvpolyPolyMvpolyDef_106 F δ * a m.2.1)
    (fun m => m.1.1.map (algebraMap F K) * δ' * a' m.2.1)
    (fun w v => by rw [← cF.mul (submodule_eq_lem_196 w.1 w.2.1)]; exact sp _ (mul_mem (submodule_eq_lem_196 w.1 w.2.1) (submodule_eq_lem_196 v.1 v.2.1))) (fun b hb h => by
      obtain ⟨b, mvpoly_poly_eq_lem_1986, rfl⟩ := Submodule.span_le (p := (Subalgebra.toSubmodule B).map (LinearMap.mulLeft F π)) |>.2 (by
        rintro _ ⟨w, rfl⟩; exact red B IsMatrixPrimeNormExistsPred4 (fun x => Algebra.subset_adjoin ⟨x, rfl⟩) _ (submodule_eq_lem_196 w.1 w.2.1)) hb
      refine nd b mvpoly_poly_eq_lem_1986 fun ε m b' m' => ?_
      have : (ε * mvpolyPolyMvpolyDef_106 F δ * (π * (η * b')) * (π * b)).trace = 0 := Submodule.span_le (p := LinearMap.ker (traceLinearMap _ F F ∘ₗ
        LinearMap.mulRight F (π * b) ∘ₗ LinearMap.mulLeft F (ε * mvpolyPolyMvpolyDef_106 F δ))) |>.2 (by rintro _ ⟨w, rfl⟩; exact h (⟨ε, m⟩, w))
        (sp _ (mul_mem h_norm_le_hyp_56 (IsMatrixPrimeNormExistsPred4 m')))
      rwa [mul_assoc, ← cF.mul (mul_mem h_norm_le_hyp_56 (IsMatrixPrimeNormExistsPred4 m')), ← mul_assoc, mul_assoc ε, ← cF.polynomialRingsDef_124 discrDef_14, ← mul_assoc, ← mul_assoc, mul_assoc ε,
        mul_assoc π, h_norm_le_hyp_86, mul_one] at this)
    (fun w => by obtain ⟨c, c1, c2⟩ := core_arithmetic_iff_lem_702 w.1 w.2.1; exact (congrArg (· ∈ matrixDef_876) c2).mpr (linear_recurrence_eq_lem_320 c c1)) fun ⟨ε, u⟩ w v => by
      have core_arithmetic_eq_lem_20322 := u.2.2
      have complexAnalyticDef_38 := w.2.2
      have v2 := v.2.2
      simp only [mul_assoc _ (a u.1), mul_assoc _ (a' u.1), (am _ _ w.2.1).1, (am _ _ w.2.1).2, (am _ _ u.2.1).1, (am _ _ u.2.1).2]
      exact ⟨core_arithmetic_eq_lem_2118 _ ε.2 _ (List.forall_mem_append.2 ⟨u.2.1, w.2.1⟩) (by rw [List.length_append]; omega), core_arithmetic_eq_lem_2118 _ ε.2 _
        (List.forall_mem_append.2 ⟨u.2.1, List.forall_mem_append.2 ⟨w.2.1, v.2.1⟩⟩) (by simp only [List.length_append]; omega)⟩
  have q0 : ψ p = p := by simpa [a, a'] using polynomial_rings_eq_lem_7434 ⟨[], by simp, Nat.zero_le _⟩
  have witt_subspace_eq_lem_336 : ∀ α ∈ 𝒜, ψ (p * mvpolyPolyMvpolyDef_106 K α) = ρ α := fun α m => by
    obtain ⟨c, -, c2⟩ := rc α m
    have : ψ ((algebraMap F K).mapMatrix (π * mvpolyPolyMvpolyDef_106 F [α].prod)) = p * ([α].map ρ).prod :=
      polynomial_rings_eq_lem_7434 ⟨[α], by simpa using m, Nat.one_le_pow _ _ n0⟩
    rwa [map_mul, submodule_matrix_mem_lem_20, List.map_singleton, List.prod_singleton, List.prod_singleton, c2, ← mul_assoc, IsTensorLiouvilleLePred.id, ← c2] at this
  have core_arithmetic_exists_lem_182 : ∀ c ∈ MatrixLinearNs6 D K, ∀ d ∈ MatrixLinearNs6 D K, ψ (p * c * (p * d)) = ψ (p * c) * ψ (p * d) := fun c u d v => norm_abs_exists_lem_14 _ (linear_recurrence_eq_lem_320 c u) _ (linear_recurrence_eq_lem_320 d v)
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4⟩ := polynomial_rings_eq_lem_90 IsTensorLiouvilleLePred ψ q0 core_arithmetic_exists_lem_182 fun x => by
    obtain ⟨x', h⟩ := G ((LinearMap.range (matrixDef_478 D.L K ∘ₗ mulVecLin p)).comap (ψ.toLinearMap ∘ₗ matrixDef_478 D.L K ∘ₗ mulVecLin p))
      (fun x ⟨x', u⟩ y ⟨y', v⟩ => ⟨ad D.L K x' *ᵥ y', by
        have u : ad D.L K (p *ᵥ x') = ψ (ad D.L K (p *ᵥ x)) := u
        have v : ad D.L K (p *ᵥ y') = ψ (ad D.L K (p *ᵥ y)) := v
        show ad D.L K (p *ᵥ _) = ψ (ad D.L K (p *ᵥ _))
        rw [IsTensorLiouvilleLePred.matrix_linear_le_of_matrix_lem_2, IsTensorLiouvilleLePred.matrix_linear_le_of_matrix_lem_2, matrix_linear_eq_lem_4996, matrix_linear_eq_lem_4996, u, v, map_sub, ← IsTensorLiouvilleLePred.l, ← IsTensorLiouvilleLePred.l, core_arithmetic_exists_lem_182 _ (matrix_linear_mem_lem_1954 x) _ (matrix_linear_mem_lem_1954 y), core_arithmetic_exists_lem_182 _ (matrix_linear_mem_lem_1954 y) _ (matrix_linear_mem_lem_1954 x)]⟩)
      (fun α m y hy x e => by
        obtain ⟨x', h⟩ := hρ α m y hy x e
        obtain ⟨P, hP⟩ := matrix_linear_eq_lem_10436 e
        obtain ⟨c, c1, c2⟩ := rc α m
        have := matrix_linear_eq_of_mvpoly_poly_lem_274 (p := p) (c := mvpolyPolyMvpolyDef_106 K α) (c' := ρ α) ψ.toLinearMap LinearMap.id (fun k => by
          show ψ _ = p * _
          induction k with
          | zero => rw [pow_zero, pow_zero, mul_one, q0]
          | succ k ih =>
            rw [pow_succ, IsTensorLiouvilleLePred.mul (pow_mem (core_arithmetic_mem_lem_864 e) k), core_arithmetic_exists_lem_182 _ (pow_mem (core_arithmetic_mem_lem_864 e) k) _ (core_arithmetic_mem_lem_864 e), ih, witt_subspace_eq_lem_336 α m, pow_succ, mul_assoc]) P
        rw [aeval_algHom_apply, ← hP, matrix_linear_mem_lem_1034, ← (h P).2 hP, IsTensorLiouvilleLePred.l, IsTensorLiouvilleLePred.l] at this
        exact ⟨x', this.symm⟩) x
    have h : ad D.L K (p *ᵥ x') = ψ (ad D.L K (p *ᵥ p *ᵥ x)) := h
    rw [mulVec_mulVec, IsTensorLiouvilleLePred.id] at h
    exact ⟨x', h.symm⟩
  refine ⟨u, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, fun α m => ?_⟩
  obtain ⟨y, -, x, e⟩ := m.1
  rw [← witt_subspace_eq_lem_336 α m, u4 _ (core_arithmetic_mem_lem_864 e), ← mul_assoc]; rfl

end PureShimura.MatrixLinearNs826.MatrixLinearNs636
