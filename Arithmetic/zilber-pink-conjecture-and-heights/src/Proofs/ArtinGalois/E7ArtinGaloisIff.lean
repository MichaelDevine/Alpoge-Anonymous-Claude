import Proofs.LinearRecurrence.E7MatrixLinearNs332
import Proofs.MatrixLinear.MatrixLinearNs160CardAbsLe
import Proofs.MatrixLinear.AAbsPred2

set_option autoImplicit false
noncomputable section
namespace PureShimura.E7
open Matrix Complex PureShimura.L PureShimura.PolynomialRingsNs606 PureShimura.E.MatrixLinearNs1048 PureShimura.Top.U Module Filter Topology PureShimura.MatrixLinearNs806 MvPolynomial
open PureShimura.E.MatrixLinearNs1720 hiding matrix_sum_eq_lem_132 sum_eq_lem_322
open scoped PureShimura.E.MatrixLinearNs1720
open E (AlgClosureLoc10 CoreArithmeticNs92 ArtinGaloisNs2082 core_arithmetic_eq_lem_218 CoreArithmeticNs1252)
open scoped IntermediateField
variable {l : ℕ} [Fact l.Prime] {D : PolynomialRingsNs280} {x y : IsPolynomialRingsEqPred490 D.n ℝ} {k : AlgClosureLoc10} {S : WittSubspaceNs1120} {C : D.LinearRecurrenceNs6} {U 𝔱 : MatrixLinearNs1520 D.n} {ε : CoreArithmeticNs1920 D.n (IsAbsIffPred30 l)}
  {g : CoreArithmeticNs1920 D.n ℚ_[l]}
omit [Fact l.Prime] in
theorem artin_galois_iff_lem_122 (c : D.cen 𝔱 = 𝔱) {z} (u : z ∈ matrixLinearDef_666 𝔱) : ∀ a ∈ 𝔱, CoreArithmeticNs3214 D z a := fun a v =>
  matrix_linear_iff_lem_1038.1 (c.symm ▸ submodule_iff_lem_144 v : matrix_linear_prop_of_prime_lem_26 a ∈ matrixLinearDef_666 (D.cen 𝔱)) z u
omit [Fact l.Prime] in
theorem artin_galois_iff_lem_836 (val_fld_3436 : F.MatrixLinearNs2856) {δ : CoreArithmeticNs1920 D.n ℚ} (h : D.ConvexMeasureNs1540 𝔱 x) (c : D.cen 𝔱 = 𝔱) (f : ∀ a, a ∈ 𝔱 ↔ δ *ᵥ a = a) :
    ∀ z ∈ D.X, W.coreArithmeticDef_224 δ z = z ↔ z = x := by
  have a : ∀ z, W.coreArithmeticDef_224 δ z = z ↔ z ∈ matrixLinearDef_666 𝔱 := fun z => ⟨fun e => matrix_linear_iff_lem_1258.2 fun φ => (f _).2 ((matrix_iff_lem_134 φ δ z).symm.trans
    (congrArg _ e)), fun u => (submodule_iff_lem_198 (W := LinearMap.eqLocus (submoduleMatrixMatrixDef_2 δ).mulVecLin LinearMap.id)).2 (fun b v =>
      (matrix_eq_lem_1592 δ b).trans (congrArg matrix_linear_prop_of_prime_lem_26 ((f b).1 v))) u⟩
  have b : ∀ z ∈ matrixLinearDef_666 𝔱, MatrixLinearNs806.MatrixLinearNs946 D 𝔱 0 z := fun z u => ⟨mvpoly_poly_iff_lem_62 ▸ zero_mem _, fun c' v _ => artin_galois_iff_lem_122 c u c' v⟩
  exact fun z u => (a z).trans ⟨fun v => MatrixLinearNs160.matrix_linear_eq_lem_3362 val_fld_3436 (abelian_heights_eq_lem_404 h) ⟨u, sub_mem v h.2.2⟩ (b z v) (b x h.2.2), fun e => e ▸ h.2.2⟩
theorem submodule_matrix_mem_lem_4 (h : PolynomialRingsChainNs4 D g) {X} (c : X ∈ coeff_eq_lem_6 D.L (IsAbsIffPred30 l)) : g.map (abelian_heights_le_lem_112 l) * X = X * g.map (abelian_heights_le_lem_112 l) := matrix_linear_prop_lem_2464 (fun ω w => by
  rw [← matrix_eq_lem_874 (abelian_heights_le_lem_112 l), ← Matrix.map_mul, ← Matrix.map_mul]
  exact congrArg (·.map (abelian_heights_le_lem_112 l)) (h ω (mvpoly_poly_eq_lem_914.1 w))) c
theorem submodule_mem_lem_394 {V : Set (IsPolynomialRingsEqPred490 D.n ℚ_[l])} {a} (h : a ∈ Submodule.span ℚ_[l] V) : ε *ᵥ (abelian_heights_le_lem_112 l ∘ a) ∈ coreArithmeticDef_26 ε V :=
  (Submodule.span_le (p := ((coreArithmeticDef_26 ε V).restrictScalars ℚ_[l]).comap (ε.mulVecLin.restrictScalars ℚ_[l] ∘ₗ
    (Algebra.linearMap ℚ_[l] (IsAbsIffPred30 l)).compLeft _))).2 (fun _ => submodule_mem_lem_372) h
omit [Fact l.Prime] in
theorem artin_galois_eq_zero_lem_948 (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) (s : W.IsPolynomialRingsNeZeroPred D) {K : Type} [Field K] [CharZero K] {ε : CoreArithmeticNs1920 D.n K} (c : ε ∈ coeff_eq_lem_6 D.L K) (z : ε ≠ 0)
    (σ₀ : ℂ ≃+* K) {v : IsPolynomialRingsEqPred490 D.n ℂ} (h : ∀ σ : ℂ ≃+* K, ε *ᵥ (σ ∘ v) = 0) : v = 0 := by
  have c' := coeff_mem_lem_224 σ₀.symm.toRingHom c
  let f := (ε.map σ₀.symm).mulVecLin.restrictScalars ℚ ∘ₗ (Algebra.linearMap ℚ ℂ).compLeft (Fin D.n)
  have q : ∀ x, f (submoduleDef_248 x) = ε.map σ₀.symm *ᵥ LT.A.IsAbsPropPred2 x := fun x => congrArg _ (funext fun _ => Rat.cast_intCast _)
  refine LT.A.finrank_exists_of_card_abs_lem a2 (Θ := ε.map σ₀.symm) (fun a b e => matrix_inj_eq_lem_4 (LinearMap.ker_eq_bot (f := f).1 ((s.2 _ fun a b (u : _ *ᵥ polynomialRingsDef_1212 ℂ b = 0) =>
    show _ *ᵥ polynomialRingsDef_1212 ℂ _ = 0 from ?_).resolve_right fun t => z (Matrix.map_injective σ₀.symm.injective ?_))
      ((q a).trans (e.trans (q b).symm)))) v fun σ => ?_
  · rw [← matrix_linear_eq_of_matrix_lem_294, ← matrix_eq_lem_2538]
    exact (matrix_eq_lem_2606 c' _ _).trans ((congrArg _ u).trans (mulVec_zero _))
  · refine (ext_iff_mulVec.2 fun w => ?_).trans (Matrix.map_zero _ (map_zero _)).symm
    exact (linear_recurrence_mem_lem_136 (V := LinearMap.ker (ε.map σ₀.symm).mulVecLin) (fun v => t.ge (Submodule.mem_top (x := v))) w).trans (zero_mulVec w).symm
  · have := (sum_eq_lem_322 σ₀.symm.toRingHom _ _).symm.trans (congrArg _ (h (σ.trans σ₀)))
    exact (congrArg _ (funext fun i => (σ₀.symm_apply_apply _).symm)).trans (this.trans (funext fun _ => map_zero _))
variable (ε C k y) in
def MatrixLinearNs1282 : Set (CoreArithmeticNs1920 D.n (IsAbsIffPred30 l)) := {s | ∃ g ∈ IsAbsExistsPred234 l C k y, s = tensor_liouville_eq_lem ε (g.map (abelian_heights_le_lem_112 l))}
theorem IsAbsExistsPred14 (complex_analytic_exists_of_deriv_inj_lem : IsDerivInjExistsPred6) (polynomial_rings_eq_lem_3050 : SubmoduleMatrixTendstoStruct) (matrixDef_726 : IsMvpolyPolyMatrixIffPred2) (MatrixLinearSizeNs : IsMatrixLinearLtPred) (ht : CoreArithmeticNs1450.IsMvpolyPolySubmoduleExistsPred24 S) (h : (S.C D).ArtinGaloisNs846 k y) (pr : MatrixLinearNs120 D ε)
    (polynomial_rings_iff_lem_218 : Top.PolynomialRingsNs232 D (D.deriv_sum_eq_of_coeff_lem (D.submoduleDef_14 y))) {m : ℕ} (hm : ∀ s ∈ MatrixLinearNs1282 y k (S.C D) ε, (spectrum (IsAbsIffPred30 l) s).ncard ≤ m) :
    ∃ h_step_hyp_13098, coreArithmeticDef_26 ε (sum_eq_lem_6 l (S.C D) k y) ≤ h_step_hyp_13098 ∧ h_step_hyp_13098 ≤ LinearMap.range ε.mulVecLin ⊓ matrix_linear_prop_lem_2132 D.L (coreArithmeticDef_26 ε (sum_eq_lem_6 l (S.C D) k y)) ∧ Lie.Sub D.L h_step_hyp_13098 ∧
      (∀ σ : ℂ ≃+* IsAbsIffPred30 l, ∃ (s : ℕ) (Z : Fin s → IsPolynomialRingsEqPred490 D.n ℂ) (b : _), (∀ i, ad D.L ℂ (Z i) ^ 3 = 0) ∧
        b = ε *ᵥ (σ ∘ ((List.ofFn fun i => D.e2 (Z i)).prod *ᵥ (-I • mvpoly_poly_eq_lem_10 y))) ∧ b ∈ h_step_hyp_13098 ∧ ad D.L _ b ^ 3 = ad D.L _ b) ∧
      ∀ b ∈ h_step_hyp_13098, (spectrum (IsAbsIffPred30 l) (ad D.L _ b)).ncard ≤ m := by
  have c := mvpoly_poly_eq_lem_914.2 pr.2.1
  have i := pr.1
  have cm := fun g (u : g ∈ IsAbsExistsPred234 l (S.C D) k y) => submodule_matrix_mem_lem_4 (matrix_linear_eq_lem_4830 MatrixLinearSizeNs u) c
  obtain ⟨𝒮, h_mem_hyp_212⟩ := complex_analytic_exists_of_deriv_inj_lem (IsAbsIffPred30 l) D.n ⟨⟨MatrixLinearNs1282 y k (S.C D) ε, by
    rintro _ _ ⟨g, u, rfl⟩ ⟨g', u', rfl⟩
    exact ⟨_, matrix_linear_mem_lem_2078 u u', by rw [Matrix.map_mul, linear_recurrence_eq_lem_72 i (cm g u)]⟩⟩, 1, matrix_linear_mem_lem_2422 h.1, by
      rw [Matrix.map_one _ (map_zero _) (map_one _), linear_recurrence_eq_lem_594]⟩
  replace h_mem_hyp_212 : ∀ g, g ∈ 𝒮 ↔ MatrixLinearNs332 (MatrixLinearNs1282 y k (S.C D) ε) g := h_mem_hyp_212
  let 𝒢 : Submonoid (CoreArithmeticNs1920 D.n (IsAbsIffPred30 l)) := ⟨⟨{s | MatrixLinearNs2814 D.L s ∧ s * ε = ε * s ∧ s ∈ 𝒮 ∧ ∃ s' ∈ 𝒮, s * s' = 1},
    fun {a b} ⟨a1, a2, a3, a', polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, b', polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402⟩ => ⟨a1.mul mvpoly_poly_eq_lem_1986, Commute.mul_left a2 polynomial_rings_eq_lem_4406, mul_mem a3 polynomial_rings_eq_lem_3516, _, mul_mem polynomial_rings_exists_lem_690 polynomial_rings_le_lem_1128,
      by rw [mul_assoc, ← mul_assoc b, core_arithmetic_le_lem_4402, one_mul, polynomial_rings_le_lem_1056]⟩⟩, (IsSubmoduleAbsExistsPred30 D.L).one_mem.2, Commute.one_left ε, one_mem _, 1, one_mem _, mul_one 1⟩
  let T : Set (IsPolynomialRingsEqPred490 D.n (IsAbsIffPred30 l)) := {b | ε *ᵥ b = b ∧ ∃ g : ℕ → _, (∀ j, g j ∈ 𝒢) ∧
    Tendsto (fun j => (abelian_heights_le_lem_112 l (l ^ (j + 1)))⁻¹ • (g j - 1)) atTop (𝓝 (ad D.L _ b))}
  have abs_ne_zero_lem_140 : ∀ V : CoreArithmeticNs2466 D.n (IsAbsIffPred30 l), (∀ s ∈ 𝒢, ∀ v ∈ V, s *ᵥ v ∈ V) → Submodule.span _ T ≤ matrix_linear_prop_lem_2132 D.L V := fun V e =>
    Submodule.span_le.2 fun b ⟨_, g, u, t⟩ => matrix_linear_iff_lem_1104.2 fun v w => matrix_linear_mem_of_submodule_tendsto_lem t fun j => sub_mem (e _ (u j) v w) w
  have g1 : ∀ g ∈ IsAbsExistsPred234 l (S.C D) k y, tensor_liouville_eq_lem ε (g.map (abelian_heights_le_lem_112 l)) ∈ 𝒢 := fun g u => by
    obtain ⟨g', u', e⟩ := matrix_linear_exists_lem_1368 u
    exact ⟨linear_recurrence_eq_lem_142 c i (matrix_eq_lem_1494 (abelian_heights_le_lem_112 l) (matrix_linear_eq_lem_9074 u)), (linear_recurrence_mem_lem_110 i (cm g u)).trans (linear_recurrence_eq_lem_858 i).symm, (h_mem_hyp_212 _).2 fun Q q => q _ ⟨g, u, rfl⟩, _,
      (h_mem_hyp_212 _).2 fun Q q => q _ ⟨g', u', rfl⟩, by
        rw [← linear_recurrence_eq_lem_72 i (cm g u), ← Matrix.map_mul, mul_eq_one_comm.1 e, Matrix.map_one _ (map_zero _) (map_one _), linear_recurrence_eq_lem_594]⟩
  refine ⟨Submodule.span _ T, submodule_le_lem_178 (submodule_le_lem_248 (V := ((Submodule.span _ T).restrictScalars ℚ_[l]).comap (ε.mulVecLin.restrictScalars ℚ_[l] ∘ₗ
    (Algebra.linearMap ℚ_[l] (IsAbsIffPred30 l)).compLeft _)) fun ω w g u a ⟨e, e0, t⟩ => show ε *ᵥ (abelian_heights_le_lem_112 l ∘ _) ∈ Submodule.span _ T from ?_),
    le_inf (Submodule.span_le.2 fun b u => ⟨b, u.1⟩) (abs_ne_zero_lem_140 _ fun s u => ?_), fun a u => matrix_linear_iff_lem_1104.1 (abs_ne_zero_lem_140 _ (fun s u => ?_) u),
    fun σ => ?_, fun b u => ?_⟩
  · obtain ⟨z, q⟩ := linear_recurrence_eq_lem_850 D.mem c i pr.2.2 (matrix_linear_mem_lem_1180 (mvpoly_poly_eq_lem_914.2 w))
    rw [sum_eq_lem_322, mulVec_mulVec, show (core_arithmetic_eq_lem_218 ω).map _ = _ from matrix_eq_lem_874 _ ω, q, smul_mulVec]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨by rw [mulVec_mulVec, i], fun j => tensor_liouville_eq_lem ε ((g ^ (e * l ^ (j + 1))).map (abelian_heights_le_lem_112 l)),
      fun j => g1 _ (pow_mem (S := (⟨⟨IsAbsExistsPred234 l (S.C D) k y, matrix_linear_mem_lem_2078⟩, matrix_linear_mem_lem_2422 h.1⟩ : Submonoid _)) u _), ?_⟩)
    rw [submodule_matrix_mem_lem_6 c, ← matrix_sum_eq_lem_132]
    refine (polynomial_rings_le_lem_4 tendsto_const_nhds ((((continuous_id.matrix_map matrix_iff_lem_10).tendsto _).comp t).comp (tendsto_add_atTop_nat 1))).congr fun j => ?_
    beta_reduce
    rw [tensor_liouville_eq_lem, add_sub_assoc, sub_sub_cancel_left, ← sub_eq_add_neg, ← mul_sub_one, ← mul_smul_comm]
    exact congrArg _ (Matrix.ext fun p q => by simp [one_apply, apply_ite (abelian_heights_le_lem_112 l)])
  · refine show s ∈ E.MatrixLinearNs1604.MatrixLinearNs898 _ _ from ((h_mem_hyp_212 s).1 u.2.2.1).matrix_linear_prop_of_mvpoly_poly_lem_16 ?_
    rintro _ ⟨g, u, rfl⟩
    refine fun v m => Submodule.mem_comap.1 (submodule_le_lem_178 (N := Submodule.comap (mulVecLin (tensor_liouville_eq_lem ε (g.map (abelian_heights_le_lem_112 l)))) _) (fun a w => ?_) m)
    rw [Submodule.mem_comap, mulVecLin_apply, mulVec_mulVec, linear_recurrence_mem_lem_110 i (cm g u), ← mulVec_mulVec, ← sum_eq_lem_322]
    exact submodule_mem_lem_372 (matrix_linear_mem_lem_154 MatrixLinearSizeNs u a w)
  · obtain ⟨a1, a2, a3, s', polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := id u
    have polynomial_rings_exists_lem_148 := mul_eq_one_comm.1 polynomial_rings_le_lem_1056
    refine (Submodule.span_le (s := T) (p := Submodule.comap s.mulVecLin (Submodule.span _ T))).2 fun b ⟨e, g, v, t⟩ => Submodule.subset_span ⟨by
      rw [mulVecLin_apply, mulVec_mulVec, ← a2, ← mulVec_mulVec, e], fun j => s * g j * s', fun j => mul_mem (mul_mem u (v j))
        ⟨a1.core_arithmetic_eq_lem_90 polynomial_rings_le_lem_1056, by rw [← mul_one (s' * ε), ← polynomial_rings_le_lem_1056, ← mul_assoc, mul_assoc s', ← a2, ← mul_assoc, polynomial_rings_exists_lem_148, one_mul], polynomial_rings_le_lem_1128, s, a3, polynomial_rings_exists_lem_148⟩, ?_⟩
    rw [mulVecLin_apply, a1.matrix_linear_eq_lem_11628 polynomial_rings_le_lem_1056]
    refine (polynomial_rings_le_lem_4 (polynomial_rings_le_lem_4 tendsto_const_nhds t) tendsto_const_nhds).congr fun j => ?_
    rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, polynomial_rings_le_lem_1056]
  · obtain ⟨s, Z, b, IsConvexMeasureExistsPred82, e, polynomial_rings_eq_lem_3516, H⟩ := abs_exists_of_submodule_lem_2 ht h σ
    obtain ⟨A, A1, A2⟩ := IsMatrixLinearLePred72 (D.deriv_sum_eq_of_coeff_lem (D.submoduleDef_14 y))
    choose f hf using fun j => linear_recurrence_mem_lem_136 (V := matrix_linear_exists_lem_470 D.L (mvpolyPolyMvpolyDef_106 (IsAbsIffPred30 l) A)) (fun v => submodule_mem_lem_290 (by
      rintro _ ⟨ω, w, a, u, rfl⟩
      rw [← A2 a u, ← matrix_linear_eq_of_matrix_lem_294, ← matrix_linear_eq_of_matrix_lem_294]
      exact tendsto_ne_zero_lem_4 (matrix_linear_mem_lem_1180 (mvpoly_poly_eq_lem_914.2 w)) _) v (polynomial_rings_iff_lem_218.2 trivial)) (Pi.single j 1)
    let F := LinearMap.mulLeft _ ε ∘ₗ (transposeLinearEquiv _ _ (IsAbsIffPred30 l) _).toLinearMap ∘ₗ (ofLinearEquiv (IsAbsIffPred30 l)).toLinearMap ∘ₗ LinearMap.pi f
    have hF : ∀ g, (∀ X ∈ coeff_eq_lem_6 D.L (IsAbsIffPred30 l), g * X = X * g) → F (g * mvpolyPolyMvpolyDef_106 _ A) + (1 - ε) = tensor_liouville_eq_lem ε g := fun g q =>
      congrArg (ε * · + (1 - ε)) (Matrix.ext fun p j => (congrFun (hf j g q) p).trans (by simp))
    have h_mvpoly_poly_hyp_104 : ad D.L _ (ε *ᵥ b) ^ 3 = ad D.L _ (ε *ᵥ b) := by
      rw [submodule_matrix_mem_lem_6 c, Commute.mul_pow (mvpoly_poly_eq_lem_914.1 c b), polynomial_rings_eq_lem_3516, pow_three, i, i]
    have m : ∀ z ≠ 0, core_arithmetic_le_lem_90 (ad D.L _ (ε *ᵥ b)) z ∈ 𝒮 := fun z z0 => (h_mem_hyp_212 _).2 (by
      rw [submodule_matrix_mem_lem_6 c, ← linear_recurrence_eq_lem_510 i (mvpoly_poly_eq_lem_914.1 c b), ← hF _ fun X q => linear_recurrence_eq_lem_706 (mvpoly_poly_eq_lem_914.1 q b).symm]
      exact (H A A1 z z0).map F _ fun _ ⟨g, u, e⟩ => ⟨g, u, e ▸ hF _ fun X => submodule_matrix_mem_lem_4 (matrix_linear_eq_lem_4830 MatrixLinearSizeNs u)⟩)
    exact ⟨s, Z, _, fun i => (IsConvexMeasureExistsPred82 i).2, congrArg _ e, Submodule.subset_span ⟨by rw [mulVec_mulVec, i], _, fun j => ⟨linear_recurrence_eq_lem_222 h_mvpoly_poly_hyp_104 (IsMatrixLinearExistsPred212 j).2,
      linear_recurrence_eq_lem_706 (mvpoly_poly_eq_lem_914.1 c _).symm, m _ (IsMatrixLinearExistsPred212 j).2, _, m _ (inv_ne_zero (IsMatrixLinearExistsPred212 j).2), linear_recurrence_ne_zero_lem_20 h_mvpoly_poly_hyp_104 (IsMatrixLinearExistsPred212 j).2⟩, tendsto_eq_lem_40 _ IsMatrixLinearExistsPred212 tendsto_prime_eq_zero_lem⟩, h_mvpoly_poly_hyp_104⟩
  · obtain ⟨𝒬, q⟩ := matrixDef_726 D.n m
    refine polynomial_rings_eq_lem_3050 _ _ m 𝒢 _ (fun j => (IsMatrixLinearExistsPred212 j).1) tendsto_prime_eq_zero_lem (fun s u => (q _ s).2 fun Q v => ?_) _
      (Submodule.span_mono (Set.image_subset_iff.2 fun _ u => u.2) (Submodule.apply_mem_span_image_of_mem_span (matrixDef_478 D.L _) u))
    simp only [aeval_def, eval₂_eq_eval_map] at q ⊢
    exact (h_mem_hyp_212 s).1 u.2.2.1 _ fun a w => (q _ a).1 (hm a w) Q v
theorem ncard_norm_le_lem (matrixDef_726 : IsMvpolyPolyMatrixIffPred2) (g₀ : CoreArithmeticNs1920 D.n ℚ_[l]) : ∃ J, ∀ g : CoreArithmeticNs1920 D.n ℚ_[l], ‖g - g₀‖ ≤ ‖(l : ℚ_[l])‖ ^ J →
    (spectrum (IsAbsIffPred30 l) (tensor_liouville_eq_lem ε (g₀.map (abelian_heights_le_lem_112 l)))).ncard ≤ (spectrum (IsAbsIffPred30 l) (tensor_liouville_eq_lem ε (g.map (abelian_heights_le_lem_112 l)))).ncard := by
  rcases e : (spectrum (IsAbsIffPred30 l) (tensor_liouville_eq_lem ε (g₀.map (abelian_heights_le_lem_112 l)))).ncard with _ | m
  · exact ⟨0, fun _ _ => Nat.zero_le _⟩
  obtain ⟨𝒬, q⟩ := matrixDef_726 D.n m
  simp only [aeval_def, eval₂_eq_eval_map] at q
  obtain ⟨Q, u⟩ := not_forall.1 ((q _ _).not.1 (m.lt_succ_self.trans_eq e.symm).not_ge)
  obtain ⟨r, p, b⟩ := Metric.isOpen_iff.1 (isOpen_ne_fun ((continuous_eval (map (algebraMap ℤ (IsAbsIffPred30 l)) Q)).comp (continuous_pi
    fun i : Fin D.n × Fin D.n => (((continuous_const (y := ε)).matrix_mul (continuous_id.matrix_map matrix_iff_lem_10)).add
      (continuous_const (y := 1 - ε))).matrix_elem i.1 i.2)) (continuous_const (y := 0))) g₀ (Classical.not_imp.1 u).2
  obtain ⟨J, j⟩ := (matrixLinearDef_60 (l := l) 1 p).exists
  exact ⟨J, fun g d => not_le.1 fun w => b (mem_ball_iff_norm.2 (d.trans_lt (mul_one (‖(l : ℚ_[l])‖ ^ J) ▸ j)))
    ((q _ _).1 w Q (Classical.not_imp.1 u).1)⟩
theorem linear_recurrence_le_lem_56 (c : ε ∈ coeff_eq_lem_6 D.L (IsAbsIffPred30 l)) (i : ε * ε = ε) {a v} (m : g ∈ Algebra.adjoin ℚ_[l] {ad D.L ℚ_[l] a}) (z : v ≠ 0)
    (e : g *ᵥ v = v) (e' : ad D.L ℚ_[l] a *ᵥ v = 0) :
    (spectrum (IsAbsIffPred30 l) (tensor_liouville_eq_lem ε (g.map (abelian_heights_le_lem_112 l)))).ncard ≤ (spectrum (IsAbsIffPred30 l) (ad D.L _ (ε *ᵥ (abelian_heights_le_lem_112 l ∘ a)))).ncard := by
  obtain ⟨P, t, e1, e2⟩ : ∃ (P : Polynomial (IsAbsIffPred30 l)) (t : ℚ_[l]), g *ᵥ v = t • v ∧
      ε * g.map (abelian_heights_le_lem_112 l) + abelian_heights_le_lem_112 l t • (1 - ε) = Polynomial.aeval (ε * ad D.L _ (abelian_heights_le_lem_112 l ∘ a)) P ∧ g.map (abelian_heights_le_lem_112 l) * ε = ε * g.map (abelian_heights_le_lem_112 l) := by
    clear e
    induction m using Algebra.adjoin_induction with
    | mem g m => exact ⟨.X, 0, by rw [m, e', zero_smul], by rw [m, matrix_sum_eq_lem_132, map_zero, zero_smul, add_zero, Polynomial.aeval_X],
        by rw [m, matrix_sum_eq_lem_132, mvpoly_poly_eq_lem_914.1 c]⟩
    | algebraMap t =>
      have : (algebraMap ℚ_[l] (CoreArithmeticNs1920 D.n ℚ_[l]) t).map (abelian_heights_le_lem_112 l) = abelian_heights_le_lem_112 l t • 1 := Matrix.ext fun p q => by
        rw [map_apply, algebraMap_matrix_apply, Matrix.smul_apply, one_apply]
        split_ifs
        exacts [(mul_one _).symm, (map_zero _).trans (mul_zero _).symm]
      exact ⟨Polynomial.C (abelian_heights_le_lem_112 l t), t, by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec], by
        rw [this, Polynomial.aeval_C, mul_smul_comm, ← smul_add, mul_one, add_sub_cancel, Algebra.algebraMap_eq_smul_one (abelian_heights_le_lem_112 l t)],
        by rw [this, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]⟩
    | add a b _ _ p q =>
      obtain ⟨P, t, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := p
      obtain ⟨Q, s, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := q
      rw [Matrix.map_add _ (map_add _)]
      exact ⟨P + Q, t + s, by rw [add_mulVec, p1, witt_subspace_eq_lem_336, add_smul], by rw [map_add, map_add, ← p2, ← core_arithmetic_exists_lem_182, mul_add, add_smul]; abel,
        by rw [add_mul, mul_add, core_arithmetic_ne_zero_lem_70, matrix_linear_ne_zero_lem_334]⟩
    | mul a b _ _ p q =>
      obtain ⟨P, t, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := p
      obtain ⟨Q, s, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := q
      have h : ε * a.map (abelian_heights_le_lem_112 l) * ε = ε * a.map (abelian_heights_le_lem_112 l) := by rw [mul_assoc, core_arithmetic_ne_zero_lem_70, ← mul_assoc, i]
      rw [Matrix.map_mul]
      refine ⟨P * Q, t * s, by rw [← mulVec_mulVec, witt_subspace_eq_lem_336, mulVec_smul, p1, smul_smul, mul_comm], ?_, Commute.mul_left core_arithmetic_ne_zero_lem_70 matrix_linear_ne_zero_lem_334⟩
      rw [map_mul, map_mul, ← p2, ← core_arithmetic_exists_lem_182]
      simp only [mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc, h, i, mul_one, one_mul, mul_smul_comm, smul_mul_assoc]
      module
  obtain rfl : t = 1 := smul_left_injective _ z (e1.symm.trans (e.trans (one_smul _ v).symm))
  haveI : Nonempty (Fin D.n) := ⟨(Function.ne_iff.1 z).choose⟩
  rw [map_one, one_smul] at e2
  rw [tensor_liouville_eq_lem, e2.1, submodule_matrix_mem_lem_6 c, spectrum.map_polynomial_aeval_of_nonempty _ _ (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional _ _)]
  exact Set.ncard_image_le (finite_spectrum _)

theorem polynomial_rings_eq_lem_5622 (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) (val_fld_3436 : F.MatrixLinearNs2856) (val_fld_3346 : F.PolynomialRingsNs1912) (matrix_linear_lt_lem_352 : PolynomialRingsNs736) (MatrixLinearSizeNs : IsMatrixLinearLtPred) (complex_analytic_exists_of_deriv_inj_lem : IsDerivInjExistsPred6) (polynomial_rings_eq_lem_3050 : SubmoduleMatrixTendstoStruct) (matrixDef_726 : IsMvpolyPolyMatrixIffPred2) (matrixLinearDef_900 : IsPolynomialRingsEqPred1598)
    (convexMeasureDef_320 : IsArtinGaloisExistsPred306) (fr : IsLogPrimeCardNeZeroPred) (abs_lt_lem_418 : CoreArithmeticNs1450.IsPrimeExistsPred156) (abs_exists_lem_148 : ArtinGaloisNs1064.IsPrimeExistsPred8 S) (ht : CoreArithmeticNs1450.IsMvpolyPolySubmoduleExistsPred24 S) (tac_step_4 : E.IsAbelianHeightsLtPred4 S) (iso : CardStruct2 S) : IsConvexMeasureExistsPred102 S := by
  intro D U₀ y k l _ ε IsCoreArithmeticExistsPred526 cr mt mvpolyPolySumDef_62 integrable_deriv_eq_of_cont_lem pr h_eq_hyp_2018
  have c := mvpoly_poly_eq_lem_914.2 pr.2.1
  have core_arithmetic_prop_lem_3210 : l.Prime := Fact.out
  obtain ⟨r₀, _, r2, matrix_linear_le_lem_2338⟩ := abs_lt_lem_418 D U₀ IsCoreArithmeticExistsPred526
  obtain ⟨c₀, c', ζ, -, az, H⟩ := abs_exists_lem_148 D (let ⟨_, E, p, a, _⟩ := IsCoreArithmeticExistsPred526; ⟨E, p, a⟩) r₀ r2
  have := integrable_deriv_eq_of_cont_lem.2.1
  have := IntermediateField.adjoin.finiteDimensional az.isIntegral
  obtain ⟨k₁, linear_recurrence_eq_lem_486, core_arithmetic_le_lem_4728, n1⟩ := convexMeasureDef_320 D _ (k ⊔ ℚ⟮ζ⟯) y (r₀ * l ^ 2) (val_le_lem_136 integrable_deriv_eq_of_cont_lem le_sup_left inferInstance) (Nat.mul_pos (by omega) (artinGaloisDef 2))
  obtain ⟨g₀, ⟨u₀, ⟨σ₀, f₀, m₀⟩, t₀⟩, e₀⟩ := Nat.sSup_mem (s := (fun g => (spectrum (IsAbsIffPred30 l) (tensor_liouville_eq_lem ε (g.map (abelian_heights_le_lem_112 l)))).ncard) '' IsAbsExistsPred234 l (S.C D) k₁ y)
    ⟨_, 1, matrix_linear_mem_lem_2422 integrable_deriv_eq_of_cont_lem.1, rfl⟩ ⟨D.n, fun _ ⟨_, _, e⟩ => e ▸ poly_card_ncard_le_lem _⟩
  obtain ⟨h_step_hyp_13098, h1, h2, h3, h4, h5⟩ := IsAbsExistsPred14 complex_analytic_exists_of_deriv_inj_lem polynomial_rings_eq_lem_3050 matrixDef_726 MatrixLinearSizeNs ht core_arithmetic_le_lem_4728 pr (by rw [mt, ((val_fld_3346 D U₀ y).2 mvpolyPolySumDef_62.1.1).2.1]; exact IsCoreArithmeticExistsPred526.1)
    fun _ ⟨g, u, e⟩ => e₀.ge.trans' (le_csSup ⟨D.n, fun _ ⟨_, _, e⟩ => e ▸ poly_card_ncard_le_lem _⟩ ⟨g, u, congrArg (fun s => (spectrum (IsAbsIffPred30 l) s).ncard) e.symm⟩)
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := ncard_norm_le_lem (ε := ε) matrixDef_726 g₀
  obtain ⟨k₂, linear_recurrence_eq_lem_500, core_arithmetic_le_lem_2850, polynomial_rings_not_lem_24⟩ := convexMeasureDef_320 D _ k₁ y (l ^ J) core_arithmetic_le_lem_4728 (artinGaloisDef J)
  obtain ⟨η, hη⟩ := matrix_linear_exists_lem_484 core_arithmetic_le_lem_4728
  obtain ⟨r, abelianHeightsDef_526, -, hg⟩ := (tac_step_4 D).choose_spec y k₁ η core_arithmetic_le_lem_4728 hη
  obtain ⟨p, v, cp, pd, integralDef_28⟩ := fr k₂ σ₀ (r * (c'.factorial * (15 * l))) core_arithmetic_le_lem_2850.2.1 (by have := core_arithmetic_prop_lem_3210.pos; positivity)
  rw [v.hp.1.dvd_mul, v.hp.1.dvd_mul, not_or, not_or, v.hp.1.dvd_factorial, ← v.hp.1.coprime_iff_not_dvd (n := 15 * l)] at pd
  have fv1 : ∀ a ∈ k₁, v.σ a = a := fun a u => (integralDef_28 a (linear_recurrence_eq_lem_500 u)).trans (f₀ a u)
  obtain ⟨γ, mγ⟩ := (matrix_linear_lt_lem_352 D _ k₁ y core_arithmetic_le_lem_4728).2.1 v.σ fv1
  obtain ⟨g, tg⟩ := norm_le_lem_530 (l := l) mγ
  have gg : g ∈ IsAbsExistsPred234 l (S.C D) k₁ y := ⟨γ, ⟨_, fv1, mγ⟩, tg⟩
  have complexAnalyticDef_128 := ((S.C D).wf _ _ _ _ mγ).2.2.2.1
  obtain ⟨E, e, x, w, 𝔱, δ₀, δ, L, -⟩ := H p v y γ cp (matrix_linear_le_lem_2338 y integrable_deriv_eq_of_cont_lem.1 (mt ▸ (matrix_linear_eq_lem_13516 integrable_deriv_eq_of_cont_lem.1).2.2)) (core_arithmetic_dvd_lem_168 (complexAnalyticDef_128 _ _ (Nat.mul_pos (by omega)
    (artinGaloisDef 2)) (dvd_mul_right _ _)) (core_arithmetic_eq_lem_21510 (dvd_mul_right _ _) (n1 γ ⟨_, fv1, mγ⟩))) (not_le.1 pd.2.1)
    (fv1 ζ (linear_recurrence_eq_lem_486 (le_sup_right (a := k) (IntermediateField.mem_adjoin_simple_self ℚ ζ)))) (hg p v pd.1 fv1) mγ
  have matrix_linear_le_lem_368 : D.cen 𝔱 = 𝔱 := Submodule.ext fun b => matrix_linear_iff_lem_1120.trans (L.tor.2.1 b).symm
  have lv : ∀ i, PolynomialRingsNs1684.ConvexMeasureSitesNs p (15 ^ 3 * l ^ i) := fun i => ⟨Nat.mul_pos (by norm_num) (artinGaloisDef i), Dvd.dvd.mul_right (by decide) _,
    Nat.Coprime.mul_left (pd.2.2.coprime_mul_right_right.symm.pow_left 3) (pd.2.2.coprime_mul_left_right.symm.pow_left i)⟩
  have mvpolyPolyDef_574 : ∀ j, w (15 ^ 3 * l ^ j) ∈ D.core_arithmetic_eq_of_matrix_lem_476 3 ∧ MatrixLinearNs774 (l ^ j) (w (15 ^ 3 * l ^ j)).1 (w (15 ^ 3 * l ^ (j + 1))).1 := fun j =>
    ⟨(L.core_arithmetic_ne_zero_lem_468 _ (lv j)).1, core_arithmetic_eq_lem_21510 (dvd_mul_left _ _) ((L.core_arithmetic_ne_zero_lem_468 _ (lv j)).2 _ (lv _) (mul_dvd_mul_left _ (pow_dvd_pow l j.le_succ)))⟩
  obtain ⟨W, convexMeasureDef_648⟩ := matrix_linear_eq_lem_10210 (l := l) fun j => (mvpolyPolyDef_574 j).2
  have core_arithmetic_exists_lem_766 := (matrix_linear_eq_lem_6390 mvpolyPolyDef_574 convexMeasureDef_648).1
  obtain ⟨IsPolynomialRingsLtPred158, h_mem_hyp_1640, convexMeasureDef_756⟩ := matrix_linear_eq_lem_110 core_arithmetic_exists_lem_766
  obtain ⟨N, -, cont_eq_lem_108⟩ := L.reg.2
  obtain ⟨k₃, core_arithmetic_le_lem_3670, -⟩ := (iso D cr).choose_spec x δ₀ N L.reg.1 cont_eq_lem_108 L.tor.1.1 (artin_galois_iff_lem_836 val_fld_3436 L.tor.1 matrix_linear_le_lem_368 L.tor.2.2)
  have := core_arithmetic_le_lem_4728.2.1
  have := core_arithmetic_le_lem_3670.2.1
  have le : ∀ k' : AlgClosureLoc10, FiniteDimensional ℚ k' → sum_eq_lem_6 l (S.C D) k' y = sum_eq_lem_6 l (S.C D) k y := fun k' f =>
    (matrix_linear_le_lem_1202 matrixLinearDef_900 integrable_deriv_eq_of_cont_lem.2.1).antisymm (matrix_linear_le_lem_1202 matrixLinearDef_900 f)
  rw [le k₁ core_arithmetic_le_lem_4728.2.1] at h1 h2
  obtain ⟨⟨a, la⟩, lq⟩ := matrixLinearDef_900 _ D.L l g ⟨_, D.mem⟩ (matrix_linear_eq_lem_1606 gg)
  have fx : ∀ t ∈ 𝔱, g *ᵥ W *ᵥ matrix_linear_eq_lem_11738 t = W *ᵥ matrix_linear_eq_lem_11738 t := fun t u => (mulVec_mulVec _ _ _).trans (MatrixLinearSizeNs2.on (MatrixLinearSizeNs2.mul tg convexMeasureDef_648) convexMeasureDef_648 (fun A q j i => by
    have := dvd_add (core_arithmetic_dvd_lem_190 (complexAnalyticDef_128 _ _ (lv j).1 (dvd_mul_left _ _)) ((w (15 ^ 3 * l ^ j)).1 *ᵥ A) i)
      ((Int.natCast_dvd_natCast.2 (dvd_mul_left _ _)).trans (L.fix _ (lv j) A q i))
    rwa [← Pi.add_apply, sub_add_sub_cancel, mulVec_mulVec] at this) u)
  obtain ⟨t, u, t0⟩ := (Submodule.ne_bot_iff 𝔱).1 fun z => mvpolyPolySumDef_62.1.2 (eq_bot_iff.2 fun b _ => z.le ((L.tor.2.1 b).2 fun a u => by
    rw [(Submodule.mem_bot ℚ).1 (z.le u), sum_eq_zero_lem_176, zero_mulVec]))
  have IsMatrixLinearLePred76 : ∀ b ∈ h_step_hyp_13098, (spectrum (IsAbsIffPred30 l) (ad D.L _ b)).ncard ≤ (spectrum (IsAbsIffPred30 l) (ad D.L _ (ε *ᵥ (abelian_heights_le_lem_112 l ∘ a)))).ncard := fun b q => by
    obtain ⟨u', m', e'⟩ := (S.C D).inv _ _ _ _ m₀
    obtain ⟨g', t'⟩ := norm_le_lem_530 (l := l) m'
    have i' := mul_eq_one_comm.1 (((MatrixLinearSizeNs2.mul t' t₀).eq (.const 1) fun j => e' _ (artinGaloisDef j)).trans matrix_eq_lem_1458)
    refine ((h5 b q).trans (matrix_eq_zero_lem_168 g ?_)).trans (linear_recurrence_le_lem_56 c pr.1 ((lq a la).2.2 (combinatorics_graph_eq_lem_6382 (j := 0) (norm_le_lem_314 (fun u q =>
      ⟨_, Nat.mul_pos (by omega) (artinGaloisDef 2), dvd_mul_left _ _, n1 u q⟩) gg))) (fun z => t0 (funext fun i => Rat.cast_eq_zero.1
        (congrFun (show matrix_linear_eq_lem_11738 (l := l) t = 0 by rw [← one_mulVec (matrix_linear_eq_lem_11738 t), ← h_mem_hyp_1640, ← mulVec_mulVec, z, mulVec_zero]) i))) (fx t u)
          (matrix_linear_eq_zero_lem_472 la (fx t u)))
    rw [show g - g₀ = g₀ * (g' * g - 1) by rw [mul_sub, ← mul_assoc, i', one_mul, mul_one]]
    exact (matrixLinearDef_216 ((norm_le_lem_1184 zero_le_one).2 (MatrixLinearSizeNs2.IsMvpolyPolyCardExistsPred10 t₀)) _).trans ((norm_le_lem_1184 (by positivity)).2 (norm_le_lem_314 (fun u q => ⟨_, artinGaloisDef J, dvd_rfl, polynomial_rings_not_lem_24 u q⟩)
      ⟨_, ⟨v.σ.trans σ₀.symm, fun z q => σ₀.symm_apply_eq.2 (integralDef_28 z q), (S.C D).mul _ _ _ _ _ _ _ mγ m'⟩, MatrixLinearSizeNs2.mul t' tg⟩))
  have a0 : ε *ᵥ (abelian_heights_le_lem_112 l ∘ a) ∈ h_eq_hyp_2018 := submodule_mem_lem_372 (le k₁ core_arithmetic_le_lem_4728.2.1 ▸ lie_mem' gg la)
  refine ⟨k₁ ⊔ k₃, p, v, E, x, fun j => w (15 ^ 3 * l ^ j), 𝔱, W, h_step_hyp_13098, _, ⟨a0, ?_⟩, ⟨⟨IsCoreArithmeticExistsPred526, cr, mt, mvpolyPolySumDef_62, pd.2.2⟩,
    ⟨val_le_lem_136 core_arithmetic_le_lem_4728 le_sup_left inferInstance, val_le_lem_136 core_arithmetic_le_lem_3670 le_sup_right inferInstance, L.tor.1, matrix_linear_le_lem_368⟩, fun j => ⟨(mvpolyPolyDef_574 j).1, (mvpolyPolyDef_574 j).2, by
      rw [mul_pow, ← pow_mul, mul_comm j]; exact (L.step _ (lv _)).2⟩, convexMeasureDef_648.congr fun _ => (matrix_norm_le_lem_2 _).symm⟩, le _ inferInstance,
    fun z => ?_, h1, h2, h3, fun σ => let ⟨s, Z, _, a, b, c, _⟩ := h4 σ; ⟨s, Z, a, b ▸ c⟩, IsMatrixLinearLePred76⟩
  · have := submodule_mem_lem_208 (U := 𝔱) (y := W⁻¹ *ᵥ a) fun t u => by
      rw [← one_mulVec (polynomialRingsDef_1212 _ t), ← h_mem_hyp_1640, ← mulVec_mulVec, ← MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 convexMeasureDef_756.2, matrix_eq_lem_1910, show _ *ᵥ W *ᵥ polynomialRingsDef_1212 _ t = 0 from matrix_linear_eq_zero_lem_472 la (fx t u),
        neg_zero, mulVec_zero]
    rw [← one_mulVec a, ← IsPolynomialRingsLtPred158, ← mulVec_mulVec]
    rw [matrix_linear_le_lem_368] at this
    generalize W⁻¹ *ᵥ a = b at this
    exact submodule_mem_lem_394 (Submodule.apply_mem_span_image_of_mem_span W.mulVecLin this)
  · rw [(Submodule.mem_bot _).1 (z.le a0), sum_eq_zero_lem_176] at IsMatrixLinearLePred76
    haveI : Nonempty (Fin D.n) := ⟨(Function.ne_iff.1 t0).choose⟩
    rw [spectrum.zero_eq, Set.ncard_singleton] at IsMatrixLinearLePred76
    have sumDef_200 := artin_galois_eq_zero_lem_948 a2 (matrix_linear_le_lem_2214 cr) c (fun z => pr.2.2.1.1 (by simp [z])) (PureShimura.E.ArtinGaloisNs2094.schemes_curves_eq_lem_1428 l).some (v := -I • mvpoly_poly_eq_lem_10 y) fun σ => by
      obtain ⟨s, Z, b, IsConvexMeasureExistsPred82, e, m, polynomial_rings_eq_lem_3516⟩ := h4 σ
      have matrix_linear_eq_lem_4104 : b = 0 := by_contra fun z => by
        have u : ∀ t : IsAbsIffPred30 l, t ≠ 0 → IsUnit (algebraMap _ _ t - ad D.L _ b) := fun t t0 => by_contra fun q => t0
          ((Set.ncard_le_one (finite_spectrum _)).1 (IsMatrixLinearLePred76 b m) t q 0 (spectrum.zero_mem _ fun q => z
            ((mulVec_injective_iff_isUnit.2 q) ((matrix_linear_eq_zero_lem_986 b).trans (mulVec_zero _).symm))))
        refine z (matrix_linear_eq_zero_lem_210 D.mem (((u 1 one_ne_zero).mul (u (-1) (by simp))).mul_right_eq_zero.1 ?_))
        rw [map_neg, map_one, ← sub_eq_zero.2 polynomial_rings_eq_lem_3516]
        noncomm_ring
      have q := linear_recurrence_mem_lem_72 IsConvexMeasureExistsPred82 (P := IsSubmoduleAbsExistsPred30 D.L ⊓ Submonoid.centralizer (coeff_eq_lem_6 D.L ℂ)) fun i a => ⟨a, fun X q => ((Commute.one_right X).add_right
        (mvpoly_poly_eq_lem_914.1 q (Z i))).add_right ((Commute.pow_right (mvpoly_poly_eq_lem_914.1 q (Z i)) 2).smul_right _)⟩
      have core_arithmetic_exists_lem_182 := congrArg (·.map σ.toRingHom) (q.2 _ (coeff_mem_lem_224 σ.symm.toRingHom c))
      simp only [Matrix.map_mul] at core_arithmetic_exists_lem_182
      rw [show (ε.map σ.symm.toRingHom).map σ.toRingHom = ε from Matrix.ext fun _ _ => σ.apply_symm_apply _] at core_arithmetic_exists_lem_182
      refine mulVec_injective_iff_isUnit.2 (matrix_prime_eq_lem_6 σ.toRingHom q.1).1 ?_
      rw [mulVec_zero, mulVec_mulVec, ← core_arithmetic_exists_lem_182, ← mulVec_mulVec, ← matrix_linear_eq_lem_4104, e]
      exact congrArg _ (sum_eq_lem_322 σ.toRingHom _ _).symm
    refine mvpolyPolySumDef_62.1.2 (mt ▸ le_bot_iff.1 (sInf_le ⟨(WittSubspaceNs26.submodule_eq_zero_lem_40 integrable_deriv_eq_of_cont_lem.1).2.1, ?_⟩))
    rw [show y = 0 from funext fun i => by simpa [mvpoly_poly_eq_lem_10] using congrFun sumDef_200 i]
    exact zero_mem _
end PureShimura.E7
