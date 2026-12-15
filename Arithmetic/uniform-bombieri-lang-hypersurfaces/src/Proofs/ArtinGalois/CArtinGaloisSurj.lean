import Proofs.MatrixLinear.PolynomialRingsNs1032MatrixLinearMvpoly
set_option autoImplicit false

namespace UniformPoints2.CoreArithmeticNs1170.C
open UniformBounds UniformBounds.PolynomialRingsNs1032 IntermediateField Set MatrixLinearNs2160.MatrixLinearNs718.J ArtinGaloisNs3042 Submodule Filter UniformBounds.MatrixLinearNs176.CoreArithmeticNs24
open MatrixLinearNs2160.MatrixLinearNs2412 (PolynomialRingsNs1660 CoreArithmeticNs2910 PolynomialRingsNs6)
open DynamicalSetting (ArtinGaloisStruct462)
theorem artin_galois_prop_of_surj_lem_6 (val_abs_ne_zero_lem_4 : UniformBounds.IsMatrixLinearExistsPred558) (val_exists_lem_172 : UniformBounds.IsCardValIffPred) (lim : UniformBounds.CombinatoricsGraphNs804) (hres : UniformBounds.CoreArithmeticNs1856) {L S σ σ' : Type} [Field L] [Field S] [Algebra ArtinGaloisStruct462 L]
    [Algebra ArtinGaloisStruct462 S] [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {O : ValuationSubring L} {φ : O →+* S} {i : σ}
    (ε : {j // j ≠ i} ≃ σ') {u : σ → L} {E : σ → Derivation ArtinGaloisStruct462 L L} {w : σ' → S} {Δ : σ' → Derivation ArtinGaloisStruct462 S S} (mvpoly_poly_ideal_mem_lem_34 : Function.Surjective φ)
    (lo : IsLocalHom φ) (cs : ∀ c : ArtinGaloisStruct462, ConvexMeasureNs1340 φ (algebraMap ArtinGaloisStruct462 L c) (algebraMap ArtinGaloisStruct462 S c)) (f : ArtinGaloisNs1316 u E) (val_iff_lem_160 : IsMvpolyPolyValNeZeroPred ArtinGaloisStruct462 O u i) (un : MatrixLinearNs1134 O (u i))
    (hw : ∀ j, ConvexMeasureNs1340 φ (u j.1) (w (ε j))) (f' : ArtinGaloisNs1316 w Δ) {v : σ' → S} {P : MvPolynomial σ' ArtinGaloisStruct462} {A : S} {n r : ℕ} {g η : L} (z : IsDerivExistsPred14 Δ v ≠ 0)
    (n0 : 0 < n) (combinatoricsGraphDef_88 : r % n = 1 % n) {γ : σ' →₀ ℕ} (hγ : γ ∈ P.support) (hg : ConvexMeasureNs1340 φ g ((A * ∏ i, v i) ^ n))
    (hη : ConvexMeasureNs1340 φ (u i * η) ((A * ∏ i, v i) ^ r * MvPolynomial.aeval v P / (∏ i, v i ^ (γ i + 1)) * IsDerivExistsPred14 Δ v)) :
    ∃ m, ConvexMeasureNs1340 φ (u i * m) (A * IsDerivExistsPred14 Δ v) ∧ ∀ U, MatrixLinearRingNs4 ArtinGaloisStruct462 U → ∀ β ≠ (0 : L), U.valuation g < U.valuation β ^ n ∨
      U.valuation g ≤ U.valuation β ^ n ∧ ArtinGaloisNs1958 E U 1 η (U.valuation β ^ r) → ArtinGaloisNs1958 E U 1 m (U.valuation β) := by
  obtain ⟨W, red⟩ := MatrixLinearNs2160.MatrixLinearNs2412.computable_eq_lem_4 (k := ArtinGaloisStruct462)
  have := polynomial_rings_eq_lem_3886 f.fg
  have := polynomial_rings_eq_lem_3886 f'.fg
  obtain ⟨M, combinatoricsGraphDef_404, tac_step_4, -, l⟩ := lim W red L σ u n r _ _ n0 (fg_span_singleton g) (fg_span_singleton η) E f
  obtain ⟨d, artinGaloisDef_1218, -⟩ := val_abs_ne_zero_lem_4 ArtinGaloisStruct462 L f.fg σ O u i val_iff_lem_160
  have schemesCurvesDef_228 : ∀ a b, a * b ∈ O → ∀ b' ∈ span ArtinGaloisStruct462 {b}, a * b' ∈ O := fun a b m b' q => by
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 q
    rw [mul_smul_comm, Algebra.smul_def]
    exact mul_mem (d.2 c) m
  have h_mem_hyp_4180 : ∀ m ∈ M, u i * m ∈ O := fun m q => artin_galois_exists_lem_16 val_exists_lem_172 f d val_iff_lem_160 un (l O d 0 _ (inv_ne_zero un.1) (.inl ⟨1, by
    rw [map_inv₀]
    exact one_lt_pow₀ ((one_lt_inv₀ ((Valuation.pos_iff _).2 un.1)).2 un.2.1) n0.ne', artin_galois_le_of_submodule_sum_lem ⟨u, artinGaloisDef_1218, ((O.valuation_le_one_iff g).2 hg.1).trans_eq
      (by rw [mul_zero, pow_zero, one_mul])⟩ d.2⟩) m q)
  obtain ⟨N, fN, hN⟩ := IsAbsExistsPred156 cs combinatoricsGraphDef_404 h_mem_hyp_4180
  have matrix_linear_prop_of_submodule_val_lem := hres W red L σ u n r _ _ n0 (fg_span_singleton g) (fg_span_singleton η) S O i φ (w ∘ ε) M val_iff_lem_160 un mvpoly_poly_ideal_mem_lem_34 lo cs hw combinatoricsGraphDef_404
      (fun b q => one_mul b ▸ schemesCurvesDef_228 1 g (mul_mem (one_mem O) hg.1) b q) (fun b q => by
        obtain ⟨a, p, a', p', rfl⟩ := Submodule.mem_sup.1 q
        rw [mul_add]
        exact add_mem (schemesCurvesDef_228 _ _ hη.1 a p) (h_mem_hyp_4180 a' p')) tac_step_4
  obtain ⟨m, q, e⟩ := (hN _).1 (matrix_linear_prop_of_mvpoly_poly_lem_80 (A := A) (h := v) (U := IsSubmoduleAbsExistsPred2 φ ((u i * ·) '' M)) (G := span ArtinGaloisStruct462 (IsSubmoduleAbsExistsPred2 φ (span ArtinGaloisStruct462 {g} : Submodule ArtinGaloisStruct462 L)))
    (H := span ArtinGaloisStruct462 (IsSubmoduleAbsExistsPred2 φ ((u i * ·) '' (span ArtinGaloisStruct462 {η} : Submodule ArtinGaloisStruct462 L)))) red f' fN
    (fun b ⟨a, ⟨m, q, e⟩, e'⟩ => (hN b).2 ⟨m, q, h_mem_hyp_4180 m q, (congrArg φ (Subtype.ext e)).trans e'⟩)
    (matrix_linear_prop_of_submodule_lem_62 ε matrix_linear_prop_of_submodule_val_lem) z n0 combinatoricsGraphDef_88 hγ (subset_span ⟨⟨g, hg.1⟩, mem_span_singleton_self g, hg.2⟩)
    (subset_span ⟨⟨_, hη.1⟩, ⟨η, mem_span_singleton_self η, rfl⟩, hη.2⟩))
  have z0 : ∀ (U : ValuationSubring L) (γ : U.ValueGroup), U.valuation g ≤ γ → ArtinGaloisNs1958 E U (n * 0) g γ := fun U γ x =>
    ⟨0, fun _ => zero_mem U, by rwa [mul_zero, pow_zero, mul_one]⟩
  exact ⟨m, e, fun U matrix_linear_eq_lem_1834 β h_ne_zero_hyp_1158 x => l U matrix_linear_eq_lem_1834 0 β h_ne_zero_hyp_1158 (x.imp (fun x => ⟨_, x, artin_galois_le_of_submodule_sum_lem (z0 U _ le_rfl) matrix_linear_eq_lem_1834.2⟩)
    fun x => ⟨artin_galois_le_of_submodule_sum_lem (z0 U _ x.1) matrix_linear_eq_lem_1834.2, artin_galois_le_of_submodule_sum_lem x.2 matrix_linear_eq_lem_1834.2⟩) m q⟩

end UniformPoints2.CoreArithmeticNs1170.C
