import Proofs.CoreArithmetic.PolynomialRingsNs410Sum10
import Proofs.SchemesCurves.TAbsIff32
import Proofs.SchemesCurves.SchemesCurvesNs36AbsExistsMatrix
import Proofs.SchemesCurves.CoreArithmeticNs2796ArtinGalois1672
import Proofs.MatrixLinear.CoreArithmeticNs2796MatrixLinearEq

open ArtinGaloisNs790 SchemesCurvesNs36 SchemesCurvesNs286.T CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 Matrix Module
noncomputable section
namespace CoreArithmeticNs1650.CoreArithmeticNs2796

variable {K M : AlgClosureLoc10} {A B C : SchemesCurvesNs602 K} {e : AlgebraicNumbers →+* ℂ} {ε : ℚ → AlgebraicNumbers} {g : ℕ} {X : Ab M e ε (Fin g)}
  {π : PolynomialRingsStruct384 (Fin g) →+ SchemesCurvesNs36.CoreArithmeticNs1034 A}

variable (ε A) in
def SchemesCurvesNs450 (γ : CoreArithmeticNs92 K) : Prop := (∀ P : SchemesCurvesNs36.CoreArithmeticNs1034 A, 8 • P = 0 → γ • P = P) ∧ γ.1 (ε (1 / 8)) = ε (1 / 8)

variable (X π) in
def SchemesCurvesNs410 (γ : CoreArithmeticNs92 K) : Prop := ∃ F, ComplexAnalyticNs154 X.Ω 1 F ∧ (∀ l, π l = 0 → mvpoly_poly_eq_lem_4 1 (linear_recurrence_eq_of_computable_lem (16 • l)) F = F) ∧
  ∀ N : ℕ, N ≠ 0 → ∃ (U : PolynomialRingsStruct384 (Fin g) →ₗ[ℚ] PolynomialRingsStruct384 (Fin g)) (d : ℂ), ∀ a, π (N • a) = 0 →
    γ • π a = π (U a) ∧ e (γ.1 (X.θ a)) = d * F (linear_recurrence_eq_of_computable_lem (U a)) ∧
      ∀ b, π (N • b) = 0 → γ.1 (ε (IsMatrixSumEqPred2 a b)) = ε (IsMatrixSumEqPred2 (U a) (U b))

open CategoryTheory in
theorem CoreArithmeticNs1276.core_arithmetic_eq_lem_20546 [NumberField K] (h : CoreArithmeticNs1276 A X π) {γ : CoreArithmeticNs92 K} (f : SchemesCurvesNs450 A ε γ) : SchemesCurvesNs410 X π γ := by
  obtain ⟨j, t, hπ⟩ := h.matrix_linear_eq_lem_6810
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := SchemesCurvesNs36.ArtinGaloisNs1088.map A (i := algebraMap K AlgebraicNumbers) e rfl
  replace hπ : ∀ a, io (π a) = j (linear_recurrence_eq_of_computable_lem a) := hπ
  have inj : Function.Injective io := SchemesCurvesNs36.inj_prop_lem_106 A e rfl
  have alg {n : ℕ} (z : n ≠ 0) {y : CoreArithmeticNs2664 A e} (q : n • y = 0) : ∃ P, io P = y :=
    SchemesCurvesNs36.artin_galois_eq_lem_10586 (SchemesCurvesNs36.schemes_curves_eq_lem_2082 sumDef_10) rfl z q
  have fx (σ : ArtinGaloisNs790.ConvexMeasureConeNs2 (e '' K)) : ∀ z ∈ K, σ.1 (e z) = e z := fun z k => σ.2 _ ⟨z, k, rfl⟩
  let φ : ArtinGaloisNs790.ConvexMeasureConeNs2 (e '' K) →* Module.End ℤ (CoreArithmeticNs2664 A e) :=
    { toFun σ := (val_lt_lem_128 A (fx σ)).toIntLinearMap
      map_one' := LinearMap.ext fun P => SchemesCurvesNs36.ArtinGaloisNs1088.ext (by
        change SchemesCurvesNs36.specMap (RingHom.id ℂ) ≫ P.artinGaloisDef_16 = _
        simp [SchemesCurvesNs36.specMap])
      map_mul' σ τ := LinearMap.ext fun P => SchemesCurvesNs36.ArtinGaloisNs1088.ext (by
        change SchemesCurvesNs36.specMap ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.artinGaloisDef_16 =
          SchemesCurvesNs36.specMap (σ.1 : ℂ →+* ℂ) ≫ SchemesCurvesNs36.specMap (τ.1 : ℂ →+* ℂ) ≫ P.artinGaloisDef_16
        simp [SchemesCurvesNs36.specMap]) }
  have convexMeasureDef_662 (σ : ArtinGaloisNs790.ConvexMeasureConeNs2 (e '' K)) (ν : CoreArithmeticNs92 K) (q : ∀ z, σ.1 (e z) = e (ν.1 z)) (P) :
      φ σ (io P) = io (ν • P) := SchemesCurvesNs36.ArtinGaloisNs1088.ext (by
    change SchemesCurvesNs36.specMap (σ.1 : ℂ →+* ℂ) ≫ SchemesCurvesNs36.specMap e ≫ _ =
      SchemesCurvesNs36.specMap e ≫ SchemesCurvesNs36.specMap (ν.1 : AlgebraicNumbers →+* AlgebraicNumbers) ≫ _
    rw [← Category.assoc, ← Category.assoc, SchemesCurvesNs36.SchemesCurvesNs34.schemes_curves_eq_lem_1962, SchemesCurvesNs36.SchemesCurvesNs34.schemes_curves_eq_lem_1962]
    congr 2
    exact RingHom.ext q)
  have ga : J.PolynomialRingsNs2238 X.Ω j φ := ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.combinatorics_graph_eq_lem_462 _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := SchemesCurvesNs36.abs_exists_of_matrix_lem_2 P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := artin_galois_eq_lem_5200 e (fx σ)
      rw [convexMeasureDef_662 σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.IsCombinatoricsGraphNePred (fx σ)⟩
  obtain ⟨σ, hσ⟩ := polynomial_rings_eq_lem_7044 e γ.1
  have polynomial_rings_iff_lem_218 : ∀ z ∈ K, σ (e z) = e z := fun z hz => by rw [hσ, γ.2 z hz]
  have pr := matrix_linear_prop_of_matrix_lem_258 ga ⟨σ, J.MatrixLinearNs1932.abs_exists_lem polynomial_rings_iff_lem_218⟩ (fun a ha => by
    rw [map_nsmul] at ha
    obtain ⟨P, hP⟩ := alg (by decide) ha
    rw [← hP, convexMeasureDef_662 _ γ hσ, f.1 P (inj (by rw [map_nsmul, hP, ha, map_zero]))]) (by
    have : Complex.I = e (ε (1 / 8)) ^ 4 := by
      rw [X.finrankDef_12.ex, ex, ← Complex.exp_nat_mul, ← Complex.exp_pi_div_two_mul_I]
      congr 1
      push_cast
      rw [Complex.exp_pi_div_two_mul_I]
      ring
    change σ _ = _
    rw [this, map_pow, hσ, f.2])
  obtain ⟨B, F, a1, a2, a3⟩ := J.MatrixLinearNs1932.conj ga polynomial_rings_iff_lem_218
  obtain rfl := J.MatrixLinearNs1932.matrix_linear_eq_lem_9200 ga polynomial_rings_iff_lem_218 (J.MatrixLinearNs1932.matrix_linear_prop_lem_90 polynomial_rings_iff_lem_218 a1 fun n n0 => let ⟨U, _, k⟩ := a3 n n0
    ⟨U, fun a ha => ⟨(k a ha).1, (k a ha).2.2⟩⟩) pr
  obtain ⟨f1, f2⟩ := a2 fun _ _ => rfl
  refine ⟨F, f1, fun l hl => ?_, fun N MatrixLinearNs996 => ?_⟩
  · rw [complex_analytic_lt_lem_2, Nat.cast_smul_eq_nsmul]
    exact f2 _ ((hπ l).symm.trans (by rw [hl, map_zero]))
  obtain ⟨U, d, hU⟩ := a3 (N * 4) (by positivity)
  have four : ∀ x : V (Fin g), 4 • (4 : ℝ)⁻¹ • x = x := fun x => by module
  have l1 : ∀ a, π (N • a) = 0 → j ((N * 4) • (4 : ℝ)⁻¹ • linear_recurrence_eq_of_computable_lem a) = 0 := fun a ha => by
    rw [mul_smul, four, ← Nat.cast_smul_eq_nsmul ℝ, ← complex_analytic_lt_lem_2, ← hπ, ha, map_zero]
  have sqrtNormIntegralDef : ∀ a, j (N • a) = 0 → j ((N * 4) • a) = 0 := fun a ha => by
    rw [mul_smul, smul_comm, map_nsmul, ha, smul_zero]
  obtain ⟨U₁, v₁, -⟩ := schemes_curves_mem_lem_298 (U := m • U) fun l hl => by
    obtain ⟨_, q⟩ := (hU (m • l) (sqrtNormIntegralDef _ (by rw [map_nsmul, k₂ l hl, smul_zero]))).1
    rw [k₂ l hl, map_zero, map_nsmul] at q
    exact k₁ q.symm
  have v : ∀ a, linear_recurrence_eq_of_computable_lem (((m : ℚ)⁻¹ • U₁) a) = U (linear_recurrence_eq_of_computable_lem a) := fun a => by
    rw [LinearMap.smul_apply, core_arithmetic_lt_lem_684, v₁, LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℝ,
      Rat.cast_inv, Rat.cast_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 m0)]
  have c0 : X.c ≠ 0 := fun c => X.finrankDef_12.sg.complex_analytic_ne_zero_lem_26
    (X.finrankDef_12.sg.artin_galois_prop_lem_1672.cont_eq_lem_16.ext_on abs_eq_lem_938 continuous_const fun x hx => by
      obtain ⟨a, rfl⟩ := CoreArithmeticNs2794.core_arithmetic_exists_lem_1158 hx
      exact (X.finrankDef_12.mvpolyPolyDef_720 a).trans (by rw [c, zero_mul]; rfl))
  refine ⟨(m : ℚ)⁻¹ • U₁, (σ X.c)⁻¹ * d, fun a ha => ⟨inj ?_, ?_, fun b hb => e.injective ?_⟩⟩
  · obtain ⟨_, q⟩ := (hU (linear_recurrence_eq_of_computable_lem a) (sqrtNormIntegralDef _ (by
      rw [← Nat.cast_smul_eq_nsmul ℝ, ← complex_analytic_lt_lem_2, ← hπ, ha, map_zero]))).1
    rw [hπ, v, ← q, ← hπ]
    exact (convexMeasureDef_662 _ γ hσ _).symm
  · have := (hU _ (l1 a ha)).2.1
    rw [← map_nsmul, four, X.finrankDef_12.mvpolyPolyDef_720, map_mul, hσ] at this
    rw [v, mul_assoc, ← this, inv_mul_cancel_left₀ ((map_ne_zero σ).2 c0)]
  · have := (hU _ (l1 a ha)).2.2 _ (l1 b hb)
    simp only [SchemesCurvesNs546.artin_galois_le_lem_2234, LinearMap.mk₂_apply] at this
    simp only [map_smul, PolynomialRingsNs1402.matrix_linear_eq_lem_5380, PolynomialRingsNs1402.matrix_linear_eq_lem_7888] at this
    rw [← hσ, X.finrankDef_12.ex, X.finrankDef_12.ex, ← Complex.ofReal_ratCast, ← Complex.ofReal_ratCast, ← complex_analytic_exists_lem_10,
      ← complex_analytic_exists_lem_10, v, v]
    convert this using 3 <;> push_cast <;> ring

end CoreArithmeticNs1650.CoreArithmeticNs2796

end
