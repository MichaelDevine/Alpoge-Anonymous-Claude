import Proofs.CoreArithmetic.MatrixLinearNs1282MatrixLinearEq
import Proofs.ArtinGalois.CoreArithmeticNs3740LogCardExists

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds.X
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568.MatrixLinearNs1282
open Matrix Polynomial
open L (MatrixLinearNs2814)
open E (AlgClosureLoc10)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
section
variable {n : ℕ} (L : MatrixMatrixSumStruct n) {K : Type} [Field K] (v : Val K)
variable {L v} {g : GL (Fin n) K} {h : IsPolynomialRingsEqPred490 n K} {r : ℝ}
end
variable {D D₁ : PolynomialRingsNs280} {F : AlgClosureLoc10} {ε : CoreArithmeticNs1920 D.n ℂ} {q : ℕ} (b : MatrixLinearNs2072 D D₁ F ε q)
section
variable {K : Type} [Field K] {v : Val K}
end
variable {l : ℕ} [Fact l.Prime] {v : CoreArithmeticNs226 l}
theorem core_arithmetic_eq_lem_20466 [PureShimuraBounds.T.Sc] (convexMeasureDef_422 : T.IsFinrankEqPred26) (hE : IsMatrixExistsPred210) : PureShimura.CoreArithmeticNs2568.T.IsMatrixLinearMemPred82 := by
  intro c c₁
  obtain ⟨N, hN⟩ := convexMeasureDef_422 c₁
  refine ⟨N + 2, fun C C' hC => ⟨0, fun D D' i q s τ q₁ κ l m k hk p0 k₁ g₁ e₁ => ?_⟩⟩
  obtain ⟨-, -, coreArithmeticDef_660, -, -, num, abs_exists_lem_148⟩ := κ.on l m
  rw [coreArithmeticDef_660]
  generalize κ.d l m = d at abs_exists_lem_148
  have hε := s.det_le_lem_16.1.fa.2.2.1
  obtain ⟨Φ, hΦ⟩ := (hE _ _ _ _ _ κ.b hε).1 ℚ_[l] (τ.v l).κ
  have t : CoreArithmeticNs3552 κ.b (τ.v l) d.e₁ := ⟨abs_exists_lem_148.on.1, fun σ n => (abs_exists_lem_148.off σ n).1⟩
  have l1 : (1 : ℝ) ≤ l.1 := Nat.one_le_cast.2 l.2.pos
  have abelianHeightsDef_526 := (τ.pl l m).2.2.2.1
  have ok : ConvexMeasureSitesNs2 κ.D₁.L (τ.v l).toVal c₁ (l.1 ^ q₁.factorization l) := ⟨d.ok.1.1, by
    rw [← matrix_eq_lem_1062 (τ.v l).κ, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← map_natCast (τ.v l).κ, ← map_mul, (τ.v l).nm]
    exact d.ok.1.2⟩
  have e1 {y} (h : d.e *ᵥ y = y) : d.e₁ *ᵥ y = y := by rw [← h, mulVec_mulVec, d.cut.2.2.1]
  have H (k) (hk : k ∈ IsMvpolyPolyTotDegEqZeroPred2 D.L (polynomialRingsDef_1212 l) (l.1 ^ (C * q₁.factorization l))⁻¹) (p0 : mvpoly_poly_eq_zero_of_prime_val_lem (τ.v l) k ∈ CoreArithmeticNs20 τ l) (k₁) (e : k₁ = (Φ ⟨k, hk.1⟩).1.1) :
      (MatrixLinearNs2280 (polynomialRingsDef_1212 l) 1 k₁ ∧ MatrixLinearNs2280 (polynomialRingsDef_1212 l) |((l.1 : ℝ) ^ (C * q₁.factorization l))⁻¹| (k₁ - 1)) ∧
      ∀ h ∈ [d.h, d.h'], MvpolyPolyStruct378 κ.D₁.L (polynomialRingsDef_1212 l) h ((l.1 : ℝ) ^ (τ.a l + C * q₁.factorization l))⁻¹ k₁ := by
    obtain ⟨a1, -, a2⟩ := hΦ ⟨k, hk.1⟩
    rw [← e] at a1 a2
    have core_arithmetic_le_lem_4728 : MatrixLinearNs2280 (polynomialRingsDef_1212 l) 1 k₁ := a1 ▸ matrix_le_lem_146 κ.b one_pos.le (abs_iff_lem_78.1 hk).2.1.1
    refine ⟨⟨core_arithmetic_le_lem_4728, by rw [a1, core_arithmetic_eq_lem_4766]; exact matrix_le_lem_146 κ.b (abs_nonneg _) (abs_iff_lem_78.1 hk).2.1.2⟩, fun h log_height_discr_finrank_exists_lem => ?_⟩
    have z : MatrixLinearNs2588 κ.D₁.L c₁ h := by
      rcases List.mem_pair.1 log_height_discr_finrank_exists_lem with rfl | rfl
      exacts [d.ty.1.sum_prop_of_coeff_lem.1, d.ty.2]
    refine core_arithmetic_prop_lem_896 κ.b hε a2 core_arithmetic_le_lem_4728 (h₀ := τ.h) (fun σ => ?_) (abs_iff_lem_10.1 p0.2).1.2 z (by positivity) (hN _ _ _ _ _ ok _ ((matrix_iff_lem_164 _).2 z)
      (matrix_iff_lem_16.2 (d.IsMvpolyPolyCardExistsPred10.1 h (by rcases List.mem_pair.1 log_height_discr_finrank_exists_lem with rfl | rfl <;> simp)))) (lt_of_le_of_lt ?_ num)
    · rcases List.mem_pair.1 log_height_discr_finrank_exists_lem with rfl | rfl
      · exact (t.cases (e1 d.ty.1.mem.1) σ).imp_right fun ⟨ρ, a, _, b⟩ => ⟨ρ, a, abs_exists_lem_148.on.2.2.1 ▸ b⟩
      · by_cases n : ArtinGaloisNs2186 (τ.v l) i.F σ
        · exact .inl (by rw [← t.on n, ← mulVec_mulVec, ← matrix_linear_eq_lem_120, d.cut.2.2.2.2, artin_galois_eq_zero_lem, mulVec_zero])
        · exact (abs_exists_lem_148.off σ n).2.2.imp_right fun ⟨ρ, a, _, b⟩ => ⟨ρ, a, b⟩
    · generalize q₁.factorization l = β
      rw [abs_of_pos abelianHeightsDef_526, show ((l.1 : ℝ) ^ β) ^ N * (l.1 ^ β * (τ.r l * l.1 ^ β)) * l.1 ^ (τ.a l + C * β) =
        τ.r l * l.1 ^ (τ.a l + (C + (N + 2)) * β) by ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ l1 (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)) abelianHeightsDef_526.le
  obtain ⟨a1, -, a2⟩ := hΦ ⟨k, hk.1⟩
  have mvpolyPolyDef_862 : k₁ = (Φ ⟨k, hk.1⟩).1 := Units.ext (e₁.trans a1.symm)
  obtain ⟨u1, core_arithmetic_eq_lem_20322⟩ := H k hk p0 k₁.1 (by rw [mvpolyPolyDef_862])
  obtain ⟨abelianHeightsDef_260, complexAnalyticDef_38⟩ := H k⁻¹ (inv_mem hk) (map_inv (mvpoly_poly_eq_zero_of_prime_val_lem (τ.v l)) k ▸ inv_mem p0) k₁⁻¹.1
    (by rw [mvpolyPolyDef_862]; exact congrArg (·.1.1) (map_inv Φ ⟨k, hk.1⟩).symm)
  rw [← mvpolyPolyDef_862] at a2
  obtain ⟨⟨⟨mvpoly_poly_eq_lem_222, combinatorics_graph_eq_lem_5482⟩, pt⟩, -⟩ := p0
  replace combinatorics_graph_eq_lem_5482 := fun σ : LinearRecurrenceNs94 => combinatorics_graph_iff_lem_98.1 combinatorics_graph_eq_lem_5482 _ ⟨σ, rfl⟩
  replace pt := fun a m => artin_galois_iff_lem_228.1 (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 pt a) m)
  have a3 : κ.b.J' * k₁.1.map (τ.v l).κ = (mvpoly_poly_eq_zero_of_prime_val_lem (τ.v l) k).1 * κ.b.J' := a2 (.refl ℂ)
  have c1 := (submodule_iff_lem_66.1 g₁).2 _ d.cut.1
  refine ⟨⟨⟨⟨abs_iff_lem_78.2 ⟨g₁, u1, abelianHeightsDef_260⟩, combinatorics_graph_iff_lem_98.2 ?_⟩, artin_galois_iff_lem_228.2 ?_⟩, abs_iff_lem_10.2 ⟨⟨u1.1, core_arithmetic_eq_lem_20322 _ (by simp)⟩, abelianHeightsDef_260.1, complexAnalyticDef_38 _ (by simp)⟩⟩,
    abs_iff_lem_10.2 ⟨⟨u1.1, core_arithmetic_eq_lem_20322 _ (by simp)⟩, abelianHeightsDef_260.1, complexAnalyticDef_38 _ (by simp)⟩⟩
  · rintro _ (rfl | rfl)
    · have := t.matrix_abs_lt_lem_52 (A := d.e * k₁.1) (B := k₁.1 * d.e) (by
        rw [complexAnalyticDef_6, complexAnalyticDef_6, ← Matrix.mul_assoc, ← Matrix.mul_assoc, abs_exists_lem_148.on.2.1, a3, Matrix.mul_assoc, Matrix.mul_assoc, abs_exists_lem_148.on.2.1, a3,
          ← Matrix.mul_assoc, ← Matrix.mul_assoc]
        exact congrArg (· * κ.b.J') (combinatorics_graph_eq_lem_5482 (.refl ℂ)))
      rwa [← mul_assoc, ← mul_assoc, c1, mul_assoc k₁.1, d.cut.2.2.1] at this
    · refine matrix_iff_lem_90 (τ.v l).κ (matrix_linear_eq_of_matrix_lem_688 κ.b fun σ => ?_)
      have := matrix_linear_iff_lem_714.1 ((s.det_le_lem_16.1.ww.2.2.2.2.2.2.2 _ (matrix_linear_mem_lem_1398 (σ.symm : ℂ →+* ℂ) mvpoly_poly_eq_lem_222)).1 (matrix_linear_iff_lem_714.2 (matrix_iff_lem_90 σ (by
        rw [complexAnalyticDef_6, complexAnalyticDef_6]; exact (submodule_le_lem_138 σ (mvpoly_poly_eq_zero_of_prime_val_lem (τ.v l) k).1).symm ▸ combinatorics_graph_eq_lem_5482 σ))) fun a m => artin_galois_iff_lem_228.2 (artin_galois_mem_lem_416 σ (by
        rw [matrix_linear_eq_lem_120]; exact (submodule_le_lem_138 σ (mvpoly_poly_eq_zero_of_prime_val_lem (τ.v l) k).1).symm ▸ pt _ (artin_galois_iff_lem_156 σ m))))
      replace this : s.w.1.map σ * k.1.map (τ.v l).κ = k.1.map (τ.v l).κ * s.w.1.map σ := by
        rw [← submodule_le_lem_138 σ (k.1.map _), ← complexAnalyticDef_6, ← complexAnalyticDef_6]; exact congrArg (Matrix.map · σ) this
      rw [complexAnalyticDef_6, complexAnalyticDef_6, matrix_eq_lem_396, ← Matrix.mul_assoc, ← Matrix.mul_assoc, up κ.b κ.abs_lt_lem_58.2.1, a2, Matrix.mul_assoc, Matrix.mul_assoc,
        up κ.b κ.abs_lt_lem_58.2.1, a2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, this]
  · have e2 : d.e₁ *ᵥ (d.x - d.e *ᵥ d.x) = d.x - d.e *ᵥ d.x := by rw [mulVec_sub, mulVec_mulVec, d.cut.2.2.1, d.cut.2.2.2.1]
    have matrix_linear_eq_lem_9940 : κ.b.J' *ᵥ ((τ.v l).κ ∘ (d.x - d.e *ᵥ d.x)) = τ.x - i.e *ᵥ τ.x := by
      rw [IsArtinGaloisIffPred126, matrix_linear_eq_lem_120, mulVec_sub, mulVec_mulVec, abs_exists_lem_148.on.2.1, ← mulVec_mulVec, abs_exists_lem_148.on.2.2.2]
    have := t.matrix_linear_eq_lem_4294 (x := k₁.1 *ᵥ (d.x - d.e *ᵥ d.x)) (y := d.x - d.e *ᵥ d.x) (by
      rw [matrix_linear_eq_lem_120, mulVec_mulVec, a3, ← mulVec_mulVec, matrix_linear_eq_lem_9940]
      rcases τ.submoduleDef_184.mem.2.2.2.2 with h | h
      · exact pt _ (h ▸ s.det_le_lem_16.1.mu.2.2.2.2.1)
      · rw [h, sub_self, mulVec_zero])
    rwa [mulVec_mulVec, c1, ← mulVec_mulVec, e2] at this
end PureShimura.CoreArithmeticNs2568.MatrixLinearNs1282
