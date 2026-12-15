module
public import Proofs.PolynomialRings.CoreArithmeticNs758PolynomialRings

public section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs758

open Arithmetic2.MatrixLinearNs88 TensorProduct MatrixLinearNs24

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : MatrixLinearNs1642 R K g}
  {B T : Type} [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]

private theorem submodule_le_lem_130 {ι : Type} (y : ι → K) (m : ℕ) :
    abs_exists_lem_108 B y m ≤ Submodule.span B (Set.range fun γ : Fin m → ι => prodDef_62 y γ) := by
  induction m with
  | zero =>
    rw [abs_exists_lem_108, pow_zero, Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span ⟨Fin.elim0, by simp [prodDef_62]⟩
  | succ m ih =>
    rw [abs_exists_lem_108, pow_succ]
    refine (mul_le_mul' ih le_rfl).trans ?_
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨β, rfl⟩, _, ⟨a, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨Fin.snoc β a, by simp [prodDef_62, Fin.prod_univ_castSucc]⟩

private theorem submodule_mem_lem_116 {ι : Type} (y : ι → K) (m : ℕ) (p : abs_exists_lem_108 B y m) :
    p ∈ Submodule.span B (Set.range fun γ : Fin m → ι =>
      (⟨prodDef_62 y γ, matrix_linear_mem_lem_1108 B y γ⟩ : abs_exists_lem_108 B y m)) := by
  have key := submodule_le_lem_130 y m p.2
  rw [show (Set.range fun γ : Fin m → ι => prodDef_62 y γ) = (abs_exists_lem_108 B y m).subtype ''
    Set.range fun γ : Fin m → ι => (⟨prodDef_62 y γ, matrix_linear_mem_lem_1108 B y γ⟩ : abs_exists_lem_108 B y m)
    by rw [← Set.range_comp]; rfl, ← Submodule.map_span] at key
  obtain ⟨q, hq, hqp⟩ := key
  rwa [← Subtype.ext hqp]

omit [Algebra R B] in
private theorem matrix_linear_eq_lem_10738 {𝒟 : MatrixLinearStruct340 F B T} (φ : 𝒟.SchemesCurvesNs576 𝒟) (r : T)
    (z : T ⊗[B] convexMeasureDef_208 B F.coord) : φ.onFun (r • z) = φ.mvpolyPolySuppDef_80 r • φ.onFun z := by
  rw [Algebra.smul_def, map_mul, φ.prop_fld_790, ← Algebra.smul_def]

omit [Algebra R B] in
private theorem matrix_linear_eq_lem_864 {𝒟 : MatrixLinearStruct340 F B T} {t : Tˣ} {φ : 𝒟.SchemesCurvesNs576 𝒟}
    (hφ : IsMatrixEqPred4 t φ) (a : F.val_fld_466) :
    φ.onFun (matrixLinearDef_360 F B T a) = matrixLinearDef_360 F B T a := by
  have h := hφ.1 0 1 (polynomialRingsDef_612 B F.witt_subspace_ne_zero_lem_272 F.origin a)
    (by simp [polynomialRingsDef_612, map_div₀, F.prop_fld_604])
  simpa [matrixLinearDef_360, polynomialRingsDef_374] using h

private theorem matrix_linear_exists_lem_168 [IsScalarTower R B K] {𝒟 : MatrixLinearStruct340 F B T} {t : Tˣ}
    {φ : 𝒟.SchemesCurvesNs576 𝒟} (hφ : IsMatrixEqPred4 t φ)
    (hR : ∀ (d : ℕ) (r : R), F.scale (algebraMap R K r) = 2 ^ d * algebraMap R K r →
      φ.mvpolyPolySuppDef_80 (algebraMap B T (algebraMap R B r)) =
        (t : T) ^ d * algebraMap B T (algebraMap R B r))
    (π : ConvexMeasureNs1584 F B) (l : F.PolynomialRingsNs232) (s : T ⊗[B] abs_exists_lem_108 B F.coord (F.order + 2)) :
    ∃ s', φ.onFun (matrixLinearDef_1342 F B T _ s) = matrixLinearDef_1342 F B T _ s' ∧
      φ.mvpolyPolySuppDef_80 (polynomialRingsDef_1042 B T (π.form l) s) =
        (t : T) ^ F.coreArithmeticDef_1082 * polynomialRingsDef_1042 B T (π.form l) s' := by
  induction s using TensorProduct.inductionOn with
  | add s₁ s₂ h₁ h₂ =>
    obtain ⟨s₁', e₁, f₁⟩ := h₁
    obtain ⟨s₂', e₂, f₂⟩ := h₂
    exact ⟨s₁' + s₂', by rw [map_add, map_add, e₁, e₂, map_add],
      by rw [map_add, map_add, f₁, f₂, map_add, mul_add]⟩
  | tmul r p =>
    refine Submodule.span_induction (p := fun p _ => ∀ r : T, ∃ s',
      φ.onFun (matrixLinearDef_1342 F B T _ (r ⊗ₜ p)) = matrixLinearDef_1342 F B T _ s' ∧
      φ.mvpolyPolySuppDef_80 (polynomialRingsDef_1042 B T (π.form l) (r ⊗ₜ p)) =
        (t : T) ^ F.coreArithmeticDef_1082 * polynomialRingsDef_1042 B T (π.form l) s') ?_ ?_ ?_ ?_
      (submodule_mem_lem_116 F.coord _ p) r
    · rintro _ ⟨γ, rfl⟩ r
      refine ⟨φ.mvpolyPolySuppDef_80 r ⊗ₜ ⟨prodDef_62 F.coord γ, matrix_linear_mem_lem_1108 B F.coord γ⟩, ?_,
        ?_⟩
      · have h := hφ.1 0 r (polynomialRingsDef_474 B F.coord F.origin _
          ⟨prodDef_62 F.coord γ, matrix_linear_mem_lem_1108 B F.coord γ⟩)
          (by simp [polynomialRingsDef_474, prodDef_62, map_div₀, map_prod, F.prop_fld_604])
        simpa using h
      · simp only [polynomialRingsDef_1042, LinearMap.comp_apply, LinearMap.baseChange_tmul,
          LinearEquiv.coe_coe, AlgebraTensorModule.rid_tmul, π.prop_fld_1378, Algebra.smul_def,
          map_mul, hR _ _ (F.prop_fld_286 l γ)]
        ring
    · intro r
      exact ⟨0, by simp⟩
    · intro p q _ _ hp hq r
      obtain ⟨p', e₁, f₁⟩ := hp r
      obtain ⟨q', e₂, f₂⟩ := hq r
      exact ⟨p' + q', by rw [tmul_add, map_add, map_add, e₁, e₂, map_add],
        by rw [tmul_add, map_add, map_add, f₁, f₂, map_add, mul_add]⟩
    · intro b p _ hp r
      rw [← smul_tmul]
      exact hp _

private theorem matrix_linear_exists_lem_352 {π : ConvexMeasureNs1584 F B} {𝒟 : MatrixLinearStruct340 F B T} (hs : π.CombinatoricsGraphNs192 𝒟)
    (hg : IsMatrixLinearEqPred966 F B T) {z : T ⊗[B] convexMeasureDef_208 B F.coord} (hz : z ∈ 𝒟.submoduleDef_2 (F.order + 2)) :
    ∃ s, matrixLinearDef_1342 F B T (F.order + 2) s = z := by
  refine LinearMap.mem_range.1 (((hg.2.2.2.2 _ (Nat.le_add_right _ 2)).2 z).1 fun c => ?_)
  have h := hz c
  rwa [hs.2.2.2.1, hs.2.2.2.2.1] at h

theorem matrix_linear_exists_lem_224 : IsPolynomialRingsEqPred1006 := by
  intro hL R K _ _ _ g F B T _ _ _ _ _ _ π 𝒟 μ t φ hg h_step_hyp_58940 hs hμ hR hφ
  obtain ⟨f, hf⟩ : ∃ f : ℤ, f = F.val_fld_3212 + (g - 1 : ℤ) * F.val_fld_4926 := ⟨_, rfl⟩
  obtain ⟨finrankDef_12, h_finrank_le_hyp_74⟩ : ∃ finrankDef_12 : ℕ, finrankDef_12 = F.val_fld_3212 + g * F.val_fld_4926 := ⟨_, rfl⟩
  refine ⟨⟨fun β => ?_, fun x ω => ?_⟩, ?_⟩
  · rw [hμ.1 β, one_smul, map_prod]
    exact Finset.prod_congr rfl fun i _ => matrix_linear_eq_lem_864 hφ (β i)
  · obtain ⟨E, j, l⟩ := x
    have hu : IsUnit (algebraMap B T (π.prop_fld_930.minor π.base)) := π.val_fld_2844.map _
    have h_step_hyp_22058 : ∀ E', φ.mvpolyPolySuppDef_80 (algebraMap B T (π.prop_fld_930.minor E')) =
        ((t ^ (finrankDef_12 : ℤ) : Tˣ) : T) * algebraMap B T (π.prop_fld_930.minor E') := fun E' => by
      rw [π.polynomial_rings_eq_lem_3164, hR finrankDef_12 _ (h_finrank_le_hyp_74 ▸ (hL R K g F B π).1 E'), zpow_natCast,
        Units.val_pow_eq_pow_val]
    have h_step_hyp_31246 : ∀ i, φ.onFun ((ω : Fin g → T ⊗[B] convexMeasureDef_208 B F.coord) i) =
        ((t ^ matrixLinearDef_1494 F i : Tˣ) : T) • (φ.push ω : Fin g → T ⊗[B] convexMeasureDef_208 B F.coord) i := by
      intro i
      simp only [SchemesCurvesNs262.SchemesCurvesNs576.push, hφ.2, Matrix.diagonal_apply, ite_smul, zero_smul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, smul_smul, ← Units.val_mul, ← zpow_add,
        add_neg_cancel, zpow_zero, Units.val_one, one_smul]
    have h_abs_hyp_36 : ∀ i, φ.mvpolyPolySuppDef_80 (algebraMap B T (π.mvpoly_poly_tot_deg_exists_lem E j i)) •
        φ.onFun ((ω : Fin g → T ⊗[B] convexMeasureDef_208 B F.coord) i) = ((t ^ ((finrankDef_12 : ℤ) + f) : Tˣ) : T) •
          (algebraMap B T (π.mvpoly_poly_tot_deg_exists_lem E j i) • (φ.push ω : Fin g → T ⊗[B] convexMeasureDef_208 B F.coord) i) := by
      intro i
      rw [h_step_hyp_31246, smul_smul, smul_smul]
      congr 1
      simp only [ConvexMeasureNs1584.mvpoly_poly_tot_deg_exists_lem, ConvexMeasureNs1584.mvpolyPolyIdealDef, polynomialRingsDef_886, matrixLinearDef_1494]
      split_ifs <;> simp only [map_mul, mul_one, h_step_hyp_22058]
      · rw [← hf, zpow_add, Units.val_mul]
        ring
      · rw [show (finrankDef_12 : ℤ) + f = finrankDef_12 + finrankDef_12 + -F.val_fld_4926 by rw [hf, h_finrank_le_hyp_74]; push_cast; ring,
          zpow_add, zpow_add, Units.val_mul, Units.val_mul]
        ring
    obtain ⟨s, hs₀⟩ := matrix_linear_exists_lem_352 hs h_step_hyp_58940 (Submodule.smul_mem _ (↑hu.unit⁻¹ : T)
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (algebraMap B T (π.mvpoly_poly_tot_deg_exists_lem E j i))
        (ω.2 i trivial)))
    have h_step_hyp_52650 : algebraMap B T (π.prop_fld_930.minor π.base) • matrixLinearDef_1342 F B T _ s =
        ∑ i, algebraMap B T (π.mvpoly_poly_tot_deg_exists_lem E j i) • (ω : Fin g → T ⊗[B] convexMeasureDef_208 B F.coord) i := by
      rw [hs₀, smul_smul, IsUnit.mul_val_inv, one_smul]
    obtain ⟨s', h_step_hyp_2212, h_step_hyp_40380⟩ := matrix_linear_exists_lem_168 hφ hR π l s
    have h₁ := congrArg φ.onFun h_step_hyp_52650
    rw [matrix_linear_eq_lem_10738, h_step_hyp_2212, h_step_hyp_22058, map_sum] at h₁
    simp only [matrix_linear_eq_lem_10738, h_abs_hyp_36, ← Finset.smul_sum] at h₁
    have h_step_hyp_44046 : algebraMap B T (π.prop_fld_930.minor π.base) •
        matrixLinearDef_1342 F B T _ (((t ^ (-f) : Tˣ) : T) • s') =
          ∑ i, algebraMap B T (π.mvpoly_poly_tot_deg_exists_lem E j i) • (φ.push ω : Fin g → T ⊗[B] convexMeasureDef_208 B F.coord) i := by
      calc _ = ((t ^ (-((finrankDef_12 : ℤ) + f)) : Tˣ) : T) • ((((t ^ (finrankDef_12 : ℤ) : Tˣ) : T) *
            algebraMap B T (π.prop_fld_930.minor π.base)) • matrixLinearDef_1342 F B T _ s') := by
            rw [map_smul, smul_smul, smul_smul, ← mul_assoc, ← Units.val_mul, ← zpow_add,
              show -((finrankDef_12 : ℤ) + f) + finrankDef_12 = -f by ring, mul_comm]
        _ = _ := by
            rw [h₁, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
              Units.val_one, one_smul]
    rw [hμ.2 E j l ω s h_step_hyp_52650, hμ.2 E j l (φ.push ω) _ h_step_hyp_44046, h_step_hyp_40380, map_smul, smul_eq_mul,
      ← mul_assoc, ← Units.val_mul, ← zpow_add]
    congr 1
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, hf]
    congr 2
    ring
  · obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    rw [hφ.2, Matrix.det_diagonal, Fin.prod_univ_succ]
    simp only [matrixLinearDef_1494, Fin.val_zero, Fin.val_succ, Nat.add_one_ne_zero, ↓reduceIte,
      neg_neg, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_mul, ← zpow_add]
    congr 2
    push_cast
    ring

end Arithmetic2.AbelianHeights.CoreArithmeticNs758
