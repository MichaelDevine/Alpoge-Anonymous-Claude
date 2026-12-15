module
public import Proofs.PolynomialRings.CoreArithmeticNs758PolynomialRings

public section

noncomputable section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs758

open Arithmetic2.MatrixLinearNs88 TensorProduct MatrixLinearNs24

private theorem core_arithmetic_eq_lem_6960 {B K : Type} [CommRing B] [Field K] [CharZero K] [Algebra B K]
    (D : Derivation B K K) (d : ℤ) (v : K) : D (2 ^ d * v) = 2 ^ d * D v := by
  simpa using map_ratCast_smul D K K ((2 : ℚ) ^ d) v

private theorem core_arithmetic_eq_lem_9186 {R K B : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ}
    {F : MatrixLinearNs1642 R K g} [CommRing B] [Algebra B K] (a : F.val_fld_466) :
    F.scale ((polynomialRingsDef_612 B F.witt_subspace_ne_zero_lem_272 F.origin a : convexMeasureDef_208 B F.coord) : K) =
      2 ^ (0 : ℤ) * ((polynomialRingsDef_612 B F.witt_subspace_ne_zero_lem_272 F.origin a : convexMeasureDef_208 B F.coord) : K) := by
  simp [polynomialRingsDef_612, F.prop_fld_604]

private theorem core_arithmetic_eq_lem_8300 {R K : Type} [CommRing R] [Field K] [CharZero K] [Algebra R K]
    {g : ℕ} {F : MatrixLinearNs1642 R K g} {B T : Type} [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] [CommRing T] [Algebra B T] (hL : PolynomialRingsStruct76) {π : ConvexMeasureNs1584 F B}
    {𝒟 : MatrixLinearStruct340 F B T} (hs : π.CombinatoricsGraphNs192 𝒟) (i : Fin g) {d : ℤ} {v : convexMeasureDef_208 B F.coord}
    (core_arithmetic_eq_lem_15176 : F.scale v = 2 ^ d * (v : K)) :
    F.scale (𝒟.val_fld_3152 i v : K) = 2 ^ (d + matrixLinearDef_1494 F i) * (𝒟.val_fld_3152 i v : K) := by
  obtain ⟨hm, hf⟩ := hL R K g F B π
  have hg : 1 ≤ g := i.pos
  have key : F.scale (algebraMap B K (π.mvpolyPolyIdealDef i)) * F.scale (𝒟.val_fld_3152 i v : K) =
      2 ^ (((F.val_fld_3212 + (g - 1) * F.val_fld_4926 : ℕ) : ℤ) + d) *
        (algebraMap B K (π.mvpolyPolyIdealDef i) * 𝒟.val_fld_3152 i v) := by
    rw [← map_mul, hs.2.2.2.2.2.2, hf, core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_6960, ← hs.2.2.2.2.2.2,
      zpow_add₀ two_ne_zero, zpow_natCast]
    ring
  by_cases h0 : (i : ℕ) = 0
  · have hw : π.mvpolyPolyIdealDef i = 1 := by simp [ConvexMeasureNs1584.mvpolyPolyIdealDef, polynomialRingsDef_886, h0]
    rw [hw, map_one, map_one, one_mul, one_mul] at key
    rw [key]
    simp only [matrixLinearDef_1494, h0, ↓reduceIte]
    congr 2
    push_cast [Nat.cast_sub hg]
    ring
  · have hw : π.mvpolyPolyIdealDef i = π.prop_fld_930.minor π.base := by simp [ConvexMeasureNs1584.mvpolyPolyIdealDef, polynomialRingsDef_886, h0]
    have coeff_ne_zero_of_val_lem : algebraMap B K (π.mvpolyPolyIdealDef i) ≠ 0 := hw ▸ (π.val_fld_2844.map _).ne_zero
    have hw' : algebraMap B K (π.mvpolyPolyIdealDef i) = algebraMap R K (F.minor π.base) := by
      rw [hw, π.polynomial_rings_eq_lem_3164, ← IsScalarTower.algebraMap_apply]
    rw [hw', hm] at key
    rw [hw'] at coeff_ne_zero_of_val_lem
    refine mul_left_cancel₀
      (mul_ne_zero (pow_ne_zero (F.val_fld_3212 + g * F.val_fld_4926) two_ne_zero) coeff_ne_zero_of_val_lem) ?_
    have e : ((F.val_fld_3212 + (g - 1) * F.val_fld_4926 :          ℕ) : ℤ) + d =
        ((F.val_fld_3212 + g * F.val_fld_4926 : ℕ) : ℤ) + (d        + matrixLinearDef_1494 F i) := by
      simp only [matrixLinearDef_1494, h0, ↓reduceIte]
      push_cast [Nat.cast_sub hg]
      ring
    rw [key, e, zpow_add₀ two_ne_zero, zpow_natCast]
    ring

theorem core_arithmetic_eq_lem_25332 : IsPolynomialRingsEqPred1516 := by
  intro hL hT R K _ _ _ _ g F B T _ _ _ _ _ _ π 𝒟 h _ Γ t σ hs hΓ hσ
  obtain ⟨γ, hγ⟩ := Γ.twist _ (Algebra.TensorProduct.includeRight (R := B) (A := T)).toRingHom
    (Units.map (algebraMap T (T ⊗[B] convexMeasureDef_208 B F.coord)).toMonoidHom t)
  have hγ' (d : ℤ) (v : convexMeasureDef_208 B F.coord) (core_arithmetic_eq_lem_15176 : F.scale v = 2 ^ d * (v : K)) :
      γ v = ((t ^ d : Tˣ) : T) ⊗ₜ[B] v := by
    rw [hγ d v ((hΓ.2 d v).2 core_arithmetic_eq_lem_15176), ← map_zpow, Units.coe_map]
    simp [Algebra.TensorProduct.algebraMap_apply]
  have h_eq_hyp_1154 : ((algebraMap T (T ⊗[B] convexMeasureDef_208 B F.coord)).comp σ).comp (algebraMap B T) =
      γ.comp (algebraMap B (convexMeasureDef_208 B F.coord)) := by
    refine IsLocalization.ringHom_ext (Submonoid.powers h) (RingHom.ext fun r => ?_)
    obtain ⟨D, c, hc, rfl⟩ := F.exists_sum r
    simp only [RingHom.comp_apply, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hx : ((algebraMap B (convexMeasureDef_208 B F.coord) (algebraMap R B (c d)) : convexMeasureDef_208 B F.coord) :
        K) = algebraMap R K (c d) := (IsScalarTower.algebraMap_apply R B K (c d)).symm
    rw [hσ d (c d) (hc d), hγ' d _ (by rw [hx, zpow_natCast]; exact hc d),
      Algebra.algebraMap_eq_smul_one (A := convexMeasureDef_208 B F.coord), tmul_smul,
      smul_tmul', Algebra.smul_def, zpow_natCast]
    simp [Algebra.TensorProduct.algebraMap_apply, mul_comm]
  obtain ⟨ψ, hψ⟩ := hT B T (convexMeasureDef_208 B F.coord) _
    ((algebraMap T _).comp σ) γ fun b => RingHom.congr_fun h_eq_hyp_1154 b
  have nat_deg_eq_of_mvpoly_poly_lem_12 (d : ℤ) (r : T) (v : convexMeasureDef_208 B F.coord) (core_arithmetic_eq_lem_15176 : F.scale v = 2 ^ d * (v : K)) :
      ψ (r ⊗ₜ v) = (((t ^ d : Tˣ) : T) * σ r) ⊗ₜ v := by
    simp [hψ, hγ' d v core_arithmetic_eq_lem_15176, Algebra.TensorProduct.algebraMap_apply, mul_comm]
  have hu (u : (T ⊗[B] convexMeasureDef_208 B F.coord)ˣ) : ψ u = (Units.map ψ.toMonoidHom u : _) := rfl
  have hfix (a : F.val_fld_466) : Units.map ψ.toMonoidHom (matrixLinearDef_360 F B T a) = matrixLinearDef_360 F B T a :=
    Units.ext <| by
      change ψ (1 ⊗ₜ[B] (polynomialRingsDef_612 B F.witt_subspace_ne_zero_lem_272 F.origin a : convexMeasureDef_208 B F.coord)) = 1 ⊗ₜ[B] _
      rw [nat_deg_eq_of_mvpoly_poly_lem_12 0 1 _ (core_arithmetic_eq_lem_9186 a)]
      simp
  have halg (r : T) : ψ (algebraMap T _ r) = algebraMap T _ (σ r) := by
    simpa [Algebra.TensorProduct.algebraMap_apply] using nat_deg_eq_of_mvpoly_poly_lem_12 0 r 1 (by simp)
  have h_step_hyp_18522 (i : Fin g) (s : T) (v : convexMeasureDef_208 B F.coord) :
      𝒟.field i (s ⊗ₜ v) = s ⊗ₜ 𝒟.val_fld_3152 i v := by
    have e (w : convexMeasureDef_208 B F.coord) : s ⊗ₜ[B] w = s • 𝒟.red w := by
      rw [hs.2.1, smul_tmul', smul_eq_mul, mul_one]
    rw [e, Derivation.map_smul, 𝒟.prop_fld_162, ← e]
  refine ⟨{ mvpolyPolySuppDef_80 := σ
            onFun := ψ
            matrix := Matrix.diagonal fun i => ((t ^ (-matrixLinearDef_1494 F i) : Tˣ) : T)
            prop_fld_790 := halg
            prop_fld_2246 := fun c z hz => ?_
            prop_fld_1334 := fun c => by rw [hs.2.2.2.2.1 c, hu, map_inv, hfix]
            sum_eq_fld := fun i z => ?_ }, rfl, nat_deg_eq_of_mvpoly_poly_lem_12, rfl⟩
  · rw [hs.2.2.2.1] at hz ⊢
    induction hz using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      rw [hu, map_mul, map_inv, hfix, hfix]
      exact Algebra.subset_adjoin ⟨a, rfl⟩
    | algebraMap r => exact halg r ▸ Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy => exact (map_add ψ x y).symm ▸ add_mem hx hy
    | mul x y _ _ hx hy => exact (map_mul ψ x y).symm ▸ mul_mem hx hy
  · simp only [Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, smul_add, hx, hy]
    | tmul r v =>
      have core_arithmetic_eq_lem_15176 : v ∈ AddSubgroup.closure (⋃ d, Γ.degree d) := Γ.deg_eq_fld_2 ▸ trivial
      induction core_arithmetic_eq_lem_15176 using AddSubgroup.closure_induction with
      | mem v core_arithmetic_eq_lem_15176 =>
        obtain ⟨d, hd⟩ := Set.mem_iUnion.1 core_arithmetic_eq_lem_15176
        have hd' := (hΓ.2 d v).1 hd
        rw [nat_deg_eq_of_mvpoly_poly_lem_12 d r v hd', h_step_hyp_18522, h_step_hyp_18522, nat_deg_eq_of_mvpoly_poly_lem_12 _ r _ (core_arithmetic_eq_lem_8300 hL hs i hd'),
          smul_tmul', smul_eq_mul, ← mul_assoc, ← Units.val_mul, ← zpow_add,
          neg_add_cancel_comm_assoc]
      | zero => simp
      | add v w _ _ core_arithmetic_eq_lem_15176 hw => simp only [tmul_add, map_add, smul_add, core_arithmetic_eq_lem_15176, hw]
      | neg v _ core_arithmetic_eq_lem_15176 => simp only [tmul_neg, map_neg, smul_neg, core_arithmetic_eq_lem_15176]

end Arithmetic2.AbelianHeights.CoreArithmeticNs758
