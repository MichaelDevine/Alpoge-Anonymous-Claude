module
public import Proofs.PolynomialRings.CoreArithmeticNs758PolynomialRings

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs758

open Arithmetic2.MatrixLinearNs88 TensorProduct MatrixLinearNs24

private theorem submodule_le_lem_130 {B K ι : Type} [CommRing B] [Field K] [Algebra B K]
    (y : ι → K) (m : ℕ) :
    abs_exists_lem_108 B y m ≤ Submodule.span B (Set.range (prodDef_62 y : (Fin m → ι) → K)) := by
  induction m with
  | zero =>
    rw [abs_exists_lem_108, pow_zero, Submodule.one_eq_span]
    exact Submodule.span_mono (by rintro _ rfl; exact ⟨Fin.elim0, by simp [prodDef_62]⟩)
  | succ m ih =>
    rw [abs_exists_lem_108, pow_succ]
    refine (mul_le_mul' ih le_rfl).trans ?_
    rw [Submodule.span_mul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨β, rfl⟩, _, ⟨a, rfl⟩, rfl⟩
    exact ⟨Fin.snoc β a, by simp [prodDef_62, Fin.prod_univ_castSucc]⟩

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : MatrixLinearNs1642 R K g}
  {B T B' T' : Type} [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
  [CommRing B'] [Algebra R B'] [Algebra B' K] [CommRing T'] [Algebra B' T']
  {π : ConvexMeasureNs1584 F B} {π' : ConvexMeasureNs1584 F B'} {𝒟 : MatrixLinearStruct340 F B T} {h_step_hyp_48896 : MatrixLinearStruct340 F B' T'}
  {φ : 𝒟.SchemesCurvesNs412 h_step_hyp_48896}

private theorem matrix_linear_eq_lem_864 (hφ : IsPolynomialRingsPropPred π π' φ) (a : F.val_fld_466) :
    φ.onFun (matrixLinearDef_360 F B T a) = matrixLinearDef_360 F B' T' a := by
  change φ.onFun ((1 : T) ⊗ₜ (polynomialRingsDef_612 B F.witt_subspace_ne_zero_lem_272 F.origin a : convexMeasureDef_208 B F.coord)) =
    (1 : T') ⊗ₜ (polynomialRingsDef_612 B' F.witt_subspace_ne_zero_lem_272 F.origin a : convexMeasureDef_208 B' F.coord)
  rw [hφ.2.1, map_one]
  exact congrArg _ (Subtype.ext (hφ.1 _))

private theorem matrix_linear_eq_lem_10786 (hs : π.CombinatoricsGraphNs192 𝒟) (hs' : π'.CombinatoricsGraphNs192 h_step_hyp_48896) (b : B) :
    φ.mvpolyPolySuppDef_80 (algebraMap B T b) = algebraMap B' T' (φ.onBase b) := by
  have h := φ.schemes_curves_eq_lem_680 b
  rw [hs.1, hs'.1] at h
  exact h.symm

omit [Algebra R B] [Algebra R B'] in
private theorem matrix_linear_eq_lem_10738 (t : T) (z : T ⊗[B] convexMeasureDef_208 B F.coord) :
    φ.onFun (t • z) = φ.mvpolyPolySuppDef_80 t • φ.onFun z := by
  rw [Algebra.smul_def, map_mul, φ.prop_fld_790, ← Algebra.smul_def]

variable (π π' φ) in
private def MatrixLinearNs2306 (t : T ⊗[B] abs_exists_lem_108 B F.coord (F.order + 2)) : Prop :=
  ∃ t' : T' ⊗[B'] abs_exists_lem_108 B' F.coord (F.order + 2),
    matrixLinearDef_1342 F B' T' _ t' = φ.onFun (matrixLinearDef_1342 F B T _ t) ∧
      ∀ l, polynomialRingsDef_1042 B' T' (π'.form l) t' = φ.mvpolyPolySuppDef_80 (polynomialRingsDef_1042 B T (π.form l) t)

private theorem MatrixLinearNs2306.add {t s : T ⊗[B] abs_exists_lem_108 B F.coord (F.order + 2)}
    (ht : MatrixLinearNs2306 π π' φ t) (hs : MatrixLinearNs2306 π π' φ s) : MatrixLinearNs2306 π π' φ (t + s) := by
  obtain ⟨t', ht₁, ht₂⟩ := ht
  obtain ⟨s', hs₁, hs₂⟩ := hs
  exact ⟨t' + s', by simp [ht₁, hs₁], fun l => by simp [ht₂, hs₂]⟩

private theorem matrix_linear_prop_lem_1078 (hφ : IsPolynomialRingsPropPred π π' φ) (hs : π.CombinatoricsGraphNs192 𝒟)
    (hs' : π'.CombinatoricsGraphNs192 h_step_hyp_48896) (hR : ∀ r, φ.onBase (algebraMap R B r) = algebraMap R B' r)
    (t : T ⊗[B] abs_exists_lem_108 B F.coord (F.order + 2)) : MatrixLinearNs2306 π π' φ t := by
  have hle : Submodule.span B (Set.range (prodDef_62 F.coord : (Fin (F.order + 2) → _) → K)) ≤
      abs_exists_lem_108 B F.coord (F.order + 2) :=
    Submodule.span_le.2 (Set.range_subset_iff.2 (matrix_linear_mem_lem_1108 B F.coord))
  induction t using TensorProduct.inductionOn with
  | add t s ht hs => exact ht.add hs
  | tmul r s =>
    obtain ⟨s, polynomial_rings_eq_of_mvpoly_poly_lem_560⟩ := s
    refine Submodule.span_induction
      (p := fun x hx => ∀ r, MatrixLinearNs2306 π π' φ (r ⊗ₜ ⟨x, hle hx⟩)) ?_ ?_ ?_ ?_
      (submodule_le_lem_130 F.coord _ polynomial_rings_eq_of_mvpoly_poly_lem_560) r
    · rintro _ ⟨γ, rfl⟩ r
      refine ⟨φ.mvpolyPolySuppDef_80 r ⊗ₜ ⟨prodDef_62 F.coord γ, matrix_linear_mem_lem_1108 _ _ _⟩, ?_, fun l => ?_⟩
      · simp only [LinearMap.baseChange_tmul, hφ.2.1]
        exact congrArg _ (Subtype.ext (by rw [hφ.1]; rfl))
      · simp [polynomialRingsDef_1042, π.prop_fld_1378, π'.prop_fld_1378, Algebra.smul_def,
          matrix_linear_eq_lem_10786 hs hs', hR]
    · intro r
      have h0 : (⟨0, hle (zero_mem _)⟩ : abs_exists_lem_108 B F.coord (F.order + 2)) = 0 := rfl
      rw [h0, tmul_zero]
      exact ⟨0, by simp, fun l => by simp⟩
    · intro x y hx hy ihx ihy r
      have h := (ihx r).add (ihy r)
      rwa [← tmul_add] at h
    · intro b x hx ih r
      have h := ih (b • r)
      rwa [smul_tmul] at h

private theorem sum_exists_lem_156 (h_step_hyp_58940 : IsMatrixLinearEqPred966 F B T) (hs : π.CombinatoricsGraphNs192 𝒟) (ω : 𝒟.forms)
    (E : Fin g → F.val_fld_2828) (j : Fin g) :
    ∃ t, algebraMap B T (π.prop_fld_930.minor π.base) • matrixLinearDef_1342 F B T (F.order + 2) t =
      ∑ i, algebraMap B T (π.mvpoly_poly_tot_deg_exists_lem E j i) • (ω : Fin g → T ⊗[B] convexMeasureDef_208 B F.coord) i := by
  have hz : ∑ i, algebraMap B T (π.mvpoly_poly_tot_deg_exists_lem E j i) • (ω : Fin g → T ⊗[B] convexMeasureDef_208 B F.coord) i ∈
      𝒟.submoduleDef_2 (F.order + 2) :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (ω.2 i trivial)
  obtain ⟨s, hs'⟩ := ((h_step_hyp_58940.2.2.2.2 (F.order + 2) (by omega)).2 _).1 fun c => by
    simpa only [hs.2.2.2.1, hs.2.2.2.2.1] using hz c
  obtain ⟨u, hu⟩ := π.val_fld_2844.map (algebraMap B T)
  refine ⟨(↑u⁻¹ : T) • s, ?_⟩
  rw [map_smul, smul_smul, ← hu, Units.mul_inv, one_smul, hs']

private theorem matrix_linear_prop_of_sum_lem_80 (hF : IsInjSumEqPred) (hφ : IsPolynomialRingsPropPred π π' φ)
    (hs : π.CombinatoricsGraphNs192 𝒟) (hs' : π'.CombinatoricsGraphNs192 h_step_hyp_48896)
    (hR : ∀ r, φ.onBase (algebraMap R B r) = algebraMap R B' r) (ω : 𝒟.forms)
    (E : Fin g → F.val_fld_2828) (j : Fin g) {t : T ⊗[B] abs_exists_lem_108 B F.coord (F.order + 2)}
    {t' : T' ⊗[B'] abs_exists_lem_108 B' F.coord (F.order + 2)}
    (ht : algebraMap B T (π.prop_fld_930.minor π.base) • matrixLinearDef_1342 F B T _ t =
      ∑ i, algebraMap B T (π.mvpoly_poly_tot_deg_exists_lem E j i) • (ω : Fin g → T ⊗[B] convexMeasureDef_208 B F.coord) i)
    (ht' : matrixLinearDef_1342 F B' T' _ t' = φ.onFun (matrixLinearDef_1342 F B T _ t)) :
    algebraMap B' T' (π'.prop_fld_930.minor π'.base) • matrixLinearDef_1342 F B' T' _ t' =
      ∑ b, algebraMap B' T' (π'.mvpoly_poly_tot_deg_exists_lem E j b) •
        (φ.push ω : Fin g → T' ⊗[B'] convexMeasureDef_208 B' F.coord) b := by
  have artin_galois_exists_of_submodule_matrix_lem : ∀ E, φ.onBase (π.prop_fld_930.minor E) = π'.prop_fld_930.minor E := fun E => by
    rw [π.polynomial_rings_eq_lem_3164, hR, π'.polynomial_rings_eq_lem_3164]
  have hw : ∀ i, φ.onBase (π.mvpolyPolyIdealDef i) = polynomialRingsDef_886 (π'.prop_fld_930.minor π.base) i := by
    intro i
    simp only [ConvexMeasureNs1584.mvpolyPolyIdealDef, polynomialRingsDef_886]
    split_ifs <;> simp [artin_galois_exists_of_submodule_matrix_lem]
  have h_eq_hyp_8270 := fun b i => hφ.2.2 b i
  simp only [ConvexMeasureNs1584.mvpoly_poly_tot_deg_exists_lem, map_mul, artin_galois_exists_of_submodule_matrix_lem, hw] at h_eq_hyp_8270
  have h := congrArg φ.onFun ht
  simp only [matrix_linear_eq_lem_10738, map_sum, ← ht', matrix_linear_eq_lem_10786 hs hs', ConvexMeasureNs1584.mvpoly_poly_tot_deg_exists_lem, map_mul, artin_galois_exists_of_submodule_matrix_lem,
    hw] at h
  have hunit : IsUnit (algebraMap B' T' (π'.prop_fld_930.minor π.base)) := by
    simpa [artin_galois_exists_of_submodule_matrix_lem] using (π.val_fld_2844.map φ.onBase).map (algebraMap B' T')
  refine (hunit.smul_left_cancel).1 ?_
  rw [smul_comm, h]
  simp only [SchemesCurvesNs262.SchemesCurvesNs576.push, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  have artin_galois_mem_lem_526 := (hF B' K F.val_fld_466 F.val_fld_2828 g F.coord π'.prop_fld_930 π'.injective).2.1
    π'.base E j (π.base a)
  rw [← mul_assoc, ← map_mul, artin_galois_mem_lem_526, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [ConvexMeasureNs1584.mvpoly_poly_tot_deg_exists_lem, map_mul]
  linear_combination (-algebraMap B' T' (π'.prop_fld_930.minor (Function.update E j (π'.base b))))
    * h_eq_hyp_8270 b a

theorem matrix_linear_eq_lem_1996 : IsPolynomialRingsEqPred954 := by
  intro hF R K _ _ _ g F B T _ _ _ _ _ π B' T' _ _ _ _ _ π' 𝒟 h_step_hyp_48896 μ μ' φ h_step_hyp_58940 hs hs' hμ hμ' hR hφ
  refine ⟨fun β => ?_, ?_⟩
  · rw [one_smul, hμ.1, hμ'.1, map_prod]
    exact Finset.prod_congr rfl fun i _ => matrix_linear_eq_lem_864 hφ (β i)
  · rintro ⟨E, j, l⟩ ω
    obtain ⟨t, ht⟩ := sum_exists_lem_156 h_step_hyp_58940 hs ω E j
    obtain ⟨t', ht'₁, ht'₂⟩ := matrix_linear_prop_lem_1078 hφ hs hs' hR t
    rw [one_mul, hμ.2 E j l ω t ht, ← ht'₂,
      hμ'.2 E j l _ t' (matrix_linear_prop_of_sum_lem_80 hF hφ hs hs' hR ω E j ht ht'₁)]

end Arithmetic2.AbelianHeights.CoreArithmeticNs758
