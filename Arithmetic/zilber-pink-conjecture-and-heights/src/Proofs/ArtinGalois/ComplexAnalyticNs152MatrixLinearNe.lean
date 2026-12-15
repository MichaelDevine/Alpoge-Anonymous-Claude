import Proofs.PolynomialRings.PolynomialRingsNs1402CoreArithmeticNs1934
import Proofs.CoreArithmetic.PolynomialRingsNs1402MonoEq66
import Proofs.ArtinGalois.ComplexAnalyticNs152ArtinGaloisEq
import Proofs.CoreArithmetic.CoreArithmeticNs186CoreArithmeticLe
import Proofs.PolynomialRings.PolynomialRingsNs274PolynomialRingsLe
import Proofs.ArtinGalois.ArtinGaloisNs1866Matrix
import Proofs.MatrixLinear.MatrixLinearNs1484SumEq20

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs1402.ComplexAnalyticNs152
open PureShimura PureShimura.H PureShimura.L PureShimura.H.MatrixLinearNs1606 Matrix
open Complex hiding exp
open NormedSpace (exp)

variable {D : PolynomialRingsNs280} {y : IsPolynomialRingsEqPred490 D.n ℝ} {a : ℂ} {M M' N : CoreArithmeticNs1920 D.n ℂ}

theorem matrix_linear_ne_zero_lem_398 (σ : ℂ ≃+* ℂ) (a : ℂ) (M : CoreArithmeticNs1920 D.n ℂ) : σ.mapMatrix (a • M) = σ a • σ.mapMatrix M := Matrix.ext fun _ _ => map_mul σ _ _
variable (D y) in
def J (σ : ℂ ≃+* ℂ) : CoreArithmeticNs1920 D.n ℂ := ad D.L ℂ (σ ∘ mvpoly_poly_eq_lem_10 y)
theorem matrix_eq_lem_526 (σ : ℂ ≃+* ℂ) : σ.mapMatrix (IsPolyCoeffNatDegNeZeroPred D.L (mvpoly_poly_eq_lem_10 y)) = σ I • J D y σ :=
  (matrix_linear_ne_zero_lem_398 σ _ _).trans (congrArg (σ I • ·) (matrix_sum_eq_lem_132 σ.toRingHom (mvpoly_poly_eq_lem_10 y)))
theorem IsMatrixLinearMemPred2 (σ : ℂ ≃+* ℂ) : σ.mapMatrix (D.mvpoly_poly_coeff_ne_zero_lem y) = (2 : ℂ)⁻¹ • (σ I • J D y σ * σ I • J D y σ - σ I • J D y σ) ∧
    σ.mapMatrix (D.pm y) = (2 : ℂ)⁻¹ • (σ I • J D y σ + σ I • J D y σ * σ I • J D y σ) := by
  simp only [core_arithmetic_iff_lem_1020, core_arithmetic_eq_lem_25652, coreArithmeticDef_2384, coreArithmeticDef_1290, matrix_linear_ne_zero_lem_398, map_sub, map_add, map_mul, matrix_eq_lem_526, map_inv₀, map_ofNat, and_self]
theorem core_arithmetic_prop_lem_900 (σ : ℂ ≃+* ℂ) : (core_arithmetic_le_lem_90 D y a).map σ = σ a • σ.mapMatrix (D.mvpoly_poly_coeff_ne_zero_lem y) + (σ a)⁻¹ • σ.mapMatrix (D.pm y) +
    (1 - σ.mapMatrix (D.mvpoly_poly_coeff_ne_zero_lem y) - σ.mapMatrix (D.pm y)) := by
  show σ.mapMatrix _ = _
  simp only [core_arithmetic_le_lem_90, matrix_linear_ne_zero_lem_398, map_sub, map_add, map_one, map_inv₀]
theorem matrix_eq_lem_732 {σ : ℂ ≃+* ℂ} (h : Commute (J D y σ) M) : Commute (σ.mapMatrix (D.mvpoly_poly_coeff_ne_zero_lem y)) M ∧ Commute (σ.mapMatrix (D.pm y)) M := by
  have := h.smul_left (σ I)
  rw [(IsMatrixLinearMemPred2 σ).1, (IsMatrixLinearMemPred2 σ).2]
  exact ⟨((this.mul_left this).sub_left this).smul_left _, (this.add_left (this.mul_left this)).smul_left _⟩
theorem polynomial_rings_exists_lem {x : IsPolynomialRingsEqPred490 D.n ℂ} (h : ∀ σ, J D y σ *ᵥ x = 0) (l : List (ℂ ≃+* ℂ)) :
    (l.map fun σ : ℂ ≃+* ℂ => (core_arithmetic_le_lem_90 D y a).map σ).prod *ᵥ x = x :=
  List.prod_induction (· *ᵥ x = x) (fun _ _ p q => by rw [← mulVec_mulVec, q, p]) (one_mulVec x) (List.forall_mem_map.2 fun σ _ => by
    simp only [core_arithmetic_prop_lem_900, (IsMatrixLinearMemPred2 σ).1, (IsMatrixLinearMemPred2 σ).2, add_mulVec, sub_mulVec, smul_mulVec, ← mulVec_mulVec, h, mulVec_zero, smul_zero, sub_zero,
      add_zero, zero_add, one_mulVec])
variable (D y) in
def WittSubspaceNs304 (M : CoreArithmeticNs1920 D.n ℂ) : Prop := ∃ Z, (∀ N, (∀ σ, Commute N (J D y σ)) → Commute N (ad D.L ℂ Z)) ∧ M = exp (ad D.L ℂ Z)
theorem WittSubspaceNs304.sum_iff_lem (h : WittSubspaceNs304 D y M) (k : ∀ σ, Commute N (J D y σ)) : Commute N M := let ⟨_, p, e⟩ := h; e ▸ artin_galois_eq_of_matrix_lem_98 (p N k)
variable (c : D.CombinatoricsGraphNs366 y)
include c
theorem artin_galois_eq_lem_8128 (σ τ : ℂ ≃+* ℂ) : Commute (J D y σ) (J D y τ) := by
  have := matrix_linear_eq_lem_4996 (L := D.L) (mvpoly_poly_eq_lem_10 y) (σ.trans τ.symm ∘ mvpoly_poly_eq_lem_10 y)
  rw [show ad D.L ℂ (mvpoly_poly_eq_lem_10 y) *ᵥ _ = 0 from artin_galois_eq_zero_lem_166 c _, sum_eq_zero_lem_176] at this
  have := Commute.map (sub_eq_zero.1 this.symm).symm τ.toRingHom.mapMatrix
  rwa [matrix_sum_eq_lem_132, matrix_sum_eq_lem_132, show τ.toRingHom ∘ σ.trans τ.symm ∘ mvpoly_poly_eq_lem_10 y = σ ∘ mvpoly_poly_eq_lem_10 y from funext fun _ => τ.apply_symm_apply _] at this
theorem sum_eq_lem_32 (a0 : a ≠ 0) (σ : ℂ ≃+* ℂ) : WittSubspaceNs304 D y ((core_arithmetic_le_lem_90 D y a).map σ) ∧
    (core_arithmetic_le_lem_90 D y a).map σ * σ.mapMatrix (D.mvpoly_poly_coeff_ne_zero_lem y) = σ a • σ.mapMatrix (D.mvpoly_poly_coeff_ne_zero_lem y) ∧
    (core_arithmetic_le_lem_90 D y a).map σ * σ.mapMatrix (D.pm y) = (σ a)⁻¹ • σ.mapMatrix (D.pm y) ∧ (core_arithmetic_le_lem_90 D y a).map σ *
      (1 - σ.mapMatrix (D.mvpoly_poly_coeff_ne_zero_lem y) - σ.mapMatrix (D.pm y)) = (1 : ℂ) • (1 - σ.mapMatrix (D.mvpoly_poly_coeff_ne_zero_lem y) - σ.mapMatrix (D.pm y)) := by
  have h := congrArg σ.mapMatrix (core_arithmetic_eq_lem_23454 (connectedComponentIn_subset _ _ c.1) : CoreArithmeticNs158 D.L (mvpoly_poly_eq_lem_10 y))
  rw [map_mul, map_mul, matrix_eq_lem_526] at h
  obtain ⟨e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662⟩ := convexMeasureDef_696 h (IsMatrixLinearMemPred2 σ).1 (IsMatrixLinearMemPred2 σ).2 ((map_ne_zero σ).2 a0)
  rw [core_arithmetic_prop_lem_900, ← matrix_linear_eq_lem_662]
  exact ⟨⟨-log (σ a) • σ I • σ ∘ mvpoly_poly_eq_lem_10 y, fun N k => by rw [matrix_linear_eq_zero_lem_1314, matrix_linear_eq_zero_lem_1314]; exact ((k σ).smul_right _).smul_right _,
    by rw [matrix_linear_eq_zero_lem_1314, matrix_linear_eq_zero_lem_1314]; rfl⟩, e1, e2, matrix_linear_eq_lem_9940⟩
theorem WittSubspaceNs304.artin_galois_ne_zero_lem_12 (h : WittSubspaceNs304 D y M) (h' : WittSubspaceNs304 D y M') : Commute M M' := h'.sum_iff_lem fun σ => (h.sum_iff_lem (artin_galois_eq_lem_8128 c σ)).symm
theorem mono_prod_mem_lem (a0 : a ≠ 0) (l : List (ℂ ≃+* ℂ)) : WittSubspaceNs304 D y (l.map fun σ : ℂ ≃+* ℂ => (core_arithmetic_le_lem_90 D y a).map σ).prod :=
  List.prod_induction (WittSubspaceNs304 D y) (fun _ _ ⟨Z, p, e⟩ ⟨Z', p', e'⟩ => ⟨Z + Z', fun N k => matrix_linear_eq_lem_7480 Z Z' ▸ (p N k).add_right (p' N k), by
    rw [e, e', matrix_linear_eq_lem_7480, exp_add_of_commute _ _ (p' _ fun σ => (p _ (artin_galois_eq_lem_8128 c σ)).symm)]⟩)
    ⟨0, fun N _ => by rw [sum_eq_zero_lem_176]; exact .zero_right _, by rw [sum_eq_zero_lem_176, NormedSpace.exp_zero]⟩
    (List.forall_mem_map.2 fun σ _ => (sum_eq_lem_32 c a0 σ).1)
theorem WittSubspaceNs304.cont_measurable_norm_eq_lem (h : WittSubspaceNs304 D y M) (r : M.map (starRingEnd ℂ) = M) : ∃ x, M * M = (exp (ad D.L ℝ x)).map ofReal := by
  obtain ⟨Z, p, e⟩ := h
  have k : (ad D.L ℂ Z).map (starRingEnd ℂ) = ad D.L ℂ (starRingEnd ℂ ∘ Z) := matrix_sum_eq_lem_132 (starRingEnd ℂ) Z
  refine ⟨fun i => 2 * (Z i).re, ?_⟩
  rw [N.MatrixLinearNs1484.cont_matrix_eq_lem_16, ← matrix_eq_lem_400, show mvpoly_poly_eq_lem_10 (fun i => 2 * (Z i).re) = Z + starRingEnd ℂ ∘ Z from funext fun i => (add_conj (Z i)).symm,
    matrix_linear_eq_lem_7480, exp_add_of_commute _ _ (p _ fun σ => ?_).symm, ← k, ← matrix_eq_lem_1216, ← e, r]
  have := (p _ (artin_galois_eq_lem_8128 c (σ.trans starRingAut))).symm.map (starRingEnd ℂ).mapMatrix
  rwa [J, matrix_sum_eq_lem_132, matrix_sum_eq_lem_132, show starRingEnd ℂ ∘ σ.trans starRingAut ∘ mvpoly_poly_eq_lem_10 y = σ ∘ mvpoly_poly_eq_lem_10 y from funext fun _ => star_star _] at this
theorem top (a0 : a ≠ 0) {O : ValuationSubring ℂ} (l : List (ℂ ≃+* ℂ)) (h : ∀ σ ∈ l, O.valuation (σ a) = 1) :
    ∀ x, x ∈ S O (l.map fun σ : ℂ ≃+* ℂ => (core_arithmetic_le_lem_90 D y a).map σ).prod 1 := by
  induction l with
  | nil => exact fun x => artin_galois_eq_zero_lem_990 rfl ((one_mulVec x).trans (one_smul _ _).symm)
  | cons σ l ih =>
    intro x
    replace ih := ih fun τ m => h τ (List.mem_cons_of_mem _ m)
    obtain ⟨p, q⟩ := matrix_eq_lem_732 ((mono_prod_mem_lem c a0 l).sum_iff_lem (artin_galois_eq_lem_8128 c σ))
    obtain ⟨-, e1, e2, matrix_linear_eq_lem_9940⟩ := sum_eq_lem_32 c a0 σ
    have v := h σ List.mem_cons_self
    have := add_mem (add_mem (artin_galois_mem_of_val_lem_24 (π := 1) p e1 (by rw [v, map_one]) ih x) (artin_galois_mem_of_val_lem_24 q e2 (by rw [map_inv₀, v, inv_one, map_one]) ih x))
      (artin_galois_mem_of_val_lem_24 (((Commute.one_left _).sub_left p).sub_left q) matrix_linear_eq_lem_9940 rfl ih x)
    rwa [← add_mulVec, ← add_mulVec, sub_sub, add_sub_cancel, one_mulVec] at this
theorem linear_recurrence_le_lem {K : AlgClosureLoc10} [FiniteDimensional ℚ K] [IsGalois ℚ K] (matrix_eq_lem_622 : I ∈ K) (matrix_linear_eventually_of_submodule_lem_4 : ∀ i, mvpoly_poly_eq_lem_10 y i ∈ K) {s : (K ≃ₐ[ℚ] K) → ℂ ≃+* ℂ}
    (hs : ∀ (τ : K ≃ₐ[ℚ] K) (a : K), s τ a = τ a) {l : List (K ≃ₐ[ℚ] K)} (l1 : l.Nodup) (sqrtNormIntegralDef : ∀ τ, τ ∈ l) (matrixLinearDef_800 : a ∈ K) (a0 : a ≠ 0) :
    ∃ g : CoreArithmeticNs1920 D.n ℚ, g.map Rat.cast = ((l.map s).map fun σ : ℂ ≃+* ℂ => (core_arithmetic_le_lem_90 D y a).map σ).prod := by
  let ι : CoreArithmeticNs1920 D.n K →+* CoreArithmeticNs1920 D.n ℂ := (algebraMap K ℂ).mapMatrix
  have inj : Function.Injective ι := map_injective (algebraMap K ℂ).injective
  have matrix_linear_le_lem_2338 : ∀ a ∈ K, ∀ M ∈ ι.range, a • M ∈ ι.range := fun a h _ ⟨M, e⟩ => e ▸ ⟨(⟨a, h⟩ : K) • M, rfl⟩
  have abelianHeightsDef_526 : D.artinGaloisDef_152 y ∈ ι.range := ⟨ad D.L K fun i => ⟨_, matrix_linear_eventually_of_submodule_lem_4 i⟩, matrix_sum_eq_lem_132 _ _⟩
  have linear_recurrence_eq_lem_500 : (2 : ℂ)⁻¹ ∈ K := inv_mem (ofNat_mem K 2)
  have r1 : D.mvpoly_poly_coeff_ne_zero_lem y ∈ ι.range := neg_mem (matrix_linear_le_lem_2338 _ linear_recurrence_eq_lem_500 _ (add_mem (matrix_linear_le_lem_2338 _ matrix_eq_lem_622 _ abelianHeightsDef_526) (pow_mem abelianHeightsDef_526 2)))
  have r2 : D.pm y ∈ ι.range := matrix_linear_le_lem_2338 _ linear_recurrence_eq_lem_500 _ (sub_mem (matrix_linear_le_lem_2338 _ matrix_eq_lem_622 _ abelianHeightsDef_526) (pow_mem abelianHeightsDef_526 2))
  obtain ⟨m, hm⟩ : core_arithmetic_le_lem_90 D y a ∈ ι.range := add_mem (add_mem (matrix_linear_le_lem_2338 _ matrixLinearDef_800 _ r1) (matrix_linear_le_lem_2338 _ (inv_mem matrixLinearDef_800) _ r2))
    (sub_mem (sub_mem (one_mem _) r1) r2)
  have e : ∀ τ : K ≃ₐ[ℚ] K, (core_arithmetic_le_lem_90 D y a).map (s τ) = ι (m.map τ) := fun τ => hm ▸ Matrix.ext fun i j => hs τ _
  have mp : ∀ ρ τ : K ≃ₐ[ℚ] K, (ρ : K →+* K).mapMatrix (m.map τ) = m.map (ρ * τ) := fun _ _ => rfl
  have c2 : ∀ ρ τ : K ≃ₐ[ℚ] K, Commute (m.map ρ) (m.map τ) := fun ρ τ =>
    Commute.of_map inj (by rw [← e, ← e]; exact (sum_eq_lem_32 c a0 _).1.artin_galois_ne_zero_lem_12 c (sum_eq_lem_32 c a0 _).1)
  choose g hg using fun i j => (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ)
    ((l.map fun τ : K ≃ₐ[ℚ] K => m.map τ).prod i j)).2 fun ρ => congrFun (congrFun ((map_list_prod
      (ρ : K →+* K).mapMatrix _).trans (List.Perm.prod_eq' (by
        rw [List.map_map, show _ ∘ _ = (fun τ : K ≃ₐ[ℚ] K => m.map τ) ∘ (ρ * ·) from funext (mp ρ), ← List.map_map]
        exact ((List.perm_ext_iff_of_nodup l1 (l1.map (mul_right_injective ρ))).2 fun τ => iff_of_true (sqrtNormIntegralDef τ)
          (List.mem_map.2 ⟨ρ⁻¹ * τ, sqrtNormIntegralDef _, mul_inv_cancel_left _ _⟩)).map _)
        (List.pairwise_map.2 (List.pairwise_of_forall c2))).symm) i) j
  refine ⟨of g, ?_⟩
  rw [List.map_map, show (fun σ : ℂ ≃+* ℂ => (core_arithmetic_le_lem_90 D y a).map σ) ∘ s = ι ∘ fun τ : K ≃ₐ[ℚ] K => m.map τ from funext e,
    ← List.map_map, ← map_list_prod]
  exact Matrix.ext fun i j => (map_ratCast (algebraMap K ℂ) _).symm.trans (congrArg (algebraMap K ℂ) (hg i j))
theorem norm_sum_eq_lem_28 (artinGaloisDef_260 : MatrixLinearNs2372.F.IsArtinGaloisExistsPred448) (gp : CoreArithmeticNs3740.IsPolynomialRingsIffPred) {K : AlgClosureLoc10} [FiniteDimensional ℚ K] [IsGalois ℚ K] (matrix_eq_lem_622 : I ∈ K) (matrix_linear_eventually_of_submodule_lem_4 : ∀ i, mvpoly_poly_eq_lem_10 y i ∈ K)
    {O : ValuationSubring ℂ} (matrixLinearDef_800 : a ∈ K) (a0 : a ≠ 0) (v1 : O.valuation a < 1)
    (v2 : ∀ σ : ℂ ≃+* ℂ, (∃ τ : K ≃ₐ[ℚ] K, τ ≠ 1 ∧ ∀ z : K, σ z = τ z) → O.valuation (σ a) = 1) :
    ∃ (g g' : CoreArithmeticNs1920 D.n ℚ) (l : List (ℂ ≃+* ℂ)), l.length ≤ Module.finrank ℚ K ∧
      g.map Rat.cast = (l.map fun σ : ℂ ≃+* ℂ => (core_arithmetic_le_lem_90 D y a⁻¹).map σ).prod ∧
      g'.map Rat.cast = (l.map fun σ : ℂ ≃+* ℂ => (core_arithmetic_le_lem_90 D y a).map σ).prod ∧ (g * g)⁻¹ = g' * g' ∧ ArtinGaloisNs2082 D y (g * g) := by
  classical
  obtain ⟨s, s1, hs⟩ : ∃ s : (K ≃ₐ[ℚ] K) → ℂ ≃+* ℂ, s 1 = .refl ℂ ∧ ∀ (τ : K ≃ₐ[ℚ] K) (a : K), s τ a = τ a := by
    choose s hs using fun τ : K ≃ₐ[ℚ] K => (artinGaloisDef_260 K.toSubfield (Finsupp.Countable.of_moduleFinite (R := ℚ) (M := K))).1
      ((algebraMap K ℂ).comp (τ : K →+* K))
    refine ⟨fun τ => if τ = 1 then .refl ℂ else s τ, if_pos rfl, fun τ a => ?_⟩
    beta_reduce
    split_ifs with h
    exacts [by rw [h]; rfl, hs τ a]
  obtain ⟨l, l1, sqrtNormIntegralDef⟩ : ∃ l : List (K ≃ₐ[ℚ] K), (1 :: l).Nodup ∧ ∀ τ, τ ∈ 1 :: l := ⟨(Finset.univ.erase 1).toList,
    List.nodup_cons.2 ⟨by simp, Finset.nodup_toList _⟩, fun τ => by simp [em]⟩
  have i0 := inv_ne_zero a0
  obtain ⟨g, e⟩ := linear_recurrence_le_lem c matrix_eq_lem_622 matrix_linear_eventually_of_submodule_lem_4 hs l1 sqrtNormIntegralDef (inv_mem matrixLinearDef_800) i0
  obtain ⟨g', e'⟩ := linear_recurrence_le_lem c matrix_eq_lem_622 matrix_linear_eventually_of_submodule_lem_4 hs l1 sqrtNormIntegralDef matrixLinearDef_800 a0
  have mm : ∀ u w : CoreArithmeticNs1920 D.n ℚ, (u * w).map (Rat.cast : ℚ → ℂ) = u.map Rat.cast * w.map Rat.cast := fun _ _ =>
    Matrix.map_mul (f := Rat.castHom ℂ)
  have u : g' * g = 1 := map_injective (Rat.cast_injective (α := ℂ)) ((mm _ _).trans (by
    rw [e, e', ArtinGaloisNs2080.ArtinGaloisNs1866.matrix_linear_eq_zero_lem_982 (fun σ τ => (sum_eq_lem_32 c a0 σ).1.artin_galois_ne_zero_lem_12 c (sum_eq_lem_32 c i0 τ).1) fun σ =>
      (map_mul σ.mapMatrix _ _).symm.trans ((congrArg _ (linear_recurrence_eq_lem_222 c.1 a0).2).trans (map_one _))]
    exact (Matrix.map_one _ Rat.cast_zero Rat.cast_one).symm))
  have core_arithmetic_eq_lem_20322 : g' * g' * (g * g) = 1 := by rw [mul_assoc, ← mul_assoc g' g, u, one_mul, u]
  have q : MatrixLinearNs826.coeff_deg_sum_mem_lem D (g * g) = g.map Rat.cast * g.map Rat.cast := (Matrix.ext fun _ _ => ofReal_ratCast _).trans (mm g g)
  have fx : ∀ x : IsPolynomialRingsEqPred490 D.n ℝ, (∀ σ, J D y σ *ᵥ mvpoly_poly_eq_lem_10 x = 0) → W.coreArithmeticDef_224 (g * g) x = x := fun x h => funext fun i => ofReal_injective
    (congrFun (show mvpoly_poly_eq_lem_10 (W.coreArithmeticDef_224 (g * g) x) = mvpoly_poly_eq_lem_10 x from (matrix_linear_eq_of_matrix_lem_1158 _ x).trans ((congrArg (· *ᵥ mvpoly_poly_eq_lem_10 x) q).trans
      (by rw [← mulVec_mulVec, e, polynomial_rings_exists_lem h, polynomial_rings_exists_lem h]))) i)
  obtain ⟨x, hx⟩ := ((congrArg (WittSubspaceNs304 D y) e).mpr (mono_prod_mem_lem c i0 _)).cont_measurable_norm_eq_lem c (Matrix.ext fun i j => map_ratCast (starRingEnd ℂ) (g i j))
  have m : W.artin_galois_iff_lem_86 (g * g) ∈ W.CoreArithmeticNs4008 D := by
    rw [show W.artin_galois_iff_lem_86 (g * g) = exp (ad D.L ℝ x) from map_injective ofReal_injective (q.trans hx)]; exact (gp D).2.1 x
  have mvpoly_poly_tot_deg_exists_lem_18 := ((gp D).2.2.1 _ m).1
  refine ⟨g, g', _, ((List.length_map _).trans_le l1.length_le_card).trans AlgEquiv.card_le, e, e', inv_eq_left_inv core_arithmetic_eq_lem_20322,
    ⟨⟨(rank_of_isUnit _ (IsUnit.of_mul_eq_one _ (mul_eq_one_comm.1 core_arithmetic_eq_lem_20322))).trans (Fintype.card_fin _), rfl, MatrixLinearNs806.LinearRecurrenceNs98.artin_galois_eq_lem_9362 (Rat.castHom ℝ) mvpoly_poly_tot_deg_exists_lem_18.1.2,
      mvpoly_poly_tot_deg_exists_lem_18.2⟩, fun z h => funext fun i => Rat.cast_injective (α := ℝ) (((Rat.castHom ℝ).map_mulVec _ z i).trans
        (congrFun (fx (matrix_linear_prop_of_prime_lem_26 z) fun σ => funext fun j => ?_) i))⟩, m, fx y fun σ => ?_, O, a * a, mul_ne_zero a0 a0,
    (map_mul _ _ _).trans_lt ((mul_le_of_le_one_left' v1.le).trans_lt v1), ?_⟩
  · have := σ.toRingHom.map_mulVec (ad D.L ℂ (mvpoly_poly_eq_lem_10 y)) (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 z)) j
    rw [show (ad D.L ℂ (mvpoly_poly_eq_lem_10 y)).map σ.toRingHom = J D y σ from matrix_sum_eq_lem_132 σ.toRingHom _, show σ.toRingHom ∘ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 z) = mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 z) from
      funext fun k => by simp [mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26], matrix_eq_lem_400, ← matrix_linear_eq_of_matrix_lem_1158, h y c.1] at this
    exact this.symm.trans (map_zero σ)
  · exact (matrix_eq_lem_1910 _ _).trans (neg_eq_zero.2 (artin_galois_eq_zero_lem_166 c σ))
  rintro _ ⟨z, rfl⟩
  rw [q]
  refine tensor_liouville_eq_lem_248 ?_
  rw [e, List.map_cons, List.map_cons, List.prod_cons, s1]
  exact artin_galois_mem_of_val_lem_24 (matrix_eq_lem_732 (σ := .refl ℂ) ((mono_prod_mem_lem c i0 _).sum_iff_lem (artin_galois_eq_lem_8128 c _))).2 (sum_eq_lem_32 c i0 (.refl ℂ)).2.2.1 (congrArg _ (inv_inv a))
    (top c i0 _ (List.forall_mem_map.2 fun τ k => by
      rw [map_inv₀, map_inv₀, v2 _ ⟨τ, fun o => (List.nodup_cons.1 l1).1 (o ▸ k), hs τ⟩, inv_one])) z
omit c

section
open PolynomialRingsNs274 K.CoreArithmeticNs186
variable {R m : ℕ} {z w : ℂ}
theorem artin_galois_le_lem_364 (R : ℕ) : (R + 3) ^ 2 ≤ A 1 R := (Nat.pow_le_pow_right (by omega) (by omega)).trans (abs_sum_eq_lem_10 R)
theorem artin_galois_le_lem_2570 (R : ℕ) : R.factorial ≤ A 1 R := R.factorial_le_pow.trans (((Nat.pow_le_pow_left (by omega) _).trans
  (Nat.pow_le_pow_right (by omega) (by omega))).trans (abs_sum_eq_lem_10 R))
theorem prodDef_84 {d : ℕ} (h : m ≤ R) (h' : d ≤ R) : m ^ d ≤ A 1 R := ((Nat.pow_le_pow_left (by omega) _).trans
  (Nat.pow_le_pow_right (by omega) (by omega))).trans (abs_sum_eq_lem_10 R)
theorem matrix_linear_prop_of_mvpoly_poly_lem_16 (b : ContainsSpecialLinear R) (e : A 1 R = m) {t : ℤ} (h : PolynomialRingsNs410 R z) (h' : PolynomialRingsNs410 R w) (l : |t| ≤ R) : PolynomialRingsNs410 m (z + t * w) :=
  have o : 2 ≤ R := le_trans (by norm_num) b
  polynomial_rings_le_lem_1476 (polynomial_rings_le_lem_932 (polynomial_rings_le_lem_1476 h (polynomial_rings_le_lem_384 4 R)) (card_sum_le_lem_134 (polynomial_rings_le_of_abs_lem_8 l (one_le_two.trans o)) h' o) (o.trans (polynomial_rings_le_lem_384 4 R)))
    ((mvpoly_poly_le_lem_174 (k := 8) b).trans_eq e)
theorem mvpoly_poly_lin_indep_le_lem (b : ContainsSpecialLinear R) (h : PolynomialRingsNs410 R z) : CoreArithmeticNs1650 R.factorial 1 z := ⟨(pow_one (R.factorial : ℂ)).symm ▸ (norm_le_lem_130 R z h).2.2.2.2.1, fun σ =>
  (norm_le_lem_130 R _ ((norm_le_lem_130 R z h).2.2.2.1 σ)).1.trans (by
    rw [pow_one]; exact_mod_cast Nat.lt_factorial_self (le_trans (by norm_num) b))⟩
theorem nat_deg_le_lem_164 (b : ContainsSpecialLinear R) : PolynomialRingsNs410 R I := ⟨.X ^ 2 + .C 1, Polynomial.X_pow_add_C_ne_zero two_pos 1, Polynomial.natDegree_X_pow_add_C.trans_le
  (le_trans (by norm_num) b), fun i => by
    have : 65536 ≤ R := b
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C, abs_le]; split_ifs <;> omega, by simp⟩
theorem poly_le_lem_52 (h : IsArtinGaloisEqPred1018 ℝ R y) (i) : PolynomialRingsNs410 R (mvpoly_poly_eq_lem_10 y i) := (h (i, ())).imp fun P p => ⟨p.1, p.2.1, p.2.2.1,
  (Polynomial.aeval_algHom_apply ofRealHom.toIntAlgHom _ P).trans ((congrArg _ p.2.2.2).trans (map_zero _))⟩
theorem size (s : ArtinGaloisNs818 D R) (h : IsArtinGaloisEqPred1018 ℝ R y) (k : PolynomialRingsNs410 R a) {g : CoreArithmeticNs1920 D.n ℚ} {l : List (ℂ ≃+* ℂ)} (n : l.length ≤ R)
    (e : g.map Rat.cast = (l.map fun σ : ℂ ≃+* ℂ => (core_arithmetic_le_lem_90 D y a).map σ).prod) : MatrixLinearNs1734 (A 2 R) (g * g) := fun i j => by
  have b : 65536 ≤ R := s.1
  have f := Nat.self_le_factorial R
  have o : 2 ≤ R.factorial := by omega
  have n' := s.2.1.1.trans f
  have h0 : ArtinGaloisNs2070 R.factorial (1 + 1 + 1) (ad D.L ℂ (mvpoly_poly_eq_lem_10 y)) := fun i j => by
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_apply]
    exact .core_arithmetic_prop_lem_8 ((Fintype.card_fin _).trans_le n') fun k => (mvpoly_poly_lin_indep_le_lem b (poly_le_lem_52 h k)).mul (mvpoly_poly_lin_indep_le_lem b (polynomial_rings_le_of_abs_lem_8 (s.2.1.2 k i j) (by omega)))
  have h1 : ArtinGaloisNs2070 R.factorial 4 (IsPolyCoeffNatDegNeZeroPred D.L (mvpoly_poly_eq_lem_10 y)) := (ArtinGaloisNs2070.smul (mvpoly_poly_lin_indep_le_lem b (nat_deg_le_lem_164 b)) h0 :)
  have h2 := mvpoly_poly_lin_indep_le_lem b (norm_le_lem_130 R _ (polynomial_rings_le_of_abs_lem_8 (c := 2) (by rw [abs_two]; omega) (by omega))).2.2.1
  rw [Int.cast_ofNat] at h2
  have p : ArtinGaloisNs2070 R.factorial 15 (D.mvpoly_poly_coeff_ne_zero_lem y) := by rw [core_arithmetic_iff_lem_1020]; exact (ArtinGaloisNs2070.smul h2 ((h1.mul n' h1).core_arithmetic_prop_lem_12 o h1) :)
  have q : ArtinGaloisNs2070 R.factorial 15 (D.pm y) := by rw [core_arithmetic_eq_lem_25652]; exact (ArtinGaloisNs2070.smul h2 (h1.add o (h1.mul n' h1)) :)
  have u : ArtinGaloisNs2070 R.factorial 66 (core_arithmetic_le_lem_90 D y a) := (((ArtinGaloisNs2070.smul (mvpoly_poly_lin_indep_le_lem b k) p).add o (ArtinGaloisNs2070.smul (mvpoly_poly_lin_indep_le_lem b (norm_le_lem_130 R a k).2.2.1) q)).add o
    ((ArtinGaloisNs2070.mvpoly_poly_eq_lem.core_arithmetic_prop_lem_12 o p).core_arithmetic_prop_lem_12 o q) :)
  have v := ArtinGaloisNs2070.sum_prod_mem_of_mvpoly_poly_lem n' (f := fun σ : ℂ ≃+* ℂ => (core_arithmetic_le_lem_90 D y a).map σ) (fun σ i j => (u i j).map σ) l
  rw [← e] at v
  replace v := v.mul n' v
  rw [show g.map (Rat.cast : ℚ → ℂ) * g.map Rat.cast = (g * g).map Rat.cast from (Matrix.map_mul (f := Rat.castHom ℂ)).symm] at v
  obtain ⟨t, t1, t2⟩ := CoreArithmeticNs1650.linear_recurrence_le_lem (q := (g * g) i j) (v i j)
  generalize hk : l.length * (66 + 1) + l.length * (66 + 1) + 1 = d at t1 t2
  have r : d + d ≤ (R + 3) ^ 2 := by nlinarith [Nat.mul_le_mul_right R b]
  have w : R.factorial ^ d * R.factorial ^ d ≤ A 2 R :=
    (pow_add _ _ _).ge.trans ((prodDef_84 (artin_galois_le_lem_2570 R) (r.trans (artin_galois_le_lem_364 R))).trans_eq (mono_eq_lem_66 1 1 R))
  generalize A 2 R = B at w
  have polynomial_rings_lt_lem_158 : 0 < R.factorial ^ d := by positivity
  refine PureShimuraBounds.K.ArtinGaloisNs2210.tensor_liouville_eq_of_abs_lem_2 (a := (R.factorial ^ d : ℕ)) (b := t) ((Nat.mul_pos polynomial_rings_lt_lem_158 polynomial_rings_lt_lem_158).trans_le w) (Int.natCast_ne_zero.2 polynomial_rings_lt_lem_158.ne')
    ((Nat.abs_cast _).trans_le (Int.ofNat_le.2 ((Nat.le_mul_self _).trans w))) (t2.trans (by exact_mod_cast w)) (by rw [t1]; push_cast; rfl)

theorem artin_galois_eq_lem_1990 : IsPolynomialRingsEqPred1424 := fun artinGaloisDef_260 gp D R y s ⟨c, h⟩ => by
  have b : ∀ j, ContainsSpecialLinear (A j R) := fun j => le_trans s.1 (matrix_linear_le_lem_576 j R)
  obtain ⟨f, -, ζ, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616, -, polynomialRingsDef_754⟩ := polynomialRingsDef_528 R {z | PolynomialRingsNs410 R z} s.1 fun _ m => m
  obtain ⟨_, _⟩ := galois_mem_lem_4 f (fun z ⟨P, p0, _, _, p⟩ => (IsAlgebraic.extendScalars (R := ℤ) Int.cast_injective ⟨P, p0, p⟩).isIntegral)
    fun z ⟨P, p0, p1, p2, p⟩ w e => ⟨P, p0, p1, p2, (Polynomial.aeval_map_algebraMap ℚ w P).symm.trans
      (Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd ℚ z ((Polynomial.aeval_map_algebraMap ℚ z P).trans p)) e)⟩
  have matrix_eq_lem_622 := IntermediateField.subset_adjoin ℚ {z : ℂ | PolynomialRingsNs410 R z} (nat_deg_le_lem_164 s.1)
  have matrix_linear_eventually_of_submodule_lem_4 := fun i => IntermediateField.subset_adjoin ℚ {z : ℂ | PolynomialRingsNs410 R z} (poly_le_lem_52 h i)
  generalize IntermediateField.adjoin ℚ {z : ℂ | PolynomialRingsNs410 R z} = K at *
  have : NumberField K := {}
  have matrix_le_lem_204 : ζ ∈ K := matrix_linear_mem_lem_616.le (IntermediateField.mem_adjoin_simple_self ℚ ζ)
  have z0 : ζ ≠ 0 := by
    rintro rfl
    rw [← matrix_linear_mem_lem_616, IntermediateField.adjoin_zero] at matrix_eq_lem_622
    exact (IntermediateField.mem_bot.1 matrix_eq_lem_622).elim fun q e => by simpa using congrArg im e
  have m1 : 3 * (A 1 R + 1) ≤ (A 2 R).factorial :=
    (le_trans (by nlinarith) ((artin_galois_le_lem_364 _).trans_eq (mono_eq_lem_66 1 1 R))).trans (Nat.self_le_factorial _)
  have log_sum_prod_exists_lem : (A 2 R).factorial ≤ A 3 R := (artin_galois_le_lem_2570 _).trans_eq (mono_eq_lem_66 1 2 R)
  have li := fun z (a : PolynomialRingsNs410 (A 2 R) z) => (norm_le_lem_130 _ z a).2.2.2.2.1
  generalize (A 2 R).factorial = m at m1 log_sum_prod_exists_lem li
  have log_eventually_lem_8 : ∀ φ : K →+* ℂ, 1 < ‖φ (1 - m * ⟨ζ, matrix_le_lem_204⟩)‖ := fun φ => by
    obtain ⟨σ, e⟩ := (artinGaloisDef_260 K.toSubfield (Finsupp.Countable.of_moduleFinite (R := ℚ) (M := K))).1 φ
    have := (norm_le_lem_130 _ _ ((norm_le_lem_130 _ ζ matrix_linear_mem_lem_1776).2.2.2.1 σ)).2.1 ((map_ne_zero σ).2 z0)
    have l := norm_sub_norm_le (m * σ ζ) 1
    rw [norm_mul, norm_natCast, norm_one, norm_sub_rev] at l
    rw [map_sub, map_mul, map_one, map_natCast, show φ ⟨ζ, matrix_le_lem_204⟩ = σ ζ from (e ⟨ζ, matrix_le_lem_204⟩).symm]
    nlinarith [mul_le_mul_of_nonneg_right (show (3 * ((A 1 R : ℕ) + 1) : ℝ) ≤ m by exact_mod_cast m1) (norm_nonneg (σ ζ))]
  obtain ⟨O, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩ := norm_iff_lem log_eventually_lem_8
  have k : PolynomialRingsNs410 (A 4 R) (1 - m * ζ) := by
    simpa [sub_eq_add_neg] using matrix_linear_prop_of_mvpoly_poly_lem_16 (b 3) (mono_eq_lem_66 1 3 R) (t := -m) (polynomial_rings_le_of_abs_lem_8 (c := 1) (Int.ofNat_le.2 (le_trans (by norm_num) (b 3)))
      (le_trans (by norm_num) (b 3))) (matrix_linear_le_lem_554 matrix_linear_mem_lem_1776 (core_arithmetic_le_lem_4240 (by norm_num) R)) (by simpa using log_sum_prod_exists_lem)
  obtain ⟨g, g', l, l1, e, e', u, n⟩ := norm_sum_eq_lem_28 c artinGaloisDef_260 gp matrix_eq_lem_622 matrix_linear_eventually_of_submodule_lem_4 (a := 1 - m * ζ) (O := O) (1 - m * ⟨ζ, matrix_le_lem_204⟩ : K).2
    (norm_pos_iff.1 (one_pos.trans (log_eventually_lem_8 (algebraMap K ℂ)))) matrix_linear_le_lem_2040 fun σ ⟨τ, t1, t2⟩ => by
      have a : PolynomialRingsNs410 (A 2 R) (ζ - σ ζ) := by
        simpa [sub_eq_add_neg] using matrix_linear_prop_of_mvpoly_poly_lem_16 (b 1) (mono_eq_lem_66 1 1 R) (t := -1) matrix_linear_mem_lem_1776 ((norm_le_lem_130 _ ζ matrix_linear_mem_lem_1776).2.2.2.1 σ) (Int.ofNat_le.2 (le_trans (by norm_num) (b 1)))
      rw [map_sub, map_mul, map_one, map_natCast]
      exact tensor_liouville_prop_lem_2 matrix_linear_le_lem_2040 (polynomial_rings_le_lem_1078 _ (isIntegral_natCast m)) (polynomial_rings_le_lem_1078 _ matrix_linear_ne_zero_lem_38) (fun q => t1 (AlgEquiv.coe_algHom_injective
        (IntermediateField.algHom_ext_of_eq_adjoin ℚ matrix_linear_mem_lem_616.symm fun x w => Subtype.ext ((t2 _).symm.trans
          (show σ x = x by rw [show x = ζ from w]; exact (sub_eq_zero.1 q).symm))))) (polynomial_rings_le_lem_1078 _ (li _ a)) (polynomial_rings_le_lem_1078 _ (li _ (norm_le_lem_130 _ _ a).2.2.1))
  have sz := fun a (k : PolynomialRingsNs410 (A 4 R) a) g e => core_arithmetic_le_of_matrix_lem_48 (size (matrix_linear_eq_lem_12628 s (matrix_linear_le_lem_576 4 R)) (core_arithmetic_le_lem_6262 h (matrix_linear_le_lem_576 4 R)) k (g := g) (l := l)
    (l1.trans (polynomialRingsDef_754.1.trans (core_arithmetic_le_lem_4240 (by norm_num) R))) e) ((mono_eq_lem_66 2 4 R).trans_le (core_arithmetic_le_lem_4240 (k := 20) (by norm_num) R))
  exact ⟨g * g, sz _ (norm_le_lem_130 _ _ k).2.2.1 g e, u ▸ sz _ k g' e', n⟩
end

end PureShimuraBounds.PolynomialRingsNs1402.ComplexAnalyticNs152
