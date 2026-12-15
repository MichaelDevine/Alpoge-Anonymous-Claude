import Proofs.WittSubspace.ArtinGaloisNs1930LogHeightLog
import Proofs.ArtinGalois.ArtinGaloisNs1930MvpolyPoly674
import Proofs.PolynomialRings.ArtinGaloisNs1930HelpersMvpolyPolyLt
import Proofs.ArtinGalois.ArtinGaloisNs1930RingSuppCoeffMem
import Proofs.ArtinGalois.ArtinGaloisNs1930CoeffEqMvpoly
import Proofs.ArtinGalois.ArtinGaloisNs1930ArtinGaloisEqPart2
import Proofs.CombinatoricsGraph.ArtinGaloisNs1930NormLeCoeff
import Proofs.ArtinGalois.ArtinGaloisNs1930HelpersArtinGaloisEq
import Proofs.PolynomialRings.ArtinGaloisNs1930MvpolyPoly1032
import Proofs.CombinatoricsGraph.ArtinGaloisNs1930RingCoeffNatDeg

noncomputable section
namespace ExplicitBounds.ArtinGaloisNs1930
open Arithmetic2 Arithmetic2.PlaneModel
open NumberField Polynomial IntermediateField Module Arithmetic2.D

private theorem polynomial_rings_prop_lem_1226 {K : Type} [Field K] [NumberField K] {P : (𝓞 K)[X][X]} {n : ℕ} {Λ Λ' : ℝ}
    (h : Sized2 P n Λ) (hΛ : Λ ≤ Λ') : Sized2 P n Λ' :=
  ⟨h.1, fun k => ⟨(h.2 k).1, fun j => ((h.2 k).2 j).trans hΛ⟩⟩

private theorem abelian_heights_le_lem_248 (δ : ℕ) (hδ : 1 ≤ δ) (L : ℝ) (hL : 0 ≤ L) :
    0 ≤ ((δ : ℝ) + 2) ^ 3 * (L + 1) ∧ 0 ≤ ((δ : ℝ) + 2) ^ 3 * (((δ : ℝ) + 2) ^ 3 * (L + 1) + 1) ∧
    ((δ : ℝ) + 2) ^ 3 * (L + 1) ≤ 5 * ((δ : ℝ) + 2) ^ 9 * (L + 1) ∧
    ((δ : ℝ) + 2) ^ 3 * (((δ : ℝ) + 2) ^ 3 * (L + 1) + 1) ≤ 5 * ((δ : ℝ) + 2) ^ 9 * (L + 1) ∧
    ((2 * δ ^ 3 : ℕ) : ℝ) * (((δ : ℝ) + 2) ^ 3 * (((δ : ℝ) + 2) ^ 3 * (L + 1) + 1) +
      Real.log (4 * ((2 * δ ^ 3 : ℕ) : ℝ) + 4)) ≤ 5 * ((δ : ℝ) + 2) ^ 9 * (L + 1) := by
  have hδr : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
  have polynomial_rings_eq_lem_5864 : (3 : ℝ) ≤ (δ : ℝ) + 2 := by linarith
  have hp : (27 : ℝ) ≤ ((δ : ℝ) + 2) ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) polynomial_rings_eq_lem_5864 3; norm_num at this; linarith
  have hn : ((2 * δ ^ 3 : ℕ) : ℝ) ≤ 2 * ((δ : ℝ) + 2) ^ 3 := by
    push_cast; gcongr; linarith
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ ((2 * δ ^ 3 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_log_hyp_282 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 * ((2 * δ ^ 3 : ℕ) : ℝ) +
      4 by positivity)
  have h_log_le_hyp_998 : 0 ≤ Real.log (4 * ((2 * δ ^ 3 : ℕ) : ℝ) + 4) := Real.log_nonneg (by linarith)
  have core_arithmetic_eq_lem_2660 : ((δ : ℝ) + 2) ^ 9 = ((δ : ℝ) + 2) ^ 3 * ((δ : ℝ) + 2) ^ 3 * ((δ : ℝ) + 2) ^ 3 := by ring
  rw [core_arithmetic_eq_lem_2660]
  generalize ((δ : ℝ) + 2) ^ 3 = p at *
  generalize Real.log (4 * ((2 * δ ^ 3 : ℕ) : ℝ) + 4) = l at *
  generalize ((2 * δ ^ 3 : ℕ) : ℝ) = n at *
  have hu : 1 ≤ L + 1 := by linarith
  generalize L + 1 = u at *
  have hpu : 1 ≤ p * u := by nlinarith
  have hpp : 27 * p ≤ p * p := by nlinarith
  have h_step_hyp_6306 : p * (p * u + 1) ≤ 2 * (p * p * u) := by nlinarith
  have hl : l ≤ p * p * u / 2 := by nlinarith
  refine ⟨by positivity, by positivity, by nlinarith, by nlinarith, ?_⟩
  calc n * (p * (p * u + 1) + l) ≤ (2 * p) * (2 * (p * p * u) + p * p * u / 2) :=
        mul_le_mul hn (by linarith) (by positivity) (by positivity)
    _ = 5 * (p * p * p) * u := by ring

private theorem log_le_lem_1420 (e δ : ℕ) (he : e ≤ 2 * δ ^ 2 + δ) :
    Real.log (e + 1) + Real.log 2 ≤ 2 * δ + 2 := by
  have matrix_linear_eq_zero_lem_1192 : ((e : ℝ) + 1) ≤ 2 * ((δ : ℝ) + 1) ^ 2 := by
    have : (e : ℝ) ≤ 2 * (δ : ℝ) ^ 2 + δ := by exact_mod_cast he
    nlinarith
  have h1 : Real.log (e + 1) ≤ Real.log 2 + 2 * Real.log ((δ : ℝ) + 1) := by
    calc Real.log (e + 1) ≤ Real.log (2 * ((δ : ℝ) + 1) ^ 2) := Real.log_le_log (by positivity) matrix_linear_eq_zero_lem_1192
      _ = Real.log 2 + 2 * Real.log ((δ : ℝ) + 1) := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
  have h2 : Real.log ((δ : ℝ) + 1) ≤ δ := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (δ : ℝ) + 1 by positivity); linarith
  have h3 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; norm_num at this ⊢; linarith
  linarith

private theorem polynomial_rings_le_lem_712 (δ : ℕ) {A c : ℝ} (hA : 1 ≤ A) (hc : c ≤ 2 * δ + 2) :
    ((δ : ℝ) + 2) ^ 4 * (A + c) ≤ ((δ : ℝ) + 2) ^ 6 * A := by
  have h1 : A + c ≤ ((δ : ℝ) + 2) ^ 2 * A := by
    have h0 : (0 : ℝ) ≤ δ := by positivity
    have e : ((δ : ℝ) + 2) ^ 2 * A = A + ((δ : ℝ) ^ 2 + 4 * δ + 3) * A := by ring
    have h2 : ((δ : ℝ) ^ 2 + 4 * δ + 3) * 1 ≤ ((δ : ℝ) ^ 2 + 4 * δ + 3) * A :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    nlinarith
  calc ((δ : ℝ) + 2) ^ 4 * (A + c) ≤ ((δ : ℝ) + 2) ^ 4 * (((δ : ℝ) + 2) ^ 2 * A) := by gcongr
    _ = ((δ : ℝ) + 2) ^ 6 * A := by ring

private theorem log_height_le_lem_88 {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ AbcStatement.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem mvpoly_poly_sum_ne_zero_lem_2 {K : Type} [Field K] [NumberField K] : AbcStatement.ht (0 : K) = 0 := by
  simp [AbcStatement.ht, Height.logHeight₁_zero]

theorem polynomial_rings_exists_of_mvpoly_poly_lem_90 (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* AlgebraicNumbers)
    (G : MvPolynomial (Fin 2) K) (H : ℝ) (hδ : G.totalDegree ≤ δ) (hG : HasLargeHeight (MvPolynomial.map i G))
    (hH : ∀ m, AbcStatement.ht (G.coeff m) ≤ H) (G₀ : MvPolynomial (Fin 2) (𝓞 K)) (c : K) (hc : c ≠ 0)
    (hG₀ : G₀.map (algebraMap (𝓞 K) K) = c • G) (L : ℝ) (hL : 0 ≤ L)
    (h_step_hyp_7268 : ∀ mvpolyPolyDef_182, Real.log (max 1 (house ((G₀.coeff mvpolyPolyDef_182 : 𝓞 K) : K))) ≤ L) :
    ∃ (M : ArtinGaloisNs80 K δ (5 * (δ + 2) ^ 9 * (L + 1))) (Ω : Type) (_ : Field Ω) (_ : Algebra AlgebraicNumbers Ω)
        (C : CoreArithmeticNs2430 Ω)
      (y : Ω) (g : ℕ), M.ArtinGaloisNs1996 i C y ∧ C.IsArtinGaloisLtPred14 ∧ 2 ≤ g ∧ Genus Ω g ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j, AbcStatement.ht (P j) ≤ (δ + 2) ^ 6 * (H + 1) ∨
        ∃ t₀ y₀ : K, value_2 (RingHom.id K) t₀ y₀ M.g = 0 ∧ AbcStatement.ht (P j) ≤
            (δ + 2) ^ 6 * (H + 1 + AbcStatement.ht t₀) := by
  have hG' := hG
  obtain ⟨hirr, Ω, _, _, x, y, gg, hx, hgen, hxy, hg2, h_step_hyp_43076⟩ := hG
  have halg : Function.Injective (algebraMap (𝓞 K) K) := FaithfulSMul.algebraMap_injective _ _
  set f : 𝓞 K →+* AlgebraicNumbers := i.comp (algebraMap (𝓞 K) K) with h_step_hyp_24744
  have hf : Function.Injective f := i.injective.comp halg
  have hfK : Function.Injective (mapRingHom f) := fun p q h => Polynomial.map_injective f hf h
  set F := MvPolynomial.map f G₀ with h_step_hyp_33128
  have h_norm_lt_hyp_86 : F = MvPolynomial.C (i c) * MvPolynomial.map i G := by
    rw [h_step_hyp_33128, h_step_hyp_24744, ← MvPolynomial.map_map, hG₀, MvPolynomial.smul_eq_C_mul, map_mul,
        MvPolynomial.map_C]
  have h_irred_hyp_84 : Irreducible F := by
    rw [h_norm_lt_hyp_86]
    exact (irreducible_isUnit_mul ((isUnit_iff_ne_zero.mpr ((map_ne_zero i).mpr hc)).map
        MvPolynomial.C)).mpr hirr
  have h_mvpoly_poly_hyp_168 : MvPolynomial.aeval ![x, y] F = 0 := by rw [h_norm_lt_hyp_86, map_mul, hxy, mul_zero]
  have h_step_hyp_34190 : HasLargeHeight (MvPolynomial.map i (G₀.map (algebraMap (𝓞 K) K))) := by
    rw [MvPolynomial.map_map]
    exact ⟨h_irred_hyp_84, Ω, inferInstance, inferInstance, x, y, gg, hx, hgen, h_mvpoly_poly_hyp_168, hg2, h_step_hyp_43076⟩
  have h_le_hyp_1950 : 0 < (mvpolyPolyMvpolyDef_302 G₀).natDegree := by
    have h := nat_deg_lt_of_mvpoly_poly_lem_4 h_step_hyp_34190
    rwa [mvpoly_poly_eq_lem_1118, natDegree_map_eq_of_injective
        (fun p q h => Polynomial.map_injective _ halg h)] at h
  have polynomial_rings_eq_lem_5492 : (mvpolyPolyMvpolyDef_302 F).natDegree = (mvpolyPolyMvpolyDef_302 G₀).natDegree := by
    rw [h_step_hyp_33128, mvpoly_poly_eq_lem_1118, natDegree_map_eq_of_injective hfK]
  have prop_fld_1244 : G₀.totalDegree ≤ δ := by
    have h1 : (G₀.map (algebraMap (𝓞 K) K)).totalDegree = G₀.totalDegree := by
      unfold MvPolynomial.totalDegree; rw [MvPolynomial.support_map_of_injective _ halg]
    rw [← h1, hG₀]; exact (MvPolynomial.totalDegree_smul_le c G).trans hδ
  have h_le_hyp_2556 : (mvpolyPolyMvpolyDef_302 G₀).natDegree ≤ δ := (nat_deg_tot_deg_le_of_mvpoly_poly_lem_22 G₀).trans prop_fld_1244
  have hδ1 : 1 ≤ δ := h_le_hyp_1950.trans_le h_le_hyp_2556
  have h_ne_zero_hyp_280 : 0 ≤ H := by
    have hz : G.coeff (Finsupp.single 0 (δ + 1)) = 0 := by
      apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
      rw [Finsupp.support_single _ (by omega), Finset.sum_singleton, Finsupp.single_eq_same]
      omega
    have h := hH (Finsupp.single 0 (δ + 1))
    rwa [hz, mvpoly_poly_sum_ne_zero_lem_2] at h
  obtain ⟨e, he, hlead, hsep⟩ := separable_ne_zero_of_mvpoly_poly_lem G₀ i δ prop_fld_1244 h_irred_hyp_84 h_le_hyp_1950
  obtain ⟨C, h_le_hyp_604, h_step_hyp_45570⟩ := log_eventually_lem_42 F x y (e : AlgebraicNumbers) hx hgen h_mvpoly_poly_hyp_168 h_irred_hyp_84
  have hxe : x - (e : Ω) ≠ 0 := by
    intro h
    apply hx
    rw [sub_eq_zero.mp h, ← map_natCast (algebraMap AlgebraicNumbers Ω) e]
    exact isAlgebraic_algebraMap _
  have h_step_hyp_19366 : C.t = (x - (e : Ω))⁻¹ := by rw [h_le_hyp_604, map_natCast]
  have htx : (x - (e : Ω)) * C.t = 1 := by rw [h_step_hyp_19366]; exact mul_inv_cancel₀ hxe
  set g := coeffNatDegSumDef_2 δ (e : 𝓞 K) G₀ with h_step_hyp_50890
  have h_step_hyp_18768 : g.Monic := mvpoly_poly_nat_deg_eq_lem_26 δ _ G₀
  have h_le_hyp_7400 : g.natDegree = (mvpolyPolyMvpolyDef_302 G₀).natDegree := nat_deg_eq_of_mvpoly_poly_lem_26 δ _ G₀
  have hw : ∀ k, (g.coeff k).natDegree ≤ δ * (g.natDegree - k) := coeff_nat_deg_le_of_mvpoly_poly_lem_4 _ prop_fld_1244
  have hsize := log_coeff_le_of_mvpoly_poly_lem_8 G₀ prop_fld_1244 hL h_step_hyp_7268 he
  set h_step_hyp_14424 : K →+* Ω := (algebraMap AlgebraicNumbers Ω).comp i with hφ
  have h_ne_zero_hyp_500 : (mvpolyPolyMvpolyDef_302 G₀).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr
      (ne_zero_of_natDegree_gt h_le_hyp_1950)
  have h_eq_hyp_2628 : (mvpolyPolyMvpolyDef_302 G₀).leadingCoeff.eval₂ (h_step_hyp_14424.comp (algebraMap (𝓞 K) K)) x =
      aeval x ((mvpolyPolyMvpolyDef_302 G₀).leadingCoeff.map f) := by
    rw [aeval_def, eval₂_map]; rfl
  have h_ne_zero_hyp_994 : (mvpolyPolyMvpolyDef_302 G₀).leadingCoeff.eval₂ (h_step_hyp_14424.comp (algebraMap (𝓞 K) K)) x ≠ 0 := by
    rw [h_eq_hyp_2628]; intro h; exact hx ⟨_, (Polynomial.map_ne_zero_iff hf).mpr h_ne_zero_hyp_500, h⟩
  set a : Ω := (mvpolyPolyMvpolyDef_302 G₀).leadingCoeff.eval₂ (h_step_hyp_14424.comp (algebraMap (𝓞 K) K)) x * C.t ^ δ with h_step_hyp_44200
  have ha0 : a ≠ 0 := mul_ne_zero h_ne_zero_hyp_994 (pow_ne_zero _ (by rw [h_step_hyp_19366]; exact inv_ne_zero hxe))
  have hax : a ∈ AlgebraicNumbers⟮x⟯ := by
    refine mul_mem ?_ (pow_mem ?_ _)
    · rw [h_eq_hyp_2628]; exact algebra_adjoin_le_adjoin AlgebraicNumbers {x} (aeval_mem_adjoin_singleton AlgebraicNumbers x)
    · rw [h_step_hyp_19366]; exact inv_mem (sub_mem (mem_adjoin_simple_self AlgebraicNumbers x)
          (IntermediateField.natCast_mem _ e))
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : MvPolynomial.eval₂ (h_step_hyp_14424.comp (algebraMap (𝓞 K) K)) ![x, y] G₀ = 0 := by
    have h : MvPolynomial.aeval ![x, y] F = MvPolynomial.eval₂
        (h_step_hyp_14424.comp (algebraMap (𝓞 K) K)) ![x, y] G₀ := by
      rw [MvPolynomial.aeval_def, h_step_hyp_33128, MvPolynomial.eval₂_map]; rfl
    rw [← h, h_mvpoly_poly_hyp_168]
  have zmodDef_48 : value_2 h_step_hyp_14424 C.t (a * y) g = 0 := by
    rw [mvpoly_poly_nat_deg_eq_lem_16 h_step_hyp_14424 G₀ prop_fld_1244 h_le_hyp_1950 e x y C.t htx, matrix_linear_eq_of_mvpoly_poly_lem_12, mul_zero]
  have hadj : AlgebraicNumbers⟮C.t, a * y⟯ = ⊤ := by
    have h := polynomial_rings_eq_lem_492 x y a (e : AlgebraicNumbers) hgen ha0 hax
    rwa [← h_le_hyp_604] at h
  have matrix_linear_mem_lem_1702 : Function.Injective (aeval C.t : AlgebraicNumbers[X] →ₐ[AlgebraicNumbers] Ω) :=
      transcendental_iff_injective.mp C.transcendental
  have hcomp : (aeval C.t).toRingHom.comp (mapRingHom f) =
      eval₂RingHom (h_step_hyp_14424.comp (algebraMap (𝓞 K) K)) C.t := by
    refine Polynomial.ringHom_ext (fun r => ?_) ?_ <;> simp [h_step_hyp_24744, hφ]
  have hp0 : (g.map (mapRingHom f)).eval₂ (aeval C.t).toRingHom (a * y) = 0 := by
    rw [eval₂_map, hcomp]; exact zmodDef_48
  have hpdeg : (g.map (mapRingHom f)).natDegree = C.degree_2 := by
    rw [natDegree_map_eq_of_injective hfK, h_le_hyp_7400, h_step_hyp_45570, polynomial_rings_eq_lem_5492]
  have h_eq_hyp_4056 := separable_prop_of_nat_deg_lem_2 C (g.map (mapRingHom f)) (h_step_hyp_18768.map _) (a * y) hp0 hpdeg hadj
  rw [Polynomial.map_map] at h_eq_hyp_4056
  obtain ⟨h_le_hyp_7142, h_step_hyp_6306, h1, h2, h3⟩ := abelian_heights_le_lem_248 δ hδ1 L hL
  obtain ⟨B, Δ, h_step_hyp_22856, hΔ, h_step_hyp_14588, h_log_nat_deg_le_hyp⟩ := mvpoly_poly_exists_lem_204 g δ
      (((δ : ℝ) + 2) ^ 3 * (L + 1)) h_le_hyp_7142 h_step_hyp_18768
    (by rw [h_le_hyp_7400]; exact h_le_hyp_1950) (by rw [h_le_hyp_7400]; exact h_le_hyp_2556) hw hsize
    ⟨Ω, inferInstance, (aeval C.t).toRingHom.comp (mapRingHom f), matrix_linear_mem_lem_1702.comp hfK, h_eq_hyp_4056⟩
  obtain ⟨R, h_step_hyp_19894, h_norm_le_hyp_36, h_step_hyp_10700⟩ := log_separable_exists_lem Δ (2 * δ ^ 3) _ h_step_hyp_6306 hΔ h_log_nat_deg_le_hyp
  have h_step_hyp_10738 : δ ≤ 2 * δ ^ 3 := by nlinarith [Nat.le_self_pow (by norm_num : 3 ≠ 0) δ]
  have hδδ' : δ * δ ≤ 2 * δ ^ 3 := by nlinarith [Nat.le_self_pow (by norm_num : 3 ≠ 0) δ]
  have h_step_hyp_60148 : Sized2 g (2 * δ ^ 3) (5 * ((δ : ℝ) + 2) ^ 9 * (L + 1)) := by
    refine ⟨by rw [h_le_hyp_7400]; omega, fun k => ⟨?_, fun j => (hsize k j).trans h1⟩⟩
    calc (g.coeff k).natDegree ≤ δ * (g.natDegree - k) := hw k
      _ ≤ δ * δ := Nat.mul_le_mul_left _ (by rw [h_le_hyp_7400]; omega)
      _ ≤ 2 * δ ^ 3 := hδδ'
  refine ⟨⟨g, B, Δ, R, h_step_hyp_18768, by rw [h_le_hyp_7400]; exact h_le_hyp_2556, hw, h_step_hyp_22856, hΔ, h_step_hyp_19894, h_norm_le_hyp_36,
    ⟨h_step_hyp_60148, polynomial_rings_prop_lem_1226 h_step_hyp_14588 h2, polynomial_rings_prop_lem_1226 h_log_nat_deg_le_hyp h2, polynomial_rings_prop_lem_1226 h_step_hyp_10700 h3⟩⟩,
    Ω, inferInstance, inferInstance, C, a * y, gg, ⟨zmodDef_48, hadj, h_step_hyp_45570.trans (polynomial_rings_eq_lem_5492.trans h_le_hyp_7400.symm)⟩,
        ?_, hg2, h_step_hyp_43076, ?_⟩
  ·
    intro v core_arithmetic_eq_lem_15176
    have hv' : v.1 (x - algebraMap AlgebraicNumbers Ω e) < 1 := by
      rw [h_le_hyp_604, map_inv₀] at core_arithmetic_eq_lem_15176; exact (one_lt_inv_iff₀.mp core_arithmetic_eq_lem_15176).2
    have h_ne_zero_hyp_968 : (mvpolyPolyMvpolyDef_302 F).leadingCoeff.eval (e : AlgebraicNumbers) ≠ 0 := by
      rw [h_step_hyp_33128, mvpoly_poly_eq_lem_1118, leadingCoeff_map_of_injective hfK, coe_mapRingHom, eval_natCast_map]
      exact (map_ne_zero_iff f hf).mpr hlead
    have h_separable_eq_hyp_12 : ((mvpolyPolyMvpolyDef_302 F).map (evalRingHom (e : AlgebraicNumbers))).Separable := by
      have h := hsep.map (f := i)
      rw [Polynomial.map_map, Polynomial.map_map] at h
      rw [h_step_hyp_33128, mvpoly_poly_eq_lem_1118, Polynomial.map_map]
      convert h using 2
      refine Polynomial.ringHom_ext (fun r => ?_) ?_ <;> simp [h_step_hyp_24744]
    have h := artin_galois_eq_of_mvpoly_poly_lem_366 F x y (e : AlgebraicNumbers) hgen h_mvpoly_poly_hyp_168 h_ne_zero_hyp_968 h_separable_eq_hyp_12 v hv'
    rw [h_le_hyp_604, map_inv₀, h, ← WithZero.exp_neg, neg_neg]
  ·
    intro P hP j
    have matrix_linear_exists_lem_288 := combinatorics_graph_le_of_mvpoly_poly_lem_10 G δ H hδ hH P hP (artin_galois_ne_zero_of_mvpoly_poly_lem_44 hG' (P 0)) j
    by_cases hPe : P 0 = (e : K)
    · left
      have h0 : AbcStatement.ht (P 0) ≤ 2 * δ + 2 := by
        have h := log_le_lem_1176 e (0 : K)
        rw [inv_zero, add_zero, mvpoly_poly_sum_ne_zero_lem_2, zero_add] at h
        rw [hPe]; linarith [log_le_lem_1420 e δ he]
      exact matrix_linear_exists_lem_288.trans (polynomial_rings_le_lem_712 δ (by linarith) h0)
    · right
      have hsub : P 0 - (e : K) ≠ 0 := sub_ne_zero.mpr hPe
      refine ⟨(P 0 - e)⁻¹, (mvpolyPolyMvpolyDef_302 G₀).leadingCoeff.eval₂
          ((RingHom.id K).comp (algebraMap (𝓞 K) K)) (P 0) *
        (P 0 - e)⁻¹ ^ δ * P 1, ?_, ?_⟩
      · have hP' : ![P 0, P 1] = P := by ext k; fin_cases k <;> rfl
        have h_step_hyp_13654 : MvPolynomial.eval₂ ((RingHom.id K).comp (algebraMap (𝓞 K) K)) ![P 0, P 1]
            G₀ = 0 := by
          rw [hP', RingHom.id_comp, ← MvPolynomial.eval_map, hG₀, MvPolynomial.smul_eval, hP,
              mul_zero]
        show value_2 (RingHom.id K) _ _ g = 0
        rw [mvpoly_poly_nat_deg_eq_lem_16 (RingHom.id K)        G₀ prop_fld_1244 h_le_hyp_1950 e (P 0) (P 1) _ (mul_inv_cancel₀ hsub),
            h_step_hyp_13654, mul_zero]
      · have hP0 : P 0 = (e : K) + ((P 0 - e)⁻¹)⁻¹ := by rw [inv_inv]; ring
        have h0 : AbcStatement.ht (P 0) ≤ AbcStatement.ht (P 0 - e)⁻¹ + (2 * δ + 2) := by
          have h := log_le_lem_1176 e (P 0 - e)⁻¹
          rw [← hP0] at h; linarith [log_le_lem_1420 e δ he]
        have hA : 1 ≤ H + 1 + AbcStatement.ht (P 0 - e)⁻¹ := by linarith [log_height_le_lem_88 (P 0 - e)⁻¹]
        calc AbcStatement.ht (P j) ≤ ((δ : ℝ) + 2) ^ 4 * (H + 1 + AbcStatement.ht (P 0)) := matrix_linear_exists_lem_288
          _ ≤ ((δ : ℝ) + 2) ^ 4 * ((H + 1 + AbcStatement.ht (P 0 - e)⁻¹) + (2 * δ + 2)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ ≤ _ := polynomial_rings_le_lem_712 δ hA le_rfl

end ExplicitBounds.ArtinGaloisNs1930
