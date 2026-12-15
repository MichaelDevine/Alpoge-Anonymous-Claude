module
public import Proofs.CoreArithmetic.MatrixLinearNs2836CoreArithmeticExists
public import Proofs.CoreArithmetic.MatrixLinearNs24CoreArithmeticEqPart7

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836
open MatrixLinearNs24 Matrix

namespace MatrixLinearNs964

variable {k E Θ : Type} [Field k] [Fintype E] [DecidableEq E] [Fintype Θ] {𝒮 : MatrixLinearNs708 k} {𝒜 : MatrixLinearNs52 𝒮}
  {Λ : CoreArithmeticNs2822 𝒮.Base E Θ 𝒮.dim}

private theorem sum_eq_lem_574 {ι R : Type} [Fintype ι] [CommRing R] (X Y Z : ι → R) (a b : R) :
    ∑ i, X i * (a * Y i + b * Z i) = a * ∑ i, X i * Y i + b * ∑ i, X i * Z i := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem sum_eq_lem_1614 {ι R : Type} [Fintype ι] [CommRing R] (X Y Z : ι → R) (a b : R) :
    ∑ i, (a * X i - b * Y i) * Z i = a * ∑ i, X i * Z i - b * ∑ i, Y i * Z i := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem sum_eq_of_prime_lem_4 (core_arithmetic_eq_lem_15176 : IsPrimeEqPred30) (p : ℕ) [Fact p.Prime] [CharP k p] (η : WittSubspaceStruct260 𝒜 Λ)
    {P₀ : ArtinGaloisNs38 𝒮 → 𝒮.Frame → E → 𝒮.Red} {P : ArtinGaloisNs38 𝒮 → 𝒮.Frame → E → 𝒮.Coord → 𝒮.Red}
    (hD : IsCoreArithmeticPropPred10 η p P₀ P) (b : ℕ) (hb : 𝒮.rank * 𝒮.val_fld_294 + (𝒮.rank + 1) * 𝒮.coreArithmeticDef_1082 = b)
    (t : kˣ) (z : k) (l : ArtinGaloisNs38 𝒮) (f : 𝒮.Frame) (e : E) :
    (𝒜.matrixLinearDef_136 t).val_fld_4256 (P₀ l f e) + z • ∑ i, (𝒜.matrixLinearDef_136 t).val_fld_4256 (P l f e i) * 𝒮.red (𝒮.frame f i) ^ p =
        (t : k) ^ (p * (𝒮.val_fld_3806 + 1) + b) • P₀ l f e ∧
      ∀ i, (t : k) ^ p • (𝒜.matrixLinearDef_136 t).val_fld_4256 (P l f e i) =
        (t : k) ^ (p * (𝒮.val_fld_3806 + 1) + b) • P l f e i := by
  have : CharP 𝒜.Gen p := charP_of_injective_algebraMap' k p
  have : CharP 𝒜.gen.Total p := charP_of_injective_ringHom 𝒜.gen.schemesCurvesDef_320.injective p
  have hunit : ∀ d : ℤ, algebraMap k 𝒜.Gen ((t : k) ^ d) =
      ((Units.map (algebraMap k 𝒜.Gen : k →* 𝒜.Gen) t ^ d : 𝒜.Genˣ) : 𝒜.Gen) := fun d => by
    rw [← map_zpow, Units.coe_map, Units.val_zpow_eq_zpow_val]; rfl
  have hfac : ((t : k) ^ 𝒮.val_fld_294) ^ 𝒮.rank * ((t : k) ^ 𝒮.coreArithmeticDef_1082) ^ (𝒮.rank + 1) =
      (t : k) ^ b := by
    have h : (t ^ 𝒮.val_fld_294) ^ 𝒮.rank * (t ^ 𝒮.coreArithmeticDef_1082) ^ (𝒮.rank + 1) = t ^ b := by
      rw [← _root_.zpow_natCast, ← _root_.zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, ← _root_.zpow_add,
        ← _root_.zpow_natCast t b, ← hb]
      congr 1
      push_cast
      ring
    simpa [Units.val_zpow_eq_zpow_val] using congrArg Units.val h
  have hc := CoreArithmeticNs3366.core_arithmetic_eq_zero_of_prime_sum_lem_2 p 𝒜.gen f (𝒜.prop_fld_2212 f)
    (𝒜.gen.coord ((𝒜.matrixLinearDef_136 t).val_fld_4256 (P₀ l f e) + z • ∑ i, (𝒜.matrixLinearDef_136 t).val_fld_4256 (P l f e i) * 𝒮.red (𝒮.frame f i) ^ p) -
      𝒜.gen.coord ((t : k) ^ (p * (𝒮.val_fld_3806 + 1) + b) • P₀ l f e))
    (fun i => 𝒜.gen.coord ((t : k) ^ p • (𝒜.matrixLinearDef_136 t).val_fld_4256 (P l f e i)) - 𝒜.gen.coord ((t : k) ^ (p * (𝒮.val_fld_3806 + 1) + b) • P l f e i))
    fun δ ϖ hδ hϖ => by
      obtain ⟨δ', prop_fld_1140, zmodDef_48, h_step_hyp_44314⟩ := prime_eq_lem_38 core_arithmetic_eq_lem_18928 polynomial_rings_eq_lem_1202 p _ _ _ _ _ _ _ _
        𝒜.gen.schemesCurvesDef_320 𝒜.schemesCurvesDef_280 (𝒜.matrixLinearDef_136 t).toSchemesCurvesNs576 (Units.map (algebraMap k 𝒜.Gen : k →* 𝒜.Gen) t)
        (algebraMap k 𝒜.Gen z) δ ϖ (fun d v core_arithmetic_eq_lem_15176 => by rw [(𝒜.matrixLinearDef_136 t).deg_mem_fld d v core_arithmetic_eq_lem_15176, hunit]) hϖ
      have h₁ := core_arithmetic_eq_lem_15176 p k E 𝒜.Gen 𝒜.Gen 𝒮 𝒜.gen 𝒜.gen (𝒜.matrixLinearDef_136 t).toSchemesCurvesNs576 η.gen.η η.gen.η
        (algebraMap k 𝒜.Gen ((t : k) ^ 𝒮.val_fld_294)) (algebraMap k 𝒜.Gen ((t : k) ^ 𝒮.coreArithmeticDef_1082))
        (algebraMap k 𝒜.Gen (t : k)) (fun l f e => 𝒜.gen.coord (P₀ l f e))
        (fun l f e i => 𝒜.gen.coord (P l f e i)) δ' ϖ hD.1 (𝒜.matrixLinearDef_136 t).compatible
        (fun e => by rw [η.matrixLinearDef_136 t e]; funext i; rw [Algebra.smul_def]) prop_fld_1140 h_step_hyp_44314 l f e
      have h₂ := core_arithmetic_eq_lem_15176 p k E 𝒜.Gen 𝒜.Gen 𝒮 𝒜.gen 𝒜.gen (SchemesCurvesNs262.SchemesCurvesNs576.core_arithmetic_eq_lem_114 _) η.gen.η η.gen.η 1 1 1
        (fun l f e => 𝒜.gen.coord (P₀ l f e)) (fun l f e i => 𝒜.gen.coord (P l f e i)) δ ϖ hD.1
        ⟨fun j => by simp [SchemesCurvesNs262.SchemesCurvesNs576.core_arithmetic_eq_lem_114], fun l ω => by
          rw [SchemesCurvesNs262.SchemesCurvesNs576.matrix_eq_lem_2396]; simp [SchemesCurvesNs262.SchemesCurvesNs576.core_arithmetic_eq_lem_114]⟩
        (fun e => by simp [SchemesCurvesNs262.SchemesCurvesNs576.core_arithmetic_eq_lem_114]) hδ hϖ.core_arithmetic_eq_lem_114 l f e
      simp only [SchemesCurvesNs262.SchemesCurvesNs576.core_arithmetic_eq_lem_114, RingHom.id_apply, one_pow, one_mul] at h₂
      have h_mvpoly_poly_hyp_94 := fun i => zmodDef_48 _ (𝒜.prop_fld_64 f i)
      simp only [(𝒜.matrixLinearDef_136 t).prop_fld_1528, h_mvpoly_poly_hyp_94, 𝒜.gen.prop_fld_1670,
        (𝒜.matrixLinearDef_136 t).prop_fld_902 _ _ (𝒮.prop_fld_932 f)] at h₁
      have hcoe : ((Units.map (algebraMap k 𝒜.Gen : k →* 𝒜.Gen) t : 𝒜.Genˣ) : 𝒜.Gen) = algebraMap k 𝒜.Gen t := rfl
      simp only [hcoe, map_add, map_sub, map_smul, map_sum, map_mul, map_pow, Algebra.smul_def,
        AlgHom.commutes] at h₁ ⊢
      have hf' := congrArg (algebraMap k 𝒜.Gen) hfac
      simp only [map_mul, map_pow] at hf'
      rw [sum_eq_lem_574] at h₁
      rw [sum_eq_lem_1614]
      linear_combination h₁ - algebraMap k 𝒜.Gen (t : k) ^ (p * (𝒮.val_fld_3806 + 1) + b) * h₂ + (algebraMap k 𝒜.Gen (t : k) ^ p *
        (algebraMap k 𝒜.Gen (t : k) ^ 𝒮.val_fld_3806) ^ p * 𝒜.gen.coord (𝒮.red (𝒮.jacobian f)) ^ p *
        sumDef_138 𝒜.gen p l (η.gen.η e) ϖ) * hf'
  refine ⟨𝒜.inj_prop_lem_228 (sub_eq_zero.1 hc.1), fun i => 𝒜.inj_prop_lem_228 (sub_eq_zero.1 (hc.2 i))⟩

end MatrixLinearNs964

open MatrixLinearNs964 in
public theorem matrix_linear_eq_lem_2844 : MatrixLinearNs964 := by
  intro core_arithmetic_eq_lem_15176 p _ k E Θ _ _ _ _ _ _ 𝒮 𝒜 Λ η _ P₀ P hD b hb l f e
  have mvpoly_poly_supp_mem_lem_114 := fun t z => sum_eq_of_prime_lem_4 core_arithmetic_eq_lem_15176 p η hD b hb t z l f e
  have hinf : (Set.univ : Set kˣ).Infinite := by
    have : Infinite (({0}ᶜ : Set k)) := Set.infinite_coe_iff.2 (Set.finite_singleton (0 : k)).infinite_compl
    refine Set.infinite_of_injective_forall_mem (f := fun x : ({0}ᶜ : Set k) => Units.mk0 x.1 x.2) ?_ ?_
    · intro x y h; exact Subtype.ext (congrArg Units.val h)
    · intro x; trivial
  have hPi : ∀ (t : kˣ) i, (𝒜.matrixLinearDef_136 t).val_fld_4256 (P l f e i) = (t : k) ^ (p * 𝒮.val_fld_3806 + b) • P l f e i := by
    intro t i
    have h := (mvpoly_poly_supp_mem_lem_114 t 0).2 i
    refine smul_right_injective 𝒮.Red (pow_ne_zero p t.ne_zero) ?_
    simp only [h, smul_smul, ← pow_add]
    ring_nf
  have hP₀ : ∀ t : kˣ, (𝒜.matrixLinearDef_136 t).val_fld_4256 (P₀ l f e) = (t : k) ^ (p * (𝒮.val_fld_3806 + 1) + b) • P₀ l f e := by
    intro t; simpa using (mvpoly_poly_supp_mem_lem_114 t 0).1
  have hom : ∀ (c : 𝒮.Red) (w : ℕ), (∀ t : kˣ, (𝒜.matrixLinearDef_136 t).val_fld_4256 c = (t : k) ^ w • c) → c ∈ 𝒮.grade w := by
    intro c w h
    rcases matrix_linear_eq_lem_3890 k 𝒮.Red 𝒮.grade Set.univ c w hinf fun t _ =>
      ⟨(𝒜.matrixLinearDef_136 t).val_fld_4256, (𝒜.matrixLinearDef_136 t).prop_fld_902, by rw [h t, _root_.zpow_natCast]⟩ with h0 | ⟨d, hd, hc⟩
    · rw [h0]; exact Submodule.zero_mem _
    · rwa [← Nat.cast_inj.1 hd]
  refine ⟨hom _ _ hP₀, fun i => hom _ _ (hPi · i), ?_⟩
  have h1 := (mvpoly_poly_supp_mem_lem_114 1 1).1
  simp only [hP₀ 1, hPi 1, Units.val_one, one_pow, one_smul] at h1
  simpa using h1

end Arithmetic2.AbelianHeights.MatrixLinearNs2836
