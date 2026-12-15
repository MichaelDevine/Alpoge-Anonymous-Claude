import Proofs.PolynomialRings.RelativeFormDefsMvpolyPolyPred234
import Proofs.AbelianHeights.CoreArithmeticNs1128PointMatrixLinearEq
import Proofs.PolynomialRings.CoreArithmeticNs1128MatrixDetDeriv
import Proofs.AbelianHeights.CoreArithmeticNs1128ProdEq94
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySupp
import Proofs.WittSubspace.OneDerivSumEq

noncomputable section
namespace Arithmetic2.RelativeForm
open MvPolynomial Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm
open Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs1128 (abelian_heights_ne_zero_lem_264)
open Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs1128.ArtinGaloisNs2880 (polynomial_rings_eq_of_mvpoly_poly_lem_232 polynomial_rings_eq_of_mvpoly_poly_lem_1064 polynomial_rings_eq_of_mvpoly_poly_lem_794)
open Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs1128.AbelianHeightsPointNs
  (abelian_heights_eq_of_mvpoly_poly_lem_18 abelian_heights_prop_of_mvpoly_poly_lem_68 abelian_heights_prop_lem_492)
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)
open AbcStatement (ht)
open Height

namespace PolynomialRingsNs902

attribute [-instance] HahnSeries.powerSeriesAlgebra

def bijDef_22 (k : Type) [Field k] : PowerSeries k ≃+* (HahnSeries.ofPowerSeries ℤ k).range :=
  RingEquiv.ofBijective (HahnSeries.ofPowerSeries ℤ k).rangeRestrict
    ⟨fun _ _ h => HahnSeries.ofPowerSeries_injective (congrArg Subtype.val h),
      RingHom.rangeRestrict_surjective _⟩

def abelianHeightsDef_198 (k : Type) [Field k] : CoreArithmeticNs62 (LaurentSeries k) k where
  A := (HahnSeries.ofPowerSeries ℤ k).range
  φ := PowerSeries.constantCoeff.comp (bijDef_22 k).symm.toRingHom

variable {k : Type} [Field k]

theorem abelian_heights_mem_lem_18 (f : PowerSeries k) :
    HahnSeries.ofPowerSeries ℤ k f ∈ (abelianHeightsDef_198 k).A ∧
      (abelianHeightsDef_198 k).val (HahnSeries.ofPowerSeries ℤ k f) = PowerSeries.constantCoeff f := by
  have hm : HahnSeries.ofPowerSeries ℤ k f ∈ (abelianHeightsDef_198 k).A := ⟨f, rfl⟩
  refine ⟨hm, ?_⟩
  have he : (⟨_, hm⟩ : (abelianHeightsDef_198 k).A) = bijDef_22 k f := rfl
  simp only [CoreArithmeticNs62.val, hm, ↓reduceDIte]
  rw [he]
  change PowerSeries.constantCoeff ((bijDef_22 k).symm (bijDef_22 k f)) = _
  rw [RingEquiv.symm_apply_apply]

theorem abelian_heights_mem_lem_120 (r : k) :
    algebraMap k (LaurentSeries k) r ∈ (abelianHeightsDef_198 k).A ∧
      (abelianHeightsDef_198 k).val (algebraMap k (LaurentSeries k) r) = r := by
  have h : algebraMap k (LaurentSeries k) r = HahnSeries.ofPowerSeries ℤ k (PowerSeries.C r) := by
    rw [HahnSeries.ofPowerSeries_C, HahnSeries.algebraMap_apply]
    rfl
  rw [h]
  simpa using abelian_heights_mem_lem_18 (PowerSeries.C r)

theorem abelian_heights_eq_of_mvpoly_poly_lem_26 {ι R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (ψ : S →+* T) (hψ : ∀ r, ψ (algebraMap R S r) = algebraMap R T r)
    (x : ι → S) (q : MvPolynomial ι R) :
    ψ (aeval x q) = aeval (ψ ∘ x) q := by
  induction q using MvPolynomial.induction_on with
  | C r => simp [hψ]
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp => simp [hp]

theorem abelian_heights_eq_lem_2784 (r : k) :
    HahnSeries.ofPowerSeries ℤ k (algebraMap k (PowerSeries k) r) =
      algebraMap k (LaurentSeries k) r := by
  rw [HahnSeries.algebraMap_apply, ← HahnSeries.ofPowerSeries_C]
  rfl

theorem abelian_heights_le_lem_750 {b : ℕ} {G G' : ℕ → ℕ} (h : WittSubspaceNs66.CoreArithmeticNs24 b G G') (x : ℕ) : G x + 1 ≤ G' x := by
  obtain ⟨⟨_, h_le_hyp_5482⟩, h_eq_hyp_32⟩ := h
  have hlt : ∀ y, y + 2 ≤ G y := fun y => by
    have h1 := h_le_hyp_5482 y
    have h2 : b + y + 2 ≤ (b + y + 2) ^ (b + 10) ^ 2 := Nat.le_self_pow (by positivity) _
    simp only [coreArithmeticDef_1626] at h1
    omega
  have coreArithmeticDef_2274 : id ≤ G := fun y => by have := hlt y; simp only [id]; omega
  have h_step_hyp_53966 : G^[2] x ≤ G^[9] x := by
    rw [show 9 = 7 + 2 from rfl, Function.iterate_add_apply]
    exact Function.id_le_iterate_of_id_le coreArithmeticDef_2274 7 _
  have h2 : G^[2] x = G (G x) := rfl
  have := hlt (G x)
  have := h_eq_hyp_32 x
  omega

theorem deriv_sum_eq_zero_of_matrix_lem {d : ℕ} {𝓛 : PolynomialRingsNs116 (Fin d) 0} {c : 𝓛.γ → k} {a : Fin d → k}
    {v : Matrix (Fin 𝓛.s) (Fin d) k} (core_arithmetic_eq_lem_15176 : IsDerivSumMatrixEqZeroPred 𝓛 c a v) (c' : Fin 𝓛.s → k) :
    ∀ i ∉ Finset.univ.map 𝓛.e,
      ∑ l, (∑ b, c' b * v b l) * aeval a (pderiv l (subst c (𝓛.R i))) = 0 := by
  intro i hi
  have hD : ∀ l, aeval a (pderiv l (subst c (𝓛.R i))) = abelianHeightsDef_36 c a (pderiv (.inr l) (𝓛.R i)) := by
    intro l
    rw [Arithmetic2.One.deriv_eq_of_mvpoly_poly_lem_6, polynomial_rings_eq_of_mvpoly_poly_lem_232]
    rfl
  simp_rw [hD, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun b _ => ?_
  have h := core_arithmetic_eq_lem_15176.2 b i hi
  calc ∑ l, c' b * v b l * abelianHeightsDef_36 c a (pderiv (.inr l) (𝓛.R i))
      = c' b * ∑ l, abelianHeightsDef_36 c a (pderiv (.inr l) (𝓛.R i)) * v b l := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
    _ = 0 := by rw [h, mul_zero]


theorem abelian_heights_prop_of_mvpoly_poly_lem_64 {b : ℕ} {G G' : ℕ → ℕ} (core_arithmetic_exists_lem_630 : WittSubspaceNs66.CoreArithmeticNs24 b G G')
    (h_step_hyp_29918 : PolynomialRingsNs1758 b G)
    [NumberField k] {d g : ℕ} {𝓛 : PolynomialRingsNs116 (Fin d) 0} {c : 𝓛.γ → k} {a : Fin d → k} (hdb : d ≤ b)
    (hsize : 𝓛.PolynomialRingsNs10 g) (h_step_hyp_42128 : IsMvpolyPolyPropPred234 𝓛 c a) (γ : Fin d → PowerSeries k)
    (hγ : ∀ l, PowerSeries.coeff 0 (γ l) = a l)
    (witt_subspace_eq_zero_lem_174 : ∀ i ∉ Finset.univ.map 𝓛.e, aeval γ (subst c (𝓛.R i)) = 0)
    {f : MvPolynomial (Fin d) ℤ}
    (hf : Bounded2 g f) (matrix_eq_lem_2288 : aeval a f = 0) (h_ne_zero_hyp_934 : aeval γ f ≠ 0) :
    IsMvpolyPolyExistsPred246 (G' g) (G' g * height_2 c) (a ∘ 𝓛.e) := by
  classical
  have : CharZero (LaurentSeries k) := charZero_of_injective_algebraMap (algebraMap k _).injective
  let : Algebra ℤ (LaurentSeries k) := Ring.toIntAlgebra _
  set ψ := HahnSeries.ofPowerSeries ℤ k with h_step_hyp_45494
  have hψ : ∀ r : k, ψ (algebraMap k (PowerSeries k) r) = algebraMap k (LaurentSeries k) r :=
    abelian_heights_eq_lem_2784
  have h_step_hyp_56828 : ∀ r : ℤ, ψ (algebraMap ℤ (PowerSeries k) r) = algebraMap ℤ (LaurentSeries k) r := by
    intro r
    simp
  set x' : Fin d → LaurentSeries k := ψ ∘ γ with h_step_hyp_40498
  have hx' : ∀ l, x' l ∈ (abelianHeightsDef_198 k).A ∧ (abelianHeightsDef_198 k).val (x' l) = a l := fun l => by
    rw [← hγ l, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact abelian_heights_mem_lem_18 (γ l)
  have key : ∀ Q : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ,
      aeval x' (subst c Q) = aeval (Sum.elim (algebraMap k (LaurentSeries k) ∘ c) x') Q := by
    intro Q
    have h := polynomial_rings_eq_of_mvpoly_poly_lem_232 (algebraMap k (LaurentSeries k) ∘ c) x' Q
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_1064, aeval_map_algebraMap] at h
    exact h
  have hzero' : ∀ i ∉ Finset.univ.map 𝓛.e,
      aeval (Sum.elim (algebraMap k (LaurentSeries k) ∘ c) x') (𝓛.R i) = 0 := fun i hi => by
    have h := congrArg ψ (witt_subspace_eq_zero_lem_174 i hi)
    rw [map_zero, abelian_heights_eq_of_mvpoly_poly_lem_26 ψ hψ] at h
    rw [← key]
    exact h
  have het : IsMvpolyPolyPropPred238 (Finset.univ.map 𝓛.e) (fun i => subst c (𝓛.R i)) x' :=
    abelian_heights_eq_of_mvpoly_poly_lem_18 _ c 𝓛.R x'
      (polynomial_rings_eq_of_mvpoly_poly_lem_794 (abelianHeightsDef_198 k) c 𝓛.R a x' abelian_heights_mem_lem_120 hx' hzero' h_step_hyp_42128)
  have hcard : Fintype.card (Fin d) ≤ 2 * b := by rw [Fintype.card_fin]; omega
  obtain ⟨P, hPb, hP0, h_step_hyp_39192⟩ := h_step_hyp_29918 g k (LaurentSeries k) 𝓛.γ (Fin d) c
    (Finset.univ.map 𝓛.e) 𝓛.R (rename Sum.inr f) x' hcard hsize.2.1
    (CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_1020 hf Sum.inr) het
  have hy : aeval x' (subst c (rename Sum.inr f)) = ψ (aeval γ f) := by
    rw [key, aeval_rename, Sum.elim_comp_inr, abelian_heights_eq_of_mvpoly_poly_lem_26 ψ h_step_hyp_56828]
  rw [hy] at h_step_hyp_39192
  have hyA := abelian_heights_mem_lem_18 (aeval γ f)
  have hyv : (abelianHeightsDef_198 k).val (ψ (aeval γ f)) = 0 := by
    rw [hyA.2, abelian_heights_eq_of_mvpoly_poly_lem_26 (R := ℤ) (S := PowerSeries k) (T := k)
      PowerSeries.constantCoeff (fun r => by simp)]
    have hca : PowerSeries.constantCoeff ∘ γ = a := funext fun l => by
      simp [← hγ l, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rw [hca]
    exact matrix_eq_lem_2288
  have hy0 : ψ (aeval γ f) ≠ 0 := fun h0 =>
    h_ne_zero_hyp_934 (HahnSeries.ofPowerSeries_injective (h0.trans (map_zero ψ).symm))
  have hrel := abelian_heights_prop_of_mvpoly_poly_lem_68 abelian_heights_ne_zero_lem_264 (abelianHeightsDef_198 k) abelian_heights_mem_lem_120
    𝓛.e c P hPb hP0 x' a hx' hyA.1 hy0 hyv h_step_hyp_39192
  have hS : 0 ≤ ∑ j, ht (c j) := Finset.sum_nonneg fun j _ => by
    simp only [ht]
    exact div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have h_step_hyp_55716 := abelian_heights_le_lem_750 core_arithmetic_exists_lem_630 g
  have hG : (G g : ℝ) + 1 ≤ G' g := by exact_mod_cast h_step_hyp_55716
  refine abelian_heights_prop_lem_492 hrel (by omega) ?_
  calc ((G g : ℝ) + 1) * (1 + ∑ j, ht (c j)) ≤ G' g * (1 + ∑ j, ht (c j)) :=
        mul_le_mul_of_nonneg_right hG (by linarith)
    _ = G' g * height_2 c := rfl

end PolynomialRingsNs902

open PolynomialRingsNs902 in
theorem polynomial_rings_le_lem_1664 : PolynomialRingsNs902 := by
  intro h_step_hyp_44144 b G G' core_arithmetic_exists_lem_630 _ h_step_hyp_29918 k _ _ d g N 𝓛 c a v ξ hdb hsize h_step_hyp_42128 htan hξ
  classical
  by_cases hrel : IsMvpolyPolyExistsPred246 (G' g) (G' g * height_2 c) (a ∘ 𝓛.e)
  · exact Or.inl hrel
  refine Or.inr fun c' => ?_
  obtain ⟨γ, hγ, witt_subspace_eq_zero_lem_174⟩ := h_step_hyp_44144 k (Fin d) (Finset.univ.map 𝓛.e) (fun i => subst c (𝓛.R i)) a
    (fun l => ∑ b, c' b * v b l) h_step_hyp_42128 (deriv_sum_eq_zero_of_matrix_lem htan c')
  refine ⟨γ, hγ, fun i hi => ?_⟩
  by_contra coeff_ne_zero_of_val_lem
  exact hrel (abelian_heights_prop_of_mvpoly_poly_lem_64 core_arithmetic_exists_lem_630 h_step_hyp_29918 hdb hsize h_step_hyp_42128 γ (fun l => (hγ l).1) witt_subspace_eq_zero_lem_174 (hξ i)
    hi coeff_ne_zero_of_val_lem)

end Arithmetic2.RelativeForm
