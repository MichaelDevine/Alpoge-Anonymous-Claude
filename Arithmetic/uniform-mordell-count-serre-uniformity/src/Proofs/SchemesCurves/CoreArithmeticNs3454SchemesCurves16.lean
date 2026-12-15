module
public import Proofs.ArtinGalois.CoreArithmeticNs3454ArtinGaloisField

@[expose] public section

noncomputable section
namespace Arithmetic2.CoreArithmeticNs3454
open Polynomial Arithmetic2.V Corollaries.Curves

namespace SchemesCurvesNs214

variable {k F K' : Type} [Field k] [Field F] [Field K'] [Algebra F K']

def schemesCurvesDef_16 (z : CoreArithmeticNs62 k F) : CoreArithmeticNs62 k K' := ⟨z.A, (algebraMap F K').comp z.φ⟩

theorem schemes_curves_prop_lem_756 (z : CoreArithmeticNs62 k F) (c : k) :
    (schemesCurvesDef_16 (K' := K') z).val c = algebraMap F K' (z.val c) := by
  unfold schemesCurvesDef_16 CoreArithmeticNs62.val
  split_ifs <;> simp_all

theorem tensor_liouville_eq_zero_lem_2 {K L : Type} [Field K] [Field L] (z : CoreArithmeticNs62 K L) : z.val 1 = 1 := by
  simp only [CoreArithmeticNs62.val, z.A.one_mem, ↓reduceDIte]
  exact z.φ.map_one

theorem artin_galois_mem_lem_24 {K L : Type} [Field K] [Field L] (z : CoreArithmeticNs62 K L) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  simp only [CoreArithmeticNs62.val, z.A.mul_mem ha hb, ha, hb, ↓reduceDIte, ← map_mul]
  rfl

theorem schemes_curves_prop_lem_846 (z : CoreArithmeticNs62 k F) (B : k[X]) :
    suppCoeffSumDef_12 (schemesCurvesDef_16 (K' := K') z) B = (suppCoeffSumDef_12 z B).map (algebraMap F K') := by
  simp [suppCoeffSumDef_12, Polynomial.map_sum, schemes_curves_prop_lem_756]

theorem schemes_curves_prop_lem_1010 (z : CoreArithmeticNs62 k F) (G : k[X][X]) (t' y' : K') :
    (spec (schemesCurvesDef_16 (K' := K') z) G).evalEval t' y' =
      (spec z G).eval₂ (aeval t' : F[X] →ₐ[F] K').toRingHom y' := by
  simp [spec, evalEval_finsetSum, eval₂_finsetSum, schemes_curves_prop_lem_846, evalEval, eval_map_algebraMap]

theorem schemes_curves_ne_zero_lem_176 (z : CoreArithmeticNs62 k F) {B : k[X]} (hB : B.Monic) : suppCoeffSumDef_12 z B ≠ 0 := by
  intro h
  have hc := congrArg (fun p => p.coeff B.natDegree) h
  have hmem : B.natDegree ∈ B.support := by
    rw [mem_support_iff, hB.coeff_natDegree]
    exact one_ne_zero
  simp [suppCoeffSumDef_12, coeff_monomial, hmem, hB.coeff_natDegree, tensor_liouville_eq_zero_lem_2] at hc

theorem schemes_curves_eq_lem_3792 (t' x c : K')
    (h : ∀ D' : Derivation ℤ K' K', (∀ a : F, D' (algebraMap F K' a) = 0) → D' x = c * D' t') :
    KaehlerDifferential.D F K' x = c • KaehlerDifferential.D F K' t' := by
  rw [← sub_eq_zero]
  refine (Module.forall_dual_apply_eq_zero_iff K' _).mp fun φ => ?_
  have hD := h ((φ.compDer (KaehlerDifferential.D F K')).restrictScalars ℤ) fun a => by simp
  simpa [sub_eq_zero] using hD

end SchemesCurvesNs214

open SchemesCurvesNs214 in
theorem schemes_curves_eq_lem_2358 : SchemesCurvesNs214 := by
  intro hcover core_arithmetic_exists_lem_630 k K _ _ _ _ G t y 𝓑 hK hG h_step_hyp_8702 polynomial_rings_eq_of_mvpoly_poly_lem_560 Γ''
  subst h_step_hyp_8702
  classical
  obtain ⟨Ξ, h_step_hyp_45954, S, N, h_step_hyp_60028, hcov⟩ := hcover k K 𝓑.D 𝓑.t hK 𝓑.prop_fld_716 𝓑.WittSubspaceNs16 𝓑.s polynomial_rings_eq_of_mvpoly_poly_lem_560
  let h_step_hyp_21710 : Finset K := Γ'' ∪ h_step_hyp_45954 ∪ Ξ ∪ Ξ.image 𝓑.D ∪ (Finset.univ ×ˢ Ξ).image fun p => 𝓑.s p.1 / 𝓑.D p.2
  obtain ⟨Γ₀, B, hB, -, hst⟩ := core_arithmetic_exists_lem_630 k K G 𝓑.t y 𝓑.D hG h_step_hyp_21710
  refine ⟨Γ₀ ∪ S, fun F _ _ z hz K' _ _ t' y' absDef_164 => ?_⟩
  have hz₀ : IsTendstoExistsPred6 (schemesCurvesDef_16 (K' := K') z) Γ₀ := ⟨fun g hg => hz.1 g (Finset.mem_union_left _ hg), hz.2⟩
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : (spec (schemesCurvesDef_16 (K' := K') z) G).evalEval t' y' = 0 := by
    rw [schemes_curves_prop_lem_1010]
    exact absDef_164.root
  have hB' : (suppCoeffSumDef_12 (schemesCurvesDef_16 (K' := K') z) B).eval t' ≠ 0 := by
    rw [schemes_curves_prop_lem_846, eval_map_algebraMap]
    exact fun h => absDef_164.transcendental ⟨_, schemes_curves_ne_zero_lem_176 z hB, h⟩
  obtain ⟨w, hw, val_fld_1804, hwt, hwy, hchain⟩ := hst K' (schemesCurvesDef_16 z) hz₀ t' y' witt_subspace_prop_of_mvpoly_poly_lem_138 hB'
  have hmem : ∀ g ∈ h_step_hyp_21710, g ∈ w.A := hw.1
  have hd : ∀ g ∈ h_step_hyp_21710, KaehlerDifferential.D F K' (w.val g) = w.val (𝓑.D g) • KaehlerDifferential.D F K' t' :=
    fun g hg => schemes_curves_eq_lem_3792 t' _ _ fun D' hD' =>
      hchain D' 𝓑.prop_fld_716 (fun c => by rw [schemes_curves_prop_lem_756]; exact hD' _) g hg
  refine ⟨w, ⟨fun g hg => hmem g (by simp [h_step_hyp_21710, hg]), hw.2⟩, fun c hc => ?_, hwt, hwy, fun a => ?_⟩
  · obtain ⟨h₁, h₂⟩ := val_fld_1804 c hc
    exact ⟨h₁, h₂.trans (schemes_curves_prop_lem_756 z c)⟩
  · refine Submodule.mem_iInf _ |>.mpr fun O => Submodule.mem_iInf _ |>.mpr fun hO => ?_
    have hS : ∀ c ∈ S, w.val (algebraMap k K c) ∈ O := fun c hc => by
      rw [(val_fld_1804 c (hz.1 c (Finset.mem_union_right _ hc))).2, schemes_curves_prop_lem_756]
      exact hO _
    obtain ⟨u, hu, zmodDef_48, artin_galois_eq_lem_9628, -⟩ := (hcov K' w fun g hg => hmem g (by simp [h_step_hyp_21710, hg])).2 O hS
    refine Submodule.subset_span ⟨w.val (𝓑.s a / 𝓑.D u), artin_galois_eq_lem_9628 a, w.val u, (O.valuation_le_one_iff _).mp zmodDef_48.le, ?_⟩
    have h₁ : 𝓑.s a / 𝓑.D u ∈ w.A := hmem _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(a, u), Finset.mem_product.mpr ⟨Finset.mem_univ a, hu⟩, rfl⟩))
    have h₂ : 𝓑.D u ∈ w.A := hmem _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu)))
    have h₃ : w.val (𝓑.s a / 𝓑.D u) * w.val (𝓑.D u) = w.val (𝓑.s a) := by
      rw [← artin_galois_mem_lem_24 w h₁ h₂, div_mul_cancel₀ _ (h_step_hyp_60028 u hu)]
    have h₄ := hd u (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hu)))
    rw [h₄, smul_smul, h₃]

end Arithmetic2.CoreArithmeticNs3454
