module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly58

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_9420
open Polynomial aux_sym_5167.V AuxNs3019.AuxNs6255

namespace AuxNs1520

variable {k F K' : Type} [Field k] [Field F] [Field K'] [Algebra F K']

def algHomDef_8 (z : AuxStruct13 k F) : AuxStruct13 k K' := ⟨z.A, (algebraMap F K').comp z.φ⟩

theorem alg_hom_eq_lem_183 (z : AuxStruct13 k F) (c : k) :
    (algHomDef_8 (K' := K') z).val c = algebraMap F K' (z.val c) := by
  unfold algHomDef_8 AuxStruct13.val
  split_ifs <;> simp_all

theorem aux_lem_319 {K L : Type} [Field K] [Field L] (z : AuxStruct13 K L) : z.val 1 = 1 := by
  simp only [AuxStruct13.val, z.A.one_mem, ↓reduceDIte]
  exact z.φ.map_one

theorem aux_lem_585 {K L : Type} [Field K] [Field L] (z : AuxStruct13 K L) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  simp only [AuxStruct13.val, z.A.mul_mem ha hb, ha, hb, ↓reduceDIte, ← map_mul]
  rfl

theorem alg_hom_eq_of_poly_lem_8 (z : AuxStruct13 k F) (B : k[X]) :
    polyCoeffSumDef_6 (algHomDef_8 (K' := K') z) B = (polyCoeffSumDef_6 z B).map (algebraMap F K') := by
  simp [polyCoeffSumDef_6, Polynomial.map_sum, alg_hom_eq_lem_183]

theorem poly_alg_hom_lem_22 (z : AuxStruct13 k F) (G : k[X][X]) (t' y' : K') :
    (spec (algHomDef_8 (K' := K') z) G).evalEval t' y' =
      (spec z G).eval₂ (aeval t' : F[X] →ₐ[F] K').toRingHom y' := by
  simp [spec, evalEval_finsetSum, eval₂_finsetSum, alg_hom_eq_of_poly_lem_8, evalEval, eval_map_algebraMap]

theorem ne_zero_of_poly_lem_34 (z : AuxStruct13 k F) {B : k[X]} (hB : B.Monic) : polyCoeffSumDef_6 z B ≠ 0 := by
  intro h
  have hc := congrArg (fun p => p.coeff B.natDegree) h
  have hmem : B.natDegree ∈ B.support := by
    rw [mem_support_iff, hB.coeff_natDegree]
    exact one_ne_zero
  simp [polyCoeffSumDef_6, coeff_monomial, hmem, hB.coeff_natDegree, aux_lem_319] at hc

theorem kaehler_eq_of_derivation_alg_hom_lem_2 (t' x c : K')
    (h : ∀ D' : Derivation ℤ K' K', (∀ a : F, D' (algebraMap F K' a) = 0) → D' x = c * D' t') :
    KaehlerDifferential.D F K' x = c • KaehlerDifferential.D F K' t' := by
  rw [← sub_eq_zero]
  refine (Module.forall_dual_apply_eq_zero_iff K' _).mp fun φ => ?_
  have hD := h ((φ.compDer (KaehlerDifferential.D F K')).restrictScalars ℤ) fun a => by simp
  simpa [sub_eq_zero] using hD

end AuxNs1520

open AuxNs1520 in
theorem aux_lem_19056 : AuxNs1520 := by
  intro hcover aux_sym_5024 k K _ _ _ _ G t y 𝓑 hK hG h_step_7644 aux_sym_4595 Γ''
  subst h_step_7644
  classical
  obtain ⟨Ξ, h_step_40567, S, N, h_step_53136, hcov⟩ := hcover k K 𝓑.D 𝓑.t hK 𝓑.fld_969 𝓑.AuxNs73 𝓑.s aux_sym_4595
  let h_step_19213 : Finset K := Γ'' ∪ h_step_40567 ∪ Ξ ∪ Ξ.image 𝓑.D ∪ (Finset.univ ×ˢ Ξ).image fun p => 𝓑.s p.1 / 𝓑.D p.2
  obtain ⟨Γ₀, B, hB, -, hst⟩ := aux_sym_5024 k K G 𝓑.t y 𝓑.D hG h_step_19213
  refine ⟨Γ₀ ∪ S, fun F _ _ z hz K' _ _ t' y' aux_sym_3024 => ?_⟩
  have hz₀ : auxDef_6647 (algHomDef_8 (K' := K') z) Γ₀ := ⟨fun g hg => hz.1 g (Finset.mem_union_left _ hg), hz.2⟩
  have aux_sym_5102 : (spec (algHomDef_8 (K' := K') z) G).evalEval t' y' = 0 := by
    rw [poly_alg_hom_lem_22]
    exact aux_sym_3024.root
  have hB' : (polyCoeffSumDef_6 (algHomDef_8 (K' := K') z) B).eval t' ≠ 0 := by
    rw [alg_hom_eq_of_poly_lem_8, eval_map_algebraMap]
    exact fun h => aux_sym_3024.transcendental ⟨_, ne_zero_of_poly_lem_34 z hB, h⟩
  obtain ⟨w, hw, aux_sym_3171, hwt, hwy, hchain⟩ := hst K' (algHomDef_8 z) hz₀ t' y' aux_sym_5102 hB'
  have hmem : ∀ g ∈ h_step_19213, g ∈ w.A := hw.1
  have hd : ∀ g ∈ h_step_19213, KaehlerDifferential.D F K' (w.val g) = w.val (𝓑.D g) • KaehlerDifferential.D F K' t' :=
    fun g hg => kaehler_eq_of_derivation_alg_hom_lem_2 t' _ _ fun D' hD' =>
      hchain D' 𝓑.fld_969 (fun c => by rw [alg_hom_eq_lem_183]; exact hD' _) g hg
  refine ⟨w, ⟨fun g hg => hmem g (by simp [h_step_19213, hg]), hw.2⟩, fun c hc => ?_, hwt, hwy, fun a => ?_⟩
  · obtain ⟨h₁, h₂⟩ := aux_sym_3171 c hc
    exact ⟨h₁, h₂.trans (alg_hom_eq_lem_183 z c)⟩
  · refine Submodule.mem_iInf _ |>.mpr fun O => Submodule.mem_iInf _ |>.mpr fun hO => ?_
    have hS : ∀ c ∈ S, w.val (algebraMap k K c) ∈ O := fun c hc => by
      rw [(aux_sym_3171 c (hz.1 c (Finset.mem_union_right _ hc))).2, alg_hom_eq_lem_183]
      exact hO _
    obtain ⟨u, hu, aux_sym_1515, aux_sym_10045, -⟩ := (hcov K' w fun g hg => hmem g (by simp [h_step_19213, hg])).2 O hS
    refine Submodule.subset_span ⟨w.val (𝓑.s a / 𝓑.D u), aux_sym_10045 a, w.val u, (O.valuation_le_one_iff _).mp aux_sym_1515.le, ?_⟩
    have h₁ : 𝓑.s a / 𝓑.D u ∈ w.A := hmem _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(a, u), Finset.mem_product.mpr ⟨Finset.mem_univ a, hu⟩, rfl⟩))
    have h₂ : 𝓑.D u ∈ w.A := hmem _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu)))
    have h₃ : w.val (𝓑.s a / 𝓑.D u) * w.val (𝓑.D u) = w.val (𝓑.s a) := by
      rw [← aux_lem_585 w h₁ h₂, div_mul_cancel₀ _ (h_step_53136 u hu)]
    have h₄ := hd u (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hu)))
    rw [h₄, smul_smul, h₃]

end aux_sym_5167.aux_sym_9420
