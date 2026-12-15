module
public import Proofs.CoreArithmetic.CoreArithmeticNs2408ConvexMeasureNs1966

noncomputable section
namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408
open Dual
open scoped NNReal ENNReal

public theorem core_arithmetic_eq_lem_7504 : IsCoreArithmeticEqPred2098 := by
  intro K hP hR _ h_step_hyp_46990 hE hC hT hM hW hS hG F _ _ G s g φ x ν m η t inv fin m₀ hν fix hη
  have artin_galois_eq_lem_7100 : ∀ {v : Valuation F ℝ≥0} {t}, IsArtinGaloisExistsPred332 s v (sum_eq_lem_32 ArtinGaloisStruct462 φ x) t → IsArtinGaloisExistsPred214 s g v := fun h =>
    ((K.core_arithmetic_eq_lem_4258 F s _ g).2 _ _ h).1.imp fun _ h => h.elim fun _ h => h.1
  have uniq : ∀ {v : Valuation F ℝ≥0} {t t'}, IsArtinGaloisExistsPred332 s v (sum_eq_lem_32 ArtinGaloisStruct462 φ x) t → IsArtinGaloisExistsPred332 s v (sum_eq_lem_32 ArtinGaloisStruct462 φ x) t' →
      t ≤ t' := fun h ⟨_, T, ψ, hT, e, e'⟩ => e' ▸ ((K.core_arithmetic_eq_lem_4258 F s _ g).2 _ _ h).2 T ψ hT.mem e
  refine iSup₂_le fun v' t' => iSup_le fun h' => ENNReal.coe_le_coe.2 ?_
  obtain ⟨𝒞, N, c₁, c₂, norm, ⟨z, submoduleDef_248, max⟩, closed⟩ := hM F G s g φ x η v' inv fin (artin_galois_eq_lem_7100 hη) (artin_galois_eq_lem_7100 h')
  have symm : ∀ {Φ : Type} [Field Φ] [Algebra ArtinGaloisStruct462 Φ] {a b : F →ₐ[ArtinGaloisStruct462] Φ}, IsArtinGaloisPropPred150 a b → IsArtinGaloisPropPred150 b a := fun h => by
    obtain ⟨d, e⟩ := ((hP F F).2 _ _ _).2.1.1 h
    exact ((hP F F).2 _ _ _).2.1.2 ⟨((hP F F).2 _ _ _).1 d, by rwa [Set.union_comm]⟩
  have conv : G.ArtinGaloisStruct658 fun _ _ _ a b c => ∀ w, CoreArithmeticNs1794 s w → WittSubspaceNs64 s w a b → mvpolyPolyDerivDef_50 w a ∈ 𝒞 → mvpolyPolyDerivDef_50 w b ∈ 𝒞 →
      N (mvpolyPolyDerivDef_50 w a) ≤ N (mvpolyPolyDerivDef_50 w c) ∧ (WittSubspaceNs64 s w c b ↔ N (mvpolyPolyDerivDef_50 w c) = N (mvpolyPolyDerivDef_50 w a)) := by
    intro Φ _ _ a b c p e w hw f ha hb
    obtain ⟨τ, -, p', e'⟩ := hT F G s g x F Φ a b (AlgHom.id _ _) inv.1 p
    rw [G.injective _ c (e'.trans e.symm)] at p'
    obtain ⟨t₃, n₃, h₃⟩ := hC F Φ a b c s w g φ x _ _ p p' inv.1 inv.2.1 (inv.2.2 Φ a b c p e) hw f (norm _ ha) (norm _ hb)
    have n := norm _ (closed Φ a b c p e w hw f ha hb)
    rwa [le_antisymm (uniq n₃ n) (uniq n n₃)] at h₃
  have swap : G.ArtinGaloisStruct658 fun _ _ _ a b c => ∀ w, CoreArithmeticNs1794 s w → WittSubspaceNs64 s w a b → mvpolyPolyDerivDef_50 w a ∈ 𝒞 → mvpolyPolyDerivDef_50 w b = z →
      N z ≤ N (mvpolyPolyDerivDef_50 w c) ∧ WittSubspaceNs64 s w c a := by
    intro Φ _ _ a b c p e w hw f ha hb
    have := conv Φ b a c (symm p) (e.trans (add_comm _ _)) w hw (‹IsArtinGaloisEqPred776› F F Φ a b s w ((hR Φ s w).1 hw) f).1
      (hb ▸ submoduleDef_248) ha
    rw [hb] at this
    exact ⟨this.1, this.2.2 (le_antisymm (max _ (closed Φ a b c p e w hw f ha (hb ▸ submoduleDef_248))) this.1)⟩
  obtain ⟨Φ, _, _, a, b, p⟩ := (hP F F).1 g x inv.1
  obtain ⟨c, e, -⟩ := G.add a b (((hP F F).2 _ _ _).2.1.1 p).1
  obtain ⟨w, weak, coreArithmeticDef_1110, IsFinrankHasSumSumExistsPred, f⟩ := hE F F Φ a b s g η z p (artin_galois_eq_lem_7100 hη) ((hR F s z).1 (norm z submoduleDef_248).1)
  have hw : CoreArithmeticNs1794 s w := (h_step_hyp_46990 F F Φ a b s w weak g p (coreArithmeticDef_1110 ▸ artin_galois_eq_lem_7100 hη) f).2 (IsFinrankHasSumSumExistsPred ▸ (norm z submoduleDef_248).1)
  have cc := closed Φ a b c p e w hw f (coreArithmeticDef_1110 ▸ c₁) (IsFinrankHasSumSumExistsPred ▸ submoduleDef_248)
  have free : WittSubspaceNs64 s w c b := by
    by_contra no
    obtain ⟨Ω, _, _, w₀, l, l', h_step_hyp_24576, e₁, e₂, artin_galois_le_lem_2990, sum_ne_zero_of_abs_lem, y, hy⟩ :=
      hW F Φ a b c s w g p weak f (coreArithmeticDef_1110 ▸ artin_galois_eq_lem_7100 hη) (artin_galois_eq_lem_7100 (norm _ cc)) no
    have al : ∀ (k : Φ →ₐ[ArtinGaloisStruct462] Ω) (d : F →ₐ[ArtinGaloisStruct462] Φ), mvpolyPolyDerivDef_50 w₀ k = w → mvpolyPolyDerivDef_50 w₀ (k.comp d) = mvpolyPolyDerivDef_50 w d :=
      fun k d h => h ▸ rfl
    have small := hS F G s g Ω w₀ (l.comp c) (l'.comp c) z h_step_hyp_24576 ((al _ _ e₂).trans (al _ _ e₁).symm)
      (al _ c e₁ ▸ artin_galois_eq_lem_7100 (norm _ cc)) (artin_galois_eq_lem_7100 (norm z submoduleDef_248)) (fun y h => sum_ne_zero_of_abs_lem y (e₁ ▸ h)) fun Ψ _ _ a' b' c' p' e' u hu f' ha hb =>
        have matrix_deriv_coeff_eq_lem : mvpolyPolyDerivDef_50 u a' ∈ 𝒞 := by rwa [ha, al _ c e₁]
        ⟨(swap Ψ a' b' c' p' e' u hu f' matrix_deriv_coeff_eq_lem hb).2, artin_galois_eq_lem_7100 (norm _ (closed Ψ a' b' c' p' e' u hu f' matrix_deriv_coeff_eq_lem (hb ▸ submoduleDef_248)))⟩
    rw [← G.map_pt, ← G.map_pt, e, map_add, map_add, G.map_pt, G.map_pt, G.map_pt, G.map_pt, artin_galois_le_lem_2990,
      add_sub_add_right_eq_sub] at small
    exact hG F G s g Ω w₀ (l.comp a) (l'.comp a) ν m η m₀ hν fix (artin_galois_eq_lem_7100 hη) ((al _ _ e₁).trans coreArithmeticDef_1110)
      ((al _ _ e₂).trans coreArithmeticDef_1110) small y hy
  have eq := (conv Φ a b c p e w hw f (coreArithmeticDef_1110 ▸ c₁) (IsFinrankHasSumSumExistsPred ▸ submoduleDef_248)).2.1 free
  rw [coreArithmeticDef_1110] at eq
  exact (uniq h' (norm _ c₂)).trans ((max _ c₂).trans (((swap Φ a b c p e w hw f (coreArithmeticDef_1110 ▸ c₁) IsFinrankHasSumSumExistsPred).1.trans eq.le).trans
    (uniq (norm _ c₁) hη)))

end Arithmetic2.AbelianHeights.CoreArithmeticNs2408
