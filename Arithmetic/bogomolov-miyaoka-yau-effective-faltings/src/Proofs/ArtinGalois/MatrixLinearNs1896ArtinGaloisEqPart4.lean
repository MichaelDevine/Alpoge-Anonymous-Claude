import Proofs.ArtinGalois.MatrixLinearNs1896NormMatrixLinearEq
import Proofs.ArtinGalois.MatrixLinearNs1896SubadditiveTensorNorm

noncomputable section

namespace Arithmetic2.Parshin.MatrixLinearNs1896

open Module CoreArithmeticNs3662 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem artin_galois_eq_lem_3102 : IsArtinGaloisEqPred354 := by
  intro hB hG L Ω _ _ _ t ht Y _ _ ν U f S hν
  obtain ⟨hgA, h_exists_hyp_126⟩ := hG L Ω t ht Y S
  set W : Submodule Ω Y := Submodule.span Ω (S : Set Y) with hW
  let μ : ArtinGaloisDefsNs6 L t → Y × Y → ℝ≥0 := fun b p => ν b p.1 ⊔ expDef_2 b.1 (S : Set Y) p.2
  have hμA : MatrixLinearLocalNs μ (U.prod W) :=
    ((hB.2.degree L Ω t ht Y Y Y).prod ν (fun b => expDef_2 b.1 (S : Set Y)) U W hν hgA).1
  let g : Y × Y →ₗ[Ω] Y := f.coprod LinearMap.id
  have hg : ∀ p : Y × Y, g p = f p.1 + p.2 := fun p => by simp [g]
  have h_mem_hyp_18 := ((hB.2.degree L Ω t ht (Y × Y) Y Y).schemes_curves_prop_lem_1224 μ g (U.prod W) hμA).1
  have h_lt_hyp_468 : ∀ b, ν b 0 = 0 := by
    intro b
    obtain ⟨r, e, -, hon⟩ := hν.1 b
    have h := hon (fun _ => 0)
    simp only [zero_smul, Finset.sum_const_zero, map_zero] at h
    rw [h]
    exact le_antisymm (Finset.sup_le fun _ _ => le_rfl) (by positivity)
  have hg0 : ∀ b : ArtinGaloisDefsNs6 L t, expDef_2 b.1 (S : Set Y) 0 ≤ 0 := fun b =>
    (h_exists_hyp_126 b 0 W.zero_mem 0).2 ⟨0, by simp, by simp⟩
  have hle : ∀ b (p : Y × Y), p ∈ U.prod W → coreArithmeticDef_68 (μ b) g (U.prod W) (g p) ≤ μ b p :=
    fun b p hp => csInf_le (OrderBot.bddBelow _) ⟨p, hp, rfl, rfl⟩
  refine ⟨fun b => coreArithmeticDef_68 (μ b) g (U.prod W), (U.prod W).map g, h_mem_hyp_18, ?_, ?_, ?_⟩
  · intro φ hφ
    have hp : ((φ, 0) : Y × Y) ∈ U.prod W := Submodule.mem_prod.2 ⟨hφ, W.zero_mem⟩
    have hgp : g (φ, 0) = f φ := by simp [hg]
    refine ⟨Submodule.mem_map.2 ⟨_, hp, hgp⟩, fun b => ?_⟩
    have := hle b _ hp
    rw [hgp] at this
    exact this.trans (sup_le le_rfl ((hg0 b).trans (by positivity)))
  · intro s hs
    have hp : ((0, s) : Y × Y) ∈ U.prod W :=
      Submodule.mem_prod.2 ⟨U.zero_mem, Submodule.subset_span hs⟩
    have hgp : g (0, s) = s := by simp [hg]
    refine ⟨Submodule.mem_map.2 ⟨_, hp, hgp⟩, fun b => ?_⟩
    have := hle b _ hp
    rw [hgp] at this
    refine this.trans (sup_le (by rw [h_lt_hyp_468]; positivity) ?_)
    refine (h_exists_hyp_126 b s (Submodule.subset_span hs) 1).2 ⟨fun s' => if s' = s then 1 else 0, ?_, ?_⟩
    · intro s' _
      dsimp only
      split_ifs <;> simp
    · have hs' : s ∈ S := hs
      simp [ite_smul, hs']
  · intro b ψ hψ h1
    have h_step_hyp_7594 : AbelianHeightsNs22 b.1 (μ b) (U.prod W) := hμA.1 b
    obtain ⟨v, core_arithmetic_eq_lem_15176, h_step_hyp_15664, hq⟩ :=
      ((hB.2.norm Ω (Y × Y) Y b.1).prop_fld_1910 (μ b) g (U.prod W) h_step_hyp_7594).2 ψ hψ
    have hv1 : μ b v ≤ 1 := by rw [hq]; exact h1
    obtain ⟨h_le_hyp_8874, hga⟩ := sup_le_iff.1 hv1
    obtain ⟨hvU, h_step_hyp_192⟩ := Submodule.mem_prod.1 core_arithmetic_eq_lem_15176
    obtain ⟨c, hc, hcs⟩ := (h_exists_hyp_126 b v.2 h_step_hyp_192 1).1 hga
    exact ⟨v.1, hvU, h_le_hyp_8874, c, hc, by rw [← h_step_hyp_15664, hg, hcs]⟩

end Arithmetic2.Parshin.MatrixLinearNs1896
