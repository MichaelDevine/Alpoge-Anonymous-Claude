import Proofs.WittSubspace.ParshinMvpolyPolyFinrank
import Proofs.ArtinGalois.Data2WittSubspaceLe

noncomputable section

namespace Arithmetic2.EffectiveForm

open Parshin Parshin.Data2 Parshin.Data2.ArtinGaloisNs1314
open Module CoreArithmeticNs3662 IntermediateField LinearRecurrenceNs8 CoreArithmeticNs48 Filter DynamicalSetting Val
open scoped Classical NNReal

theorem artin_galois_eq_lem_4378 : IsWittSubspaceEqPred980 := by
  intro ⟨c₁, t₁, hN⟩ hL ⟨c₂, c₃, t₂, t₃, hS⟩ ⟨c₄, t₄, hF⟩
  refine ⟨fun p => c₂ (p.1, p.2, 7, 17), fun p => c₃ (p.1, p.2, 7, 17), fun p => c₄ (p.1 + p.2.1 + 7 + 17 + c₁ p.1 +
    c₂ (p.1, p.2.1, 7, 17) + (c₂ (p.1, p.2.1, 7, 17) + 1) ^ 2 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1,
    c₃ (p.1, p.2.1, 7, 17), p.2.2.2.2.2), by fun_prop, by fun_prop, by fun_prop, fun g n hg => ?_⟩
  obtain ⟨N, A₀, coreArithmeticDef_782, eA, hA₀, hSt⟩ := hS g n 7 17 hg (by norm_num) (by norm_num)
  refine ⟨7, 17, N, A₀, coreArithmeticDef_782, eA, by norm_num, by norm_num, by decide, ?_⟩
  intro F K _ _ _ _ _ _ C h_step_hyp_21130
  obtain ⟨L, X, s, b, e, hX, h_step_hyp_57186⟩ := hSt F K C h_step_hyp_21130
  have h_step_hyp_23306 : ConvexMeasureNs1206 X s 1 ((N + 1) ^ 2) := (artin_galois_le_lem_2206 hX.card 1).2 _ le_rfl
  obtain ⟨f, hf⟩ := (hL K X s g ((N + 1) ^ 2) b hX.branch h_step_hyp_23306).1 h_step_hyp_21130 hg
  obtain ⟨Z, V, hV⟩ := (hL K X s g ((N + 1) ^ 2) b hX.branch h_step_hyp_23306).2 f hf
  refine ⟨X, s, b, e, V, h_step_hyp_57186, ⟨f, Z, hf.1, hf.2, fun E _ _ _ T IsConvexMeasureExistsPred82 => (hV.2 E T IsConvexMeasureExistsPred82).2.ge⟩, ?_⟩
  intro J m hm r n' a p u ha hu ε hε
  obtain ⟨A₂, e₂, key⟩ := hF g n 7 17 (c₁ g) N ((N + 1) ^ 2) J m s n' A₀ ε p hA₀ (hN g) hm hε a ha
  dsimp only
  rw [← coreArithmeticDef_782, ← eA, ← e₂]
  exact key F K C L X b e r u f Z V hX le_rfl hV h_step_hyp_57186.height hu

end Arithmetic2.EffectiveForm
