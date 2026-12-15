module
public import Proofs.PolynomialRings.PolynomialRingsNs518AbelianHeightsNs48

@[expose] public section

noncomputable section

namespace Arithmetic2.PolynomialRingsNs518

namespace CoreArithmeticNs2510

variable {F : Type} [Field F] {δ : ℕ}

theorem core_arithmetic_eq_lem_13210 {f : AbelianHeightsNs180 F δ} {B C : ℕ} (h : f.IsNcardAbsLePred4 B) (hBC : B ≤ C) : f.IsNcardAbsLePred4 C :=
  le_trans h (by exact_mod_cast hBC)

end CoreArithmeticNs2510

open CoreArithmeticNs2510 in
theorem core_arithmetic_eq_lem_20488 : CoreArithmeticNs2510 := by
  intro h_step_hyp_17296 hMin F _ _ H δ hδ
  obtain ⟨B, hB⟩ := H δ hδ
  refine ⟨max B 2, fun f => ?_⟩
  by_cases h2 : f.IsNcardAbsLePred4 2
  · exact core_arithmetic_eq_lem_13210 h2 (le_max_right B 2)
  · obtain ⟨g, M, hfg, hg⟩ := hMin F δ f h2
    exact core_arithmetic_eq_lem_13210 ((h_step_hyp_17296 F δ f g M B hfg).mp (hB g hg)) (le_max_left B 2)

end Arithmetic2.PolynomialRingsNs518
