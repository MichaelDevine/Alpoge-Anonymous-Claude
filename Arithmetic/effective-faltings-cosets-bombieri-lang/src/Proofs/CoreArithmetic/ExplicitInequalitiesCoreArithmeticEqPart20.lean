module
public import Proofs.CoreArithmetic.ExplicitInequalitiesArtinGaloisNs2184

@[expose] public section

noncomputable section

namespace Arithmetic2.PolynomialRingsNs518.ExplicitInequalities

open Arithmetic2.PolynomialRingsNs518

namespace CoreArithmeticNs3276

variable {F : Type} [Field F] {δ : ℕ}

theorem core_arithmetic_eq_lem_13210 {f : AbelianHeightsNs180 F δ} {B C : ℕ} (h : f.IsNcardAbsLePred4 B) (hBC : B ≤ C) : f.IsNcardAbsLePred4 C :=
  le_trans h (by exact_mod_cast hBC)

end CoreArithmeticNs3276

open CoreArithmeticNs3276 in
theorem core_arithmetic_eq_lem_504 : CoreArithmeticNs3276 := by
  intro h_step_hyp_17296 hMin F _ _ B hB δ hδ f
  by_cases h2 : f.IsNcardAbsLePred4 2
  · exact core_arithmetic_eq_lem_13210 h2 (by omega)
  · obtain ⟨g, M, hfg, hg⟩ := hMin F δ f h2
    exact core_arithmetic_eq_lem_13210 ((h_step_hyp_17296 F δ f g M (B δ) hfg).mp (hB δ hδ g hg)) (by omega)

end Arithmetic2.PolynomialRingsNs518.ExplicitInequalities
