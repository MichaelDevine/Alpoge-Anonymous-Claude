import Proofs.CoreArithmetic.CoreArithmeticNs2274CoreArithmeticStruct98
noncomputable section
namespace Arithmetic2.EffectiveForm
open CoreArithmeticNs3662 CoreArithmeticNs2274

theorem core_arithmetic_eq_lem_7876 : IsMatrixLinearEqPred788 := by
  intro L dl IsMatrixLinearExistsPred212 pl fd rep rel kl
  constructor
  · intro Γ C Q φ hc hQ hφ
    obtain ⟨n, mkPlacedTensor, hn⟩ := hc.1
    obtain ⟨e, core_arithmetic_eq_lem_17194, he⟩ := hφ.1
    have coreArithmeticDef_2268 : ArtinGaloisNs2378 fun π => e π + (n π + 1) ^ 2 := core_arithmetic_eq_lem_17194.add ((mkPlacedTensor.add (.const 1)).pow (.const 2))
    refine PolynomialRingsNs30.congr (R := fun π x => ∃ y : Bool × ℕ × ℕ → ℂ,
        φ π x = (C π x).linearRecurrenceDef (e π + (n π + 1) ^ 2) y ∧ (Q π x).suppSumProdDef 1 ((C π x).linearRecurrenceDef (e π + (n π + 1) ^ 2) y))
      (dl.prop_fld_2224 fun Γ' ρ a ha => ?_) fun π x => ⟨fun h => ?_, fun ⟨y, hy, h⟩ => hy ▸ h⟩
    · exact dl.and (kl.eq (hc.pull ρ) (hφ.pull ρ) (kl.el (hc.pull ρ) (coreArithmeticDef_2268.comp ρ.core_arithmetic_prop_of_prime_lem_8) ha))
        (dl.subst (R := fun π x y => (Q (ρ.par π) (ρ.pt x)).suppSumProdDef 1
          ((C (ρ.par π) (ρ.pt x)).linearRecurrenceDef (e (ρ.par π) + (n (ρ.par π) + 1) ^ 2) y))
          (PolynomialRingsNs30.pull hQ ((ρ.computable_eq_lem_8 (coreArithmeticDef_2268.comp ρ.core_arithmetic_prop_of_prime_lem_8)).abelian_heights_le_lem_14 fun _ => Bool × ℕ × ℕ)) ha)
    · obtain ⟨y, hy⟩ := (rep (C π x) (n π) (hn π x)).2 (φ π x) _ (Nat.add_le_add_right (he π x) _)
      exact ⟨y, hy, hy ▸ h⟩
  · intro Γ C W R hc hW hR
    obtain ⟨n, mkPlacedTensor, hn⟩ := hc.1
    obtain ⟨g, tg, hg⟩ := kl.val_fld_1770 hc
    have coreArithmeticDef_2268 : ArtinGaloisNs2378 fun π => mvpoly_poly_tot_deg_le_lem_236 (g π) (n π) :=
      (tg.add (.const 1)).add ((mkPlacedTensor.add (.const 1)).pow (.const 2))
    have h := core_arithmetic_exists_lem_454 (W := W) fd rep hn hg
    refine PolynomialRingsNs30.congr (dl.prop_fld_1648 (Y := CoreArithmeticStruct98 Γ C W) (W := MatrixLinearNs2564 Γ W) (r := card_abs_prod_le_lem Γ C W _) (h := h)
      (R := fun π x a => R π x (ULift.down a)) ?_ ?_)
      fun π x => ⟨fun ⟨Q, hQ⟩ => ⟨⟨Q⟩, hQ⟩, fun ⟨a, ha⟩ => ⟨_, ha⟩⟩
    · refine PolynomialRingsNs30.congr (Γ := Γ.abelian_heights_le_lem_14 (MatrixLinearNs2564 Γ W)) (R := fun π x => ∀ w : W π, ∃ P : Place ℂ (C π x.1).K, ∀ Q,
          Q.suppSumProdDef 1 ((C π x.1).linearRecurrenceDef (mvpoly_poly_tot_deg_le_lem_236 (g π) (n π)) fun m => x.2 (w, m)) ↔ Q = P)
        (dl.prop_fld_812 hW fun Γ' ρ j => ?_) fun π x => ⟨fun ⟨a, ha⟩ w => ⟨_, ha w⟩, fun hx => ?_⟩
      · exact core_arithmetic_iff_lem_346 L dl IsMatrixLinearExistsPred212 fd rep rel kl ((hc.pull (Hom.polynomialRingsDef_836 Γ _)).pull ρ)
          (kl.el ((hc.pull (Hom.polynomialRingsDef_836 Γ _)).pull ρ) (coreArithmeticDef_2268.comp ρ.core_arithmetic_prop_of_prime_lem_8)
            (polynomial_rings_eq_lem_7166 ((dl.var (MatrixLinearNs2564 Γ W)).pull ρ) fun π m => (j π, m)))
      · choose P hP using hx
        exact ⟨⟨P⟩, hP⟩
    · exact hR _ (Hom.IsPolynomialRingsEqPred1662 Γ _ _ _ h) _ (core_arithmetic_eq_lem_20680 dl IsMatrixLinearExistsPred212 rel kl hc coreArithmeticDef_2268 h)

end Arithmetic2.EffectiveForm
