module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation45
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq32
public import Proofs.IntermediateField.IntermediateFieldValuationDerivationEq16
public import Proofs.Valuation.ValuationDerivationPolyLe2

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open Module MvPolynomial
open scoped WithZero

namespace AuxNs1345

theorem aeval_le_lem {k K σ : Type} [Field k] [Field K] [Algebra k K] (v : Valuation K ℤᵐ⁰)
    (hk : ∀ c : k, v (algebraMap k K c) ≤ 1) (x : σ → K) (hx : ∀ j, v (x j) ≤ 1) (p : MvPolynomial σ k) :
    v (aeval x p) ≤ 1 := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hk a
  | add p q hp hq => rw [map_add]; exact (v.map_add _ _).trans (max_le hp hq)
  | mul_X p j hp => rw [map_mul, map_mul, aeval_X]; exact mul_le_one' hp (hx j)

end AuxNs1345

theorem aux_lem_30973 : AuxNs1345 := by
  intro k _ _ r ι ρ hρ ω E K _ _ _ _ _ _ o ξ ho hξ s μ hs v
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  by_cases halg : IsAlgebraic E s
  · exact IntermediateFieldDerivationNs38.eq_zero_of_derivation_lem_96 (C := K) v halg
  exfalso
  obtain ⟨E', w, π, D, c, hπ, h_step_42058, hws, hres, hD, hc, h_step_3241⟩ :=
    AuxNs1345.intermediate_field_valuation_ne_zero_lem hξ halg
  have : CharZero E' := charZero_of_injective_algebraMap (algebraMap E E').injective
  obtain ⟨δ, h_step_31048, h_step_53040, h_step_353⟩ := AuxNs1345.derivation_ne_zero_of_valuation_poly_lem w hπ h_step_42058 hres hD hc h_step_3241
  have h_step_53491 : ∀ e : E, w (algebraMap E K e) ≤ 1 := fun e => h_step_42058 (algebraMap E E' e)
  have hk : ∀ a : k, w (algebraMap k K a) ≤ 1 := fun a => by
    rw [IsScalarTower.algebraMap_apply k E K]
    exact h_step_53491 _
  obtain ⟨b, hb⟩ := Finite.exists_max fun l => w (ξ l)
  have aux_sym_989 : ξ b ≠ 0 := fun h => by
    have := hb o
    rw [ho.2.1, h, map_one, map_zero] at this
    exact one_ne_zero (le_antisymm this zero_le')
  have hint : InteriorInternal ω.Λ ξ := ⟨o, ho.1, by rw [ho.2.1]; exact one_ne_zero⟩
  have hx : ∀ l, w (ξ l / ξ b) ≤ 1 := fun l => by
    rw [map_div₀]
    exact (div_le_one₀ (by simpa [pos_iff_ne_zero] using aux_sym_989)).mpr (hb l)
  let h_step_9031 : Derivation k K K := (δ.restrictScalars E).restrictScalars k
  have aux_sym_1515 : ∀ a, w (ω.aux_sym_42 a o ξ h_step_9031) ≤ 1 := fun a => by
    rw [AuxNs3590.aeval_sum_mem_of_derivation_lem hρ ho aux_sym_989 a h_step_9031]
    refine w.map_sum_le fun l _ => ?_
    rw [map_mul]
    refine mul_le_one' (AuxNs1345.aeval_le_lem w hk _ hx _) ?_
    split_ifs with hl
    · exact h_step_53040 _ (hx l) (div_ne_zero (ω.unit K ξ ho.2.2 hint b aux_sym_989 l hl) aux_sym_989)
    · exact h_step_31048 _ (hx l)
  have hle : w (δ s) ≤ 1 := by
    change w ((δ.restrictScalars E) s) ≤ 1
    rw [hs (δ.restrictScalars E)]
    refine w.map_sum_le fun a _ => ?_
    rw [Algebra.smul_def, map_mul]
    exact mul_le_one' (h_step_53491 _) (aux_sym_1515 a)
  exact (h_step_353 s hws).not_ge hle

end AuxNs3019.AuxNs3294
