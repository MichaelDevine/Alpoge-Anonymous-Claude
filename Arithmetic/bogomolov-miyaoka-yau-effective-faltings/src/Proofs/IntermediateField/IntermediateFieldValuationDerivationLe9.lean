module
public import Proofs.Valuation.ValuationDerivationMvpolyLe2

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs5537
open MvPolynomial
open scoped WithZero

theorem aux_le_lem_10206 {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (hρ : AuxNs70 ρ) (ω : AuxNs3590 ρ) {K : Type} [Field K] [Algebra k K] (w : Valuation K ℤᵐ⁰)
    (hk : ∀ c : k, w (algebraMap k K c) ≤ 1) (δ : Derivation k K K) (h_step_31048 : ∀ x, w x ≤ 1 → w (δ x) ≤ 1)
    (h_step_53040 : ∀ x, w x ≤ 1 → x ≠ 0 → w (δ x / x) ≤ 1) {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}
    (ho : ω.auxDef_5983 o ξ) (a : Fin ω.g) : w (ω.aux_sym_42 a o ξ δ) ≤ 1 := by
  obtain ⟨b, hb⟩ := Finite.exists_max fun l => w (ξ l)
  have aux_sym_989 : ξ b ≠ 0 := fun h => by
    have := hb o
    rw [ho.2.1, h, map_one, map_zero] at this
    exact one_ne_zero (le_antisymm this zero_le')
  have hint : InteriorInternal ω.Λ ξ := ⟨o, ho.1, by rw [ho.2.1]; exact one_ne_zero⟩
  have hx : ∀ l, w (ξ l / ξ b) ≤ 1 := fun l => by
    rw [map_div₀]
    exact (div_le_one₀ (by simpa [pos_iff_ne_zero] using aux_sym_989)).mpr (hb l)
  rw [AuxNs3590.aeval_sum_mem_of_derivation_lem hρ ho aux_sym_989 a δ]
  refine w.map_sum_le fun l _ => ?_
  rw [map_mul]
  refine mul_le_one' (AuxNs1345.aeval_le_lem w hk _ hx _) ?_
  split_ifs with hl
  · exact h_step_53040 _ (hx l) (div_ne_zero (ω.unit K ξ ho.2.2 hint b aux_sym_989 l hl) aux_sym_989)
  · exact h_step_31048 _ (hx l)

theorem eq_zero_of_derivation_mvpoly_lem_6 {k : Type} [Field k] [CharZero k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (hρ : AuxNs70 ρ) (ω : AuxNs3590 ρ) {E L : Type} [Field E] [Field L]
    [Algebra k E] [Algebra E L] [Algebra k L] [IsScalarTower k E L] {n : ℕ} (o : Fin n → Fin (r + 1))
    (x : Fin n → Fin (r + 1) → L) (hx : ∀ j, ω.auxDef_5983 (o j) (x j)) (s : L) (μ : Fin n → Fin ω.g → E)
    (hs : ∀ v : Derivation E L L, v s = ∑ j, ∑ a, μ j a • ω.aux_sym_42 a (o j) (x j) v) (v : Derivation E L L) :
    v s = 0 := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  by_cases halg : IsAlgebraic E s
  · exact IntermediateFieldDerivationNs38.eq_zero_of_derivation_lem_96 (C := L) v halg
  exfalso
  let g : Option (Fin n × Fin (r + 1)) → L := fun t => t.elim s fun p => x p.1 p.2
  let K := IntermediateField.adjoin E (Set.range g)
  haveI : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let aux_sym_8570 : Option (Fin n × Fin (r + 1)) → K := fun t => ⟨g t, IntermediateField.subset_adjoin E _ ⟨t, rfl⟩⟩
  have hgen : IntermediateField.adjoin E (Set.range aux_sym_8570) = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  let aux_sym_9204 : K := aux_sym_8570 none
  let aux_sym_4435 : Fin n → Fin (r + 1) → K := fun j l => aux_sym_8570 (some (j, l))
  have hxK : ∀ j, x j = algebraMap K L ∘ aux_sym_4435 j := fun j => rfl
  have hsK : Transcendental E aux_sym_9204 := fun h => halg (h.algebraMap (A := L))
  have h_step_3647 : ∀ j, ω.auxDef_5983 (o j) (aux_sym_4435 j) := fun j => by
    refine ⟨(hx j).1, (algebraMap K L).injective ?_, fun i => (algebraMap K L).injective ?_⟩
    · rw [map_one]; exact (hx j).2.1
    · rw [map_zero, ← aeval_algebraMap_apply, ← hxK]; exact (hx j).2.2 i
  obtain ⟨E', w, π, D, c, hπ, h_step_42058, hws, hres, hD, hc, h_step_3241⟩ :=
    AuxNs1345.intermediate_field_valuation_ne_zero_lem hgen hsK
  have : CharZero E' := charZero_of_injective_algebraMap (algebraMap E E').injective
  obtain ⟨δ, h_step_31048, h_step_53040, h_step_353⟩ := AuxNs1345.derivation_ne_zero_of_valuation_poly_lem w hπ h_step_42058 hres hD hc h_step_3241
  let h_step_14038 : Derivation E K K := δ.restrictScalars E
  obtain ⟨aux_sym_4818, h_step_44293⟩ := IntermediateFieldDerivationNs38.derivation_alg_hom_eq_lem_13 (K := L) h_step_14038
  have h_step_53491 : ∀ e : E, w (algebraMap E K e) ≤ 1 := fun e => h_step_42058 (algebraMap E E' e)
  have hk : ∀ a : k, w (algebraMap k K a) ≤ 1 := fun a => by
    rw [IsScalarTower.algebraMap_apply k E K]
    exact h_step_53491 _
  have aux_sym_6778 : ∀ j a, ω.aux_sym_42 a (o j) (x j) aux_sym_4818 = algebraMap K L (ω.aux_sym_42 a (o j) (aux_sym_4435 j) h_step_14038) := fun j a => by
    simp only [AuxNs3590.aux_sym_42, map_sum, map_mul, hxK, Function.comp_apply, h_step_44293, aeval_algebraMap_apply]
  have hsum : h_step_14038 aux_sym_9204 = ∑ j, ∑ a, μ j a • ω.aux_sym_42 a (o j) (aux_sym_4435 j) h_step_14038 := by
    apply (algebraMap K L).injective
    have h1 : aux_sym_4818 (algebraMap K L aux_sym_9204) = ∑ j, ∑ a, μ j a • ω.aux_sym_42 a (o j) (x j) aux_sym_4818 := hs aux_sym_4818
    rw [h_step_44293] at h1
    rw [h1]
    simp only [aux_sym_6778, map_sum, ← IsScalarTower.coe_toAlgHom' E K L, map_smul]
  let h_step_9031 : Derivation k K K := h_step_14038.restrictScalars k
  have aux_sym_1515 : ∀ j a, w (ω.aux_sym_42 a (o j) (aux_sym_4435 j) h_step_14038) ≤ 1 := fun j a =>
    aux_le_lem_10206 hρ ω w hk h_step_9031 h_step_31048 h_step_53040 (h_step_3647 j) a
  have hle : w (h_step_14038 aux_sym_9204) ≤ 1 := by
    rw [hsum]
    refine w.map_sum_le fun j _ => w.map_sum_le fun a _ => ?_
    rw [Algebra.smul_def, map_mul]
    exact mul_le_one' (h_step_53491 _) (aux_sym_1515 j a)
  exact (h_step_353 aux_sym_9204 hws).not_ge hle

end AuxNs3019.AuxNs3294.AuxNs5537
