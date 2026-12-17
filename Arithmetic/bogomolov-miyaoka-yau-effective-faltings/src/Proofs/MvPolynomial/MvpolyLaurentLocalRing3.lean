import Proofs.LaurentSeries.LaurentAlgHomSubalgebraEq
import Proofs.General.AuxLemmas773

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs4853

open AuxNs204 (AuxNs66)
open AuxNs5779 (polyComplexEventuallyDef_2 complexAnalyticEventuallyDef_20)
open AuxNs204 (AuxNs66)
open AuxNs5779 (polyComplexEventuallyDef_2 complexAnalyticEventuallyDef_20)
open Set Filter Topology Metric IsLocalRing Cone
open scoped LaurentSeries

namespace AuxNs2572

theorem aux_lem_1249 {K : Type} [Field K] [CharZero K] (O : ValuationSubring K)
    (hq : ∀ c : ℚ, (c : K) ∈ O) (n : ℕ) (hn : n ≠ 0) : IsUnit (n : O) := by
  have hmem : (n : K)⁻¹ ∈ O := by simpa using hq ((n : ℚ)⁻¹)
  refine isUnit_iff_exists_inv.2 ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
  have : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn
  simp [this]

theorem aux_lem_3795 {K : Type} [Field K] [CharZero K] (O : ValuationSubring K)
    (hq : ∀ c : ℚ, (c : K) ∈ O) (n : ℕ) (hn : n ≠ 0) : IsUnit (n : O.toSubring) := by
  have hmem : (n : K)⁻¹ ∈ O.toSubring := by simpa using hq ((n : ℚ)⁻¹)
  refine isUnit_iff_exists_inv.2 ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
  have : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn
  simp [this]

theorem eq_of_ring_hom_lem_345 {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} (D : AuxStruct209 R g) (ρ : R →+* R')
    (j : ℕ) (w : ℤ) : (D.map ρ).c j w = ρ (D.c j w) := by
  simp [AuxStruct209.c, AuxStruct209.map, HahnSeries.map_coeff]

theorem aux_sym_188 (cells : AuxNs66) {K : Type} [Field K] [CharZero K] (O : ValuationSubring K)
    (hq : ∀ c : ℚ, (c : K) ∈ O) {g : ℕ} (hg : 0 < g) (D : AuxStruct209 K g) (aux_sym_6589 : D.AuxNs91)
    (hn : D.AuxNs285) (aux_sym_903 : ∀ p ∈ aux_sym_8337 g, D.c p.1 p.2 ∈ O) :
    ∃ D₀ : AuxStruct209 O g, D₀.AuxNs91 ∧ D₀.AuxNs285 ∧ D₀.map O.subtype = D := by
  have aux_sym_3246 := (cells.aux_sym_10313.generate K O.toSubring g D hg
    (aux_lem_3795 O hq _ (Nat.factorial_ne_zero _)) aux_sym_6589).2 hn aux_sym_903
  obtain ⟨D₀, h1, h2, h3, -⟩ := (cells.aux_sym_10313.aux_sym_9134 K g D aux_sym_6589).2.2.2.2.2.2 O O.subtype
    O.subtype_injective (fun j w => ⟨⟨_, aux_sym_3246 j w⟩, rfl⟩)
  exact ⟨D₀, h1, h3 hn, h2⟩

end AuxNs2572

theorem AuxNs2572 : auxDef_7232 := by
  intro cells g S₀ Q co cell hg hD K _ _ r C C' aux_sym_4336 aux_sym_2202 aux_sym_8119 O ev h_step_12597 h_step_52168
  obtain ⟨z, hz, h_step_27609, l, hl⟩ := h_step_52168
  obtain ⟨b, D, h_step_2799, aux_sym_8282⟩ := (hD.aux_sym_4531 K C aux_sym_4336 z).1 hz
  obtain ⟨⟨-, h_step_38058, h_step_45334, Φ, hΦ, -⟩, h_step_30864, -⟩ := h_step_2799
  have hq : ∀ c : ℚ, (c : K) ∈ O := h_step_12597.2.1
  have aux_sym_903 : ∀ p ∈ aux_sym_8337 g, D.c p.1 p.2 ∈ O := by
    intro p hp
    have hp' : p ∈ Set.range co := by rw [hD.box.1]; exact hp
    obtain ⟨q, rfl⟩ := hp'
    have h := h_step_27609 q
    rw [← aux_sym_8282] at h
    exact h
  obtain ⟨D₀, aux_sym_10642, aux_sym_1930, aux_sym_5060⟩ := AuxNs2572.aux_sym_188 cells O hq hg D h_step_38058 h_step_30864 aux_sym_903
  subst aux_sym_5060
  refine ⟨D₀, Φ, aux_sym_10642, aux_sym_1930, hΦ, ?_⟩
  have hdisc := hD.discr O D₀ z.1
    (AuxNs2572.aux_lem_1249 O hq _ (Nat.factorial_ne_zero _)) aux_sym_10642 aux_sym_1930 h_step_45334
  apply (hdisc ℂ ev).1
  refine ⟨l, ?_⟩
  have hcoe : ((MvPolynomial.aeval (D₀.aux_sym_313 co) (Q.δ z.1 l) : O) : K) =
      MvPolynomial.aeval z.2 (Q.δ z.1 l) := by
    have h := MvPolynomial.comp_aeval_apply (D₀.aux_sym_313 co) O.subtype.toIntAlgHom (Q.δ z.1 l)
    have e : (fun i => O.subtype.toIntAlgHom (D₀.aux_sym_313 co i)) =
        (D₀.map O.subtype).aux_sym_313 co := by
      funext i
      simp [AuxStruct209.aux_sym_313, AuxNs2572.eq_of_ring_hom_lem_345]
    rw [e] at h
    rw [← aux_sym_8282, ← h]
    rfl
  have hunit : IsUnit (MvPolynomial.aeval (D₀.aux_sym_313 co) (Q.δ z.1 l) : O) :=
    (O.valuation_eq_one_iff _).2 (by rw [hcoe]; exact hl)
  exact (hunit.map ev).ne_zero

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs4853
