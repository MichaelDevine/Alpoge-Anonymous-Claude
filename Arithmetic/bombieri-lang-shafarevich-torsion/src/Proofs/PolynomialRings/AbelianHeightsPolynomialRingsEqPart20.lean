module
public import Proofs.ArtinGalois.AbelianHeightsArtinGaloisPred38

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open NumberField

private theorem polynomial_rings_eq_of_coeff_lem_24 {g : ℕ} {L K : Type} [Field L] [Field K] [Algebra L K]
    {m n : AbelianHeightsNs168 L K g} (hc : ∀ j, (n.coord j : K) = m.coord j)
    (hf : (n.coeff : K) = m.coeff) : n.sum_eq_lem_32 = m.sum_eq_lem_32 := by
  simp only [AbelianHeightsNs168.sum_eq_lem_32, hc, hf]

private theorem polynomial_rings_eq_of_coeff_lem_22 {g : ℕ} {L K : Type} [Field L] [Field K] [Algebra L K]
    {m n : AbelianHeightsNs168 L K g} (b : K) (hc : ∀ j, (n.coord j : K) = m.coord j)
    (hf : (n.coeff : K) = b * m.coeff) : n.sum_eq_lem_32 = b • m.sum_eq_lem_32 := by
  simp only [AbelianHeightsNs168.sum_eq_lem_32, hc, hf, mul_smul]

private theorem bij_prop_lem_42 {L : Type} [Field L] [NumberField L] (f : L →+* L) :
    Function.Bijective f :=
  AlgHom.bijective f.toRatAlgHom

private theorem core_arithmetic_eq_of_inj_lem_68 {L E' : Type} [Field L] [NumberField L] [Field E'] [Algebra L E']
    (Γ : E' ≃+* E') (hΓ : ∀ a : L, Γ (algebraMap L E' a) ∈ Set.range (algebraMap L E')) :
    ∃ γ : L ≃+* L, ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a) := by
  choose f hf using hΓ
  have inj := (algebraMap L E').injective
  let F : L →+* L :=
    { toFun := f
      map_one' := inj (by rw [hf, map_one, map_one])
      map_mul' := fun a b => inj (by rw [hf, map_mul, map_mul, map_mul, hf, hf])
      map_zero' := inj (by rw [hf, map_zero, map_zero])
      map_add' := fun a b => inj (by rw [hf, map_add, map_add, map_add, hf, hf]) }
  exact ⟨RingEquiv.ofBijective F (bij_prop_lem_42 F), fun a => (hf a).symm⟩

private theorem convex_measure_nonempty_lem {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (t : K →+* ℂ) : ∃ s : L →+* ℂ, s.comp (algebraMap K L) = t := by
  let : Algebra K ℂ := t.toAlgebra
  have : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  let s : L →ₐ[K] ℂ := IsAlgClosed.lift
  exact ⟨s.toRingHom, s.comp_algebraMap⟩

private def polynomialRingsDef_486 {g : ℕ} {K E : Type} [Field K] [Field E] [Algebra K E]
    (m : AbelianHeightsNs168 K E g) (b : E) (hb : b ≠ 0) : AbelianHeightsNs168 K E g where
  ring := m.ring ⊔ Algebra.adjoin K {b}
  ring_fg := m.ring_fg.sup ⟨{b}, by rw [Finset.coe_singleton]⟩
  isFractionRing := by
    have := m.isFractionRing
    refine IsFractionRing.of_field _ _ fun z => ?_
    obtain ⟨x, y, _, rfl⟩ := IsFractionRing.div_surjective (A := m.ring) z
    exact ⟨Subalgebra.inclusion le_sup_left x, Subalgebra.inclusion le_sup_left y, rfl⟩
  coord j := Subalgebra.inclusion le_sup_left (m.coord j)
  isTranscendenceBasis := m.isTranscendenceBasis
  coeff := ⟨b * m.coeff, mul_mem (le_sup_right (a := m.ring)
    (Algebra.subset_adjoin (Set.mem_singleton b))) (le_sup_left (b := Algebra.adjoin K {b})
    m.coeff.2)⟩
  coeff_ne_zero := by
    intro h
    have h' : b * (m.coeff : E) = 0 := congrArg Subtype.val h
    rcases mul_eq_zero.1 h' with h'' | h''
    · exact hb h''
    · exact m.coeff_ne_zero (Subtype.ext h'')

private theorem polynomial_rings_prop_of_coeff_lem_12 {g : ℕ} {K L E E' : Type} [Field K] [Field L] [NumberField L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E')
    (h_le_hyp_88 : IsCoeffExistsPred20) (h_step_hyp_51402 : IsCoeffEqPred4)
    (h_step_hyp_45128 : ∀ m m' : AbelianHeightsNs168 L E' g, m.Regular2 → m'.Regular2 →
      ∃ a : L, a ≠ 0 ∧ m.sum_eq_lem_32 = algebraMap L E' a • m'.sum_eq_lem_32)
    (m₀ : AbelianHeightsNs168 K E g) (m₀' m₁ : AbelianHeightsNs168 L E' g) (hm₁ : m₁.Regular2)
    (hc : ∀ j, (m₀'.coord j : E') = φ (m₀.coord j)) (hf : (m₀'.coeff : E') = φ m₀.coeff)
    (e : E') (he : e ≠ 0) (h1 : m₁.sum_eq_lem_32 ≠ 0) (sumDef_264 : m₀'.sum_eq_lem_32 = e • m₁.sum_eq_lem_32)
    (Γ : E' ≃+* E') (hΓ : IsArtinGaloisPropPred38 (L := L) φ Γ) :
    ∃ c : L, Γ e⁻¹ = algebraMap L E' c * e⁻¹ := by
  obtain ⟨γ, hγ⟩ := core_arithmetic_eq_of_inj_lem_68 Γ hΓ.2
  obtain ⟨n₀, h_le_hyp_3716, h_step_hyp_32186, -⟩ := h_le_hyp_88 g L E' γ Γ hγ m₀'
  obtain ⟨n₁, h_step_hyp_22774, h_step_hyp_27008, h_step_hyp_44826⟩ := h_le_hyp_88 g L E' γ Γ hγ m₁
  have hn₀ : n₀.sum_eq_lem_32 = m₀'.sum_eq_lem_32 :=
    polynomial_rings_eq_of_coeff_lem_24 (fun j => by rw [h_le_hyp_3716, hc, hΓ.1]) (by rw [h_step_hyp_32186, hf, hΓ.1])
  have hreg : n₁.Regular2 := fun s => by rw [h_step_hyp_44826]; exact hm₁ _
  obtain ⟨κ, hκ, h_step_hyp_25028⟩ := h_step_hyp_45128 n₁ m₁ hreg hm₁
  have hconj := h_step_hyp_51402 g L E' γ Γ hγ m₀' m₁ n₀ n₁ e h_le_hyp_3716 h_step_hyp_32186 h_step_hyp_22774 h_step_hyp_27008 sumDef_264
  rw [hn₀, sumDef_264, h_step_hyp_25028, smul_smul] at hconj
  have heq : e = Γ e * algebraMap L E' κ := smul_left_injective E' h1 hconj
  have hκ' : algebraMap L E' κ ≠ 0 := (map_ne_zero _).2 hκ
  refine ⟨κ, ?_⟩
  rw [map_inv₀]
  have h_ne_zero_hyp_1610 : Γ e ≠ 0 := (map_ne_zero Γ).2 he
  field_simp
  linear_combination heq

theorem polynomial_rings_eq_lem_3346 : IsArtinGaloisEqPred1734 := by
  intro hBC hCD h_le_hyp_88 h_step_hyp_49118 h_step_hyp_51402 g K L E E' _ _ _ _ _ _ _ _ _ _ φ hcomp h_step_hyp_45128 h_step_hyp_54764 ⟨m₁, hm₁⟩ ⟨m₀⟩
  have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  obtain ⟨m₀', hc₀, hf₀, -⟩ := hBC g K L E E' φ hcomp m₀
  obtain ⟨-, e, he, sumDef_264⟩ := h_step_hyp_49118 g L E' m₀' m₁
  have h1 : m₁.sum_eq_lem_32 ≠ 0 := (h_step_hyp_49118 g L E' m₁ m₀').1
  obtain ⟨l, hl, b, hb⟩ := hCD K L E E' φ hcomp e⁻¹ (inv_ne_zero he)
    (polynomial_rings_prop_of_coeff_lem_12 φ h_le_hyp_88 h_step_hyp_51402 h_step_hyp_45128 m₀ m₀' m₁ hm₁ hc₀ hf₀ e he h1 sumDef_264)
  have polynomial_rings_eq_lem_496 : b ≠ 0 := by
    intro h
    rw [h, map_zero, eq_comm, mul_eq_zero] at hb
    rcases hb with h' | h'
    · exact hl ((map_eq_zero _).1 h')
    · exact inv_ne_zero he h'
  let m := polynomialRingsDef_486 m₀ b polynomial_rings_eq_lem_496
  obtain ⟨m', hc', hf', hs'⟩ := hBC g K L E E' φ hcomp m
  have h_step_hyp_15798 : m'.sum_eq_lem_32 = algebraMap L E' l • m₁.sum_eq_lem_32 := by
    have h2 : m'.sum_eq_lem_32 = φ b • m₀'.sum_eq_lem_32 :=
      polynomial_rings_eq_of_coeff_lem_22 (φ b) (fun j => by rw [hc', hc₀]; rfl)
        (by rw [hf', hf₀]; exact map_mul φ b m₀.coeff)
    rw [h2, hb, sumDef_264, smul_smul, mul_assoc, inv_mul_cancel₀ he, mul_one]
  have hm' : m'.Regular2 := h_step_hyp_54764 m' m₁ l hl h_step_hyp_15798 hm₁
  refine ⟨m, fun t => ?_, m', hm', hc', hf', hs'⟩
  obtain ⟨s, rfl⟩ := convex_measure_nonempty_lem (L := L) t
  rw [← hs']
  exact hm' s

end Arithmetic2.AbelianHeights
