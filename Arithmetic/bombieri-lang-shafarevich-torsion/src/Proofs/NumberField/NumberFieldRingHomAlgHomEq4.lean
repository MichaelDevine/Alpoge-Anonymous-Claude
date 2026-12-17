module
public import Proofs.Measure.MeasureGaloisIntermediateField

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open NumberField

private theorem eq_of_coeff_lem_18 {g : ℕ} {L K : Type} [Field L] [Field K] [Algebra L K]
    {m n : AuxNs1953 L K g} (hc : ∀ j, (n.coord j : K) = m.coord j)
    (hf : (n.coeff : K) = m.coeff) : n.aux_sym_198 = m.aux_sym_198 := by
  simp only [AuxNs1953.aux_sym_198, hc, hf]

private theorem eq_of_coeff_lem_15 {g : ℕ} {L K : Type} [Field L] [Field K] [Algebra L K]
    {m n : AuxNs1953 L K g} (b : K) (hc : ∀ j, (n.coord j : K) = m.coord j)
    (hf : (n.coeff : K) = b * m.coeff) : n.aux_sym_198 = b • m.aux_sym_198 := by
  simp only [AuxNs1953.aux_sym_198, hc, hf, mul_smul]

private theorem bijective_of_number_field_ring_hom_lem {L : Type} [Field L] [NumberField L] (f : L →+* L) :
    Function.Bijective f :=
  AlgHom.bijective f.toRatAlgHom

private theorem aux_lem_17797 {L E' : Type} [Field L] [NumberField L] [Field E'] [Algebra L E']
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
  exact ⟨RingEquiv.ofBijective F (bijective_of_number_field_ring_hom_lem F), fun a => (hf a).symm⟩

private theorem aux_lem_131 {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (t : K →+* ℂ) : ∃ s : L →+* ℂ, s.comp (algebraMap K L) = t := by
  let : Algebra K ℂ := t.toAlgebra
  have : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  let s : L →ₐ[K] ℂ := IsAlgClosed.lift
  exact ⟨s.toRingHom, s.comp_algebraMap⟩

private def subalgebraFinsetCoeffDef {g : ℕ} {K E : Type} [Field K] [Field E] [Algebra K E]
    (m : AuxNs1953 K E g) (b : E) (hb : b ≠ 0) : AuxNs1953 K E g where
  ring := m.ring ⊔ Algebra.adjoin K {b}
  fld_143 := m.fld_143.sup ⟨{b}, by rw [Finset.coe_singleton]⟩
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

private theorem alg_hom_eq_of_number_field_ring_hom_lem_3 {g : ℕ} {K L E E' : Type} [Field K] [Field L] [NumberField L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E')
    (h_step_366 : ringHomAlgHomComplexDef_13) (h_step_45528 : ringHomAlgHomCoeffDef)
    (h_step_39849 : ∀ m m' : AuxNs1953 L E' g, m.AuxNs315 → m'.AuxNs315 →
      ∃ a : L, a ≠ 0 ∧ m.aux_sym_198 = algebraMap L E' a • m'.aux_sym_198)
    (m₀ : AuxNs1953 K E g) (m₀' m₁ : AuxNs1953 L E' g) (hm₁ : m₁.AuxNs315)
    (hc : ∀ j, (m₀'.coord j : E') = φ (m₀.coord j)) (hf : (m₀'.coeff : E') = φ m₀.coeff)
    (e : E') (he : e ≠ 0) (h1 : m₁.aux_sym_198 ≠ 0) (aux_sym_4336 : m₀'.aux_sym_198 = e • m₁.aux_sym_198)
    (Γ : E' ≃+* E') (hΓ : ringHomAlgHomDef_17 (L := L) φ Γ) :
    ∃ c : L, Γ e⁻¹ = algebraMap L E' c * e⁻¹ := by
  obtain ⟨γ, hγ⟩ := aux_lem_17797 Γ hΓ.2
  obtain ⟨n₀, h_step_13477, h_step_28388, -⟩ := h_step_366 g L E' γ Γ hγ m₀'
  obtain ⟨n₁, h_step_20145, h_step_23883, h_step_39572⟩ := h_step_366 g L E' γ Γ hγ m₁
  have hn₀ : n₀.aux_sym_198 = m₀'.aux_sym_198 :=
    eq_of_coeff_lem_18 (fun j => by rw [h_step_13477, hc, hΓ.1]) (by rw [h_step_28388, hf, hΓ.1])
  have hreg : n₁.AuxNs315 := fun s => by rw [h_step_39572]; exact hm₁ _
  obtain ⟨κ, hκ, h_step_22161⟩ := h_step_39849 n₁ m₁ hreg hm₁
  have hconj := h_step_45528 g L E' γ Γ hγ m₀' m₁ n₀ n₁ e h_step_13477 h_step_28388 h_step_20145 h_step_23883 aux_sym_4336
  rw [hn₀, aux_sym_4336, h_step_22161, smul_smul] at hconj
  have heq : e = Γ e * algebraMap L E' κ := smul_left_injective E' h1 hconj
  have hκ' : algebraMap L E' κ ≠ 0 := (map_ne_zero _).2 hκ
  refine ⟨κ, ?_⟩
  rw [map_inv₀]
  have h_step_44085 : Γ e ≠ 0 := (map_ne_zero Γ).2 he
  field_simp
  linear_combination heq

theorem aux_lem_15075 : auxDef_11140 := by
  intro hBC hCD h_step_366 h_step_43448 h_step_45528 g K L E E' _ _ _ _ _ _ _ _ _ _ φ hcomp h_step_39849 h_step_48494 ⟨m₁, hm₁⟩ ⟨m₀⟩
  have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  obtain ⟨m₀', hc₀, hf₀, -⟩ := hBC g K L E E' φ hcomp m₀
  obtain ⟨-, e, he, aux_sym_4336⟩ := h_step_43448 g L E' m₀' m₁
  have h1 : m₁.aux_sym_198 ≠ 0 := (h_step_43448 g L E' m₁ m₀').1
  obtain ⟨l, hl, b, hb⟩ := hCD K L E E' φ hcomp e⁻¹ (inv_ne_zero he)
    (alg_hom_eq_of_number_field_ring_hom_lem_3 φ h_step_366 h_step_45528 h_step_39849 m₀ m₀' m₁ hm₁ hc₀ hf₀ e he h1 aux_sym_4336)
  have aux_sym_989 : b ≠ 0 := by
    intro h
    rw [h, map_zero, eq_comm, mul_eq_zero] at hb
    rcases hb with h' | h'
    · exact hl ((map_eq_zero _).1 h')
    · exact inv_ne_zero he h'
  let m := subalgebraFinsetCoeffDef m₀ b aux_sym_989
  obtain ⟨m', hc', hf', hs'⟩ := hBC g K L E E' φ hcomp m
  have h_step_13940 : m'.aux_sym_198 = algebraMap L E' l • m₁.aux_sym_198 := by
    have h2 : m'.aux_sym_198 = φ b • m₀'.aux_sym_198 :=
      eq_of_coeff_lem_15 (φ b) (fun j => by rw [hc', hc₀]; rfl)
        (by rw [hf', hf₀]; exact map_mul φ b m₀.coeff)
    rw [h2, hb, aux_sym_4336, smul_smul, mul_assoc, inv_mul_cancel₀ he, mul_one]
  have hm' : m'.AuxNs315 := h_step_48494 m' m₁ l hl h_step_13940 hm₁
  refine ⟨m, fun t => ?_, m', hm', hc', hf', hs'⟩
  obtain ⟨s, rfl⟩ := aux_lem_131 (L := L) t
  rw [← hs']
  exact hm' s

end aux_sym_5167.aux_sym_6953
