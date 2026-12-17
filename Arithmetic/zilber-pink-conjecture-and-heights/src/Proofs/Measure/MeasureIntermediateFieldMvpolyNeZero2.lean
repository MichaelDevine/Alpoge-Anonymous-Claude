module
public import Proofs.Measure.MeasureNumberFieldMvpoly4

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial MeasureTheory

private theorem localization_alg_hom_ne_zero_of_ideal_lem {R : Type*} [CommRing R] [IsDomain R] (p : Ideal R)
    [p.IsPrime] [UniqueFactorizationMonoid (Localization.AtPrime p)] (s' t' : R) (ht' : t' ≠ 0) :
    ∃ s t : R, t ≠ 0 ∧ s * t' = t * s' ∧
      IsRelPrime (algebraMap R (Localization.AtPrime p) s)
        (algebraMap R (Localization.AtPrime p) t) := by
  have hinj : Function.Injective (algebraMap R (Localization.AtPrime p)) :=
    IsLocalization.injective (S := Localization.AtPrime p) p.primeCompl_le_nonZeroDivisors
  have hy : algebraMap R (Localization.AtPrime p) t' ≠ 0 := by
    rw [Ne, ← map_zero (algebraMap R (Localization.AtPrime p))]
    exact hinj.ne ht'
  obtain ⟨t₀, s₀, d, hrel, hdt, hds⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors _ hy
      (algebraMap R (Localization.AtPrime p) s')
  obtain ⟨⟨a, u⟩, hu⟩ := IsLocalization.surj p.primeCompl s₀
  obtain ⟨⟨c, v⟩, aux_sym_6589⟩ := IsLocalization.surj p.primeCompl t₀
  dsimp only at hu aux_sym_6589
  have hw : IsUnit (algebraMap R (Localization.AtPrime p) u *
      algebraMap R (Localization.AtPrime p) v) :=
    (IsLocalization.map_units (Localization.AtPrime p) u).mul
      (IsLocalization.map_units (Localization.AtPrime p) v)
  have hs : algebraMap R (Localization.AtPrime p) (a * v) =
      s₀ * (algebraMap R (Localization.AtPrime p) u * algebraMap R (Localization.AtPrime p) v) := by
    rw [map_mul, ← hu]
    ring
  have ht : algebraMap R (Localization.AtPrime p) (c * u) =
      t₀ * (algebraMap R (Localization.AtPrime p) u * algebraMap R (Localization.AtPrime p) v) := by
    rw [map_mul, ← aux_sym_6589]
    ring
  refine ⟨a * v, c * u, ?_, ?_, ?_⟩
  · intro h0
    apply hy
    rw [← hdt]
    have h1 : t₀ * (algebraMap R (Localization.AtPrime p) u *
        algebraMap R (Localization.AtPrime p) v) = 0 := by
      rw [← ht, h0, map_zero]
    rw [hw.mul_left_eq_zero] at h1
    rw [h1, mul_zero]
  · apply hinj
    simp only [map_mul]
    rw [← hu, ← aux_sym_6589, ← hdt, ← hds]
    ring
  · rw [hs, ht]
    exact (isRelPrime_mul_unit_right hw).mpr hrel.symm

variable {g M : ℕ} {L F : Type} [Field L] [Field F] [Algebra L F]

private theorem ne_zero_of_mvpoly_alg_hom_lem_4 {hM : 0 < M}
    {ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F} {b : aux_sym_10374 g M}
    (hb : auxDef_13540 hM ρ b ≠ 0) : ρ (X (aux_sym_5276 hM)) ≠ 0 := by
  intro h0
  apply hb
  apply Subtype.ext
  show ρ (X b) / ρ (X (aux_sym_5276 hM)) = 0
  rw [h0, div_zero]

private theorem eq_of_mvpoly_alg_hom_lem_7 {hM : 0 < M}
    {ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F} {b : aux_sym_10374 g M}
    (hb : auxDef_13540 hM ρ b ≠ 0) : auxDef_13540 hM ρ (aux_sym_5276 hM) = 1 := by
  apply Subtype.ext
  show ρ (X (aux_sym_5276 hM)) / ρ (X (aux_sym_5276 hM)) = 1
  exact div_self (ne_zero_of_mvpoly_alg_hom_lem_4 hb)

private theorem intermediate_field_eq_of_mvpoly_alg_hom_lem (hM : 0 < M)
    (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F) :
    intermediateFieldMvpolyAlgHomDef_5 hM ρ = IntermediateField.adjoin L
      (Set.range fun c => ρ (X c) / ρ (X (aux_sym_5276 hM))) :=
  rfl

private theorem ne_zero_of_mvpoly_alg_hom_lem_3 {hM : 0 < M}
    {ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F} {b : aux_sym_10374 g M}
    (hb : auxDef_13540 hM ρ b ≠ 0) (r : intermediateFieldMvpolyAlgHomDef_5 hM ρ) :
    ∃ s t : aux_sym_9361 hM ρ b, t ≠ 0 ∧ r * t = s := by
  have h_step_54337 := eq_of_mvpoly_alg_hom_lem_7 hb
  obtain ⟨x, hx⟩ := r
  have hK := intermediate_field_eq_of_mvpoly_alg_hom_lem hM ρ
  have hx' : x ∈ IntermediateField.adjoin L
      (Set.range fun c => ρ (X c) / ρ (X (aux_sym_5276 hM))) := hK ▸ hx
  suffices h : ∀ (y : F) (hy : y ∈ IntermediateField.adjoin L
      (Set.range fun c => ρ (X c) / ρ (X (aux_sym_5276 hM)))), ∃ s t : aux_sym_9361 hM ρ b,
      t ≠ 0 ∧ (⟨y, hK.ge hy⟩ : intermediateFieldMvpolyAlgHomDef_5 hM ρ) * t = s from h x hx'
  intro y hy
  induction hy using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    refine ⟨⟨auxDef_13540 hM ρ c / auxDef_13540 hM ρ b,
        Algebra.subset_adjoin (Set.mem_union_right _ ⟨c, rfl⟩)⟩,
      ⟨auxDef_13540 hM ρ (aux_sym_5276 hM) / auxDef_13540 hM ρ b,
        Algebra.subset_adjoin (Set.mem_union_right _ ⟨aux_sym_5276 hM, rfl⟩)⟩, ?_, ?_⟩
    · intro h
      have h' : auxDef_13540 hM ρ (aux_sym_5276 hM) / auxDef_13540 hM ρ b = 0 :=
        congrArg Subtype.val h
      rw [h_step_54337, one_div, inv_eq_zero] at h'
      exact hb h'
    · show auxDef_13540 hM ρ c *
          (auxDef_13540 hM ρ (aux_sym_5276 hM) / auxDef_13540 hM ρ b) =
        auxDef_13540 hM ρ c / auxDef_13540 hM ρ b
      rw [h_step_54337, mul_one_div]
  | algebraMap a =>
    refine ⟨algebraMap L _ a, 1, one_ne_zero, ?_⟩
    rw [OneMemClass.coe_one, mul_one]
    rfl
  | add x y hx hy ihx ihy =>
    obtain ⟨s₁, t₁, ht₁, e₁⟩ := ihx
    obtain ⟨s₂, t₂, ht₂, e₂⟩ := ihy
    refine ⟨s₁ * t₂ + s₂ * t₁, t₁ * t₂, mul_ne_zero ht₁ ht₂, ?_⟩
    have hsum : (⟨x + y, hK.ge (add_mem hx hy)⟩ : intermediateFieldMvpolyAlgHomDef_5 hM ρ) =
        ⟨x, hK.ge hx⟩ + ⟨y, hK.ge hy⟩ := rfl
    simp only [MulMemClass.coe_mul, AddMemClass.coe_add]
    rw [hsum, ← e₁, ← e₂]
    ring
  | inv x hx ih =>
    obtain ⟨s, t, ht, e⟩ := ih
    have hinv : (⟨x⁻¹, hK.ge (inv_mem hx)⟩ : intermediateFieldMvpolyAlgHomDef_5 hM ρ) = (⟨x, hK.ge hx⟩)⁻¹ :=
      rfl
    by_cases hX : (⟨x, hK.ge hx⟩ : intermediateFieldMvpolyAlgHomDef_5 hM ρ) = 0
    · refine ⟨0, 1, one_ne_zero, ?_⟩
      rw [hinv, hX, inv_zero, zero_mul, ZeroMemClass.coe_zero]
    · refine ⟨t, s, ?_, ?_⟩
      · intro hs
        rw [hs, ZeroMemClass.coe_zero] at e
        rcases mul_eq_zero.mp e with h | h
        · exact hX h
        · exact ht (ZeroMemClass.coe_eq_zero.mp h)
      · rw [hinv, ← e, ← mul_assoc, inv_mul_cancel₀ hX, one_mul]
  | mul x y hx hy ihx ihy =>
    obtain ⟨s₁, t₁, ht₁, e₁⟩ := ihx
    obtain ⟨s₂, t₂, ht₂, e₂⟩ := ihy
    refine ⟨s₁ * s₂, t₁ * t₂, mul_ne_zero ht₁ ht₂, ?_⟩
    have aux_sym_8200 : (⟨x * y, hK.ge (mul_mem hx hy)⟩ : intermediateFieldMvpolyAlgHomDef_5 hM ρ) =
        ⟨x, hK.ge hx⟩ * ⟨y, hK.ge hy⟩ := rfl
    simp only [MulMemClass.coe_mul]
    rw [aux_sym_8200, ← e₁, ← e₂]
    ring

theorem aux_lem_21244 : auxDef_4078 := by
  intro h g
  obtain ⟨M₀, h_step_7816, h_step_39802⟩ := h g
  refine ⟨M₀, h_step_7816, ?_⟩
  intro M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ b φ z₀ hφ h_step_38824 h_step_28844 h_step_31441 r hr
  obtain ⟨hfac, hcop⟩ := h_step_39802 M hM hdvd
  have hb : auxDef_13540 hM ρ b ≠ 0 := by
    intro h0
    have h1 := h_step_31441 b
    rw [div_self h_step_28844] at h1
    have h2 : (⟨auxDef_13540 hM ρ b / auxDef_13540 hM ρ b,
        Algebra.subset_adjoin (Set.mem_union_right _ ⟨b, rfl⟩)⟩ : aux_sym_9361 hM ρ b) = 0 :=
      Subtype.ext (show auxDef_13540 hM ρ b / auxDef_13540 hM ρ b = 0 by
        rw [h0, div_zero])
    rw [h2, map_zero] at h1
    exact zero_ne_one h1
  obtain ⟨s', t', ht', e'⟩ := ne_zero_of_mvpoly_alg_hom_lem_3 hb r
  have : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  have := hfac τ hτ L i y hy F ρ hρ b φ hφ
  obtain ⟨s, t, ht, aux_sym_6827, hrel⟩ := localization_alg_hom_ne_zero_of_ideal_lem (RingHom.ker φ) s' t' ht'
  have aux_sym_9582 : (t : intermediateFieldMvpolyAlgHomDef_5 hM ρ) ≠ 0 := fun h0 => ht (ZeroMemClass.coe_eq_zero.mp h0)
  have h_step_21551 : (t' : intermediateFieldMvpolyAlgHomDef_5 hM ρ) ≠ 0 :=
    fun h0 => ht' (ZeroMemClass.coe_eq_zero.mp h0)
  have aux_sym_1417 : r * t = s := by
    apply mul_right_cancel₀ h_step_21551
    have h3 := congrArg (fun a : aux_sym_9361 hM ρ b => (a : intermediateFieldMvpolyAlgHomDef_5 hM ρ)) aux_sym_6827
    simp only [MulMemClass.coe_mul] at h3
    rw [h3, ← e']
    ring
  refine ⟨s, t, hcop τ hτ L i y hy F ρ hρ b φ hφ z₀ h_step_38824 h_step_28844 h_step_31441 s t ht hrel ?_, aux_sym_1417⟩
  obtain ⟨H, U, hU, hz, hH, hae⟩ := hr
  refine ⟨H, U, hU, hz, hH, ?_⟩
  have hst : (s : intermediateFieldMvpolyAlgHomDef_5 hM ρ) / (t : intermediateFieldMvpolyAlgHomDef_5 hM ρ) = r := by
    rw [div_eq_iff aux_sym_9582, aux_sym_1417]
  rw [hst]
  exact hae

end aux_sym_5167.aux_sym_6953
