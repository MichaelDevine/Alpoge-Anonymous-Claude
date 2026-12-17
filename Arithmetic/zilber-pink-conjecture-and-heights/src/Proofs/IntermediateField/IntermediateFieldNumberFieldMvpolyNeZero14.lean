import Proofs.IntermediateField.IntermediateFieldNumberFieldValuationEq16

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.H.U
open Matrix Complex aux_sym_9078.aux_sym_3096 aux_sym_9078.aux_sym_6091.aux_sym_5345
open MvPolynomial (aeval eval monomial)
open aux_sym_9078.F (aux_sym_138)
open aux_sym_9078.aux_sym_6091 (auxDef_9977 AuxNs3849 aux_sym_68)
open scoped IntermediateField
open NumberField

theorem aux_sym_7565 {D : AuxStruct54} (C : D.AuxNs171) {y} (h : y ∈ D.X) (O : ValuationSubring ℂ) :
    ∃ c₀, C.θ 3 y c₀ ≠ 0 ∧ ∀ c, aux_sym_138 (C.θ 3) c₀ y c ∈ O := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne y h)
  have : Nonempty (Fin (C.r 3)) := ⟨i⟩
  obtain ⟨c₀, hc⟩ := Finite.exists_max fun c => O.valuation (C.θ 3 y c)
  exact ⟨c₀, fun e => hi (by simpa [e] using hc i), fun c => by
    rw [← O.valuation_le_one_iff, aux_sym_138, map_div₀]; exact div_le_one_of_le₀ (hc c) zero_le⟩
theorem aux_sym_1116 : auxDef_1050 := by
  intro aux_sym_6922 fr aux_sym_5952 hH D C ζ z m₀ aux_sym_1814
  classical
  obtain ⟨a, a0, ho, fx, aux_sym_4696⟩ := zeta z.1
  obtain ⟨c, cl⟩ := aux_sym_7200 (m₀ := m₀) aux_sym_6922 fr aux_sym_5952 hH z aux_sym_1814 (Fintype.equivFin _).toEmbedding ho
  generalize Fintype.card (aux_sym_6957 (C.r 3) Empty) = m at cl
  have pa := aux_sym_9078.aux_sym_6091.aux_sym_5345.aux_sym_5800.aux_decl_6.mul (.const a)
  obtain ⟨d, hd⟩ := (((aux_sym_9078.aux_sym_6091.aux_sym_5345.aux_sym_5800.const (m * ((C.r 3 + 6) * (a + 1)) + 1)).mul (pa.pow 2)).add
    ((aux_sym_9078.aux_sym_6091.aux_sym_5345.aux_sym_5800.const (C.r 3)).mul ((aux_sym_9078.aux_sym_6091.aux_sym_5345.aux_sym_5800.const (2 ^ C.r 3)).mul (pa.mul (.const (C.r 3)))))).add (.const a)
  refine ⟨m, d + c, fun y k η U N P v 𝒬 aux_sym_7472 hs aux_sym_5150 hpr aux_sym_3199 hk hQ => ?_⟩
  have := aux_sym_7472.2.1
  have : NumberField k := NumberField.of_module_finite ℚ _
  obtain ⟨k₁, _, le, aux_sym_10749, r⟩ := aux_sym_4696 k
  replace r := r.trans (Nat.mul_le_mul_right a hk)
  replace hd := (hd P aux_sym_3199).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right d c))
  beta_reduce at hd
  rw [← Nat.cast_pow]
  generalize P ^ (d + c) = B at hd ⊢
  refine (AuxStruct21.aux_lem_284 (W := aux_sym_995 C ζ m₀ m c B η y v) (· ∣ a) a.cast_nonneg (mul_nonneg (Nat.cast_nonneg _) le_rfl)
    (fun s h => log_sum_le_of_prime_lem_3 a0 s fun p b => ⟨(hQ p (h p b).1).1, (h p b).2⟩) fun s _ h => AuxStruct21.card_of_finset_lem_3
      (ι := Fin (C.r 3) × Finset (Fin (C.r 3)) × (k₁ →+* ℂ) × Fin (C.r 3)) (fun i p => C.θ 3 y i.1 ≠ 0 ∧ i.2.1 ∈ C.𝒯 3 ∧
        aux_sym_4884 ζ (aux_sym_138 (C.θ 3) i.1 y) i.2.1 i.2.2.1 i.2.2.2 p) le_rfl (fun p b => ?_) fun i t ⟨p, b⟩ g => .aux_sym_62
      (cl y k k₁ η U N v _ _ _ _ t B aux_sym_7472 hs le aux_sym_10749 aux_sym_5150 hpr (g p b).1 (g p b).2.1 ((Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left r 2)).trans (by omega)) ⟨p, b⟩ fun p b => (g p b).2.2)).mono
    (W' := aux_sym_995 C ζ m₀ m (d + c) B η y v) (fun s h => h.mono hs.1 le_rfl (Nat.le_add_left _ _)) ?_ ?_
  · obtain ⟨pp, O, vp, aux_sym_8494, g⟩ := hQ p (h p b).1
    obtain ⟨σ, aux_sym_8025, x, aux_sym_9900, mv, gen⟩ := g rfl
    obtain ⟨c₀, n0, mem⟩ := aux_sym_7565 C aux_sym_7472.1 O
    have f := fx O σ (aux_eq_lem_14526 O vp pp (h p b).2) aux_sym_8025
    obtain ⟨T, hT, un⟩ : ∃ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, aux_sym_138 (C.θ 3) c₀ y c) = 1 := by
      by_contra! q
      exact aux_sym_8494.1 ⟨c₀, mem, n0, fun T t => ((O.valuation_le_one_iff _).2 (prod_mem fun c _ => mem c)).lt_of_ne (q T t)⟩ rfl
    have : Nonempty (Fin (C.r 3)) := ⟨c₀⟩
    obtain ⟨c₁, aux_sym_4537⟩ := Finite.exists_max fun c => O.valuation (aux_sym_138 (C.θ 3) c₀ y c - σ (aux_sym_138 (C.θ 3) c₀ y c))
    refine ⟨(c₀, T, (σ : ℂ →+* ℂ).comp (algebraMap k₁ ℂ), c₁), n0, hT, pp, O, σ, vp, aux_sym_8025, f, fun _ => rfl, fun e => mv ?_, un, mem, aux_sym_4537⟩
    have q : ∀ c, σ (aux_sym_138 (C.θ 3) c₀ y c) = aux_sym_138 (C.θ 3) c₀ y c := fun c => by
      have := aux_sym_4537 c
      rw [e, sub_self, map_zero, le_zero_iff, map_eq_zero, sub_eq_zero] at this
      exact this.symm
    let F : AuxStruct297 := ((σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)).toIntermediateField fun q => map_ratCast σ q
    refine (gen.2 (k ⊓ F) ⟨aux_sym_7472.1, FiniteDimensional.of_injective (IntermediateField.inclusion (inf_le_left : k ⊓ F ≤ k)).toLinearMap
      (IntermediateField.inclusion_injective (inf_le_left : k ⊓ F ≤ k)), ⟨aux_sym_7472.2.2.1, aux_sym_1011 z f⟩, fun i j => ⟨aux_sym_7472.2.2.2 i j, ?_⟩⟩ aux_sym_9900).2
    rw [← div_div_div_cancel_right₀ n0]
    exact F.div_mem (q i) (q j)
  · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_finset, NumberField.Embeddings.card, mul_one]
    exact le_trans (by gcongr) (le_trans (by omega) hd : C.r 3 * (2 ^ C.r 3 * (P * a * C.r 3)) ≤ B)
  · have : (a : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    have := div_nonneg hs.1 P.cast_nonneg
    linarith

end aux_sym_6671.H.U
