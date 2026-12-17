module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField8
import Proofs.Weierstrass.WeierstrassIntermediateFieldNumberFieldLe5
import Proofs.NumberField.NumberFieldMatrixFinrankLe18
import Proofs.NumberField.NumberFieldMatrixFinrankEq25

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

theorem eq_zero_of_number_field_prime_lem {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)}
    {l p m : ℕ} (hl : l.Prime) (hw : w.valuation L (l : L) < 1) (aux_sym_10106 : ¬ l ∣ 6 * p) (hm : ¬ l ∣ m) :
    aux_sym_7900 w (6 * p * m : L) = 0 := by
  have h : ¬ l ∣ 6 * p * m := fun h => (hl.dvd_mul.mp h).elim aux_sym_10106 hm
  have := eq_zero_of_prime_lem_18 hl hw h
  push_cast at this
  exact this

theorem eq_zero_of_number_field_prime_lem_2 {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)}
    {l p : ℕ} (hl : l.Prime) (hw : w.valuation L (l : L) < 1) (aux_sym_10106 : ¬ l ∣ 6 * p) :
    aux_sym_7900 w (6 * p : L) = 0 := by
  have := eq_zero_of_prime_lem_18 hl hw aux_sym_10106
  push_cast at this
  exact this

theorem finrank_log_le_of_weierstrass_lem (hIM : galoisNumberFieldRingHomDef_6) (h_step_30293 : numberFieldMatrixDetDef_8) {F : Type}
    [Field F] [NumberField F] {W : WeierstrassCurve F} {p d : ℕ} [Fact p.Prime] {L : Type} [Field L]
    [NumberField L] (f : Frame W p L) (hW : weierstrassIntermediateFieldNumberFieldDef W p) (hd : finrank ℚ F ≤ d)
    (hp : 10 ^ 40 ≤ p) (Ψ : (F →+* L) → (F →+* L) → Finset (Matrix (Fin 2) (Fin 2) (ZMod p)))
    (M : (F →+* L) → (F →+* L) → ℕ)
    (hΨ : ∀ a b, a ≠ b → (Ψ a b).card ≤ 6 * d ^ 2 + 2 ∧
      (∀ ψ ∈ Ψ a b, ψ.det ≠ 0 ∧ matrixZmodDef_4 ψ (f.τ a) (f.τ b)) ∧
      ∀ (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L), aux_sym_7900 w (6 * p * M a b : L) = 0 →
        0 ≤ aux_sym_7900 w (a (aux_sym_4971 W)) → (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) →
        (s : L →+* L).comp a = b → ∃ ψ ∈ Ψ a b, ((f.S s a).adjugate * ψ).trace = 0)
    (P : Finset ℕ) (hP : ∀ l ∈ P, l.Prime ∧ (l : ℤ) ∣ discr F ∧ ¬ l ∣ 6 * p ∧
      (∀ a b, a ≠ b → ¬ l ∣ M a b) ∧
      ∀ v : HeightOneSpectrum (𝓞 F), (l : 𝓞 F) ∈ v.asIdeal → v.valuation F (aux_sym_4971 W) ≤ 1) :
    ∑ l ∈ P, log l ≤ (finrank ℚ F : ℝ) ^ 2 * (6 * d ^ 2 + 2) *
      (16 * 10 ^ 30 * d ^ 2 * (2 * ht (aux_sym_4971 W) + log p ^ 3) / (p : ℝ) ^ (1 / 4 : ℝ)) := by
  classical
  have : IsGalois ℚ L := f.aux_sym_2496
  have aux_sym_8036 : Nonempty (F →+* L) := f.embeds
  have : Finite (F →+* L) := ring_hom_lem_13 (L := L) F
  let : Fintype (F →+* L) := Fintype.ofFinite _
  obtain ⟨T, r, hT, hsum⟩ := finset_lem_59 (L := L) P (fun l hl => (hP l hl).1)
  set C : ℝ := 16 * 10 ^ 30 * d ^ 2 * (2 * ht (aux_sym_4971 W) + log p ^ 3) / (p : ℝ) ^ (1 / 4 : ℝ)
  have h_step_43670 : 0 ≤ ht (aux_sym_4971 W) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have h_step_45122 : 0 ≤ log (p : ℝ) :=
    log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have aux_sym_9176 : 0 ≤ C := by positivity
  have h_step_25146 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have h_step_2030 : ∀ w, ∃ k : (F →+* L) × (F →+* L) × Matrix (Fin 2) (Fin 2) (ZMod p), w ∈ T →
      k.1 ≠ k.2.1 ∧ k.2.2 ∈ Ψ k.1 k.2.1 ∧ ∃ s : L ≃ₐ[ℚ] L,
        (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) ∧ (s : L →+* L).comp k.1 = k.2.1 ∧
          ((f.S s k.1).adjugate * k.2.2).trace = 0 := by
    intro w
    by_cases hw : w ∈ T
    · obtain ⟨h_step_29253, hrw⟩ := hT w hw
      obtain ⟨hl, hdisc, h_step_11380, h_step_5770, h_step_52772⟩ := hP _ h_step_29253
      obtain ⟨s, a, hs, aux_sym_4717⟩ := hIM F L (r w) w aux_sym_8036 hl hdisc hrw
      have hab : a ≠ (s : L →+* L).comp a := fun h => aux_sym_4717 h.symm
      obtain ⟨ψ, hψ, aux_sym_6778⟩ := (hΨ a _ hab).2.2 w s
        (eq_zero_of_number_field_prime_lem hl hrw h_step_11380 (h_step_5770 _ _ hab)) (le_of_number_field_ring_hom_lem_3 a hrw h_step_52772) hs rfl
      exact ⟨(a, (s : L →+* L).comp a, ψ), fun _ => ⟨hab, hψ, s, hs, rfl, aux_sym_6778⟩⟩
    · obtain ⟨a⟩ := aux_sym_8036
      exact ⟨(a, a, 0), fun h => absurd h hw⟩
  choose κ hκ using h_step_2030
  have h_step_23817 : ∀ k ∈ T.image κ, (∑ w ∈ T with κ w = k,
      (aux_sym_7900 w (r w : L) : ℝ) * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤ C := by
    intro k hk
    obtain ⟨w₀, hw₀, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hab, hψ, -⟩ := hκ w₀ hw₀
    obtain ⟨aux_sym_6395, h_step_31735⟩ := (hΨ _ _ hab).2.1 _ hψ
    refine finrank_ideal_le_of_weierstrass_lem_5 h_step_30293 f hW hd hp hab aux_sym_6395 h_step_31735 _ r ?_
    intro w hw
    obtain ⟨h_step_41654, h_step_20801⟩ := Finset.mem_filter.mp hw
    obtain ⟨h_step_29253, hrw⟩ := hT w h_step_41654
    obtain ⟨hl, -, h_step_11380, -, h_step_52772⟩ := hP _ h_step_29253
    have hw' := hκ w h_step_41654
    rw [h_step_20801] at hw'
    obtain ⟨-, -, s, hs, hsab, aux_sym_6778⟩ := hw'
    exact ⟨hl, hrw, eq_zero_of_number_field_prime_lem_2 hl hrw h_step_11380, le_of_number_field_ring_hom_lem_3 _ hrw h_step_52772, s, hs, hsab, aux_sym_6778⟩
  have h_step_33885 : ((T.image κ).card : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 * (6 * d ^ 2 + 2) := by
    set U := (Finset.univ : Finset ((F →+* L) × (F →+* L))).filter (fun aux_sym_1303 => aux_sym_1303.1 ≠ aux_sym_1303.2)
    have hsub : T.image κ ⊆ U.biUnion (fun aux_sym_1303 => (Ψ aux_sym_1303.1 aux_sym_1303.2).image (fun ψ => (aux_sym_1303.1, aux_sym_1303.2, ψ))) := by
      intro k hk
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨hab, hψ, -⟩ := hκ w hw
      rw [Finset.mem_biUnion]
      exact ⟨((κ w).1, (κ w).2.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩,
        Finset.mem_image.mpr ⟨_, hψ, rfl⟩⟩
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul U _ (6 * d ^ 2 + 2)
      (fun aux_sym_1303 hab => Finset.card_image_le.trans (hΨ _ _ (Finset.mem_filter.mp hab).2).1))
    have hhom : Fintype.card (F →+* L) ≤ finrank ℚ F := by
      rw [← Nat.card_eq_fintype_card]
      exact finrank_ring_hom_le_of_number_field_lem (L := L) F
    have hU : U.card ≤ finrank ℚ F ^ 2 := by
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_univ, Fintype.card_prod, sq]
      exact Nat.mul_le_mul hhom hhom
    have h2 : (T.image κ).card ≤ finrank ℚ F ^ 2 * (6 * d ^ 2 + 2) :=
      h1.trans (Nat.mul_le_mul_right _ hU)
    exact_mod_cast h2
  have h_step_7688 : ∑ l ∈ P, log (l : ℝ) =
      (∑ w ∈ T, (aux_sym_7900 w (r w : L) : ℝ) * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L := by
    rw [hsum, mul_div_cancel_left₀ _ h_step_25146.ne']
  rw [h_step_7688, ← Finset.sum_fiberwise_of_maps_to (g := κ) (t := T.image κ)
    (fun w hw => Finset.mem_image_of_mem κ hw), Finset.sum_div]
  calc _ ≤ ∑ k ∈ T.image κ, C := Finset.sum_le_sum h_step_23817
    _ = (T.image κ).card * C := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right h_step_33885 aux_sym_9176

end AuxNs3019.AuxNs273
