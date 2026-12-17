module

public import Proofs.Galois.GaloisNumberFieldAlgHomDefs
public import Proofs.Measure.MeasureGaloisNumberField77

@[expose] public section

namespace aux_sym_10207.AuxNs404

open aux_sym_9833 aux_sym_9833.Field.AuxNs305

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

noncomputable def auxDef_3649 (β₁ η : ℝ) : ℕ := (auxDef_7627 β₁ η).toNat

theorem aux_ne_zero_lem_646 {β₁ η : ℝ} (hβ₁ : 0 < β₁) (hη : 0 < η) {n : ℕ} {f : ℤ → ℕ}
    (hf : auxDef_10122 β₁ η n f) :
    (∀ k, f k ≠ 0 → 0 ≤ k ∧ k < auxDef_3649 β₁ η) ∧ (auxDef_3649 β₁ η : ℝ) * η < β₁ + η := by
  have hpos : (0 : ℝ) < β₁ / η := div_pos hβ₁ hη
  have hT : (0 : ℤ) < auxDef_7627 β₁ η := by unfold auxDef_7627; exact Int.ceil_pos.mpr hpos
  have hE : ((auxDef_3649 β₁ η : ℕ) : ℤ) = auxDef_7627 β₁ η := by unfold auxDef_3649; exact Int.toNat_of_nonneg hT.le
  refine ⟨fun k hk => ?_, ?_⟩
  · obtain ⟨h0, aux_sym_6640⟩ := hf.2 k hk
    refine ⟨h0, ?_⟩
    rw [hE]
    have h2 : ((k : ℝ) + 1) ≤ β₁ / η := (le_div_iff₀ hη).mpr aux_sym_6640
    unfold auxDef_7627
    rw [Int.lt_ceil]
    linarith
  · have hR : ((auxDef_3649 β₁ η : ℕ) : ℝ) = ((auxDef_7627 β₁ η : ℤ) : ℝ) := by rw [← hE, Int.cast_natCast]
    rw [hR]
    unfold auxDef_7627
    have h1 := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (β₁ / η)) hη
    have h2 : β₁ / η * η = β₁ := div_mul_cancel₀ _ hη.ne'
    rw [add_mul, h2, one_mul] at h1
    exact h1

theorem finset_card_eq_lem_31 (D : AuxNs6532 F) (n : ℕ) (t : Fin (D.aux_sym_2312 n)) :
    (Finset.univ.filter fun u => D.ρ n u = some t).card = D.Q n := by
  classical
  have h_step_10179 : (Finset.univ.filter fun u => D.ρ n u = some t) =
      Finset.univ.image (fun r : Fin (D.Q n) => D.y n (t, r)) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      unfold AuxNs6532.ρ at h
      split_ifs at h with hex
      · refine ⟨(Classical.choose hex).2, ?_⟩
        have hc := Classical.choose_spec hex
        have h' : (Classical.choose hex).1 = t := Option.some.inj h
        rw [← h']
        exact hc
    · rintro ⟨r, rfl⟩
      unfold AuxNs6532.ρ
      split_ifs with hex
      · rw [D.fld_1905 n (Classical.choose_spec hex)]
      · exact absurd ⟨_, rfl⟩ hex
  rw [h_step_10179, Finset.card_image_of_injective _ fun a b h => congrArg Prod.snd (D.fld_1905 n h)]
  simp

theorem aux_le_lem_1229 {G : Type*} (D : AuxNs6532 F) (h_step_9047 : ℕ)
    (hg : ∀ n t k, D.g n t k ≤ n) (τ : G) (b n j : ℕ) :
    0 ≤ cardOptionSumDef_2 (G := G) (fun n => Fin (D.aux_sym_2312 n)) (auxDef_1281 D h_step_9047) D.ρ τ b n j ∧
      cardOptionSumDef_2 (G := G) (fun n => Fin (D.aux_sym_2312 n)) (auxDef_1281 D h_step_9047) D.ρ τ b n j ≤ n := by
  have h_step_12338 : ∀ o : Option (Fin (D.aux_sym_2312 n)),
      0 ≤ optionDef_108 (auxDef_1281 D h_step_9047 n) o j ∧ optionDef_108 (auxDef_1281 D h_step_9047 n) o j ≤ n := by
    rintro (_ | t)
    · simp [optionDef_108]
    · simp only [optionDef_108, auxDef_1281, aux_decl_442]
      exact ⟨by positivity, by exact_mod_cast hg n t _⟩
  have hF : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  simp only [cardOptionSumDef_2]
  constructor
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => (h_step_12338 _).1)
  · calc (Fintype.card F : ℝ)⁻¹ * ∑ y, optionDef_108 (auxDef_1281 D h_step_9047 n) (D.ρ n y) j
          ≤ (Fintype.card F : ℝ)⁻¹ * ∑ _y : F, (n : ℝ) := by
            gcongr with y
            exact (h_step_12338 _).2
      _ = n := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            field_simp

theorem aux_eq_zero_lem_1063 {G : Type*} (D : AuxNs6532 F) (h_step_9047 : ℕ)
    (hg : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k) (τ : G) (b n j : ℕ) (hj : h_step_9047 ≤ j) :
    cardOptionSumDef_2 (G := G) (fun n => Fin (D.aux_sym_2312 n)) (auxDef_1281 D h_step_9047) D.ρ τ b n j = 0 := by
  simp only [cardOptionSumDef_2]
  rw [Finset.sum_eq_zero, mul_zero]
  intro y _
  generalize D.ρ n y = o
  cases o with
  | none => rfl
  | some t =>
    simp only [optionDef_108, auxDef_1281, aux_decl_442]
    have : D.g n t ((h_step_9047 : ℤ) - 1 - j) = 0 := by
      by_contra h
      have := hg n t _ h
      omega
    simp [this]

theorem finset_card_mem_lem_5 {G : Type*} (D : AuxNs6532 F) {β₁ η : ℝ} (hη : 0 < η) (n : ℕ)
    (hg : ∀ t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < auxDef_3649 β₁ η) (hK : 1 ≤ D.aux_sym_2312 n) (J : ℕ)
    (aux_sym_5952 : auxDef_3649 β₁ η ≤ J + 1) (τ : G) (b : ℕ) :
    η * ∑ j ∈ Finset.range (J + 1),
        cardOptionSumDef_2 (G := G) (fun n => Fin (D.aux_sym_2312 n)) (auxDef_1281 D (auxDef_3649 β₁ η)) D.ρ τ b n j =
      (D.Q n * D.aux_sym_2312 n : ℕ) / (Fintype.card F : ℝ) * finsetSumDef_65 β₁ η (D.g n) := by
  classical
  let f : ℤ → ℝ := fun k => ∑ t, (D.g n t k : ℝ)
  have hF : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hKc : (D.aux_sym_2312 n : ℝ) ≠ 0 := by exact_mod_cast (by omega : D.aux_sym_2312 n ≠ 0)
  have ha : ∀ j, cardOptionSumDef_2 (G := G) (fun n => Fin (D.aux_sym_2312 n)) (auxDef_1281 D (auxDef_3649 β₁ η)) D.ρ τ b n j =
      (Fintype.card F : ℝ)⁻¹ * (D.Q n * f ((auxDef_3649 β₁ η : ℤ) - 1 - j)) := by
    intro j
    simp only [cardOptionSumDef_2]
    rw [sum_eq_of_card_option_lem (finset_card_eq_lem_31 D n) (fun o => optionDef_108 (auxDef_1281 D (auxDef_3649 β₁ η) n) o j) rfl]
    rfl
  have h0 : ∀ k : ℤ, k < 0 → f k = 0 := by
    intro k hk
    refine Finset.sum_eq_zero fun t _ => ?_
    by_contra h
    have aux_sym_8036 : D.g n t k ≠ 0 := fun h' => h (by rw [h']; simp)
    have := (hg t k aux_sym_8036).1
    omega
  have s1 : ∑ j ∈ Finset.range (J + 1), f ((auxDef_3649 β₁ η : ℤ) - 1 - j) =
      ∑ j ∈ Finset.range (auxDef_3649 β₁ η), f ((auxDef_3649 β₁ η : ℤ) - 1 - j) := by
    symm
    refine Finset.sum_subset
      (fun x hx => Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hx) aux_sym_5952)) fun j hj h_step_39851 => h0 _ ?_
    simp only [Finset.mem_range] at hj h_step_39851
    omega
  have s2 : ∑ j ∈ Finset.range (auxDef_3649 β₁ η), f ((auxDef_3649 β₁ η : ℤ) - 1 - j) =
      ∑ j ∈ Finset.range (auxDef_3649 β₁ η), f j := by
    refine (Finset.sum_congr rfl fun j hj => ?_).trans
      (Finset.sum_range_reflect (fun j : ℕ => f j) (auxDef_3649 β₁ η))
    have := Finset.mem_range.mp hj
    show f _ = f _
    congr 1
    omega
  have aux_sym_7098 : ∑ j ∈ Finset.range (auxDef_3649 β₁ η), f j = ∑ k ∈ Finset.Ico 0 (auxDef_7627 β₁ η), f k := by
    refine Finset.sum_nbij' (fun j : ℕ => (j : ℤ)) (fun k : ℤ => k.toNat) ?_ ?_ ?_ ?_ ?_ <;>
      intros <;> simp_all [Finset.mem_Ico, Finset.mem_range, auxDef_3649]
  simp only [ha]
  rw [← Finset.mul_sum, ← Finset.mul_sum, s1, s2, aux_sym_7098]
  simp only [finsetSumDef_65, f]
  rw [← Finset.sum_div]
  push_cast
  field_simp

end aux_sym_10207.AuxNs404
