import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly86

noncomputable section
namespace aux_sym_4781.AuxNs4211
open aux_sym_5167 aux_sym_5167.AuxNs5932
open NumberField Polynomial IntermediateField Module WithZero aux_sym_5167.D

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ}

private theorem poly_exp_le_of_list_lem (M : AuxNs400 K δ Λ) (hδ : 1 ≤ δ) (l : List (ℕ × ℕ))
    (hl : ∀ p ∈ l, p.1 ≤ δ ∧ p.2 ≤ 2 * δ ^ 4) (A : (𝓞 K)[X][X]) (k n : ℕ)
    (hk : k + l.length ≤ 2 * δ ^ 5) (hn : n + 6 * δ ^ 3 * l.length ≤ 14 * δ ^ 8)
    (hA : A.natDegree ≤ n)
    (hA' : ∀ j, (A.coeff j).natDegree ≤ n) :
    (listDef_19 M l A k).natDegree ≤ n + 6 * δ ^ 3 * l.length ∧
      (∀ j, ((listDef_19 M l A k).coeff j).natDegree ≤ n + 6 * δ ^ 3 * l.length) ∧
      coeffSumDef_2 (listDef_19 M l A k) ≤ Real.exp (3 * Λ + 100 * δ) ^ l.length * coeffSumDef_2 A := by
  induction l generalizing A k n with
  | nil => simpa [listDef_19] using ⟨hA, hA'⟩
  | cons p l ih =>
    have hp := hl p (by simp)
    have hl' : ∀ q ∈ l, q.1 ≤ δ ∧ q.2 ≤ 2 * δ ^ 4 := fun q hq => hl q (by simp [hq])
    simp only [List.length_cons] at hk hn ⊢
    have aux_sym_5024 : listDef_19 M (p :: l) A k = listDef_19 M l (auxDef_3067 M p.1 p.2 k A) (k + 1) := rfl
    obtain ⟨hd, hd'⟩ := poly_coeff_le_lem_13 M p.1 p.2 k n A hA hA'
    have hh := exp_le_of_poly_coeff_lem M hδ p.1 p.2 k n hp.1 hp.2 (by omega) (by nlinarith) A hA hA'
    obtain ⟨h1, h2, h3⟩ := ih hl' (auxDef_3067 M p.1 p.2 k A) (k + 1) (n + 6 * δ ^ 3) (by omega)
        (by nlinarith) hd hd'
    rw [aux_sym_5024]
    refine ⟨by nlinarith, fun j => by nlinarith [h2 j], ?_⟩
    calc coeffSumDef_2 (listDef_19 M l (auxDef_3067 M p.1 p.2 k A) (k + 1))
        ≤ Real.exp (3 * Λ + 100 * δ) ^ l.length * coeffSumDef_2 (auxDef_3067 M p.1 p.2 k A) := h3
      _ ≤ Real.exp (3 * Λ + 100 * δ) ^ l.length * (Real.exp (3 * Λ + 100 * δ) * coeffSumDef_2 A) :=
          mul_le_mul_of_nonneg_left hh (by positivity)
      _ = Real.exp (3 * Λ + 100 * δ) ^ (l.length + 1) * coeffSumDef_2 A := by ring

theorem poly_exp_le_lem_2 (M : AuxNs400 K δ Λ) (hδ : 1 ≤ δ) (A : (𝓞 K)[X][X]) (hA : A.natDegree ≤ 2 * δ ^ 3)
    (hA' : ∀ j, (A.coeff j).natDegree ≤ 2 * δ ^ 3) :
    (listDef_69 M δ (2 * δ ^ 4) A).natDegree ≤ 14 * δ ^ 8 ∧
      (∀ j, ((listDef_69 M δ (2 * δ ^ 4) A).coeff j).natDegree ≤ 14 * δ ^ 8) ∧
      coeffSumDef_2 (listDef_69 M δ (2 * δ ^ 4) A) ≤ Real.exp
          ((3 * Λ + 100 * δ) * (2 * δ ^ 5)) * coeffSumDef_2 A := by
  set l := (List.range δ).flatMap fun e => (List.range (2 * δ ^ 4)).map fun i =>
      (e + 1, 2 * δ ^ 4 - i) with hl
  have hlen : l.length = 2 * δ ^ 5 := by
    simp [hl, List.length_flatMap, List.sum_replicate]
    ring
  have hmem : ∀ p ∈ l, p.1 ≤ δ ∧ p.2 ≤ 2 * δ ^ 4 := by
    intro p hp
    simp only [hl, List.mem_flatMap, List.mem_range, List.mem_map] at hp
    obtain ⟨e, he, i, -, rfl⟩ := hp
    exact ⟨by simp; omega, by simp⟩
  have h_step_25200 : 2 * δ ^ 3 + 6 * δ ^ 3 * (2 * δ ^ 5) ≤ 14 * δ ^ 8 := by
    have : δ ^ 3 ≤ δ ^ 8 := Nat.pow_le_pow_right hδ (by norm_num)
    nlinarith
  obtain ⟨h1, h2, h3⟩ := poly_exp_le_of_list_lem M hδ l hmem A 0 (2 * δ ^ 3) (by omega)
      (by rw [hlen]; exact h_step_25200) hA hA'
  rw [hlen] at h1 h2 h3
  refine ⟨h1.trans h_step_25200, fun j => (h2 j).trans h_step_25200, ?_⟩
  change coeffSumDef_2 (listDef_19 M l A 0) ≤ _
  rw [← Real.exp_nat_mul] at h3
  convert h3 using 3
  push_cast
  ring

end aux_sym_4781.AuxNs4211
