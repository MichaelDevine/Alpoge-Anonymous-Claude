import Proofs.ArtinGalois.ArtinGaloisNs1930ArtinGaloisNs518

noncomputable section
namespace ExplicitBounds.ArtinGaloisNs1930
open Arithmetic2 Arithmetic2.PlaneModel
open NumberField Polynomial IntermediateField Module WithZero Arithmetic2.D

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ}

private theorem exp_coeff_nat_deg_le_lem (M : ArtinGaloisNs80 K δ Λ) (hδ : 1 ≤ δ) (l : List (ℕ × ℕ))
    (hl : ∀ p ∈ l, p.1 ≤ δ ∧ p.2 ≤ 2 * δ ^ 4) (A : (𝓞 K)[X][X]) (k n : ℕ)
    (hk : k + l.length ≤ 2 * δ ^ 5) (hn : n + 6 * δ ^ 3 * l.length ≤ 14 * δ ^ 8)
    (hA : A.natDegree ≤ n)
    (hA' : ∀ j, (A.coeff j).natDegree ≤ n) :
    (artinGaloisDef_312 M l A k).natDegree ≤ n + 6 * δ ^ 3 * l.length ∧
      (∀ j, ((artinGaloisDef_312 M l A k).coeff j).natDegree ≤ n + 6 * δ ^ 3 * l.length) ∧
      IsMvpolyPolySuppLePred4 (artinGaloisDef_312 M l A k) ≤ Real.exp (3 * Λ + 100 * δ) ^ l.length * IsMvpolyPolySuppLePred4 A := by
  induction l generalizing A k n with
  | nil => simpa [artinGaloisDef_312] using ⟨hA, hA'⟩
  | cons p l ih =>
    have hp := hl p (by simp)
    have hl' : ∀ q ∈ l, q.1 ≤ δ ∧ q.2 ≤ 2 * δ ^ 4 := fun q hq => hl q (by simp [hq])
    simp only [List.length_cons] at hk hn ⊢
    have core_arithmetic_exists_lem_630 : artinGaloisDef_312 M (p :: l) A k = artinGaloisDef_312 M l (derivDef_42 M p.1 p.2 k A) (k + 1) := rfl
    obtain ⟨hd, hd'⟩ := coeff_nat_deg_le_lem_24 M p.1 p.2 k n A hA hA'
    have hh := exp_le_of_coeff_nat_deg_lem M hδ p.1 p.2 k n hp.1 hp.2 (by omega) (by nlinarith) A hA hA'
    obtain ⟨h1, h2, h3⟩ := ih hl' (derivDef_42 M p.1 p.2 k A) (k + 1) (n + 6 * δ ^ 3) (by omega)
        (by nlinarith) hd hd'
    rw [core_arithmetic_exists_lem_630]
    refine ⟨by nlinarith, fun j => by nlinarith [h2 j], ?_⟩
    calc IsMvpolyPolySuppLePred4 (artinGaloisDef_312 M l (derivDef_42 M p.1 p.2 k A) (k + 1))
        ≤ Real.exp (3 * Λ + 100 * δ) ^ l.length * IsMvpolyPolySuppLePred4 (derivDef_42 M p.1 p.2 k A) := h3
      _ ≤ Real.exp (3 * Λ + 100 * δ) ^ l.length * (Real.exp (3 * Λ + 100 * δ) * IsMvpolyPolySuppLePred4 A) :=
          mul_le_mul_of_nonneg_left hh (by positivity)
      _ = Real.exp (3 * Λ + 100 * δ) ^ (l.length + 1) * IsMvpolyPolySuppLePred4 A := by ring

theorem exp_coeff_nat_deg_le_lem_2 (M : ArtinGaloisNs80 K δ Λ) (hδ : 1 ≤ δ) (A : (𝓞 K)[X][X]) (hA : A.natDegree ≤ 2 * δ ^ 3)
    (hA' : ∀ j, (A.coeff j).natDegree ≤ 2 * δ ^ 3) :
    (artinGaloisDef_1128 M δ (2 * δ ^ 4) A).natDegree ≤ 14 * δ ^ 8 ∧
      (∀ j, ((artinGaloisDef_1128 M δ (2 * δ ^ 4) A).coeff j).natDegree ≤ 14 * δ ^ 8) ∧
      IsMvpolyPolySuppLePred4 (artinGaloisDef_1128 M δ (2 * δ ^ 4) A) ≤ Real.exp
          ((3 * Λ + 100 * δ) * (2 * δ ^ 5)) * IsMvpolyPolySuppLePred4 A := by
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
  have h_le_hyp_7036 : 2 * δ ^ 3 + 6 * δ ^ 3 * (2 * δ ^ 5) ≤ 14 * δ ^ 8 := by
    have : δ ^ 3 ≤ δ ^ 8 := Nat.pow_le_pow_right hδ (by norm_num)
    nlinarith
  obtain ⟨h1, h2, h3⟩ := exp_coeff_nat_deg_le_lem M hδ l hmem A 0 (2 * δ ^ 3) (by omega)
      (by rw [hlen]; exact h_le_hyp_7036) hA hA'
  rw [hlen] at h1 h2 h3
  refine ⟨h1.trans h_le_hyp_7036, fun j => (h2 j).trans h_le_hyp_7036, ?_⟩
  change IsMvpolyPolySuppLePred4 (artinGaloisDef_312 M l A 0) ≤ _
  rw [← Real.exp_nat_mul] at h3
  convert h3 using 3
  push_cast
  ring

end ExplicitBounds.ArtinGaloisNs1930
