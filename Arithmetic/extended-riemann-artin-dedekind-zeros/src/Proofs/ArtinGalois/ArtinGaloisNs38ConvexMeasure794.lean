module

public import Proofs.ArtinGalois.ArtinGaloisNs38DataZmodZmod186
public import Proofs.ConvexMeasure.AnalyticZeroFreeFamilyArtinGalois72
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureShapes
public import Proofs.ConvexMeasure.ConvexMeasureNs2200ConvexMeasureEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38

open AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ConvexMeasureNs74.convexMeasureDef_794 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {ω : ConvexMeasureNs10} {S G : ℝ} (hreg : ConvexMeasureNs2052 ω S G) {n : ℕ} {σ₀ σ : Type}
    [Fintype σ₀] [DecidableEq σ₀] [Fintype σ] [DecidableEq σ] {ι : Type} (s : Finset ι)
    (hs : (s.card : ℝ) ≤ S) (emb : ι → σ₀ ↪ σ) {q₀ : σ₀ → ℕ} {q : σ → ℕ} [∀ α, NeZero (q₀ α)]
    [∀ α, NeZero (q α)] (h_step_hyp_14030 : ∀ i ∈ s, ∀ α, q (emb i α) = q₀ α) (hq : ArtinGaloisNs1154 ω S n q)
    {a : Nat.Primes → σ₀ → ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureShapesNs ω S n a)
    (hsum : ConvexMeasureShapesNs ω S n fun P => ∑ i ∈ s, Function.extend (emb i) (a P) 0) {B e : ℝ}
    (hB : s.card * B ≤ G) (he : e ≤ 1) (h : w.ConvexMeasureNs74 ω S n a q₀ B e) :
    w.ConvexMeasureNs74 ω S n (fun P => ∑ i ∈ s, Function.extend (emb i) (a P) 0) q (s.card * B + S ^ 30)
      (s.card * e + 1 / S) := by
  have hS : (0 : ℝ) ≤ S := by linarith [hreg.1]
  have hG : 0 ≤ G := le_trans (pow_nonneg hS 50) hreg.2.1
  have hσ : (Fintype.card σ : ℝ) ≤ S := hsum.2.1
  have hBi : ∀ i ∈ s, B ≤ G := by
    intro i hi
    have hc : (1 : ℝ) ≤ s.card := by exact_mod_cast Finset.card_pos.mpr ⟨i, hi⟩
    rcases le_or_gt 0 B with h0 | h0
    · nlinarith
    · linarith
  have h_eq_hyp_9734 : (∑ i ∈ s, fun P => Function.extend (emb i) (a P) 0) =
      fun P => ∑ i ∈ s, Function.extend (emb i) (a P) 0 := by
    funext P
    simp [Finset.sum_apply]
  have hsum' : ConvexMeasureShapesNs ω S n (∑ i ∈ s, fun P => Function.extend (emb i) (a P) 0) := by
    rw [h_eq_hyp_9734]; exact hsum
  have key := CombinatoricsGraphNs232.ConvexMeasureNs74.core_arithmetic_prop_lem_8 hreg s hs (a := fun i P => Function.extend (emb i) (a P) 0)
    (fun i _ => ConvexMeasureNs2200.convex_measure_eq_of_prime_card_lem_2 hS (emb i) ha hσ) hsum' hq (B := fun _ => B) (e := fun _ => e) hBi
    (by simpa using hB) (fun _ _ => he) (fun i hi => ConvexMeasureNs2200.convex_measure_eq_of_prime_card_lem_4 (emb i) (h_step_hyp_14030 i hi) ha hσ h)
  rw [h_eq_hyp_9734] at key
  simpa using key

def norm_iff_lem {N n M r : ℕ} {κ : Type} (i : Fin (r + 1)) (ι : κ) (c : ℕ) (hn : 0 < n)
    (β : Fin N × Fin n × Fin M) : (Fin N × Fin n × Fin M) × Fin (r + 1) × κ :=
  if c < n then ((β.1, ⟨(β.2.1 + c) % n, Nat.mod_lt _ hn⟩, β.2.2), i, ι) else (β, i, ι)

theorem inj_eq_lem_538 {N n M r : ℕ} {κ : Type} (i : Fin (r + 1)) (ι : κ) (c : ℕ) (hn : 0 < n) :
    Function.Injective (norm_iff_lem (N := N) (M := M) i ι c hn) := by
  intro β β' hβ
  obtain ⟨t, k, u⟩ := β
  obtain ⟨t', k', u'⟩ := β'
  unfold norm_iff_lem at hβ
  split_ifs at hβ with hc
  · simp only [Prod.mk.injEq, Fin.mk.injEq] at hβ
    obtain ⟨⟨rfl, hk, rfl⟩, -⟩ := hβ
    have h1 : (k : ℕ) ≡ k' [MOD n] := Nat.ModEq.add_right_cancel' c hk
    rw [Nat.ModEq, Nat.mod_eq_of_lt k.2, Nat.mod_eq_of_lt k'.2] at h1
    rw [Fin.ext h1]
  · simp only [Prod.mk.injEq] at hβ
    obtain ⟨⟨rfl, rfl, rfl⟩, -⟩ := hβ
    rfl

open Classical in
theorem sum_exists_of_inj_lem_2 {N n M r : ℕ} {κ : Type} [DecidableEq κ] (hn : 0 < n) (f : Fin N → ℤ → ℕ) (h η : ℝ)
    (i : Fin (r + 1)) (ι : κ) (ν : (Fin N × Fin n × Fin M) × Fin (r + 1) × κ) :
    ∑ c ∈ Finset.range (r - (i : ℕ) + n), Function.extend (norm_iff_lem i ι c hn) (artinGaloisDef_1354 f h η) 0 ν =
      if ν.2 = (i, ι) then CoreArithmeticNs1442 f h η r ν.1 i else 0 := by
  obtain ⟨β, i', ι'⟩ := ν
  by_cases hν : (i', ι') = (i, ι)
  · obtain ⟨rfl, rfl⟩ : i' = i ∧ ι' = ι := by simpa using hν
    rw [if_pos rfl]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨t, k, u⟩ := β
    rw [show r - (i' : ℕ) + (m + 1) = (m + 1) + (r - i') by omega, Finset.sum_range_add]
    have h1 : ∑ c ∈ Finset.range (m + 1), Function.extend (norm_iff_lem i' ι' c hn) (artinGaloisDef_1354 f h η) 0 ((t, k, u), i', ι') =
        sumDef_150 (n := m + 1) f h η t := by
      rw [Finset.sum_range]
      have h_abs_hyp_36 : ∀ c : Fin (m + 1),
          Function.extend (norm_iff_lem i' ι' (c : ℕ) hn) (artinGaloisDef_1354 f h η) 0 ((t, k, u), i', ι') = artinGaloisDef_1354 f h η (t, k - c, u) := by
        intro c
        have matrix_linear_eq_lem_8968 : norm_iff_lem (M := M) i' ι' (c : ℕ) hn (t, k - c, u) = ((t, k, u), i', ι') := by
          simp only [norm_iff_lem, if_pos c.2]
          refine Prod.ext (Prod.ext rfl (Prod.ext (Fin.ext ?_) rfl)) rfl
          show (((k - c : Fin (m + 1)) : ℕ) + (c : ℕ)) % (m + 1) = k
          rw [← Fin.val_add, sub_add_cancel]
        have := (inj_eq_lem_538 (N := N) (M := M) i' ι' (c : ℕ) hn).extend_apply (artinGaloisDef_1354 f h η) 0 (t, k - c, u)
        rw [matrix_linear_eq_lem_8968] at this
        exact this
      rw [Fintype.sum_congr _ _ h_abs_hyp_36]
      rw [Fintype.sum_equiv (Equiv.subLeft k) (fun c : Fin (m + 1) => artinGaloisDef_1354 f h η (t, k - c, u))
        (fun k' : Fin (m + 1) => artinGaloisDef_1354 f h η (t, k', u)) (fun c => rfl)]
      rfl
    have h2 : ∑ x ∈ Finset.range (r - (i' : ℕ)),
        Function.extend (norm_iff_lem i' ι' (m + 1 + x) hn) (artinGaloisDef_1354 f h η) 0 ((t, k, u), i', ι') =
        (r - (i' : ℕ)) • artinGaloisDef_1354 f h η (t, k, u) := by
      have h_abs_hyp_36 : ∀ x ∈ Finset.range (r - (i' : ℕ)),
          Function.extend (norm_iff_lem i' ι' (m + 1 + x) hn) (artinGaloisDef_1354 f h η) 0 ((t, k, u), i', ι') = artinGaloisDef_1354 f h η (t, k, u) := by
        intro x _
        have matrix_linear_eq_lem_8968 : norm_iff_lem (N := N) (M := M) i' ι' (m + 1 + x) hn (t, k, u) = ((t, k, u), i', ι') := by
          simp only [norm_iff_lem, if_neg (show ¬ m + 1 + x < m + 1 by omega)]
        have := (inj_eq_lem_538 (N := N) (M := M) i' ι' (m + 1 + x) hn).extend_apply (artinGaloisDef_1354 f h η) 0 (t, k, u)
        rw [matrix_linear_eq_lem_8968] at this
        exact this
      rw [Finset.sum_congr rfl h_abs_hyp_36, Finset.sum_const, Finset.card_range]
    rw [h1, h2]
    funext j μ
    simp [CoreArithmeticNs1442, coreArithmeticDef_1914, nsmul_eq_mul, add_comm]
  · rw [if_neg hν]
    apply Finset.sum_eq_zero
    intro c _
    apply Function.extend_apply'
    rintro ⟨β', hβ'⟩
    apply hν
    unfold norm_iff_lem at hβ'
    split_ifs at hβ' <;> simp only [Prod.mk.injEq] at hβ' <;> (obtain ⟨-, rfl, rfl⟩ := hβ'; rfl)

end ArtinDedekindLSeries.ArtinGaloisNs38
