import Proofs.CombinatoricsGraph.PositivityCombinatoricsGraphInj
import Proofs.LinearRecurrence.PositivityIntegersLinearRecurrenceEq

namespace Arithmetic2.Roth.Positivity

open Arithmetic2.Roth.Subspace2 Polynomial

theorem computable_eq_lem_574 : IsCoreArithmeticEqPred2488 := by
  rintro h_eq_hyp_3940 ⟨PolynomialRingsNs1864, h_supp_mem_hyp_60, h_step_hyp_53414⟩ ⟨ArtinGaloisNs2240, W, h_eq_hyp_2344, hW, h_step_hyp_28768⟩ ⟨N', hN', h_step_hyp_13884⟩
  have hN : Computable₂ fun k H => max (PolynomialRingsNs1864 k H) (ArtinGaloisNs2240 k H) := Primrec.nat_max.to_comp.comp₂ h_supp_mem_hyp_60 h_eq_hyp_2344
  refine ⟨fun k H => max (PolynomialRingsNs1864 k H) (ArtinGaloisNs2240 k H),
    fun k H => max (max (PolynomialRingsNs1864 k H) (ArtinGaloisNs2240 k H) + W k H) (N' (max (PolynomialRingsNs1864 k H) (ArtinGaloisNs2240 k H), k, H)), hN, ?_, ?_⟩
  · have h_computable_hyp_54 : Computable₂ fun k H => N' (max (PolynomialRingsNs1864 k H) (ArtinGaloisNs2240 k H), k, H) :=
      hN'.comp (Computable.pair hN (Computable.pair Computable.fst Computable.snd))
    exact Primrec.nat_max.to_comp.comp₂ (Primrec.nat_add.to_comp.comp₂ hN hW) h_computable_hyp_54
  intro k H a u hu r hr s β Q hf hs hT
  by_cases hSt : IsStableClass β Q
  · exact Or.inl fun m hm => h_step_hyp_53414 k H a u hu r hr s β Q hf hSt m (le_trans (le_max_left _ _) hm)
  by_cases h_eq_hyp_5348 : IsOscillatingClass β Q
  · refine Or.inr ⟨?_, fun M => ?_⟩
    · obtain ⟨m, hm1, matrix_linear_eq_zero_lem_508, prop_fld_212⟩ :=
        h_step_hyp_28768 k H a u hu r hr s β Q hf h_eq_hyp_5348 (max (PolynomialRingsNs1864 k H) (ArtinGaloisNs2240 k H)) (le_max_right _ _)
      exact ⟨m, hm1, le_trans matrix_linear_eq_zero_lem_508.le (le_max_left _ _), prop_fld_212⟩
    · obtain ⟨m, hm1, -, prop_fld_212⟩ := h_step_hyp_28768 k H a u hu r hr s β Q hf h_eq_hyp_5348 (max M (ArtinGaloisNs2240 k H))
        (le_max_right _ _)
      exact ⟨m, le_trans (le_max_left _ _) hm1, prop_fld_212⟩
  obtain ⟨core_arithmetic_eq_lem_23628, h7⟩ := h_eq_hyp_3940 k H a u hu r hr s β Q hf hs hSt h_eq_hyp_5348
  have hD : dominantCount β Q = 6 ∧ ¬IsCriticalClass 7 β Q := by
    rcases hT with h | h | h | h | h
    · exact absurd h hSt
    · exact absurd h h_eq_hyp_5348
    · omega
    · exact absurd h h7
    · exact h
  refine Or.inr ⟨?_, fun M => ?_⟩
  · obtain ⟨m, hm1, matrix_linear_eq_zero_lem_508, prop_fld_212⟩ :=
      h_step_hyp_13884 (max (PolynomialRingsNs1864 k H) (ArtinGaloisNs2240 k H)) k H a u hu r hr s β Q hf hD.1 hD.2 hSt
    exact ⟨m, hm1, le_trans matrix_linear_eq_zero_lem_508 (le_max_right _ _), prop_fld_212⟩
  · obtain ⟨m, hm1, -, prop_fld_212⟩ := h_step_hyp_13884 M k H a u hu r hr s β Q hf hD.1 hD.2 hSt
    exact ⟨m, hm1, prop_fld_212⟩

theorem core_arithmetic_exists_lem_174 {P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop}
    {N N' : ℕ → ℕ → ℕ} (hD : ClassDichotomyWith P N N') {a init : List ℤ} (hl : IsRecList a init)
    (hP : ClassesSatisfy P a.length (listRecurrence a init)) {r : ℕ}
    (hr : r < skolemPeriod a.length) :
    (∀ q, N a.length (linearRecurrenceDef_10 a init) ≤ q →
        0 ≤ listRecurrence a init (skolemPeriod a.length * q + r)) ∨
      ((∃ q, N a.length (linearRecurrenceDef_10 a init) ≤ q ∧ q ≤ N' a.length (linearRecurrenceDef_10 a init) ∧
          listRecurrence a init (skolemPeriod a.length * q + r) < 0) ∧
        ∀ M, ∃ q, M ≤ q ∧ listRecurrence a init (skolemPeriod a.length * q + r) < 0) := by
  have hu := abs_eq_lem_688 a init hl
  obtain ⟨s, β, Q, hf, -⟩ := combinatorics_graph_eq_lem_1928 _ _ _ _ hu r hr
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · refine Or.inl fun q _ => ?_
    have h0 : (listRecurrence a init (skolemPeriod a.length * q + r) : ℂ) = 0 := by
      rw [hf.2.2.2 q]
      simp [expPolySum]
    have h_deriv_hyp_28 : listRecurrence a init (skolemPeriod a.length * q + r) = 0 := by exact_mod_cast h0
    omega
  · exact hD _ _ _ _ hu r hr s β Q hf hs (hP r hr s β Q hf hs)

theorem computable_eq_lem_516 : IsCoreArithmeticEqPred1622 := by
  intro P ⟨N, N', hN, hN', hD⟩
  have hk : Computable fun p : List ℤ × List ℤ => p.1.length :=
    Computable.list_length.comp Computable.fst
  have hH : Computable fun p : List ℤ × List ℤ => linearRecurrenceDef_10 p.1 p.2 :=
    linear_recurrence_eq_lem_690.to_comp
  have hL : Computable fun p : List ℤ × List ℤ => skolemPeriod p.1.length :=
    (computable_eq_lem_1292 (fun _ _ _ => 0) (fun _ _ => 0) (Computable.const 0)
      (Computable.const 0)).1.comp hk
  have h_le_hyp_4490 : Computable fun p : List ℤ × List ℤ => N p.1.length (linearRecurrenceDef_10 p.1 p.2) :=
    hN.comp hk hH
  have h_coeff_hyp_74 : Computable fun p : List ℤ × List ℤ => N' p.1.length (linearRecurrenceDef_10 p.1 p.2) + 1 :=
    Primrec.nat_add.to_comp.comp (hN'.comp hk hH) (Computable.const 1)
  have h_computable_hyp_28 : Computable₂ fun (p : List ℤ × List ℤ) (b : ℕ × ℕ) => IsAbsLePred100 p b.1 b.2 :=
    linear_recurrence_eq_lem_1020.to_comp
  have hlo : Computable fun p : List ℤ × List ℤ =>
      skolemPeriod p.1.length * N p.1.length (linearRecurrenceDef_10 p.1 p.2) :=
    Primrec.nat_mul.to_comp.comp hL h_le_hyp_4490
  have hhi : Computable fun p : List ℤ × List ℤ =>
      skolemPeriod p.1.length * (N' p.1.length (linearRecurrenceDef_10 p.1 p.2) + 1) :=
    Primrec.nat_mul.to_comp.comp hL h_coeff_hyp_74
  have hmax : Computable fun p : List ℤ × List ℤ => skolemPeriod p.1.length *
      max (N p.1.length (linearRecurrenceDef_10 p.1 p.2)) (N' p.1.length (linearRecurrenceDef_10 p.1 p.2) + 1) :=
    Primrec.nat_mul.to_comp.comp hL (Primrec.nat_max.to_comp.comp h_le_hyp_4490 h_coeff_hyp_74)
  constructor
  · refine ⟨_, h_computable_hyp_28.comp Computable.id ((Computable.const 0).pair hmax), ?_⟩
    intro a init hl hP
    dsimp only [id]
    rw [linear_recurrence_iff_lem_54]
    refine ⟨fun h m => ?_, fun h m _ _ => h m⟩
    have polynomial_rings_eq_lem_148 := fun r (hr : r < skolemPeriod a.length) =>
      core_arithmetic_exists_lem_174 hD hl hP hr
    set L := skolemPeriod a.length
    set K := N a.length (linearRecurrenceDef_10 a init)
    set K' := N' a.length (linearRecurrenceDef_10 a init)
    have h_le_hyp_4022 : 0 < L := Nat.factorial_pos _
    have hm : L * (m / L) + m % L = m := Nat.div_add_mod m L
    have hr : m % L < L := Nat.mod_lt m h_le_hyp_4022
    have val_fld_5822 : L * K ≤ L * max K (K' + 1) := Nat.mul_le_mul_left L (le_max_left _ _)
    have val_fld_6406 : L * (K' + 1) ≤ L * max K (K' + 1) := Nat.mul_le_mul_left L (le_max_right _ _)
    refine le_of_not_gt fun hneg => ?_
    rcases polynomial_rings_eq_lem_148 _ hr with h1 | ⟨⟨q, -, hq, hq'⟩, -⟩
    · by_cases hq : K ≤ m / L
      · have := h1 (m / L) hq
        rw [hm] at this
        exact absurd hneg (not_lt.2 this)
      · have hlt : m / L + 1 ≤ K := by omega
        have h3 : L * (m / L + 1) ≤ L * K := Nat.mul_le_mul_left L hlt
        rw [mul_add_one] at h3
        exact absurd hneg (not_lt.2 (h m (Nat.zero_le _) (by omega)))
    · have h3 : L * (q + 1) ≤ L * (K' + 1) := Nat.mul_le_mul_left L (by omega)
      rw [mul_add_one] at h3
      exact absurd hq' (not_lt.2 (h _ (Nat.zero_le _) (by omega)))
  · refine ⟨_, h_computable_hyp_28.comp Computable.id (hlo.pair hhi), ?_⟩
    intro a init hl hP
    dsimp only [id]
    rw [linear_recurrence_iff_lem_54, Filter.eventually_atTop]
    have polynomial_rings_eq_lem_148 := fun r (hr : r < skolemPeriod a.length) =>
      core_arithmetic_exists_lem_174 hD hl hP hr
    set L := skolemPeriod a.length
    set K := N a.length (linearRecurrenceDef_10 a init)
    set K' := N' a.length (linearRecurrenceDef_10 a init)
    have h_le_hyp_4022 : 0 < L := Nat.factorial_pos _
    constructor
    · intro h
      refine ⟨L * K, fun m h_nat_deg_hyp_70 => ?_⟩
      have hm : L * (m / L) + m % L = m := Nat.div_add_mod m L
      have hr : m % L < L := Nat.mod_lt m h_le_hyp_4022
      have hq : K ≤ m / L := (Nat.le_div_iff_mul_le h_le_hyp_4022).2 (by rw [Nat.mul_comm]; exact h_nat_deg_hyp_70)
      rcases polynomial_rings_eq_lem_148 _ hr with h1 | ⟨⟨q, h_step_hyp_29984, hq, hq'⟩, -⟩
      · have := h1 (m / L) hq
        rwa [hm] at this
      · have h3 : L * (q + 1) ≤ L * (K' + 1) := Nat.mul_le_mul_left L (by omega)
        have h4 : L * K ≤ L * q := Nat.mul_le_mul_left L h_step_hyp_29984
        rw [mul_add_one] at h3
        exact absurd hq' (not_lt.2 (h _ (by omega) (by omega)))
    · rintro ⟨M0, prop_fld_1538⟩ m hm1 _
      have hm : L * (m / L) + m % L = m := Nat.div_add_mod m L
      have hr : m % L < L := Nat.mod_lt m h_le_hyp_4022
      have hq : K ≤ m / L := (Nat.le_div_iff_mul_le h_le_hyp_4022).2 (by rw [Nat.mul_comm]; exact hm1)
      rcases polynomial_rings_eq_lem_148 _ hr with h1 | ⟨-, h2⟩
      · have := h1 (m / L) hq
        rwa [hm] at this
      · obtain ⟨q, polynomial_rings_eq_lem_774, norm_le_lem_540⟩ := h2 M0
        have h4 : q ≤ L * q := Nat.le_mul_of_pos_left q h_le_hyp_4022
        exact absurd norm_le_lem_540 (not_lt.2 (prop_fld_1538 _ (by omega)))

end Arithmetic2.Roth.Positivity
