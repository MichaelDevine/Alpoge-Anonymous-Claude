import Proofs.Polynomial.PolyComplexFinsetNeZero
import Proofs.Computability.ComputableFinsetListEq2

namespace aux_sym_5167.AuxNs191.AuxNs80

open aux_sym_5167.AuxNs191.AuxNs380 Polynomial

theorem aux_lem_14670 : auxDef_11706 := by
  rintro h_step_22293 ⟨aux_sym_8837, h_step_38299, h_step_47298⟩ ⟨aux_sym_7762, W, h_step_13391, hW, h_step_25417⟩ ⟨N', hN', h_step_12243⟩
  have hN : Computable₂ fun k H => max (aux_sym_8837 k H) (aux_sym_7762 k H) := Primrec.nat_max.to_comp.comp₂ h_step_38299 h_step_13391
  refine ⟨fun k H => max (aux_sym_8837 k H) (aux_sym_7762 k H),
    fun k H => max (max (aux_sym_8837 k H) (aux_sym_7762 k H) + W k H) (N' (max (aux_sym_8837 k H) (aux_sym_7762 k H), k, H)), hN, ?_, ?_⟩
  · have h_step_32147 : Computable₂ fun k H => N' (max (aux_sym_8837 k H) (aux_sym_7762 k H), k, H) :=
      hN'.comp (Computable.pair hN (Computable.pair Computable.fst Computable.snd))
    exact Primrec.nat_max.to_comp.comp₂ (Primrec.nat_add.to_comp.comp₂ hN hW) h_step_32147
  intro k H a u hu r hr s β Q hf hs hT
  by_cases hSt : IsStableClass2 β Q
  · exact Or.inl fun m hm => h_step_47298 k H a u hu r hr s β Q hf hSt m (le_trans (le_max_left _ _) hm)
  by_cases h_step_30822 : IsOscillatingClass2 β Q
  · refine Or.inr ⟨?_, fun M => ?_⟩
    · obtain ⟨m, hm1, aux_sym_3668, aux_sym_1236⟩ :=
        h_step_25417 k H a u hu r hr s β Q hf h_step_30822 (max (aux_sym_8837 k H) (aux_sym_7762 k H)) (le_max_right _ _)
      exact ⟨m, hm1, le_trans aux_sym_3668.le (le_max_left _ _), aux_sym_1236⟩
    · obtain ⟨m, hm1, -, aux_sym_1236⟩ := h_step_25417 k H a u hu r hr s β Q hf h_step_30822 (max M (aux_sym_7762 k H))
        (le_max_right _ _)
      exact ⟨m, le_trans (le_max_left _ _) hm1, aux_sym_1236⟩
  obtain ⟨aux_sym_10106, h7⟩ := h_step_22293 k H a u hu r hr s β Q hf hs hSt h_step_30822
  have hD : dominantCount_2 β Q = 6 ∧ ¬IsCriticalClassInternal 7 β Q := by
    rcases hT with h | h | h | h | h
    · exact absurd h hSt
    · exact absurd h h_step_30822
    · omega
    · exact absurd h h7
    · exact h
  refine Or.inr ⟨?_, fun M => ?_⟩
  · obtain ⟨m, hm1, aux_sym_3668, aux_sym_1236⟩ :=
      h_step_12243 (max (aux_sym_8837 k H) (aux_sym_7762 k H)) k H a u hu r hr s β Q hf hD.1 hD.2 hSt
    exact ⟨m, hm1, le_trans aux_sym_3668 (le_max_right _ _), aux_sym_1236⟩
  · obtain ⟨m, hm1, -, aux_sym_1236⟩ := h_step_12243 M k H a u hu r hr s β Q hf hD.1 hD.2 hSt
    exact ⟨m, hm1, aux_sym_1236⟩

theorem le_of_poly_complex_lem {P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop}
    {N N' : ℕ → ℕ → ℕ} (hD : ClassDichotomyWithInternal P N N') {a init : List ℤ} (hl : IsRecListInternal a init)
    (hP : ClassesSatisfyInternal P a.length (aux_sym_9754 a init)) {r : ℕ}
    (hr : r < skolemPeriod_2 a.length) :
    (∀ q, N a.length (listDef_12 a init) ≤ q →
        0 ≤ aux_sym_9754 a init (skolemPeriod_2 a.length * q + r)) ∨
      ((∃ q, N a.length (listDef_12 a init) ≤ q ∧ q ≤ N' a.length (listDef_12 a init) ∧
          aux_sym_9754 a init (skolemPeriod_2 a.length * q + r) < 0) ∧
        ∀ M, ∃ q, M ≤ q ∧ aux_sym_9754 a init (skolemPeriod_2 a.length * q + r) < 0) := by
  have hu := aux_lem_14452 a init hl
  obtain ⟨s, β, Q, hf, -⟩ := aux_lem_10684 _ _ _ _ hu r hr
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · refine Or.inl fun q _ => ?_
    have h0 : (aux_sym_9754 a init (skolemPeriod_2 a.length * q + r) : ℂ) = 0 := by
      rw [hf.2.2.2 q]
      simp [expPolySum_2]
    have h_step_51736 : aux_sym_9754 a init (skolemPeriod_2 a.length * q + r) = 0 := by exact_mod_cast h0
    omega
  · exact hD _ _ _ _ hu r hr s β Q hf hs (hP r hr s β Q hf hs)

theorem aux_lem_12787 : polyComplexDef_12 := by
  intro P ⟨N, N', hN, hN', hD⟩
  have hk : Computable fun p : List ℤ × List ℤ => p.1.length :=
    Computable.list_length.comp Computable.fst
  have hH : Computable fun p : List ℤ × List ℤ => listDef_12 p.1 p.2 :=
    computable_list_lem_21.to_comp
  have hL : Computable fun p : List ℤ × List ℤ => skolemPeriod_2 p.1.length :=
    (aux_lem_32490 (fun _ _ _ => 0) (fun _ _ => 0) (Computable.const 0)
      (Computable.const 0)).1.comp hk
  have h_step_16341 : Computable fun p : List ℤ × List ℤ => N p.1.length (listDef_12 p.1 p.2) :=
    hN.comp hk hH
  have h_step_42975 : Computable fun p : List ℤ × List ℤ => N' p.1.length (listDef_12 p.1 p.2) + 1 :=
    Primrec.nat_add.to_comp.comp (hN'.comp hk hH) (Computable.const 1)
  have h_step_18491 : Computable₂ fun (p : List ℤ × List ℤ) (b : ℕ × ℕ) => listDef_56 p b.1 b.2 :=
    computable_list_lem_35.to_comp
  have hlo : Computable fun p : List ℤ × List ℤ =>
      skolemPeriod_2 p.1.length * N p.1.length (listDef_12 p.1 p.2) :=
    Primrec.nat_mul.to_comp.comp hL h_step_16341
  have hhi : Computable fun p : List ℤ × List ℤ =>
      skolemPeriod_2 p.1.length * (N' p.1.length (listDef_12 p.1 p.2) + 1) :=
    Primrec.nat_mul.to_comp.comp hL h_step_42975
  have hmax : Computable fun p : List ℤ × List ℤ => skolemPeriod_2 p.1.length *
      max (N p.1.length (listDef_12 p.1 p.2)) (N' p.1.length (listDef_12 p.1 p.2) + 1) :=
    Primrec.nat_mul.to_comp.comp hL (Primrec.nat_max.to_comp.comp h_step_16341 h_step_42975)
  constructor
  · refine ⟨_, h_step_18491.comp Computable.id ((Computable.const 0).pair hmax), ?_⟩
    intro a init hl hP
    dsimp only [id]
    rw [iff_of_list_lem_4]
    refine ⟨fun h m => ?_, fun h m _ _ => h m⟩
    have aux_sym_446 := fun r (hr : r < skolemPeriod_2 a.length) =>
      le_of_poly_complex_lem hD hl hP hr
    set L := skolemPeriod_2 a.length
    set K := N a.length (listDef_12 a init)
    set K' := N' a.length (listDef_12 a init)
    have h_step_14704 : 0 < L := Nat.factorial_pos _
    have hm : L * (m / L) + m % L = m := Nat.div_add_mod m L
    have hr : m % L < L := Nat.mod_lt m h_step_14704
    have aux_sym_9572 : L * K ≤ L * max K (K' + 1) := Nat.mul_le_mul_left L (le_max_left _ _)
    have aux_sym_10464 : L * (K' + 1) ≤ L * max K (K' + 1) := Nat.mul_le_mul_left L (le_max_right _ _)
    refine le_of_not_gt fun hneg => ?_
    rcases aux_sym_446 _ hr with h1 | ⟨⟨q, -, hq, hq'⟩, -⟩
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
  · refine ⟨_, h_step_18491.comp Computable.id (hlo.pair hhi), ?_⟩
    intro a init hl hP
    dsimp only [id]
    rw [iff_of_list_lem_4, Filter.eventually_atTop]
    have aux_sym_446 := fun r (hr : r < skolemPeriod_2 a.length) =>
      le_of_poly_complex_lem hD hl hP hr
    set L := skolemPeriod_2 a.length
    set K := N a.length (listDef_12 a init)
    set K' := N' a.length (listDef_12 a init)
    have h_step_14704 : 0 < L := Nat.factorial_pos _
    constructor
    · intro h
      refine ⟨L * K, fun m h_step_50450 => ?_⟩
      have hm : L * (m / L) + m % L = m := Nat.div_add_mod m L
      have hr : m % L < L := Nat.mod_lt m h_step_14704
      have hq : K ≤ m / L := (Nat.le_div_iff_mul_le h_step_14704).2 (by rw [Nat.mul_comm]; exact h_step_50450)
      rcases aux_sym_446 _ hr with h1 | ⟨⟨q, h_step_26473, hq, hq'⟩, -⟩
      · have := h1 (m / L) hq
        rwa [hm] at this
      · have h3 : L * (q + 1) ≤ L * (K' + 1) := Nat.mul_le_mul_left L (by omega)
        have h4 : L * K ≤ L * q := Nat.mul_le_mul_left L h_step_26473
        rw [mul_add_one] at h3
        exact absurd hq' (not_lt.2 (h _ (by omega) (by omega)))
    · rintro ⟨M0, aux_sym_7333⟩ m hm1 _
      have hm : L * (m / L) + m % L = m := Nat.div_add_mod m L
      have hr : m % L < L := Nat.mod_lt m h_step_14704
      have hq : K ≤ m / L := (Nat.le_div_iff_mul_le h_step_14704).2 (by rw [Nat.mul_comm]; exact hm1)
      rcases aux_sym_446 _ hr with h1 | ⟨-, h2⟩
      · have := h1 (m / L) hq
        rwa [hm] at this
      · obtain ⟨q, aux_sym_1386, aux_sym_5010⟩ := h2 M0
        have h4 : q ≤ L * q := Nat.le_mul_of_pos_left q h_step_14704
        exact absurd aux_sym_5010 (not_lt.2 (aux_sym_7333 _ (by omega)))

end aux_sym_5167.AuxNs191.AuxNs80
