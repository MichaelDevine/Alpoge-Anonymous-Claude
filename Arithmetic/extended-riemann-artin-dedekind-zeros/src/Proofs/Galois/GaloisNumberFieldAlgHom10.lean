module

public import Proofs.Integration.IntegralGaloisNumberFieldLe3
public import Proofs.Topology.EventuallyFilterExp6
public import Proofs.Finset.FinsetCardOption62
public import Proofs.Prime.PrimeLogFinset6

@[expose] public section

noncomputable section

namespace aux_sym_10207
open aux_sym_9833 aux_sym_9833.Field.AuxNs305 Filter
variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_lem_6060 (hw : aux_sym_9833.Field.AuxNs305.galoisNumberFieldDef_2 L) (hh : aux_sym_9833.Field.AuxNs305.expNnrealDef_4 L) (hc : algHomLogSumDef L)
    (hl : algHomExpLogDef L) : logFinsetCardDef_9 (aux_sym_9833.idealAlgHomPrimeDef L) := by
  classical
  intro β h_step_45916 h_step_10953
  obtain ⟨w₀, -⟩ := hw 0
  set β₁ : ℝ := min β (1 / 100) / 2 with h_step_14879
  have h_step_30143 : 0 < min β (1 / 100) := lt_min h_step_45916 (by norm_num)
  have h_step_46795 : 0 < β₁ := by positivity
  have h_step_10509 : β₁ ≤ 1 / 100 := by have := min_le_right β (1 / 100); rw [h_step_14879]; linarith
  have h_step_13832 : β₁ ≤ β / 2 := by have := min_le_left β (1 / 100); rw [h_step_14879]; linarith
  obtain ⟨c₁, h_step_12635, hc₁, hcol⟩ := hc w₀ β₁ h_step_46795 h_step_10509
  obtain ⟨K₀, h_step_37097, A, h_step_11342⟩ := AuxNs404.alg_hom_exp_ne_zero_lem_7 L hl w₀ h_step_45916 h_step_10953
  set aux_sym_2428 : ℝ := max h_step_12635 0 with h_step_49031
  set h_step_51516 : ℝ := max h_step_37097 0 with h_step_50821
  have h_step_10688 : 0 ≤ aux_sym_2428 := le_max_right _ _
  have h_step_18652 : 0 ≤ h_step_51516 := le_max_right _ _
  refine ⟨c₁ / 2, by positivity, aux_sym_2428 + 1, K₀, ?_⟩
  intro ε hε h_step_51878 δ hδ aux_sym_8380
  obtain ⟨h₀, hh₀, hcol⟩ := hcol ε (δ / 2) hε (by positivity) (A + 2)
  obtain ⟨a', c₂, hcol⟩ := hcol (h₀ + 1)
  set aux_sym_10696 : ℝ := 3 * |a'| + h₀ + 8 with h_step_13837
  obtain ⟨c₃, h_step_11342⟩ := h_step_11342 aux_sym_10696
  set c : ℕ := max c₂ c₃ + ⌈|A|⌉₊ + ⌈3 * |a'|⌉₊ + ⌈h₀⌉₊ + 45 with h_step_47321
  obtain ⟨c', h_step_13601⟩ := AuxNs404.alg_hom_log_le_lem L hh c
  obtain ⟨B, aux_sym_398⟩ := AuxNs404.eventually_filter_le_lem_117 L w₀ c c' (by omega)
  obtain ⟨x₁, hcol⟩ := hcol B
  obtain ⟨x₂, h_step_11342⟩ := h_step_11342 B
  set d : ℝ := ((Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) with h_step_14440
  set aux_sym_6630 : ℝ := ((Fintype.card w₀.D : ℕ) : ℝ) with h_step_45805
  have aux_sym_6653 : 0 ≤ d := Nat.cast_nonneg _
  have h_step_31408 : 0 ≤ aux_sym_6630 := Nat.cast_nonneg _
  have hcR : (3 : ℝ) * |a'| + 45 ≤ c := by
    have h1 := Nat.le_ceil (3 * |a'|)
    have h2 : ⌈3 * |a'|⌉₊ + 45 ≤ c := by omega
    have h3 : ((⌈3 * |a'|⌉₊ : ℕ) : ℝ) + 45 ≤ (c : ℝ) := by exact_mod_cast h2
    linarith
  have h_step_54585 : |A| + 3 ≤ (c : ℝ) := by
    have h1 := Nat.le_ceil |A|
    have h2 : ⌈|A|⌉₊ + 45 ≤ c := by omega
    have h3 : ((⌈|A|⌉₊ : ℕ) : ℝ) + 45 ≤ (c : ℝ) := by exact_mod_cast h2
    linarith
  have h_step_24101 : 45 ≤ c := by omega
  have h_step_33902 : h₀ + 1 ≤ (c : ℝ) := by
    have h1 := Nat.le_ceil h₀
    have h2 : ⌈h₀⌉₊ + 45 ≤ c := by omega
    have h3 : ((⌈h₀⌉₊ : ℕ) : ℝ) + 45 ≤ (c : ℝ) := by exact_mod_cast h2
    linarith
  have h_step_32226 : max c₂ c₃ ≤ c := by omega
  have e1 := AuxNs404.eventually_filter_le_lem_87 hh₀ (show (0 : ℝ) < min (β₁ / 2) (1 / 50) by positivity)
  have e2 := AuxNs404.eventually_filter_le_lem_92 (d := d) (a' := a') (h₀ := h₀) (c := (c : ℝ)) h_step_45916 aux_sym_6653 h_step_10688
    (by linarith [abs_nonneg a']) hh₀
  have aux_sym_7858 := AuxNs404.aux_lem_22559 (A := A) (ε := ε) (δ := δ) (aux_sym_2428 := aux_sym_2428)
    (K := (1 + aux_sym_2428) * (h_step_51516 + d ^ 2)) (d := d) (c := (c : ℝ)) hε h_step_51878 hδ h_step_54585
  have aux_sym_755 := AuxNs404.eventually_filter_le_lem_12 (B := B) (c := c) (c' := c') (d := aux_sym_6630) (by omega) h_step_31408
  obtain ⟨x, ⟨⟨⟨⟨hsx, aux_sym_5024⟩, h_step_40890⟩, h_step_41736⟩, aux_sym_3024⟩, h_step_35057⟩ :=
    ((((aux_sym_398.and e1).and e2).and aux_sym_7858).and aux_sym_755).and
      (eventually_ge_atTop (max (max x₁ x₂) (Real.exp aux_sym_8380))) |>.exists
  obtain ⟨w, sc, h, h_step_3679, h_step_17829, hex, h_step_2274, h_step_23650, h_step_37174, h_step_10179, h_step_27836⟩ := hsx
  obtain ⟨hx1, h_step_8773, h_step_23038, h_step_30499, hK1, hKx⟩ := aux_sym_5024
  obtain ⟨h_step_1806, h_step_52823, h_step_52855, h_step_21592, hceil, h_step_28299⟩ := h_step_41736
  obtain ⟨aux_sym_1386, aux_sym_5010, h_step_38262, h_step_19873⟩ := aux_sym_3024
  have hx0 : 0 < x := by linarith
  have h_step_35455 : x₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h_step_35057
  have h_step_25975 : x₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h_step_35057
  have h_step_11790 : Real.exp aux_sym_8380 ≤ x := le_trans (le_max_right _ _) h_step_35057
  have h_step_44688 : 0 < Real.log x := Real.log_pos hx1
  set K : ℕ := ⌈x ^ h₀ * Real.log x⌉₊ with h_step_23840
  set η : ℝ := AuxNs404.aux_decl_945 h₀ x with h_step_55017
  have h_step_10336 : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hK0 : (K : ℝ) ≠ 0 := by positivity
  have h_step_27655 : (K : ℝ) * η = Real.log x := by
    rw [h_step_55017, AuxNs404.aux_decl_945, ← h_step_23840]
    field_simp
  have h_step_25833 : 0 < η := by
    have : (0 : ℝ) < K := by exact_mod_cast hK1
    rw [h_step_55017, AuxNs404.aux_decl_945, ← h_step_23840]
    positivity
  have h_step_39740 : η ≤ β₁ / 2 := h_step_30499.trans (min_le_left _ _)
  have h_step_5704 : η ≤ 1 / 50 := h_step_30499.trans (min_le_right _ _)
  obtain ⟨m, hm0, hm1, aux_sym_3668⟩ := AuxNs404.aux_ne_zero_lem_469 ⌈2 * x ^ (|a'| + 1)⌉₊
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : Fintype (GaloisField 2 m) := Fintype.ofFinite _
  have h_step_17849 : Fintype.card (GaloisField 2 m) = 2 ^ m := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 m hm0]
  set NF : ℝ := ((2 ^ m : ℕ) : ℝ) with h_step_43359
  have h_step_38105 : 2 * x ^ (|a'| + 1) ≤ NF := (Nat.le_ceil _).trans (by rw [h_step_43359]; exact_mod_cast hm1)
  have h_step_40177 : NF ≤ 4 * x ^ (|a'| + 1) + 4 := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ 2 * x ^ (|a'| + 1) by positivity)
    have h2 : NF ≤ 2 * (⌈2 * x ^ (|a'| + 1)⌉₊ : ℝ) + 2 := by
      rw [h_step_43359]
      exact_mod_cast aux_sym_3668
    linarith
  obtain ⟨h_step_388, aux_sym_3307, h_step_45713, h_step_14040, hsq⟩ := h_step_40890 NF h_step_38105 h_step_40177
  have aux_sym_8602 : 0 < h := by linarith
  let g : aux_sym_6503 := ⟨h, η, K, aux_sym_8602, h_step_25833, h_step_5704⟩
  set q : ℕ := ⌈Real.exp (x ^ 2)⌉₊ with h_step_4024
  haveI : NeZero q := ⟨(Nat.ceil_pos.mpr (Real.exp_pos _)).ne'⟩
  let h_step_19319 : ℕ → Prop := fun n => x ^ ε ≤ n ∧ (n : ℝ) ≤ x ^ (0.9 : ℝ)
  let nR : ℕ → ℕ := fun n => if h_step_19319 n then n else ⌈x ^ ε⌉₊
  have hnR : ∀ n, h_step_19319 (nR n) := by
    intro n
    by_cases hn : h_step_19319 n
    · simp only [nR, if_pos hn]
      exact hn
    · simp only [nR, if_neg hn]
      exact ⟨Nat.le_ceil _, hceil⟩
  have hC := fun n => hcol x h_step_35455 η h_step_8773 h_step_23038 (nR n) (hnR n).1 (hnR n).2
  choose aux_sym_2312 aux_sym_7990 aux_sym_3824 h_step_11730 hP using hC
  set Q : ℕ → ℕ := fun n => 2 ^ m / aux_sym_2312 n with h_step_49587
  have hy : ∀ n, Nonempty (Fin (aux_sym_2312 n) × Fin (Q n) ↪ GaloisField 2 m) := by
    intro n
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, h_step_17849]
    exact Nat.mul_div_le (2 ^ m) (aux_sym_2312 n)
  let aux_sym_7757 : ∀ n, Fin (aux_sym_2312 n) → ℤ → ℕ := fun n t k => if h_step_19319 n then aux_sym_3824 n t k else 0
  let h_step_4992 : ∀ n, Fin (aux_sym_7990 n) → Bool → ℤ → ℕ := fun n t b k => if h_step_19319 n then h_step_11730 n t b k else 0
  let D : AuxNs404.AuxNs6532 (GaloisField 2 m) :=
    ⟨aux_sym_2312, aux_sym_7990, Q, aux_sym_7757, h_step_4992, fun n => (hy n).some, fun n => (hy n).some.injective⟩
  set h_step_9047 : ℕ := AuxNs404.auxDef_3649 β₁ η with h_step_28667
  have h_step_10738 : ∀ n, h_step_19319 n → nR n = n := fun n hn => if_pos hn
  have aux_sym_9899 : (h_step_9047 : ℝ) * η < β₁ + η :=
    (AuxNs404.aux_ne_zero_lem_646 h_step_46795 h_step_25833 ((hP 0).2.2.2.1 ⟨0, (hP 0).1⟩)).2
  have h_step_41356 : (h_step_9047 : ℝ) * η + η ≤ β := by linarith
  have h_step_2978 : ∀ n t k, D.g n t k ≤ n := by
    intro n t k
    show (if h_step_19319 n then aux_sym_3824 n t k else 0) ≤ n
    split_ifs with hn
    · have := ((hP n).2.2.2.1 t).1 k
      rwa [h_step_10738 n hn] at this
    · exact Nat.zero_le _
  have h_step_46324 : ∀ n t b k, D.g' n t b k ≤ n := by
    intro n t b k
    show (if h_step_19319 n then h_step_11730 n t b k else 0) ≤ n
    split_ifs with hn
    · have := ((hP n).2.2.2.2.1 t b).1 k
      rwa [h_step_10738 n hn] at this
    · exact Nat.zero_le _
  have h_step_21157 : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < h_step_9047 := by
    intro n t k hk
    have hk' : aux_sym_3824 n t k ≠ 0 ∧ h_step_19319 n := by
      by_cases hn : h_step_19319 n
      · exact ⟨by simpa [D, aux_sym_7757, hn] using hk, hn⟩
      · exact absurd (by simp [D, aux_sym_7757, hn]) hk
    exact (AuxNs404.aux_ne_zero_lem_646 h_step_46795 h_step_25833 ((hP n).2.2.2.1 t)).1 k hk'.1
  have h_step_24261 : ∀ n t b k, D.g' n t b k ≠ 0 → 0 ≤ k ∧ k < h_step_9047 := by
    intro n t b k hk
    have hk' : h_step_11730 n t b k ≠ 0 ∧ h_step_19319 n := by
      by_cases hn : h_step_19319 n
      · exact ⟨by simpa [D, h_step_4992, hn] using hk, hn⟩
      · exact absurd (by simp [D, h_step_4992, hn]) hk
    exact (AuxNs404.aux_ne_zero_lem_646 h_step_46795 h_step_25833 ((hP n).2.2.2.2.1 t b)).1 k hk'.1
  have hxa : x ^ a' ≤ x ^ (|a'| + 1) :=
    Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith [le_abs_self a'])
  have h_step_9327 : ∀ n, 2 * aux_sym_2312 n ≤ 2 ^ m := by
    intro n
    have h1 := (hP n).2.2.1
    have h2 : (aux_sym_2312 n : ℝ) ≤ x ^ a' := by
      have : ((aux_sym_2312 n + aux_sym_7990 n : ℕ) : ℝ) = aux_sym_2312 n + aux_sym_7990 n := by push_cast; ring
      have h3 : (0 : ℝ) ≤ aux_sym_7990 n := Nat.cast_nonneg _
      linarith
    have h4 : ((2 * aux_sym_2312 n : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by
      have := h_step_38105
      rw [h_step_43359] at this
      push_cast at this ⊢
      linarith
    exact_mod_cast h4
  have h_step_11388 : β ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have h_step_6258 : AuxNs404.LogStruct10 D h_step_9047 K₀ η β :=
    ⟨h_step_25833, h_step_2978, h_step_46324, h_step_21157, h_step_24261, by linarith, h_step_11388, by linarith⟩
  let φ : (L ≃ₐ[ℚ] L) → ℕ → ℕ → ℕ → ℝ := fun τ b n j =>
    if h_step_19319 n then AuxNs404.cardOptionSumDef_2 (fun n => Fin (D.aux_sym_2312 n)) (AuxNs404.auxDef_1281 D h_step_9047) D.ρ τ b n j
    else 0
  have aux_sym_4786 : aux_sym_8380 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos aux_sym_8380) h_step_11790; rwa [Real.log_exp] at this
  refine ⟨Real.log x, aux_sym_4786, η, h_step_25833, by linarith, φ, ?_, ?_, ?_, ?_⟩
  · intro τ b n k
    show 0 ≤ (if h_step_19319 n then _ else 0) ∧ (if h_step_19319 n then _ else 0) ≤ (n : ℝ)
    split_ifs with hn
    · exact AuxNs404.aux_le_lem_1229 D h_step_9047 h_step_2978 τ b n k
    · exact ⟨le_rfl, Nat.cast_nonneg _⟩
  · intro τ b n k hk
    show (if h_step_19319 n then _ else 0) = 0
    split_ifs with hn
    · refine AuxNs404.aux_eq_zero_lem_1063 D h_step_9047 (fun n t k h => (h_step_21157 n t k h).1) τ b n k ?_
      have h1 : ((h_step_9047 : ℝ) + 1) * η < ((k : ℝ) + 1) * η := by linarith
      have h2 : (h_step_9047 : ℝ) < k := by
        have := lt_of_mul_lt_mul_right h1 h_step_25833.le
        linarith
      exact_mod_cast h2.le
    · rfl
  · intro τ b n hn1 hn2
    have hn : h_step_19319 n := by
      refine ⟨?_, ?_⟩
      · rwa [mul_comm, ← Real.rpow_def_of_pos hx0] at hn1
      · rw [show (9 : ℝ) / 10 * Real.log x = Real.log x * 0.9 by ring,
          ← Real.rpow_def_of_pos hx0] at hn2
        exact hn2
    have hsum : ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1), φ τ b n k =
        ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1),
          AuxNs404.cardOptionSumDef_2 (fun n => Fin (D.aux_sym_2312 n)) (AuxNs404.auxDef_1281 D h_step_9047) D.ρ τ b n k :=
      Finset.sum_congr rfl fun k _ => if_pos hn
    have aux_sym_5952 : h_step_9047 ≤ ⌊β / η⌋₊ + 1 := by
      have h1 : (h_step_9047 : ℝ) ≤ β / η := by
        rw [le_div_iff₀ h_step_25833]
        linarith
      have h2 := Nat.le_floor h1
      omega
    rw [hsum, AuxNs404.finset_card_mem_lem_5 D h_step_25833 n (fun t k h => h_step_21157 n t k h) (hP n).1 _ aux_sym_5952 τ b]
    have h_step_42243 : c₁ * n ≤ finsetSumDef_65 β₁ η (D.g n) := by
      have h1 := (hP n).2.2.2.2.2.1
      have h2 : D.g n = aux_sym_3824 n := by funext t k; exact if_pos hn
      rw [h2]
      rwa [h_step_10738 n hn] at h1
    have h_step_21179 : 2 ^ m ≤ 2 * (Q n * aux_sym_2312 n) := by
      have h1 : 2 ^ m < 2 ^ m / aux_sym_2312 n * aux_sym_2312 n + aux_sym_2312 n := Nat.lt_div_mul_add (by have := (hP n).1; omega)
      show 2 ^ m ≤ 2 * (2 ^ m / aux_sym_2312 n * aux_sym_2312 n)
      have h2 := h_step_9327 n
      generalize 2 ^ m / aux_sym_2312 n * aux_sym_2312 n = P at h1 ⊢
      omega
    have hF : (Fintype.card (GaloisField 2 m) : ℝ) = ((2 ^ m : ℕ) : ℝ) := by rw [h_step_17849]
    have hF0 : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
    have h_step_9937 : ((2 ^ m : ℕ) : ℝ) ≤ 2 * ((D.Q n * D.aux_sym_2312 n : ℕ) : ℝ) := by exact_mod_cast h_step_21179
    rw [hF]
    have h_step_6520 : (1 : ℝ) / 2 ≤ ((D.Q n * D.aux_sym_2312 n : ℕ) : ℝ) / ((2 ^ m : ℕ) : ℝ) := by
      rw [le_div_iff₀ hF0]
      linarith
    calc c₁ / 2 * (n : ℝ) = 1 / 2 * (c₁ * n) := by ring
      _ ≤ ((D.Q n * D.aux_sym_2312 n : ℕ) : ℝ) / ((2 ^ m : ℕ) : ℝ) * finsetSumDef_65 β₁ η (D.g n) :=
        mul_le_mul h_step_6520 h_step_42243 (by positivity) (by positivity)
  · intro ι _ aux_sym_5829 num start hnum h_step_3053 hdisj
    have h_step_8939 : ∀ i, h_step_19319 (num i) := fun i => by
      obtain ⟨h1, h2⟩ := hnum i
      refine ⟨?_, ?_⟩
      · rwa [mul_comm, ← Real.rpow_def_of_pos hx0] at h1
      · rw [show (9 : ℝ) / 10 * Real.log x = Real.log x * 0.9 by ring,
          ← Real.rpow_def_of_pos hx0] at h2
        exact h2
    have hcs : aux_decl_779 η φ aux_sym_5829 num start = aux_decl_779 η
        (AuxNs404.cardOptionSumDef_2 (fun n => Fin (D.aux_sym_2312 n)) (AuxNs404.auxDef_1281 D h_step_9047) D.ρ) aux_sym_5829 num start := by
      funext τ u
      unfold aux_decl_779
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      funext j
      exact if_pos (h_step_8939 i)
    rw [hcs]
    have hhx : h ≤ h * x := le_mul_of_one_le_right aux_sym_8602.le hx1.le
    have hs0 := h_step_10179 h le_rfl hhx
    have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
    have h_step_13241 : sc.T = x ^ (c : ℝ) := by rw [h_step_17829, Real.rpow_natCast]
    have hxc : x ≤ x ^ c := le_self_pow₀ hx1.le (by omega)
    have h_step_39531 : Real.log x ≤ x ^ c := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
    have hD : ((Fintype.card w.D : ℕ) : ℝ) = aux_sym_6630 := by
      rw [h_step_45805]
      exact congrArg (fun H : aux_sym_9833.Field.AuxStruct6 L => ((Fintype.card H.D : ℕ) : ℝ)) h_step_3679
    have h_step_22197 : sc.τ = (sc.T ^ (4 * c + 4))⁻¹ := by
      have : ((sc.T ^ c)⁻¹ / sc.T) ^ 4 = (sc.T ^ (4 * c + 4))⁻¹ := by
        rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul]
        ring_nf
      rw [h_step_2274, hex, this]
    have h_step_13443 : sc.τ ≤ (sc.T ^ (4 * c + 4))⁻¹ := le_of_eq h_step_22197
    have h_step_54438 : ∀ a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → NNReal, (∀ τ, AuxNs5949 sc.n (a τ)) →
        (∀ τ, g.AuxNs4445 (a τ)) → (∀ τ m μ, a τ m μ ≤ 1) → Nonempty (w.AuxNs3532 sc q a) := by
      intro a ha hon hle
      have h_step_2236 : (g.K : ℝ) ≤ sc.T := by
        show (K : ℝ) ≤ sc.T
        rw [h_step_13241]
        exact hKx.trans (Real.rpow_le_rpow_of_exponent_le hx1.le h_step_33902)
      have h_step_30528 : Real.exp (g.K * g.η) ≤ sc.T := by
        show Real.exp (K * η) ≤ sc.T
        rw [h_step_27655, Real.exp_log hx0, h_step_17829]
        exact hxc
      obtain ⟨hW, hG, h_step_37521⟩ := h_step_27836 g le_rfl hhx h_step_2236 h_step_30528
      have hq := (h_step_19873 sc.Y h hs0.log_fld_51 aux_sym_8602 h_step_37174)
      refine h_step_13601 w sc g (le_of_eq hex.symm) hW hG h_step_13443 h_step_37521 a q ha hon hle ?_ ?_ ?_
      · rw [hs0.n_eq, h_step_17829]
        exact_mod_cast hq.1
      · rw [hs0.n_eq, hD, h_step_22197, h_step_17829]
        exact_mod_cast hq.2
      · rw [hD, h_step_17829]
        exact_mod_cast h_step_38262
    have h_step_12498 : ((h_step_9047 : ℕ) : ℤ) = auxDef_7627 β₁ η := by
      rw [h_step_28667, AuxNs404.auxDef_3649]
      exact Int.toNat_of_nonneg (Int.ceil_nonneg (div_nonneg h_step_46795.le h_step_25833.le))
    have h_step_4009 : ∀ n : ℕ, x ^ ε ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) → ∀ h' : ℝ,
        GaloisNumberFieldLogStruct w c B x sc h' → ∀ τ : L ≃ₐ[ℚ] L, ∀ J : ∀ ν : Fin (D.aux_sym_2312 n) ⊕ Fin (D.aux_sym_7990 n),
          w.AuxNs3532 sc ((fun _ => q) ν)
            fun τ' => aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 (algHomDef_45 L (D.g n) (D.g' n) τ ν τ')) h' η,
        AuxNs1108 w J (x ^ a')
          (h' * (∑ ν : Fin (D.aux_sym_2312 n) ⊕ Fin (D.aux_sym_7990 n), ∑ τ' : L ≃ₐ[ℚ] L,
              aux_sym_2427.wt (aux_sym_2427.aux_decl_583 (algHomDef_45 L (D.g n) (D.g' n) τ ν τ')) η n 0 h_step_9047) *
              Real.log q +
            D.aux_sym_2312 n * h' * n ^ 2 * (aux_sym_2428 * Real.log n + δ / 2 * Real.log x))
          (x ^ (-(A + 2))) := by
      intro n hn1 hn2 h' hs' τ
      have hn : h_step_19319 n := ⟨hn1, hn2⟩
      have hgn : D.g n = aux_sym_3824 n := by funext t k; exact if_pos hn
      have h_step_22169 : D.g' n = h_step_11730 n := by funext t b k; exact if_pos hn
      rw [hgn, h_step_22169]
      intro J
      have h_step_15482 := (hP n).2.2.2.2.2.2 w h_step_3679 sc h'
        (AuxNs404.aux_lem_30695 L (le_of_max_le_left h_step_32226) hx1.le hs') τ q aux_sym_1386 aux_sym_5010 J
      rw [h_step_10738 n hn] at h_step_15482
      refine AuxNs404.of_alg_hom_nnreal_lem_25 L h_step_15482 le_rfl ?_ le_rfl
      rw [h_step_12498]
      have h_step_10660 : 0 ≤ h' := le_trans (pow_nonneg (by linarith [sc.aux_sym_5686]) _) hs'.fld_2143
      have h_step_14462 : (1 : ℝ) ≤ n := (Real.one_le_rpow hx1.le hε.le).trans hn1
      have h_step_31351 : 0 ≤ Real.log n := Real.log_nonneg h_step_14462
      gcongr
      exact le_max_left _ _
    have h_step_38944 : x ^ (-aux_sym_10696) ≤ η :=
      (Real.rpow_le_rpow_of_exponent_le hx1.le (by rw [h_step_13837]; linarith [abs_nonneg a'])).trans h_step_8773
    have h_step_41077 := h_step_11342 x h_step_25975 η h_step_38944 h_step_5704 K h_step_27655 w h_step_3679 sc h
      (AuxNs404.aux_lem_30695 L (le_of_max_le_right h_step_32226) hx1.le hs0) q aux_sym_1386 aux_sym_5010
    have aux_sym_10160 : w.aux_sym_9065 ^ 10 ≤ sc.T := hs0.aux_sym_5715.trans (by rw [h_step_17829]; exact h_step_39531)
    have h_step_13617 : w.aux_sym_9065 ≤ Real.log x := by
      rcases le_or_gt w.aux_sym_9065 1 with h1 | h1
      · linarith
      · exact (le_self_pow₀ h1.le (by norm_num : (10 : ℕ) ≠ 0)).trans hs0.aux_sym_5715
    have hΛ : sc.T ^ 40 ≤ sc.ω.Λ := by
      have h1 := hs0.fld_1990
      have h2 : sc.T ≤ h * sc.T := le_mul_of_one_le_left (by linarith) h_step_23650
      calc sc.T ^ 40 ≤ sc.T ^ c := pow_le_pow_right₀ aux_sym_9572 (by omega)
        _ ≤ (h * sc.T) ^ c := pow_le_pow_left₀ (by linarith) h2 c
        _ ≤ sc.ω.Λ := h1
    have h_step_33475 : Real.log x * sc.T ^ 3 / (h * x) +
        (1 + d * (Real.log x / β + 1) * aux_sym_2428) / Real.sqrt x ≤ x ^ ε := by
      have aux_sym_9278 : sc.T ^ 3 ≤ h := (pow_le_pow_right₀ aux_sym_9572 (by omega : 3 ≤ c)).trans hs0.fld_2143
      have h1 : Real.log x * sc.T ^ 3 / (h * x) ≤ Real.log x / x := by
        rw [div_le_div_iff₀ (mul_pos aux_sym_8602 hx0) hx0]
        have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left aux_sym_9278 h_step_44688.le) hx0.le
        calc Real.log x * sc.T ^ 3 * x ≤ Real.log x * h * x := h3
          _ = Real.log x * (h * x) := by ring
      have h2 : (1 : ℝ) ≤ x ^ ε := Real.one_le_rpow hx1.le hε.le
      linarith [hsq]
    exact AuxNs404.alg_hom_exp_le_of_sqrt_lem L w sc g q D hx1 rfl rfl h_step_27655 h_step_6258 aux_sym_8602 hε hδ h_step_10688 h_step_18652 h_step_10179 h_step_54438 h_step_4009
      (fun ν β' _ _ _ _ aux_sym_7739 h1 h2 h3 st nm ψ h4 h5 aux_sym_10106 h7 h_step_21241 D' J aux_sym_5952 => by
        refine (h_step_41077 ν β' aux_sym_7739 h1 h2 h3 st nm ψ h4 h5 aux_sym_10106 h7 h_step_21241 D' J aux_sym_5952).trans ?_
        have h_step_256 : 0 ≤ ∑ n, (nm n : ℝ) ^ 2 * Real.exp (-((st n : ℝ) * η)) :=
          Finset.sum_nonneg fun _ _ => by positivity
        have h_step_42554 := mul_le_mul_of_nonneg_right (le_max_left h_step_37097 0) h_step_256
        linarith)
      (fun n => ⟨(hP n).1, by rw [h_step_17849]; exact h_step_9327 n⟩)
      (fun n => by show 2 ^ m / aux_sym_2312 n = _; rw [h_step_17849])
      (fun n => (hP n).2.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)))
      h_step_2978 h_step_41356 h_step_45916 le_rfl h_step_388 (by rw [h_step_17849]; exact aux_sym_3307) (by rw [h_step_17849]; exact h_step_45713)
      (by rw [h_step_17849, h_step_13241]; exact h_step_14040)
      (by have h1 := (hP 0).2.2.1; have h0 : (1 : ℝ) ≤ aux_sym_2312 0 := (by exact_mod_cast (hP 0).1)
          push_cast at h1; linarith [(Nat.cast_nonneg (aux_sym_7990 0) : (0 : ℝ) ≤ _)])
      aux_sym_10160 h_step_13617 hΛ (by rw [h_step_13241]; exact h_step_1806)
      (fun n hn => h_step_52823.trans (by
        have := Real.log_le_log (Real.rpow_pos_of_pos hx0 ε) hn
        rwa [Real.log_rpow hx0] at this))
      (fun n hn => by
        have h1 : d * aux_sym_2428 * Real.log x ≤ δ / 2 * n :=
          h_step_52855.trans (mul_le_mul_of_nonneg_left hn (by positivity))
        calc d * aux_sym_2428 * Real.log x ^ 2 = (d * aux_sym_2428 * Real.log x) * Real.log x := by ring
          _ ≤ (δ / 2 * n) * Real.log x := mul_le_mul_of_nonneg_right h1 h_step_44688.le
          _ = δ / 2 * Real.log x * n := by ring)
      h_step_21592 h_step_33475 ι aux_sym_5829 num start h_step_8939 h_step_3053 hdisj

end aux_sym_10207
