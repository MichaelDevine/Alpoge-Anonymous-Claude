module

public import Proofs.Polynomial.PolyPrimeComputable4

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs5030

open Polynomial Finset

private theorem poly_eval_eq_zero_of_finset_lem (f : ℤ[X]) (hf : f ≠ 0) (s : Finset ℤ) (l J : ℕ)
    [DecidablePred fun m : ℤ => ∃ i < J, f.eval (m + ((i * l : ℕ) : ℤ)) = 0] :
    #{m ∈ s | ∃ i < J, f.eval (m + ((i * l : ℕ) : ℤ)) = 0} ≤ f.natDegree * J := by
  classical
  calc _ ≤ #((f.roots.toFinset ×ˢ range J).image
          (fun x : ℤ × ℕ => x.1 - ((x.2 * l : ℕ) : ℤ))) := by
        apply card_le_card
        intro m hm
        obtain ⟨-, i, hi, h0⟩ := mem_filter.mp hm
        rw [mem_image]
        refine ⟨(m + ((i * l : ℕ) : ℤ), i), ?_, by simp⟩
        rw [mem_product, Multiset.mem_toFinset, mem_roots hf, mem_range]
        exact ⟨by simpa using h0, hi⟩
    _ ≤ #(f.roots.toFinset ×ˢ range J) := card_image_le
    _ = #f.roots.toFinset * J := by rw [card_product, card_range]
    _ ≤ f.natDegree * J :=
        Nat.mul_le_mul_right _ ((Multiset.toFinset_card_le _).trans (card_roots' f))

private theorem aux_le_lem_6181 {s L J j l d b : ℕ}
    (aux_sym_5952 : J = 12 * (j + 1) * (b + 1)) (hL : 12 * (b + 1) * (j * l + d * J) ≤ L)
    (hs : J * s ≤ j * (L + J * l) + J * (d * J)) : 6 * (b + 1) * s ≤ L := by
  have h_step_35628 : 0 < J := by rw [aux_sym_5952]; positivity
  have h2 : J * (12 * (b + 1) * s) ≤ J * (2 * L) := by
    calc J * (12 * (b + 1) * s) = 12 * (b + 1) * (J * s) := by ring
      _ ≤ 12 * (b + 1) * (j * (L + J * l) + J * (d * J)) := Nat.mul_le_mul_left _ hs
      _ = 12 * (b + 1) * j * L + J * (12 * (b + 1) * (j * l + d * J)) := by ring
      _ ≤ 12 * (b + 1) * j * L + J * L := Nat.add_le_add_left (Nat.mul_le_mul_left _ hL) _
      _ ≤ J * (2 * L) := by
          have : 12 * (b + 1) * j * L ≤ J * L := by
            rw [aux_sym_5952]
            exact Nat.mul_le_mul_right _ (by nlinarith)
          linarith
  have h3 := Nat.le_of_mul_le_mul_left h2 h_step_35628
  linarith

private theorem aux_le_lem_9982 {m : ℤ} {N L aux_sym_2813 : ℕ} (h_step_3082 : aux_sym_2813 ≤ N) (h_step_48183 : L ≤ N)
    (hN : 1 ≤ N) (hm1 : (N : ℤ) - (aux_sym_2813 : ℤ) < m) (aux_sym_3668 : m ≤ (N : ℤ) + L) :
    (|(m : ℝ)| + 1) ^ 2 ≤ 9 * (N : ℝ) ^ 2 := by
  have h_step_11395 : (aux_sym_2813 : ℤ) ≤ N := by exact_mod_cast h_step_3082
  have h_step_11252 : (L : ℤ) ≤ N := by exact_mod_cast h_step_48183
  have hm0 : (0 : ℝ) ≤ m := by exact_mod_cast (by omega : (0 : ℤ) ≤ m)
  have hm : (m : ℝ) ≤ 2 * N := by exact_mod_cast (by omega : m ≤ 2 * (N : ℤ))
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [abs_of_nonneg hm0]
  nlinarith

private theorem aux_lem_3696 {L N z C a : ℕ} (hz : 0 < z) (hL : 1 ≤ L)
    (h_step_10567 : N ≤ L ^ (a + 1)) (h_step_23429 : 9 * C * z ^ (4 * a + 5) < N)
    (h : ((L : ℝ) / z) ^ (4 * a + 5) ≤ C * (9 * (N : ℝ) ^ 2)) : False := by
  have hzr : (0 : ℝ) < z := by exact_mod_cast hz
  have h1 : (L : ℝ) ^ (4 * a + 5) ≤ C * (9 * (N : ℝ) ^ 2) * (z : ℝ) ^ (4 * a + 5) := by
    have := mul_le_mul_of_nonneg_right h (pow_nonneg hzr.le (4 * a + 5))
    rwa [← mul_pow, div_mul_cancel₀ _ hzr.ne'] at this
  have h2 : L ^ (4 * a + 5) ≤ C * (9 * N ^ 2) * z ^ (4 * a + 5) := by exact_mod_cast h1
  have h3 : N ^ 4 ≤ L ^ (4 * a + 5) :=
    calc N ^ 4 ≤ (L ^ (a + 1)) ^ 4 := Nat.pow_le_pow_left h_step_10567 4
      _ = L ^ (4 * a + 4) := by rw [← pow_mul]; ring_nf
      _ ≤ L ^ (4 * a + 5) := Nat.pow_le_pow_right hL (by omega)
  have hN1 : 1 ≤ N := by omega
  have h4 : 9 * C * z ^ (4 * a + 5) * N ^ 2 < N * N ^ 2 :=
    Nat.mul_lt_mul_of_pos_right h_step_23429 (by positivity)
  have h5 : N * N ^ 2 ≤ N ^ 4 := by
    calc N * N ^ 2 = N ^ 3 := by ring
      _ ≤ N ^ 4 := Nat.pow_le_pow_right hN1 (by omega)
  have aux_sym_10106 : C * (9 * N ^ 2) * z ^ (4 * a + 5) = 9 * C * z ^ (4 * a + 5) * N ^ 2 := by ring
  omega

open scoped Classical in
theorem aux_lem_17041 : auxDef_371 := by
  intro h_step_27139 h_step_8966 h_step_46470 h_step_1583 K hK f hf H hH a b N L hN h_step_10567 h_step_48183
  obtain ⟨u, v, D, hD, h_step_19628, huv⟩ := h_step_27139 f hf H hH
  have aux_sym_706 : f ≠ 0 := by
    rintro rfl
    exact not_separable_zero (by simpa using hf)
  have hT : auxDef_6739 f.natDegree H a b ^ (a + 1) ≤ N :=
    le_trans (by unfold auxDef_2961; omega) hN
  have h_step_18732 : auxDef_1467 a b * auxDef_5464 H ≤ N :=
    le_trans (by unfold auxDef_2961; omega) hN
  have h_step_23429 : 9 * auxDef_7391 K f.natDegree H (auxDef_1467 a b) *
      auxDef_6334 f.natDegree H b ^ (4 * a + 5) < N :=
    lt_of_lt_of_le (by unfold auxDef_2961; omega) hN
  have h_step_43054 : auxDef_6739 f.natDegree H a b ≤ L :=
    (Nat.pow_le_pow_iff_left (by omega)).mp (hT.trans h_step_10567)
  have h_step_51729 : auxDef_6334 f.natDegree H b ≤ L := le_trans (by unfold auxDef_6739; omega) h_step_43054
  have aux_sym_9280 : 12 * (b + 1) * (auxDef_14256 a * auxDef_5464 H +
      f.natDegree * auxDef_1467 a b) ≤ L := le_trans (by unfold auxDef_6739; omega) h_step_43054
  have h_step_52808 : 18 * (f.natDegree + 1) * (b + 1) ≤ auxDef_6334 f.natDegree H b := by
    unfold auxDef_6334; omega
  have h_step_11302 : D.natAbs ≤ auxDef_6334 f.natDegree H b := by
    have h1 : ((D.natAbs : ℕ) : ℤ) ≤ auxDef_3375 f.natDegree H := by
      rw [Int.natCast_natAbs]; exact h_step_19628
    have h2 : D.natAbs ≤ auxDef_3375 f.natDegree H := by exact_mod_cast h1
    unfold auxDef_6334; omega
  have hj1 : auxDef_14256 a + 1 = 4 * a + 5 := by unfold auxDef_14256; ring
  set d := f.natDegree with hd
  set z := auxDef_6334 d H b with hz
  set l := auxDef_5464 H with hl
  set j := auxDef_14256 a with hj
  set J := auxDef_1467 a b with aux_sym_5952
  set C := auxDef_7391 K d H J with hC
  have h_step_17229 : 0 < l := by rw [hl]; unfold auxDef_5464; omega
  have h_step_54021 : J = 12 * (j + 1) * (b + 1) := by rw [aux_sym_5952, hj]; rfl
  have aux_sym_10234 : 1 ≤ z := le_trans (Nat.succ_le_of_lt (by positivity)) h_step_52808
  have hN1 : 1 ≤ N := by omega
  have hzpos : (0 : ℝ) < z := by exact_mod_cast aux_sym_10234
  set P : ℝ := (L : ℝ) / z with hP
  have hP1 : 1 ≤ P := by
    rw [hP, le_div_iff₀ hzpos, one_mul]
    exact_mod_cast h_step_51729
  set aux_sym_10729 := {m ∈ Ioc (N : ℤ) (N + L) | ∃ p : ℕ, p.Prime ∧ z < p ∧ p * z ≤ L ∧
      ¬ (p : ℤ) ∣ D ∧ (p : ℤ) ^ 2 ∣ f.eval m} with hB1
  set S := {m ∈ Ioc (N : ℤ) (N + L) | ∃ p : ℕ, p.Prime ∧ P < p ∧ (p : ℤ) ^ 2 ∣ f.eval m}
    with hS
  have hsplit : #{m ∈ Ioc (N : ℤ) (N + L) | ∃ p : ℕ, p.Prime ∧ z < p ∧
      (p : ℤ) ^ 2 ∣ f.eval m} ≤ #aux_sym_10729 + #S := by
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro m hm
    obtain ⟨hm, p, hp, h_step_2415, hdvd⟩ := mem_filter.mp hm
    rw [mem_union]
    by_cases hpz : p * z ≤ L
    · left
      refine mem_filter.mpr ⟨hm, p, hp, h_step_2415, hpz, fun hD' => ?_, hdvd⟩
      have h := Nat.le_of_dvd (Int.natAbs_pos.mpr hD) (Int.natCast_dvd.mp hD')
      omega
    · right
      refine mem_filter.mpr ⟨hm, p, hp, ?_, hdvd⟩
      rw [hP, div_lt_iff₀ hzpos]
      exact_mod_cast not_le.mp hpz
  have h_step_10139 : (#aux_sym_10729 : ℝ) ≤ L / (6 * ((b : ℝ) + 1)) := by
    refine (h_step_8966 f u v D huv N L z aux_sym_10234).trans ?_
    rw [div_le_div_iff₀ hzpos (by positivity)]
    have h_step_36220 : (18 * ((d : ℝ) + 1) * ((b : ℝ) + 1)) ≤ z := by exact_mod_cast h_step_52808
    have h_step_14704 : (0 : ℝ) ≤ L := by positivity
    have aux_sym_989 : (0 : ℝ) ≤ b := by positivity
    have aux_sym_6653 : (0 : ℝ) ≤ d := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h_step_36220 h_step_14704, mul_nonneg aux_sym_989 h_step_14704]
  have hE := h_step_46470 S N L l J j h_step_17229 (filter_subset _ _)
  have h_step_29637 : #{m ∈ Ioc ((N : ℤ) - ((J * l : ℕ) : ℤ)) ((N : ℤ) + (L : ℤ)) |
      j < #{i ∈ range J | m + ((i * l : ℕ) : ℤ) ∈ S}} ≤ d * J := by
    refine le_trans (card_le_card fun m hm => ?_) (poly_eval_eq_zero_of_finset_lem f aux_sym_706
      (Ioc ((N : ℤ) - ((J * l : ℕ) : ℤ)) ((N : ℤ) + (L : ℤ))) l J)
    obtain ⟨h_step_24723, h_step_13601⟩ := mem_filter.mp hm
    refine mem_filter.mpr ⟨h_step_24723, ?_⟩
    by_contra aux_sym_6647
    push Not at aux_sym_6647
    obtain ⟨hm1, aux_sym_3668⟩ := mem_Ioc.mp h_step_24723
    have hk := h_step_1583 K hK f hf H hH J m P hP1 aux_sym_6647
    have hsub : #{i ∈ range J | m + ((i * l : ℕ) : ℤ) ∈ S} ≤
        #{i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧
          (p : ℤ) ^ 2 ∣ f.eval (m + ((i * l : ℕ) : ℤ))} := by
      refine card_le_card fun i hi => ?_
      obtain ⟨hi, hiS⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hi, (mem_filter.mp hiS).2⟩
    have aux_sym_5406 : P ^ (4 * a + 5) ≤ P ^ #{i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧
        (p : ℤ) ^ 2 ∣ f.eval (m + ((i * l : ℕ) : ℤ))} :=
      pow_le_pow_right₀ hP1 (by omega)
    have hsq := aux_le_lem_9982 h_step_18732 h_step_48183 hN1 hm1 aux_sym_3668
    have aux_sym_9176 : (0 : ℝ) ≤ C := by positivity
    exact aux_lem_3696 (by omega) (by omega) h_step_10567 h_step_23429
      (aux_sym_5406.trans (hk.trans (mul_le_mul_of_nonneg_left hsq aux_sym_9176)))
  have h_step_49971 : (#S : ℝ) ≤ L / (6 * ((b : ℝ) + 1)) := by
    have h := aux_le_lem_6181 h_step_54021 aux_sym_9280
      (hE.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h_step_29637) _))
    rw [le_div_iff₀ (by positivity)]
    have h' : ((6 * (b + 1) * #S : ℕ) : ℝ) ≤ L := by exact_mod_cast h
    push_cast at h'
    linarith
  calc (#{m ∈ Ioc (N : ℤ) (N + L) | ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ f.eval m} : ℝ)
      ≤ #aux_sym_10729 + #S := by exact_mod_cast hsplit
    _ ≤ L / (6 * ((b : ℝ) + 1)) + L / (6 * ((b : ℝ) + 1)) := add_le_add h_step_10139 h_step_49971
    _ = L / (3 * ((b : ℝ) + 1)) := by field_simp; ring

end AuxNs3019.AuxNs5030
