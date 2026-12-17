import Proofs.Topology.ZmodFilterDistDefs2
import Proofs.Finset.FinsetCardSum55

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs5582.AuxNs1686
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs1028.AuxNs5013 aux_sym_10020

theorem aux_le_lem_2489 (t X Y J c L : ℝ) (t1 : 1 ≤ t) (hX : 4 * t ^ 19 ≤ X) (h_step_33655 : 0 ≤ Y) (hY : Y ≤ J)
    (aux_sym_5952 : 8 * t ^ 31 ≤ J) (hc0 : 0 ≤ c) (hc : c ≤ t ^ 2) (hL : X ≤ L) :
    2 * t ^ 2 * (X * Y + 2 * c * (X * X * t ^ 10)) ≤ L ^ 2 * J / t ^ 17 := by
  have aux_sym_5862 : 0 < t := by linarith
  have h_step_11612 : 0 < t ^ 17 := pow_pos aux_sym_5862 17
  have aux_sym_2679 : 0 ≤ X := le_trans (by positivity) hX
  have aux_sym_9461 : 0 ≤ J := le_trans (by positivity) aux_sym_5952
  rw [le_div_iff₀ h_step_11612]
  have a1 : 2 * t ^ 19 * X * Y ≤ X * X * J / 2 := by
    have h1 : 2 * t ^ 19 * Y ≤ X / 2 * J := mul_le_mul (by linarith) hY h_step_33655 (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left h1 aux_sym_2679]
  have a2 : 4 * c * t ^ 29 * X * X ≤ X * X * J / 2 := by
    have h2 : 4 * c * t ^ 29 ≤ J / 2 := by
      have : c * t ^ 29 ≤ t ^ 2 * t ^ 29 := mul_le_mul_of_nonneg_right hc (by positivity)
      have e : t ^ 2 * t ^ 29 = t ^ 31 := by ring
      linarith
    nlinarith [mul_le_mul_of_nonneg_right h2 (mul_nonneg aux_sym_2679 aux_sym_2679)]
  have a3 : X * X ≤ L ^ 2 := by rw [sq]; exact mul_le_mul hL hL aux_sym_2679 (aux_sym_2679.trans hL)
  calc 2 * t ^ 2 * (X * Y + 2 * c * (X * X * t ^ 10)) * t ^ 17
        = 2 * t ^ 19 * X * Y + 4 * c * t ^ 29 * X * X := by ring
    _ ≤ X * X * J := by linarith
    _ ≤ L ^ 2 * J := mul_le_mul_of_nonneg_right a3 aux_sym_9461

theorem aux_le_lem_8884 (t L : ℝ) (k : ℕ) (h_step_24029 : 20 ≤ t) (hk : 15 ≤ k) (hL : t ^ k * t ^ 5 ≤ L) :
    2 * t ^ 2 * (3 + 2 * t ^ k) ≤ L * (4 / t ^ 3 + 1 / t ^ 5) := by
  have aux_sym_5862 : 0 < t := by linarith
  have q : 0 ≤ 4 / t ^ 3 + 1 / t ^ 5 := by positivity
  have e : t ^ k * t ^ 5 * (4 / t ^ 3 + 1 / t ^ 5) = 4 * t ^ 2 * t ^ k + t ^ k := by
    field_simp
  have aux_sym_4982 : 6 * t ^ 2 ≤ t ^ k := by
    have h3 : t ^ 3 ≤ t ^ k := pow_le_pow_right₀ (by linarith) (by omega)
    have aux_sym_7858 : t ^ 3 = t * t ^ 2 := by ring
    nlinarith [mul_le_mul_of_nonneg_right h_step_24029 (sq_nonneg t)]
  calc 2 * t ^ 2 * (3 + 2 * t ^ k) ≤ t ^ k * t ^ 5 * (4 / t ^ 3 + 1 / t ^ 5) := by rw [e]; nlinarith
    _ ≤ L * (4 / t ^ 3 + 1 / t ^ 5) := mul_le_mul_of_nonneg_right hL q

theorem aux_lem_8001 : auxDef_11232 := by
  intro h_step_38639 h_step_26368 h_step_8670 aux_sym_5944 hK A d n W 𝔖 h𝔖 hc
  have hB := W.aux_sym_9862
  have h_step_24029 : (20 : ℝ) ≤ W.t := by
    have h := hB.fld_2889.2.1
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    show (20 : ℝ) ≤ W.t
    linarith
  have t0 : 0 ≤ W.t := by linarith
  have t1 : 1 ≤ W.t := by linarith
  have tpos : 0 < W.t := by linarith
  have tb : W.t ^ (10 * (W.b + 30)) ≤ W.J := hB.fld_2533
  have aux_sym_8307 : ∀ i : ℕ, i ≤ 500 → W.t ^ i ≤ W.J := fun i hi =>
    (pow_le_pow_right₀ t1 (by have := hB.fld_1177; omega)).trans tb
  have h_step_32249 : 0 < W.J := by have := hB.fld_979; linarith
  have hJ1 : 1 ≤ W.J := by have := hB.fld_979; linarith
  have h_step_39935 : (361 : ℝ) ^ 2 ≤ W.J := by
    have h4 : (20 : ℝ) ^ 4 ≤ W.t ^ 4 := pow_le_pow_left₀ (by norm_num) h_step_24029 4
    have := aux_sym_8307 4 (by norm_num)
    norm_num at h4 ⊢
    linarith
  have h_step_13473 : W.t ^ 2 ≤ 2 * W.J := by have := aux_sym_8307 2 (by norm_num); linarith
  have h_step_17914 : W.t ^ 3 ≤ W.J := aux_sym_8307 3 (by norm_num)
  have F : ∀ (z : ℝ) (j : Fin n), ∃ (y : A.M.F) (B : Finset Nat.Primes), W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J →
      (A.AuxNs1526 y ∧ aux_sym_10033.AuxNs2652 y W.auxDef_10000 ∧ d.D y ≤ (1 + W.aux_sym_7648) * ((j : ℕ) + 1) * aux_sym_10288 W.t W.Λ * z + W.auxDef_7543 ∧
      (B.card : ℝ) ≤ 2 * W.t⁻¹ ^ 3 * aux_sym_5528 W.J + 2 * W.J ^ 4 ∧
      ∀ P ∈ aux_sym_4781.primeFinsetDef_10 W.J, P ∉ B → ∃ E, aux_sym_4781.AuxNs2068 ((P : ℕ) ^ n) (fun _ : Unit => aux_sym_1256.aux_decl_140 z 0) E (W.J⁻¹ ^ 4) ∧
        dist (A.auxDef_6224 P y) (W.ζ P E (Pi.single ((), j) 1)) ≤ W.auxDef_4589) := by
    intro z j
    by_cases hz : W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J
    · obtain ⟨y, B, h⟩ := h_step_26368 W j z hz.1 hz.2
      exact ⟨y, B, fun _ => h⟩
    · obtain ⟨y, B, -⟩ := h_step_26368 W j (W.t ^ 2) le_rfl h_step_13473
      exact ⟨y, B, fun h => absurd h hz⟩
  choose y B h_step_17361 using F
  set Ball : Finset Nat.Primes := 𝔖.biUnion fun z => Finset.univ.biUnion fun j : Fin n => B z j with h_step_5568
  have h_step_20650 : (Ball.card : ℝ) ≤ (aux_sym_5528 W.J : ℝ) / 50 + W.J ^ 5 := by
    set X : ℝ := 2 * W.t⁻¹ ^ 3 * aux_sym_5528 W.J + 2 * W.J ^ 4 with hX
    have h1 : Ball.card ≤ ∑ z ∈ 𝔖, ∑ j : Fin n, (B z j).card :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun z _ => Finset.card_biUnion_le)
    have h2 : (((∑ z ∈ 𝔖, ∑ j : Fin n, (B z j).card : ℕ)) : ℝ) ≤ ∑ z ∈ 𝔖, ∑ _j : Fin n, X := by
      push_cast
      exact Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun j _ => (h_step_17361 z j (h𝔖 z hz)).2.2.2.1
    have h3 : (∑ z ∈ 𝔖, ∑ _j : Fin n, X) = (𝔖.card : ℝ) * n * X := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have aux_sym_393 : W.t ^ 3 * W.t⁻¹ ^ 3 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ tpos.ne', one_pow]
    have h_step_5518 : 0 ≤ W.t⁻¹ ^ 3 := pow_nonneg (inv_nonneg.2 t0) 3
    have e1 : (n : ℝ) * 𝔖.card * W.t⁻¹ ^ 3 ≤ 1 / 100 := by
      calc (n : ℝ) * 𝔖.card * W.t⁻¹ ^ 3 ≤ (W.t ^ 3 / 100) * W.t⁻¹ ^ 3 :=
            mul_le_mul_of_nonneg_right (by linarith) h_step_5518
        _ = (W.t ^ 3 * W.t⁻¹ ^ 3) / 100 := by ring
        _ = 1 / 100 := by rw [aux_sym_393]
    have h_step_24254 : (n : ℝ) * 𝔖.card ≤ W.J / 100 := by linarith
    have e2 : (n : ℝ) * 𝔖.card * (2 * W.J ^ 4) ≤ W.J / 100 * (2 * W.J ^ 4) :=
      mul_le_mul_of_nonneg_right h_step_24254 (by positivity)
    have hP0 : (0 : ℝ) ≤ aux_sym_5528 W.J := Nat.cast_nonneg _
    have aux_sym_7858 := mul_le_mul_of_nonneg_right e1 hP0
    have aux_sym_3765 : 0 ≤ W.J ^ 5 := by positivity
    calc (Ball.card : ℝ) ≤ (𝔖.card : ℝ) * n * X := by
          rw [← h3]; exact le_trans (by exact_mod_cast h1) h2
      _ = 2 * ((n : ℝ) * 𝔖.card * W.t⁻¹ ^ 3 * aux_sym_5528 W.J) + (n : ℝ) * 𝔖.card * (2 * W.J ^ 4) := by
          rw [hX]; ring
      _ ≤ (aux_sym_5528 W.J : ℝ) / 50 + W.J ^ 5 := by nlinarith
  obtain ⟨hcard, h_step_3053⟩ := h_step_38639 W.J h_step_39935 Ball h_step_20650
  have hsub : ∀ P ∈ aux_sym_4781.primeFinsetDef_10 W.J \ Ball, P ∈ aux_sym_4781.primeFinsetDef_10 W.J := fun P hP => (Finset.mem_sdiff.1 hP).1
  have hl : ((aux_sym_7722 W.b W.t : ℝ≥0) : ℝ) = ((aux_sym_7722 W.b W.t : ℕ) : ℝ) := NNReal.coe_natCast _
  have aux_sym_6910 : W.t ^ W.b ≤ ((aux_sym_7722 W.b W.t : ℕ) : ℝ) := Nat.le_ceil _
  have hKW := hK W
  have c0 : 0 ≤ W.c₀ := W.hA.nonneg
  refine ⟨{
    aux_sym_9884 := W.c₀
    aux_sym_9712 := W.hA
    aux_sym_5528 := aux_sym_4781.primeFinsetDef_10 W.J \ Ball
    fld_1468 := ⌈W.J ^ 10⌉₊
    fld_2324 := 11 * W.t
    log_fld_30 := fun P hP => ⟨(h_step_3053 P (hsub P hP)).2.2.1, (h_step_3053 P (hsub P hP)).2.2.2.trans (by linarith [hB.aux_sym_1586])⟩
    lam := (aux_sym_7722 W.b W.t : ℝ≥0)
    κ := aux_sym_10288 W.t W.Λ
    κ₁ := aux_sym_4666 W.t W.Λ
    κ' := AuxNs4096.finsetSumDef_40 (aux_sym_36 W.t) W.Λ
    fld_2906 := le_trans (by positivity) hKW.1
    aux_sym_2535 := W.auxDef_10428
    aux_sym_5969 := W.ζ
    fld_1627 := W.ζ'
    fld_76 := fun P hP => (aux_sym_5944 W P (hsub P hP)).1
    fld_2802 := by
      intro P hP
      exact (aux_sym_5944 W P (hsub P hP)).2.2.2
    isExact := fun P hP => (aux_sym_5944 W P (hsub P hP)).2.1
    fld_2160 := by
      intro P hP
      exact (aux_sym_5944 W P (hsub P hP)).2.2.1
    aux_sym_3088 := W.cardDef_123
    aux_sym_3671 := by
      intro P hP
      exact (h_step_8670 W).1 P (hsub P hP)
    sizes := 𝔖
    fld_812 := fun z hz => le_trans (pow_nonneg t0 2) (h𝔖 z hz).1
    aux_sym_9537 := W.auxDef_10000
    aux_sym_4213 := W.aux_sym_7648
    aux_sym_2456 := W.auxDef_7543
    aux_sym_3221 := W.auxDef_4589
    fld_2872 := W.J⁻¹ ^ 4
    lift := y
    lift_spec := by
      intro z hz j
      obtain ⟨h1, h2, h3, -, h5⟩ := h_step_17361 z j (h𝔖 z hz)
      refine ⟨h1, h2, h3, fun P hP => h5 P (hsub P hP) fun h_step_55255 => (Finset.mem_sdiff.1 hP).2 ?_⟩
      exact Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, h_step_55255⟩⟩
    aux_sym_1745 := ⌊W.J ^ (1 / 4 : ℝ)⌋₊
    aux_sym_8016 := W.J ^ 3
    η := W.J⁻¹ ^ 2
    fld_1139 := Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow hJ1 (by norm_num))
    fld_2681 := pow_pos (inv_pos.2 h_step_32249) 2 }, ?_, rfl, rfl, rfl, rfl⟩
  refine
    { card_fld_5 := hcard
      fld_348 := fun P hP => ⟨(h_step_3053 P (hsub P hP)).1, (h_step_3053 P (hsub P hP)).2.1⟩
      fld_1468 := Nat.le_ceil _
      fld_2324 := rfl
      aux_sym_9884 := hB.fld_2889.2.2
      lam := ?_
      aux_sym_406 := ?_
      aux_sym_2535 := ?_
      aux_sym_3088 := ?_
      aux_sym_9537 := Nat.floor_le (pow_nonneg t0 _)
      aux_sym_4213 := rfl
      aux_sym_2456 := ?_
      aux_sym_3221 := ?_
      fld_2872 := ⟨by positivity, le_rfl⟩
      sizes := h𝔖
      aux_sym_1745 := rfl
      aux_sym_8016 := rfl
      η := rfl }
  · show ((aux_sym_7722 W.b W.t : ℝ≥0) : ℝ) = ((⌈W.t ^ W.b⌉₊ : ℕ) : ℝ)
    rw [hl]
  · show ((aux_sym_7722 W.b W.t : ℝ≥0) : ℝ) ^ 2 / 3 ≤ aux_sym_10288 W.t W.Λ ∧ aux_sym_10288 W.t W.Λ ≤ AuxNs4096.finsetSumDef_40 (aux_sym_36 W.t) W.Λ ∧
      AuxNs4096.finsetSumDef_40 (aux_sym_36 W.t) W.Λ ≤ (1 + 3 / W.t ^ 2) * aux_sym_10288 W.t W.Λ ∧
      AuxNs4096.finsetSumDef_40 (aux_sym_36 W.t) W.Λ ≤ 2 / 5 * ((aux_sym_7722 W.b W.t : ℝ≥0) : ℝ) ^ 2
    rw [hl]
    exact hKW
  · show 0 ≤ W.auxDef_10428 ∧ W.auxDef_10428 ≤ √(2 * n) * ((aux_sym_7722 W.b W.t : ℝ≥0) : ℝ) / W.t ^ 2
    rw [hl]
    unfold AuxNs1686.auxDef_10428 aux_sym_36
    refine ⟨by positivity, le_of_eq ?_⟩
    show √(2 * n) * W.t⁻¹ ^ 2 * ((aux_sym_7722 W.b W.t : ℕ) : ℝ) =
      √(2 * n) * ((aux_sym_7722 W.b W.t : ℕ) : ℝ) / W.t ^ 2
    ring
  · intro k s hk hs0 hs
    show 0 ≤ W.cardDef_123 k s ∧ W.cardDef_123 k s ≤ n * ((aux_sym_7722 W.b W.t : ℝ≥0) : ℝ) ^ 2 / (2 * W.t ^ 2)
    rw [hl]
    exact (h_step_8670 W).2 k s hk hs0 hs
  · show 0 ≤ W.auxDef_7543 ∧ W.auxDef_7543 ≤ ((aux_sym_7722 W.b W.t : ℝ≥0) : ℝ) ^ 2 * W.J / W.t ^ 17
    rw [hl]
    have eA : W.auxDef_7543 = 2 * W.t ^ 2 * (W.t ^ W.b * W.t ^ W.C + 2 * W.c₀ * (W.t ^ W.b * W.t ^ W.b * W.t ^ 10)) := by
      unfold AuxNs1686.auxDef_7543
      ring
    rw [eA]
    refine ⟨by positivity, ?_⟩
    have hX : 4 * W.t ^ 19 ≤ W.t ^ W.b := by
      have h_step_41701 : W.t ^ 20 ≤ W.t ^ W.b := pow_le_pow_right₀ t1 (by have := hB.fld_1177; omega)
      have h_step_9170 := pow_nonneg t0 19
      calc 4 * W.t ^ 19 ≤ 20 * W.t ^ 19 := by linarith
        _ ≤ W.t * W.t ^ 19 := mul_le_mul_of_nonneg_right h_step_24029 h_step_9170
        _ = W.t ^ 20 := by ring
        _ ≤ W.t ^ W.b := h_step_41701
    have h_step_666 : 8 * W.t ^ 31 ≤ W.J := by
      have h32 := aux_sym_8307 32 (by norm_num)
      have h31 := pow_nonneg t0 31
      calc 8 * W.t ^ 31 ≤ 20 * W.t ^ 31 := by linarith
        _ ≤ W.t * W.t ^ 31 := mul_le_mul_of_nonneg_right h_step_24029 h31
        _ = W.t ^ 32 := by ring
        _ ≤ W.J := h32
    exact aux_le_lem_2489 W.t (W.t ^ W.b) (W.t ^ W.C) W.J W.c₀ _ t1 hX (pow_nonneg t0 _) hB.fld_2932 h_step_666 c0 hB.fld_2889.2.2 aux_sym_6910
  · show W.auxDef_4589 ≤ ((aux_sym_7722 W.b W.t : ℝ≥0) : ℝ) * (4 / W.t ^ 3 + 1 / W.t ^ 5)
    rw [hl]
    unfold AuxNs1686.auxDef_4589
    have h_step_53896 : 5 ≤ W.b := by have := hB.fld_1177; omega
    refine aux_le_lem_8884 W.t _ (W.b - 5) h_step_24029 (by have := hB.fld_1177; omega) ?_
    rw [← pow_add, Nat.sub_add_cancel h_step_53896]
    exact aux_sym_6910

end aux_sym_5167.E.AuxNs5582.AuxNs1686
