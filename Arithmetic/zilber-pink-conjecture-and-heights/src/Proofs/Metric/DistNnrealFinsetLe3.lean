import Proofs.WittVector.WittNumberFieldMatrix3

open scoped NNReal
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_5167.E
open aux_sym_5167.E.AuxNs5582 (aux_sym_36 aux_sym_7722)

private theorem aux_le_lem_5644 {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (W : AuxNs5582.AuxNs1686 d n) :
    (20 : ℝ) ≤ W.t := by
  linarith [W.aux_sym_9862.fld_360.2.1, Nat.cast_nonneg (α := ℝ) n]

private theorem aux_le_lem_8465 {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (W : AuxNs5582.AuxNs1686 d n) {i : ℕ}
    (hi : i ≤ 500) : W.t ^ i ≤ W.J := by
  have hb := W.aux_sym_9862.fld_723
  exact (pow_le_pow_right₀ (by linarith [aux_le_lem_5644 W]) (by omega)).trans W.aux_sym_9862.fld_24

private theorem finset_card_le_lem_78 {n : ℕ} {t J : ℝ} (ht : 0 < t) (aux_sym_5952 : 0 < J)
    (htJ : t ^ 3 ≤ J) {𝔖 : Finset ℝ} (hc : 100 * (n : ℝ) * 𝔖.card ≤ t ^ 3)
    (B : ℝ → Fin n → Finset Nat.Primes)
    (hB : ∀ z ∈ 𝔖, ∀ j, ((B z j).card : ℝ) ≤ 2 * t⁻¹ ^ 3 * AuxNs5013.aux_sym_5528 J + 2 * J ^ 4) :
    ((𝔖.biUnion fun z => Finset.univ.biUnion (B z)).card : ℝ) ≤
      (AuxNs5013.aux_sym_5528 J : ℝ) / 50 + J ^ 5 := by
  set bound : ℝ := 2 * t⁻¹ ^ 3 * AuxNs5013.aux_sym_5528 J + 2 * J ^ 4 with hbound
  have hsum : (𝔖.biUnion fun z => Finset.univ.biUnion (B z)).card ≤
      ∑ z ∈ 𝔖, ∑ j : Fin n, (B z j).card :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun z _ => Finset.card_biUnion_le)
  have h_step_55155 : ((∑ z ∈ 𝔖, ∑ j : Fin n, (B z j).card : ℕ) : ℝ) ≤ 𝔖.card * n * bound := by
    push_cast
    calc ∑ z ∈ 𝔖, ∑ j : Fin n, ((B z j).card : ℝ) ≤ ∑ z ∈ 𝔖, ∑ _j : Fin n, bound :=
          Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun j _ => hB z hz j
      _ = 𝔖.card * n * bound := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have h_step_7440 : t ^ 3 * t⁻¹ ^ 3 = 1 := by field_simp
  have hinv : (n : ℝ) * 𝔖.card * t⁻¹ ^ 3 ≤ 1 / 100 := by
    calc (n : ℝ) * 𝔖.card * t⁻¹ ^ 3 ≤ (t ^ 3 / 100) * t⁻¹ ^ 3 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (t ^ 3 * t⁻¹ ^ 3) / 100 := by ring
      _ = 1 / 100 := by rw [h_step_7440]
  have hprimes := mul_le_mul_of_nonneg_right hinv (Nat.cast_nonneg (α := ℝ) (AuxNs5013.aux_sym_5528 J))
  have aux_sym_10873 : (n : ℝ) * 𝔖.card * (2 * J ^ 4) ≤ J / 100 * (2 * J ^ 4) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h_step_39318 : 0 ≤ J ^ 5 := by positivity
  calc ((𝔖.biUnion fun z => Finset.univ.biUnion (B z)).card : ℝ) ≤ 𝔖.card * n * bound :=
        le_trans (by exact_mod_cast hsum) h_step_55155
    _ = 2 * ((n : ℝ) * 𝔖.card * t⁻¹ ^ 3 * AuxNs5013.aux_sym_5528 J) + (n : ℝ) * 𝔖.card * (2 * J ^ 4) := by
        rw [hbound]; ring
    _ ≤ (AuxNs5013.aux_sym_5528 J : ℝ) / 50 + J ^ 5 := by linarith

private theorem aux_le_lem_9639 {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (W : AuxNs5582.AuxNs1686 d n) :
    0 ≤ W.auxDef_7543 ∧ W.auxDef_7543 ≤ ((aux_sym_7722 W.b W.t : ℕ) : ℝ) ^ 2 * W.J / W.t ^ 17 := by
  have hB := W.aux_sym_9862
  have hb := hB.fld_723
  have h_step_32704 := aux_le_lem_5644 W
  have aux_sym_9449 : 0 ≤ W.t := by linarith
  have aux_sym_799 : 1 ≤ W.t := by linarith
  have hc₀ : 0 ≤ W.c₀ := W.hA.nonneg
  have h_step_4123 : W.auxDef_7543 = 2 * W.t ^ 2 *
      (W.t ^ W.b * W.t ^ W.C + 2 * W.c₀ * (W.t ^ W.b * W.t ^ W.b * W.t ^ 10)) := by
    unfold AuxNs5582.AuxNs1686.auxDef_7543
    ring
  rw [h_step_4123]
  refine ⟨by positivity, ?_⟩
  have h_step_20984 : 4 * W.t ^ 19 ≤ W.t ^ W.b := by
    calc 4 * W.t ^ 19 ≤ W.t * W.t ^ 19 := by nlinarith [pow_nonneg aux_sym_9449 19]
      _ = W.t ^ 20 := by ring
      _ ≤ W.t ^ W.b := pow_le_pow_right₀ aux_sym_799 (by omega)
  have h_step_13813 : 8 * W.t ^ 31 ≤ W.J := by
    calc 8 * W.t ^ 31 ≤ W.t * W.t ^ 31 := by nlinarith [pow_nonneg aux_sym_9449 31]
      _ = W.t ^ 32 := by ring
      _ ≤ W.J := aux_le_lem_8465 W (by norm_num)
  exact AuxNs5582.AuxNs1686.aux_le_lem_2489 W.t (W.t ^ W.b) (W.t ^ W.C) W.J W.c₀ _ aux_sym_799 h_step_20984
    (pow_nonneg aux_sym_9449 _) hB.fld_1602 h_step_13813 hc₀ hB.fld_360.2.2 AuxNs5582.aux_le_lem_9632

theorem nnreal_eq_of_finset_card_lem (h_step_38639 : logFinsetCardDef_6) (h_step_26368 : AuxNs5582.distFinsetCardDef_3) (h_step_8670 : AuxNs5582.nnrealSumDef_17)
    (aux_sym_5944 : AuxNs5582.zmodDistNnrealDef_6) (hK : AuxNs5582.auxDef_5859)
    {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (W : AuxNs5582.AuxNs1686 d n) (𝔖 : Finset ℝ)
    (h𝔖 : ∀ z ∈ 𝔖, W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J) (hc : 100 * (n : ℝ) * 𝔖.card ≤ W.t ^ 3) :
    ∃ S : AuxNs1460 d n, aux_sym_25 S W.b W.J W.t ∧ S.sizes = 𝔖 ∧ S.c₀ = W.c₀ ∧ S.ζ = W.ζ ∧ S.ζ' = W.ζ' ∧
      S.W ⊆ primeFinsetDef_13 W.J ∧ S.κ' = AuxNs4096.finsetSumDef_40 (aux_sym_36 W.t) W.Λ ∧ S.lam = (aux_sym_7722 W.b W.t : ℝ≥0) := by
  have hB := W.aux_sym_9862
  have hb := hB.fld_723
  have h_step_32704 := aux_le_lem_5644 W
  have aux_sym_9449 : 0 ≤ W.t := by linarith
  have h_step_12154 : 0 < W.t := by linarith
  have h_step_15765 : 0 < W.J := by linarith [hB.aux_sym_1946]
  have hJ1 : 1 ≤ W.J := by linarith [hB.aux_sym_1946]
  have h_step_36289 : (361 : ℝ) ^ 2 ≤ W.J := by
    have h4 : (20 : ℝ) ^ 4 ≤ W.t ^ 4 := pow_le_pow_left₀ (by norm_num) h_step_32704 4
    have := aux_le_lem_8465 W (i := 4) (by norm_num)
    norm_num at h4 ⊢
    linarith
  have h_step_55650 : W.t ^ 2 ≤ 2 * W.J := by linarith [aux_le_lem_8465 W (i := 2) (by norm_num)]
  have h_step_25278 : W.t ^ 3 ≤ W.J := aux_le_lem_8465 W (by norm_num)
  have hlift : ∀ (z : ℝ) (j : Fin n), ∃ (y : A.M.F) (B : Finset Nat.Primes),
      W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J →
      A.AuxNs1526 y ∧ aux_sym_10033.AuxNs2652 y W.auxDef_10000 ∧
        d.D y ≤ (1 + W.aux_sym_7648) * ((j : ℕ) + 1) * AuxNs5582.aux_sym_10288 W.t W.Λ * z + W.auxDef_7543 ∧
        (B.card : ℝ) ≤ 2 * W.t⁻¹ ^ 3 * AuxNs5013.aux_sym_5528 W.J + 2 * W.J ^ 4 ∧
        ∀ P ∈ primeFinsetDef_13 W.J, P ∉ B → ∃ E,
          zmodDef_125 ((P : ℕ) ^ n) (fun _ : Unit => aux_sym_1256.aux_decl_140 z 0) E (W.J⁻¹ ^ 4) ∧
            dist (A.auxDef_6224 P y) (W.ζ P E (Pi.single ((), j) 1)) ≤ W.auxDef_4589 := by
    intro z j
    by_cases hz : W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J
    · obtain ⟨y, B, h⟩ := h_step_26368 W j z hz.1 hz.2
      exact ⟨y, B, fun _ => h⟩
    · obtain ⟨y, B, -⟩ := h_step_26368 W j (W.t ^ 2) le_rfl h_step_55650
      exact ⟨y, B, fun h => absurd h hz⟩
  choose y B h_step_17361 using hlift
  set aux_sym_8494 : Finset Nat.Primes := 𝔖.biUnion fun z => Finset.univ.biUnion fun j : Fin n => B z j
  have h_step_21078 : (aux_sym_8494.card : ℝ) ≤ (AuxNs5013.aux_sym_5528 W.J : ℝ) / 50 + W.J ^ 5 :=
    finset_card_le_lem_78 h_step_12154 h_step_15765 h_step_25278 hc B fun z hz j => by
      obtain ⟨-, -, -, hcard, -⟩ := h_step_17361 z j (h𝔖 z hz)
      exact hcard
  obtain ⟨hcard, h_step_3053⟩ := h_step_38639 W.J h_step_36289 aux_sym_8494 h_step_21078
  have hsub : primeFinsetDef_13 W.J \ aux_sym_8494 ⊆ primeFinsetDef_13 W.J := Finset.sdiff_subset
  have hKW := hK W
  refine ⟨{
    c₀ := W.c₀
    hA := W.hA
    W := primeFinsetDef_13 W.J \ aux_sym_8494
    pmin := ⌈W.J ^ 10⌉₊
    aux_sym_8911 := 11 * W.t
    hP := fun P hP => by
      obtain ⟨-, -, hceil, aux_sym_5417⟩ := h_step_3053 P (hsub hP)
      exact ⟨hceil, aux_sym_5417.trans (by linarith [hB.aux_sym_1586])⟩
    lam := (aux_sym_7722 W.b W.t : ℝ≥0)
    κ := AuxNs5582.aux_sym_10288 W.t W.Λ
    κ₁ := AuxNs5582.aux_sym_4666 W.t W.Λ
    κ' := AuxNs4096.finsetSumDef_40 (aux_sym_36 W.t) W.Λ
    fld_2906 := le_trans (by positivity) hKW.1
    aux_sym_4936 := W.auxDef_10428
    ζ := W.ζ
    ζ' := W.ζ'
    aux_sym_9699 := fun P hP => (aux_sym_5944 W P (hsub hP)).1
    unit := fun P hP => by
      obtain ⟨-, -, -, hunit⟩ := aux_sym_5944 W P (hsub hP)
      exact hunit
    exact := fun P hP => (aux_sym_5944 W P (hsub hP)).2.1
    aux_sym_3679 := fun P hP => by
      obtain ⟨-, -, h_step_42453, -⟩ := aux_sym_5944 W P (hsub hP)
      exact h_step_42453
    fld_1686 := W.cardDef_123
    aux_sym_3044 := fun P hP => (h_step_8670 W).1 P (hsub hP)
    sizes := 𝔖
    fld_812 := fun z hz => le_trans (pow_nonneg aux_sym_9449 2) (h𝔖 z hz).1
    aux_sym_4694 := W.auxDef_10000
    hL := W.aux_sym_7648
    aux_sym_10696 := W.auxDef_7543
    eL := W.auxDef_4589
    fld_15 := W.J⁻¹ ^ 4
    lift := y
    fld_804 := by
      intro z hz j
      obtain ⟨hfin, aux_sym_9320, aux_sym_8921, -, h_step_42453⟩ := h_step_17361 z j (h𝔖 z hz)
      refine ⟨hfin, aux_sym_9320, aux_sym_8921,
        fun P hP => h_step_42453 P (hsub hP) fun h_step_55255 => (Finset.mem_sdiff.1 hP).2 ?_⟩
      exact Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, h_step_55255⟩⟩
    aux_sym_4644 := ⌊W.J ^ (1 / 4 : ℝ)⌋₊
    aux_sym_9049 := W.J ^ 3
    η := W.J⁻¹ ^ 2
    one_le := Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow hJ1 (by norm_num))
    fld_2681 := pow_pos (inv_pos.2 h_step_15765) 2 }, ?_, rfl, rfl, rfl, rfl, hsub, rfl, rfl⟩
  refine
    { card := hcard
      aux_sym_3054 := fun P hP => by
        obtain ⟨hlo, hhi, -, -⟩ := h_step_3053 P (hsub hP)
        exact ⟨hlo, hhi⟩
      pmin := Nat.le_ceil _
      aux_sym_8911 := rfl
      c₀ := hB.fld_360.2.2
      lam := NNReal.coe_natCast _
      aux_sym_10288 := ?_
      aux_sym_4936 := ?_
      fld_1686 := ?_
      aux_sym_4694 := Nat.floor_le (pow_nonneg aux_sym_9449 _)
      hL := rfl
      aux_sym_10696 := ?_
      eL := ?_
      fld_15 := ⟨by positivity, le_rfl⟩
      sizes := h𝔖
      aux_sym_4644 := rfl
      aux_sym_9049 := rfl
      η := rfl }
  all_goals simp only [NNReal.coe_natCast]
  · exact hKW
  · unfold AuxNs5582.AuxNs1686.auxDef_10428 aux_sym_36
    refine ⟨by positivity, le_of_eq ?_⟩
    ring
  · exact (h_step_8670 W).2
  · exact aux_le_lem_9639 W
  · unfold AuxNs5582.AuxNs1686.auxDef_4589
    have h_step_53896 : 5 ≤ W.b := by omega
    refine AuxNs5582.AuxNs1686.aux_le_lem_8884 W.t _ (W.b - 5) h_step_32704 (by omega) ?_
    rw [← pow_add, Nat.sub_add_cancel h_step_53896]
    exact AuxNs5582.aux_le_lem_9632

end aux_sym_5167.aux_sym_10058
