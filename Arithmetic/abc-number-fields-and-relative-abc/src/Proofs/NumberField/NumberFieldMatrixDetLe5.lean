import Proofs.General.AuxLemmas1399

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open NumberField aux_sym_349

private theorem finset_card_le_lem_53 (r : ℕ) : ∀ j : ℕ,
    (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j).card ≤ (r + 1) ^ j
  | 0 => by
    calc _ ≤ ({∅} : Finset (Finset (Fin r))).card := by
          apply Finset.card_le_card
          intro I hI
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, nonpos_iff_eq_zero,
            Finset.card_eq_zero] at hI
          simp [hI]
      _ = (r + 1) ^ 0 := by simp
  | j + 1 => by
    have hsub : (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j + 1) ⊆
        (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j) ∪
          Finset.powersetCard (j + 1) Finset.univ := by
      intro I hI
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI
      rcases Nat.lt_or_ge I.card (j + 1) with h | h
      · apply Finset.mem_union_left
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · apply Finset.mem_union_right
        exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by omega⟩
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ (r + 1) ^ j + r ^ (j + 1) := by
          gcongr
          · exact finset_card_le_lem_53 r j
          · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
            exact Nat.choose_le_pow _ _
      _ ≤ (r + 1) ^ (j + 1) := by
          calc (r + 1) ^ j + r ^ (j + 1) = (r + 1) ^ j + r * r ^ j := by ring
            _ ≤ (r + 1) ^ j + r * (r + 1) ^ j := by gcongr; omega
            _ = (r + 1) ^ (j + 1) := by ring

private theorem card_le_lem_143 (m r : ℕ) : Fintype.card (finsetCardDef_41 m r) ≤ (r + 1) ^ m := by
  calc Fintype.card (finsetCardDef_41 m r)
        ≤ (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ m).card := by
        rw [Fintype.card_subtype]
        apply Finset.card_le_card
        intro I
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
    _ ≤ _ := finset_card_le_lem_53 r m

private theorem sum_eq_lem_13 {ι M : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
    (f : ι → ℕ) (i : ι) (k : ℕ) (φ : ℕ → ι → M) :
    ∑ x, φ (Function.update f i k x) x + φ (f i) i = ∑ x, φ (f x) x + φ k i := by
  have h : ∑ x ∈ Finset.univ.erase i, φ (Function.update f i k x) x =
      ∑ x ∈ Finset.univ.erase i, φ (f x) x :=
    Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), h, Function.update_self]
  abel

private theorem sum_le_lem_44 {ι : Type} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (f : ι → ℕ) : ∑ x : {x // p x}, f x.1 ≤ ∑ x, f x := by
  rw [← Finset.sum_subtype (Finset.univ.filter p) (fun x => by simp) f]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

set_option maxHeartbeats 1000000 in
theorem aux_lem_4139 : auxDef_11360 := by
  intro h_step_19975 h_step_20409 h_step_46907 A n L hL H T G c₀ hF j hj
  have h_step_655 : 100 ≤ L.U := hL.aux_sym_9825.1
  have hn : 0 < n := hL.aux_sym_9825.2.1
  have hxU : (L.U : ℝ) ≤ L.x := hL.size.2.2.2
  have h_step_12701 : (1 : ℝ) ≤ L.H := hL.size.2.2.1
  have h_step_4137 : (L.U : ℝ) ^ 36 * (L.H + L.x) ≤ L.J := hL.size.1
  have h_step_55315 : 4 * H ≤ L.J := hF.size.1
  have h_step_6812 : 0 ≤ G.ℓ := G.weight.1
  have h_step_16932 : G.ℓ * G.r ≤ H := G.weight.2
  have h_step_45713 : 100 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n ≤ L.U := hF.count.2
  have hN : 2 * 2 ^ G.r + 2 ≤ L.N := hF.count.1
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast h_step_655
  have aux_sym_8118 : (1 : ℝ) ≤ L.U := by linarith
  have hx0 : 0 ≤ L.x := by linarith
  have h_step_8519 : 0 ≤ H := le_trans (mul_nonneg h_step_6812 (Nat.cast_nonneg _)) h_step_16932
  have hP1 : 1 ≤ (G.r + 1) ^ n := Nat.one_le_pow _ _ (by omega)
  have h_step_29253 : G.r + 1 ≤ (G.r + 1) ^ n := Nat.le_self_pow hn.ne' _
  have h_step_2478 : (G.r + 1) ^ j ≤ (G.r + 1) ^ n := Nat.pow_le_pow_right (by omega) hj
  have hK : Fintype.card (finsetCardDef_41 j G.r) ≤ (G.r + 1) ^ n :=
    (card_le_lem_143 j G.r).trans h_step_2478
  have h_step_29456 : G.r + 1 ≤ L.U :=
    calc G.r + 1 ≤ (G.r + 1) ^ n := h_step_29253
      _ ≤ 100 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ L.U := h_step_45713
  have h_step_11437 : (G.r : ℝ) + 1 ≤ L.U := by exact_mod_cast h_step_29456
  have h_step_38524 : 24 * n * (G.r + 1) ^ n ≤ L.U := by
    refine le_trans ?_ h_step_45713
    have h1 : n ≤ n ^ 2 * (c₀ + 1) := by nlinarith
    nlinarith
  have h_step_16751 : 100 * (L.U : ℝ) ≤ (L.U : ℝ) ^ 15 := by
    calc 100 * (L.U : ℝ) ≤ L.U * L.U := by nlinarith
      _ = (L.U : ℝ) ^ 2 := by ring
      _ ≤ (L.U : ℝ) ^ 15 := pow_le_pow_right₀ aux_sym_8118 (by norm_num)
  have h_step_21197 : 100 * (L.U : ℝ) ^ 15 ≤ (L.U : ℝ) ^ 30 := by
    calc 100 * (L.U : ℝ) ^ 15 ≤ L.U * (L.U : ℝ) ^ 15 := by gcongr
      _ = (L.U : ℝ) ^ 16 := by ring
      _ ≤ (L.U : ℝ) ^ 30 := pow_le_pow_right₀ aux_sym_8118 (by norm_num)
  have h_step_1133 : 100 * (L.U : ℝ) ^ 30 ≤ (L.U : ℝ) ^ 36 := by
    calc 100 * (L.U : ℝ) ^ 30 ≤ L.U * (L.U : ℝ) ^ 30 := by gcongr
      _ = (L.U : ℝ) ^ 31 := by ring
      _ ≤ (L.U : ℝ) ^ 36 := pow_le_pow_right₀ aux_sym_8118 (by norm_num)
  have hJx : (L.U : ℝ) ^ 36 * L.x ≤ L.J := by
    have h1 : 0 ≤ (L.U : ℝ) ^ 36 * L.H := by positivity
    have h2 : (L.U : ℝ) ^ 36 * (L.H + L.x) = (L.U : ℝ) ^ 36 * L.H + (L.U : ℝ) ^ 36 * L.x := by
      ring
    linarith
  have h_step_16923 : 100 * (L.U * L.x) ≤ (L.U : ℝ) ^ 15 * L.x := by
    have := mul_le_mul_of_nonneg_right h_step_16751 hx0; linarith
  have h_step_19104 : 100 * ((L.U : ℝ) ^ 15 * L.x) ≤ (L.U : ℝ) ^ 30 * L.x := by
    have := mul_le_mul_of_nonneg_right h_step_21197 hx0; linarith
  have h_step_7488 : 100 * ((L.U : ℝ) ^ 30 * L.x) ≤ (L.U : ℝ) ^ 36 * L.x := by
    have := mul_le_mul_of_nonneg_right h_step_1133 hx0; linarith
  have hrx : (4 * (G.r : ℝ) + 6) * L.x ≤ 5 * (L.U * L.x) := by
    have := mul_le_mul_of_nonneg_right (by linarith : 4 * (G.r : ℝ) + 6 ≤ 5 * L.U) hx0
    linarith
  have h_step_13241 : (Finset.univ : Finset (Fin G.r)).card = G.r := by simp
  have tree := h_step_19975 L hL G c₀ hF Finset.univ 0 j (by rw [h_step_13241]; omega) hj
  rw [h_step_13241] at tree
  simp only [Nat.cast_zero, mul_zero, sub_zero] at tree

  let aux_sym_6674 : Unit ⊕ finsetCardDef_41 j G.r → {I : Finset (Fin G.r) // I ⊆ Finset.univ} :=
    Sum.elim (fun _ => ⟨∅, Finset.empty_subset _⟩) fun B => ⟨B.1, Finset.subset_univ _⟩
  have hrows : Function.Injective aux_sym_6674 := by
    rintro (⟨⟩ | B) (⟨⟩ | B') h
    · rfl
    · have h' := congrArg (fun I => I.1.card) h
      have := B'.2.1
      simp only [aux_sym_6674, Sum.elim_inl, Sum.elim_inr, Finset.card_empty] at h'
      omega
    · have h' := congrArg (fun I => I.1.card) h
      have := B.2.1
      simp only [aux_sym_6674, Sum.elim_inl, Sum.elim_inr, Finset.card_empty] at h'
      omega
    · have h' : B.1 = B'.1 :=
        congrArg (fun I : {I : Finset (Fin G.r) // I ⊆ Finset.univ} => I.1) h
      exact congrArg Sum.inr (Subtype.ext h')
  have aux_sym_6647 : ∀ I : {I : Finset (Fin G.r) // I ⊆ Finset.univ}, I ∉ Set.range aux_sym_6674 →
      j - I.1.card = 0 := by
    intro I hI
    by_contra h
    apply hI
    by_cases h0 : I.1.card = 0
    · refine ⟨Sum.inl (), Subtype.ext ?_⟩
      simp [aux_sym_6674, Finset.card_eq_zero.1 h0]
    · exact ⟨Sum.inr ⟨I.1, by omega, by omega⟩, rfl⟩
  have aux_sym_10077 := ((h_step_46907 L hL _ _ _ _ _).2 tree).2.2.2.1 aux_sym_6674 hrows aux_sym_6647
  let vars : Finset (Fin G.r) → {I : Finset (Fin G.r) // I ⊆ Finset.univ} :=
    fun I => ⟨I, Finset.subset_univ I⟩
  let aux_sym_2416 : Unit ⊕ finsetCardDef_41 j G.r → Finset (Fin G.r) → A.AuxStruct4 := fun β J => auxDef_10582 G.s (aux_sym_6674 β).1 J
  let S₀ : ℕ := ∑ I : finsetCardDef_41 j G.r, (j - I.1.card)
  have h_step_11691 : S₀ ≤ n * (G.r + 1) ^ n := by
    calc S₀ ≤ ∑ _I : finsetCardDef_41 j G.r, j := Finset.sum_le_sum fun I _ => Nat.sub_le _ _
      _ = Fintype.card (finsetCardDef_41 j G.r) * j := by simp
      _ ≤ (G.r + 1) ^ n * n := Nat.mul_le_mul hK hj
      _ = n * (G.r + 1) ^ n := Nat.mul_comm _ _
  have h_step_10244 : ∑ β, ((fun I : {I : Finset (Fin G.r) // I ⊆ Finset.univ} => j - I.1.card) ∘ aux_sym_6674) β
      = j + S₀ := by
    simp [Fintype.sum_sum_type, aux_sym_6674, S₀]
  have hcard : Fintype.card {I : Finset (Fin G.r) // I ⊆ Finset.univ} ≤ L.N := by
    refine (Fintype.card_subtype_le _).trans ?_
    rw [Fintype.card_finset, Fintype.card_fin]
    omega
  have h_step_34892 : ∀ I : Finset (Fin G.r), L.x ≤ aux_sym_6678 L.J (G.ℓ + 4 * L.x) I := by
    intro I
    have hI : (I.card : ℝ) ≤ G.r := by
      have := Finset.card_le_univ I
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    have h1 : G.ℓ * I.card ≤ H := le_trans (mul_le_mul_of_nonneg_left hI h_step_6812) h_step_16932
    have h2 : L.x * I.card ≤ L.U * L.x := by nlinarith
    unfold aux_sym_6678
    nlinarith
  have h_step_18435 := ((h_step_46907 L hL _ _ _ _ _).2 aux_sym_10077).2.2.2.2.1 vars aux_sym_2416
    (fun I I' h => congrArg Subtype.val h)
    (fun β v => by
      unfold aux_sym_198
      exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun I => Finset.subset_univ I) _ _
        fun _ => rfl)
    (fun I => h_step_34892 I.1) hcard (fun β => (Nat.sub_le _ _).trans hj)
    (by rw [h_step_10244]; nlinarith)

  let fl := G.flag j hj
  let aux_sym_1905 : Matrix (Unit ⊕ finsetCardDef_41 j G.r) (Unit ⊕ finsetCardDef_41 j G.r) A.AuxStruct4 :=
    Matrix.fromBlocks 1 0 0 fl.g
  have aux_sym_6395 : aux_sym_1905.det = fl.g.det := by
    simp [aux_sym_1905, Matrix.det_fromBlocks_zero₂₁]
  have h_step_5008 : aux_sym_1905.det ≠ 0 := by rw [aux_sym_6395]; exact fl.unit.ne_zero
  have h_step_35628 : 0 ≤ L.J := by linarith
  have h_step_27745 : aux_sym_4393 aux_sym_1905.det ≤ L.J := by
    rw [aux_sym_6395]
    have hu : IsUnit (Algebra.norm ℤ fl.g.det) := fl.unit.map _
    have h1 : aux_sym_17 (Algebra.norm ℤ fl.g.det) = 0 := by
      rcases Int.isUnit_iff.1 hu with h | h <;> simp [aux_sym_17, h]
    simp only [aux_sym_4393, h1, zero_div]
    exact h_step_35628
  have h_step_35641 : ∀ β β', aux_sym_1905 β β' ≠ 0 →
      ((fun I : {I : Finset (Fin G.r) // I ⊆ Finset.univ} => j - I.1.card) ∘ aux_sym_6674) β ≤
        ((fun I : {I : Finset (Fin G.r) // I ⊆ Finset.univ} => j - I.1.card) ∘ aux_sym_6674) β' := by
    rintro (⟨⟩ | I) (⟨⟩ | I') h
    · exact le_rfl
    · simp [aux_sym_1905] at h
    · simp [aux_sym_1905] at h
    · have := fl.adapted I I' (by simpa [aux_sym_1905] using h)
      simp only [Function.comp, aux_sym_6674, Sum.elim_inr]
      omega
  have h_step_49534 := ((h_step_46907 L hL _ _ _ _ _).2 h_step_18435).2.2.1 aux_sym_1905 (fun β => (Nat.sub_le _ _).trans hj)
    h_step_5008 h_step_27745 h_step_35641 h_step_34892 (by rw [Fintype.card_finset, Fintype.card_fin]; omega)

  let W := aux_sym_1905 * Matrix.of aux_sym_2416
  let aux_sym_5578 : Finset (Fin G.r) → ℝ := aux_sym_6678 L.J (G.ℓ + 4 * L.x)
  have h_step_30850 : ∀ J, W (Sum.inl ()) J = auxDef_10582 G.s ∅ J := by
    intro J
    simp [W, aux_sym_1905, aux_sym_2416, aux_sym_6674, Matrix.mul_apply, Fintype.sum_sum_type]
  have hWl : ∀ v, aux_sym_198 W (Sum.inl ()) v = aux_sym_42 G.s v := by
    intro v
    simp only [aux_sym_198, aux_sym_42, h_step_30850]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hWr : ∀ I v, aux_sym_198 W (Sum.inr I) v = matrixFinsetSumDef_2 G.s fl.g I v := by
    intro I v
    simp only [aux_sym_198, matrixFinsetSumDef_2, W, aux_sym_1905, aux_sym_2416, aux_sym_6674, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, zero_add, Matrix.of_apply, Sum.elim_inr, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

  let M : ℕ := Finset.univ.sup fl.rank + 1
  have hM : ∀ I, fl.rank I < M := fun I =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fl.rank) (Finset.mem_univ I))
  let rk : Unit ⊕ finsetCardDef_41 j G.r → ℕ := Sum.elim (fun _ => M) fl.rank
  let ord : (finsetCardDef_41 j G.r → ℕ) → Unit ⊕ finsetCardDef_41 j G.r → ℕ := fun o => Sum.elim (fun _ => j) o
  let E₀ : ℝ := ∑ I : finsetCardDef_41 j G.r, ((j : ℝ) - I.1.card) * (fl.wt I - G.ℓ * I.1.card)
  let h_step_22792 : (finsetCardDef_41 j G.r → ℕ) → ℝ :=
    fun o => j * L.J + E₀ + ∑ I, (o I : ℝ) * (L.J - fl.wt I)
  let c₁ : ℕ := (c₀ + 3) * (G.r + 1) ^ j - 3 + 1 + 1
  let aux_sym_4171 : (finsetCardDef_41 j G.r → ℕ) → ℕ := fun o => c₁ + 8 * (S₀ - ∑ I, o I)
  have hcard0 : ∀ I : finsetCardDef_41 j G.r, (I.1.card : ℝ) ≤ G.r := by
    intro I
    have := Finset.card_le_univ I.1
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have h_step_23128 : 24 * ((n * (G.r + 1) ^ n : ℕ) : ℝ) ≤ L.U := by
    exact_mod_cast (by nlinarith : 24 * (n * (G.r + 1) ^ n) ≤ L.U)
  have h_step_3858 : (n : ℝ) ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_right _ (by omega)
  have hjn : (j : ℝ) ≤ n := by exact_mod_cast hj
  have h_step_35869 : |E₀| ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) * (2 * H) := by
    calc |E₀| ≤ ∑ I : finsetCardDef_41 j G.r, |((j : ℝ) - I.1.card) * (fl.wt I - G.ℓ * I.1.card)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _I : finsetCardDef_41 j G.r, (n : ℝ) * (2 * H) := by
          refine Finset.sum_le_sum fun I _ => ?_
          have hI : (I.1.card : ℝ) < j := by exact_mod_cast I.2.2
          have h1 : |(j : ℝ) - I.1.card| ≤ n := abs_le.2 ⟨by linarith, by linarith⟩
          have hw := abs_le.1 (fl.aux_sym_6537 I)
          have h3 : G.ℓ * I.1.card ≤ H := le_trans (mul_le_mul_of_nonneg_left (hcard0 I) h_step_6812) h_step_16932
          have h4 : 0 ≤ G.ℓ * I.1.card := mul_nonneg h_step_6812 (Nat.cast_nonneg _)
          have h2 : |fl.wt I - G.ℓ * I.1.card| ≤ 2 * H := abs_le.2 ⟨by linarith, by linarith⟩
          rw [abs_mul]
          exact mul_le_mul h1 h2 (abs_nonneg _) (Nat.cast_nonneg _)
      _ = (Fintype.card (finsetCardDef_41 j G.r) : ℝ) * ((n : ℝ) * (2 * H)) := by simp
      _ ≤ ((G.r + 1) ^ n : ℕ) * ((n : ℝ) * (2 * H)) := by gcongr
      _ = ((n * (G.r + 1) ^ n : ℕ) : ℝ) * (2 * H) := by push_cast; ring
  have h_step_27152 : ∀ o : finsetCardDef_41 j G.r → ℕ, ∑ I, o I ≤ S₀ → 4 * |h_step_22792 o| ≤ L.U * L.J := by
    intro o ho
    have h_step_17208 : 0 ≤ ∑ I, (o I : ℝ) * (L.J - fl.wt I) := Finset.sum_nonneg fun I _ =>
      mul_nonneg (Nat.cast_nonneg _) (by linarith [(abs_le.1 (fl.aux_sym_6537 I)).2])
    have h_step_8187 : ∑ I, (o I : ℝ) * (L.J - fl.wt I) ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) * (L.J + H) := by
      calc ∑ I, (o I : ℝ) * (L.J - fl.wt I) ≤ ∑ I, (o I : ℝ) * (L.J + H) :=
            Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_left
              (by linarith [(abs_le.1 (fl.aux_sym_6537 I)).1]) (Nat.cast_nonneg _)
        _ = ((∑ I, o I : ℕ) : ℝ) * (L.J + H) := by push_cast; rw [Finset.sum_mul]
        _ ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) * (L.J + H) := by
            gcongr
            exact_mod_cast ho.trans h_step_11691
    have hE := abs_le.1 h_step_35869
    have hJ1 : (j : ℝ) * L.J ≤ n * L.J := mul_le_mul_of_nonneg_right hjn h_step_35628
    have hj0 : 0 ≤ (j : ℝ) * L.J := mul_nonneg (Nat.cast_nonneg _) h_step_35628
    have hk : ((n * (G.r + 1) ^ n : ℕ) : ℝ) * H ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) * (L.J / 4) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have aux_sym_969 : (n : ℝ) * L.J ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) * L.J :=
      mul_le_mul_of_nonneg_right h_step_3858 h_step_35628
    have aux_sym_9068 : 24 * ((n * (G.r + 1) ^ n : ℕ) : ℝ) * L.J ≤ L.U * L.J :=
      mul_le_mul_of_nonneg_right h_step_23128 h_step_35628
    have aux_sym_10764 : h_step_22792 o ≤ L.U * L.J / 4 := by simp only [h_step_22792]; linarith
    have hlo : -(L.U * L.J / 4) ≤ h_step_22792 o := by simp only [h_step_22792]; linarith
    have := abs_le.2 ⟨hlo, aux_sym_10764⟩
    linarith

  have h_step_1697 : ∀ (a : ℕ) (o : finsetCardDef_41 j G.r → ℕ), ∑ I, o I ≤ S₀ →
      ∑ β : {β // a ≤ rk β}, ord o β.1 ≤ j + S₀ := by
    intro a o ho
    refine (sum_le_lem_44 (fun β => a ≤ rk β) (ord o)).trans ?_
    simp only [Fintype.sum_sum_type, ord, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
      Finset.sum_singleton]
    omega
  have aux_sym_1386 : (c₀ + 3) * (G.r + 1) ^ j ≤ 3 * ((c₀ + 1) * (G.r + 1) ^ n) := by nlinarith
  have aux_sym_5010 : 3 ≤ (c₀ + 3) * (G.r + 1) ^ j := by
    have : 1 ≤ (G.r + 1) ^ j := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hq3 : n * (G.r + 1) ^ n ≤ n * ((c₀ + 1) * (G.r + 1) ^ n) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
  have hq4 : (c₀ + 1) * (G.r + 1) ^ n ≤ n * ((c₀ + 1) * (G.r + 1) ^ n) :=
    Nat.le_mul_of_pos_left _ hn
  have h_step_38906 : c₁ + 8 * S₀ + 10 ≤ L.U := by
    have h2 : 1 ≤ (c₀ + 1) * (G.r + 1) ^ n := Nat.one_le_iff_ne_zero.2 (by positivity)
    have h5 : 100 * (n * (n * ((c₀ + 1) * (G.r + 1) ^ n))) ≤ L.U := by
      refine le_trans (le_of_eq ?_) h_step_45713; ring
    have aux_sym_10106 : n * ((c₀ + 1) * (G.r + 1) ^ n) ≤ n * (n * ((c₀ + 1) * (G.r + 1) ^ n)) :=
      Nat.le_mul_of_pos_left _ hn
    simp only [c₁]
    omega
  have h_step_4520 : ∀ (a : ℕ) (o : finsetCardDef_41 j G.r → ℕ), (∀ I, o I ≤ j) → ∑ I, o I ≤ S₀ →
      L.AuxNs1240 aux_sym_5578 (fun β : {β // a ≤ rk β} => ord o β.1) (h_step_22792 o) (aux_sym_4171 o) := by
    intro a o hle ho
    refine ⟨?_, h_step_34892, ?_, ?_, h_step_27152 o ho, ?_⟩
    · rw [Fintype.card_finset, Fintype.card_fin]; omega
    · rintro ⟨⟨⟩ | I, _⟩
      · exact hj
      · exact (hle I).trans hj
    · have := h_step_1697 a o ho
      nlinarith
    · have : aux_sym_4171 o ≤ c₁ + 8 * S₀ := by simp only [aux_sym_4171]; omega
      omega

  have aux_sym_5024 : ∀ (a : ℕ) (I : finsetCardDef_41 j G.r) (o : finsetCardDef_41 j G.r → ℕ), fl.rank I = a → o I ≠ 0 →
      (∀ I', fl.rank I' < a → o I' = 0) → (∀ I', o I' ≤ j) → ∑ I', o I' ≤ S₀ →
      L.aux_sym_6479 aux_sym_5578 (fun β : {β // a ≤ rk β} => W β.1) (fun β => ord o β.1) (h_step_22792 o) (aux_sym_4171 o) →
      L.aux_sym_6479 aux_sym_5578 (fun β : {β // a ≤ rk β} => W β.1)
        (fun β => ord (Function.update o I (o I - 1)) β.1)
        (h_step_22792 (Function.update o I (o I - 1))) (aux_sym_4171 (Function.update o I (o I - 1))) := by
    intro a I o h_step_42568 hI0 aux_sym_8976 hle hsum hS
    let α : {β // a ≤ rk β} := ⟨Sum.inr I, show a ≤ fl.rank I by omega⟩
    have hw := abs_le.1 (fl.aux_sym_6537 I)
    have h_step_40752 : (L.U : ℝ) ^ 15 * L.x ≤ L.J - fl.wt I - (4 * G.r + 6) * L.x := by linarith
    have h_step_34314 : 0 ≤ (4 * (G.r : ℝ) + 6) * L.x := by positivity
    have h_step_33477 : L.J - fl.wt I - (4 * G.r + 6) * L.x ≤ 2 * L.J := by linarith
    have hlh : aux_sym_2211 (fl.step I) ≤ L.J := by
      have h1 : aux_sym_2211 (fl.step I) ≤ H := by
        unfold aux_sym_349.aux_sym_2211
        rw [Real.log_le_iff_le_exp (by positivity)]
        exact max_le (Real.one_le_exp h_step_8519) (fl.aux_sym_6751 I).2
      linarith
    have h_step_8686 : ∀ N : ℤ, |(N : ℝ)| ≤ Real.exp (L.J - fl.wt I - (4 * G.r + 6) * L.x) →
        ∃ F : Finset (Fin G.r) → ℤ, (∀ l, |(F l : ℝ)| * Real.exp (5 * L.x) ≤ Real.exp (aux_sym_5578 l)) ∧
          ∀ β : {β // a ≤ rk β}, aux_sym_198 (fun β : {β // a ≤ rk β} => W β.1) β F =
            if α = β then N * fl.step I else 0 := by
      intro N hN
      obtain ⟨c, aux_sym_1515, aux_sym_4336, h_step_30432, h_step_56072⟩ := fl.shift I N
      refine ⟨c, fun l => ?_, fun β => ?_⟩
      · have hB : |(N : ℝ)| * Real.exp (fl.wt I) + Real.exp H ≤
            Real.exp (L.J - (4 * G.r + 5) * L.x) := by
          have h1 : |(N : ℝ)| * Real.exp (fl.wt I) ≤ Real.exp (L.J - (4 * G.r + 6) * L.x) := by
            calc |(N : ℝ)| * Real.exp (fl.wt I)
                ≤ Real.exp (L.J - fl.wt I - (4 * G.r + 6) * L.x) * Real.exp (fl.wt I) := by
                  gcongr
              _ = Real.exp (L.J - (4 * G.r + 6) * L.x) := by rw [← Real.exp_add]; ring_nf
          have h2 : Real.exp H ≤ Real.exp (L.J - (4 * G.r + 6) * L.x) :=
            Real.exp_le_exp.2 (by linarith)
          have h3 : (2 : ℝ) ≤ Real.exp L.x := by linarith [Real.add_one_le_exp L.x]
          calc |(N : ℝ)| * Real.exp (fl.wt I) + Real.exp H
              ≤ 2 * Real.exp (L.J - (4 * G.r + 6) * L.x) := by linarith
            _ ≤ Real.exp L.x * Real.exp (L.J - (4 * G.r + 6) * L.x) := by gcongr
            _ = Real.exp (L.J - (4 * G.r + 5) * L.x) := by rw [← Real.exp_add]; ring_nf
        have hl : (l.card : ℝ) ≤ G.r := by
          have := Finset.card_le_univ l
          rw [Fintype.card_fin] at this
          exact_mod_cast this
        have h_step_13788 : L.x * l.card ≤ L.x * G.r := mul_le_mul_of_nonneg_left hl hx0
        calc |(c l : ℝ)| * Real.exp (5 * L.x)
            = |(c l : ℝ)| * Real.exp (G.ℓ * l.card) * Real.exp (5 * L.x - G.ℓ * l.card) := by
              rw [mul_assoc, ← Real.exp_add]; ring_nf
          _ ≤ Real.exp (L.J - (4 * G.r + 5) * L.x) * Real.exp (5 * L.x - G.ℓ * l.card) := by
              gcongr
              exact (h_step_56072 l).trans hB
          _ = Real.exp (L.J - (4 * G.r + 5) * L.x + (5 * L.x - G.ℓ * l.card)) :=
              (Real.exp_add _ _).symm
          _ ≤ Real.exp (aux_sym_5578 l) := by
              refine Real.exp_le_exp.2 ?_
              simp only [aux_sym_5578, aux_sym_6678]
              nlinarith
      · rcases β with ⟨⟨⟩ | I', hβ⟩
        · have aux_sym_8036 : α ≠ ⟨Sum.inl (), hβ⟩ := fun h => by
            have := congrArg Subtype.val h
            simp [α] at this
          simp only [aux_sym_8036, ↓reduceIte]
          change aux_sym_198 W (Sum.inl ()) c = 0
          rw [hWl, aux_sym_1515]
        · change aux_sym_198 W (Sum.inr I') c = _
          rw [hWr]
          by_cases h_step_41930 : I' = I
          · subst h_step_41930
            simp [α, aux_sym_4336]
          · have aux_sym_8036 : α ≠ ⟨Sum.inr I', hβ⟩ := fun h => by
              have := congrArg Subtype.val h
              simp only [α, Sum.inr.injEq] at this
              exact h_step_41930 this.symm
            simp only [aux_sym_8036, ↓reduceIte]
            refine h_step_30432 I' (lt_of_le_of_ne ?_ fun h => h_step_41930 (fl.rank_inj h).symm)
            have : a ≤ fl.rank I' := hβ
            omega
    have h_step_46416 := h_step_20409 L hL hF.base.1 aux_sym_5578 (fun β : {β // a ≤ rk β} => W β.1)
      (fun β => ord o β.1) α (fl.step I) (L.J - fl.wt I - (4 * G.r + 6) * L.x) (h_step_22792 o) (aux_sym_4171 o)
      (h_step_4520 a o hle hsum) (by rw [Fintype.card_finset, Fintype.card_fin]; omega)
      (by have := h_step_1697 a o hsum; nlinarith) hI0 (fl.aux_sym_6751 I).1 hlh h_step_40752 h_step_33477 h_step_8686 hS
    have h_step_45126 := ((h_step_46907 L hL _ _ _ _ _).2 h_step_46416).2.1
    have h_step_26621 : Function.update (fun β : {β // a ≤ rk β} => ord o β.1) α
        ((fun β : {β // a ≤ rk β} => ord o β.1) α - 1) =
        fun β => ord (Function.update o I (o I - 1)) β.1 := by
      funext ⟨β, hβ⟩
      rcases β with ⟨⟩ | I'
      · have aux_sym_8036 : (⟨Sum.inl (), hβ⟩ : {β // a ≤ rk β}) ≠ α := fun h => by
          have := congrArg Subtype.val h
          simp [α] at this
        rw [Function.update_of_ne aux_sym_8036]
        rfl
      · by_cases h_step_41930 : I' = I
        · subst h_step_41930
          simp [α, ord]
        · have aux_sym_8036 : (⟨Sum.inr I', hβ⟩ : {β // a ≤ rk β}) ≠ α := fun h => by
            have := congrArg Subtype.val h
            simp only [α, Sum.inr.injEq] at this
            exact h_step_41930 this
          rw [Function.update_of_ne aux_sym_8036]
          simp [ord, Function.update_of_ne h_step_41930]
    rw [h_step_26621] at h_step_45126
    have hs1 := sum_eq_lem_13 o I (o I - 1) (fun k _ => k)
    have aux_sym_4074 := sum_eq_lem_13 o I (o I - 1) (fun k I' => (k : ℝ) * (L.J - fl.wt I'))
    have hcast : ((o I - 1 : ℕ) : ℝ) = (o I : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    rw [hcast] at aux_sym_4074
    refine ((h_step_46907 L hL _ _ _ _ _).2 h_step_45126).1 _ _ ?_ ?_
    · simp only [h_step_22792]
      linarith
    · simp only [aux_sym_4171]
      omega
  let Inv : ℕ → (finsetCardDef_41 j G.r → ℕ) → Prop := fun a o =>
    (∀ I', fl.rank I' < a → o I' = 0) ∧ (∀ I', o I' ≤ j) ∧ ∑ I', o I' ≤ S₀ ∧
      L.aux_sym_6479 aux_sym_5578 (fun β : {β // a ≤ rk β} => W β.1) (fun β => ord o β.1) (h_step_22792 o) (aux_sym_4171 o)
  have h_step_26500 : ∀ a I o, fl.rank I = a → o I ≠ 0 → Inv a o →
      Inv a (Function.update o I (o I - 1)) := by
    rintro a I o h_step_42568 hI0 ⟨aux_sym_8976, hle, hsum, hS⟩
    refine ⟨fun I' hI' => ?_, fun I' => ?_, ?_, aux_sym_5024 a I o h_step_42568 hI0 aux_sym_8976 hle hsum hS⟩
    · by_cases h : I' = I
      · subst h
        omega
      · rw [Function.update_of_ne h]
        exact aux_sym_8976 I' hI'
    · by_cases h : I' = I
      · subst h
        rw [Function.update_self]
        exact (Nat.sub_le _ _).trans (hle _)
      · rw [Function.update_of_ne h]
        exact hle I'
    · have := sum_eq_lem_13 o I (o I - 1) (fun k _ => k)
      omega
  have h_step_25556 : ∀ a I (k : ℕ) o, fl.rank I = a → o I = k → Inv a o →
      Inv a (Function.update o I 0) := by
    intro a I k
    induction k with
    | zero =>
      intro o _ hk h
      rwa [Function.update_eq_self_iff.2 hk.symm]
    | succ k ih =>
      intro o h_step_42568 hk h
      have h1 := h_step_26500 a I o h_step_42568 (by omega) h
      have h2 := ih _ h_step_42568 (by simp [hk]) h1
      rwa [Function.update_idem] at h2

  let h_step_21639 : finsetCardDef_41 j G.r → ℕ := fun I => j - I.1.card
  have hD0 : ∑ x : {I : Finset (Fin G.r) // I ⊆ Finset.univ},
      ((j - x.1.card : ℕ) : ℝ) * aux_sym_6678 L.J (G.ℓ + 4 * L.x) x.1 ≤ h_step_22792 h_step_21639 := by
    rw [← Fintype.sum_of_injective aux_sym_6674 hrows
      (fun β => ((j - (aux_sym_6674 β).1.card : ℕ) : ℝ) * aux_sym_6678 L.J (G.ℓ + 4 * L.x) (aux_sym_6674 β).1) _
      (fun x hx => by simp [aux_sym_6647 x hx]) (fun _ => rfl)]
    have hinl : ∑ u : Unit, ((j - (aux_sym_6674 (Sum.inl u)).1.card : ℕ) : ℝ) *
        aux_sym_6678 L.J (G.ℓ + 4 * L.x) (aux_sym_6674 (Sum.inl u)).1 = j * L.J := by
      simp [aux_sym_6674, aux_sym_6678]
    rw [Fintype.sum_sum_type, hinl]
    simp only [h_step_22792, E₀, h_step_21639]
    rw [add_assoc, ← Finset.sum_add_distrib]
    refine add_le_add le_rfl (Finset.sum_le_sum fun I _ => ?_)
    have hI : I.1.card ≤ j := I.2.2.le
    have hI' : (I.1.card : ℝ) ≤ j := by exact_mod_cast hI
    have h0 : 0 ≤ ((j : ℝ) - I.1.card) * (L.x * I.1.card) :=
      mul_nonneg (by linarith) (mul_nonneg hx0 (Nat.cast_nonneg _))
    simp only [aux_sym_6674, Sum.elim_inr, aux_sym_6678]
    rw [Nat.cast_sub hI]
    nlinarith
  have init : Inv 0 h_step_21639 := by
    refine ⟨fun I h => absurd h (Nat.not_lt_zero _), fun I => Nat.sub_le _ _, le_rfl, ?_⟩
    have h0 := ((h_step_46907 L hL _ _ _ _ _).2 h_step_49534).2.2.2.1 (Subtype.val : {β // 0 ≤ rk β} → _)
      Subtype.val_injective (fun β hβ => absurd ⟨⟨β, Nat.zero_le _⟩, rfl⟩ hβ)
    have h_step_26621 : ((fun I : {I : Finset (Fin G.r) // I ⊆ Finset.univ} => j - I.1.card) ∘ aux_sym_6674) ∘
        (Subtype.val : {β // 0 ≤ rk β} → _) = fun β => ord h_step_21639 β.1 := by
      funext ⟨β, _⟩
      rcases β with ⟨⟩ | I <;> simp [aux_sym_6674, ord, h_step_21639]
    rw [h_step_26621] at h0
    refine ((h_step_46907 L hL _ _ _ _ _).2 h0).1 _ _ hD0 ?_
    change _ ≤ c₁ + 8 * (S₀ - S₀)
    rw [Nat.sub_self, Nat.mul_zero, Nat.add_zero]
  have hout : ∀ a, a ≤ M → ∃ o, Inv a o := by
    intro a
    induction a with
    | zero => exact fun _ => ⟨h_step_21639, init⟩
    | succ a ih =>
      intro ha
      obtain ⟨o, ho⟩ := ih (by omega)
      obtain ⟨o', ho', hzero'⟩ : ∃ o', Inv a o' ∧ ∀ I, fl.rank I = a → o' I = 0 := by
        by_cases hex : ∃ I, fl.rank I = a
        · obtain ⟨I, hI⟩ := hex
          refine ⟨_, h_step_25556 a I _ o hI rfl ho, fun I' hI' => ?_⟩
          have : I' = I := fl.rank_inj (hI'.trans hI.symm)
          subst this
          simp
        · exact ⟨o, ho, fun I hI => absurd ⟨I, hI⟩ hex⟩
      obtain ⟨aux_sym_8976, hle, hsum, hS⟩ := ho'
      refine ⟨o', fun I hI => ?_, hle, hsum, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hI with h | h
        · exact aux_sym_8976 I h
        · exact hzero' I h
      · let f : {β // a + 1 ≤ rk β} → {β // a ≤ rk β} := fun β => ⟨β.1, by have := β.2; omega⟩
        have hf : Function.Injective f := fun β β' h => Subtype.ext (congrArg Subtype.val h :)
        refine ((h_step_46907 L hL _ _ _ _ _).2 hS).2.2.2.1 f hf ?_
        rintro ⟨⟨⟩ | I, hβ⟩ hn
        · exact absurd ⟨⟨Sum.inl (), show a + 1 ≤ M by omega⟩, rfl⟩ hn
        · by_cases h : a + 1 ≤ fl.rank I
          · exact absurd ⟨⟨Sum.inr I, h⟩, rfl⟩ hn
          · have : a ≤ fl.rank I := hβ
            exact hzero' I (by omega)
  obtain ⟨o, aux_sym_8976, hle, hsum, hS⟩ := hout M le_rfl
  have h_step_6475 : ∀ I, o I = 0 := fun I => aux_sym_8976 I (hM I)
  let f : Unit → {β // M ≤ rk β} := fun _ => ⟨Sum.inl (), le_rfl⟩
  have hfin := ((h_step_46907 L hL _ _ _ _ _).2 hS).2.2.2.1 f (fun _ _ _ => rfl) (by
    rintro ⟨⟨⟩ | I, hβ⟩ hn
    · exact absurd ⟨(), rfl⟩ hn
    · exact h_step_6475 I)
  have h_step_41655 : (fun β : {β // M ≤ rk β} => W β.1) ∘ f = fun _ : Unit => auxDef_10582 G.s ∅ := by
    funext _ J
    exact h_step_30850 J
  rw [h_step_41655] at hfin
  refine ((h_step_46907 L hL _ _ _ _ _).2 hfin).1 _ _ ?_ ?_
  · simp only [h_step_22792, h_step_6475, Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
    linarith [fl.total]
  · have h1 : aux_sym_4171 o ≤ c₁ + 8 * S₀ := by simp only [aux_sym_4171]; omega
    have h2 : 12 * n * (c₀ + 1) * (G.r +     1) ^ n = 12 * (n * ((c₀ + 1) * (G.r + 1) ^ n)) := by
      ring
    simp only [c₁] at h1
    omega

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
