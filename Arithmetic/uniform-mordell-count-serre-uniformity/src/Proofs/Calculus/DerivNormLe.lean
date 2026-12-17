module

public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs3

@[expose] public section

noncomputable section

namespace aux_sym_5167.V.aux_sym_7037.AuxNs32

variable {G H K : ℕ → ℕ}

private lemma aux_le_lem_5471 (hG : aux_sym_8606 G) (b : ℕ) : 2 * (b + 1) ≤ G b := by
  have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 := hG.2 b
  nlinarith

private lemma aux_le_lem_5421 (hG : aux_sym_8606 G) {m n : ℕ} (h : m ≤ n) (b : ℕ) : G^[m] b ≤ G^[n] b :=
  Function.monotone_iterate_of_id_le (fun x => by have := aux_le_lem_5471 hG x; simp only [id]; omega) h b

private lemma aux_sym_582 (hG : aux_sym_8606 G) {n : ℕ} (hn : 1 ≤ n) (b : ℕ) : G b ≤ G^[n] b := by
  simpa using aux_le_lem_5421 hG hn b

private lemma aux_le_lem_2861 (hG : aux_sym_8606 G) (k b : ℕ) : 2 ^ k ≤ G^[k] b + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    have := aux_le_lem_5471 hG (G^[k] b)
    omega

private lemma aux_le_lem_5100 (hG : aux_sym_8606 G) {i : ℕ} (hi : i ≤ 9) (b : ℕ) : 99 ^ i ≤ G^[99] b := by
  have h1 : 99 ^ i ≤ 99 ^ 9 := Nat.pow_le_pow_right (by norm_num) hi
  have h2 : (99 : ℕ) ^ 9 < 2 ^ 99 := by norm_num
  exact Nat.lt_succ_iff.mp ((h1.trans_lt h2).trans_le (aux_le_lem_2861 hG 99 b))

private lemma aux_lem_13420 (hG : aux_sym_8606 G) {n : ℕ} (hn : 1 ≤ n) : aux_sym_8606 G^[n] :=
  ⟨hG.1.iterate n, fun b => (hG.2 b).trans (aux_sym_582 hG hn b)⟩

private lemma aux_le_lem_219 (hG : aux_sym_8606 G) {i : ℕ} (hi : i ≤ 9) (b : ℕ) : G^[99 ^ i] b ≤ aux_sym_1727 G b :=
  aux_le_lem_5421 hG (aux_le_lem_5100 hG hi b) b

private lemma aux_sym_5424 (hG : aux_sym_8606 G) (b : ℕ) : G b ≤ aux_sym_1727 G b := by
  simpa using aux_le_lem_219 hG (i := 0) (Nat.zero_le 9) b

private lemma aux_lem_28823 (hG : aux_sym_8606 G) : aux_sym_8606 (aux_sym_1727 G) :=
  ⟨fun a _ hab => (aux_le_lem_5421 hG (hG.1.iterate 99 hab) a).trans (hG.1.iterate _ hab),
    fun b => (hG.2 b).trans (aux_sym_5424 hG b)⟩

private lemma aux_le_lem_43 (hK : Monotone K) (h : ∀ b, H b ≤ K b) (n b : ℕ) : H^[n] b ≤ K^[n] b := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (h _).trans (hK ih)

private lemma aux_le_lem_7595 (hK : aux_sym_8606 K) (h : ∀ b, H b ≤ K b) (b : ℕ) : aux_sym_1727 H b ≤ aux_sym_1727 K b :=
  (aux_le_lem_43 hK.1 h _ b).trans (aux_le_lem_5421 hK (aux_le_lem_43 hK.1 h 99 b) b)

private lemma aux_sym_1034 (hG : aux_sym_8606 G) (i : ℕ) : Lift G^[99 ^ i] G^[99 ^ (i + 1)] :=
  ⟨aux_lem_13420 hG (Nat.one_le_pow _ _ (by norm_num)), fun b => by rw [← Function.iterate_mul, pow_succ]⟩

theorem aux_lem_12327 : auxDef_12623 := by
  intro aux_sym_5779 aux_sym_1762 count dependent h_step_52446 aux_sym_5696 h_step_1268 cramer h_step_56004 quot span simple deriv norm
    h_step_13001 aux_decl_741 etale aux_sym_5419 aux_lem_30382 integral aux_sym_2013 G G' aux_sym_5952
  obtain ⟨hG, hTop⟩ := aux_sym_5952
  have hJ1 := aux_lem_28823 hG
  have hJ2 := aux_lem_28823 hJ1
  have h_step_21809 := aux_sym_1034 hG
  have h_step_54845 := aux_sym_1034 hJ2
  have h_step_36162 : ∀ j ≤ 9, ∀ i, AuxNs156 1 G^[99 ^ j] (aux_sym_1727 (aux_sym_1727 G))^[99 ^ i] := fun j hj i =>
    ⟨aux_lem_13420 hG (Nat.one_le_pow _ _ (by norm_num)), fun b =>
      (aux_le_lem_7595 hJ1 (aux_le_lem_219 hG hj) b).trans
        (aux_sym_582 hJ2 (Nat.one_le_pow _ _ (by norm_num)) b)⟩
  have aux_sym_942 : ∀ i ≤ 8, Lift (aux_sym_1727 (aux_sym_1727 G))^[99 ^ i] G' := fun i hi =>
    ⟨(h_step_54845 i).1, fun b => ((h_step_54845 i).2 b).trans
      ((aux_le_lem_219 hJ2 (by omega) b).trans (hTop b))⟩
  have h_step_52008 : AuxNs156 1 G^[99 ^ 1] G' :=
    ⟨aux_lem_13420 hG (by norm_num), fun b => (aux_le_lem_7595 hJ1 (aux_le_lem_219 hG (by norm_num)) b).trans
      ((aux_sym_5424 hJ2 b).trans (hTop b))⟩
  have h_step_41073 := aux_sym_5779 _ _ (h_step_21809 0)
  have h_step_4627 := count _ _ (h_step_21809 0)
  have h_step_30575 := dependent _ _ (h_step_21809 1) h_step_41073 h_step_4627
  have h_step_47994 := aux_sym_5779 _ _ (h_step_21809 2)
  have h_step_12582 := h_step_52446 _ _ (h_step_21809 2) h_step_30575
  have h_step_37021 : ∀ i, aux_sym_309 (aux_sym_1727 (aux_sym_1727 G))^[99 ^ i] := fun i =>
    aux_sym_1762 _ _ (h_step_36162 1 (by norm_num) i) h_step_41073
  have h_step_43344 := aux_sym_5419 _ _ (h_step_36162 3 (by norm_num) 5) h_step_47994 h_step_12582
  have h_step_15899 := aux_sym_5779 _ _ (h_step_54845 0)
  have h_step_38255 := aux_sym_5779 _ _ (h_step_54845 1)
  have h_step_13681 := count _ _ (h_step_54845 1)
  have h_step_40925 := aux_sym_5696 _ _ (h_step_54845 1)
  have h_step_50141 := cramer _ _ (h_step_54845 1) h_step_15899 (h_step_37021 1)
  have h_step_15683 := aux_sym_5779 _ _ (h_step_54845 2)
  have h_step_17659 := count _ _ (h_step_54845 2)
  have h_step_25090 := aux_sym_5696 _ _ (h_step_54845 2)
  have h_step_598 := dependent _ _ (h_step_54845 2) h_step_38255 h_step_13681
  have h_step_26208 := h_step_1268 _ _ (h_step_54845 2) h_step_40925
  have h_step_37896 := cramer _ _ (h_step_54845 2) h_step_38255 (h_step_37021 2)
  have h_step_16468 := h_step_56004 _ _ (h_step_54845 2) h_step_38255 h_step_50141
  have h_step_17441 := aux_sym_5779 _ _ (h_step_54845 3)
  have h_step_17273 := count _ _ (h_step_54845 3)
  have h_step_34548 := dependent _ _ (h_step_54845 3) h_step_15683 h_step_17659
  have h_step_38645 := h_step_1268 _ _ (h_step_54845 3) h_step_25090
  have h_step_19668 := cramer _ _ (h_step_54845 3) h_step_15683 (h_step_37021 3)
  have h_step_13294 := h_step_56004 _ _ (h_step_54845 3) h_step_15683 h_step_37896
  have h_step_23643 := quot _ _ (h_step_54845 3) (h_step_37021 3) h_step_598 h_step_26208 h_step_16468
  have h_step_33280 := aux_sym_5779 _ _ (h_step_54845 4)
  have h_step_53216 := count _ _ (h_step_54845 4)
  have h_step_22003 := simple _ _ (h_step_54845 4)
  have h_step_34681 := dependent _ _ (h_step_54845 4) h_step_17441 h_step_17273
  have h_step_12954 := h_step_52446 _ _ (h_step_54845 4) h_step_34548
  have h_step_4547 := h_step_1268 _ _ (h_step_54845 4) (aux_sym_5696 _ _ (h_step_54845 3))
  have h_step_3528 := cramer _ _ (h_step_54845 4) h_step_17441 (h_step_37021 4)
  have h_step_48975 := h_step_56004 _ _ (h_step_54845 4) h_step_17441 h_step_19668
  have h_step_9199 := quot _ _ (h_step_54845 4) (h_step_37021 4) h_step_34548 h_step_38645 h_step_13294
  have h_step_6264 := h_step_13001 _ _ (h_step_54845 4) h_step_17273
  have h_step_40435 := span _ _ (h_step_54845 4) h_step_17441 (h_step_37021 4) h_step_34548 h_step_19668 h_step_13294 h_step_23643
  have top := aux_sym_942 5 (by norm_num)
  exact ⟨aux_sym_5779 _ _ top, aux_sym_1762 _ _ h_step_52008 h_step_41073, dependent _ _ top h_step_33280 h_step_53216,
    h_step_52446 _ _ top h_step_34681, quot _ _ top (h_step_37021 5) h_step_34681 h_step_4547 h_step_48975,
    span _ _ top h_step_33280 (h_step_37021 5) h_step_34681 h_step_3528 h_step_48975 h_step_9199, simple _ _ top,
    deriv _ _ top h_step_33280 (h_step_37021 5) h_step_22003, norm _ _ top (h_step_37021 5),
    etale _ _ top aux_decl_741 h_step_6264,
    integral _ _ top aux_lem_30382 (h_step_37021 5) h_step_12954 h_step_40435 h_step_43344,
    aux_sym_2013 _ _ top (h_step_37021 5) h_step_12954⟩

end aux_sym_5167.V.aux_sym_7037.AuxNs32
