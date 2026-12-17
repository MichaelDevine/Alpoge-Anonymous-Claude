import Proofs.General.AuxLemmas933
import Proofs.General.CardLe3

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349
open aux_sym_5167.E (auxDef_263)
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

private theorem le_of_nnreal_lem_201 {L : Type*} [aux_sym_7861 L] (c : ℝ≥0) (x : aux_sym_6440 L) {S : L}
    (h : S ≤ x.step 0) :
    S ≤ (c • x).step 0 := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_6440.aux_sym_8603]
    simp
  · rw [aux_sym_6440.aux_sym_10291 hc, zero_div]
    exact h

private theorem aux_le_lem_2817 {L : Type*} [aux_sym_7861 L] (x y : aux_sym_6440 L) {S : L} (hx : S ≤ x.step 0)
    (hy : S ≤ y.step 0) : S ≤ (x ⊞₂ y).step 0 := by
  have h := aux_sym_6440.aux_le_lem_5322 x y 0 0
  rw [add_zero] at h
  exact (le_inf hx hy).trans h

private theorem sum_le_lem_257 (n c : ℕ) :
    ∑ j : Fin n, (if (j : ℕ) = c then (1 : ℝ) else 0) ≤ 1 := by
  rw [Finset.sum_boole]
  have h : (Finset.univ.filter fun j : Fin n => (j : ℕ) = c).card ≤ 1 :=
    Finset.card_le_one.2 fun i hi j hj =>
      Fin.ext ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm)
  exact_mod_cast h

private theorem mem_of_nnreal_finset_lem_2 {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {n : ℕ}
    (r : aux_sym_788 dep → ℝ≥0) (c : aux_sym_788 dep) (s : Finset (aux_sym_788 dep)) (hc : c ∉ s) :
    G.wt (n := n) dep 0 (fun b => if b ∈ insert c s then r b else 0) =
      r c • G.wt (n := n) dep 0 (Pi.single c 1) +
        G.wt (n := n) dep 0 (fun b => if b ∈ s then r b else 0) := by
  funext q
  obtain ⟨⟨β, aux_sym_5987⟩, j⟩ := q
  by_cases hβ : β = c
  · subst hβ
    simp only [G.wt, Finset.mem_insert, true_or, ite_true, hc, ite_false, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, Pi.zero_apply]
    split_ifs <;> simp
  · simp only [G.wt, Finset.mem_insert, hβ, false_or, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, ite_false, Pi.zero_apply]
    split_ifs <;> simp

private theorem nnreal_card_le_of_finset_lem {A : AuxStruct6} {n : ℕ} {ι : Type} [Finite ι] [DecidableEq ι]
    {K : aux_sym_190 A n} {dep : ι → ℕ} {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] {F : 𝒜 → auxDef_263}
    {w : AuxStruct196 dep → 𝒜 → A.AuxStruct4} (hR : NnrealStruct5 K F w) (hfr : ∀ P, AuxNs6901 P w) (x : aux_sym_788 dep → A.M.F)
    (r : aux_sym_788 dep → ℕ) (N : ℕ) (e : ℝ) (he : 0 ≤ e)
    (hx : ∀ b, K.aux_sym_8586 F w (G.wt dep 0 (Pi.single b 1)) (x b) e 100 1) (hr : ∀ b, r b ≤ N)
    (s : Finset (aux_sym_788 dep)) (hc : s.card * (N + 2) ≤ K.Q ^ 60) :
    ∃ y : A.M.F, K.aux_sym_8586 F w (G.wt dep 0 fun b => if b ∈ s then (r b : ℝ≥0) else 0) y
        (s.card * (N * e + 1)) 100 (s.card * (N + 2)) ∧
      ∀ S : A.M.Sub Unit, (∀ b ∈ s, S ≤ (x b).step 0) → S ≤ y.step 0 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_, fun S _ => ?_⟩
    · have hw : (G.wt (n := n) dep 0 fun b =>
          if b ∈ (∅ : Finset (aux_sym_788 dep)) then (r b : ℝ≥0) else 0) = 0 := by
        funext q
        simp [G.wt]
      rw [hw, Finset.card_empty]
      simpa using hR.zero 100 hfr
    · rw [aux_sym_6440.aux_sym_8603]
      simp
  | @insert c s hcs ih =>
    rw [Finset.card_insert_of_notMem hcs] at hc
    obtain ⟨y, hy, hS⟩ := ih (by nlinarith)
    have h₁ : K.aux_sym_8586 F w ((r c : ℝ≥0) • G.wt dep 0 (Pi.single c 1)) ((r c : ℝ≥0) • x c) (N * e) 100
        (N + 1) :=
      hR.mono _ _ _ _ _ _ _ _ (hR.smul _ _ _ _ _ (r c) (hx c))
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hr c) he) le_rfl (by simpa using hr c)
    have hle : N + 1 + s.card * (N + 2) ≤ K.Q ^ 60 := by nlinarith
    have h₂ := hR.box _ _ _ _ _ _ 100 _ _ h₁ hy hle
    refine ⟨(r c : ℝ≥0) • x c ⊞₂ y, ?_, fun S hS' => ?_⟩
    · rw [mem_of_nnreal_finset_lem_2 (fun b => (r b : ℝ≥0)) c s hcs, Finset.card_insert_of_notMem hcs]
      refine hR.mono _ _ _ _ _ _ _ _ h₂ (le_of_eq ?_) le_rfl (le_of_eq ?_)
      · push_cast
        ring
      · ring
    · exact aux_le_lem_2817 _ _ (le_of_nnreal_lem_201 _ _ (hS' c (Finset.mem_insert_self c s)))
        (hS S fun b hb => hS' b (Finset.mem_insert_of_mem hb))

private theorem nnreal_sum_le_lem_8 {ι : Type} {dep : ι → ℕ} {n : ℕ} (N : ℕ)
    (t : aux_sym_788 dep → ℝ≥0) (α : AuxStruct196 dep) :
    ∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
      (G.wt dep 0 (fun b => ((⌊(N : ℝ) * t b⌋₊ : ℕ) : ℝ≥0)) (α, j) : ℝ)| ≤ 1 := by
  classical
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) (sum_le_lem_257 n (G.aux_sym_788.aux_decl_404 α.1))
  obtain ⟨β, aux_sym_5987⟩ := α
  simp only [G.wt, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  split_ifs with hj hb
  · have h₀ : 0 ≤ (N : ℝ) * t β := by positivity
    have h₁ := Nat.floor_le h₀
    have h₂ := Nat.lt_floor_add_one ((N : ℝ) * t β)
    push_cast
    rw [abs_le]
    constructor <;> linarith
  · simp
  · simp

theorem aux_lem_22792 : auxDef_7739 := by
  intro aux_sym_6040 aux_sym_9492 aux_sym_9045 aux_sym_9893 aux_sym_7655 aux_sym_4745 A n ι _ _ K dep τ a hN hS V t ht
  have h_step_18731 := aux_sym_9492 K dep τ hN hS
  have hR : NnrealStruct5 K a.F (K.aux_sym_6674 (AuxStruct196 dep)) := aux_sym_9045 K hN a.F (K.aux_sym_6674 (AuxStruct196 dep))
  have hw : ∀ P, AuxNs6901 P (K.aux_sym_6674 (AuxStruct196 dep)) := ((aux_sym_9893 K).1 (AuxStruct196 dep)).frame
  have h_step_10881 : Fintype.card (AuxStruct196 dep) ≤ K.Q ^ 15 := h_step_18731.card.2.2
  have h_step_8340 : Fintype.card (aux_sym_788 dep) ≤ K.Q ^ 15 := by
    have h := h_step_10881
    rw [Fintype.card_prod, Fintype.card_bool] at h
    omega
  set N : ℕ := K.Q ^ 20 with h_step_50861
  have hN1 : 1 ≤ N := hN.aux_le_lem_971 20
  have h_step_7190 : (0 : ℝ) < N := by exact_mod_cast hN1
  have h_step_36739 : N + 2 ≤ K.Q ^ 21 := by
    have h₁ := hN.aux_le_lem_7539 (i := 20) (j := 21) (by norm_num)
    omega
  have h_step_33149 : (Fintype.card (aux_sym_788 dep) + 1) * (N + 2) ≤ K.Q ^ 59 := by
    have h₁ : Fintype.card (aux_sym_788 dep) + 1 ≤ K.Q ^ 16 := by
      have := hN.aux_le_lem_7539 (i := 15) (j := 16) (by norm_num)
      have := hN.aux_le_lem_971 15
      omega
    calc (Fintype.card (aux_sym_788 dep) + 1) * (N + 2) ≤ K.Q ^ 16 * K.Q ^ 21 := Nat.mul_le_mul h₁ h_step_36739
      _ = K.Q ^ 37 := by rw [← pow_add]
      _ ≤ K.Q ^ 59 := Nat.pow_le_pow_right (by have := hN.fld_374; omega) (by norm_num)
  have h_step_42612 : Fintype.card (aux_sym_788 dep) * (N + 2) ≤ K.Q ^ 60 :=
    (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans
      (h_step_33149.trans (Nat.pow_le_pow_right (by have := hN.fld_374; omega) (by norm_num)))
  let r : aux_sym_788 dep → ℕ := fun b => ⌊(N : ℝ) * t b⌋₊
  have hr : ∀ b, r b ≤ N := fun b => by
    have h : ((r b : ℕ) : ℝ) ≤ N :=
      (Nat.floor_le (by positivity)).trans
        (mul_le_of_le_one_right h_step_7190.le (by exact_mod_cast ht b))
    exact_mod_cast h
  have hx : ∀ b, K.aux_sym_8586 a.F (K.aux_sym_6674 (AuxStruct196 dep)) (G.wt dep 0 (Pi.single b 1)) (V.x 0 (Pi.single b 1))
      (K.aux_sym_5656 60) 100 1 := fun b =>
    (V.rep 0 (Pi.single b 1) fun β => ⟨by simp, by by_cases h : β = b <;> simp [h]⟩).2.1
  obtain ⟨y, hy, aux_sym_5024⟩ := nnreal_card_le_of_finset_lem hR hw (fun b => V.x 0 (Pi.single b 1)) r N
    (K.aux_sym_5656 60) (hN.aux_lt_lem_457 60).le hx hr Finset.univ (by rw [Finset.card_univ]; exact h_step_42612)
  refine ⟨(N : ℝ≥0)⁻¹ • y, ?_, fun S hS' => ?_⟩
  ·
    have hxt : K.aux_sym_8586 a.F (K.aux_sym_6674 (AuxStruct196 dep)) (G.wt dep 0 t) (V.x 0 t) (K.aux_sym_5656 60) 100 1 :=
      (V.rep 0 t fun β => ⟨by simp, ht β⟩).2.1
    have h_step_21100 := hR.smul _ _ _ _ _ N hxt
    have aux_sym_425 : K.S.AuxStruct302 a.F ((10 : ℕ) * K.π) :=
      ((aux_sym_7655 K hN).2 a.F a.aux_sym_10777 a.aux_sym_662 h_step_10881).1 (fun α => (a.size α).2) 10 (by norm_num)
    have hd := (aux_sym_4745 K hN a.F _ _ _ _ _ _ _ _ _ _ _ aux_sym_425 h_step_21100 hy (by norm_num) (by norm_num)
      (by rw [Finset.card_univ]; nlinarith)).1
    have hdist := (abs_sub_le_iff.1 hd).1
    have hgd := (aux_sym_6040 K.S ((N : ℝ≥0) • G.wt dep 0 t)
      (G.wt dep 0 fun b => if b ∈ Finset.univ then (r b : ℝ≥0) else 0)).1
    simp only [Finset.mem_univ, ite_true] at hgd
    have hsum : ∑ α : AuxStruct196 dep, (∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
        (G.wt dep 0 (fun b => ((⌊(N : ℝ) * t b⌋₊ : ℕ) : ℝ≥0)) (α, j) : ℝ)|) ^ 2 ≤ K.Q ^ 15 := by
      refine le_trans (Finset.sum_le_sum fun α _ =>
        pow_le_one₀ (Finset.sum_nonneg fun j _ => abs_nonneg _)
        (nnreal_sum_le_lem_8 N t α)) ?_
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      exact_mod_cast h_step_10881
    set u := K.aux_sym_5656 10 with hu
    have hu1 : 1 ≤ u := hN.aux_le_lem_8983 (by norm_num)
    have aux_sym_6910 : K.lam = (K.Q : ℝ) ^ 10 * u := by
      rw [hN.aux_eq_lem_9808 (a := 10) (i := 0) (j := 10) rfl, aux_sym_190.AuxNs2514.aux_eq_lem_16061]
    have h_step_16381 : aux_sym_1573 K.S ((N : ℝ≥0) • G.wt dep 0 t) (G.wt dep 0 fun b => (r b : ℝ≥0)) ≤
        (K.Q : ℝ) ^ 18 * u := by
      have hM : 0 ≤ (K.Q : ℝ) ^ 18 * u := by positivity
      have hsq : aux_sym_1573 K.S ((N : ℝ≥0) • G.wt dep 0 t) (G.wt dep 0 fun b => (r b : ℝ≥0)) ^ 2 ≤
          ((K.Q : ℝ) ^ 18 * u) ^ 2 := by
        refine hgd.trans ?_
        have hk := hN.aux_le_lem_1047
        have h₁ : (n : ℝ) * K.S.κ * ∑ α : AuxStruct196 dep,
            (∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
            (G.wt dep 0 (fun b => ((⌊(N : ℝ) * t b⌋₊ : ℕ) : ℝ≥0)) (α, j) : ℝ)|) ^ 2 ≤
            2 / 5 * K.Q * K.lam ^ 2 * (K.Q : ℝ) ^ 15 :=
          mul_le_mul hk hsum (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        refine h₁.trans ?_
        rw [aux_sym_6910]
        have hQ := hN.aux_lt_lem_1298
        have : 2 / 5 * (K.Q : ℝ) * ((K.Q : ℝ) ^ 10 * u) ^ 2 * (K.Q : ℝ) ^ 15 =
            2 / 5 * ((K.Q : ℝ) ^ 36 * u ^ 2) := by ring
        rw [this]
        have : ((K.Q : ℝ) ^ 18 * u) ^ 2 = (K.Q : ℝ) ^ 36 * u ^ 2 := by ring
        rw [this]
        have : 0 ≤ (K.Q : ℝ) ^ 36 * u ^ 2 := by positivity
        linarith
      exact (le_abs_self _).trans ((sq_le_sq.1 hsq).trans_eq (abs_of_nonneg hM))
    have h_step_43302 : (N : ℝ) * K.aux_sym_5656 60 = K.aux_sym_5656 40 := by
      rw [h_step_50861, Nat.cast_pow]
      exact hN.aux_eq_lem_9808 (a := 20) rfl
    have h_step_13868 : (K.Q : ℝ) ^ 15 * K.aux_sym_5656 40 = K.aux_sym_5656 25 := hN.aux_eq_lem_9808 (a := 15) rfl
    have h_step_31557 : (Fintype.card (aux_sym_788 dep) : ℝ) ≤ (K.Q : ℝ) ^ 15 := by exact_mod_cast h_step_8340
    have hE : ((Finset.univ : Finset (aux_sym_788 dep)).card : ℝ) * (N * K.aux_sym_5656 60 + 1) ≤
        K.aux_sym_5656 25 + (K.Q : ℝ) ^ 15 := by
      rw [Finset.card_univ, h_step_43302, ← h_step_13868]
      have := mul_le_mul_of_nonneg_right h_step_31557 (by linarith [hN.aux_lt_lem_457 40] : (0 : ℝ) ≤ K.aux_sym_5656 40 + 1)
      linarith
    have h_step_31637 : K.aux_sym_5656 40 ≤ u := hN.aux_le_lem_9100 (by norm_num)
    have h_step_24191 : K.aux_sym_5656 25 ≤ u := hN.aux_le_lem_9100 (by norm_num)
    have h_step_33742 : 1 ≤ (K.Q : ℝ) ^ 15 := hN.aux_le_lem_73 15
    have hA : 100 * ((K.Q : ℝ) ^ 18 * u) ≤ (K.Q : ℝ) ^ 20 * u := by
      have := hN.aux_le_lem_2126 (i := 18) (j := 20) (by norm_num)
      nlinarith
    have hB : 100 * ((K.Q : ℝ) ^ 15 * u) ≤ (K.Q : ℝ) ^ 20 * u := by
      have := hN.aux_le_lem_2126 (i := 15) (j := 20) (by norm_num)
      nlinarith
    have hC : (K.Q : ℝ) ^ 15 ≤ (K.Q : ℝ) ^ 15 * u := le_mul_of_one_le_right (by linarith) hu1
    have h_step_19628 : dist ((N : ℝ≥0) • V.x 0 t) y ≤ (K.Q : ℝ) ^ 20 * u := by
      have hD : u ≤ (K.Q : ℝ) ^ 15 * u := le_mul_of_one_le_left (by linarith) h_step_33742
      have h_step_33741 : dist ((N : ℝ≥0) • V.x 0 t) y ≤
          aux_sym_1573 K.S ((N : ℝ≥0) • G.wt dep 0 t) (G.wt dep 0 fun b => (r b : ℝ≥0)) +
          ((N : ℝ) * K.aux_sym_5656 60 + ((Finset.univ : Finset (aux_sym_788 dep)).card : ℝ) * (N * K.aux_sym_5656 60 + 1) +
            1) := by
        simp only [Finset.mem_univ, ite_true] at hdist
        linarith
      rw [h_step_43302] at h_step_33741
      rw [h_step_43302] at hE
      linarith
    have hx0 : V.x 0 t = (N : ℝ≥0)⁻¹ • ((N : ℝ≥0) • V.x 0 t) := by
      rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (by omega) : (N : ℝ≥0) ≠ 0), one_smul]
    rw [hx0, aux_sym_10020.dist_eq_of_nnreal_lem, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ h_step_7190]
    have h_step_42370 : (N : ℝ) = (K.Q : ℝ) ^ 20 := by rw [h_step_50861, Nat.cast_pow]
    rw [h_step_42370]
    exact h_step_19628
  ·
    refine le_of_nnreal_lem_201 _ _ (aux_sym_5024 S fun b _ => ?_)
    have h := hS' b
    have aux_sym_1515 : V.val ⟨0, 0, Pi.single b 1, 0⟩ =
        (V.x 0 (Pi.single b 1)).step (V.aux_sym_5807 0 (Pi.single b 1) 0) := by
      change A.aux_decl_657 (a.mv 0) _ = _
      rw [a.aux_sym_4690]
      exact A.aux_sym_47.one Unit _
    rw [aux_sym_1515] at h
    have hl : (0 : ℝ) ≤ (V.aux_sym_5807 0 (Pi.single b 1) 0 : ℝ) := by
      have := (V.aux_sym_3054 0 (Pi.single b 1) 0).1
      simpa using this
    exact h.trans ((V.x 0 (Pi.single b 1)).anti hl)

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
