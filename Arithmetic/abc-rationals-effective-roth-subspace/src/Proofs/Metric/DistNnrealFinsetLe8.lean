import Proofs.Finset.NnrealFinsetCardLe16
import Proofs.Metric.DistExpNnreal
import Proofs.Measure.MeasureTendstoEventuallyLe5

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4781.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

private theorem le_of_nnreal_lem_201 {L : Type*} [aux_sym_7861 L] (c : ℝ≥0) (x : aux_sym_6440 L) {S : L}
    (h : S ≤ x.step 0) : S ≤ (c • x).step 0 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_6440.aux_sym_8603]
  · rwa [aux_sym_6440.aux_sym_10291 hc, zero_div]

private theorem aux_le_lem_2817 {L : Type*} [aux_sym_7861 L] (x y : aux_sym_6440 L) {S : L}
    (hx : S ≤ x.step 0) (hy : S ≤ y.step 0) : S ≤ (x ⊞₂ y).step 0 := by
  simpa using (le_inf hx hy).trans (aux_sym_6440.aux_le_lem_5322 x y 0 0)

private theorem sum_le_lem_257 (n c : ℕ) :
    ∑ j : Fin n, (if (j : ℕ) = c then (1 : ℝ) else 0) ≤ 1 := by
  rw [Finset.sum_boole]
  have h : (Finset.univ.filter fun j : Fin n => (j : ℕ) = c).card ≤ 1 :=
    Finset.card_le_one.2 fun i hi j hj =>
      Fin.ext ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm)
  exact_mod_cast h

variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {ι : Type}

private theorem mem_of_nnreal_finset_lem_2 [DecidableEq ι] {dep : ι → ℕ} (r : aux_sym_788 dep → ℝ≥0) (c : aux_sym_788 dep)
    (s : Finset (aux_sym_788 dep)) (hc : c ∉ s) :
    G.wt (n := n) dep 0 (fun b => if b ∈ insert c s then r b else 0) =
      r c • G.wt (n := n) dep 0 (Pi.single c 1) +
        G.wt (n := n) dep 0 (fun b => if b ∈ s then r b else 0) := by
  funext ⟨⟨β, aux_sym_5987⟩, j⟩
  by_cases hβ : β = c
  · subst hβ
    simp only [G.wt, Finset.mem_insert, true_or, ite_true, hc, ite_false, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, Pi.zero_apply]
    split_ifs <;> simp
  · simp only [G.wt, Finset.mem_insert, hβ, false_or, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, ite_false, Pi.zero_apply]
    split_ifs <;> simp

private theorem nnreal_card_le_of_finset_lem_2 [DecidableEq ι] {K : AuxNs3387 d n}
    {dep : ι → ℕ} [Fintype (aux_sym_788 dep)] (h : K.AuxNs6394) (Z : AuxStruct196 dep → auxDef_3536) (x : aux_sym_788 dep →
        A.M.F)
    (r : aux_sym_788 dep → ℕ) (N : ℕ) {e : ℝ} (he : 0 ≤ e)
    (hx : ∀ b, K.AuxNs6121 Z (G.wt dep 0 (Pi.single b 1)) (x b) e 100 1)
    (hr : ∀ b, r b ≤ N) (s : Finset (aux_sym_788 dep)) (hc : s.card * (N + 2) ≤ K.Q ^ 60) :
    ∃ y : A.M.F, K.AuxNs6121 Z (G.wt dep 0 fun b => if b ∈ s then (r b : ℝ≥0) else 0) y
        (s.card * (N * e + 1)) 100 (s.card * (N + 2)) ∧
      ∀ S : A.M.Sub Unit, (∀ b ∈ s, S ≤ (x b).step 0) → S ≤ y.step 0 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_, fun S _ => by simp [aux_sym_6440.aux_sym_8603]⟩
    have hw : (G.wt (n := n) dep 0 fun _ => (0 : ℝ≥0)) = 0 := by
      funext q
      simp [G.wt]
    simpa [hw] using AuxNs3387.aux_lem_907 h Z 100
  | @insert c s hcs ih =>
    rw [Finset.card_insert_of_notMem hcs] at hc
    obtain ⟨y, hy, hS⟩ := ih (by nlinarith)
    have h₁ : K.AuxNs6121 Z ((r c : ℝ≥0) • G.wt dep 0 (Pi.single c 1)) ((r c : ℝ≥0) • x c)
        (N * e) 100 (N + 1) :=
      ((hx c).aux_lem_143 h (r c)).mono h (by gcongr; exact_mod_cast hr c) le_rfl (by simpa using hr c)
    have hle : N + 1 + s.card * (N + 2) ≤ K.Q ^ 60 := by nlinarith
    refine ⟨(r c : ℝ≥0) • x c ⊞₂ y, ?_, fun S hS' => ?_⟩
    · rw [mem_of_nnreal_finset_lem_2 (fun b => (r b : ℝ≥0)) c s hcs, Finset.card_insert_of_notMem hcs]
      refine (h₁.aux_sym_5842 h hy hle).mono h (le_of_eq ?_) le_rfl (le_of_eq ?_)
      · push_cast
        ring
      · ring
    · exact aux_le_lem_2817 _ _ (le_of_nnreal_lem_201 _ _ (hS' c (Finset.mem_insert_self c s)))
        (hS S fun b hb => hS' b (Finset.mem_insert_of_mem hb))

private theorem nnreal_sum_le_lem_8 {dep : ι → ℕ} (N : ℕ) (t : aux_sym_788 dep → ℝ≥0)
    (α : AuxStruct196 dep) :
    ∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
      (G.wt dep 0 (fun b => ((⌊(N : ℝ) * t b⌋₊ : ℕ) : ℝ≥0)) (α, j) : ℝ)| ≤ 1 := by
  refine (Finset.sum_le_sum fun j _ => ?_).trans (sum_le_lem_257 n (G.aux_sym_788.aux_decl_404 α.1))
  obtain ⟨β, aux_sym_5987⟩ := α
  simp only [G.wt, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  split_ifs
  · have h₁ := Nat.floor_le (by positivity : (0 : ℝ) ≤ N * t β)
    have h₂ := Nat.lt_floor_add_one ((N : ℝ) * t β)
    push_cast
    rw [abs_le]
    constructor <;> linarith
  all_goals simp

namespace AuxNs97.AuxNs117
variable [Fintype ι] [DecidableEq ι] {K : AuxNs3387 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  {a : AuxNs97 K dep τ} (V : a.AuxNs117)

theorem dist_le_of_nnreal_lem_34 (h : K.AuxNs6394) (hs : NnrealCardStruct K dep τ) (t : aux_sym_788 dep → ℝ≥0)
    (ht : ∀ β, t β ≤ 1) :
    ∃ x' : A.M.F, dist (V.rep 0 t) x' ≤ K.auxDef_10380 10 ∧
      ∀ S : A.M.Sub Unit, (∀ β, S ≤ V.auxDef_2123 ⟨0, 0, Pi.single β 1, 0⟩) → S ≤ x'.step 0 := by
  have hQ := h.fld_374
  have h_step_10881 : Fintype.card (AuxStruct196 dep) ≤ K.Q ^ 15 := (card_le_lem_233 h hs).2.2
  have h_step_8340 : Fintype.card (aux_sym_788 dep) ≤ K.Q ^ 15 := by
    rw [Fintype.card_prod, Fintype.card_bool] at h_step_10881
    omega
  set N : ℕ := K.Q ^ 20 with hN
  have hN1 : 1 ≤ N := h.aux_le_lem_542 20
  have h_step_7190 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hc : (Fintype.card (aux_sym_788 dep) + 1) * (N + 2) ≤ K.Q ^ 59 := by
    have h_step_17156 := h.aux_le_lem_8804 (i := 15) (j := 16) (by norm_num)
    have h21 := h.aux_le_lem_8804 (i := 20) (j := 21) (by norm_num)
    have h_step_8262 := h.aux_le_lem_542 15
    calc _ ≤ K.Q ^ 16 * K.Q ^ 21 := Nat.mul_le_mul (by omega) (by omega)
      _ = K.Q ^ 37 := by rw [← pow_add]
      _ ≤ K.Q ^ 59 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_step_42612 : (Finset.univ : Finset (aux_sym_788 dep)).card * (N + 2) ≤ K.Q ^ 60 := by
    have := Nat.pow_le_pow_right (n := K.Q) (by omega) (show 59 ≤ 60 by norm_num)
    rw [Finset.card_univ]
    nlinarith
  let r : aux_sym_788 dep → ℕ := fun b => ⌊(N : ℝ) * t b⌋₊
  have hr : ∀ b, r b ≤ N := fun b =>
    Nat.floor_le_of_le (mul_le_of_le_one_right h_step_7190.le (by exact_mod_cast ht b))
  have hx : ∀ b, K.AuxNs6121 a.frame (G.wt dep 0 (Pi.single b 1)) (V.rep 0 (Pi.single b 1))
      (K.auxDef_10380 60) 100 1 := fun b =>
    (V.rep_spec 0 _ fun β => ⟨by simp, by rw [Pi.single_apply]; split_ifs <;> simp⟩).2.1
  obtain ⟨y, hy, aux_sym_5024⟩ := nnreal_card_le_of_finset_lem_2 h a.frame
    (fun b => V.rep 0 (Pi.single b 1)) r N (h.aux_lt_lem_1327 60).le hx hr Finset.univ h_step_42612
  simp only [Finset.mem_univ, ite_true, Finset.card_univ] at hy
  refine ⟨(N : ℝ≥0)⁻¹ • y, ?_, fun S hS => le_of_nnreal_lem_201 _ _ (aux_sym_5024 S fun b _ => ?_)⟩
  ·
    have h_step_21100 := (V.rep_spec 0 t fun β => ⟨by simp, ht β⟩).2.1.aux_lem_143 h N
    have aux_sym_425 :=
      (AuxNs3387.of_card_lem_104 (Z' := a.frame) h 1 a.aux_sym_662 (fun α => (a.size α).2) h_step_10881).2.1
    have hd := (abs_sub_le_iff.1 (h_step_21100.dist_eq_zero_of_nnreal_lem_4 h aux_sym_425 hy (by norm_num) (by norm_num)
      (by nlinarith)).1).1
    set u := K.auxDef_10380 10
    have aux_sym_6910 : K.auxDef_482 = (K.Q : ℝ) ^ 10 * u := by
      rw [h.aux_eq_lem_4604 (a := 10) (i := 0) rfl, AuxNs3387.aux_eq_lem_5984]
    have hsum : ∑ α : AuxStruct196 dep, (∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
        (G.wt dep 0 (fun b => (r b : ℝ≥0)) (α, j) : ℝ)|) ^ 2 ≤ (K.Q : ℝ) ^ 15 := by
      refine (Finset.sum_le_sum fun α _ => pow_le_one₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (nnreal_sum_le_lem_8 N t α)).trans ?_
      simpa using (show (Fintype.card (AuxStruct196 dep) : ℝ) ≤ (K.Q : ℝ) ^ 15 by exact_mod_cast h_step_10881)
    have hgd : AuxNs6801.nnrealDef_119 K.level ((N : ℝ≥0) • G.wt dep 0 t) (G.wt dep 0
        fun b => (r b : ℝ≥0)) ≤
        (K.Q : ℝ) ^ 18 * u := by
      refine (abs_le_of_sq_le_sq' ((AuxNs6801.aux_lem_16667.2.2.2.2.2.2.1 K.level _
          _).trans ?_)
        (mul_pos (h.aux_lt_lem_170 18) (h.aux_lt_lem_1327 10)).le).2
      refine (mul_le_mul h.aux_le_lem_2998 hsum (by positivity) (by positivity)).trans ?_
      rw [aux_sym_6910]
      nlinarith [h.aux_lt_lem_170 36, sq_nonneg u]
    have h_step_31637 : (N : ℝ) * K.auxDef_10380 60 = K.auxDef_10380 40 := by
      rw [hN, Nat.cast_pow]
      exact h.aux_eq_lem_4604 rfl
    have h_step_24191 : (K.Q : ℝ) ^ 15 * K.auxDef_10380 40 = K.auxDef_10380 25 := h.aux_eq_lem_4604 rfl
    have hcard : (Fintype.card (aux_sym_788 dep) : ℝ) ≤ (K.Q : ℝ) ^ 15 := by exact_mod_cast h_step_8340
    have h_step_31511 : K.auxDef_10380 40 ≤ u := h.aux_le_lem_2386 (by norm_num)
    have h_step_13419 : K.auxDef_10380 25 ≤ u := h.aux_le_lem_2386 (by norm_num)
    have hu1 : 1 ≤ u := h.aux_le_lem_8925 (by norm_num)
    have h_step_36220 := mul_le_mul_of_nonneg_right
      (h.aux_le_lem_5181 (i := 18) (j := 20) (by norm_num)) (by linarith : 0 ≤ u)
    have h_step_8262 := mul_le_mul_of_nonneg_right
      (h.aux_le_lem_5181 (i := 15) (j := 20) (by norm_num)) (by linarith : 0 ≤ u)
    have h_step_4224 : (K.Q : ℝ) ^ 15 ≤ (K.Q : ℝ) ^ 15 * u :=
      le_mul_of_one_le_right (h.aux_lt_lem_170 15).le hu1
    have h_step_45464 : u ≤ (K.Q : ℝ) ^ 15 * u := le_mul_of_one_le_left (by linarith) (h.aux_le_lem_4665 15)
    have h_step_24792 := mul_le_mul_of_nonneg_right hcard
      (by linarith [h.aux_lt_lem_1327 40] : (0 : ℝ) ≤ K.auxDef_10380 40 + 1)
    have h_step_3798 : (N : ℝ) = (K.Q : ℝ) ^ 20 := by rw [hN, Nat.cast_pow]
    have hdist : dist ((N : ℝ≥0) • V.rep 0 t) y ≤ (K.Q : ℝ) ^ 20 * u := by
      rw [h_step_31637] at hd
      linarith
    have hx0 : V.rep 0 t = (N : ℝ≥0)⁻¹ • ((N : ℝ≥0) • V.rep 0 t) := by
      rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    rw [hx0, aux_sym_10020.dist_eq_of_nnreal_lem, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ h_step_7190, h_step_3798]
    exact hdist
  ·
    have aux_sym_1515 : V.auxDef_2123 ⟨0, 0, Pi.single b 1, 0⟩ =
        (V.rep 0 (Pi.single b 1)).step (V.level 0 (Pi.single b 1) 0) := by
      change (A.act.hom (a.move 0)).app Unit _ = _
      rw [a.aux_sym_10017]
      exact A.act.one Unit _
    have hl : (0 : ℝ) ≤ V.level 0 (Pi.single b 1) 0 := by
      simpa using (V.fld_888 0 (Pi.single b 1) 0).1
    exact (aux_sym_1515 ▸ hS b).trans ((V.rep 0 (Pi.single b 1)).anti hl)

end AuxNs97.AuxNs117

end aux_sym_4781.AuxStruct286
