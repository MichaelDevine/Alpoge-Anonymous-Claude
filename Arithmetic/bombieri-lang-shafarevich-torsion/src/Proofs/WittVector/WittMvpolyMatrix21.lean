import Proofs.WittVector.WittMvpolyMatrix30

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536 wittMvpolyRingHomDef aux_sym_8070)
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362)
open Fintype (card)

namespace AuxNs3601

section Graded
variable {A ι : Type} [CommRing A] {Φ : ℕ → AddSubgroup A}

private def mvpolyCoeffDef_15 (Φ : ℕ → AddSubgroup A) (e : ℕ) (q : MvPolynomial ι A) : Prop :=
  ∀ a, q.coeff a ∈ Φ e

private theorem of_mvpoly_lem_111 (hmono : Monotone Φ) {e e' : ℕ} (h : e ≤ e')
    {q : MvPolynomial ι A} (hq : mvpolyCoeffDef_15 Φ e q) : mvpolyCoeffDef_15 Φ e' q :=
  fun a => hmono h (hq a)

private theorem mvpoly_lem_223 {e : ℕ} {r : A} (hr : r ∈ Φ e) :
    mvpolyCoeffDef_15 Φ e (C r : MvPolynomial ι A) := by
  intro a
  classical
  rw [coeff_C]
  split_ifs
  · exact hr
  · exact zero_mem _

private theorem mvpoly_lem_96 (hmono : Monotone Φ) (aux_sym_3753 : (1 : A) ∈ Φ 0) (e : ℕ)
    (l : ι) : mvpolyCoeffDef_15 Φ e (X l : MvPolynomial ι A) := by
  classical
  intro a
  rw [coeff_X]
  split_ifs
  · exact hmono (Nat.zero_le e) aux_sym_3753
  · exact zero_mem _

private theorem of_mvpoly_lem_388 {e : ℕ} {q r : MvPolynomial ι A} (hq : mvpolyCoeffDef_15 Φ e q)
    (hr : mvpolyCoeffDef_15 Φ e r) : mvpolyCoeffDef_15 Φ e (q + r) :=
  fun a => by simpa using add_mem (hq a) (hr a)

private theorem of_mvpoly_lem_463 {e : ℕ} {q r : MvPolynomial ι A} (hq : mvpolyCoeffDef_15 Φ e q)
    (hr : mvpolyCoeffDef_15 Φ e r) : mvpolyCoeffDef_15 Φ e (q - r) :=
  fun a => by rw [coeff_sub]; exact sub_mem (hq a) (hr a)

private theorem sum_mem_of_mvpoly_finset_lem_12 {e : ℕ} {β : Type} (s : Finset β) (f : β → MvPolynomial ι A)
    (h : ∀ b ∈ s, mvpolyCoeffDef_15 Φ e (f b)) : mvpolyCoeffDef_15 Φ e (∑ b ∈ s, f b) :=
  fun a => by rw [coeff_sum]; exact sum_mem fun b hb => h b hb a

private theorem of_mvpoly_lem_205 (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b))
    {e e' : ℕ} {q r : MvPolynomial ι A} (hq : mvpolyCoeffDef_15 Φ e q) (hr : mvpolyCoeffDef_15 Φ e' r) :
    mvpolyCoeffDef_15 Φ (e + e') (q * r) := by
  classical
  intro a
  rw [coeff_mul]
  exact sum_mem fun u _ => hmul _ _ _ _ (hq _) (hr _)

private theorem mvpoly_lem_281 (aux_sym_3753 : (1 : A) ∈ Φ 0) : mvpolyCoeffDef_15 Φ 0 (1 : MvPolynomial ι A) := by
  rw [← C_1]
  exact mvpoly_lem_223 aux_sym_3753

private theorem of_mvpoly_lem_455 (aux_sym_3753 : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b)) {e : ℕ}
    {q : MvPolynomial ι A} (hq : mvpolyCoeffDef_15 Φ e q) (n : ℕ) : mvpolyCoeffDef_15 Φ (n * e) (q ^ n) := by
  induction n with
  | zero => simpa using mvpoly_lem_281 aux_sym_3753
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact of_mvpoly_lem_205 hmul ih hq

private theorem sum_prod_mem_of_mvpoly_lem_9 (aux_sym_3753 : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b))
    {β : Type}
    (s : Finset β) (f : β → MvPolynomial ι A) (d : β → ℕ)
    (h : ∀ b ∈ s, mvpolyCoeffDef_15 Φ (d b) (f b)) :
    mvpolyCoeffDef_15 Φ (∑ b ∈ s, d b) (∏ b ∈ s, f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvpoly_lem_281 aux_sym_3753
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.sum_insert hb]
    exact of_mvpoly_lem_205 hmul (h b (Finset.mem_insert_self b s))
      (ih fun b' hb' => h b' (Finset.mem_insert_of_mem hb'))

private theorem sum_prod_mem_of_finset_lem_50 (aux_sym_3753 : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b))
    {β : Type}
    (s : Finset β) (f : β → A) (d : β → ℕ) (h : ∀ b ∈ s, f b ∈ Φ (d b)) :
    ∏ b ∈ s, f b ∈ Φ (∑ b ∈ s, d b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_sym_3753
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.sum_insert hb]
    exact hmul _ _ _ _ (h b (Finset.mem_insert_self b s))
      (ih fun b' hb' => h b' (Finset.mem_insert_of_mem hb'))

private theorem det_lem_55 (aux_sym_3753 : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b))
    [Fintype ι] [DecidableEq ι]
    (N : Matrix ι ι A) {e : ℕ} (h : ∀ i j, N i j ∈ Φ e) : N.det ∈ Φ (card ι * e) := by
  rw [Matrix.det_apply]
  refine sum_mem fun τ _ => ?_
  rw [Units.smul_def]
  refine zsmul_mem ?_ _
  have := sum_prod_mem_of_finset_lem_50 aux_sym_3753 hmul Finset.univ (fun i => N (τ i) i) (fun _ => e) fun i _ => h _ _
  simpa [Finset.sum_const, Finset.card_univ] using this

private theorem matrix_card_mem_lem (hmono : Monotone Φ) (aux_sym_3753 : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b))
    [Fintype ι] [DecidableEq ι]
    (N : Matrix ι ι A) {e : ℕ} (h : ∀ i j, N i j ∈ Φ e) (i j : ι) :
    N.adjugate i j ∈ Φ (card ι * e) := by
  rw [Matrix.adjugate_apply]
  refine det_lem_55 aux_sym_3753 hmul _ fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · exact hmono (Nat.zero_le e) aux_sym_3753
    · exact zero_mem _
  · exact h a b

end Graded

section Expansion
variable {A ι : Type} [CommRing A] (x : ι → A)

private theorem coeff_eq_of_mvpoly_lem_19 (P : MvPolynomial ι A) (a : A) (n : ι) (m : ι →₀ ℕ) :
    (P * (C a + X n)).coeff m = P.coeff m * a + (P * X n).coeff m := by
  have h1 : (P * C a).coeff m = P.coeff m * a := by rw [mul_comm, coeff_C_mul, mul_comm]
  rw [mul_add]
  simp [h1]

private theorem coeff_aeval_eq_of_mvpoly_lem_22 (F : MvPolynomial ι A) :
    (aeval (fun l => C (x l) + X l) F).coeff 0 = eval x F := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, map_add, ← hf, ← hg]; simp
  | mul_X f n hf =>
    rw [map_mul, aeval_X, coeff_eq_of_mvpoly_lem_19, hf, coeff_mul_X']
    simp [mul_comm]

private theorem mvpoly_coeff_eq_lem_42 (j : ι) (F : MvPolynomial ι A) :
    (aeval (fun l => C (x l) + X l) F).coeff (Finsupp.single j 1) = eval x (pderiv j F) := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a =>
    have aux_sym_8036 : (0 : ι →₀ ℕ) ≠ Finsupp.single j 1 :=
      (Finsupp.single_ne_zero.mpr one_ne_zero).symm
    simp [coeff_C, aux_sym_8036]
  | add f g hf hg => rw [map_add, map_add, map_add, ← hf, ← hg]; simp
  | mul_X f n hf =>
    have hsum : ((aeval fun l => C (x l) + X l) f * (C (x n) + X n)).coeff (Finsupp.single j 1) =
        ((aeval fun l => C (x l) + X l) f).coeff (Finsupp.single j 1) * x n +
          ((aeval fun l => C (x l) + X l) f * X n).coeff (Finsupp.single j 1) := by
      exact coeff_eq_of_mvpoly_lem_19 _ _ _ _
    rw [map_mul, aeval_X, hsum, hf, coeff_mul_X', pderiv_mul, map_add, map_mul, map_mul, eval_X]
    by_cases hn : n = j
    · subst hn
      simp only [Finsupp.mem_support_iff, Finsupp.single_eq_same, ne_eq, one_ne_zero,
        not_false_eq_true, ↓reduceIte, tsub_self]
      rw [coeff_aeval_eq_of_mvpoly_lem_22, pderiv_X_self, map_one, mul_one]
    · have hn' : n ∉ (Finsupp.single j 1).support := by simp [hn]
      simp only [hn', ↓reduceIte]
      rw [pderiv_X_of_ne hn, map_zero, mul_zero, add_zero]

private theorem aeval_of_mvpoly_coeff_lem {Φ : ℕ → AddSubgroup A}
    (hmono : Monotone Φ) (aux_sym_3753 : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b)) {c k : ℕ}
    (hx : ∀ l, x l ∈ Φ c) (F : MvPolynomial ι A) (hF : ∀ a, F.coeff a ∈ Φ 0)
    (aux_sym_8921 : ∀ b ∈ F.support, (b.sum fun _ e => e) ≤ k) :
    mvpolyCoeffDef_15 Φ (c * k) (aeval (fun l => C (x l) + X l) F) := by
  classical
  have hl : ∀ l, mvpolyCoeffDef_15 Φ c (C (x l) + X l : MvPolynomial ι A) :=
    fun l => of_mvpoly_lem_388 (mvpoly_lem_223 (hx l)) (mvpoly_lem_96 hmono aux_sym_3753 c l)
  rw [F.as_sum, map_sum]
  refine sum_mem_of_mvpoly_finset_lem_12 _ _ fun b hb => ?_
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
  have aux_sym_8200 := sum_prod_mem_of_mvpoly_lem_9 aux_sym_3753 hmul b.support (fun i => (C (x i) + X i) ^ b i)
    (fun i => b i * c) fun i _ => of_mvpoly_lem_455 aux_sym_3753 hmul (hl i) _
  have hsum : ∑ i ∈ b.support, b i * c ≤ c * k := by
    rw [← Finset.sum_mul, mul_comm]
    exact Nat.mul_le_mul_left _ (aux_sym_8921 b hb)
  exact of_mvpoly_lem_111 hmono (by omega) (of_mvpoly_lem_205 hmul (mvpoly_lem_223 (hF b)) aux_sym_8200)

end Expansion

private theorem of_witt_lem_48 {p : ℕ} {K S η : Type} [Field K] [CommRing S]
    [Algebra K S] {n : ℕ} {w : η → WittVector p S} (hmono : Monotone (submoduleDef_114 p K n w))
    {c c' : ℝ} (h : c ≤ c') {a : WittVector p S} (ha : AuxNs1362 p K n w c a) :
    AuxNs1362 p K n w c' a :=
  fun j hj => hmono (by gcongr) (ha j hj)

private def wittPrimeDef_12 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {S η : Type} [CommRing S]
    [Algebra K S] (n : ℕ) (w : η → WittVector p S) (hmono : Monotone (submoduleDef_114 p K n w))
    (aux_sym_6647 : AuxNs1362 p K n w 0 0)
    (aux_sym_1264 : ∀ (c : ℕ) a b, AuxNs1362 p K n w c a → AuxNs1362 p K n w c b →
      AuxNs1362 p K n w c (a + b) ∧ AuxNs1362 p K n w c (-a)) (e : ℕ) :
    AddSubgroup (WittVector p S) where
  carrier := {a | AuxNs1362 p K n w e a}
  add_mem' ha hb := (aux_sym_1264 e _ _ ha hb).1
  zero_mem' := of_witt_lem_48 hmono (Nat.cast_nonneg e) aux_sym_6647
  neg_mem' ha := (aux_sym_1264 e _ _ ha ha).2

private theorem aux_sym_2108 (c k : ℕ) : 3 * (c + c * k + k * (c * k)) ≤ (c + k + 2) ^ 4 := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  · have h3 : 3 ≤ c + k + 2 := by omega
    have hc1 : c ≤ c + k + 2 := by omega
    have hk : (k + 1) ^ 2 ≤ (c + k + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    calc 3 * (c + c * k + k * (c * k)) ≤ 3 * c * (k + 1) ^ 2 := by nlinarith [Nat.zero_le (c * k)]
      _ ≤ (c + k + 2) * (c + k + 2) * (c + k + 2) ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul h3 hc1) hk
      _ = (c + k + 2) ^ 4 := by ring

end AuxNs3601

open AuxNs3601 in
theorem aux_lem_6691 : AuxNs3601 := by
  intro h_step_26873 hinv p _ m c k T K S σ ν η _ _ _ _ _ _ _ _ ρ x w hcard hρ hx aux_sym_5952
  obtain ⟨h_step_53192, h_step_12358, -, -, hint, h_step_1758, h_step_38317, -⟩ := h_step_26873 p K (m + 1) η S w
  have aux_sym_6647 : AuxNs1362 p K (m + 1) w 0 0 := by simpa using hint 0
  let Φ := wittPrimeDef_12 p K (m + 1) w h_step_53192 aux_sym_6647 h_step_1758
  have hmono : Monotone Φ := fun a b hab y hy =>
    of_witt_lem_48 h_step_53192 (by exact_mod_cast hab) hy
  have aux_sym_3753 : (1 : WittVector p S) ∈ Φ 0 := by
    change AuxNs1362 p K (m + 1) w ((0 : ℕ) : ℝ) 1
    simpa using hint 1
  have hmul : ∀ a b (y z : WittVector p S), y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b) :=
    fun a b y z hy hz => h_step_38317 a b y z hy hz
  have hx' : ∀ l, x l ∈ Φ c := hx
  have hconst : ∀ r : WittVector p K, WittVector.map (algebraMap K S) r ∈ Φ 0 := by
    intro r
    change AuxNs1362 p K (m + 1) w ((0 : ℕ) : ℝ) _
    intro j _
    rw [WittVector.map_coeff, Algebra.algebraMap_eq_smul_one]
    have := Submodule.smul_mem _ (r.coeff j) h_step_12358
    simpa using this
  let F : ν → MvPolynomial (σ ⊕ ν) (WittVector p S) :=
    fun i => MvPolynomial.map (WittVector.map (algebraMap K S)) (ρ i)
  have aux_sym_4200 : ∀ i, mvpolyCoeffDef_15 Φ (c * k) (aeval (fun l => C (x l) + X l) (F i)) := by
    intro i
    refine aeval_of_mvpoly_coeff_lem x hmono aux_sym_3753 hmul hx' (F i) (fun a => ?_) fun b hb => ?_
    · rw [coeff_map]
      exact hconst _
    · exact (le_totalDegree (support_map_subset _ _ hb)).trans (hρ i)
  have aux_sym_1515 : ∀ i, wittMvpolyRingHomDef p K x (ρ i) = (aeval (fun l => C (x l) + X l) (F i)).coeff 0 := by
    intro i
    rw [coeff_aeval_eq_of_mvpoly_lem_22, eval_map]
    rfl
  have h0 : ∀ l, (wittMvpolyAlgHomDef p ρ x l).coeff 0 = 0 ∧
      mvpolyCoeffDef_15 Φ (c * k) (wittMvpolyAlgHomDef p ρ x l) := by
    rintro (s | i)
    · exact ⟨coeff_zero_X _, mvpoly_lem_96 hmono aux_sym_3753 _ _⟩
    · refine ⟨?_, ?_⟩
      · simp only [wittMvpolyAlgHomDef, Sum.elim_inr, coeff_sub, coeff_C, ↓reduceIte]
        rw [aux_sym_1515 i, sub_self]
      · simp only [wittMvpolyAlgHomDef, Sum.elim_inr]
        refine of_mvpoly_lem_463 (aux_sym_4200 i) (mvpoly_lem_223 ?_)
        rw [aux_sym_1515 i]
        exact aux_sym_4200 i 0
  let M : Matrix (σ ⊕ ν) (σ ⊕ ν) (WittVector p S) :=
    Matrix.of fun i j => (wittMvpolyAlgHomDef p ρ x i).coeff (Finsupp.single j 1)
  have hM : ∀ i j, M i j ∈ Φ (c * k) := fun i j => (h0 i).2 _
  have aux_sym_6395 : M.det = wittMvpolyRingHomDef p K x (aux_sym_343 ρ) := by
    have h_step_11541 : M.toBlocks₁₁ = 1 := by
      ext s s'
      simp [M, wittMvpolyAlgHomDef, Matrix.toBlocks₁₁, Matrix.one_apply, coeff_X,
        Finsupp.single_left_inj one_ne_zero]
    have h12 : M.toBlocks₁₂ = 0 := by
      ext s i
      simp [M, wittMvpolyAlgHomDef, Matrix.toBlocks₁₂, coeff_X,
        Finsupp.single_left_inj one_ne_zero]
    have h_step_11716 : M.toBlocks₂₂ =
        (wittMvpolyRingHomDef p K x).mapMatrix (Matrix.of fun i j => pderiv (Sum.inr j) (ρ i)) := by
      ext i j
      simp only [M, wittMvpolyAlgHomDef, Matrix.toBlocks₂₂, Matrix.of_apply, Sum.elim_inr,
        coeff_sub, coeff_C, RingHom.mapMatrix_apply, Matrix.map_apply]
      have aux_sym_8036 : (0 : σ ⊕ ν →₀ ℕ) ≠ Finsupp.single (Sum.inr j) 1 :=
        (Finsupp.single_ne_zero.mpr one_ne_zero).symm
      simp only [aux_sym_8036, ↓reduceIte, sub_zero]
      rw [mvpoly_coeff_eq_lem_42, pderiv_map, eval_map]
      rfl
    rw [← Matrix.fromBlocks_toBlocks M, h_step_11541, h12, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_one, one_mul, h_step_11716, ← RingHom.map_det]
    rfl
  obtain ⟨a', ha', h_step_17511⟩ := aux_sym_5952.2
  let B : Matrix (σ ⊕ ν) (σ ⊕ ν) (WittVector p S) := a' • M.adjugate
  have hB : ∀ i j, B i j ∈ Φ (c + c * k + k * (c * k)) := by
    intro i j
    have := hmul _ _ _ _ h_step_17511 (matrix_card_mem_lem hmono aux_sym_3753 hmul M hM i j)
    exact hmono (Nat.add_le_add (Nat.le_add_right c (c * k)) (Nat.mul_le_mul_right _ hcard)) this
  have h_step_18645 : B * M = 1 := by
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, aux_sym_6395, mul_comm a', ha', one_smul]
  obtain ⟨g, hg⟩ := hinv (WittVector p S) (σ ⊕ ν) Φ (c + c * k + k * (c * k)) T
    (wittMvpolyAlgHomDef p ρ x) B hmono aux_sym_3753 hmul
    (fun l => ⟨(h0 l).1, fun a => hmono ((Nat.le_add_left _ c).trans (Nat.le_add_right _ _))
      ((h0 l).2 a)⟩) hB h_step_18645
  refine ⟨g, fun l => ⟨(hg l).1, fun a => ?_, (hg l).2.2.1, (hg l).2.2.2⟩⟩
  exact hmono (Nat.mul_le_mul_right _ (aux_sym_2108 c k)) ((hg l).2.1 a)

end aux_sym_5167.AuxNs1036
