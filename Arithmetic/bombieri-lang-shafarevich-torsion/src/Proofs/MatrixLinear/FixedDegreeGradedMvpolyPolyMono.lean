import Proofs.WittSubspace.FixedDegreeDefsWittMvpolyPolyPart2

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166 wittMvpolyPolyDef_6 IsConvexMeasureLePred100)
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2 ArtinGaloisNs544)
open Fintype (card)

namespace MatrixLinearGradedNs2

section Graded
variable {A ι : Type} [CommRing A] {Φ : ℕ → AddSubgroup A}

private def IsMvpolyPolyMonoLePred (Φ : ℕ → AddSubgroup A) (e : ℕ) (q : MvPolynomial ι A) : Prop :=
  ∀ a, q.coeff a ∈ Φ e

private theorem matrix_linear_prop_of_mvpoly_poly_lem_158 (hmono : Monotone Φ) {e e' : ℕ} (h : e ≤ e')
    {q : MvPolynomial ι A} (hq : IsMvpolyPolyMonoLePred Φ e q) : IsMvpolyPolyMonoLePred Φ e' q :=
  fun a => hmono h (hq a)

private theorem mvpoly_poly_prop_lem_274 {e : ℕ} {r : A} (hr : r ∈ Φ e) :
    IsMvpolyPolyMonoLePred Φ e (C r : MvPolynomial ι A) := by
  intro a
  classical
  rw [coeff_C]
  split_ifs
  · exact hr
  · exact zero_mem _

private theorem mvpoly_poly_prop_of_mono_lem (hmono : Monotone Φ) (matrix_linear_le_lem_796 : (1 : A) ∈ Φ 0) (e : ℕ)
    (l : ι) : IsMvpolyPolyMonoLePred Φ e (X l : MvPolynomial ι A) := by
  classical
  intro a
  rw [coeff_X]
  split_ifs
  · exact hmono (Nat.zero_le e) matrix_linear_le_lem_796
  · exact zero_mem _

private theorem matrix_linear_prop_of_mvpoly_poly_lem_474 {e : ℕ} {q r : MvPolynomial ι A} (hq : IsMvpolyPolyMonoLePred Φ e q)
    (hr : IsMvpolyPolyMonoLePred Φ e r) : IsMvpolyPolyMonoLePred Φ e (q + r) :=
  fun a => by simpa using add_mem (hq a) (hr a)

private theorem matrix_linear_prop_of_mvpoly_poly_lem_540 {e : ℕ} {q r : MvPolynomial ι A} (hq : IsMvpolyPolyMonoLePred Φ e q)
    (hr : IsMvpolyPolyMonoLePred Φ e r) : IsMvpolyPolyMonoLePred Φ e (q - r) :=
  fun a => by rw [coeff_sub]; exact sub_mem (hq a) (hr a)

private theorem sum_mem_of_mvpoly_poly_lem_94 {e : ℕ} {β : Type} (s : Finset β) (f : β → MvPolynomial ι A)
    (h : ∀ b ∈ s, IsMvpolyPolyMonoLePred Φ e (f b)) : IsMvpolyPolyMonoLePred Φ e (∑ b ∈ s, f b) :=
  fun a => by rw [coeff_sum]; exact sum_mem fun b hb => h b hb a

private theorem matrix_linear_prop_of_mvpoly_poly_lem_266 (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b))
    {e e' : ℕ} {q r : MvPolynomial ι A} (hq : IsMvpolyPolyMonoLePred Φ e q) (hr : IsMvpolyPolyMonoLePred Φ e' r) :
    IsMvpolyPolyMonoLePred Φ (e + e') (q * r) := by
  classical
  intro a
  rw [coeff_mul]
  exact sum_mem fun u _ => hmul _ _ _ _ (hq _) (hr _)

private theorem mvpoly_poly_mem_lem_272 (matrix_linear_le_lem_796 : (1 : A) ∈ Φ 0) : IsMvpolyPolyMonoLePred Φ 0 (1 : MvPolynomial ι A) := by
  rw [← C_1]
  exact mvpoly_poly_prop_lem_274 matrix_linear_le_lem_796

private theorem matrix_linear_prop_of_mvpoly_poly_lem_528 (matrix_linear_le_lem_796 : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b)) {e : ℕ}
    {q : MvPolynomial ι A} (hq : IsMvpolyPolyMonoLePred Φ e q) (n : ℕ) : IsMvpolyPolyMonoLePred Φ (n * e) (q ^ n) := by
  induction n with
  | zero => simpa using mvpoly_poly_mem_lem_272 matrix_linear_le_lem_796
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact matrix_linear_prop_of_mvpoly_poly_lem_266 hmul ih hq

private theorem sum_prod_mem_of_mvpoly_poly_lem_22 (matrix_linear_le_lem_796 : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b))
    {β : Type}
    (s : Finset β) (f : β → MvPolynomial ι A) (d : β → ℕ)
    (h : ∀ b ∈ s, IsMvpolyPolyMonoLePred Φ (d b) (f b)) :
    IsMvpolyPolyMonoLePred Φ (∑ b ∈ s, d b) (∏ b ∈ s, f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvpoly_poly_mem_lem_272 matrix_linear_le_lem_796
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.sum_insert hb]
    exact matrix_linear_prop_of_mvpoly_poly_lem_266 hmul (h b (Finset.mem_insert_self b s))
      (ih fun b' hb' => h b' (Finset.mem_insert_of_mem hb'))

private theorem sum_prod_mem_lem_220 (matrix_linear_le_lem_796 : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b))
    {β : Type}
    (s : Finset β) (f : β → A) (d : β → ℕ) (h : ∀ b ∈ s, f b ∈ Φ (d b)) :
    ∏ b ∈ s, f b ∈ Φ (∑ b ∈ s, d b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using matrix_linear_le_lem_796
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.sum_insert hb]
    exact hmul _ _ _ _ (h b (Finset.mem_insert_self b s))
      (ih fun b' hb' => h b' (Finset.mem_insert_of_mem hb'))

private theorem det_card_mem_of_submodule_matrix_lem (matrix_linear_le_lem_796 : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b))
    [Fintype ι] [DecidableEq ι]
    (N : Matrix ι ι A) {e : ℕ} (h : ∀ i j, N i j ∈ Φ e) : N.det ∈ Φ (card ι * e) := by
  rw [Matrix.det_apply]
  refine sum_mem fun τ _ => ?_
  rw [Units.smul_def]
  refine zsmul_mem ?_ _
  have := sum_prod_mem_lem_220 matrix_linear_le_lem_796 hmul Finset.univ (fun i => N (τ i) i) (fun _ => e) fun i _ => h _ _
  simpa [Finset.sum_const, Finset.card_univ] using this

private theorem matrix_linear_mem_of_matrix_mono_lem (hmono : Monotone Φ) (matrix_linear_le_lem_796 : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b))
    [Fintype ι] [DecidableEq ι]
    (N : Matrix ι ι A) {e : ℕ} (h : ∀ i j, N i j ∈ Φ e) (i j : ι) :
    N.adjugate i j ∈ Φ (card ι * e) := by
  rw [Matrix.adjugate_apply]
  refine det_card_mem_of_submodule_matrix_lem matrix_linear_le_lem_796 hmul _ fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · exact hmono (Nat.zero_le e) matrix_linear_le_lem_796
    · exact zero_mem _
  · exact h a b

end Graded

section Expansion
variable {A ι : Type} [CommRing A] (x : ι → A)

private theorem coeff_eq_of_mvpoly_poly_lem_90 (P : MvPolynomial ι A) (a : A) (n : ι) (m : ι →₀ ℕ) :
    (P * (C a + X n)).coeff m = P.coeff m * a + (P * X n).coeff m := by
  have h1 : (P * C a).coeff m = P.coeff m * a := by rw [mul_comm, coeff_C_mul, mul_comm]
  rw [mul_add]
  simp [h1]

private theorem coeff_eq_of_mvpoly_poly_lem_310 (F : MvPolynomial ι A) :
    (aeval (fun l => C (x l) + X l) F).coeff 0 = eval x F := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, map_add, ← hf, ← hg]; simp
  | mul_X f n hf =>
    rw [map_mul, aeval_X, coeff_eq_of_mvpoly_poly_lem_90, hf, coeff_mul_X']
    simp [mul_comm]

private theorem deriv_coeff_eq_of_mvpoly_poly_lem_14 (j : ι) (F : MvPolynomial ι A) :
    (aeval (fun l => C (x l) + X l) F).coeff (Finsupp.single j 1) = eval x (pderiv j F) := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a =>
    have coeff_ne_zero_of_val_lem : (0 : ι →₀ ℕ) ≠ Finsupp.single j 1 :=
      (Finsupp.single_ne_zero.mpr one_ne_zero).symm
    simp [coeff_C, coeff_ne_zero_of_val_lem]
  | add f g hf hg => rw [map_add, map_add, map_add, ← hf, ← hg]; simp
  | mul_X f n hf =>
    have hsum : ((aeval fun l => C (x l) + X l) f * (C (x n) + X n)).coeff (Finsupp.single j 1) =
        ((aeval fun l => C (x l) + X l) f).coeff (Finsupp.single j 1) * x n +
          ((aeval fun l => C (x l) + X l) f * X n).coeff (Finsupp.single j 1) := by
      exact coeff_eq_of_mvpoly_poly_lem_90 _ _ _ _
    rw [map_mul, aeval_X, hsum, hf, coeff_mul_X', pderiv_mul, map_add, map_mul, map_mul, eval_X]
    by_cases hn : n = j
    · subst hn
      simp only [Finsupp.mem_support_iff, Finsupp.single_eq_same, ne_eq, one_ne_zero,
        not_false_eq_true, ↓reduceIte, tsub_self]
      rw [coeff_eq_of_mvpoly_poly_lem_310, pderiv_X_self, map_one, mul_one]
    · have hn' : n ∉ (Finsupp.single j 1).support := by simp [hn]
      simp only [hn', ↓reduceIte]
      rw [pderiv_X_of_ne hn, map_zero, mul_zero, add_zero]

private theorem matrix_linear_eq_of_mvpoly_poly_lem_576 {Φ : ℕ → AddSubgroup A}
    (hmono : Monotone Φ) (matrix_linear_le_lem_796 : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b)) {c k : ℕ}
    (hx : ∀ l, x l ∈ Φ c) (F : MvPolynomial ι A) (hF : ∀ a, F.coeff a ∈ Φ 0)
    (IsPolyCoeffNatDegLePred6 : ∀ b ∈ F.support, (b.sum fun _ e => e) ≤ k) :
    IsMvpolyPolyMonoLePred Φ (c * k) (aeval (fun l => C (x l) + X l) F) := by
  classical
  have hl : ∀ l, IsMvpolyPolyMonoLePred Φ c (C (x l) + X l : MvPolynomial ι A) :=
    fun l => matrix_linear_prop_of_mvpoly_poly_lem_474 (mvpoly_poly_prop_lem_274 (hx l)) (mvpoly_poly_prop_of_mono_lem hmono matrix_linear_le_lem_796 c l)
  rw [F.as_sum, map_sum]
  refine sum_mem_of_mvpoly_poly_lem_94 _ _ fun b hb => ?_
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
  have mvpoly_poly_tot_deg_le_lem_206 := sum_prod_mem_of_mvpoly_poly_lem_22 matrix_linear_le_lem_796 hmul b.support (fun i => (C (x i) + X i) ^ b i)
    (fun i => b i * c) fun i _ => matrix_linear_prop_of_mvpoly_poly_lem_528 matrix_linear_le_lem_796 hmul (hl i) _
  have hsum : ∑ i ∈ b.support, b i * c ≤ c * k := by
    rw [← Finset.sum_mul, mul_comm]
    exact Nat.mul_le_mul_left _ (IsPolyCoeffNatDegLePred6 b hb)
  exact matrix_linear_prop_of_mvpoly_poly_lem_158 hmono (by omega) (matrix_linear_prop_of_mvpoly_poly_lem_266 hmul (mvpoly_poly_prop_lem_274 (hF b)) mvpoly_poly_tot_deg_le_lem_206)

end Expansion

private theorem witt_subspace_prop_of_witt_lem_82 {p : ℕ} {K S η : Type} [Field K] [CommRing S]
    [Algebra K S] {n : ℕ} {w : η → WittVector p S} (hmono : Monotone (wittSubmoduleWittDef_2 p K n w))
    {c c' : ℝ} (h : c ≤ c') {a : WittVector p S} (ha : ArtinGaloisNs544 p K n w c a) :
    ArtinGaloisNs544 p K n w c' a :=
  fun j hj => hmono (by gcongr) (ha j hj)

private def wittWittPrimeDef_4 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {S η : Type} [CommRing S]
    [Algebra K S] (n : ℕ) (w : η → WittVector p S) (hmono : Monotone (wittSubmoduleWittDef_2 p K n w))
    (witt_subspace_eq_zero_lem_174 : ArtinGaloisNs544 p K n w 0 0)
    (matrix_linear_le_lem_250 : ∀ (c : ℕ) a b, ArtinGaloisNs544 p K n w c a → ArtinGaloisNs544 p K n w c b →
      ArtinGaloisNs544 p K n w c (a + b) ∧ ArtinGaloisNs544 p K n w c (-a)) (e : ℕ) :
    AddSubgroup (WittVector p S) where
  carrier := {a | ArtinGaloisNs544 p K n w e a}
  add_mem' ha hb := (matrix_linear_le_lem_250 e _ _ ha hb).1
  zero_mem' := witt_subspace_prop_of_witt_lem_82 hmono (Nat.cast_nonneg e) witt_subspace_eq_zero_lem_174
  neg_mem' ha := (matrix_linear_le_lem_250 e _ _ ha ha).2

private theorem abs_le_lem_410 (c k : ℕ) : 3 * (c + c * k + k * (c * k)) ≤ (c + k + 2) ^ 4 := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  · have h3 : 3 ≤ c + k + 2 := by omega
    have hc1 : c ≤ c + k + 2 := by omega
    have hk : (k + 1) ^ 2 ≤ (c + k + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    calc 3 * (c + c * k + k * (c * k)) ≤ 3 * c * (k + 1) ^ 2 := by nlinarith [Nat.zero_le (c * k)]
      _ ≤ (c + k + 2) * (c + k + 2) * (c + k + 2) ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul h3 hc1) hk
      _ = (c + k + 2) ^ 4 := by ring

end MatrixLinearGradedNs2

open MatrixLinearGradedNs2 in
theorem matrix_linear_eq_lem_2784 : MatrixLinearGradedNs2 := by
  intro h_mem_hyp_2074 hinv p _ m c k T K S σ ν η _ _ _ _ _ _ _ _ ρ x w hcard hρ hx matrix_eq_zero_lem_168
  obtain ⟨h_step_hyp_60092, h_step_hyp_14006, -, -, hint, h_step_hyp_2036, h_step_hyp_43382, -⟩ := h_mem_hyp_2074 p K (m + 1) η S w
  have witt_subspace_eq_zero_lem_174 : ArtinGaloisNs544 p K (m + 1) w 0 0 := by simpa using hint 0
  let Φ := wittWittPrimeDef_4 p K (m + 1) w h_step_hyp_60092 witt_subspace_eq_zero_lem_174 h_step_hyp_2036
  have hmono : Monotone Φ := fun a b hab y hy =>
    witt_subspace_prop_of_witt_lem_82 h_step_hyp_60092 (by exact_mod_cast hab) hy
  have matrix_linear_le_lem_796 : (1 : WittVector p S) ∈ Φ 0 := by
    change ArtinGaloisNs544 p K (m + 1) w ((0 : ℕ) : ℝ) 1
    simpa using hint 1
  have hmul : ∀ a b (y z : WittVector p S), y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b) :=
    fun a b y z hy hz => h_step_hyp_43382 a b y z hy hz
  have hx' : ∀ l, x l ∈ Φ c := hx
  have hconst : ∀ r : WittVector p K, WittVector.map (algebraMap K S) r ∈ Φ 0 := by
    intro r
    change ArtinGaloisNs544 p K (m + 1) w ((0 : ℕ) : ℝ) _
    intro j _
    rw [WittVector.map_coeff, Algebra.algebraMap_eq_smul_one]
    have := Submodule.smul_mem _ (r.coeff j) h_step_hyp_14006
    simpa using this
  let F : ν → MvPolynomial (σ ⊕ ν) (WittVector p S) :=
    fun i => MvPolynomial.map (WittVector.map (algebraMap K S)) (ρ i)
  have matrix_linear_eq_lem_5150 : ∀ i, IsMvpolyPolyMonoLePred Φ (c * k) (aeval (fun l => C (x l) + X l) (F i)) := by
    intro i
    refine matrix_linear_eq_of_mvpoly_poly_lem_576 x hmono matrix_linear_le_lem_796 hmul hx' (F i) (fun a => ?_) fun b hb => ?_
    · rw [coeff_map]
      exact hconst _
    · exact (le_totalDegree (support_map_subset _ _ hb)).trans (hρ i)
  have zmodDef_48 : ∀ i, wittMvpolyPolyDef_6 p K x (ρ i) = (aeval (fun l => C (x l) + X l) (F i)).coeff 0 := by
    intro i
    rw [coeff_eq_of_mvpoly_poly_lem_310, eval_map]
    rfl
  have h0 : ∀ l, (wittMvpolyPolyDef_8 p ρ x l).coeff 0 = 0 ∧
      IsMvpolyPolyMonoLePred Φ (c * k) (wittMvpolyPolyDef_8 p ρ x l) := by
    rintro (s | i)
    · exact ⟨coeff_zero_X _, mvpoly_poly_prop_of_mono_lem hmono matrix_linear_le_lem_796 _ _⟩
    · refine ⟨?_, ?_⟩
      · simp only [wittMvpolyPolyDef_8, Sum.elim_inr, coeff_sub, coeff_C, ↓reduceIte]
        rw [zmodDef_48 i, sub_self]
      · simp only [wittMvpolyPolyDef_8, Sum.elim_inr]
        refine matrix_linear_prop_of_mvpoly_poly_lem_540 (matrix_linear_eq_lem_5150 i) (mvpoly_poly_prop_lem_274 ?_)
        rw [zmodDef_48 i]
        exact matrix_linear_eq_lem_5150 i 0
  let M : Matrix (σ ⊕ ν) (σ ⊕ ν) (WittVector p S) :=
    Matrix.of fun i j => (wittMvpolyPolyDef_8 p ρ x i).coeff (Finsupp.single j 1)
  have hM : ∀ i j, M i j ∈ Φ (c * k) := fun i j => (h0 i).2 _
  have diff_det_eq_of_matrix_lem_6 : M.det = wittMvpolyPolyDef_6 p K x (matrixDetDerivDef ρ) := by
    have h_step_hyp_13094 : M.toBlocks₁₁ = 1 := by
      ext s s'
      simp [M, wittMvpolyPolyDef_8, Matrix.toBlocks₁₁, Matrix.one_apply, coeff_X,
        Finsupp.single_left_inj one_ne_zero]
    have h12 : M.toBlocks₁₂ = 0 := by
      ext s i
      simp [M, wittMvpolyPolyDef_8, Matrix.toBlocks₁₂, coeff_X,
        Finsupp.single_left_inj one_ne_zero]
    have h_step_hyp_13280 : M.toBlocks₂₂ =
        (wittMvpolyPolyDef_6 p K x).mapMatrix (Matrix.of fun i j => pderiv (Sum.inr j) (ρ i)) := by
      ext i j
      simp only [M, wittMvpolyPolyDef_8, Matrix.toBlocks₂₂, Matrix.of_apply, Sum.elim_inr,
        coeff_sub, coeff_C, RingHom.mapMatrix_apply, Matrix.map_apply]
      have coeff_ne_zero_of_val_lem : (0 : σ ⊕ ν →₀ ℕ) ≠ Finsupp.single (Sum.inr j) 1 :=
        (Finsupp.single_ne_zero.mpr one_ne_zero).symm
      simp only [coeff_ne_zero_of_val_lem, ↓reduceIte, sub_zero]
      rw [deriv_coeff_eq_of_mvpoly_poly_lem_14, pderiv_map, eval_map]
      rfl
    rw [← Matrix.fromBlocks_toBlocks M, h_step_hyp_13094, h12, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_one, one_mul, h_step_hyp_13280, ← RingHom.map_det]
    rfl
  obtain ⟨a', ha', h_step_hyp_19780⟩ := matrix_eq_zero_lem_168.2
  let B : Matrix (σ ⊕ ν) (σ ⊕ ν) (WittVector p S) := a' • M.adjugate
  have hB : ∀ i j, B i j ∈ Φ (c + c * k + k * (c * k)) := by
    intro i j
    have := hmul _ _ _ _ h_step_hyp_19780 (matrix_linear_mem_of_matrix_mono_lem hmono matrix_linear_le_lem_796 hmul M hM i j)
    exact hmono (Nat.add_le_add (Nat.le_add_right c (c * k)) (Nat.mul_le_mul_right _ hcard)) this
  have h_card_le_hyp_130 : B * M = 1 := by
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, diff_det_eq_of_matrix_lem_6, mul_comm a', ha', one_smul]
  obtain ⟨g, hg⟩ := hinv (WittVector p S) (σ ⊕ ν) Φ (c + c * k + k * (c * k)) T
    (wittMvpolyPolyDef_8 p ρ x) B hmono matrix_linear_le_lem_796 hmul
    (fun l => ⟨(h0 l).1, fun a => hmono ((Nat.le_add_left _ c).trans (Nat.le_add_right _ _))
      ((h0 l).2 a)⟩) hB h_card_le_hyp_130
  refine ⟨g, fun l => ⟨(hg l).1, fun a => ?_, (hg l).2.2.1, (hg l).2.2.2⟩⟩
  exact hmono (Nat.mul_le_mul_right _ (abs_le_lem_410 c k)) ((hg l).2.1 a)

end Arithmetic2.FixedDegree
