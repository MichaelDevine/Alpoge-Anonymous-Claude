module
public import Proofs.Derivation.DerivationMvpolyMatrix4

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open MvPolynomial Matrix Height
open aux_sym_5167.aux_sym_10678.AuxNs6472 (aux_sym_270 mvpolyCoeffSumDef_18)
open Fintype (card)

namespace AuxNs6755

lemma of_mvpoly_lem_327 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {X b : ℕ}
    {p : MvPolynomial σ ℤ} (h : aux_sym_270 X b p) : aux_sym_270 X b (rename f p) := by
  classical
  refine ⟨(totalDegree_rename_le f p).trans h.1, le_of_eq_of_le ?_ h.2⟩
  unfold mvpolyCoeffSumDef_18
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simp [coeff_rename_mapDomain f hf]

lemma mvpoly_lem_87 {τ : Type} (k : τ) {X b : ℕ} (hX : 2 ≤ X) (hb : 1 ≤ b) :
    aux_sym_270 X b (MvPolynomial.X k - 1 : MvPolynomial τ ℤ) := by
  classical
  refine ⟨(totalDegree_sub _ _).trans ?_, ?_⟩
  · simp [totalDegree_X, hb]
  · have hsub : (MvPolynomial.X k - 1 : MvPolynomial τ ℤ).support ⊆ {Finsupp.single k 1, 0} := by
      intro e he
      rw [mem_support_iff] at he
      by_contra aux_sym_8036
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at aux_sym_8036
      simp [coeff_X, coeff_one, Ne.symm aux_sym_8036.1, Ne.symm aux_sym_8036.2] at he
    have hcoeff : ∀ e, ((MvPolynomial.X k - 1 : MvPolynomial τ ℤ).coeff e).natAbs ≤ 1 := by
      intro e
      simp only [coeff_sub, coeff_X, coeff_one]
      split_ifs <;> simp_all
    calc mvpolyCoeffSumDef_18 (MvPolynomial.X k - 1 : MvPolynomial τ ℤ)
        ≤ ∑ e ∈ ({Finsupp.single k 1, 0} : Finset (τ →₀ ℕ)),
            ((MvPolynomial.X k - 1 : MvPolynomial τ ℤ).coeff e).natAbs :=
          Finset.sum_le_sum_of_subset hsub
      _ ≤ ∑ _e ∈ ({Finsupp.single k 1, 0} : Finset (τ →₀ ℕ)), 1 := Finset.sum_le_sum fun e _ => hcoeff e
      _ ≤ 2 := by simp
      _ ≤ X := hX
      _ ≤ X ^ b := Nat.le_self_pow (by omega) X

lemma mvpoly_eq_zero_lem_74 {σ τ : Type} {f : σ → τ} {t : τ} (h : ∀ s, f s ≠ t)
    (p : MvPolynomial σ ℤ) : pderiv t (rename f p) = 0 :=
  pderiv_eq_zero_of_notMem_vars fun ht => by
    obtain ⟨s, -, hs⟩ := mem_vars_rename f p ht
    exact h s hs

lemma mvpoly_sum_eq_lem_22 {σ τ : Type} [Fintype σ] [Fintype τ] {f : σ → τ}
    (hf : Function.Injective f) (x v : τ → ℚ) (p : MvPolynomial σ ℤ) :
    ∑ t, aeval x (pderiv t (rename f p)) * v t = ∑ s, aeval (x ∘ f) (pderiv s p) * v (f s) := by
  refine (Fintype.sum_of_injective f hf _ _ (fun t ht => ?_) fun s => ?_).symm
  · rw [mvpoly_eq_zero_lem_74 (fun s hs => ht ⟨s, hs⟩), map_zero, zero_mul]
  · rw [pderiv_rename hf, aeval_rename]


section System
variable {ι β : Type}

def aux_sym_296 (x : ι → ℚ) (I : β → ι) : β ⊕ (ι ⊕ Unit) → ℚ :=
  Sum.elim (x ∘ I) (Sum.elim x fun _ => 1)

def aux_sym_268 (l : ι) : Option β → β ⊕ (ι ⊕ Unit) := fun o => o.elim (.inr (.inl l)) .inl

def aux_sym_2690 (P : ι → MvPolynomial (Option β) ℤ) : ι ⊕ Unit → MvPolynomial (β ⊕ (ι ⊕ Unit)) ℤ :=
  Sum.elim (fun l => rename (aux_sym_268 l) (P l)) fun _ => MvPolynomial.X (.inr (.inr ())) - 1

def aux_decl_207 [DecidableEq β] (N : Matrix β ι ℚ) : Matrix β (β ⊕ (ι ⊕ Unit)) ℚ :=
  of fun b => Sum.elim (fun c => if b = c then 1 else 0) (Sum.elim (N b) fun _ => 0)

lemma aux_injective_lem_351 (l : ι) : Function.Injective (aux_sym_268 (β := β) l) := by
  rintro (_ | c) (_ | c') h <;> simp_all [aux_sym_268]

lemma option_eq_lem_14 (x : ι → ℚ) (I : β → ι) (l : ι) :
    aux_sym_296 x I ∘ aux_sym_268 l = fun o : Option β => o.elim (x l) (x ∘ I) := by
  funext o
  cases o <;> rfl

lemma aeval_ne_zero_lem_18 [Fintype ι] [DecidableEq ι] (x : ι → ℚ) (I : β → ι)
    (P : ι → MvPolynomial (Option β) ℤ)
    (h : ∀ l, aeval (fun o : Option β => o.elim (x l) (x ∘ I)) (pderiv none (P l)) ≠ 0) :
    aeval (aux_sym_296 x I) (aux_sym_5167.V.AuxNs391.aux_sym_343 (aux_sym_2690 P)) ≠ 0 := by
  have hdiag : (aeval (aux_sym_296 x I)).mapMatrix (of fun i j => pderiv (.inr j) (aux_sym_2690 P i)) =
      diagonal (Sum.elim (fun l => aeval (fun o : Option β => o.elim (x l) (x ∘ I))
        (pderiv none (P l))) fun _ => 1) := by
    ext i j
    rcases i with l | ⟨⟩ <;> rcases j with l' | ⟨⟩
    · by_cases hl : l = l'
      · subst hl
        simp only [AlgHom.mapMatrix_apply, map_apply, of_apply, aux_sym_2690, Sum.elim_inl,
          diagonal_apply_eq]
        rw [show (Sum.inr (Sum.inl l) : β ⊕ (ι ⊕ Unit)) = aux_sym_268 l none from rfl,
          pderiv_rename (aux_injective_lem_351 l), aeval_rename, option_eq_lem_14]
      · have aux_sym_8036 : ∀ o, aux_sym_268 (β := β) l o ≠ .inr (.inl l') := by
          rintro (_ | c) ho <;> simp_all [aux_sym_268]
        simp [aux_sym_2690, mvpoly_eq_zero_lem_74 aux_sym_8036, hl]
    · have aux_sym_8036 : ∀ o, aux_sym_268 (β := β) l o ≠ .inr (.inr ()) := by
        rintro (_ | c) ho <;> simp [aux_sym_268] at ho
      simp [aux_sym_2690, mvpoly_eq_zero_lem_74 aux_sym_8036]
    · simp [aux_sym_2690]
    · simp [aux_sym_2690]
  rw [aux_sym_5167.V.AuxNs391.aux_sym_343, AlgHom.map_det, hdiag, det_diagonal, Fintype.prod_sum_type]
  simpa using Finset.prod_ne_zero_iff.mpr fun l _ => h l

lemma eq_zero_of_matrix_det_lem_4 [Fintype β] [DecidableEq β] (U : Matrix β ι ℚ) (I : β → ι)
    (aux_sym_6395 : (of fun b c => U b (I c)).det ≠ 0) (l : ι) (aux_sym_1531 : ℚ) (D : β → ℚ)
    (h : ∀ b, aux_sym_1531 * U b l + ∑ c, D c * U b (I c) = 0) (a : β) :
    aux_sym_1531 * ((of fun b c => U b (I c))⁻¹ * U) a l + D a = 0 := by
  set M := (of fun b c => U b (I c))⁻¹
  have h_step_5088 : M * of (fun b c => U b (I c)) = 1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr aux_sym_6395)
  have key : ∀ c, ∑ b, M a b * U b (I c) = if a = c then 1 else 0 := fun c => by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun h_step_5088 a) c
  have e2 : ∑ b, ∑ c, M a b * (D c * U b (I c)) = D a := by
    rw [Finset.sum_comm]
    simp_rw [show ∀ b c, M a b * (D c * U b (I c)) = D c * (M a b * U b (I c)) from
      fun _ _ => by ring, ← Finset.mul_sum, key]
    simp
  calc aux_sym_1531 * (M * U) a l + D a = ∑ b, M a b * (aux_sym_1531 * U b l + ∑ c, D c * U b (I c)) := by
        rw [Matrix.mul_apply, Finset.mul_sum, ← e2]
        simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = 0 := by simp [h]

end System

end AuxNs6755

open AuxNs6755 in
theorem aux_lem_13391 : AuxNs6755 := by
  classical
  intro h_step_686 h_step_53597 hTypes a X L m J ι β _ _ _ x U I P ha h_step_4123 hι hX aux_sym_5952 hx hhx hI aux_sym_6395 hP hT hG
  obtain ⟨aux_sym_4939, aux_sym_7803⟩ := h_step_53597
  have aux_sym_5417 : 0 < Real.log X := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have h_step_15765 : 0 < J := lt_of_lt_of_le (mul_pos (by positivity) aux_sym_5417) hT
  rcases isEmpty_or_nonempty β with hβ | hβ
  · exfalso
    have h0 : AuxNs6593 x (matrixDef_95 ι) (matrixDef_95 ι) (J / a) :=
      aux_sym_4939 ι ι Empty Empty β Empty x id (matrixDef_95 ι) U (matrixDef_95 ι) (matrixDef_95 ι) 0 0 1
        (Equiv.equivOfIsEmpty Empty β) (J / a) (J / a) le_rfl (by ext i; exact i.elim)
        (by ext i; exact i.elim) (by simp) hG
    have h1 := (aux_sym_7803 ι Empty x (matrixDef_95 ι) (J / a)).1.1 h0
    have h2 : 0 < J / a := div_pos h_step_15765 (by exact_mod_cast ha)
    linarith
  set M := (of fun b c => U b (I c))⁻¹ with h_step_20107
  have hM : M.det ≠ 0 := by
    rw [h_step_20107, det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero aux_sym_6395
  have h_step_27805 : One.matrixDetLogDef (aux_sym_296 x I) (aux_decl_207 (M * U)) (J / a) := by
    refine (aux_sym_7803 (β ⊕ (ι ⊕ Unit)) β (aux_sym_296 x I) (aux_decl_207 (M * U)) (J / a)).2 ?_
    exact aux_sym_4939 ι (β ⊕ (ι ⊕ Unit)) Empty Empty β β (aux_sym_296 x I) (Sum.inr ∘ Sum.inl) (matrixDef_95 ι) U
      (matrixDef_95 _) (aux_decl_207 (M * U)) 0 0 M (Equiv.refl β) _ _ le_rfl (by ext i; exact i.elim)
      (by ext b l; simp [aux_decl_207]) hM hG
  have hcard : card β + card (ι ⊕ Unit) ≤ 2 * a + 1 := by
    have := Fintype.card_le_of_injective I hI
    simp only [Fintype.card_sum, Fintype.card_unit]
    omega
  refine hTypes (2 * a + 1) a (2 ^ 2 ^ L) (2 ^ 2 ^ One.auxDef_4408 (2 * a + 1) a L) m _
    (h_step_686 (2 * a + 1) a L m ha h_step_4123) β (ι ⊕ Unit) X (aux_sym_2690 P) (aux_sym_296 x I) (aux_decl_207 (M * U)) J
    Fintype.card_pos (by simp) hcard hX ?_ (aeval_ne_zero_lem_18 x I P fun l => (hP l).2.2.1) ?_
    (fun b c => by simp [aux_decl_207]) ?_ hT ?_ h_step_27805
  · rintro (l | ⟨⟩)
    · refine ⟨of_mvpoly_lem_327 (aux_injective_lem_351 l) (hP l).1, ?_⟩
      simp only [aux_sym_2690, Sum.elim_inl]
      rw [aeval_rename, option_eq_lem_14]
      exact (hP l).2.1
    · exact ⟨mvpoly_lem_87 _ hX Nat.one_le_two_pow, by simp [aux_sym_2690, aux_sym_296]⟩
  · rintro (b | l | ⟨⟩) <;> simp [aux_sym_296, hx]
  · rintro b (l | ⟨⟩)
    · simp only [aux_sym_2690, Sum.elim_inl]
      rw [mvpoly_sum_eq_lem_22 (aux_injective_lem_351 l), option_eq_lem_14, Fintype.sum_option]
      simp only [aux_sym_268, Option.elim_none, Option.elim_some, aux_decl_207, of_apply, Sum.elim_inr,
        Sum.elim_inl, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      exact eq_zero_of_matrix_det_lem_4 U I aux_sym_6395 l _ _ (hP l).2.2.2 b
    · simp [aux_sym_2690, pderiv_X, aux_decl_207, Pi.single_apply]
  · have hsub : ∑ b, logHeight₁ (x (I b)) ≤ ∑ l, logHeight₁ (x l) := by
      rw [← Finset.sum_image (f := fun l => logHeight₁ (x l)) fun b _ c _ h => hI h]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun l _ _ => zero_le_logHeight₁ _
    simp only [Fintype.sum_sum_type, aux_sym_296, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
      logHeight₁_one, Finset.sum_const_zero, add_zero]
    push_cast
    nlinarith

end aux_sym_5167.V.AuxNs1303
