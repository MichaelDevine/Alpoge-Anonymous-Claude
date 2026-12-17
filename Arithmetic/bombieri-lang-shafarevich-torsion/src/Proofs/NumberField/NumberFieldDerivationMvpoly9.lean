import Proofs.NumberField.NumberFieldPlaceMvpoly13
import Proofs.NumberField.NumberFieldPlaceMvpolyLe

noncomputable section
namespace aux_sym_5167.AuxNs395.AuxNs5905
open aux_sym_4157 NumberField Height MvPolynomial aux_sym_5167.V.aux_sym_7037
open aux_sym_5167.V.aux_sym_388 (mvpolyCoeffFinsuppDef_8 of_mvpoly_lem_277 option_eval_of_mvpoly_lem_2
  finrank_le_of_mvpoly_coeff_lem)
open Fintype (card)

section h_step_23099

theorem aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : aux_sym_388 g P) : aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem coeff_sum_eq_of_mvpoly_lem_34 {σ : Type} (P : MvPolynomial σ ℤ) {s : Finset (σ →₀ ℕ)}
    (hs : P.support ⊆ s) :
    ∑ a ∈ P.support, (P.coeff a).natAbs = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset hs fun a _ ha => by simp [notMem_support_iff.mp ha]

theorem coeff_sum_le_of_mvpoly_lem_29 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P - Q).support, ((P - Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_34 (P - Q) (support_sub σ P Q),
    coeff_sum_eq_of_mvpoly_lem_34 P Finset.subset_union_left, coeff_sum_eq_of_mvpoly_lem_34 Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa [coeff_sub] using Int.natAbs_sub_le _ _

theorem coeff_sum_le_of_mvpoly_lem_11 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_34 (P + Q) support_add,
    coeff_sum_eq_of_mvpoly_lem_34 P Finset.subset_union_left, coeff_sum_eq_of_mvpoly_lem_34 Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le _ _

theorem coeff_sum_le_of_mvpoly_lem_26 {σ α : Type} (S : Finset α) (f : α → MvPolynomial σ ℤ) :
    ∑ a ∈ (∑ i ∈ S, f i).support, ((∑ i ∈ S, f i).coeff a).natAbs ≤
      ∑ i ∈ S, ∑ a ∈ (f i).support, ((f i).coeff a).natAbs := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (coeff_sum_le_of_mvpoly_lem_11 _ _).trans (Nat.add_le_add_left ih _)

theorem coeff_sum_mem_of_mvpoly_lem_13 {σ : Type} (P : MvPolynomial σ ℤ) (i : σ) :
    ∑ a ∈ (P * X i).support, ((P * X i).coeff a).natAbs =
      ∑ a ∈ P.support, (P.coeff a).natAbs := by
  rw [support_mul_X, Finset.sum_map]
  simp [coeff_mul_X]

theorem aux_sym_10023 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {g : ℕ}
    {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) : aux_sym_388 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simpa [coeff_rename_mapDomain f hf] using hP.2

theorem of_mvpoly_lem_369 {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : aux_sym_388 g P)
    (hQ : aux_sym_388 g Q) (i : σ) : aux_sym_388 (g + 1) (Q * X i - P) := by
  refine ⟨(totalDegree_sub _ _).trans
    (max_le ((totalDegree_mul _ _).trans ?_) (hP.1.trans (by omega))),
    (coeff_sum_le_of_mvpoly_lem_29 _ _).trans ?_⟩
  · rw [totalDegree_X]
    exact Nat.add_le_add_right hQ.1 1
  · rw [coeff_sum_mem_of_mvpoly_lem_13, pow_succ]
    have := hP.2
    have := hQ.2
    omega

theorem coeff_sum_le_of_mvpoly_lem_24 {τ : Type} {g : ℕ} {P : MvPolynomial τ ℤ}
    (hP : aux_sym_388 g P) :
    ∑ s ∈ (mvpolyCoeffFinsuppDef_8 g P).support, |((mvpolyCoeffFinsuppDef_8 g P).coeff s : ℝ)| ≤ 2 ^ g := by
  classical
  have h_step_12338 : ∀ s, ∑ a ∈ (monomial (Finsupp.single none (g - s.degree)) (P.coeff s) *
      rename some (monomial s (1 : ℤ))).support, ((monomial (Finsupp.single none (g - s.degree))
        (P.coeff s) * rename some (monomial s (1 : ℤ))).coeff a).natAbs = (P.coeff s).natAbs := by
    intro s
    rw [rename_monomial, monomial_mul_monomial, mul_one]
    by_cases hc : P.coeff s = 0
    · simp [hc]
    · simp [support_monomial, hc]
  have aux_sym_1276 : ∑ s ∈ (mvpolyCoeffFinsuppDef_8 g P).support, ((mvpolyCoeffFinsuppDef_8 g P).coeff s).natAbs ≤
      2 ^ g := by
    refine (coeff_sum_le_of_mvpoly_lem_26 _ _).trans ?_
    simp only [h_step_12338]
    exact hP.2
  calc ∑ s ∈ (mvpolyCoeffFinsuppDef_8 g P).support, |((mvpolyCoeffFinsuppDef_8 g P).coeff s : ℝ)|
      = ((∑ s ∈ (mvpolyCoeffFinsuppDef_8 g P).support, ((mvpolyCoeffFinsuppDef_8 g P).coeff s).natAbs : ℕ) :
          ℝ) := by
        push_cast [Nat.cast_sum, Nat.cast_natAbs, Int.cast_abs]
        rfl
    _ ≤ 2 ^ g := by exact_mod_cast aux_sym_1276

end h_step_23099

section Quotients

variable {σ ν κ F : Type} [Field F]

def aux_sym_268 : σ ⊕ ν → σ ⊕ (ν ⊕ κ) := Sum.map id Sum.inl

theorem aux_injective_lem_351 : Function.Injective (aux_sym_268 : σ ⊕ ν → σ ⊕ (ν ⊕ κ)) :=
  Sum.map_injective.2 ⟨Function.injective_id, Sum.inl_injective⟩

def aux_sym_383 {α : Type} (x : σ ⊕ ν → α) (u : κ → α) : σ ⊕ (ν ⊕ κ) → α :=
  Sum.elim (x ∘ Sum.inl) (Sum.elim (x ∘ Sum.inr) u)

theorem aux_eq_lem_14241 {α : Type} (x : σ ⊕ ν → α) (u : κ → α) :
    aux_sym_383 x u ∘ aux_sym_268 = x :=
  funext fun l => by cases l <;> rfl

theorem aeval_eq_of_mvpoly_lem_239 (x : σ ⊕ ν → F) (u : κ → F) (P : MvPolynomial (σ ⊕ ν) ℤ) :
    aeval (aux_sym_383 x u) (rename aux_sym_268 P) = aeval x P := by
  rw [aeval_rename, aux_eq_lem_14241]

theorem mvpoly_aeval_eq_lem_103 (x : σ ⊕ ν → F) (u : κ → F) (l : σ ⊕ ν)
    (P : MvPolynomial (σ ⊕ ν) ℤ) :
    aeval (aux_sym_383 x u) (pderiv (aux_sym_268 l) (rename aux_sym_268 P)) = aeval x (pderiv l P) := by
  rw [pderiv_rename aux_injective_lem_351, aeval_eq_of_mvpoly_lem_239]

theorem mvpoly_eq_zero_lem_12 (k : κ) (P : MvPolynomial (σ ⊕ ν) ℤ) :
    pderiv (.inr (.inr k)) (rename (aux_sym_268 : σ ⊕ ν → σ ⊕ (ν ⊕ κ)) P) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun h => ?_
  obtain ⟨l, -, hl⟩ := Finset.mem_image.1 (vars_rename _ P h)
  cases l <;> simp [aux_sym_268] at hl

theorem mvpoly_aeval_lem_61 [Fintype σ] [Fintype ν] [Fintype κ] (x : σ ⊕ ν → F) (u : κ → F)
    (v : σ ⊕ ν → F) (v' : κ → F) (P : MvPolynomial (σ ⊕ ν) ℤ) :
    ∑ l, aux_sym_383 v v' l * aeval (aux_sym_383 x u) (pderiv l (rename aux_sym_268 P)) =
      ∑ l, v l * aeval x (pderiv l P) := by
  simp only [Fintype.sum_sum_type, mvpoly_eq_zero_lem_12, map_zero, mul_zero, Finset.sum_const_zero,
    add_zero]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun t _ => congrArg (v (.inl t) * ·) (mvpoly_aeval_eq_lem_103 x u (.inl t) P))
    (Finset.sum_congr rfl fun j _ => congrArg (v (.inr j) * ·) (mvpoly_aeval_eq_lem_103 x u (.inr j) P))

def aux_sym_1071 (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ) :
    ν ⊕ κ → MvPolynomial (σ ⊕ (ν ⊕ κ)) ℤ :=
  Sum.elim (fun i => rename aux_sym_268 (ρ i))
    fun k => rename aux_sym_268 (q k) * X (.inr (.inr k)) - rename aux_sym_268 (p k)

theorem of_mvpoly_aeval_lem_24 [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    [Fintype κ] [DecidableEq κ] {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {p q : κ → MvPolynomial (σ ⊕ ν) ℤ}
    {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F} {u : κ → F} {v' : σ → κ → F} (hT : AuxNs332 ρ x v)
    (hu : ∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k))
    (hv' : ∀ s k, aeval x (q k) * v' s k =
      ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) :
    AuxNs332 (aux_sym_1071 ρ p q) (aux_sym_383 x u) fun s => aux_sym_383 (v s) (v' s) := by
  refine ⟨?_, ?_, fun s t => hT.2.2.1 s t, ?_⟩
  · rintro (i | k)
    · exact (aeval_eq_of_mvpoly_lem_239 x u _).trans (hT.1 i)
    · simp only [aux_sym_1071, Sum.elim_inr, map_sub, map_mul, aeval_eq_of_mvpoly_lem_239, aeval_X]
      exact sub_eq_zero.2 (hu k).2
  · set M : Matrix (ν ⊕ κ) (ν ⊕ κ) F :=
      Matrix.of fun i j => aeval (aux_sym_383 x u) (pderiv (.inr j) (aux_sym_1071 ρ p q i))
    have h_step_11541 : M.toBlocks₁₁ = Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i)) := by
      ext i j
      exact mvpoly_aeval_eq_lem_103 x u (.inr j) (ρ i)
    have h12 : M.toBlocks₁₂ = 0 := by
      ext i k
      simp [M, Matrix.toBlocks₁₂, aux_sym_1071, mvpoly_eq_zero_lem_12]
    have h_step_11716 : M.toBlocks₂₂ = Matrix.diagonal fun k => aeval x (q k) := by
      ext k k'
      simp [M, Matrix.toBlocks₂₂, aux_sym_1071, mvpoly_eq_zero_lem_12, Derivation.leibniz, pderiv_X,
        Pi.single_apply, Matrix.diagonal_apply, eq_comm]
      split_ifs <;> simp [aeval_eq_of_mvpoly_lem_239]
    rw [← Matrix.fromBlocks_toBlocks M, h_step_11541, h12, h_step_11716, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_diagonal]
    exact mul_ne_zero hT.2.1 (Finset.prod_ne_zero_iff.2 fun k _ => (hu k).1)
  · rintro s (i | k)
    · exact (mvpoly_aeval_lem_61 x u (v s) (v' s) (ρ i)).trans (hT.2.2.2 s i)
    · have key : ∀ l, aeval (aux_sym_383 x u) (pderiv l (aux_sym_1071 ρ p q (.inr k))) =
          aeval (aux_sym_383 x u) (pderiv l (rename aux_sym_268 (q k))) * u k +
            (if l = .inr (.inr k) then aeval x (q k) else 0) -
            aeval (aux_sym_383 x u) (pderiv l (rename aux_sym_268 (p k))) := by
        intro l
        simp only [aux_sym_1071, Sum.elim_inr, map_sub, Derivation.leibniz, pderiv_X,
          Pi.single_apply, smul_eq_mul, map_add, map_mul, apply_ite (aeval (aux_sym_383 x u)), map_zero,
          mul_ite, mul_one, mul_zero, aeval_eq_of_mvpoly_lem_239, aeval_X,
          eq_comm (a := (Sum.inr (Sum.inr k) : σ ⊕ (ν ⊕ κ)))]
        split_ifs <;> simp only [aux_sym_383, Sum.elim_inr, add_zero] <;> ring
      have h := hv' s k
      simp only [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul] at h
      simp only [key, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_ite,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← mul_assoc, ← Finset.sum_mul,
        mvpoly_aeval_lem_61]
      simp only [aux_sym_383, Sum.elim_inr]
      linear_combination h

end Quotients

end aux_sym_5167.AuxNs395.AuxNs5905
