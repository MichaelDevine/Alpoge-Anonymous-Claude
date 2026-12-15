module

public import Proofs.CombinatoricsGraph.HeightTransferCombinatoricsGraphNs194Part2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.HeightTransfer
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {J ι α : Type}

lemma combinatorics_graph_eq_lem_1354 {K : Type} [Fintype K] {A : ℕ} {φ : K → (ι → F) → α} (h : ∀ k, CoreArithmeticNs818 A (φ k)) :
    CoreArithmeticNs818 (card K * A) fun x k => φ k x := by
  unfold CoreArithmeticNs818 at h ⊢
  choose s hs h using h
  exact ⟨univ.biUnion s, card_biUnion_le.trans ((sum_le_sum fun k _ => hs k).trans (by simp)),
    fun x y e => funext fun k => h k x y fun i hi => e i (mem_biUnion.2 ⟨k, mem_univ _, hi⟩)⟩

section
variable (g : ℕ → Equiv.Perm J) (ty : J → Bool → Prop)
def matrix_linear_exists_lem : ℕ → J → Prop
  | 0, _ => True
  | r + 1, j => matrix_linear_exists_lem r j ∧ ¬ (ty j false ∧ ty (g r j) true ∧ matrix_linear_exists_lem r (g r j)) ∧
      ¬ (ty j true ∧ ty ((g r)⁻¹ j) false ∧ matrix_linear_exists_lem r ((g r)⁻¹ j))
lemma finrank_le_of_submodule_lem_38 {r r' j} (h : r ≤ r') : matrix_linear_exists_lem g ty r' j → matrix_linear_exists_lem g ty r j := by
  induction h with
  | refl => exact id
  | step _ ih => exact fun k => ih k.1
lemma combinatorics_graph_eq_lem_2992 {ty : (ι → F) → J → Bool → Prop} (h : ∀ j, CoreArithmeticNs818 2 (ty · j)) (r j) :
    CoreArithmeticNs818 (2 * 6 ^ r) fun x => (ty x j, matrix_linear_exists_lem g (ty x) r j) := by
  induction r generalizing j with
  | zero => exact ((h j).IsCoreArithmeticEqPred2 (CoreArithmeticNs818.const (A := 0) True) fun a b => (a, b)).mono (by simp)
  | succ r ih =>
    exact ((ih j).IsCoreArithmeticEqPred2 ((ih (g r j)).IsCoreArithmeticEqPred2 (ih ((g r)⁻¹ j)) Prod.mk) fun a b =>
      (a.1, a.2 ∧ ¬(a.1 false ∧ b.1.1 true ∧ b.1.2) ∧ ¬(a.1 true ∧ b.2.1 false ∧ b.2.2))).mono
      (by rw [pow_succ]; omega)
variable (D : ℕ)
def matrix_linear_eq_lem_120 (r : Fin (D + 1)) : Equiv.Perm J := if r.1 = D then 1 else g r
def IsCombinatoricsGraphNePred (y : J) (r : Fin (D + 1)) : Prop := ty ((matrix_linear_eq_lem_120 g D r)⁻¹ y) false ∧ matrix_linear_exists_lem g ty r ((matrix_linear_eq_lem_120 g D r)⁻¹ y) ∧
    matrix_linear_exists_lem g ty r y ∧
  (r.1 ≠ D → ty y true)
variable {g ty D}
lemma combinatorics_graph_not_lem_48 {y r r'} (h : IsCombinatoricsGraphNePred g ty D y r) (l : r.1 < r') (l' : r' ≤ D) :
    ¬ matrix_linear_exists_lem g ty r' y ∧ ¬ matrix_linear_exists_lem g ty r' ((matrix_linear_eq_lem_120 g D r)⁻¹ y) := by
  have hr : r.1 ≠ D := by omega
  have e : matrix_linear_eq_lem_120 g D r = g r := if_neg hr
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [e] at h1 h2 ⊢
  exact ⟨fun k => (finrank_le_of_submodule_lem_38 g ty (r := r.1 + 1) l k).2.2 ⟨h4 hr, h1, h2⟩,
    fun k => (finrank_le_of_submodule_lem_38 g ty (r := r.1 + 1) l k).2.1 ⟨h1, by simpa using h4 hr, by simpa using h3⟩⟩
lemma combinatorics_graph_eq_lem_592 {y y' r r'} (h : IsCombinatoricsGraphNePred g ty D y r) (h' : IsCombinatoricsGraphNePred g ty D y' r')
    (e : y = y' ∨ (matrix_linear_eq_lem_120 g D r)⁻¹ y = (matrix_linear_eq_lem_120 g D r')⁻¹ y') : r = r' := by
  rcases lt_trichotomy r.1 r'.1 with l | l | l
  · have k := combinatorics_graph_not_lem_48 h l (Nat.le_of_lt_succ r'.2)
    rcases e with rfl | e
    exacts [(k.1 h'.2.2.1).elim, (k.2 (e ▸ h'.2.1)).elim]
  · exact Fin.ext l
  · have k := combinatorics_graph_not_lem_48 h' l (Nat.le_of_lt_succ r.2)
    rcases e with rfl | e
    exacts [(k.1 h.2.2.1).elim, (k.2 (e ▸ h.2.1)).elim]
lemma combinatorics_graph_exists_lem_84 {j r} (l : r ≤ D) (h : ¬ matrix_linear_exists_lem g ty r j) :
    ∃ s, ty j false ∧ IsCombinatoricsGraphNePred g ty D (matrix_linear_eq_lem_120 g D s j) s ∨ ty j true ∧ IsCombinatoricsGraphNePred g ty D j s := by
  induction r with
  | zero => exact (h trivial).elim
  | succ r ih =>
    by_cases k : matrix_linear_exists_lem g ty r j
    · have hs : r < D + 1 := by omega
      have e : matrix_linear_eq_lem_120 g D ⟨r, hs⟩ = g r := if_neg (show r ≠ D by omega)
      rcases not_and_or.1 (not_and.1 h k) with a | a <;> replace a := not_not.1 a
      · refine ⟨⟨r, hs⟩, .inl ⟨a.1, ?_⟩⟩
        unfold IsCombinatoricsGraphNePred; rw [e, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
        exact ⟨a.1, k, a.2.2, fun _ => a.2.1⟩
      · refine ⟨⟨r, hs⟩, .inr ⟨a.1, ?_⟩⟩
        unfold IsCombinatoricsGraphNePred; rw [e]
        exact ⟨a.2.1, a.2.2, k, fun _ => a.1⟩
    · exact ih (by omega) k
end
def IsCoreArithmeticExistsPred526 {K V : Type} [Zero V] (p : K → Prop) (v : K → V) : V := if h : ∃ k, p k then v h.choose
    else 0

variable [Fintype J] {WittSubspaceNs754 : Type} [Fintype WittSubspaceNs754] {t n : ℕ} (g : ℕ → Equiv.Perm J) (D : ℕ) (e₄ : WittSubspaceNs754 ↪
    Fin t)
  (e₅ : Fin n ↪ Fin t) (c : J × (Bool ⊕ WittSubspaceNs754) → F)

def polynomial_rings_eq_lem_72 (j : J) (b : Bool) : Prop := c (j, .inl true) = 1 ∧ (c (j, .inl false) = 1 ↔ b = true)
def mvpoly_poly_lin_indep_le_lem (y : J) : Prop := ∃ s, IsCombinatoricsGraphNePred g (polynomial_rings_eq_lem_72 c) D y s
def combinatoricsGraphDef_256 (y : J) : J := if h : mvpoly_poly_lin_indep_le_lem g D c y then (matrix_linear_eq_lem_120 g D h.choose)⁻¹ y else y
def norm_ne_zero_of_deriv_inj_lem (b : Bool) (y : J) : Prop := cond b (IsCombinatoricsGraphNePred g (polynomial_rings_eq_lem_72 c) D y (.last D)) (polynomial_rings_eq_lem_72 c y true ∧ ¬ ∃ s, IsCombinatoricsGraphNePred g
    (polynomial_rings_eq_lem_72 c) D y s)
def submoduleMvpolyPolyDef (y : J) : Fin t → F := Function.extend e₄ (fun i => c (y, .inr i)) 0
def IsSumLtPred (v : J → F) (b : Bool) (y : J) : F :=
  cond b (propIndicator (polynomial_rings_eq_lem_72 c y true) * v y) (IsCoreArithmeticExistsPred526 (IsCombinatoricsGraphNePred g (polynomial_rings_eq_lem_72 c) D y) fun s => v ((matrix_linear_eq_lem_120 g D s)⁻¹ y))
def mvpoly_poly_eq_lem_10 (ν : Bool → J → Fin n → F) (y : J) (i : Option (Bool × Fin (t + 1))) : F :=
  i.elim (propIndicator (polynomial_rings_eq_lem_72 c y true ∨ norm_ne_zero_of_deriv_inj_lem g D c true y)) fun i => Fin.cases (motive := fun _ => F) (propIndicator (norm_ne_zero_of_deriv_inj_lem g
      D c i.1 y))
    (fun j => if norm_ne_zero_of_deriv_inj_lem g D c i.1 y then Function.extend e₅ (ν i.1 y) 0 j else IsSumLtPred g D c (submoduleMvpolyPolyDef e₄ c · j)
        i.1 y) i.2
def combinatoricsGraphDef_88 (n : ℕ) (b : Bool) (y : J) : Fin n → F := normDef_18 n (artinGaloisDef_56 (norm_ne_zero_of_deriv_inj_lem g D c b) y)

variable {g D c}
lemma combinatorics_graph_eq_lem_5530 {y} (a : polynomial_rings_eq_lem_72 c y false) : ¬ polynomial_rings_eq_lem_72 c y true :=
    fun b => Bool.false_ne_true (a.2.1 (b.2.2 rfl))
lemma combinatorics_graph_eq_lem_5996 {y} (h : mvpoly_poly_lin_indep_le_lem g D c y) : polynomial_rings_eq_lem_72 c (combinatoricsGraphDef_256 g D c y) false := by
  unfold combinatoricsGraphDef_256; rw [dif_pos h]; exact h.choose_spec.1
private lemma combinatorics_graph_eq_lem_348 {y s} (k : IsCombinatoricsGraphNePred g (polynomial_rings_eq_lem_72 c) D y s) : mvpoly_poly_lin_indep_le_lem g D c y ∧ combinatoricsGraphDef_256 g D c y = (matrix_linear_eq_lem_120 g D s)⁻¹ y := by
  have a : mvpoly_poly_lin_indep_le_lem g D c y := ⟨s, k⟩
  refine ⟨a, ?_⟩
  unfold combinatoricsGraphDef_256; rw [dif_pos a, combinatorics_graph_eq_lem_592 a.choose_spec k (.inl rfl)]
lemma combinatorics_graph_exists_lem_260 {y z} (h : mvpoly_poly_lin_indep_le_lem g D c y) (h' : mvpoly_poly_lin_indep_le_lem g D c z) (e : combinatoricsGraphDef_256 g D c y = combinatoricsGraphDef_256 g D c z) : y = z := by
  rw [(combinatorics_graph_eq_lem_348 h.choose_spec).2, (combinatorics_graph_eq_lem_348 h'.choose_spec).2] at e
  have s := combinatorics_graph_eq_lem_592 h.choose_spec h'.choose_spec (.inr e)
  rw [s] at e
  exact Equiv.injective _ e
lemma combinatorics_graph_exists_lem_58 {x} (h : polynomial_rings_eq_lem_72 c x false) : ∃ y, mvpoly_poly_lin_indep_le_lem g D c y ∧ combinatoricsGraphDef_256 g D c y = x := by
  by_cases k : matrix_linear_exists_lem g (polynomial_rings_eq_lem_72 c) D x
  · have hx : IsCombinatoricsGraphNePred g (polynomial_rings_eq_lem_72 c) D x (.last D) :=
      ⟨by simpa [matrix_linear_eq_lem_120] using h, by simpa [matrix_linear_eq_lem_120] using k, k, fun e => (e rfl).elim⟩
    exact ⟨x, (combinatorics_graph_eq_lem_348 hx).1, (combinatorics_graph_eq_lem_348 hx).2.trans (by simp [matrix_linear_eq_lem_120])⟩
  · obtain ⟨s, ⟨-, t⟩ | ⟨t, -⟩⟩ := combinatorics_graph_exists_lem_84 le_rfl k
    · exact ⟨_, (combinatorics_graph_eq_lem_348 t).1, (combinatorics_graph_eq_lem_348 t).2.trans (by simp)⟩
    · exact (combinatorics_graph_eq_lem_5530 h t).elim
lemma combinatorics_graph_eq_lem_1722 (v : J → F) (y) : IsSumLtPred g D c v false y = if mvpoly_poly_lin_indep_le_lem g D c y then v (combinatoricsGraphDef_256 g D c y) else 0 :=
    by
  by_cases k : ∃ s, IsCombinatoricsGraphNePred g (polynomial_rings_eq_lem_72 c) D y s <;> simp [IsSumLtPred, IsCoreArithmeticExistsPred526, combinatoricsGraphDef_256, mvpoly_poly_lin_indep_le_lem, k]
lemma combinatorics_graph_iff_lem_508 (v : J → F) (y) : IsSumLtPred g D c v true y = if polynomial_rings_eq_lem_72 c y true then v y else 0 := by
  by_cases k : polynomial_rings_eq_lem_72 c y true <;> simp [IsSumLtPred, propIndicator, k]
lemma combinatorics_graph_iff_lem_406 (y) : norm_ne_zero_of_deriv_inj_lem g D c true y ↔ mvpoly_poly_lin_indep_le_lem g D c y ∧ ¬ polynomial_rings_eq_lem_72 c y true :=
    ⟨fun k => ⟨⟨.last D, k⟩, combinatorics_graph_eq_lem_5530 (by simpa [matrix_linear_eq_lem_120] using (k : IsCombinatoricsGraphNePred g (polynomial_rings_eq_lem_72 c) D y (.last D)).1)⟩, fun
    ⟨⟨s, k⟩, t⟩ => by
  obtain rfl : s = .last D := Fin.ext (Classical.byContradiction fun e => t (k.2.2.2 e))
  exact k⟩
lemma combinatorics_graph_iff_lem_224 (y) : norm_ne_zero_of_deriv_inj_lem g D c false y ↔ polynomial_rings_eq_lem_72 c y true ∧ ¬ mvpoly_poly_lin_indep_le_lem g D c y := Iff.rfl
lemma combinatorics_graph_iff_lem_356 (ν : Bool → J → Fin n → F) (y) : mvpoly_poly_eq_lem_10 g D e₄ e₅ c ν y none = 1 ↔ polynomial_rings_eq_lem_72 c y true ∨ mvpoly_poly_lin_indep_le_lem g D c
    y := by
  rw [show mvpoly_poly_eq_lem_10 g D e₄ e₅ c ν y none = propIndicator (polynomial_rings_eq_lem_72 c y true ∨ norm_ne_zero_of_deriv_inj_lem g D c true y) from rfl, core_arithmetic_iff_lem_890,
    combinatorics_graph_iff_lem_406]
  tauto

structure PolynomialRingsNs1368 (c : J × (Bool ⊕ WittSubspaceNs754) → F) (μ : J → J) : Prop where
  coreArithmeticDef_2282 : ∀ y, c (y, .inl true) = 1 → IsCoreArithmeticEqPred4 (fun j k => c (j, k)) y (μ y)
  role : ∀ y, c (y, .inl true) = 1 → c (y, .inl false) ≠ c (μ y, .inl false)
  uniq : ∀ y, c (y, .inl true) = 1 → ∀ z, IsCoreArithmeticEqPred4 (fun j k => c (j, k)) y z → z = y ∨ z = μ y

lemma combinatorics_graph_exists_lem_270 (h : convexMeasureDef_100 fun j k => c (j, k)) : ∃ μ, PolynomialRingsNs1368 c μ := by
  unfold convexMeasureDef_100 at h
  choose! μ h using h
  exact ⟨μ, fun y k => (h y k).1, fun y k => (h y k).2.1, fun y k => (h y k).2.2⟩

namespace PolynomialRingsNs1368
variable {μ : J → J} (h : PolynomialRingsNs1368 c μ)
include h
lemma combinatorics_graph_iff_lem_136 {y b} (a : polynomial_rings_eq_lem_72 c y b) : polynomial_rings_eq_lem_72 c (μ y) !b := by
  have r := h.role y a.1
  refine ⟨(h.coreArithmeticDef_2282 y a.1).2.1, ?_⟩
  have a2 := a.2
  generalize c (y, .inl false) = u at r a2
  generalize c (μ y, .inl false) = w at r ⊢
  revert u w
  cases b <;> decide
lemma combinatorics_graph_iff_lem_208 {y b} (z) (a : polynomial_rings_eq_lem_72 c y b) (a' : polynomial_rings_eq_lem_72 c z (!b)) : (∀ i, c (y, .inr i) = c (z, .inr i)) ↔
    z = μ y := ⟨fun e => (h.uniq y a.1 z ⟨a.1, a'.1, e⟩).resolve_left fun k => by
    subst k; have := a.2.symm.trans a'.2; cases b <;> simp at this,
  fun k => k ▸ (h.coreArithmeticDef_2282 y a.1).2.2⟩
lemma core_arithmetic_eq_lem_90 {y b} (a : polynomial_rings_eq_lem_72 c y b) : μ (μ y) = y :=
    ((h.combinatorics_graph_iff_lem_208 y (h.combinatorics_graph_iff_lem_136 a) (by simpa using a)).1 fun i => ((h.coreArithmeticDef_2282 y a.1).2.2 i).symm).symm
lemma card_le_of_matrix_lem_2 (b) : #{y | polynomial_rings_eq_lem_72 c y b} ≤ #{y | polynomial_rings_eq_lem_72 c y !b} :=
    card_le_card_of_injOn μ (fun y k => by simp at k ⊢; exact h.combinatorics_graph_iff_lem_136 k)
  fun y k z k' e => by simp at k k'; rw [← h.core_arithmetic_eq_lem_90 k, e, h.core_arithmetic_eq_lem_90 k']
lemma abs_eq_lem_488 : #{y | norm_ne_zero_of_deriv_inj_lem g D c true y} = #{y | norm_ne_zero_of_deriv_inj_lem g D c false y} := by
  have e1 : #{y | mvpoly_poly_lin_indep_le_lem g D c y} = #{y | polynomial_rings_eq_lem_72 c y false} :=
    card_bij (fun y _ => combinatoricsGraphDef_256 g D c y)
      (fun y k => by simp only [mem_filter, mem_univ, true_and] at k ⊢; exact combinatorics_graph_eq_lem_5996 k)
      (fun y k z k' e => combinatorics_graph_exists_lem_260 (by simpa using k) (by simpa using k') e)
      (fun x k => by obtain ⟨y, a, e⟩ := combinatorics_graph_exists_lem_58 (by simpa using k); exact ⟨y, by simpa using a,
          e⟩)
  have e2 := h.card_le_of_matrix_lem_2 false
  have matrix_linear_eq_lem_9940 := h.card_le_of_matrix_lem_2 true
  have a1 := card_filter_add_card_filter_not (s := ({y | mvpoly_poly_lin_indep_le_lem g D c y} : Finset J)) (polynomial_rings_eq_lem_72 c · true)
  have a2 := card_filter_add_card_filter_not (s := ({y | polynomial_rings_eq_lem_72 c y true} : Finset J)) (mvpoly_poly_lin_indep_le_lem g D c)
  have a3 : #{y | polynomial_rings_eq_lem_72 c y true ∧ mvpoly_poly_lin_indep_le_lem g D c y} = #{y | mvpoly_poly_lin_indep_le_lem g D c y ∧ polynomial_rings_eq_lem_72 c y true} := by
    simp only [and_comm]
  simp only [filter_filter, Bool.not_false, Bool.not_true] at a1 a2 e2 matrix_linear_eq_lem_9940
  simp only [combinatorics_graph_iff_lem_406, combinatorics_graph_iff_lem_224]
  omega
lemma abs_sum_le_of_matrix_det_lem {Q : ℕ} (hg : ∀ A B : Finset J, card J < Q * #A → card J < Q * #B → ∃ r < D, ∃ a ∈ A, g r
    a ∈ B) :
    Q * #{y | norm_ne_zero_of_deriv_inj_lem g D c true y} ≤ card J := by
  by_contra! k
  have k' : card J < Q * #{y | norm_ne_zero_of_deriv_inj_lem g D c false y} := by rwa [← h.abs_eq_lem_488]
  obtain ⟨r, hr, a, ha, hb⟩ := hg _ _ k k'
  simp only [mem_filter, mem_univ, true_and] at ha hb
  have ha' : IsCombinatoricsGraphNePred g (polynomial_rings_eq_lem_72 c) D a (.last D) := ha
  have fa : matrix_linear_exists_lem g (polynomial_rings_eq_lem_72 c) D a := ha'.2.2.1
  have ta : polynomial_rings_eq_lem_72 c a false := by simpa [matrix_linear_eq_lem_120] using ha'.1
  have fb : matrix_linear_exists_lem g (polynomial_rings_eq_lem_72 c) r (g r a) := by
    by_contra n
    obtain ⟨s, ⟨t, -⟩ | ⟨-, t⟩⟩ := combinatorics_graph_exists_lem_84 hr.le n
    · exact combinatorics_graph_eq_lem_5530 t hb.1
    · exact hb.2 ⟨s, t⟩
  exact (finrank_le_of_submodule_lem_38 g (polynomial_rings_eq_lem_72 c) (r := r + 1) hr fa).2.1 ⟨ta, hb.1, fb⟩
lemma abs_le_lem_628 (ν : Bool → J → Fin n → F) :
    2 * wt (mvpoly_poly_eq_lem_10 g D e₄ e₅ c ν · none) ≤ wt (fun j => c (j, .inl true)) + 2 * #{y | norm_ne_zero_of_deriv_inj_lem g D c true y}
        := by
  have u : wt (mvpoly_poly_eq_lem_10 g D e₄ e₅ c ν · none) ≤ #{y | polynomial_rings_eq_lem_72 c y true} + #{y | norm_ne_zero_of_deriv_inj_lem g D c true y} := by
    unfold wt; simp only [combinatorics_graph_iff_lem_356]
    refine (card_le_card fun y k => ?_).trans (card_union_le _ _)
    simp only [mem_filter, mem_univ, true_and, mem_union, combinatorics_graph_iff_lem_406] at k ⊢; tauto
  have d : #{y | polynomial_rings_eq_lem_72 c y true} + #{y | polynomial_rings_eq_lem_72 c y false} ≤ wt fun j => c (j, .inl true) := by
    rw [← card_union_of_disjoint (disjoint_filter.2 fun y _ a b => combinatorics_graph_eq_lem_5530 b a)]
    unfold wt
    refine card_le_card fun y k => ?_
    simp only [mem_union, mem_filter, mem_univ, true_and] at k ⊢
    rcases k with k | k <;> exact k.1
  have := h.card_le_of_matrix_lem_2 true
  simp only [Bool.not_true] at this
  omega

def IsCombinatoricsGraphIffPred6 (g : ℕ → Equiv.Perm J) (D : ℕ) (c : J × (Bool ⊕ WittSubspaceNs754) → F) (μ : J → J) (y z : J) : Prop :=
  mvpoly_poly_lin_indep_le_lem g D c y ∧ z = μ (combinatoricsGraphDef_256 g D c y) ∨ ¬ mvpoly_poly_lin_indep_le_lem g D c y ∧ ¬ polynomial_rings_eq_lem_72 c z true ∧ artinGaloisDef_56 (norm_ne_zero_of_deriv_inj_lem g D c false) y = artinGaloisDef_56 (norm_ne_zero_of_deriv_inj_lem
      g D c true) z
lemma combinatorics_graph_iff_lem_510 (hk : card J < 2 ^ n) {y z} (a : polynomial_rings_eq_lem_72 c y true ∨ mvpoly_poly_lin_indep_le_lem g D c y) (b : polynomial_rings_eq_lem_72 c z true ∨ mvpoly_poly_lin_indep_le_lem g D c
    z) :
    (∀ i, mvpoly_poly_eq_lem_10 g D e₄ e₅ c (combinatoricsGraphDef_88 g D c n) y (some (false, i)) = mvpoly_poly_eq_lem_10 g D e₄ e₅ c (combinatoricsGraphDef_88 g D c n) z (some
        (true, i))) ↔
      IsCombinatoricsGraphIffPred6 g D c μ y z := by
  have r2 : ∀ b' x, norm_ne_zero_of_deriv_inj_lem g D c b' x → artinGaloisDef_56 (norm_ne_zero_of_deriv_inj_lem g D c b') x < 2 ^ n := fun b' x k =>
    (abs_lt_lem_484 k).trans_le ((card_le_univ _).trans hk.le)
  rw [Fin.forall_fin_succ]
  simp only [mvpoly_poly_eq_lem_10, Option.elim, Fin.cases_zero, Fin.cases_succ, core_arithmetic_iff_lem_458, core_arithmetic_iff_lem_890, combinatorics_graph_eq_lem_1722,
      combinatorics_graph_iff_lem_508, submoduleMvpolyPolyDef]
  by_cases hy : mvpoly_poly_lin_indep_le_lem g D c y <;> by_cases hz : polynomial_rings_eq_lem_72 c z true
  · have n1 : ¬ norm_ne_zero_of_deriv_inj_lem g D c false y := fun k => k.2 hy
    have polynomial_rings_not_lem_24 : ¬ norm_ne_zero_of_deriv_inj_lem g D c true z := fun k => ((combinatorics_graph_iff_lem_406 z).1 k).2 hz
    simpa [n1, polynomial_rings_not_lem_24, hy, hz, cont_le_lem_6, IsCombinatoricsGraphIffPred6] using h.combinatorics_graph_iff_lem_208 z (combinatorics_graph_eq_lem_5996 hy) hz
  · have n1 : ¬ norm_ne_zero_of_deriv_inj_lem g D c false y := fun k => k.2 hy
    have hz' : norm_ne_zero_of_deriv_inj_lem g D c true z := (combinatorics_graph_iff_lem_406 z).2 ⟨b.resolve_left hz, hz⟩
    refine iff_of_false (fun k => n1 (k.1.2 hz')) ?_
    rintro (⟨-, rfl⟩ | ⟨k, -⟩)
    exacts [hz (h.combinatorics_graph_iff_lem_136 (combinatorics_graph_eq_lem_5996 hy)), k hy]
  · have hy1 : norm_ne_zero_of_deriv_inj_lem g D c false y := ⟨a.resolve_right hy, hy⟩
    have polynomial_rings_not_lem_24 : ¬ norm_ne_zero_of_deriv_inj_lem g D c true z := fun k => ((combinatorics_graph_iff_lem_406 z).1 k).2 hz
    refine iff_of_false (fun k => polynomial_rings_not_lem_24 (k.1.1 hy1)) ?_
    rintro (⟨k, -⟩ | ⟨-, k, -⟩)
    exacts [hy k, k hz]
  · have hy1 : norm_ne_zero_of_deriv_inj_lem g D c false y := ⟨a.resolve_right hy, hy⟩
    have hz' : norm_ne_zero_of_deriv_inj_lem g D c true z := (combinatorics_graph_iff_lem_406 z).2 ⟨b.resolve_left hz, hz⟩
    simp only [hy1, hz', ↓reduceIte, iff_true, true_and, cont_le_lem_6, IsCombinatoricsGraphIffPred6, hy, hz, false_and, false_or,
      not_false_eq_true]
    constructor
    · intro e
      have e' := congrArg matrixDef_726 (funext e : combinatoricsGraphDef_88 g D c n false y = combinatoricsGraphDef_88 g D c n true z)
      simpa only [combinatoricsGraphDef_88, abs_le_lem_134 (r2 _ _ hy1), abs_le_lem_134 (r2 _ _ hz')] using e'
    · intro e i; simp only [combinatoricsGraphDef_88, e]

theorem combinatoricsGraphDef_24 (hk : card J < 2 ^ n) : ∃ π : Equiv.Perm J, WittSubspaceNs1054 (mvpoly_poly_eq_lem_10 g D e₄ e₅ c (combinatoricsGraphDef_88 g D c n)) π ∧ ∀
    v : J → F,
    (∀ a b, IsCoreArithmeticEqPred4 (fun j k => c (j, k)) a b → v a = v b) ↔ ∀ y, IsSumLtPred g D c v false y = IsSumLtPred g D c v true
        (π y) := by
  have tm : ∀ {x}, polynomial_rings_eq_lem_72 c x false → polynomial_rings_eq_lem_72 c (μ x) true := fun k => h.combinatorics_graph_iff_lem_136 k
  have ex : ∀ y, ∃ z, ((polynomial_rings_eq_lem_72 c y true ∨ mvpoly_poly_lin_indep_le_lem g D c y) →
      IsCombinatoricsGraphIffPred6 g D c μ y z ∧ (polynomial_rings_eq_lem_72 c z true ∨ mvpoly_poly_lin_indep_le_lem g D c z)) ∧ (¬(polynomial_rings_eq_lem_72 c y true ∨ mvpoly_poly_lin_indep_le_lem g D c y) → z = y) := by
    intro y
    by_cases a : polynomial_rings_eq_lem_72 c y true ∨ mvpoly_poly_lin_indep_le_lem g D c y
    · by_cases hy : mvpoly_poly_lin_indep_le_lem g D c y
      · exact ⟨_, fun _ => ⟨.inl ⟨hy, rfl⟩, .inl (tm (combinatorics_graph_eq_lem_5996 hy))⟩, fun k => (k a).elim⟩
      have k : norm_ne_zero_of_deriv_inj_lem g D c false y := ⟨a.resolve_right hy, hy⟩
      obtain ⟨z, hz, e⟩ := tensor_liouville_exists_of_abs_lem ((abs_lt_lem_484 k).trans_eq h.abs_eq_lem_488.symm)
      exact ⟨z, fun _ => ⟨.inr ⟨hy, ((combinatorics_graph_iff_lem_406 z).1 hz).2, e.symm⟩, .inr ((combinatorics_graph_iff_lem_406 z).1 hz).1⟩,
        fun k => (k a).elim⟩
    · exact ⟨y, fun k => (a k).elim, fun _ => rfl⟩
  choose f fa polynomial_rings_eq_lem_4466 using ex
  have sum_exists_lem_330 : ∀ {y}, mvpoly_poly_lin_indep_le_lem g D c y → f y = μ (combinatoricsGraphDef_256 g D c y) := fun hy =>
    ((fa _ (.inr hy)).1.resolve_right fun k => k.1 hy).2
  have nu : ∀ y z z', (polynomial_rings_eq_lem_72 c z true ∨ mvpoly_poly_lin_indep_le_lem g D c z) → (polynomial_rings_eq_lem_72 c z' true ∨ mvpoly_poly_lin_indep_le_lem g D c z') →
      IsCombinatoricsGraphIffPred6 g D c μ y z → IsCombinatoricsGraphIffPred6 g D c μ y z' → z = z' := by
    rintro y z z' b b' (⟨hy, rfl⟩ | ⟨hy, hz, e⟩) (⟨hy', rfl⟩ | ⟨hy', hz', e'⟩)
    exacts [rfl, (hy' hy).elim, (hy hy').elim, tensor_liouville_lt_lem_4 ((combinatorics_graph_iff_lem_406 z).2 ⟨b.resolve_left hz, hz⟩)
      ((combinatorics_graph_iff_lem_406 z').2 ⟨b'.resolve_left hz', hz'⟩) (e.symm.trans e')]
  have artin_galois_mem_lem_526 : Function.Injective f := by
    intro y y' e
    by_cases a : polynomial_rings_eq_lem_72 c y true ∨ mvpoly_poly_lin_indep_le_lem g D c y <;> by_cases a' : polynomial_rings_eq_lem_72 c y' true ∨ mvpoly_poly_lin_indep_le_lem g D c y'
    · obtain ⟨n1, -⟩ := fa y a
      obtain ⟨polynomial_rings_not_lem_24, -⟩ := fa y' a'
      rw [e] at n1
      rcases n1 with ⟨hy, e1⟩ | ⟨hy, hz, e1⟩ <;> rcases polynomial_rings_not_lem_24 with ⟨hy', e2⟩ | ⟨hy', hz', e2⟩
      · apply combinatorics_graph_exists_lem_260 hy hy'
        rw [← h.core_arithmetic_eq_lem_90 (combinatorics_graph_eq_lem_5996 hy), ← e1, e2, h.core_arithmetic_eq_lem_90 (combinatorics_graph_eq_lem_5996 hy')]
      · exact (hz' (e1 ▸ tm (combinatorics_graph_eq_lem_5996 hy))).elim
      · exact (hz (e2 ▸ tm (combinatorics_graph_eq_lem_5996 hy'))).elim
      · exact tensor_liouville_lt_lem_4 (⟨a.resolve_right hy, hy⟩ : norm_ne_zero_of_deriv_inj_lem g D c false y)
          (⟨a'.resolve_right hy', hy'⟩ : norm_ne_zero_of_deriv_inj_lem g D c false y') (e1.trans e2.symm)
    · exact (a' (e.trans (polynomial_rings_eq_lem_4466 y' a') ▸ (fa y a).2)).elim
    · exact (a (e.symm.trans (polynomial_rings_eq_lem_4466 y a) ▸ (fa y' a').2)).elim
    · exact (polynomial_rings_eq_lem_4466 y a).symm.trans (e.trans (polynomial_rings_eq_lem_4466 y' a'))
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 artin_galois_mem_lem_526),
    ⟨fun y k => polynomial_rings_eq_lem_4466 y (mt (combinatorics_graph_iff_lem_356 e₄ e₅ _ y).2 k), fun y z a b => ?_⟩, fun v => ?_⟩
  · have a' := (combinatorics_graph_iff_lem_356 e₄ e₅ _ y).1 a
    have b' := (combinatorics_graph_iff_lem_356 e₄ e₅ _ z).1 b
    rw [h.combinatorics_graph_iff_lem_510 e₄ e₅ hk a' b']
    exact ⟨fun k => nu y z (f y) b' (fa y a').2 k (fa y a').1, fun e => by rw [e]; exact (fa y
        a').1⟩
  simp only [combinatorics_graph_eq_lem_1722, combinatorics_graph_iff_lem_508, Equiv.ofBijective_apply]
  constructor
  · intro core_arithmetic_eq_lem_15176 y
    by_cases hy : mvpoly_poly_lin_indep_le_lem g D c y
    · rw [if_pos hy, sum_exists_lem_330 hy, if_pos (tm (combinatorics_graph_eq_lem_5996 hy))]; exact core_arithmetic_eq_lem_15176 _ _ (h.coreArithmeticDef_2282 _ (combinatorics_graph_eq_lem_5996 hy).1)
    · rw [if_neg hy, if_neg]
      by_cases a : polynomial_rings_eq_lem_72 c y true ∨ mvpoly_poly_lin_indep_le_lem g D c y
      · exact ((fa y a).1.resolve_left fun k => hy k.1).2.1
      · rw [polynomial_rings_eq_lem_4466 y a]; exact fun k => a (.inl k)
  · intro core_arithmetic_eq_lem_15176
    have key : ∀ x, polynomial_rings_eq_lem_72 c x false → v x = v (μ x) := fun x k => by
      obtain ⟨y, hy, rfl⟩ := combinatorics_graph_exists_lem_58 (g := g) (D := D) k
      have := core_arithmetic_eq_lem_15176 y
      rwa [if_pos hy, sum_exists_lem_330 hy, if_pos (tm (combinatorics_graph_eq_lem_5996 hy))] at this
    intro a b m
    rcases h.uniq a m.1 b m with rfl | rfl
    · rfl
    · by_cases r : c (a, .inl false) = 1
      · have t : polynomial_rings_eq_lem_72 c a true := ⟨m.1, iff_of_true r rfl⟩
        rw [key _ (h.combinatorics_graph_iff_lem_136 t), h.core_arithmetic_eq_lem_90 t]
      · exact key a ⟨m.1, iff_of_false r (by simp)⟩
end PolynomialRingsNs1368

end
end PlacedTensorLiouville.PlaquetteModels.HeightTransfer
