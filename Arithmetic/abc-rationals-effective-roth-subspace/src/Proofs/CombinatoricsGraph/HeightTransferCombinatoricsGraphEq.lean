module

public import Proofs.CombinatoricsGraph.HeightTransferCombinatoricsGraphNs194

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
  choose s a b using h
  exact ⟨univ.biUnion s, card_biUnion_le.trans (sum_le_card_nsmul _ _ _ fun k _ => a k), fun x y e =>
    funext fun k => b k x y fun i h => e i (mem_biUnion.2 ⟨k, mem_univ _, h⟩)⟩

section
variable (g : ℕ → Equiv.Perm J) (ty : J → Bool → Prop)
def matrix_linear_exists_lem : ℕ → J → Prop
  | 0, _ => True
  | r + 1, j => matrix_linear_exists_lem r j ∧ ¬ (ty j false ∧ ty (g r j) true ∧ matrix_linear_exists_lem r (g r j)) ∧
      ¬ (ty j true ∧ ty ((g r)⁻¹ j) false ∧ matrix_linear_exists_lem r ((g r)⁻¹ j))
lemma finrank_le_of_submodule_lem_38 {r r' j} (h : r ≤ r') : matrix_linear_exists_lem g ty r' j → matrix_linear_exists_lem g ty r j := by
  induction h with
  | refl => exact id
  | step _ i => exact fun h => i h.1
lemma combinatorics_graph_eq_lem_2992 {ty : (ι → F) → J → Bool → Prop} (h : ∀ j, CoreArithmeticNs818 2 (ty · j)) (r j) :
    CoreArithmeticNs818 (2 * 6 ^ r) fun x => (ty x j, matrix_linear_exists_lem g (ty x) r j) := by
  induction r generalizing j with
  | zero => exact (h j).IsCoreArithmeticEqPred2 (CoreArithmeticNs818.const (A := 0) ()) fun a _ => (a, True)
  | succ r i => exact ((i j).IsCoreArithmeticEqPred2 ((i (g r j)).IsCoreArithmeticEqPred2 (i ((g r)⁻¹ j)) Prod.mk) fun a b => (a.1, a.2 ∧
      ¬ (a.1 false ∧ b.1.1 true ∧ b.1.2) ∧ ¬ (a.1 true ∧ b.2.1 false ∧ b.2.2))).mono (by omega)
variable (D : ℕ)
def matrix_linear_eq_lem_120 (r : Fin (D + 1)) : Equiv.Perm J := if r.1 = D then 1 else g r
def IsCombinatoricsGraphNePred (y : J) (r : Fin (D + 1)) : Prop := ty ((matrix_linear_eq_lem_120 g D r)⁻¹ y) false ∧ matrix_linear_exists_lem g ty r ((matrix_linear_eq_lem_120 g D r)⁻¹ y) ∧ matrix_linear_exists_lem g ty r y ∧
  (r.1 ≠ D → ty y true)
variable {g ty D}
lemma combinatorics_graph_not_lem_48 {y r r'} (h : IsCombinatoricsGraphNePred g ty D y r) (l : r.1 < r') (l' : r' ≤ D) :
    ¬ matrix_linear_exists_lem g ty r' y ∧ ¬ matrix_linear_exists_lem g ty r' ((matrix_linear_eq_lem_120 g D r)⁻¹ y) := by
  have n : r.1 ≠ D := by omega
  simp only [IsCombinatoricsGraphNePred, matrix_linear_eq_lem_120, n, ite_false] at h ⊢
  exact ⟨fun f => (finrank_le_of_submodule_lem_38 _ _ l f).2.2 ⟨h.2.2.2 n, h.1, h.2.1⟩, fun f => (finrank_le_of_submodule_lem_38 _ _ l f).2.1
    ⟨h.1, by simpa using h.2.2.2 n, by simpa using h.2.2.1⟩⟩
lemma combinatorics_graph_eq_lem_592 {y y' r r'} (h : IsCombinatoricsGraphNePred g ty D y r) (h' : IsCombinatoricsGraphNePred g ty D y' r')
    (e : y = y' ∨ (matrix_linear_eq_lem_120 g D r)⁻¹ y = (matrix_linear_eq_lem_120 g D r')⁻¹ y') : r = r' := by
  have := combinatorics_graph_not_lem_48 h (r' := r') (l' := r'.is_le); have := combinatorics_graph_not_lem_48 h' (r' := r) (l' := r.is_le)
  have := h.2; have := h'.2; grind
lemma combinatorics_graph_exists_lem_84 {j r} (l : r ≤ D) (h : ¬ matrix_linear_exists_lem g ty r j) :
    ∃ s, ty j false ∧ IsCombinatoricsGraphNePred g ty D (matrix_linear_eq_lem_120 g D s j) s ∨ ty j true ∧ IsCombinatoricsGraphNePred g ty D j s := by
  induction r with
  | zero => exact absurd trivial h
  | succ r i =>
    by_cases q : matrix_linear_exists_lem g ty r j
    · exact ⟨⟨r, by omega⟩, by simp [IsCombinatoricsGraphNePred, matrix_linear_eq_lem_120, (Nat.lt_of_succ_le l).ne, q, matrix_linear_exists_lem] at h ⊢; grind⟩
    · exact i (by omega) q
end
def IsCoreArithmeticExistsPred526 {K V : Type} [Zero V] (p : K → Prop) (v : K → V) : V := if h : ∃ k, p k then v h.choose else 0

variable [Fintype J] {WittSubspaceNs754 : Type} [Fintype WittSubspaceNs754] {t n : ℕ} (g : ℕ → Equiv.Perm J) (D : ℕ) (e₄ : WittSubspaceNs754 ↪ Fin t)
  (e₅ : Fin n ↪ Fin t) (c : J × (Bool ⊕ WittSubspaceNs754) → F)

def polynomial_rings_eq_lem_72 (j : J) (b : Bool) : Prop := c (j, .inl true) = 1 ∧ (c (j, .inl false) = 1 ↔ b = true)
def mvpoly_poly_lin_indep_le_lem (y : J) : Prop := ∃ s, IsCombinatoricsGraphNePred g (polynomial_rings_eq_lem_72 c) D y s
def combinatoricsGraphDef_256 (y : J) : J := if h : mvpoly_poly_lin_indep_le_lem g D c y then (matrix_linear_eq_lem_120 g D h.choose)⁻¹ y else y
def norm_ne_zero_of_deriv_inj_lem (b : Bool) (y : J) : Prop := cond b (IsCombinatoricsGraphNePred g (polynomial_rings_eq_lem_72 c) D y (.last D)) (polynomial_rings_eq_lem_72 c y true ∧ ¬ ∃ s, IsCombinatoricsGraphNePred g (polynomial_rings_eq_lem_72 c) D y s)
def submoduleMvpolyPolyDef (y : J) : Fin t → F := Function.extend e₄ (fun i => c (y, .inr i)) 0
def IsSumLtPred (v : J → F) (b : Bool) (y : J) : F :=
  cond b (propIndicator (polynomial_rings_eq_lem_72 c y true) * v y) (IsCoreArithmeticExistsPred526 (IsCombinatoricsGraphNePred g (polynomial_rings_eq_lem_72 c) D y) fun s => v ((matrix_linear_eq_lem_120 g D s)⁻¹ y))
def mvpoly_poly_eq_lem_10 (ν : Bool → J → Fin n → F) (y : J) (i : Option (Bool × Fin (t + 1))) : F :=
  i.elim (propIndicator (polynomial_rings_eq_lem_72 c y true ∨ norm_ne_zero_of_deriv_inj_lem g D c true y)) fun i => Fin.cases (motive := fun _ => F) (propIndicator (norm_ne_zero_of_deriv_inj_lem g D c i.1 y))
    (fun j => if norm_ne_zero_of_deriv_inj_lem g D c i.1 y then Function.extend e₅ (ν i.1 y) 0 j else IsSumLtPred g D c (submoduleMvpolyPolyDef e₄ c · j) i.1 y) i.2
def combinatoricsGraphDef_88 (n : ℕ) (b : Bool) (y : J) : Fin n → F := normDef_18 n (artinGaloisDef_56 (norm_ne_zero_of_deriv_inj_lem g D c b) y)

variable {g D c}
lemma combinatorics_graph_eq_lem_5530 {y} (a : polynomial_rings_eq_lem_72 c y false) : ¬ polynomial_rings_eq_lem_72 c y true := fun b => by simpa using a.2.symm.trans b.2
lemma combinatorics_graph_eq_lem_5996 {y} (h : mvpoly_poly_lin_indep_le_lem g D c y) : polynomial_rings_eq_lem_72 c (combinatoricsGraphDef_256 g D c y) false := by
  simp only [combinatoricsGraphDef_256, dif_pos h]; exact h.choose_spec.1
lemma combinatorics_graph_exists_lem_260 {y z} (h : mvpoly_poly_lin_indep_le_lem g D c y) (h' : mvpoly_poly_lin_indep_le_lem g D c z) (e : combinatoricsGraphDef_256 g D c y = combinatoricsGraphDef_256 g D c z) : y = z := by
  simp only [combinatoricsGraphDef_256, dif_pos h, dif_pos h'] at e
  rw [combinatorics_graph_eq_lem_592 h.choose_spec h'.choose_spec (.inr e)] at e
  exact Equiv.injective _ e
lemma combinatorics_graph_exists_lem_58 {x} (h : polynomial_rings_eq_lem_72 c x false) : ∃ y, mvpoly_poly_lin_indep_le_lem g D c y ∧ combinatoricsGraphDef_256 g D c y = x := by
  obtain ⟨s, k⟩ : ∃ s, IsCombinatoricsGraphNePred g (polynomial_rings_eq_lem_72 c) D (matrix_linear_eq_lem_120 g D s x) s := by
    by_cases f : matrix_linear_exists_lem g (polynomial_rings_eq_lem_72 c) D x
    · exact ⟨.last D, by simp [IsCombinatoricsGraphNePred, matrix_linear_eq_lem_120, h, f]⟩
    · exact (combinatorics_graph_exists_lem_84 le_rfl f).imp fun s k => (k.resolve_right fun k => combinatorics_graph_eq_lem_5530 h k.1).2
  have k' : mvpoly_poly_lin_indep_le_lem g D c _ := ⟨s, k⟩
  exact ⟨_, k', by rw [combinatoricsGraphDef_256, dif_pos k', combinatorics_graph_eq_lem_592 k'.choose_spec k (.inl rfl)]; simp⟩
lemma combinatorics_graph_eq_lem_1722 (v : J → F) (y) : IsSumLtPred g D c v false y = if mvpoly_poly_lin_indep_le_lem g D c y then v (combinatoricsGraphDef_256 g D c y) else 0 := by
  by_cases h : mvpoly_poly_lin_indep_le_lem g D c y
  · rw [if_pos h, combinatoricsGraphDef_256, dif_pos h]; exact dif_pos h
  · rw [if_neg h]; exact dif_neg h
lemma combinatorics_graph_iff_lem_508 (v : J → F) (y) : IsSumLtPred g D c v true y = if polynomial_rings_eq_lem_72 c y true then v y else 0 := by
  by_cases t : polynomial_rings_eq_lem_72 c y true <;> simp [IsSumLtPred, t]
lemma combinatorics_graph_iff_lem_406 (y) : norm_ne_zero_of_deriv_inj_lem g D c true y ↔ mvpoly_poly_lin_indep_le_lem g D c y ∧ ¬ polynomial_rings_eq_lem_72 c y true := by
  refine ⟨fun h => ⟨⟨_, h⟩, combinatorics_graph_eq_lem_5530 (by simpa [matrix_linear_eq_lem_120] using h.1)⟩, fun ⟨⟨s, h⟩, n⟩ => ?_⟩
  obtain rfl : s = .last D := Fin.ext (not_not.1 fun e => n (h.2.2.2 e))
  exact h
lemma combinatorics_graph_iff_lem_224 (y) : norm_ne_zero_of_deriv_inj_lem g D c false y ↔ polynomial_rings_eq_lem_72 c y true ∧ ¬ mvpoly_poly_lin_indep_le_lem g D c y := .rfl
lemma combinatorics_graph_iff_lem_356 (ν : Bool → J → Fin n → F) (y) : mvpoly_poly_eq_lem_10 g D e₄ e₅ c ν y none = 1 ↔ polynomial_rings_eq_lem_72 c y true ∨ mvpoly_poly_lin_indep_le_lem g D c y :=
  core_arithmetic_iff_lem_890.trans (by rw [combinatorics_graph_iff_lem_406]; tauto)

structure PolynomialRingsNs1368 (c : J × (Bool ⊕ WittSubspaceNs754) → F) (μ : J → J) : Prop where
  coreArithmeticDef_2282 : ∀ y, c (y, .inl true) = 1 → IsCoreArithmeticEqPred4 (fun j k => c (j, k)) y (μ y)
  role : ∀ y, c (y, .inl true) = 1 → c (y, .inl false) ≠ c (μ y, .inl false)
  uniq : ∀ y, c (y, .inl true) = 1 → ∀ z, IsCoreArithmeticEqPred4 (fun j k => c (j, k)) y z → z = y ∨ z = μ y

lemma combinatorics_graph_exists_lem_270 (h : convexMeasureDef_100 fun j k => c (j, k)) : ∃ μ, PolynomialRingsNs1368 c μ := by
  choose! μ m1 log_sum_prod_exists_lem abelian_heights_eq_lem_2914 using h
  exact ⟨μ, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩

namespace PolynomialRingsNs1368
variable {μ : J → J} (h : PolynomialRingsNs1368 c μ)
include h
lemma combinatorics_graph_iff_lem_136 {y b} (a : polynomial_rings_eq_lem_72 c y b) : polynomial_rings_eq_lem_72 c (μ y) !b := by
  have two : ∀ a b : F, a ≠ b → (b = 1 ↔ ¬ a = 1) := by decide
  exact ⟨(h.coreArithmeticDef_2282 y a.1).2.1, by rw [two _ _ (h.role y a.1), a.2]; simp⟩
lemma combinatorics_graph_iff_lem_208 {y b} (z) (a : polynomial_rings_eq_lem_72 c y b) (a' : polynomial_rings_eq_lem_72 c z (!b)) : (∀ i, c (y, .inr i) = c (z, .inr i)) ↔ z = μ y :=
  ⟨fun t => (h.uniq y a.1 z ⟨a.1, a'.1, t⟩).resolve_left (by rintro rfl; simpa using a.2.symm.trans a'.2),
    by rintro rfl; exact (h.coreArithmeticDef_2282 y a.1).2.2⟩
lemma core_arithmetic_eq_lem_90 {y b} (a : polynomial_rings_eq_lem_72 c y b) : μ (μ y) = y :=
  ((h.combinatorics_graph_iff_lem_208 _ (h.combinatorics_graph_iff_lem_136 a) (by simpa)).1 fun j => ((h.combinatorics_graph_iff_lem_208 _ a (h.combinatorics_graph_iff_lem_136 a)).2 rfl j).symm).symm
lemma card_le_of_matrix_lem_2 (b) : #{y | polynomial_rings_eq_lem_72 c y b} ≤ #{y | polynomial_rings_eq_lem_72 c y !b} :=
  card_le_card_of_injOn μ (fun y a => by simpa using h.combinatorics_graph_iff_lem_136 (b := b) (by simpa using a)) fun y a z a' e => by
    rw [← h.core_arithmetic_eq_lem_90 (y := y) (b := b) (by simpa using a), e, h.core_arithmetic_eq_lem_90 (b := b) (by simpa using a')]
lemma abs_eq_lem_488 : #{y | norm_ne_zero_of_deriv_inj_lem g D c true y} = #{y | norm_ne_zero_of_deriv_inj_lem g D c false y} := by
  have a : #{y | mvpoly_poly_lin_indep_le_lem g D c y} = #{y | polynomial_rings_eq_lem_72 c y false} := card_bij (fun y _ => combinatoricsGraphDef_256 g D c y)
    (by simpa using fun y => combinatorics_graph_eq_lem_5996) (by simpa using fun y h z => combinatorics_graph_exists_lem_260 h) (by simpa using fun y => combinatorics_graph_exists_lem_58)
  have b := card_filter_add_card_filter_not (s := {y | mvpoly_poly_lin_indep_le_lem g D c y}) (polynomial_rings_eq_lem_72 c · true)
  have b' := card_filter_add_card_filter_not (s := {y | polynomial_rings_eq_lem_72 c y true}) (mvpoly_poly_lin_indep_le_lem g D c)
  have := h.card_le_of_matrix_lem_2 true; have := h.card_le_of_matrix_lem_2 false
  simp only [filter_filter, combinatorics_graph_iff_lem_406, combinatorics_graph_iff_lem_224, and_comm (a := mvpoly_poly_lin_indep_le_lem g D c _) (b := polynomial_rings_eq_lem_72 c _ true), Bool.not_true,
    Bool.not_false] at *
  omega
lemma abs_sum_le_of_matrix_det_lem {Q : ℕ} (hg : ∀ A B : Finset J, card J < Q * #A → card J < Q * #B → ∃ r < D, ∃ a ∈ A, g r a ∈ B) :
    Q * #{y | norm_ne_zero_of_deriv_inj_lem g D c true y} ≤ card J := by
  refine le_of_not_gt fun H => ?_
  obtain ⟨i, hi, x, a, b⟩ := hg _ _ H (h.abs_eq_lem_488 ▸ H)
  have a : IsCombinatoricsGraphNePred .. := (mem_filter.1 a).2
  have b := (mem_filter.1 b).2
  simp only [IsCombinatoricsGraphNePred, matrix_linear_eq_lem_120, Fin.val_last, ite_true] at a
  refine (finrank_le_of_submodule_lem_38 _ _ hi a.2.1).2.1 ⟨a.1, b.1, finrank_le_of_submodule_lem_38 _ _ hi.le (by_contra fun f => ?_)⟩
  obtain ⟨s, f⟩ := combinatorics_graph_exists_lem_84 le_rfl f
  exact f.elim (fun f => combinatorics_graph_eq_lem_5530 f.1 b.1) fun f => b.2 ⟨s, f.2⟩
lemma abs_le_lem_628 (ν : Bool → J → Fin n → F) :
    2 * wt (mvpoly_poly_eq_lem_10 g D e₄ e₅ c ν · none) ≤ wt (fun j => c (j, .inl true)) + 2 * #{y | norm_ne_zero_of_deriv_inj_lem g D c true y} := by
  have a : wt (mvpoly_poly_eq_lem_10 g D e₄ e₅ c ν · none) ≤ _ := (card_le_card fun y h => mem_union.2
    ((core_arithmetic_iff_lem_890.1 (mem_filter.1 h).2).imp (fun t => mem_filter.2 ⟨mem_univ y, t⟩)
      fun t => mem_filter.2 ⟨mem_univ y, t⟩)).trans (card_union_le {y | polynomial_rings_eq_lem_72 c y true} {y | norm_ne_zero_of_deriv_inj_lem g D c true y})
  have b : #{y | polynomial_rings_eq_lem_72 c y true} + #{y | polynomial_rings_eq_lem_72 c y false} ≤ wt fun j => c (j, .inl true) := by
    rw [← card_union_of_disjoint (disjoint_filter.2 fun y _ a b => combinatorics_graph_eq_lem_5530 b a)]
    exact card_le_card fun y h => by
      simp only [mem_union, mem_filter, mem_univ, true_and] at h ⊢; exact h.elim (·.1) (·.1)
  have := h.card_le_of_matrix_lem_2 true
  simp only [Bool.not_true] at this
  omega

def IsCombinatoricsGraphIffPred6 (g : ℕ → Equiv.Perm J) (D : ℕ) (c : J × (Bool ⊕ WittSubspaceNs754) → F) (μ : J → J) (y z : J) : Prop :=
  mvpoly_poly_lin_indep_le_lem g D c y ∧ z = μ (combinatoricsGraphDef_256 g D c y) ∨ ¬ mvpoly_poly_lin_indep_le_lem g D c y ∧ ¬ polynomial_rings_eq_lem_72 c z true ∧ artinGaloisDef_56 (norm_ne_zero_of_deriv_inj_lem g D c false) y = artinGaloisDef_56 (norm_ne_zero_of_deriv_inj_lem g D c true) z
lemma combinatorics_graph_iff_lem_510 (hk : card J < 2 ^ n) {y z} (a : polynomial_rings_eq_lem_72 c y true ∨ mvpoly_poly_lin_indep_le_lem g D c y) (b : polynomial_rings_eq_lem_72 c z true ∨ mvpoly_poly_lin_indep_le_lem g D c z) :
    (∀ i, mvpoly_poly_eq_lem_10 g D e₄ e₅ c (combinatoricsGraphDef_88 g D c n) y (some (false, i)) = mvpoly_poly_eq_lem_10 g D e₄ e₅ c (combinatoricsGraphDef_88 g D c n) z (some (true, i))) ↔
      IsCombinatoricsGraphIffPred6 g D c μ y z := by
  have v : ∀ S j, matrixDef_726 (normDef_18 n (artinGaloisDef_56 S j)) = artinGaloisDef_56 (J := J) S j := fun S j => abs_le_lem_134 ((card_le_univ _).trans_lt hk)
  simp only [IsCombinatoricsGraphIffPred6, mvpoly_poly_eq_lem_10, Option.elim, Fin.forall_fin_succ (n := t), Fin.cases_zero, Fin.cases_succ, combinatorics_graph_eq_lem_1722, combinatorics_graph_iff_lem_508,
    combinatorics_graph_iff_lem_406, combinatorics_graph_iff_lem_224]
  have := fun k : mvpoly_poly_lin_indep_le_lem g D c y => h.combinatorics_graph_iff_lem_136 (combinatorics_graph_eq_lem_5996 k)
  have := fun k : mvpoly_poly_lin_indep_le_lem g D c y => h.combinatorics_graph_iff_lem_208 z (combinatorics_graph_eq_lem_5996 k)
  by_cases p : mvpoly_poly_lin_indep_le_lem g D c y <;> by_cases p' : polynomial_rings_eq_lem_72 c z true <;> simp only [p, p', or_false, false_or] at a b <;>
    simp [p, p', a, b, submoduleMvpolyPolyDef, cont_le_lem_6, combinatoricsGraphDef_88, ← funext_iff (β := fun _ : Fin n => F), ← inj_eq_lem_192.eq_iff, v] <;> grind

theorem combinatoricsGraphDef_24 (hk : card J < 2 ^ n) : ∃ π : Equiv.Perm J, WittSubspaceNs1054 (mvpoly_poly_eq_lem_10 g D e₄ e₅ c (combinatoricsGraphDef_88 g D c n)) π ∧ ∀ v : J → F,
    (∀ a b, IsCoreArithmeticEqPred4 (fun j k => c (j, k)) a b → v a = v b) ↔ ∀ y, IsSumLtPred g D c v false y = IsSumLtPred g D c v true (π y) := by
  choose! π p1 p2 using fun y (a : polynomial_rings_eq_lem_72 c y true ∨ mvpoly_poly_lin_indep_le_lem g D c y) =>
    show ∃ z, (polynomial_rings_eq_lem_72 c z true ∨ mvpoly_poly_lin_indep_le_lem g D c z) ∧ IsCombinatoricsGraphIffPred6 g D c μ y z from by
      by_cases p : mvpoly_poly_lin_indep_le_lem g D c y
      · exact ⟨_, .inl (h.combinatorics_graph_iff_lem_136 (combinatorics_graph_eq_lem_5996 p)), .inl ⟨p, rfl⟩⟩
      · obtain ⟨z, b, e⟩ := tensor_liouville_exists_of_abs_lem (S := norm_ne_zero_of_deriv_inj_lem g D c true)
          ((abs_lt_lem_484 ((combinatorics_graph_iff_lem_224 y).2 ⟨by tauto, p⟩)).trans_eq h.abs_eq_lem_488.symm)
        exact ⟨z, .inr ((combinatorics_graph_iff_lem_406 z).1 b).1, .inr ⟨p, ((combinatorics_graph_iff_lem_406 z).1 b).2, e.symm⟩⟩
  have t1 := fun y (k : mvpoly_poly_lin_indep_le_lem g D c y) => h.combinatorics_graph_iff_lem_136 (combinatorics_graph_eq_lem_5996 k)
  have matrix_linear_le_lem_2088 := fun y (k : mvpoly_poly_lin_indep_le_lem g D c y) => h.core_arithmetic_eq_lem_90 (combinatorics_graph_eq_lem_5996 k)
  obtain ⟨π', hπ⟩ : ∃ π' : Equiv.Perm J, ∀ y, π' y = if polynomial_rings_eq_lem_72 c y true ∨ mvpoly_poly_lin_indep_le_lem g D c y then π y else y :=
    ⟨.ofBijective (fun y => if polynomial_rings_eq_lem_72 c y true ∨ mvpoly_poly_lin_indep_le_lem g D c y then π y else y)
      (Finite.injective_iff_bijective.1 fun y z h => by
        have := p1 y; have := p1 z; have := p2 y; have := p2 z
        have := combinatorics_graph_exists_lem_260 (g := g) (D := D) (c := c) (y := y) (z := z)
        have := combinatorics_graph_iff_lem_224 (g := g) (D := D) (c := c) y; have := combinatorics_graph_iff_lem_224 (g := g) (D := D) (c := c) z
        have := matrix_linear_le_lem_2088 y; have := matrix_linear_le_lem_2088 z; have := tensor_liouville_lt_lem_4 (S := norm_ne_zero_of_deriv_inj_lem g D c false) (i := y) (j := z)
        have := t1 y; have := t1 z
        unfold IsCombinatoricsGraphIffPred6 at *; grind), fun _ => rfl⟩
  refine ⟨π', ⟨fun y k => by rw [hπ, if_neg (mt (combinatorics_graph_iff_lem_356 e₄ e₅ _ y).2 k)], fun y z a b => ?_⟩, fun v => ?_⟩
  · rw [combinatorics_graph_iff_lem_356] at a b
    have := p1 y a; have := p2 y a; have := tensor_liouville_lt_lem_4 (S := norm_ne_zero_of_deriv_inj_lem g D c true) (i := z) (j := π y)
    have := combinatorics_graph_iff_lem_406 (g := g) (D := D) (c := c) z; have := combinatorics_graph_iff_lem_406 (g := g) (D := D) (c := c) (π y)
    rw [h.combinatorics_graph_iff_lem_510 e₄ e₅ hk a b, hπ, if_pos a]; unfold IsCombinatoricsGraphIffPred6 at *; grind
  simp only [combinatorics_graph_eq_lem_1722, combinatorics_graph_iff_lem_508, hπ]
  refine ⟨fun H y => ?_, fun H y z t => ?_⟩
  · have := p2 y; have := t1 y; have := fun k : mvpoly_poly_lin_indep_le_lem g D c y => H _ _ (h.coreArithmeticDef_2282 _ (combinatorics_graph_eq_lem_5996 k).1)
    unfold IsCombinatoricsGraphIffPred6 at *; grind
  have k : ∀ y, polynomial_rings_eq_lem_72 c y false → v y = v (μ y) := fun y t => by
    obtain ⟨y, t', rfl⟩ := combinatorics_graph_exists_lem_58 (g := g) (D := D) t
    have := p2 y; have := t1 y t'; have := H y
    unfold IsCombinatoricsGraphIffPred6 at *; grind
  rcases h.uniq y t.1 z t with rfl | rfl
  · rfl
  by_cases b : c (y, .inl false) = 1
  · rw [k _ (h.combinatorics_graph_iff_lem_136 (b := true) ⟨t.1, by simp [b]⟩), h.core_arithmetic_eq_lem_90 (b := true) ⟨t.1, by simp [b]⟩]
  · exact k y ⟨t.1, by simp [b]⟩
end PolynomialRingsNs1368

end
end PlacedTensorLiouville.PlaquetteModels.HeightTransfer
