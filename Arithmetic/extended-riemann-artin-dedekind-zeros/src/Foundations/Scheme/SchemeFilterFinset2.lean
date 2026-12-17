module
public import Foundations.Scheme.SchemeNhdsFilterLe2
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Topology.Order.Monotone
public import Mathlib.Analysis.Real.Cardinality
public import Foundations.Finset.FinsetSumProdLe2

@[expose] public section
namespace aux_sym_360
open Finset aux_sym_6343 Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable {K V J X Y : Type} [Field K] [Fintype V] [DecidableEq V] [Inhabited V] [Fintype J]
  [DecidableEq J] [Fintype X] [Fintype Y] {φ : aux_decl_822 K V → ℝ}
instance : Inhabited (V ⊕ J) := ⟨.inl default⟩
def aux_sym_4629 (f : J → X → K) (T : (V ⊕ J → X) → K) (x : V → X) : K :=
  ∑ t : J → X, (∏ j, f j (t j)) * T (Sum.elim x t)
def aux_sym_4565 (J : Type) (T : (V → X) → K) (z : V ⊕ J → X) : K := T fun v => z (.inl v)
lemma aux_exists_lem_130 {S : (V ⊕ J → X) → K} {T : (V ⊕ J → Y) → K} (h : AuxNs451 S T) (f) :
    ∃ f', AuxNs451 (aux_sym_4629 f S) (aux_sym_4629 f' T) := by
  obtain ⟨A, hA⟩ := h
  have e (F : (V ⊕ J → Y) → K) : ∑ w, F w = ∑ y, ∑ s, F (Sum.elim y s) := by
    rw [← (Equiv.sumArrowEquivProdArrow V J Y).symm.sum_comp, Fintype.sum_prod_type]; rfl
  refine ⟨fun j b => ∑ a, f j a * A (.inr j) a b, fun v => A (.inl v), fun x => ?_⟩
  simp only [aux_sym_4629, hA, e, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.prod_sum,
    Finset.prod_mul_distrib, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring))
lemma sum_prod_lem_18 (f : J → X × Y → K) (S : (V ⊕ J → X) → K) (T : (V ⊕ J → Y) → K) (x) :
    aux_sym_4629 f (aux_sym_6806 S T) x =
    ∑ s : J → X, ∑ t : J → Y, (∏ j, f j (s j, t j)) * (S (Sum.elim (fun v => (x v).1) s) *
      T (Sum.elim (fun v => (x v).2) t)) := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow J (fun _ => X) (fun _ => Y)) _ _
    fun t => ?_
  simp only [aux_sym_4629, aux_sym_6806, Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_mk, Prod.mk.eta]
  congr 3 <;> ext (_ | _) <;> rfl
lemma sum_eq_lem_731 (f : J → X × Y → K) (S : (V → X) → K) (T : (V ⊕ J → Y) → K) :
    aux_sym_4629 f (aux_sym_6806 (aux_sym_4565 J S) T) = aux_sym_6806 S (aux_sym_4629 (fun j t => ∑ s, f j (s, t)) T) := by
  funext x
  rw [sum_prod_lem_18]
  simp only [aux_sym_6806, aux_sym_4629, aux_sym_4565, Sum.elim_inl, Fintype.prod_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable {Z : Type} {D : Z → Z → ℝ} (h : Spec K Z D)
include h
lemma aux_sym_6931 {γ : ℝ → Z} {l : ℝ} (aux_sym_7933 : 0 < l)
    (g : ∀ s ∈ Set.Icc (-1:ℝ) 2, ∀ t ∈ Set.Icc (-1:ℝ) 2, D (γ s) (γ t) = |s - t| * l) (z) :
    2 * D (γ 0) z ^ 2 + 2 * l ^ 2 ≤ D (γ 1) z ^ 2 + D (γ (-1)) z ^ 2 := by
  have I := scheme_lem_56 K
  obtain ⟨N, n, n0, n1⟩ := M.AuxNs6477.flat I (L := fun s => l⁻¹ * D (γ s) z)
    ⟨Z, _, z, γ, I.scale h _ (inv_pos.2 aux_sym_7933), fun s a t b => by simp only [g s a t b]; field_simp,
      fun _ => rfl⟩
  have sq {a r} (hr : N a ≤ r) := pow_le_pow_left₀ (by simpa using I.aux_sym_6 n.1 a 0) hr 2
  have p := (aux_lem_62 n (0, -1) (1, 0)).ge.trans (add_le_add
    (sq (by simpa using n1 1 (by norm_num))) (sq (by simpa using n1 (-1) (by norm_num))))
  rw [n0, n.2.2] at p; field_simp at p; linarith
lemma aux_le_lem_4459 (x y v u) :
    D x v ^ 2 + D y u ^ 2 ≤ D x y ^ 2 + D v y ^ 2 + D v u ^ 2 + D x u ^ 2 := by
  have I := scheme_lem_56 K
  obtain ⟨W, E, i, m, hW, hi, m1, aux_sym_1112, -⟩ := I.sat h
  have nn := I.aux_sym_6 hW
  have hm : ∀ r ∈ Set.Icc (0:ℝ) 1, ∀ r' ∈ Set.Icc (0:ℝ) 1,
      E (m x v r) (m x v r') = |r - r'| * D x v := fun r hr r' hr' => by
    refine (aux_sym_1112 x v r hr r' hr').antisymm ?_
    have a := (m1 x v r hr).1; have a' := (m1 x v r' hr').1
    rw [hi] at a a'
    rw [← abs_of_nonneg (I.aux_sym_6 h x v), ← abs_mul, abs_le]
    constructor <;> linarith [I.aux_sym_9805 hW (i x) (m x v r) (m x v r'),
      I.aux_sym_9805 hW (i x) (m x v r') (m x v r), I.comm hW (m x v r) (m x v r')]
  have k (z) : 2 * E (m x v (1 / 2)) (i z) ^ 2 + D x v ^ 2 / 2 ≤ D x z ^ 2 + D v z ^ 2 := by
    have e0 := pow_le_pow_left₀ (nn ..) (show E (m x v 0) (i z) ≤ D x z by
      linarith [I.aux_sym_9805 hW (m x v 0) (i x) (i z), I.comm hW (m x v 0) (i x),
        (m1 x v 0 (by simp)).1, hi x z]) 2
    have e1 := pow_le_pow_left₀ (nn ..) (show E (m x v 1) (i z) ≤ D v z by
      linarith [I.aux_sym_9805 hW (m x v 1) (i v) (i z), (m1 x v 1 (by simp)).2, hi v z]) 2
    rcases (I.aux_sym_6 h x v).eq_or_lt with aux_sym_7933 | aux_sym_7933
    · have b r (hr : r ∈ Set.Icc (0:ℝ) 1) := pow_le_pow_left₀ (nn ..)
        ((I.aux_sym_9805 hW (m x v (1 / 2)) (m x v r) (i z)).trans_eq
          (by rw [hm _ (by norm_num) r hr, ← aux_sym_7933, mul_zero, zero_add])) 2
      rw [← aux_sym_7933]; linarith [b 0 (by simp), b 1 (by simp)]
    have b (c σ : ℝ) (e : |σ| = 1 / 4) (H : ∀ s ∈ Set.Icc (-1:ℝ) 2, c + s * σ ∈ Set.Icc (0:ℝ) 1) :=
      aux_sym_6931 hW (γ := fun s => m x v (c + s * σ)) (l := D x v / 4) (by positivity)
        (fun s a t b => by
          rw [hm _ (H s a) _ (H t b), add_sub_add_left_eq_sub, ← sub_mul, abs_mul, e]; ring) (i z)
    have aux_sym_8407 := b (1 / 4) (1 / 4) (by norm_num) fun s a => ⟨by linarith [a.1], by linarith [a.2]⟩
    have aux_sym_6691 := b (1 / 2) (1 / 4) (by norm_num) fun s a => ⟨by linarith [a.1], by linarith [a.2]⟩
    have aux_sym_5404 := b (3 / 4) (-(1 / 4)) (by norm_num) fun s a => ⟨by linarith [a.2], by linarith [a.1]⟩
    norm_num at aux_sym_8407 aux_sym_6691 aux_sym_5404 ⊢; linarith
  have t := pow_le_pow_left₀ (nn ..) (I.aux_sym_9805 hW (i y) (m x v (1 / 2)) (i u)) 2
  rw [hi, I.comm hW (i y)] at t
  linarith [k y, k u, sq_nonneg (E (m x v (1 / 2)) (i y) - E (m x v (1 / 2)) (i u))]
omit h

variable {L P Q Θ : Type} [Fintype L] [DecidableEq L] [Fintype P] [DecidableEq P] [Fintype Q]
  [Fintype Θ]

end
end aux_sym_360
