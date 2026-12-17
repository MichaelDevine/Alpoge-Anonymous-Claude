module
public import Proofs.Polynomial.PolyZmodPrime7
public import Proofs.Polynomial.PolyZmodPrimeExists

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace aux_sym_9833.AuxNs257
open aux_sym_4249 aux_sym_4249.aux_sym_1256

section Field
variable {k : Type} [Field k]

theorem eq_of_poly_lem_51 {f g : k[X]} (h : IsCoprime f g) {v : OnePoint k}
    (aux_sym_6589 : aux_sym_5435 v f g = 0 ∨ aux_sym_7900 v (aux_sym_6382 f g) (aux_sym_5435 v f g) ≠ 0) : polyCoeffEvalDef_11 f g v = v := by
  induction v using OnePoint.rec with
  | infty =>
    have hf : f.coeff (aux_sym_6382 f g) = 0 := by
      rcases aux_sym_6589 with aux_sym_6589 | aux_sym_6589
      · simp only [AuxNs1091.eq_of_poly_lem_307] at aux_sym_6589
        simp [aux_sym_6589]
      · simp only [AuxNs1091.eq_of_poly_lem_307, AuxNs1091.poly_eq_lem_39] at aux_sym_6589
        exact coeff_eq_zero_of_natDegree_lt (by omega)
    simp [polyCoeffEvalDef_11, aux_sym_177, hf]
  | coe v =>
    have aux_sym_5102 : g.eval v - v * f.eval v = 0 := by
      rcases aux_sym_6589 with aux_sym_6589 | aux_sym_6589
      · simp only [AuxNs1091.eq_of_poly_lem_56] at aux_sym_6589
        have := congrArg (Polynomial.eval v) aux_sym_6589
        simpa using this
      · simp only [AuxNs1091.eq_of_poly_lem_56, AuxNs1091.aux_eq_lem_7340] at aux_sym_6589
        have hr := (rootMultiplicity_pos'.mp (Nat.pos_of_ne_zero aux_sym_6589)).2
        simpa [IsRoot] using hr
    have hf : f.eval v ≠ 0 := by
      intro aux_sym_706
      have hg0 : g.eval v = 0 := by rw [aux_sym_706, mul_zero, sub_zero] at aux_sym_5102; exact aux_sym_5102
      obtain ⟨u, w, huw⟩ := h
      have := congrArg (Polynomial.eval v) huw
      simp [aux_sym_706, hg0] at this
    have hg : g.eval v = v * f.eval v := sub_eq_zero.mp aux_sym_5102
    have hl : polyCoeffEvalDef_11 f g (v : OnePoint k) = aux_sym_177 (f.eval v) (g.eval v) := rfl
    rw [hl, aux_sym_177, if_neg hf, hg, mul_div_assoc, div_self hf, mul_one]

theorem eq_of_poly_lem_217 {f g : k[X]} (h : IsCoprime f g) (a : ℕ) {v : OnePoint k}
    (aux_sym_6589 : polyCoeffEvalDef_11 f g v ≠ v) : aux_sym_2126 a v v f g = -(a : ℤ) := by
  have h0 : aux_sym_5435 v f g ≠ 0 := fun h0 => aux_sym_6589 (eq_of_poly_lem_51 h (Or.inl h0))
  have h1 : aux_sym_7900 v (aux_sym_6382 f g) (aux_sym_5435 v f g) = 0 := by
    by_contra h1
    exact aux_sym_6589 (eq_of_poly_lem_51 h (Or.inr h1))
  rw [AuxNs1091.eq_of_poly_lem_194 a v v h0, h1]
  omega

open Classical in
theorem sum_le_of_poly_finset_lem_5 (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g) :
    aux_sym_2569 a N f g ≤ ∑ v ∈ N with polyCoeffEvalDef_11 f g v = v, (a v : ℤ) - ∑ v ∈ N with polyCoeffEvalDef_11 f g v ≠ v, (a v : ℤ) -
      2 * aux_sym_6382 f g := by
  unfold aux_sym_2569 auxDef_1133
  rw [← Finset.sum_filter_add_sum_filter_not N (fun v => polyCoeffEvalDef_11 f g v = v)]
  have h1 : ∑ v ∈ N with polyCoeffEvalDef_11 f g v = v, aux_sym_2126 (a v) (id v) (id v) f g ≤
      ∑ v ∈ N with polyCoeffEvalDef_11 f g v = v, (a v : ℤ) :=
    Finset.sum_le_sum fun v _ => AuxNs1091.le_of_poly_lem_75 _ _ _ _ _
  have h2 : ∑ v ∈ N with ¬ polyCoeffEvalDef_11 f g v = v, aux_sym_2126 (a v) (id v) (id v) f g =
      ∑ v ∈ N with ¬ polyCoeffEvalDef_11 f g v = v, -(a v : ℤ) :=
    Finset.sum_congr rfl fun v aux_sym_6589 => eq_of_poly_lem_217 h (a v) (Finset.mem_filter.mp aux_sym_6589).2
  rw [h2, Finset.sum_neg_distrib]
  linarith

open Classical in
theorem card_le_of_poly_finset_lem_2 (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g) (hX : g ≠ f * X) :
    (N.filter fun v => polyCoeffEvalDef_11 f g v = v).card ≤ aux_sym_6382 f g + 1 := by
  set D := aux_sym_6382 f g with h_step_7547
  set q := g - f * X with hq
  have aux_sym_2439 : q ≠ 0 := sub_ne_zero.mpr hX
  have h_step_9062 := AuxNs1091.poly_le_lem_100 f g
  have h_step_234 := AuxNs1091.poly_le_lem_95 f g
  have hcoeff : ∀ M, D ≤ M → q.coeff (M + 1) = - f.coeff M := by
    intro M hM
    rw [hq, coeff_sub, coeff_mul_X, coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < M + 1), zero_sub]
  have h_step_45902 : q.natDegree ≤ D + 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro M hM
    obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    rw [hcoeff M (by omega), coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < M), neg_zero]
  have aux_sym_3753 : ∀ v ∈ N.filter fun v => polyCoeffEvalDef_11 f g v = v, 1 ≤ aux_sym_7900 v (D + 1) q := by
    intro v aux_sym_6589
    have hfix := (Finset.mem_filter.mp aux_sym_6589).2
    induction v using OnePoint.rec with
    | infty =>
      have hf : f.coeff D = 0 := by
        by_contra hf
        have hl : polyCoeffEvalDef_11 f g OnePoint.infty = aux_sym_177 (f.coeff D) (g.coeff D) := rfl
        rw [hl, aux_sym_177, if_neg hf] at hfix
        exact OnePoint.coe_ne_infty _ hfix
      have h_step_13086 : q.natDegree ≤ D := by
        rw [natDegree_le_iff_coeff_eq_zero]
        intro M hM
        obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
        rcases Nat.eq_or_lt_of_le (by omega : D ≤ M) with h_step_38491 | h_step_38491
        · rw [hcoeff M (by omega), ← h_step_38491, hf, neg_zero]
        · rw [hcoeff M (by omega), coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < M), neg_zero]
      rw [AuxNs1091.poly_eq_lem_39]
      omega
    | coe v =>
      have hl : polyCoeffEvalDef_11 f g (v : OnePoint k) = aux_sym_177 (f.eval v) (g.eval v) := rfl
      have hf : f.eval v ≠ 0 := by
        intro aux_sym_706
        rw [hl, aux_sym_177, if_pos aux_sym_706] at hfix
        exact OnePoint.coe_ne_infty _ hfix.symm
      rw [hl, aux_sym_177, if_neg hf, OnePoint.coe_eq_coe] at hfix
      have hg : g.eval v = v * f.eval v := (div_eq_iff hf).mp hfix
      rw [AuxNs1091.aux_eq_lem_7340]
      apply Nat.one_le_iff_ne_zero.mpr
      apply Nat.pos_iff_ne_zero.mp
      apply (rootMultiplicity_pos aux_sym_2439).mpr
      simp [hq, IsRoot, hg, mul_comm]
  calc (N.filter fun v => polyCoeffEvalDef_11 f g v = v).card
      = ∑ v ∈ N.filter (fun v => polyCoeffEvalDef_11 f g v = v), 1 := by rw [Finset.card_eq_sum_ones]
    _ ≤ ∑ v ∈ N.filter (fun v => polyCoeffEvalDef_11 f g v = v), aux_sym_7900 v (D + 1) q := Finset.sum_le_sum aux_sym_3753
    _ ≤ D + 1 := AuxNs1091.sum_le_of_poly_finset_lem_4 aux_sym_2439 h_step_45902 _

theorem ne_of_poly_lem_2 {f g : k[X]} (h : IsCoprime f g) (hD : aux_sym_6382 f g = 0) : g ≠ f * X := by
  rintro rfl
  have h1 : IsCoprime f (f * X ^ 1) := by rwa [pow_one]
  have := AuxNs1091.eq_of_poly_lem_48 h1
  rw [pow_one] at this
  omega

end Field

section Frobenius
variable {p : ℕ} [Fact p.Prime]

private theorem zmod_eq_lem_79 (f : (ZMod p)[X]) (i : ℕ) : f ^ p ^ i = expand (ZMod p) (p ^ i) f := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, pow_mul, ih, ← ZMod.expand_card, ← expand_mul, mul_comm]

private theorem eq_of_zmod_lem_260 (f g : (ZMod p)[X]) (i : ℕ) : polyCoeffEvalDef_11 (f ^ p ^ i) (g ^ p ^ i) = polyCoeffEvalDef_11 f g := by
  rw [zmod_eq_lem_79, zmod_eq_lem_79, AuxNs6564.eq_of_zmod_lem_28]

private theorem le_of_zmod_lem_9 {f g : (ZMod p)[X]} (hW : wronskian f g ≠ 0) : 1 ≤ aux_sym_6382 f g := by
  have := AuxNs1091.poly_le_lem_37 hW
  omega

theorem zmod_ne_zero_lem_20 {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : aux_sym_6382 f g ≠ 0) :
    ∃ (r : ℕ) (f₀ g₀ : (ZMod p)[X]), f = f₀ ^ p ^ r ∧ g = g₀ ^ p ^ r ∧ IsCoprime f₀ g₀ ∧
      wronskian f₀ g₀ ≠ 0 ∧ 1 ≤ aux_sym_6382 f₀ g₀ ∧ aux_sym_6382 f g = p ^ r * aux_sym_6382 f₀ g₀ ∧ polyCoeffEvalDef_11 f g = polyCoeffEvalDef_11 f₀ g₀ ∧
      ∀ v, aux_sym_7900 v (aux_sym_6382 f g) (aux_sym_5435 v f g) = p ^ r * aux_sym_7900 v (aux_sym_6382 f₀ g₀) (aux_sym_5435 v f₀ g₀) := by
  obtain ⟨r, f₀, g₀, rfl, rfl, h₀, hW⟩ := AuxNs1091.aux_ne_zero_lem_754 h hD
  have h1 := le_of_zmod_lem_9 hW
  refine ⟨r, f₀, g₀, rfl, rfl, h₀, hW, h1, AuxNs1091.aux_sym_4180 _ _ _, eq_of_zmod_lem_260 _ _ _, ?_⟩
  intro v
  exact AuxNs1091.of_zmod_lem_195 h₀ (by omega) r v

private theorem ne_zero_of_zmod_lem_14 {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : aux_sym_6382 f g ≠ 0)
    (v : OnePoint (ZMod p)) : aux_sym_5435 v f g ≠ 0 :=
  fun hl => hD (AuxNs1091.eq_zero_of_poly_lem_30 h hl)

theorem card_le_of_zmod_finset_lem_7 (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) {r : ℕ}
    {f₀ g₀ : (ZMod p)[X]} (h : IsCoprime f₀ g₀) (hW : wronskian f₀ g₀ ≠ 0) :
    aux_sym_2569 a N (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≤ ((N.card : ℤ) - 2) * p ^ r := by
  have h1 := le_of_zmod_lem_9 hW
  have hFG : IsCoprime (f₀ ^ p ^ r) (g₀ ^ p ^ r) := h.pow
  have aux_sym_8921 := AuxNs1091.aux_sym_4180 f₀ g₀ (p ^ r)
  have hpr : 0 < p ^ r := pow_pos (Fact.out : p.Prime).pos r
  have hD : aux_sym_6382 (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≠ 0 := by
    rw [aux_sym_8921]; exact (Nat.mul_pos hpr (by omega)).ne'
  have h_step_2868 := AuxNs1091.card_sum_le_of_poly_lem hW N
  have h_step_12338 : ∀ v ∈ N, aux_sym_2126 (a v) (id v) (id v) (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≤
      ((p ^ r : ℕ) : ℤ) * (aux_sym_7900 v (aux_sym_6382 f₀ g₀) (aux_sym_5435 v f₀ g₀) : ℤ) := by
    intro v _
    simp only [id]
    rw [AuxNs1091.eq_of_poly_lem_194 _ _ _ (ne_zero_of_zmod_lem_14 hFG hD v),
      AuxNs1091.of_zmod_lem_195 h (by omega) r v]
    push_cast
    rcases le_total (a v : ℤ) ((p : ℤ) ^ r * (aux_sym_7900 v (aux_sym_6382 f₀ g₀) (aux_sym_5435 v f₀ g₀) : ℤ)) with hc | hc
    · exact (min_le_left _ _).trans hc
    · exact (min_le_right _ _).trans (by linarith)
  unfold aux_sym_2569 auxDef_1133
  have hsum := Finset.sum_le_sum h_step_12338
  rw [← Finset.mul_sum] at hsum
  have h_step_28396 : (∑ v ∈ N, (aux_sym_7900 v (aux_sym_6382 f₀ g₀) (aux_sym_5435 v f₀ g₀) : ℤ)) + 2 ≤ 2 * aux_sym_6382 f₀ g₀ + N.card := by
    exact_mod_cast h_step_2868
  rw [aux_sym_8921]
  push_cast at hsum ⊢
  have hp0 : (0 : ℤ) ≤ (p : ℤ) ^ r := by positivity
  nlinarith

theorem sum_le_of_zmod_finset_lem_5 (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (r : ℕ)
    (f₀ g₀ : (ZMod p)[X]) :
    aux_sym_2569 a N (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≤ ∑ v ∈ N, (a v : ℤ) - 2 * p ^ r * aux_sym_6382 f₀ g₀ := by
  unfold aux_sym_2569 auxDef_1133
  rw [AuxNs1091.aux_sym_4180]
  have := Finset.sum_le_sum fun v (_ : v ∈ N) =>
    AuxNs1091.le_of_poly_lem_75 (a v) (id v) (id v) (f₀ ^ p ^ r) (g₀ ^ p ^ r)
  push_cast
  linarith

theorem sum_le_of_zmod_finset_lem_4 (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (r : ℕ)
    {f₀ g₀ : (ZMod p)[X]} (h : IsCoprime f₀ g₀) (h1 : aux_sym_6382 f₀ g₀ = 1) :
    aux_sym_2569 a N (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≤
      ∑ v ∈ N, min (a v : ℤ) (2 * p ^ r - a v) - 2 * p ^ r := by
  have hFG : IsCoprime (f₀ ^ p ^ r) (g₀ ^ p ^ r) := h.pow
  have aux_sym_8921 : aux_sym_6382 (f₀ ^ p ^ r) (g₀ ^ p ^ r) = p ^ r := by
    rw [AuxNs1091.aux_sym_4180, h1, mul_one]
  have hpr : 0 < p ^ r := pow_pos (Fact.out : p.Prime).pos r
  have hD : aux_sym_6382 (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≠ 0 := by rw [aux_sym_8921]; exact hpr.ne'
  unfold aux_sym_2569 auxDef_1133
  rw [aux_sym_8921]
  push_cast
  have h_step_12338 : ∀ v ∈ N, aux_sym_2126 (a v) (id v) (id v) (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≤
      min (a v : ℤ) (2 * (p : ℤ) ^ r - a v) := by
    intro v _
    simp only [id]
    rw [AuxNs1091.eq_of_poly_lem_194 _ _ _ (ne_zero_of_zmod_lem_14 hFG hD v)]
    have ho := AuxNs1091.le_of_poly_lem_30 hFG hD v
    rw [aux_sym_8921] at ho
    have ho' : (aux_sym_7900 v (p ^ r) (aux_sym_5435 v (f₀ ^ p ^ r) (g₀ ^ p ^ r)) : ℤ) ≤ (p : ℤ) ^ r := by exact_mod_cast ho
    rw [aux_sym_8921]
    exact min_le_min le_rfl (by linarith)
  linarith [Finset.sum_le_sum h_step_12338]

end Frobenius

end aux_sym_9833.AuxNs257
