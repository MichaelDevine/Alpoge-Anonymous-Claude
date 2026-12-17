module

public import Proofs.Measure.MeasurePolyFilterLe

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs6564

section auxDef_10927
variable {k : Type} [Field k] {a : OnePoint k → ℕ} {N : Finset (OnePoint k)} {f g f' g' : k[X]}

theorem aux_eq_lem_14261 {ι : Type} {a : ι → ℕ} (ha : ∀ v, Even (a v)) : (fun v => 2 * (a v / 2)) = a :=
  funext fun v => Nat.two_mul_div_two_of_even (ha v)

theorem poly_le_of_finset_lem_2 (ha : ∀ v, Even (a v)) (N : Finset (OnePoint k)) :
    ∃ G : ℕ, ∀ f g : k[X], IsCoprime f g → aux_sym_2569 a N f g = 2 * G ∨ aux_sym_2569 a N f g ≤ -(2 * G) := by
  obtain ⟨G, x, y, x', y', hG, h, h', hd⟩ := poly_sum_le_of_finset_lem (fun v => a v / 2) N id id (Set.injOn_id _)
  refine ⟨G, fun f g hfg => ?_⟩
  have key := le_of_poly_finset_lem_9 (Set.injOn_id _) hG h h' hd hfg
  rw [aux_eq_lem_14261 ha] at key
  by_cases e : f * y = g * x
  · exact Or.inl (key.1 e)
  · exact Or.inr (key.2 e)

theorem aux_sym_3894 (ha : ∀ v, Even (a v)) (h : auxDef_13083 a N f g) : 0 ≤ aux_sym_2569 a N f g := by
  obtain ⟨f₀, g₀, h₀, h0⟩ := aux_lem_23328 a ha N
  exact h0.trans (h.2 f₀ g₀ h₀.1)

theorem aux_lem_30609 (ha : ∀ v, Even (a v)) (h : IsCoprime f g) (hp : 0 < aux_sym_2569 a N f g) : auxDef_13083 a N f g := by
  obtain ⟨G, hG⟩ := poly_le_of_finset_lem_2 ha N
  refine ⟨h, fun f' g' h' => ?_⟩
  have h1 := hG f g h
  have h2 := hG f' g' h'
  omega

theorem aux_le_lem_3848 (ha : ∀ v, Even (a v)) (h : auxDef_13083 a N f g) (h' : IsCoprime f' g') :
    polyCoeffEvalDef_11 f g = polyCoeffEvalDef_11 f' g' ∨ aux_sym_2569 a N f' g' ≤ -aux_sym_2569 a N f g := by
  obtain ⟨G, hG⟩ := poly_le_of_finset_lem_2 ha N
  have h0 := aux_sym_3894 ha h
  have h1 := hG f g h.1
  have h2 := hG f' g' h'
  have h3 := h.2 f' g' h'
  by_cases hp : 0 < aux_sym_2569 a N f' g'
  · exact Or.inl (eq_of_poly_lem_170 h.1 h' (eq_of_poly_finset_lem_2 ha h.1 h' (by omega) hp))
  · right
    omega

theorem aux_eq_lem_396 (ha : ∀ v, Even (a v)) (h : auxDef_13083 a N f g) (h' : IsCoprime f' g')
    (hp : 0 < aux_sym_2569 a N f' g') : polyCoeffEvalDef_11 f g = polyCoeffEvalDef_11 f' g' := by
  have h0 := aux_sym_3894 ha h
  exact (aux_le_lem_3848 ha h h').resolve_right (by omega)

def polyFinsetDef_2 (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) : ℤ :=
  sSup {x | ∃ f g : k[X], IsCoprime f g ∧ aux_sym_2569 a N f g = x}

theorem aux_eq_lem_12561 (h : auxDef_13083 a N f g) : polyFinsetDef_2 a N = aux_sym_2569 a N f g := by
  refine IsGreatest.csSup_eq ⟨⟨f, g, h.1, rfl⟩, ?_⟩
  rintro _ ⟨f', g', h', rfl⟩
  exact h.2 f' g' h'

theorem sum_le_lem_285 {a' : OnePoint k → ℕ} (ha : ∀ v, Even (a v)) (ha' : ∀ v, Even (a' v)) :
    |polyFinsetDef_2 a N - polyFinsetDef_2 a' N| ≤ ∑ v ∈ N, |(a v : ℤ) - a' v| := by
  obtain ⟨f, g, h, -⟩ := aux_lem_23328 a ha N
  obtain ⟨f', g', h', -⟩ := aux_lem_23328 a' ha' N
  have h1 := abs_le.1 (sum_le_of_poly_finset_lem_9 a a' N f g)
  have h2 := abs_le.1 (sum_le_of_poly_finset_lem_9 a a' N f' g')
  have h3 := h.2 f' g' h'.1
  have h4 := h'.2 f g h.1
  rw [aux_eq_lem_12561 h, aux_eq_lem_12561 h', abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem aux_sym_2644 (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) :
    aux_sym_2569 a N f g ≤ ∑ v ∈ N, (a v : ℤ) := by
  have h : ∑ v ∈ N, aux_sym_2126 (a v) (id v) (id v) f g ≤ ∑ v ∈ N, (a v : ℤ) := by
    refine Finset.sum_le_sum fun v _ => ?_
    unfold aux_sym_2126
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  unfold aux_sym_2569 auxDef_1133
  omega
end auxDef_10927

section Expand
variable {k : Type} [Field k]

theorem eq_of_poly_lem_153 (q : ℕ) (f g : k[X]) : aux_sym_6382 (expand k q f) (expand k q g) = q * aux_sym_6382 f g := by
  simp only [aux_sym_6382, natDegree_expand, mul_comm _ q, mul_max]

theorem eq_of_poly_lem_268 (q : ℕ) (l : OnePoint k) (f g : k[X]) :
    aux_sym_5435 l (expand k q f) (expand k q g) = expand k q (aux_sym_5435 l f g) := by
  induction l using OnePoint.rec with
  | infty => rfl
  | coe v => simp [aux_sym_5435]

theorem eq_of_poly_lem_118 (v : k) (q : k[X]) {n : ℕ} (hn : n ≠ 0) :
    rootMultiplicity v (q ^ n) = n * rootMultiplicity v q := by
  classical
  by_cases hq : q = 0
  · simp [hq, hn]
  rw [← count_roots, roots_pow, Multiset.count_nsmul, count_roots]

variable {p : ℕ} [Fact p.Prime]

theorem eq_of_zmod_lem_16 (b : OnePoint (ZMod p)) (D : ℕ) (q : (ZMod p)[X]) :
    aux_sym_7900 b (p * D) (expand _ p q) = p * aux_sym_7900 b D q := by
  induction b using OnePoint.rec with
  | infty => simp [aux_sym_7900, natDegree_expand, Nat.mul_sub, mul_comm p q.natDegree]
  | coe v =>
    change rootMultiplicity v _ = p * rootMultiplicity v q
    rw [ZMod.expand_card, eq_of_poly_lem_118 v q (Fact.out : p.Prime).ne_zero]

theorem eq_of_zmod_lem_162 (a : ℕ) (b l : OnePoint (ZMod p)) (f g : (ZMod p)[X]) :
    aux_sym_2126 (p * a) b l (expand _ p f) (expand _ p g) = p * aux_sym_2126 a b l f g := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  unfold aux_sym_2126
  rw [eq_of_poly_lem_268, eq_of_poly_lem_153, eq_of_zmod_lem_16]
  simp only [expand_eq_zero hp]
  split_ifs
  · push_cast
    rfl
  · rw [mul_min_of_nonneg _ _ (Int.natCast_nonneg p)]
    push_cast
    congr 1
    ring

theorem eq_of_zmod_finset_lem (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (f g : (ZMod p)[X]) :
    aux_sym_2569 (fun v => p * a v) N (expand _ p f) (expand _ p g) = p * aux_sym_2569 a N f g := by
  simp only [aux_sym_2569, auxDef_1133, eq_of_zmod_lem_162, eq_of_poly_lem_153, mul_sub, Finset.mul_sum]
  push_cast
  ring

theorem eq_of_zmod_lem_9 (f g : (ZMod p)[X]) : polyCoeffEvalDef_11 (expand _ p f) (expand _ p g) = polyCoeffEvalDef_11 f g := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  funext s
  induction s using OnePoint.rec with
  | infty => simp [polyCoeffEvalDef_11, eq_of_poly_lem_153, coeff_expand_mul' hp]
  | coe v => simp [polyCoeffEvalDef_11, expand_eval, ZMod.pow_card]

theorem of_zmod_finset_lem_7 {ι : Type} {n : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint (ZMod p)} {D : ℕ}
    {x y : (ZMod p)[X]} (h : auxDef_8598 n N b l D x y) :
    auxDef_8598 (fun v => p * n v) N b l (p * D) (expand _ p x) (expand _ p y) := by
  obtain ⟨hx, hy, h⟩ := h
  refine ⟨?_, ?_, fun v aux_sym_6589 => ?_⟩
  · rw [natDegree_expand, mul_comm]
    exact Nat.mul_le_mul_left p hx
  · rw [natDegree_expand, mul_comm]
    exact Nat.mul_le_mul_left p hy
  · rw [eq_of_poly_lem_268, eq_of_zmod_lem_16]
    rcases h v aux_sym_6589 with h | h
    · left
      rw [h, map_zero]
    · right
      rw [mul_left_comm]
      exact Nat.mul_le_mul_left p h

theorem eq_of_zmod_finset_lem_18 {ι : Type} (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint (ZMod p)) :
    polyProdDef_10 (fun v => p * n v) N b = expand _ p (polyProdDef_10 n N b) := by
  rw [ZMod.expand_card, polyProdDef_10, polyProdDef_10, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun v _ => ?_
  induction b v using OnePoint.rec with
  | infty => simp
  | coe c =>
    simp only [OnePoint.elim_some, ← pow_mul]
    congr 1
    ring

theorem of_zmod_finset_lem_18 {a : OnePoint (ZMod p) → ℕ} (ha : ∀ v, Even (a v)) {N : Finset (OnePoint (ZMod p))}
    {f g : (ZMod p)[X]} (h : auxDef_13083 a N f g) : auxDef_13083 (fun v => p * a v) N (expand _ p f) (expand _ p g) := by
  have hp : (0 : ℤ) < p := Int.natCast_pos.2 (Fact.out : p.Prime).pos
  have hfg : IsCoprime (expand _ p f) (expand _ p g) := h.1.map (expand (ZMod p) p).toRingHom
  rcases (aux_sym_3894 ha h).lt_or_eq with h0 | h0
  · refine aux_lem_30609 (fun v => (ha v).mul_left p) hfg ?_
    rw [eq_of_zmod_finset_lem]
    exact mul_pos hp h0
  refine ⟨hfg, fun f' g' h' => ?_⟩
  rw [eq_of_zmod_finset_lem, ← h0, mul_zero]
  obtain ⟨G, x, y, x', y', hG, hs, hs', hd⟩ := poly_sum_le_of_finset_lem (fun v => a v / 2) N id id (Set.injOn_id _)
  have h_step_41509 : G = 0 := by
    have key := le_of_poly_finset_lem_9 (Set.injOn_id _) hG hs hs' hd h.1
    rw [aux_eq_lem_14261 ha] at key
    unfold aux_sym_2569 at h0
    by_cases e : f * y = g * x
    · have := key.1 e
      omega
    · have := key.2 e
      omega
  subst h_step_41509
  have he := of_zmod_finset_lem_7 hs
  have aux_sym_7719 := of_zmod_finset_lem_7 hs'
  simp only [Nat.sub_zero, Nat.add_zero, Finset.mul_sum] at he aux_sym_7719
  have hd' : expand _ p x * expand _ p y' - expand _ p y * expand _ p x' =
      polyProdDef_10 (fun v => p * (a v / 2)) N id := by
    rw [eq_of_zmod_finset_lem_18, ← hd, map_sub, map_mul, map_mul]
  have key := le_of_poly_finset_lem_9 (G := 0) (Set.injOn_id _) (Nat.zero_le _) he aux_sym_7719 hd' h'
  have aux_sym_2090 : (fun v => 2 * (p * (a v / 2))) = fun v => p * a v := funext fun v => by
    rw [mul_left_comm, Nat.two_mul_div_two_of_even (ha v)]
  rw [aux_sym_2090] at key
  by_cases e : f' * expand _ p y = g' * expand _ p x
  · exact (key.1 e).le.trans (by simp)
  · exact (key.2 e).trans (by simp)
end Expand

end aux_sym_4249.aux_sym_1256.AuxNs6564
