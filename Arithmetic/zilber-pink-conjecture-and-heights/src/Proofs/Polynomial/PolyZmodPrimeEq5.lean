module
public import Proofs.Measure.MeasurePolyFilterLe5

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
  rw [← aux_eq_lem_14261 ha]
  obtain ⟨G, x, y, x', y', hG, hs, hs', hd⟩ := poly_sum_le_of_finset_lem (fun v => a v / 2) N id id (Set.injOn_id _)
  refine ⟨G, fun f g hfg => ?_⟩
  have cases := le_of_poly_finset_lem_9 (Set.injOn_id _) hG hs hs' hd hfg
  exact (em (f * y = g * x)).imp cases.1 cases.2

theorem aux_sym_3894 (ha : ∀ v, Even (a v)) (h : auxDef_13083 a N f g) : 0 ≤ aux_sym_2569 a N f g := by
  obtain ⟨f₀, g₀, h₀, hp⟩ := aux_lem_23328 a ha N
  exact hp.trans (h.2 f₀ g₀ h₀.1)

theorem aux_lem_30609 (ha : ∀ v, Even (a v)) (h : IsCoprime f g) (hp : 0 < aux_sym_2569 a N f g) : auxDef_13083 a N f g := by
  obtain ⟨G, hG⟩ := poly_le_of_finset_lem_2 ha N
  have e := hG f g h
  exact ⟨h, fun f' g' h' => by have := hG f' g' h'; omega⟩

theorem aux_le_lem_3848 (ha : ∀ v, Even (a v)) (h : auxDef_13083 a N f g) (h' : IsCoprime f' g') :
    polyCoeffEvalDef_11 f g = polyCoeffEvalDef_11 f' g' ∨ aux_sym_2569 a N f' g' ≤ -aux_sym_2569 a N f g := by
  by_cases hp' : 0 < aux_sym_2569 a N f' g'
  · exact Or.inl (eq_of_poly_lem_170 h.1 h' (eq_of_poly_finset_lem_2 ha h.1 h' (hp'.trans_le (h.2 f' g' h')) hp'))
  obtain ⟨G, hG⟩ := poly_le_of_finset_lem_2 ha N
  have e := hG f g h.1
  have e' := hG f' g' h'
  have := aux_sym_3894 ha h
  right
  omega

theorem aux_eq_lem_396 (ha : ∀ v, Even (a v)) (h : auxDef_13083 a N f g) (h' : IsCoprime f' g')
    (hp : 0 < aux_sym_2569 a N f' g') : polyCoeffEvalDef_11 f g = polyCoeffEvalDef_11 f' g' :=
  (aux_le_lem_3848 ha h h').resolve_right fun e => by
    have := aux_sym_3894 ha h
    omega

def polyFinsetDef_2 (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) : ℤ :=
  sSup {x | ∃ f g : k[X], IsCoprime f g ∧ aux_sym_2569 a N f g = x}

theorem aux_eq_lem_12561 (h : auxDef_13083 a N f g) : polyFinsetDef_2 a N = aux_sym_2569 a N f g := by
  rw [polyFinsetDef_2]
  refine IsGreatest.csSup_eq ⟨⟨f, g, h.1, rfl⟩, ?_⟩
  rintro _ ⟨f', g', h', rfl⟩
  exact h.2 f' g' h'

theorem sum_le_lem_285 {a' : OnePoint k → ℕ} (ha : ∀ v, Even (a v)) (ha' : ∀ v, Even (a' v)) :
    |polyFinsetDef_2 a N - polyFinsetDef_2 a' N| ≤ ∑ v ∈ N, |(a v : ℤ) - a' v| := by
  obtain ⟨f, g, h, -⟩ := aux_lem_23328 a ha N
  obtain ⟨f', g', h', -⟩ := aux_lem_23328 a' ha' N
  rw [aux_eq_lem_12561 h, aux_eq_lem_12561 h', abs_le]
  have l1 := abs_le.1 (sum_le_of_poly_finset_lem_9 a a' N f g)
  have aux_sym_1247 := abs_le.1 (sum_le_of_poly_finset_lem_9 a a' N f' g')
  constructor <;> linarith [l1.1, l1.2, aux_sym_1247.1, aux_sym_1247.2, h.2 f' g' h'.1, h'.2 f g h.1]

theorem aux_sym_2644 (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) :
    aux_sym_2569 a N f g ≤ ∑ v ∈ N, (a v : ℤ) := by
  have hc : ∀ v ∈ N, aux_sym_2126 (a v) (id v) (id v) f g ≤ a v := fun v _ => by
    unfold aux_sym_2126
    split_ifs <;> omega
  rw [aux_sym_2569, auxDef_1133]
  linarith [Finset.sum_le_sum hc, Int.natCast_nonneg (aux_sym_6382 f g)]
end auxDef_10927

section Expand
variable {k : Type} [Field k]

theorem eq_of_poly_lem_153 (q : ℕ) (f g : k[X]) : aux_sym_6382 (expand k q f) (expand k q g) = q * aux_sym_6382 f g := by
  simp only [aux_sym_6382, natDegree_expand, mul_comm _ q, Nat.mul_max_mul_left]

theorem eq_of_poly_lem_268 (q : ℕ) (l : OnePoint k) (f g : k[X]) :
    aux_sym_5435 l (expand k q f) (expand k q g) = expand k q (aux_sym_5435 l f g) := by
  rcases l with _ | v
  · rfl
  · show expand k q g - C v * expand k q f = expand k q (g - C v * f)
    rw [map_sub, map_mul, expand_C]

theorem eq_of_poly_lem_118 (v : k) (q : k[X]) {n : ℕ} (hn : n ≠ 0) :
    rootMultiplicity v (q ^ n) = n * rootMultiplicity v q := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp [zero_pow hn]
  clear hn
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hq) hq), ih, add_one_mul]

variable {p : ℕ} [Fact p.Prime]

theorem eq_of_zmod_lem_16 (b : OnePoint (ZMod p)) (D : ℕ) (q : (ZMod p)[X]) :
    aux_sym_7900 b (p * D) (expand _ p q) = p * aux_sym_7900 b D q := by
  rcases b with _ | c
  · show p * D - (expand _ p q).natDegree = p * (D - q.natDegree)
    rw [natDegree_expand, mul_comm q.natDegree, mul_tsub]
  · show rootMultiplicity c (expand _ p q) = p * rootMultiplicity c q
    rw [ZMod.expand_card, eq_of_poly_lem_118 c q (Fact.out : p.Prime).ne_zero]

theorem eq_of_zmod_lem_162 (a : ℕ) (b l : OnePoint (ZMod p)) (f g : (ZMod p)[X]) :
    aux_sym_2126 (p * a) b l (expand _ p f) (expand _ p g) = p * aux_sym_2126 a b l f g := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  unfold aux_sym_2126
  rw [eq_of_poly_lem_268, eq_of_poly_lem_153, eq_of_zmod_lem_16]
  simp only [expand_eq_zero hp]
  split_ifs
  · push_cast
    ring
  · push_cast
    rw [mul_min_of_nonneg _ _ (by positivity)]
    congr 1
    ring

theorem eq_of_zmod_finset_lem (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (f g : (ZMod p)[X]) :
    aux_sym_2569 (fun v => p * a v) N (expand _ p f) (expand _ p g) = p * aux_sym_2569 a N f g := by
  simp only [aux_sym_2569, auxDef_1133, eq_of_zmod_lem_162, eq_of_poly_lem_153]
  push_cast
  rw [mul_sub, Finset.mul_sum]
  ring

theorem eq_of_zmod_lem_9 (f g : (ZMod p)[X]) : polyCoeffEvalDef_11 (expand _ p f) (expand _ p g) = polyCoeffEvalDef_11 f g := by
  funext s
  simp only [polyCoeffEvalDef_11, eq_of_poly_lem_153, coeff_expand_mul' (Fact.out : p.Prime).pos, expand_eval, ZMod.pow_card]

theorem of_zmod_finset_lem_7 {ι : Type} {n : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint (ZMod p)} {D : ℕ}
    {x y : (ZMod p)[X]} (h : auxDef_8598 n N b l D x y) :
    auxDef_8598 (fun v => p * n v) N b l (p * D) (expand _ p x) (expand _ p y) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨hx, hy, aux_sym_6589⟩ := h
  refine ⟨?_, ?_, fun v h_step_54789 => ?_⟩
  · rw [natDegree_expand, mul_comm]
    gcongr
  · rw [natDegree_expand, mul_comm]
    gcongr
  rw [eq_of_poly_lem_268, expand_eq_zero hp, eq_of_zmod_lem_16]
  exact (aux_sym_6589 v h_step_54789).imp id fun e => (mul_left_comm 2 p (n v)).trans_le (Nat.mul_le_mul_left p e)

theorem eq_of_zmod_finset_lem_18 {ι : Type} (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint (ZMod p)) :
    polyProdDef_10 (fun v => p * n v) N b = expand _ p (polyProdDef_10 n N b) := by
  rw [ZMod.expand_card, polyProdDef_10, polyProdDef_10, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun v _ => ?_
  rcases b v with _ | c
  · exact (one_pow p).symm
  · show (X - C c) ^ (2 * (p * n v)) = ((X - C c) ^ (2 * n v)) ^ p
    ring

theorem of_zmod_finset_lem_18 {a : OnePoint (ZMod p) → ℕ} (ha : ∀ v, Even (a v)) {N : Finset (OnePoint (ZMod p))}
    {f g : (ZMod p)[X]} (h : auxDef_13083 a N f g) : auxDef_13083 (fun v => p * a v) N (expand _ p f) (expand _ p g) := by
  obtain ⟨n, rfl⟩ : ∃ n : OnePoint (ZMod p) → ℕ, a = fun v => 2 * n v := ⟨_, (aux_eq_lem_14261 ha).symm⟩
  have h0 := aux_sym_3894 ha h
  obtain ⟨G, x, y, x', y', hG, hs, hs', hd⟩ := poly_sum_le_of_finset_lem n N id id (Set.injOn_id _)
  have hfg := le_of_poly_finset_lem_9 (Set.injOn_id _) hG hs hs' hd h.1
  rw [← aux_sym_2569] at hfg
  have aux_sym_1561 : 2 * (G : ℤ) ≤ aux_sym_2569 (fun v => 2 * n v) N f g := by
    by_cases e : f * y = g * x
    · exact (hfg.1 e).ge
    · linarith [hfg.2 e]
  have hw : (fun v => p * (2 * n v)) = fun v => 2 * (p * n v) := funext fun v => by ring
  have key := eq_of_zmod_finset_lem (fun v => 2 * n v) N f g
  have hs1 := of_zmod_finset_lem_7 hs
  have aux_sym_4074 := of_zmod_finset_lem_7 hs'
  rw [mul_tsub, Finset.mul_sum] at hs1
  rw [mul_add, Finset.mul_sum] at aux_sym_4074
  have hd' : expand _ p x * expand _ p y' - expand _ p y * expand _ p x' = polyProdDef_10 (fun v => p * n v) N id := by
    rw [eq_of_zmod_finset_lem_18, ← hd, map_sub, map_mul, map_mul]
  have hG' : p * G ≤ ∑ v ∈ N, p * n v := by
    rw [← Finset.mul_sum]
    exact Nat.mul_le_mul_left p hG
  refine ⟨by rw [ZMod.expand_card, ZMod.expand_card]; exact h.1.pow, fun f' g' h' => ?_⟩
  have gp := le_of_poly_finset_lem_9 (Set.injOn_id _) hG' hs1 aux_sym_4074 hd' h'
  rw [← aux_sym_2569] at gp
  rw [hw] at key ⊢
  rw [key]
  have := mul_le_mul_of_nonneg_left aux_sym_1561 (Int.natCast_nonneg p)
  by_cases e : f' * expand _ p y = g' * expand _ p x
  · push_cast [gp.1 e]
    linarith
  · linarith [gp.2 e, Int.natCast_nonneg (p * G), Int.natCast_mul p G]
end Expand

end aux_sym_4249.aux_sym_1256.AuxNs6564
