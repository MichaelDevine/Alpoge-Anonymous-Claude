module

public import Proofs.ConvexMeasure.MatrixLinearNs370SplitSumExists22

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticWeightsNs

section IsSubmoduleExistsPred90
variable {k : Type} [Field k] {a : OnePoint k → ℕ} {N : Finset (OnePoint k)} {f g f' g' : k[X]}

theorem coprime_exists_lem_26 {ι : Type} {a : ι → ℕ} (ha : ∀ v, Even (a v)) : (fun v => 2 * (a v / 2)) = a :=
  funext fun v => Nat.two_mul_div_two_of_even (ha v)

theorem coprime_le_lem_14 (ha : ∀ v, Even (a v)) (N : Finset (OnePoint k)) :
    ∃ G : ℕ, ∀ f g : k[X], IsCoprime f g → convexMeasureDef_200 a N f g = 2 * G ∨ convexMeasureDef_200 a N f g ≤ -(2 * G) := by
  obtain ⟨G, x, y, x', y', hG, h, h', hd⟩ := sum_exists_lem_22 (fun v => a v / 2) N id id (Set.injOn_id _)
  refine ⟨G, fun f g hfg => ?_⟩
  have key := convex_measure_ne_of_coprime_sum_lem (Set.injOn_id _) hG h h' hd hfg
  rw [coprime_exists_lem_26 ha] at key
  by_cases e : f * y = g * x
  · exact Or.inl (key.1 e)
  · exact Or.inr (key.2 e)

theorem combinatorics_graph_le_lem_1016 (ha : ∀ v, Even (a v)) (h : IsCoprimeLePred18 a N f g) : 0 ≤ convexMeasureDef_200 a N f g := by
  obtain ⟨f₀, g₀, h₀, h0⟩ := convex_measure_exists_lem_402 a ha N
  exact h0.trans (h.2 f₀ g₀ h₀.1)

theorem combinatorics_graph_eq_of_coprime_lem_10 (ha : ∀ v, Even (a v)) (h : IsCoprime f g) (hp : 0 < convexMeasureDef_200 a N f g) : IsCoprimeLePred18 a N f g := by
  obtain ⟨G, hG⟩ := coprime_le_lem_14 ha N
  refine ⟨h, fun f' g' h' => ?_⟩
  have h1 := hG f g h
  have h2 := hG f' g' h'
  omega

theorem combinatorics_graph_le_of_coprime_lem_4 (ha : ∀ v, Even (a v)) (h : IsCoprimeLePred18 a N f g) (h' : IsCoprime f' g') :
    coeffDef_78 f g = coeffDef_78 f' g' ∨ convexMeasureDef_200 a N f' g' ≤ -convexMeasureDef_200 a N f g := by
  obtain ⟨G, hG⟩ := coprime_le_lem_14 ha N
  have h0 := combinatorics_graph_le_lem_1016 ha h
  have h1 := hG f g h.1
  have h2 := hG f' g' h'
  have h3 := h.2 f' g' h'
  by_cases hp : 0 < convexMeasureDef_200 a N f' g'
  · exact Or.inl (convex_measure_eq_of_coprime_lem_2 h.1 h' (convex_measure_eq_of_coprime_lem ha h.1 h' (by omega) hp))
  · right
    omega

theorem combinatorics_graph_eq_of_coprime_lem (ha : ∀ v, Even (a v)) (h : IsCoprimeLePred18 a N f g) (h' : IsCoprime f' g')
    (hp : 0 < convexMeasureDef_200 a N f' g') : coeffDef_78 f g = coeffDef_78 f' g' := by
  have h0 := combinatorics_graph_le_lem_1016 ha h
  exact (combinatorics_graph_le_of_coprime_lem_4 ha h h').resolve_right (by omega)

def IsCoprimeAbsExistsPred (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) : ℤ :=
  sSup {x | ∃ f g : k[X], IsCoprime f g ∧ convexMeasureDef_200 a N f g = x}

theorem abs_sum_le_lem_188 (h : IsCoprimeLePred18 a N f g) : IsCoprimeAbsExistsPred a N = convexMeasureDef_200 a N f g := by
  refine IsGreatest.csSup_eq ⟨⟨f, g, h.1, rfl⟩, ?_⟩
  rintro _ ⟨f', g', h', rfl⟩
  exact h.2 f' g' h'

theorem abs_sum_le_lem_144 {a' : OnePoint k → ℕ} (ha : ∀ v, Even (a v)) (ha' : ∀ v, Even (a' v)) :
    |IsCoprimeAbsExistsPred a N - IsCoprimeAbsExistsPred a' N| ≤ ∑ v ∈ N, |(a v : ℤ) - a' v| := by
  obtain ⟨f, g, h, -⟩ := convex_measure_exists_lem_402 a ha N
  obtain ⟨f', g', h', -⟩ := convex_measure_exists_lem_402 a' ha' N
  have h1 := abs_le.1 (abs_sum_le_lem_222 a a' N f g)
  have h2 := abs_le.1 (abs_sum_le_lem_222 a a' N f' g')
  have h3 := h.2 f' g' h'.1
  have h4 := h'.2 f g h.1
  rw [abs_sum_le_lem_188 h, abs_sum_le_lem_188 h', abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem sum_le_lem_344 (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) :
    convexMeasureDef_200 a N f g ≤ ∑ v ∈ N, (a v : ℤ) := by
  have h : ∑ v ∈ N, convex_measure_eq_lem_1400 (a v) (id v) (id v) f g ≤ ∑ v ∈ N, (a v : ℤ) := by
    refine Finset.sum_le_sum fun v _ => ?_
    unfold convex_measure_eq_lem_1400
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  unfold convexMeasureDef_200 sumDef_72
  omega
end IsSubmoduleExistsPred90

section Expand
variable {k : Type} [Field k]

theorem nat_deg_eq_lem_106 (q : ℕ) (f g : k[X]) : natDegDef_16 (expand k q f) (expand k q g) = q * natDegDef_16 f g := by
  simp only [natDegDef_16, natDegree_expand, mul_comm _ q, mul_max]

theorem combinatorics_graph_eq_lem_5628 (q : ℕ) (l : OnePoint k) (f g : k[X]) :
    convexMeasureDef_430 l (expand k q f) (expand k q g) = expand k q (convexMeasureDef_430 l f g) := by
  induction l using OnePoint.rec with
  | infty => rfl
  | coe v => simp [convexMeasureDef_430]

theorem combinatorics_graph_eq_lem_2506 (v : k) (q : k[X]) {n : ℕ} (hn : n ≠ 0) :
    rootMultiplicity v (q ^ n) = n * rootMultiplicity v q := by
  classical
  by_cases hq : q = 0
  · simp [hq, hn]
  rw [← count_roots, roots_pow, Multiset.count_nsmul, count_roots]

variable {p : ℕ} [Fact p.Prime]

theorem combinatorics_graph_eq_of_zmod_lem_6 (b : OnePoint (ZMod p)) (D : ℕ) (q : (ZMod p)[X]) :
    valPrimeSpectrumDef_6 b (p * D) (expand _ p q) = p * valPrimeSpectrumDef_6 b D q := by
  induction b using OnePoint.rec with
  | infty => simp [valPrimeSpectrumDef_6, natDegree_expand, Nat.mul_sub, mul_comm p q.natDegree]
  | coe v =>
    change rootMultiplicity v _ = p * rootMultiplicity v q
    rw [ZMod.expand_card, combinatorics_graph_eq_lem_2506 v q (Fact.out : p.Prime).ne_zero]

theorem combinatorics_graph_eq_of_zmod_lem_74 (a : ℕ) (b l : OnePoint (ZMod p)) (f g : (ZMod p)[X]) :
    convex_measure_eq_lem_1400 (p * a) b l (expand _ p f) (expand _ p g) = p * convex_measure_eq_lem_1400 a b l f g := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  unfold convex_measure_eq_lem_1400
  rw [combinatorics_graph_eq_lem_5628, nat_deg_eq_lem_106, combinatorics_graph_eq_of_zmod_lem_6]
  simp only [expand_eq_zero hp]
  split_ifs
  · push_cast
    rfl
  · rw [mul_min_of_nonneg _ _ (Int.natCast_nonneg p)]
    push_cast
    congr 1
    ring

theorem combinatorics_graph_eq_of_zmod_lem_22 (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (f g : (ZMod p)[X]) :
    convexMeasureDef_200 (fun v => p * a v) N (expand _ p f) (expand _ p g) = p * convexMeasureDef_200 a N f g := by
  simp only [convexMeasureDef_200, sumDef_72, combinatorics_graph_eq_of_zmod_lem_74, nat_deg_eq_lem_106, mul_sub, Finset.mul_sum]
  push_cast
  ring

theorem combinatorics_graph_lt_of_zmod_lem (f g : (ZMod p)[X]) : coeffDef_78 (expand _ p f) (expand _ p g) = coeffDef_78 f g := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  funext s
  induction s using OnePoint.rec with
  | infty => simp [coeffDef_78, nat_deg_eq_lem_106, coeff_expand_mul' hp]
  | coe v => simp [coeffDef_78, expand_eval, ZMod.pow_card]

theorem combinatorics_graph_eq_of_zmod_lem_36 {ι : Type} {n : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint (ZMod p)} {D : ℕ}
    {x y : (ZMod p)[X]} (h : IsNatDegEqZeroPred n N b l D x y) :
    IsNatDegEqZeroPred (fun v => p * n v) N b l (p * D) (expand _ p x) (expand _ p y) := by
  obtain ⟨hx, hy, h⟩ := h
  refine ⟨?_, ?_, fun v core_arithmetic_eq_lem_15176 => ?_⟩
  · rw [natDegree_expand, mul_comm]
    exact Nat.mul_le_mul_left p hx
  · rw [natDegree_expand, mul_comm]
    exact Nat.mul_le_mul_left p hy
  · rw [combinatorics_graph_eq_lem_5628, combinatorics_graph_eq_of_zmod_lem_6]
    rcases h v core_arithmetic_eq_lem_15176 with h | h
    · left
      rw [h, map_zero]
    · right
      rw [mul_left_comm]
      exact Nat.mul_le_mul_left p h

theorem combinatorics_graph_eq_of_zmod_lem_156 {ι : Type} (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint (ZMod p)) :
    prodZmodDef_2 (fun v => p * n v) N b = expand _ p (prodZmodDef_2 n N b) := by
  rw [ZMod.expand_card, prodZmodDef_2, prodZmodDef_2, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun v _ => ?_
  induction b v using OnePoint.rec with
  | infty => simp
  | coe c =>
    simp only [OnePoint.elim_some, ← pow_mul]
    congr 1
    ring

theorem combinatorics_graph_eq_of_zmod_lem_122 {a : OnePoint (ZMod p) → ℕ} (ha : ∀ v, Even (a v)) {N : Finset (OnePoint (ZMod p))}
    {f g : (ZMod p)[X]} (h : IsCoprimeLePred18 a N f g) : IsCoprimeLePred18 (fun v => p * a v) N (expand _ p f) (expand _ p g) := by
  have hp : (0 : ℤ) < p := Int.natCast_pos.2 (Fact.out : p.Prime).pos
  have hfg : IsCoprime (expand _ p f) (expand _ p g) := h.1.map (expand (ZMod p) p).toRingHom
  rcases (combinatorics_graph_le_lem_1016 ha h).lt_or_eq with h0 | h0
  · refine combinatorics_graph_eq_of_coprime_lem_10 (fun v => (ha v).mul_left p) hfg ?_
    rw [combinatorics_graph_eq_of_zmod_lem_22]
    exact mul_pos hp h0
  refine ⟨hfg, fun f' g' h' => ?_⟩
  rw [combinatorics_graph_eq_of_zmod_lem_22, ← h0, mul_zero]
  obtain ⟨G, x, y, x', y', hG, hs, hs', hd⟩ := sum_exists_lem_22 (fun v => a v / 2) N id id (Set.injOn_id _)
  have h_ne_zero_hyp_1506 : G = 0 := by
    have key := convex_measure_ne_of_coprime_sum_lem (Set.injOn_id _) hG hs hs' hd h.1
    rw [coprime_exists_lem_26 ha] at key
    unfold convexMeasureDef_200 at h0
    by_cases e : f * y = g * x
    · have := key.1 e
      omega
    · have := key.2 e
      omega
  subst h_ne_zero_hyp_1506
  have he := combinatorics_graph_eq_of_zmod_lem_36 hs
  have matrix_linear_eq_zero_lem_1192 := combinatorics_graph_eq_of_zmod_lem_36 hs'
  simp only [Nat.sub_zero, Nat.add_zero, Finset.mul_sum] at he matrix_linear_eq_zero_lem_1192
  have hd' : expand _ p x * expand _ p y' - expand _ p y * expand _ p x' =
      prodZmodDef_2 (fun v => p * (a v / 2)) N id := by
    rw [combinatorics_graph_eq_of_zmod_lem_156, ← hd, map_sub, map_mul, map_mul]
  have key := convex_measure_ne_of_coprime_sum_lem (G := 0) (Set.injOn_id _) (Nat.zero_le _) he matrix_linear_eq_zero_lem_1192 hd' h'
  have matrix_linear_eq_lem_2406 : (fun v => 2 * (p * (a v / 2))) = fun v => p * a v := funext fun v => by
    rw [mul_left_comm, Nat.two_mul_div_two_of_even (ha v)]
  rw [matrix_linear_eq_lem_2406] at key
  by_cases e : f' * expand _ p y = g' * expand _ p x
  · exact (key.1 e).le.trans (by simp)
  · exact (key.2 e).trans (by simp)
end Expand

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticWeightsNs
