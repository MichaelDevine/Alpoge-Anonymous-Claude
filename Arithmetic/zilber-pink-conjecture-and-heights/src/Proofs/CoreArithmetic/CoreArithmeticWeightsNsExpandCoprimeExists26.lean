module
public import Proofs.ConvexMeasure.MatrixLinearNs370SplitSumExists22Part2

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
  rw [← coprime_exists_lem_26 ha]
  obtain ⟨G, x, y, x', y', hG, hs, hs', hd⟩ := sum_exists_lem_22 (fun v => a v / 2) N id id (Set.injOn_id _)
  refine ⟨G, fun f g hfg => ?_⟩
  have cases := convex_measure_ne_of_coprime_sum_lem (Set.injOn_id _) hG hs hs' hd hfg
  exact (em (f * y = g * x)).imp cases.1 cases.2

theorem combinatorics_graph_le_lem_1016 (ha : ∀ v, Even (a v)) (h : IsCoprimeLePred18 a N f g) : 0 ≤ convexMeasureDef_200 a N f g := by
  obtain ⟨f₀, g₀, h₀, hp⟩ := convex_measure_exists_lem_402 a ha N
  exact hp.trans (h.2 f₀ g₀ h₀.1)

theorem combinatorics_graph_eq_of_coprime_lem_10 (ha : ∀ v, Even (a v)) (h : IsCoprime f g) (hp : 0 < convexMeasureDef_200 a N f g) : IsCoprimeLePred18 a N f g := by
  obtain ⟨G, hG⟩ := coprime_le_lem_14 ha N
  have e := hG f g h
  exact ⟨h, fun f' g' h' => by have := hG f' g' h'; omega⟩

theorem combinatorics_graph_le_of_coprime_lem_4 (ha : ∀ v, Even (a v)) (h : IsCoprimeLePred18 a N f g) (h' : IsCoprime f' g') :
    coeffDef_78 f g = coeffDef_78 f' g' ∨ convexMeasureDef_200 a N f' g' ≤ -convexMeasureDef_200 a N f g := by
  by_cases hp' : 0 < convexMeasureDef_200 a N f' g'
  · exact Or.inl (convex_measure_eq_of_coprime_lem_2 h.1 h' (convex_measure_eq_of_coprime_lem ha h.1 h' (hp'.trans_le (h.2 f' g' h')) hp'))
  obtain ⟨G, hG⟩ := coprime_le_lem_14 ha N
  have e := hG f g h.1
  have e' := hG f' g' h'
  have := combinatorics_graph_le_lem_1016 ha h
  right
  omega

theorem combinatorics_graph_eq_of_coprime_lem (ha : ∀ v, Even (a v)) (h : IsCoprimeLePred18 a N f g) (h' : IsCoprime f' g')
    (hp : 0 < convexMeasureDef_200 a N f' g') : coeffDef_78 f g = coeffDef_78 f' g' :=
  (combinatorics_graph_le_of_coprime_lem_4 ha h h').resolve_right fun e => by
    have := combinatorics_graph_le_lem_1016 ha h
    omega

def IsCoprimeAbsExistsPred (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) : ℤ :=
  sSup {x | ∃ f g : k[X], IsCoprime f g ∧ convexMeasureDef_200 a N f g = x}

theorem abs_sum_le_lem_188 (h : IsCoprimeLePred18 a N f g) : IsCoprimeAbsExistsPred a N = convexMeasureDef_200 a N f g := by
  rw [IsCoprimeAbsExistsPred]
  refine IsGreatest.csSup_eq ⟨⟨f, g, h.1, rfl⟩, ?_⟩
  rintro _ ⟨f', g', h', rfl⟩
  exact h.2 f' g' h'

theorem abs_sum_le_lem_144 {a' : OnePoint k → ℕ} (ha : ∀ v, Even (a v)) (ha' : ∀ v, Even (a' v)) :
    |IsCoprimeAbsExistsPred a N - IsCoprimeAbsExistsPred a' N| ≤ ∑ v ∈ N, |(a v : ℤ) - a' v| := by
  obtain ⟨f, g, h, -⟩ := convex_measure_exists_lem_402 a ha N
  obtain ⟨f', g', h', -⟩ := convex_measure_exists_lem_402 a' ha' N
  rw [abs_sum_le_lem_188 h, abs_sum_le_lem_188 h', abs_le]
  have l1 := abs_le.1 (abs_sum_le_lem_222 a a' N f g)
  have sqrtNormIntegralDef := abs_le.1 (abs_sum_le_lem_222 a a' N f' g')
  constructor <;> linarith [l1.1, l1.2, sqrtNormIntegralDef.1, sqrtNormIntegralDef.2, h.2 f' g' h'.1, h'.2 f g h.1]

theorem sum_le_lem_344 (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) :
    convexMeasureDef_200 a N f g ≤ ∑ v ∈ N, (a v : ℤ) := by
  have hc : ∀ v ∈ N, convex_measure_eq_lem_1400 (a v) (id v) (id v) f g ≤ a v := fun v _ => by
    unfold convex_measure_eq_lem_1400
    split_ifs <;> omega
  rw [convexMeasureDef_200, sumDef_72]
  linarith [Finset.sum_le_sum hc, Int.natCast_nonneg (natDegDef_16 f g)]
end IsSubmoduleExistsPred90

section Expand
variable {k : Type} [Field k]

theorem nat_deg_eq_lem_106 (q : ℕ) (f g : k[X]) : natDegDef_16 (expand k q f) (expand k q g) = q * natDegDef_16 f g := by
  simp only [natDegDef_16, natDegree_expand, mul_comm _ q, Nat.mul_max_mul_left]

theorem combinatorics_graph_eq_lem_5628 (q : ℕ) (l : OnePoint k) (f g : k[X]) :
    convexMeasureDef_430 l (expand k q f) (expand k q g) = expand k q (convexMeasureDef_430 l f g) := by
  rcases l with _ | v
  · rfl
  · show expand k q g - C v * expand k q f = expand k q (g - C v * f)
    rw [map_sub, map_mul, expand_C]

theorem combinatorics_graph_eq_lem_2506 (v : k) (q : k[X]) {n : ℕ} (hn : n ≠ 0) :
    rootMultiplicity v (q ^ n) = n * rootMultiplicity v q := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp [zero_pow hn]
  clear hn
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hq) hq), ih, add_one_mul]

variable {p : ℕ} [Fact p.Prime]

theorem combinatorics_graph_eq_of_zmod_lem_6 (b : OnePoint (ZMod p)) (D : ℕ) (q : (ZMod p)[X]) :
    valPrimeSpectrumDef_6 b (p * D) (expand _ p q) = p * valPrimeSpectrumDef_6 b D q := by
  rcases b with _ | c
  · show p * D - (expand _ p q).natDegree = p * (D - q.natDegree)
    rw [natDegree_expand, mul_comm q.natDegree, mul_tsub]
  · show rootMultiplicity c (expand _ p q) = p * rootMultiplicity c q
    rw [ZMod.expand_card, combinatorics_graph_eq_lem_2506 c q (Fact.out : p.Prime).ne_zero]

theorem combinatorics_graph_eq_of_zmod_lem_74 (a : ℕ) (b l : OnePoint (ZMod p)) (f g : (ZMod p)[X]) :
    convex_measure_eq_lem_1400 (p * a) b l (expand _ p f) (expand _ p g) = p * convex_measure_eq_lem_1400 a b l f g := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  unfold convex_measure_eq_lem_1400
  rw [combinatorics_graph_eq_lem_5628, nat_deg_eq_lem_106, combinatorics_graph_eq_of_zmod_lem_6]
  simp only [expand_eq_zero hp]
  split_ifs
  · push_cast
    ring
  · push_cast
    rw [mul_min_of_nonneg _ _ (by positivity)]
    congr 1
    ring

theorem combinatorics_graph_eq_of_zmod_lem_22 (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (f g : (ZMod p)[X]) :
    convexMeasureDef_200 (fun v => p * a v) N (expand _ p f) (expand _ p g) = p * convexMeasureDef_200 a N f g := by
  simp only [convexMeasureDef_200, sumDef_72, combinatorics_graph_eq_of_zmod_lem_74, nat_deg_eq_lem_106]
  push_cast
  rw [mul_sub, Finset.mul_sum]
  ring

theorem combinatorics_graph_lt_of_zmod_lem (f g : (ZMod p)[X]) : coeffDef_78 (expand _ p f) (expand _ p g) = coeffDef_78 f g := by
  funext s
  simp only [coeffDef_78, nat_deg_eq_lem_106, coeff_expand_mul' (Fact.out : p.Prime).pos, expand_eval, ZMod.pow_card]

theorem combinatorics_graph_eq_of_zmod_lem_36 {ι : Type} {n : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint (ZMod p)} {D : ℕ}
    {x y : (ZMod p)[X]} (h : IsNatDegEqZeroPred n N b l D x y) :
    IsNatDegEqZeroPred (fun v => p * n v) N b l (p * D) (expand _ p x) (expand _ p y) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨hx, hy, core_arithmetic_eq_lem_15176⟩ := h
  refine ⟨?_, ?_, fun v h_card_hyp_180 => ?_⟩
  · rw [natDegree_expand, mul_comm]
    gcongr
  · rw [natDegree_expand, mul_comm]
    gcongr
  rw [combinatorics_graph_eq_lem_5628, expand_eq_zero hp, combinatorics_graph_eq_of_zmod_lem_6]
  exact (core_arithmetic_eq_lem_15176 v h_card_hyp_180).imp id fun e => (mul_left_comm 2 p (n v)).trans_le (Nat.mul_le_mul_left p e)

theorem combinatorics_graph_eq_of_zmod_lem_156 {ι : Type} (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint (ZMod p)) :
    prodZmodDef_2 (fun v => p * n v) N b = expand _ p (prodZmodDef_2 n N b) := by
  rw [ZMod.expand_card, prodZmodDef_2, prodZmodDef_2, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun v _ => ?_
  rcases b v with _ | c
  · exact (one_pow p).symm
  · show (X - C c) ^ (2 * (p * n v)) = ((X - C c) ^ (2 * n v)) ^ p
    ring

theorem combinatorics_graph_eq_of_zmod_lem_122 {a : OnePoint (ZMod p) → ℕ} (ha : ∀ v, Even (a v)) {N : Finset (OnePoint (ZMod p))}
    {f g : (ZMod p)[X]} (h : IsCoprimeLePred18 a N f g) : IsCoprimeLePred18 (fun v => p * a v) N (expand _ p f) (expand _ p g) := by
  obtain ⟨n, rfl⟩ : ∃ n : OnePoint (ZMod p) → ℕ, a = fun v => 2 * n v := ⟨_, (coprime_exists_lem_26 ha).symm⟩
  have h0 := combinatorics_graph_le_lem_1016 ha h
  obtain ⟨G, x, y, x', y', hG, hs, hs', hd⟩ := sum_exists_lem_22 n N id id (Set.injOn_id _)
  have hfg := convex_measure_ne_of_coprime_sum_lem (Set.injOn_id _) hG hs hs' hd h.1
  rw [← convexMeasureDef_200] at hfg
  have IsSumExistsPred28 : 2 * (G : ℤ) ≤ convexMeasureDef_200 (fun v => 2 * n v) N f g := by
    by_cases e : f * y = g * x
    · exact (hfg.1 e).ge
    · linarith [hfg.2 e]
  have hw : (fun v => p * (2 * n v)) = fun v => 2 * (p * n v) := funext fun v => by ring
  have key := combinatorics_graph_eq_of_zmod_lem_22 (fun v => 2 * n v) N f g
  have hs1 := combinatorics_graph_eq_of_zmod_lem_36 hs
  have det_eq_lem_132 := combinatorics_graph_eq_of_zmod_lem_36 hs'
  rw [mul_tsub, Finset.mul_sum] at hs1
  rw [mul_add, Finset.mul_sum] at det_eq_lem_132
  have hd' : expand _ p x * expand _ p y' - expand _ p y * expand _ p x' = prodZmodDef_2 (fun v => p * n v) N id := by
    rw [combinatorics_graph_eq_of_zmod_lem_156, ← hd, map_sub, map_mul, map_mul]
  have hG' : p * G ≤ ∑ v ∈ N, p * n v := by
    rw [← Finset.mul_sum]
    exact Nat.mul_le_mul_left p hG
  refine ⟨by rw [ZMod.expand_card, ZMod.expand_card]; exact h.1.pow, fun f' g' h' => ?_⟩
  have gp := convex_measure_ne_of_coprime_sum_lem (Set.injOn_id _) hG' hs1 det_eq_lem_132 hd' h'
  rw [← convexMeasureDef_200] at gp
  rw [hw] at key ⊢
  rw [key]
  have := mul_le_mul_of_nonneg_left IsSumExistsPred28 (Int.natCast_nonneg p)
  by_cases e : f' * expand _ p y = g' * expand _ p x
  · push_cast [gp.1 e]
    linarith
  · linarith [gp.2 e, Int.natCast_nonneg (p * G), Int.natCast_mul p G]
end Expand

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticWeightsNs
