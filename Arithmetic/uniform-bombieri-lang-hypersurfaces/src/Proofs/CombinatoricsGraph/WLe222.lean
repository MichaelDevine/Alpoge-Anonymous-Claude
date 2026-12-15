import Proofs.PolynomialRings.WArtinGaloisNs2734

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.CombinatoricsGraphNs880.W
open UniformBounds (ht)
open ArtinGaloisNs3042 (Over valDef_34)

section
variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem val_le_lem_222 {ι : Type} [Fintype ι] (z : ι → K) (O : ValuationSubring K) : 1 ≤ ht z O :=
  le_max_left _ _

theorem val_le_lem_80 {ι : Type} [Fintype ι] (z : ι → K) (O : ValuationSubring K) (i : ι) :
    O.valuation (z i) ≤ ht z O :=
  le_max_of_le_right (Finset.le_sup (f := fun j => O.valuation (z j)) (Finset.mem_univ i))

theorem combinatorics_graph_le_of_val_lem {ι : Type} [Fintype ι] (O : ValuationSubring K) (y : ι → K) (a M : O.ValueGroup)
    (h1 : a ≤ M) (h2 : ∀ i, a * O.valuation (y i) ≤ M) : a * ht y O ≤ M := by
  show a * max 1 (valDef_34 O y) ≤ M
  rcases le_total 1 (valDef_34 O y) with h | h
  · rw [max_eq_right h]
    show a * Finset.univ.sup (fun i => O.valuation (y i)) ≤ M
    refine Finset.sup_induction (p := fun t => a * t ≤ M) ?_ ?_ (fun i _ => h2 i)
    · exact (mul_le_mul_right bot_le a).trans (by rw [mul_zero]; exact zero_le')
    · intro s hs t ht'
      rcases le_total s t with hst | hst
      · rw [sup_of_le_right hst]; exact ht'
      · rw [sup_of_le_left hst]; exact hs
  · rw [max_eq_left h, mul_one]; exact h1

theorem combinatorics_graph_prop_of_val_lem_2 {ι κ : Type} [Fintype ι] [Fintype κ] {z : ι → K} {c : ℕ} {x : κ → K} (φ : K) (hφ : φ ≠ 0)
    (h : ∀ O : ValuationSubring K, Over k O →
      O.valuation φ ≤ ht z O ^ c ∧ ∀ i, O.valuation φ * O.valuation (x i) ≤ ht z O ^ c) :
    UniformPoints2.W.AbelianHeightsNs490 k z c x :=
  ⟨φ, hφ, fun O hO => combinatorics_graph_le_of_val_lem O x _ _ (h O hO).1 (h O hO).2⟩

theorem ArtinGaloisNs2266 {ι κ : Type} [Fintype ι] [Fintype κ] {z : ι → K} {c : ℕ} {x : κ → K}
    (h : UniformPoints2.W.AbelianHeightsNs490 k z c x) : ∃ φ ≠ (0 : K), ∀ O : ValuationSubring K, Over k O →
      O.valuation φ ≤ ht z O ^ c ∧ ∀ i, O.valuation φ * O.valuation (x i) ≤ ht z O ^ c := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨φ, hφ, fun O hO => ⟨(le_mul_of_one_le_right' (val_le_lem_222 x O)).trans (h O hO),
    fun i => (mul_le_mul_right (val_le_lem_80 x O i) _).trans (h O hO)⟩⟩

theorem CoreArithmeticNs1616 {ι : Type} [Fintype ι] {z : ι → K} {c : ℕ} {a : K} :
    UniformPoints2.W.AbelianHeightsNs490 k z c ![a] ↔ ∃ φ ≠ (0 : K), ∀ O : ValuationSubring K, Over k O →
      O.valuation φ ≤ ht z O ^ c ∧ O.valuation φ * O.valuation a ≤ ht z O ^ c := by
  constructor
  · intro h
    obtain ⟨φ, hφ, h⟩ := ArtinGaloisNs2266 h
    exact ⟨φ, hφ, fun O hO => ⟨(h O hO).1, by simpa using (h O hO).2 0⟩⟩
  · rintro ⟨φ, hφ, h⟩
    exact combinatorics_graph_prop_of_val_lem_2 φ hφ fun O hO => ⟨(h O hO).1, fun i => by rw [Fin.fin_one_eq_zero i]; simpa using (h O hO).2⟩

theorem combinatorics_graph_prop_lem_1652 {ι κ : Type} [Fintype ι] [Fintype κ] (z : ι → K) (x : κ → K)
    (h : Set.range x ⊆ insert 1 (Set.range z)) : UniformPoints2.W.AbelianHeightsNs490 k z 1 x :=
  combinatorics_graph_prop_of_val_lem_2 1 one_ne_zero fun O _ => ⟨by rw [map_one, pow_one]; exact val_le_lem_222 z O, fun i => by
    rw [map_one, one_mul, pow_one]
    rcases h (Set.mem_range_self i) with h1 | ⟨j, hj⟩
    · rw [h1, map_one]; exact val_le_lem_222 z O
    · rw [← hj]; exact val_le_lem_80 z O j⟩

theorem combinatorics_graph_prop_lem_1244 {ι κ : Type} [Fintype ι] [Fintype κ] {z : ι → K} {c c' : ℕ} {x : κ → K}
    (h : UniformPoints2.W.AbelianHeightsNs490 k z c x) (hc : c ≤ c') : UniformPoints2.W.AbelianHeightsNs490 k z c' x := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨φ, hφ, fun O hO => (h O hO).trans (pow_le_pow_right' (val_le_lem_222 z O) hc)⟩

theorem combinatorics_graph_prop_lem_1434 {ι κ : Type} [Fintype ι] [Fintype κ] {z : ι → K} {c : ℕ} {x : κ → K}
    (h : UniformPoints2.W.AbelianHeightsNs490 k z c x) (i : κ) : UniformPoints2.W.AbelianHeightsNs490 k z c ![x i] := by
  obtain ⟨φ, hφ, h⟩ := ArtinGaloisNs2266 h
  exact CoreArithmeticNs1616.2 ⟨φ, hφ, fun O hO => ⟨(h O hO).1, (h O hO).2 i⟩⟩

theorem combinatorics_graph_prop_lem_1528 {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {z : ι → K} {c c' : ℕ} {x : κ → K}
    {w : μ → K} (h : UniformPoints2.W.AbelianHeightsNs490 k z c x) (h' : UniformPoints2.W.AbelianHeightsNs490 k x c' w) : UniformPoints2.W.AbelianHeightsNs490 k z (c * c') w := by
  obtain ⟨φ, hφ, h⟩ := h
  obtain ⟨ψ, hψ, h'⟩ := h'
  refine ⟨φ ^ c' * ψ, mul_ne_zero (pow_ne_zero _ hφ) hψ, fun O hO => ?_⟩
  calc O.valuation (φ ^ c' * ψ) * ht w O = O.valuation φ ^ c' * (O.valuation ψ * ht w O) := by
        rw [map_mul, map_pow, mul_assoc]
    _ ≤ O.valuation φ ^ c' * ht x O ^ c' := mul_le_mul_right (h' O hO) _
    _ = (O.valuation φ * ht x O) ^ c' := (mul_pow _ _ _).symm
    _ ≤ (ht z O ^ c) ^ c' := pow_le_pow_left' (h O hO) _
    _ = ht z O ^ (c * c') := (pow_mul _ _ _).symm

theorem prod_mem_of_card_lem_2 {ι κ : Type} [Fintype ι] [Fintype κ] {z : ι → K} {c : ℕ} {x : κ → K}
    (h : ∀ i, UniformPoints2.W.AbelianHeightsNs490 k z c ![x i]) : UniformPoints2.W.AbelianHeightsNs490 k z (Fintype.card κ * c) x ∧
      UniformPoints2.W.AbelianHeightsNs490 k z (Fintype.card κ * c) fun I : Finset κ => ∏ i ∈ I, x i := by
  classical
  choose φ hφ hb using fun i => CoreArithmeticNs1616.1 (h i)
  have hΦ : ∏ i, φ i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hφ i
  have key : ∀ O : ValuationSubring K, Over k O → ∀ I : Finset κ,
      O.valuation (∏ i, φ i) * O.valuation (∏ i ∈ I, x i) ≤ ht z O ^ (Fintype.card κ * c) := by
    intro O hO I
    have e : ∏ i ∈ I, O.valuation (x i) = ∏ i, (if i ∈ I then O.valuation (x i) else 1) := by
      rw [Finset.prod_ite_mem, Finset.univ_inter]
    calc O.valuation (∏ i, φ i) * O.valuation (∏ i ∈ I, x i)
        = ∏ i, (O.valuation (φ i) * if i ∈ I then O.valuation (x i) else 1) := by
          rw [map_prod, map_prod, e, ← Finset.prod_mul_distrib]
      _ ≤ (ht z O ^ c) ^ (Finset.univ : Finset κ).card := Finset.prod_le_pow_card _ _ _ fun i _ => by
          split_ifs
          · exact (hb i O hO).2
          · rw [mul_one]; exact (hb i O hO).1
      _ = ht z O ^ (Fintype.card κ * c) := by rw [Finset.card_univ, ← pow_mul, mul_comm]
  refine ⟨combinatorics_graph_prop_of_val_lem_2 _ hΦ fun O hO => ⟨?_, fun j => ?_⟩, combinatorics_graph_prop_of_val_lem_2 _ hΦ fun O hO => ⟨?_, fun I => key O hO I⟩⟩
  · simpa using key O hO ∅
  · simpa using key O hO {j}
  · simpa using key O hO ∅

theorem combinatorics_graph_prop_lem_266 {ι : Type} [Fintype ι] {z : ι → K} {c c' : ℕ} {a b : K}
    (ha : UniformPoints2.W.AbelianHeightsNs490 k z c ![a]) (hb : UniformPoints2.W.AbelianHeightsNs490 k z c' ![b]) :
    UniformPoints2.W.AbelianHeightsNs490 k z (c + c') ![a * b] ∧ UniformPoints2.W.AbelianHeightsNs490 k z (c + c') ![a / b] ∧ UniformPoints2.W.AbelianHeightsNs490 k z (c + c') ![a - b] ∧
      ∀ p, UniformPoints2.W.AbelianHeightsNs490 k z (p * c) ![a ^ p] := by
  obtain ⟨φ, hφ, ha⟩ := CoreArithmeticNs1616.1 ha
  obtain ⟨ψ, hψ, hb⟩ := CoreArithmeticNs1616.1 hb
  have base : ∀ O : ValuationSubring K, Over k O → O.valuation (φ * ψ) ≤ ht z O ^ (c + c') :=
    fun O hO => by rw [map_mul, pow_add]; exact mul_le_mul' (ha O hO).1 (hb O hO).1
  refine ⟨CoreArithmeticNs1616.2 ⟨φ * ψ, mul_ne_zero hφ hψ, fun O hO => ⟨base O hO, ?_⟩⟩, ?_,
    CoreArithmeticNs1616.2 ⟨φ * ψ, mul_ne_zero hφ hψ, fun O hO => ⟨base O hO, ?_⟩⟩,
    fun p => CoreArithmeticNs1616.2 ⟨φ ^ p, pow_ne_zero _ hφ, fun O hO => ⟨?_, ?_⟩⟩⟩
  · calc O.valuation (φ * ψ) * O.valuation (a * b)
        = (O.valuation φ * O.valuation a) * (O.valuation ψ * O.valuation b) := by
          simp only [map_mul]; ac_rfl
      _ ≤ ht z O ^ c * ht z O ^ c' := mul_le_mul' (ha O hO).2 (hb O hO).2
      _ = ht z O ^ (c + c') := (pow_add _ _ _).symm
  · by_cases polynomial_rings_eq_lem_496 : b = 0
    · refine CoreArithmeticNs1616.2 ⟨φ * ψ, mul_ne_zero hφ hψ, fun O hO => ⟨base O hO, ?_⟩⟩
      rw [polynomial_rings_eq_lem_496, div_zero, map_zero, mul_zero]; exact zero_le'
    · refine CoreArithmeticNs1616.2 ⟨φ * ψ * b, mul_ne_zero (mul_ne_zero hφ hψ) polynomial_rings_eq_lem_496, fun O hO => ⟨?_, ?_⟩⟩
      · calc O.valuation (φ * ψ * b) = O.valuation φ * (O.valuation ψ * O.valuation b) := by
              simp only [map_mul, mul_assoc]
          _ ≤ ht z O ^ c * ht z O ^ c' := mul_le_mul' (ha O hO).1 (hb O hO).2
          _ = ht z O ^ (c + c') := (pow_add _ _ _).symm
      · have core_arithmetic_eq_lem_15176 : O.valuation b ≠ 0 := (Valuation.ne_zero_iff _).2 polynomial_rings_eq_lem_496
        calc O.valuation (φ * ψ * b) * O.valuation (a / b)
            = (O.valuation φ * O.valuation a) * O.valuation ψ * (O.valuation b * (O.valuation b)⁻¹) := by
              rw [map_div₀, div_eq_mul_inv]; simp only [map_mul]; ac_rfl
          _ = (O.valuation φ * O.valuation a) * O.valuation ψ := by rw [mul_inv_cancel₀ core_arithmetic_eq_lem_15176, mul_one]
          _ ≤ ht z O ^ c * ht z O ^ c' := mul_le_mul' (ha O hO).2 (hb O hO).1
          _ = ht z O ^ (c + c') := (pow_add _ _ _).symm
  · calc O.valuation (φ * ψ) * O.valuation (a - b)
        ≤ O.valuation (φ * ψ) * max (O.valuation a) (O.valuation b) :=
          mul_le_mul_right (Valuation.map_sub _ _ _) _
      _ ≤ ht z O ^ c * ht z O ^ c' := by
          rw [map_mul]
          rcases le_total (O.valuation a) (O.valuation b) with h | h
          · rw [max_eq_right h, mul_assoc]; exact mul_le_mul' (ha O hO).1 (hb O hO).2
          · rw [max_eq_left h, mul_right_comm]; exact mul_le_mul' (ha O hO).2 (hb O hO).1
      _ = ht z O ^ (c + c') := (pow_add _ _ _).symm
  · rw [map_pow, mul_comm p c, pow_mul]; exact pow_le_pow_left' (ha O hO).1 _
  · rw [map_pow, map_pow, ← mul_pow, mul_comm p c, pow_mul]; exact pow_le_pow_left' (ha O hO).2 _

end

end UniformPoints2.CombinatoricsGraphNs880.W
