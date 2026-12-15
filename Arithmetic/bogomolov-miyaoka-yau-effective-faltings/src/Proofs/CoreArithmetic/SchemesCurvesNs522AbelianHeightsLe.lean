import Proofs.SchemesCurves.SchemesCurvesNs522CoreArithmeticEqPart2

namespace Arithmetic2.CoreArithmeticNs50.SchemesCurvesNs522
open SmoothCurve SmoothCurve.AbelianHeightsStateNs
namespace CoreArithmeticNs1044
variable {K L : Type} [Field K] [Field L] [Algebra K L] {O : ValuationSubring L} {x y : L} {c d : K}

def R (O : ValuationSubring L) (x : L) (c : K) : Prop := O.valuation (x - algebraMap K L c) < 1

theorem abelian_heights_le_lem_6 (hO : Over K O) (c : K) : O.valuation (algebraMap K L c) ≤ 1 := (O.valuation_le_one_iff _).2 (hO c)

theorem val_eq_lem_290 (hO : Over K O) (c0 : c ≠ 0) : O.valuation (algebraMap K L c) = 1 := by
  have := abelian_heights_le_lem_6 hO c⁻¹
  rw [map_inv₀, map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 ((map_ne_zero _).2 c0))] at this
  exact le_antisymm (abelian_heights_le_lem_6 hO c) this

theorem R.le (hO : Over K O) (h : R O x c) : O.valuation x ≤ 1 := by
  have := O.valuation.map_add_le (le_of_lt h) (abelian_heights_le_lem_6 hO c)
  rwa [sub_add_cancel] at this

theorem R.eq (hO : Over K O) (h : R O x c) (c0 : c ≠ 0) : O.valuation x = 1 := by
  have := O.valuation.map_add_eq_of_lt_right (lt_of_lt_of_eq h (val_eq_lem_290 hO c0).symm)
  rwa [sub_add_cancel, val_eq_lem_290 hO c0] at this

theorem R.const (c : K) : R O (algebraMap K L c) c := by simp [R]

theorem R.add (h : R O x c) (h' : R O y d) : R O (x + y) (c + d) := by
  have := O.valuation.map_add_lt h h'
  rwa [R, map_add, add_sub_add_comm]

theorem R.mul (hO : Over K O) (h : R O x c) (h' : R O y d) : R O (x * y) (c * d) := by
  have e : x * y - algebraMap K L (c * d) =
      x * (y - algebraMap K L d) + algebraMap K L d * (x - algebraMap K L c) := by rw [map_mul]; ring
  rw [R, e]
  refine O.valuation.map_add_lt ?_ ?_ <;> rw [map_mul]
  · exact (mul_le_of_le_one_left' (h.le hO)).trans_lt h'
  · exact (mul_le_of_le_one_left' (abelian_heights_le_lem_6 hO d)).trans_lt h

theorem R.pow (hO : Over K O) (h : R O x c) (n : ℕ) : R O (x ^ n) (c ^ n) := by
  induction n with
  | zero => simp [R]
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul hO h

theorem R.convex_measure_mem_lem_14 (hO : Over K O) (h : R O x c) (h' : R O x d) : c = d := by
  by_contra ne
  have := O.valuation.map_sub_lt h' h
  rw [sub_sub_sub_cancel_left, ← map_sub, val_eq_lem_290 hO (sub_ne_zero.2 ne)] at this
  exact lt_irrefl _ this

theorem R.core_arithmetic_eq_lem_90 (hO : Over K O) (h : R O x c) (c0 : c ≠ 0) : R O x⁻¹ c⁻¹ := by
  have v := h.eq hO c0
  have x0 : x ≠ 0 := fun z => by simp [z] at v
  have c1 : algebraMap K L c ≠ 0 := (map_ne_zero _).2 c0
  have e : x⁻¹ - algebraMap K L c⁻¹ = -(x - algebraMap K L c) / (x * algebraMap K L c) := by
    rw [map_inv₀]; field_simp; ring
  rwa [R, e, map_div₀, map_mul, v, val_eq_lem_290 hO c0, mul_one, div_one, Valuation.map_neg]

theorem expDef_2 (hO : O ∈ card_le_lem_860 K L) {β : ℕ+ → Set K} (hβ : IsAbelianHeightsPropPred28 β) : IsAbelianHeightsPropPred28 fun N => {x | ∃ c ∈ β N, R O x c} where
  mono := fun M N _ ⟨c, m, r⟩ => ⟨c, hβ.mono M N m, r⟩
  mul := fun M N _ ⟨c, m, r⟩ _ ⟨d, m', r'⟩ => ⟨_, hβ.mul M N c m d m', r.mul hO.1 r'⟩
  add := fun M N _ ⟨c, m, r⟩ _ ⟨d, m', r'⟩ => ⟨_, hβ.add M N c m d m', r.add r'⟩
  inv := fun N => ⟨_, hβ.inv N, by simp [R]⟩
  total := fun x => by
    have z : (0 : K) ∈ β 1 := by simpa using hβ.total 0
    by_cases m : x ∈ O
    · obtain ⟨c, r⟩ := hO.2 x m
      by_cases c0 : c = 0
      · exact .inl ⟨c, c0 ▸ z, r⟩
      · exact (hβ.total c).imp (fun m => ⟨c, m, r⟩) fun m => ⟨_, m, R.core_arithmetic_eq_lem_90 hO.1 r c0⟩
    · refine .inr ⟨0, z, ?_⟩
      rw [R, map_zero, sub_zero, map_inv₀]
      exact inv_lt_one_of_one_lt₀ (not_le.1 fun c => m ((O.valuation_le_one_iff _).1 c))

variable {n₁ n₂ n₃ n₄ k k' : ℕ} {A : Fin n₁ → L} {B : Fin n₂ → L} {A' : Fin n₃ → L} {B' : Fin n₄ → L}

theorem tensorLiouvilleDef_6 {b : Set L} {μ ν μ' ν' : L} (h : Le b k k' 1 A B A' B') (m : μ ≠ 0) (n : ν' ≠ 0) :
    Le b k k' (ν ^ k' * μ' ^ k / (μ ^ k' * ν' ^ k)) (fun i => μ * A i) (fun i => ν * B i) (fun i => μ' * A' i)
      fun i => ν' * B' i := by
  obtain ⟨j, i', H⟩ := h
  refine ⟨j, i', fun i j' => ?_⟩
  obtain ⟨G, hG, e⟩ := H i j'
  refine ⟨G, hG, ?_⟩
  rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero (pow_ne_zero _ m) (pow_ne_zero _ n))]
  simp only [mul_pow]
  linear_combination ν ^ k' * μ' ^ k * μ ^ k' * ν' ^ k * e

theorem convex_measure_mem_lem_12 {ρ : L} (h : Le O k k' ρ A B A' B') {i j'} (hA : O.valuation (A i) = 1) (hB' : O.valuation (B' j') = 1)
    (hB : ∀ j, O.valuation (B j) ≤ 1) (hA' : ∀ j, O.valuation (A' j) ≤ 1) : O.valuation ρ ≤ 1 := by
  obtain ⟨j, i', H⟩ := h
  obtain ⟨G, hG, e⟩ := H i j'
  have := congrArg O.valuation e
  simp only [map_mul, map_pow, hA, hB', one_pow, mul_one] at this
  rw [this]
  exact mul_le_one' ((O.valuation_le_one_iff _).2 hG) (mul_le_one' (pow_le_one' (hB j) _) (pow_le_one' (hA' i') _))

theorem val_exists_lem_4 (hO : Over K O) {a : Fin n₁ → K} (h : IsPrimeExistsPred196 O A a) : ∃ μ ≠ 0, (∀ i, R O (μ * A i) (a i)) ∧
    ∃ i, O.valuation (μ * A i) = 1 := by
  obtain ⟨a0, μ, H⟩ := h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 a0
  have v := R.eq hO (H i) hi
  exact ⟨μ, fun z => by simp [z] at v, H, i, v⟩

end CoreArithmeticNs1044
open CoreArithmeticNs1044

theorem core_arithmetic_eq_lem_17592 (_h : SchemesCurvesStruct290) : IsSubmoduleExpLePred := by
  intro K L _ _ _ n₁ n₂ n₃ n₄ k k' N A B A' B' a b a' b' O hO ha hb ha' hb' l₁ l₂ H
  have o : Over K O := hO.1
  obtain ⟨μ, core_arithmetic_ne_zero_lem_264, mvpoly_poly_tot_deg_exists_lem_18, _, matrixLinearDef_96⟩ := val_exists_lem_4 o ha
  obtain ⟨ν, h_lt_hyp_206, IsCoreArithmeticEqPred2272, _, ub⟩ := val_exists_lem_4 o hb
  obtain ⟨μ', h_step_hyp_25714, ra', _, h_step_hyp_24700⟩ := val_exists_lem_4 o ha'
  obtain ⟨ν', h_step_hyp_52298, rb', _, ub'⟩ := val_exists_lem_4 o hb'
  have v₁ := convex_measure_mem_lem_12 (tensorLiouvilleDef_6 (ν := ν) (μ' := μ') l₁ core_arithmetic_ne_zero_lem_264 h_step_hyp_52298) matrixLinearDef_96 ub' (fun j => (IsCoreArithmeticEqPred2272 j).le o) fun j => (ra' j).le o
  have v₂ := convex_measure_mem_lem_12 (tensorLiouvilleDef_6 (ν := ν') (μ' := μ) l₂ h_step_hyp_25714 h_lt_hyp_206) h_step_hyp_24700 ub (fun j => (rb' j).le o) fun j => (mvpoly_poly_tot_deg_exists_lem_18 j).le o
  obtain ⟨l, matrix_linear_iff_lem_120⟩ := hO.2 _ ((O.valuation_le_one_iff _).1 v₁)
  refine ⟨l, fun z => ?_, fun β hβ => ?_⟩
  · rw [z, map_zero, sub_zero] at matrix_linear_iff_lem_120
    have := (mul_le_of_le_one_left' v₂).trans_lt matrix_linear_iff_lem_120
    rw [← map_mul, show ν' ^ k * μ ^ k' / (μ' ^ k * ν ^ k') * (ν ^ k' * μ' ^ k / (μ ^ k' * ν' ^ k)) = 1 by
      field_simp, map_one] at this
    exact lt_irrefl _ this
  obtain ⟨j, i', e⟩ := tensorLiouvilleDef_6 (ν := ν) (μ' := μ') (H _ (expDef_2 hO hβ)) core_arithmetic_ne_zero_lem_264 h_step_hyp_52298
  refine ⟨j, i', fun i j' => ?_⟩
  obtain ⟨G, ⟨c, m, r⟩, e⟩ := e i j'
  have r₁ := R.mul o matrix_linear_iff_lem_120 (((mvpoly_poly_tot_deg_exists_lem_18 i).pow o k').mul o ((rb' j').pow o k))
  rw [e] at r₁
  exact ⟨c, m, r₁.convex_measure_mem_lem_14 o (r.mul o (((IsCoreArithmeticEqPred2272 j).pow o k').mul o ((ra' i').pow o k)))⟩

end Arithmetic2.CoreArithmeticNs50.SchemesCurvesNs522
