module

public import Proofs.TensorLiouville.PlaquetteModelsPolynomialRingsPoints
public import Proofs.CoreArithmetic.Log2CoreArithmeticNs3786

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Log2

structure CoreArithmeticStruct430 where
  (ν ζ μ τ Γ Ω A₁ A₂ α₀ p R w₀ IsFinrankHasSumSumExistsPred w₃ s₁ s₂ : ℕ)

structure PolynomialRingsChainNs4 (k : PolynomialRingsPointsNs) (linear_recurrence_eq_lem_844 : TensorLiouvilleStruct10) (P : CombinatoricsGraphNs) (g : CoreArithmeticStruct430) : Prop where
  A₁ : k.a * P.I₁ = g.A₁
  A₂ : k.a * P.I₂ = g.A₂
  Γ : g.Γ = 464 * g.ζ
  I₁ : P.I₁ = g.Γ + 2 * g.ζ
  α₀ : g.α₀ = 12 * g.A₁ + 11 * g.ζ
  I₂ : P.I₂ = g.Γ + 2 * g.α₀
  l₂ : P.l₂ = 1021 * (g.A₂ + P.I₂)
  τ : g.τ = g.A₂ + P.l₂ + g.ζ
  l : P.l = 1040 * g.τ + linear_recurrence_eq_lem_844.C₂ * (2 * g.τ)
  T₂ : P.T₂ = g.A₁ + P.I₂ + g.A₂ + (P.l + 1) + g.ζ
  Λ : P.Λ = P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + g.A₂ + P.I₂ + 2 * g.ζ
  w₀ : g.w₀ = g.IsFinrankHasSumSumExistsPred + g.A₂ + P.I₂
  p : g.p = g.w₀ + (g.A₁ + P.I₂ + g.A₂ + (P.l + 1)) + P.l₂ + g.A₁
  R : g.R = g.w₀ + (g.A₁ + (463 * g.ζ + 2 * g.α₀) + g.A₂ + (P.l + 1)) + P.l₂ + g.A₁
  Ω : g.Ω = g.p + (P.l + 1)
  T' : P.T' = g.Ω + g.Γ + g.A₁ + g.ζ
  s₁ : g.s₁ = g.Γ + g.p + (g.Ω + g.Γ + g.ζ + (P.l + 1))
  s₂ : g.s₂ = g.IsFinrankHasSumSumExistsPred + 2 * g.A₁ + P.I₂ + 2 * (P.l + 1) + P.T + g.Γ
  b : P.b = 10 * g.ζ
  val_fld_2772 : P.val_fld_2772 = g.ζ
  prop_fld_1892 : P.prop_fld_1892 = 4 * P.α k + g.ζ
  q₁ : P.q₁ = g.μ
  d : P.d = 2 * P.l₂
  w : P.w = 3 * P.T
  matrix_det_ne_zero_of_lin_indep_lem_4 : P.matrix_det_ne_zero_of_lin_indep_lem_4 = P.kt

structure CoreArithmeticNs2712 (k : PolynomialRingsPointsNs) (linear_recurrence_eq_lem_844 : TensorLiouvilleStruct10) (P : CombinatoricsGraphNs) (g : CoreArithmeticStruct430) : Prop where
  order : 10000 ≤ g.ν ∧ 10000 * g.ν ≤ g.ζ ∧ P.I₁ ≤ g.A₁ ∧ P.I₂ ≤ g.A₂ ∧ 10 * P.l ≤ g.μ ∧
    g.Ω = 10 * P.IsCoreArithmeticLePred110
  kt : 100 * g.μ ≤ P.kt ∧ 100 * P.kt ≤ P.IsCoreArithmeticLePred110
  IsValIffPred12 : 1000 + k.a + k.e + k.K + k.n₀ + k.cp + linear_recurrence_eq_lem_844.x + linear_recurrence_eq_lem_844.C + linear_recurrence_eq_lem_844.C₂ + linear_recurrence_eq_lem_844.C₃ + linear_recurrence_eq_lem_844.n₀ + linear_recurrence_eq_lem_844.β + linear_recurrence_eq_lem_844.K +
    linear_recurrence_eq_lem_844.C₃ * (2 * g.τ) ≤ g.μ
  ζ : linear_recurrence_eq_lem_844.C₃ * g.ν ≤ g.ζ
  τ : 2 * g.τ ≤ linear_recurrence_eq_lem_844.e' * g.ζ
  w₃ : g.w₃ + g.τ + 2 * P.IsCoreArithmeticLePred110 = g.Ω + 4 * g.ζ

structure PolynomialRingsNs922 (P : CombinatoricsGraphNs) (g : CoreArithmeticStruct430) : Prop where
  μ : CoreArithmeticNs3786 g.μ g.ν
  z : CoreArithmeticNs1346 P.z g.ζ
  lam : CoreArithmeticNs1346 P.lam g.ζ
  IsCoreArithmeticLePred110 : CoreArithmeticNs1346 P.IsCoreArithmeticLePred110 g.τ
  H : CoreArithmeticNs1346 (P.H + 1) P.b
  π : CoreArithmeticNs1346 P.π g.p
  q : CoreArithmeticNs1346 P.q (22 * g.ζ)
  CombinatoricsGraphNs470 : CoreArithmeticNs1346 P.CombinatoricsGraphNs470 g.R
  ArtinGaloisNs2632 : CoreArithmeticNs1346 P.ArtinGaloisNs2632 g.R
  matrix_linear_prop_lem_860 : CoreArithmeticNs1346 P.matrix_linear_prop_lem_860 g.R
  wittSubspaceDef_1026 : CoreArithmeticNs1346 P.wittSubspaceDef_1026 (g.p + 1032 * g.τ)
  y : CoreArithmeticNs1346 P.y (g.Γ + g.Ω)
  γ₁ : CoreArithmeticNs1346 P.γ₁ g.Γ
  k₀ : CoreArithmeticNs1346 P.k₀ (g.A₁ + g.Γ + g.p + g.ζ)
  σ₁ : CoreArithmeticNs1346 P.σ₁ g.s₁
  Co : CoreArithmeticNs1346 P.Co (2 * g.A₁ + 2 * g.ζ)
  IsArtinGaloisExistsPred436 : CoreArithmeticNs1346 P.IsArtinGaloisExistsPred436 (4 * g.A₁ + 3 * g.ζ)
  no : CoreArithmeticNs1346 P.no (12 * g.A₁ + 10 * g.ζ)
  val_fld_5096 : CoreArithmeticNs1346 P.val_fld_5096 (g.Ω + P.T + g.A₁ + g.Γ + g.ζ)
  γ₂ : CoreArithmeticNs1346 P.γ₂ P.I₂
  W₀ : CoreArithmeticNs1346 P.W₀ g.w₀
  CoreArithmeticNs632 : CoreArithmeticNs1346 P.CoreArithmeticNs632 g.IsFinrankHasSumSumExistsPred
  W₃ : CoreArithmeticNs1346 P.W₃ g.w₃
  σ₂ : CoreArithmeticNs1346 P.σ₂ g.s₂
  σ₃ : CoreArithmeticNs1346 P.σ₃ (2 * g.A₁ + g.Γ + 2 * (P.l + 1) + P.I₂ + g.ζ)
  MatrixLinearNs356 : CoreArithmeticNs1346 P.MatrixLinearNs356 (3 * g.A₂ + 2 * P.I₂ + 3 * g.ζ)
  val_fld_4370 : CoreArithmeticNs1346 P.val_fld_4370 (6 * g.A₂ + 4 * P.I₂ + 5 * g.ζ)
  core_arithmetic_eq_lem_18448 : CoreArithmeticNs1346 P.core_arithmetic_eq_lem_18448 (18 * g.A₂ + 12 * P.I₂ + 16 * g.ζ)
  val_fld_4052 : CoreArithmeticNs1346 P.val_fld_4052 (g.Ω + P.T + g.A₂ + P.I₂ + 2 * g.ζ)
  val_fld_6396 : CoreArithmeticNs1346 P.val_fld_6396 (2 * g.A₁ + 2 * (P.l + 1) + P.I₂ + 2 * g.ζ)
  val_fld_5202 : CoreArithmeticNs1346 P.val_fld_5202 (2 * g.A₁ + 2 * (P.l + 1) + 2 * P.I₂ + g.A₂ + 2 * g.ζ)
  x₂ : CoreArithmeticNs1346 P.x₂ (g.w₀ + 5 * g.τ + g.ζ)
  D₁ : CoreArithmeticNs1346 P.D₁ (25 * (g.A₂ + P.I₂))
  D : CoreArithmeticNs1346 P.D P.d
  v₀ : CoreArithmeticNs1346 P.v₀ g.Ω
  v : CoreArithmeticNs1346 P.v (g.Ω + 5 * g.ζ)
  C₀ : CoreArithmeticNs1346 P.C₀ (23 * g.ζ)
  C₀' : CoreArithmeticNs1346 P.C₀' (24 * g.ζ)
  n : CoreArithmeticNs1346 P.n (73 * g.ζ)
  kt : CoreArithmeticNs1346 P.kt (74 * g.ζ)
  Δ : CoreArithmeticNs1346 P.Δ (g.Ω + P.T)
  m₃ : CoreArithmeticNs1346 P.m₃ (g.Ω + P.T + 9 * g.ζ)
  g' : CoreArithmeticNs1346 P.g (g.Ω + P.T + 11 * g.ζ)
  s : CoreArithmeticNs1346 P.s (g.Ω + P.T + 11 * g.ζ)
  h₀ : CoreArithmeticNs1346 P.h₀ (g.Ω + 22 * g.ζ)
  c₁ : CoreArithmeticNs1346 P.c₁ (g.Ω + P.T + 23 * g.ζ)
  m₁ : CoreArithmeticNs1346 P.m₁ (g.Ω + P.T + g.Γ + 2 * g.ζ)
  c : CoreArithmeticNs1346 P.c (g.Ω + P.T + g.Γ + 13 * g.ζ)
  c₂ : CoreArithmeticNs1346 P.c₂ (g.Ω + P.T + g.Γ + 14 * g.ζ)
  coreArithmeticDef_2286 : CoreArithmeticNs1346 P.coreArithmeticDef_2286 (g.Ω + 167 * g.ζ)

structure Choice (k : PolynomialRingsPointsNs) (linear_recurrence_eq_lem_844 : TensorLiouvilleStruct10) (P : CombinatoricsGraphNs) (g : CoreArithmeticStruct430) : Prop where
  lin : PolynomialRingsChainNs4 k linear_recurrence_eq_lem_844 P g
  sc : CoreArithmeticNs2712 k linear_recurrence_eq_lem_844 P g
  tensorPower : PolynomialRingsNs922 P g
  h : P.h = P.h₀ * 2 ^ P.T + 1
  K : 1 ≤ k.K

structure Flat (P : CombinatoricsGraphNs) (g : CoreArithmeticStruct430) : Prop where
  Γ : g.Γ = 464 * g.ζ
  I₁ : P.I₁ = 466 * g.ζ
  α₀ : g.α₀ = 12 * g.A₁ + 11 * g.ζ
  l₂ : P.l₂ = 1021 * g.A₂ + 1021 * P.I₂
  T₂ : P.T₂ = g.A₁ + g.A₂ + P.I₂ + P.l + g.ζ + 1
  Λ : P.Λ = 2 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 2 * P.l + 3 * g.ζ + 2
  w₀ : g.w₀ = g.IsFinrankHasSumSumExistsPred + g.A₂ + P.I₂
  p : g.p = g.IsFinrankHasSumSumExistsPred + 2 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + P.l + 1
  R : g.R = g.IsFinrankHasSumSumExistsPred + 26 * g.A₁ + 1023 * g.A₂ + 1022 * P.I₂ + P.l + 485 * g.ζ + 1
  Ω : g.Ω = g.IsFinrankHasSumSumExistsPred + 2 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 2 * P.l + 2
  T' : P.T' = g.IsFinrankHasSumSumExistsPred + 3 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 2 * P.l + 465 * g.ζ + 2
  T : P.T = g.IsFinrankHasSumSumExistsPred + 3 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 3 * P.l + 465 * g.ζ + 3
  s₁ : g.s₁ = 2 * g.IsFinrankHasSumSumExistsPred + 4 * g.A₁ + 2046 * g.A₂ + 2046 * P.I₂ + 4 * P.l + 929 * g.ζ + 4
  s₂ : g.s₂ = 2 * g.IsFinrankHasSumSumExistsPred + 5 * g.A₁ + 1023 * g.A₂ + 1024 * P.I₂ + 5 * P.l + 929 * g.ζ + 5
  b : P.b = 10 * g.ζ
  val_fld_2772 : P.val_fld_2772 = g.ζ
  q₁ : P.q₁ = g.μ
  d : P.d = 2042 * g.A₂ + 2042 * P.I₂
  matrix_det_ne_zero_of_lin_indep_lem_4 : P.matrix_det_ne_zero_of_lin_indep_lem_4 = P.kt
  order : 10000 ≤ g.ν ∧ 10000 * g.ν ≤ g.ζ ∧ 466 * g.ζ ≤ g.A₁ ∧ P.I₂ = 24 * g.A₁ + 486 * g.ζ ∧ P.I₂ ≤ g.A₂ ∧
    g.τ = 1022 * g.A₂ + 1021 * P.I₂ + g.ζ ∧ 1040 * g.τ ≤ P.l ∧ 10 * P.l ≤ g.μ ∧ 10000 * g.μ ≤ P.IsCoreArithmeticLePred110 ∧
    g.IsFinrankHasSumSumExistsPred + 2 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 2 * P.l + 2 = 10 * P.IsCoreArithmeticLePred110

theorem Choice.flat {k : PolynomialRingsPointsNs} {linear_recurrence_eq_lem_844 : TensorLiouvilleStruct10} {P : CombinatoricsGraphNs} {g : CoreArithmeticStruct430} (h : Choice k linear_recurrence_eq_lem_844 P g) : Flat P g := by
  have l := h.lin
  have Γ := l.Γ
  have I₁ : P.I₁ = 466 * g.ζ := by rw [l.I₁, Γ]; ring
  have I₂ : P.I₂ = 24 * g.A₁ + 486 * g.ζ := by rw [l.I₂, l.α₀, Γ]; ring
  have l₂ : P.l₂ = 1021 * g.A₂ + 1021 * P.I₂ := by rw [l.l₂]; ring
  have Ω : g.Ω = g.IsFinrankHasSumSumExistsPred + 2 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 2 * P.l + 2 := by rw [l.Ω, l.p, l.w₀, l₂]; ring
  have T' : P.T' = g.IsFinrankHasSumSumExistsPred + 3 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 2 * P.l + 465 * g.ζ + 2 := by rw [l.T', Ω, Γ]; ring
  obtain ⟨matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400, core_arithmetic_le_lem_2942, core_arithmetic_le_lem_1704, core_arithmetic_le_lem_6436⟩ := h.sc.order
  obtain ⟨t1, t2⟩ := h.sc.kt
  refine ⟨Γ, I₁, l.α₀, l₂, ?_, ?_, l.w₀, ?_, ?_, Ω, T', ?_, ?_, ?_, l.b, l.val_fld_2772, l.q₁, ?_, l.matrix_det_ne_zero_of_lin_indep_lem_4, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, I₁ ▸ core_arithmetic_le_lem_1400, I₂, core_arithmetic_le_lem_2942,
    ?_, l.l ▸ Nat.le_add_right .., core_arithmetic_le_lem_1704, by omega, Ω ▸ core_arithmetic_le_lem_6436⟩
  · rw [l.T₂]; ring
  · rw [l.Λ, l.T₂, l₂]; ring
  · rw [l.p, l.w₀, l₂]; ring
  · rw [l.R, l.w₀, l₂, l.α₀]; ring
  · rw [CombinatoricsGraphNs.T, T']; ring
  · rw [l.s₁, Ω, l.p, l.w₀, l₂, Γ]; ring
  · rw [l.s₂, CombinatoricsGraphNs.T, T', Γ]; ring
  · rw [l.d, l₂]; ring
  · rw [l.τ, l₂]; ring

macro "tac_step_8 " h:ident : tactic => `(tactic|
  (have lin := Choice.lin $h
   have fl := Choice.flat $h
   try simp only [max_add, add_max, mul_max, max_le_iff, max_lt_iff, lin.A₁, lin.A₂, lin.w] at *
   try simp only [fl.Γ, fl.I₁, fl.α₀, fl.l₂, fl.T₂, fl.Λ, fl.w₀, fl.p, fl.R, fl.Ω, fl.T', fl.T, fl.s₁, fl.s₂, fl.b,
     fl.val_fld_2772, fl.q₁, fl.d, fl.matrix_det_ne_zero_of_lin_indep_lem_4] at *
   have order := fl.order
   repeat' apply And.intro
   all_goals omega))
macro "tac_step_18 " h:ident : tactic => `(tactic|
  ((with_reducible first | apply core_arithmetic_le_lem_5160 | apply core_arithmetic_le_lem_5768); (· tac_step_24); (· tac_step_32); (· clear * - $h; tac_step_8 $h)))
macro "tac_step_2 " h:ident : tactic => `(tactic| (apply CoreArithmeticNs3786.mono; (· tac_step_24); (· clear * - $h; tac_step_8 $h)))
macro "tac_step_16 " h:ident : tactic => `(tactic| (apply CoreArithmeticNs3500.mono; (· tac_step_32); (· clear * - $h; tac_step_8 $h)))

end PlacedTensorLiouville.PlaquetteModels
