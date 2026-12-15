module

public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticStruct430

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Log2

private theorem core_arithmetic_lt_of_matrix_lem (c : ℕ) : ∃ ν, 10000 ≤ ν ∧ c * ν ≤ 2 ^ ν := by
  obtain ⟨b₀, hb⟩ := @core_arithmetic_exists_lem_672 Val.witt_subspace_exists_lem_2 c 1
  have := hb (b₀ + 10000) (Nat.le_add_right ..)
  rw [pow_one] at this
  exact ⟨b₀ + 10000, Nat.le_add_left .., (Nat.le_add_right ..).trans this⟩

private def coreArithmeticDef_1880 (a : ℕ) : ℕ := 464 + 2 * (12 * (a * 466) + 11)
private def coreArithmeticDef_676 (a : ℕ) : ℕ := a * coreArithmeticDef_1880 a + 1021 * (a * coreArithmeticDef_1880 a + coreArithmeticDef_1880 a) + 1

private def coreArithmeticDef_2376 (k : PolynomialRingsPointsNs) (g : CoreArithmeticStruct430) (I₁ I₂ l l₂ T₂ T' : ℕ) : CombinatoricsGraphNs :=
  let T := T' + (l + 1)
  { T', l, T₂, l₂, I₁, I₂
    H := 2 ^ (10 * g.ζ) - 1, b := 10 * g.ζ, π := 2 ^ g.p, q := 2 ^ (22 * g.ζ)
    CombinatoricsGraphNs470 := 2 ^ g.R, ArtinGaloisNs2632 := 2 ^ g.R, matrix_linear_prop_lem_860 := 2 ^ g.R, k₀ := 2 ^ (g.A₁ + g.Γ + g.p + g.ζ), W₀ := 2 ^ g.w₀
    y := 2 ^ (g.Γ + g.Ω), Co := 2 ^ (2 * g.A₁ + 2 * g.ζ), IsArtinGaloisExistsPred436 := 2 ^ (4 * g.A₁ + 3 * g.ζ)
    no := 2 ^ (12 * g.A₁ + 10 * g.ζ), γ₁ := 2 ^ g.Γ, val_fld_2772 := g.ζ, σ₁ := 2 ^ g.s₁, q₁ := g.μ
    MatrixLinearNs356 := 2 ^ (3 * g.A₂ + 2 * I₂ + 3 * g.ζ), val_fld_4370 := 2 ^ (6 * g.A₂ + 4 * I₂ + 5 * g.ζ)
    core_arithmetic_eq_lem_18448 := 2 ^ (18 * g.A₂ + 12 * I₂ + 16 * g.ζ), γ₂ := 2 ^ I₂
    prop_fld_1892 := 4 * (0 + k.K * 2 ^ (12 * g.A₁ + 10 * g.ζ)) + g.ζ
    σ₂ := 2 ^ g.s₂, σ₃ := 2 ^ (2 * g.A₁ + g.Γ + 2 * (l + 1) + I₂ + g.ζ)
    D₁ := 2 ^ (25 * (g.A₂ + I₂)), D := 2 ^ (2 * l₂), d := 2 * l₂, matrix_linear_le_lem_2436 := Nat.two_pow_pos _
    s := 2 ^ (g.Ω + T + 11 * g.ζ), Δ := 2 ^ (g.Ω + T), h₀ := 2 ^ (g.Ω + 22 * g.ζ)
    h := 2 ^ (g.Ω + 22 * g.ζ) * 2 ^ T + 1
    val_fld_5096 := 2 ^ (g.Ω + T + g.A₁ + g.Γ + g.ζ), val_fld_4052 := 2 ^ (g.Ω + T + g.A₂ + I₂ + 2 * g.ζ)
    val_fld_6396 := 2 ^ (2 * g.A₁ + 2 * (l + 1) + I₂ + 2 * g.ζ), val_fld_5202 := 2 ^ (2 * g.A₁ + 2 * (l + 1) + 2 * I₂ + g.A₂ + 2 * g.ζ)
    Λ := T₂ + l₂ + g.A₁ + (l + 1) + g.A₂ + I₂ + 2 * g.ζ
    CoreArithmeticNs632 := 2 ^ g.IsFinrankHasSumSumExistsPred, x₂ := 2 ^ (g.w₀ + 5 * g.τ + g.ζ), IsCoreArithmeticLePred110 := 2 ^ g.τ, W₃ := 2 ^ g.w₃
    v₀ := 2 ^ g.Ω, v := 2 ^ (g.Ω + 5 * g.ζ), lam := 2 ^ g.ζ, z := 2 ^ g.ζ, kt := 2 ^ (74 * g.ζ)
    C₀ := 2 ^ (23 * g.ζ), C₀' := 2 ^ (24 * g.ζ), n := 2 ^ (73 * g.ζ), wittSubspaceDef_1026 := 2 ^ (g.p + 1032 * g.τ)
    c₁ := 2 ^ (g.Ω + T + 23 * g.ζ), c := 2 ^ (g.Ω + T + g.Γ + 13 * g.ζ), c₂ := 2 ^ (g.Ω + T + g.Γ + 14 * g.ζ)
    g := 2 ^ (g.Ω + T + 11 * g.ζ), m₁ := 2 ^ (g.Ω + T + g.Γ + 2 * g.ζ), m₃ := 2 ^ (g.Ω + T + 9 * g.ζ)
    matrix_det_ne_zero_of_lin_indep_lem_4 := 2 ^ (74 * g.ζ), w := 3 * T, coreArithmeticDef_2286 := 2 ^ (g.Ω + 167 * g.ζ) }

private theorem core_arithmetic_prop_lem_652 (k : PolynomialRingsPointsNs) {g : CoreArithmeticStruct430} (hμ : CoreArithmeticNs3786 g.μ g.ν) (I₁ I₂ l l₂ T₂ T' : ℕ) :
    PolynomialRingsNs922 (coreArithmeticDef_2376 k g I₁ I₂ l l₂ T₂ T') g := by
  constructor
  case μ => exact hμ
  case H => exact Nat.sub_add_cancel Nat.one_le_two_pow
  all_goals rfl

theorem core_arithmetic_exists_lem_312 (k : PolynomialRingsPointsNs) (h1 : 1 ≤ k.a) (h3 : 1 ≤ k.K) : ∃ e', 8 ≤ e' ∧ ∀ linear_recurrence_eq_lem_844 : TensorLiouvilleStruct10, linear_recurrence_eq_lem_844.e' = e' →
    ∃ P g, Choice k linear_recurrence_eq_lem_844 P g := by
  refine ⟨2 * coreArithmeticDef_676 k.a + 8, Nat.le_add_left .., fun linear_recurrence_eq_lem_844 he => ?_⟩
  obtain ⟨S, hS⟩ : ∃ S, S = 1000 + k.a + k.e + k.K + k.n₀ + k.cp + linear_recurrence_eq_lem_844.x + linear_recurrence_eq_lem_844.C + linear_recurrence_eq_lem_844.C₂ + linear_recurrence_eq_lem_844.C₃ + linear_recurrence_eq_lem_844.n₀ + linear_recurrence_eq_lem_844.β + linear_recurrence_eq_lem_844.K :=
    ⟨_, rfl⟩
  obtain ⟨ν, h_lt_hyp_206, hν⟩ := core_arithmetic_lt_of_matrix_lem ((10400 + 20 * linear_recurrence_eq_lem_844.C₂ + 2 * linear_recurrence_eq_lem_844.C₃) * coreArithmeticDef_676 k.a * (10000 + linear_recurrence_eq_lem_844.C₃) + S)
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = (10000 + linear_recurrence_eq_lem_844.C₃) * ν := ⟨_, rfl⟩
  have h_step_hyp_4124 : 10000 * ν + linear_recurrence_eq_lem_844.C₃ * ν = ζ := by rw [hζ, add_mul]
  obtain ⟨A₁, hA₁⟩ : ∃ A₁, k.a * (464 * ζ + 2 * ζ) = A₁ := ⟨_, rfl⟩
  obtain ⟨I₂, hI₂⟩ : ∃ I₂, I₂ = 464 * ζ + 2 * (12 * A₁ + 11 * ζ) := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A₂, k.a * I₂ = A₂ := ⟨_, rfl⟩
  obtain ⟨l₂, hl₂⟩ : ∃ l₂, l₂ = 1021 * (A₂ + I₂) := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = A₂ + l₂ + ζ := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = 1040 * τ + linear_recurrence_eq_lem_844.C₂ * (2 * τ) := ⟨_, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = 10 * l + (S + linear_recurrence_eq_lem_844.C₃ * (2 * τ)) := ⟨_, rfl⟩
  have a1 : 464 * ζ + 2 * ζ ≤ A₁ := hA₁ ▸ Nat.le_mul_of_pos_left _ h1
  have a2 : I₂ ≤ A₂ := hA₂ ▸ Nat.le_mul_of_pos_left _ h1
  have h_step_hyp_22512 : τ = coreArithmeticDef_676 k.a * ζ := by rw [hτ, hl₂, ← hA₂, hI₂, ← hA₁, coreArithmeticDef_676, coreArithmeticDef_1880]; ring
  have μν : CoreArithmeticNs3786 μ ν := by
    refine le_trans ?_ hν
    calc μ = (10400 + 20 * linear_recurrence_eq_lem_844.C₂ + 2 * linear_recurrence_eq_lem_844.C₃) * coreArithmeticDef_676 k.a * (10000 + linear_recurrence_eq_lem_844.C₃) * ν + S := by rw [hμ, hl, h_step_hyp_22512, hζ]; ring
      _ ≤ _ := by rw [add_mul _ S]; exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by                omega)) _
  have kt : 100 * μ ≤ 2 ^ (74 * ζ) := core_arithmetic_le_lem_5160 ((CoreArithmeticNs3786.core_arithmetic_eq_lem_126 _ : CoreArithmeticNs3786 100 100).mul μν) (.core_arithmetic_eq_lem_12598 _) (by omega)
  have IsCoreArithmeticLePred110 : 100 * 2 ^ (74 * ζ) ≤ 2 ^ τ := core_arithmetic_le_lem_5160 ((CoreArithmeticNs3786.core_arithmetic_eq_lem_126 _ : CoreArithmeticNs3786 100 100).mul (.core_arithmetic_eq_lem_12598 _)) (.core_arithmetic_eq_lem_12598 _) (by omega)
  obtain ⟨IsFinrankHasSumSumExistsPred, hwb⟩ : ∃ IsFinrankHasSumSumExistsPred, IsFinrankHasSumSumExistsPred + A₂ + I₂ + (A₁ + I₂ + A₂ + (l + 1)) + l₂ + A₁ + (l + 1) = 10 * 2 ^ τ :=
    ⟨10 * 2 ^ τ - (A₂ + I₂ + (A₁ + I₂ + A₂ + (l + 1)) + l₂ + A₁ + (l + 1)), by omega⟩
  obtain ⟨w₃, hw₃⟩ : ∃ w₃, w₃ + τ + 2 * 2 ^ τ = 10 * 2 ^ τ + 4 * ζ := ⟨8 * 2 ^ τ + 4 * ζ - τ, by omega⟩
  let p := IsFinrankHasSumSumExistsPred + A₂ + I₂ + (A₁ + I₂ + A₂ + (l + 1)) + l₂ + A₁
  let T' := p + (l + 1) + 464 * ζ + A₁ + ζ
  let g : CoreArithmeticStruct430 :=
    { ν, ζ, μ, τ, A₁, A₂, p, IsFinrankHasSumSumExistsPred, w₃, Γ := 464 * ζ, Ω := p + (l + 1), α₀ := 12 * A₁ + 11 * ζ, w₀ := IsFinrankHasSumSumExistsPred + A₂ + I₂
      R := IsFinrankHasSumSumExistsPred + A₂ + I₂ + (A₁ + (463 * ζ + 2 * (12 * A₁ + 11 * ζ)) + A₂ + (l + 1)) + l₂ + A₁
      s₁ := 464 * ζ + p + (p + (l + 1) + 464 * ζ + ζ + (l + 1))
      s₂ := IsFinrankHasSumSumExistsPred + 2 * A₁ + I₂ + 2 * (l + 1) + (T' + (l + 1)) + 464 * ζ }
  refine ⟨coreArithmeticDef_2376 k g (464 * ζ + 2 * ζ) I₂ l l₂ (A₁ + I₂ + A₂ + (l + 1) + ζ) T', g, ?_, ?_, core_arithmetic_prop_lem_652 k μν .., rfl, h3⟩
  · constructor
    case A₁ => exact hA₁
    case A₂ => exact hA₂
    case I₂ => exact hI₂
    case l₂ => exact hl₂
    case τ => exact hτ
    case l => exact hl
    all_goals rfl
  · refine ⟨⟨h_lt_hyp_206, (Nat.le_add_right ..).trans h_step_hyp_4124.le, a1, a2, (Nat.le_add_right ..).trans hμ.ge, hwb⟩, ⟨kt, IsCoreArithmeticLePred110⟩,
      hS ▸ (Nat.le_add_left ..).trans hμ.ge, (Nat.le_add_left ..).trans h_step_hyp_4124.le, ?_,
      hw₃.trans (congrArg (· + 4 * ζ) hwb.symm)⟩
    change 2 * τ ≤ linear_recurrence_eq_lem_844.e' * ζ
    rw [he, h_step_hyp_22512, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right ..)

end PlacedTensorLiouville.PlaquetteModels
