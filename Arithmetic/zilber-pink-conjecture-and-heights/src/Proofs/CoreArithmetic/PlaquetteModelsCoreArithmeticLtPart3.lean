module
public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticStruct430Part2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Log2

private theorem core_arithmetic_lt_of_matrix_lem (c : ℕ) : ∃ ν, 10000 ≤ ν ∧ c * ν ≤ 2 ^ ν := by
  obtain ⟨b₀, hb⟩ := @core_arithmetic_exists_lem_672 Val.witt_subspace_exists_lem_2 c 1
  refine ⟨b₀ + 10000, by omega, ?_⟩
  have h := hb (b₀ + 10000) (by omega)
  rw [pow_one] at h
  exact le_trans (Nat.le_add_right _ 2) h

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
  all_goals first | exact hμ | exact Nat.sub_add_cancel Nat.one_le_two_pow | rfl

theorem core_arithmetic_exists_lem_312 (k : PolynomialRingsPointsNs) (h1 : 1 ≤ k.a) (h3 : 1 ≤ k.K) : ∃ e', 8 ≤ e' ∧ ∀ linear_recurrence_eq_lem_844 : TensorLiouvilleStruct10, linear_recurrence_eq_lem_844.e' = e' →
    ∃ P g, Choice k linear_recurrence_eq_lem_844 P g := by
  refine ⟨2 * coreArithmeticDef_676 k.a + 8, by omega, fun linear_recurrence_eq_lem_844 he => ?_⟩
  obtain ⟨S, hS⟩ : ∃ S, S = 1000 + k.a + k.e + k.K + k.n₀ + k.cp + linear_recurrence_eq_lem_844.x + linear_recurrence_eq_lem_844.C + linear_recurrence_eq_lem_844.C₂ + linear_recurrence_eq_lem_844.C₃ + linear_recurrence_eq_lem_844.n₀ + linear_recurrence_eq_lem_844.β +
    linear_recurrence_eq_lem_844.K := ⟨_, rfl⟩
  obtain ⟨ν, hν, hc⟩ := core_arithmetic_lt_of_matrix_lem ((10400 + 20 * linear_recurrence_eq_lem_844.C₂ + 2 * linear_recurrence_eq_lem_844.C₃) * coreArithmeticDef_676 k.a * (10000 + linear_recurrence_eq_lem_844.C₃) + S)
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = (10000 + linear_recurrence_eq_lem_844.C₃) * ν := ⟨_, rfl⟩
  have h_le_hyp_9296 : 10000 * ν ≤ ζ := hζ ▸ Nat.mul_le_mul_right ν (by omega)
  have h_le_hyp_9242 : linear_recurrence_eq_lem_844.C₃ * ν ≤ ζ := hζ ▸ Nat.mul_le_mul_right ν (by omega)
  obtain ⟨Γ, hΓ⟩ : ∃ Γ, Γ = 464 * ζ := ⟨_, rfl⟩
  obtain ⟨A₁, hA₁⟩ : ∃ A₁, k.a * (Γ + 2 * ζ) = A₁ := ⟨_, rfl⟩
  obtain ⟨α₀, hα₀⟩ : ∃ α₀, α₀ = 12 * A₁ + 11 * ζ := ⟨_, rfl⟩
  obtain ⟨I₂, hI₂⟩ : ∃ I₂, I₂ = Γ + 2 * α₀ := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A₂, k.a * I₂ = A₂ := ⟨_, rfl⟩
  obtain ⟨l₂, hl₂⟩ : ∃ l₂, l₂ = 1021 * (A₂ + I₂) := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = A₂ + l₂ + ζ := ⟨_, rfl⟩
  have h_le_hyp_5570 : τ = coreArithmeticDef_676 k.a * ζ := by subst_vars; unfold coreArithmeticDef_676 coreArithmeticDef_1880; ring
  obtain ⟨l, hl⟩ : ∃ l, l = 1040 * τ + linear_recurrence_eq_lem_844.C₂ * (2 * τ) := ⟨_, rfl⟩
  obtain ⟨μ, h_exp_le_hyp_42⟩ : ∃ μ, μ = 10 * l + S + linear_recurrence_eq_lem_844.C₃ * (2 * τ) := ⟨_, rfl⟩
  have h_le_hyp_9114 : Γ + 2 * ζ ≤ A₁ := hA₁ ▸ Nat.le_mul_of_pos_left _ h1
  have h_step_hyp_25644 : I₂ ≤ A₂ := hA₂ ▸ Nat.le_mul_of_pos_left _ h1
  have hμ : CoreArithmeticNs3786 μ ν := by
    have e : μ = (10400 + 20 * linear_recurrence_eq_lem_844.C₂ + 2 * linear_recurrence_eq_lem_844.C₃) * coreArithmeticDef_676 k.a * (10000 + linear_recurrence_eq_lem_844.C₃) * ν + S := by
      rw [h_exp_le_hyp_42, hl, h_le_hyp_5570, hζ]; ring
    have hS' : S ≤ S * ν := Nat.le_mul_of_pos_right _ (by omega)
    unfold CoreArithmeticNs3786
    rw [add_mul] at hc
    omega
  have core_arithmetic_eq_lem_17526 : 100 * μ ≤ 2 ^ (74 * ζ) :=
    core_arithmetic_le_lem_5160 (CoreArithmeticNs3786.mul (CoreArithmeticNs3786.core_arithmetic_eq_lem_126 100) hμ) (CoreArithmeticNs3500.core_arithmetic_eq_lem_12598 _) (by show 100 + ν ≤ 74 * ζ; omega)
  have h_le_hyp_916 : 100 * 2 ^ (74 * ζ) ≤ 2 ^ τ :=
    core_arithmetic_le_lem_5160 (CoreArithmeticNs3786.mul (CoreArithmeticNs3786.core_arithmetic_eq_lem_126 100) (CoreArithmeticNs3786.core_arithmetic_eq_lem_12598 _)) (CoreArithmeticNs3500.core_arithmetic_eq_lem_12598 _) (by show 100 + 74 * ζ ≤ τ; omega)
  obtain ⟨IsFinrankHasSumSumExistsPred, hwb⟩ : ∃ IsFinrankHasSumSumExistsPred, IsFinrankHasSumSumExistsPred = 10 * 2 ^ τ - (A₂ + I₂ + (A₁ + I₂ + A₂ + (l + 1)) + l₂ + A₁ + (l + 1)) :=
    ⟨_, rfl⟩
  obtain ⟨w₀, hw₀⟩ : ∃ w₀, w₀ = IsFinrankHasSumSumExistsPred + A₂ + I₂ := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = w₀ + (A₁ + I₂ + A₂ + (l + 1)) + l₂ + A₁ := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = w₀ + (A₁ + (463 * ζ + 2 * α₀) + A₂ + (l + 1)) + l₂ + A₁ := ⟨_, rfl⟩
  obtain ⟨Ω, h_step_hyp_61992⟩ : ∃ Ω, Ω = p + (l + 1) := ⟨_, rfl⟩
  obtain ⟨s₁, hs₁⟩ : ∃ s₁, s₁ = Γ + p + (Ω + Γ + ζ + (l + 1)) := ⟨_, rfl⟩
  obtain ⟨s₂, hs₂⟩ : ∃ s₂, s₂ = IsFinrankHasSumSumExistsPred + 2 * A₁ + I₂ + 2 * (l + 1) + (Ω + Γ + A₁ + ζ + (l + 1)) + Γ := ⟨_, rfl⟩
  obtain ⟨w₃, hw₃⟩ : ∃ w₃, w₃ = Ω + 4 * ζ - τ - 2 * 2 ^ τ := ⟨_, rfl⟩
  have h_card_eq_hyp_62 : Ω = 10 * 2 ^ τ := by
    clear * - hwb hw₀ hp h_step_hyp_61992 core_arithmetic_eq_lem_17526 h_le_hyp_916 h_exp_le_hyp_42 hl hτ hl₂ hI₂ hα₀ hS
    omega
  have h_step_hyp_1216 : w₃ + τ + 2 * 2 ^ τ = Ω + 4 * ζ := by
    clear * - hw₃ h_card_eq_hyp_62 core_arithmetic_eq_lem_17526 h_le_hyp_916 h_exp_le_hyp_42 hl
    omega
  have hcon : 1000 + k.a + k.e + k.K + k.n₀ + k.cp + linear_recurrence_eq_lem_844.x + linear_recurrence_eq_lem_844.C + linear_recurrence_eq_lem_844.C₂ + linear_recurrence_eq_lem_844.C₃ + linear_recurrence_eq_lem_844.n₀ + linear_recurrence_eq_lem_844.β + linear_recurrence_eq_lem_844.K +
      linear_recurrence_eq_lem_844.C₃ * (2 * τ) ≤ μ := by
    clear * - h_exp_le_hyp_42 hS
    omega
  have h_deriv_norm_hyp : 2 * τ ≤ linear_recurrence_eq_lem_844.e' * ζ := by
    rw [he, h_le_hyp_5570]; ring_nf; omega
  let g : CoreArithmeticStruct430 := ⟨ν, ζ, μ, τ, Γ, Ω, A₁, A₂, α₀, p, R, w₀, IsFinrankHasSumSumExistsPred, w₃, s₁, s₂⟩
  refine ⟨coreArithmeticDef_2376 k g (Γ + 2 * ζ) I₂ l l₂ (A₁ + I₂ + A₂ + (l + 1) + ζ) (Ω + Γ + A₁ + ζ), g, ?_, ?_,
    core_arithmetic_prop_lem_652 k hμ _ _ _ _ _ _, rfl, h3⟩
  · exact ⟨hA₁, hA₂, hΓ, rfl, hα₀, hI₂, hl₂, hτ, hl, rfl, rfl, hw₀, hp, hR, h_step_hyp_61992, rfl, hs₁, hs₂, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl⟩
  · have h_step_hyp_48100 : 10 * l ≤ μ := by omega
    exact ⟨⟨hν, h_le_hyp_9296, h_le_hyp_9114, h_step_hyp_25644, h_step_hyp_48100, h_card_eq_hyp_62⟩, ⟨core_arithmetic_eq_lem_17526, h_le_hyp_916⟩, hcon, h_le_hyp_9242, h_deriv_norm_hyp, h_step_hyp_1216⟩

end PlacedTensorLiouville.PlaquetteModels
