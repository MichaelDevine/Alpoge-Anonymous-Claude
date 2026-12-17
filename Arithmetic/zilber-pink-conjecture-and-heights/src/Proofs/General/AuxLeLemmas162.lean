module
public import Proofs.General.AuxDefs55

@[expose] public section

namespace aux_sym_4249.AuxNs385
open AuxNs376

private theorem aux_lem_4866 (c : ℕ) : ∃ ν, 10000 ≤ ν ∧ c * ν ≤ 2 ^ ν := by
  obtain ⟨b₀, hb⟩ := @aux_le_lem_5087 Val.aux_sym_209 c 1
  refine ⟨b₀ + 10000, by omega, ?_⟩
  have h := hb (b₀ + 10000) (by omega)
  rw [pow_one] at h
  exact le_trans (Nat.le_add_right _ 2) h

private def auxDef_8982 (a : ℕ) : ℕ := 464 + 2 * (12 * (a * 466) + 11)
private def auxDef_3103 (a : ℕ) : ℕ := a * auxDef_8982 a + 1021 * (a * auxDef_8982 a + auxDef_8982 a) + 1

private def auxDef_11533 (k : aux_sym_584) (g : AuxStruct282) (I₁ I₂ l l₂ T₂ T' : ℕ) : aux_sym_25 :=
  let T := T' + (l + 1)
  { T', l, T₂, l₂, I₁, I₂
    H := 2 ^ (10 * g.ζ) - 1, b := 10 * g.ζ, π := 2 ^ g.p, q := 2 ^ (22 * g.ζ)
    aux_sym_4644 := 2 ^ g.R, aux_sym_9152 := 2 ^ g.R, aux_sym_4055 := 2 ^ g.R, k₀ := 2 ^ (g.A₁ + g.Γ + g.p + g.ζ), W₀ := 2 ^ g.w₀
    y := 2 ^ (g.Γ + g.Ω), Co := 2 ^ (2 * g.A₁ + 2 * g.ζ), aux_sym_8608 := 2 ^ (4 * g.A₁ + 3 * g.ζ)
    no := 2 ^ (12 * g.A₁ + 10 * g.ζ), γ₁ := 2 ^ g.Γ, fld_1238 := g.ζ, σ₁ := 2 ^ g.s₁, q₁ := g.μ
    aux_sym_1212 := 2 ^ (3 * g.A₂ + 2 * I₂ + 3 * g.ζ), fld_1923 := 2 ^ (6 * g.A₂ + 4 * I₂ + 5 * g.ζ)
    aux_sym_7974 := 2 ^ (18 * g.A₂ + 12 * I₂ + 16 * g.ζ), γ₂ := 2 ^ I₂
    fld_2379 := 4 * (0 + k.K * 2 ^ (12 * g.A₁ + 10 * g.ζ)) + g.ζ
    σ₂ := 2 ^ g.s₂, σ₃ := 2 ^ (2 * g.A₁ + g.Γ + 2 * (l + 1) + I₂ + g.ζ)
    D₁ := 2 ^ (25 * (g.A₂ + I₂)), D := 2 ^ (2 * l₂), d := 2 * l₂, aux_sym_10774 := Nat.two_pow_pos _
    s := 2 ^ (g.Ω + T + 11 * g.ζ), Δ := 2 ^ (g.Ω + T), h₀ := 2 ^ (g.Ω + 22 * g.ζ)
    h := 2 ^ (g.Ω + 22 * g.ζ) * 2 ^ T + 1
    fld_2249 := 2 ^ (g.Ω + T + g.A₁ + g.Γ + g.ζ), fld_1787 := 2 ^ (g.Ω + T + g.A₂ + I₂ + 2 * g.ζ)
    fld_2833 := 2 ^ (2 * g.A₁ + 2 * (l + 1) + I₂ + 2 * g.ζ), fld_2287 := 2 ^ (2 * g.A₁ + 2 * (l + 1) + 2 * I₂ + g.A₂ + 2 * g.ζ)
    Λ := T₂ + l₂ + g.A₁ + (l + 1) + g.A₂ + I₂ + 2 * g.ζ
    aux_sym_1473 := 2 ^ g.aux_sym_9191, x₂ := 2 ^ (g.w₀ + 5 * g.τ + g.ζ), aux_sym_2730 := 2 ^ g.τ, W₃ := 2 ^ g.w₃
    v₀ := 2 ^ g.Ω, v := 2 ^ (g.Ω + 5 * g.ζ), lam := 2 ^ g.ζ, z := 2 ^ g.ζ, kt := 2 ^ (74 * g.ζ)
    C₀ := 2 ^ (23 * g.ζ), C₀' := 2 ^ (24 * g.ζ), n := 2 ^ (73 * g.ζ), aux_sym_10735 := 2 ^ (g.p + 1032 * g.τ)
    c₁ := 2 ^ (g.Ω + T + 23 * g.ζ), c := 2 ^ (g.Ω + T + g.Γ + 13 * g.ζ), c₂ := 2 ^ (g.Ω + T + g.Γ + 14 * g.ζ)
    g := 2 ^ (g.Ω + T + 11 * g.ζ), m₁ := 2 ^ (g.Ω + T + g.Γ + 2 * g.ζ), m₃ := 2 ^ (g.Ω + T + 9 * g.ζ)
    aux_sym_1749 := 2 ^ (74 * g.ζ), w := 3 * T, aux_sym_8567 := 2 ^ (g.Ω + 167 * g.ζ) }

private theorem aux_lem_5464 (k : aux_sym_584) {g : AuxStruct282} (hμ : aux_sym_10408 g.μ g.ν) (I₁ I₂ l l₂ T₂ T' : ℕ) :
    aux_sym_4191 (auxDef_11533 k g I₁ I₂ l l₂ T₂ T') g := by
  constructor
  all_goals first | exact hμ | exact Nat.sub_add_cancel Nat.one_le_two_pow | rfl

theorem aux_lem_6996 (k : aux_sym_584) (h1 : 1 ≤ k.a) (h3 : 1 ≤ k.K) : ∃ e', 8 ≤ e' ∧ ∀ aux_sym_9236 : AuxStruct72, aux_sym_9236.e' = e' →
    ∃ P g, Choice k aux_sym_9236 P g := by
  refine ⟨2 * auxDef_3103 k.a + 8, by omega, fun aux_sym_9236 he => ?_⟩
  obtain ⟨S, hS⟩ : ∃ S, S = 1000 + k.a + k.e + k.K + k.n₀ + k.cp + aux_sym_9236.x + aux_sym_9236.C + aux_sym_9236.C₂ + aux_sym_9236.C₃ + aux_sym_9236.n₀ + aux_sym_9236.β +
    aux_sym_9236.K := ⟨_, rfl⟩
  obtain ⟨ν, hν, hc⟩ := aux_lem_4866 ((10400 + 20 * aux_sym_9236.C₂ + 2 * aux_sym_9236.C₃) * auxDef_3103 k.a * (10000 + aux_sym_9236.C₃) + S)
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = (10000 + aux_sym_9236.C₃) * ν := ⟨_, rfl⟩
  have h_step_33184 : 10000 * ν ≤ ζ := hζ ▸ Nat.mul_le_mul_right ν (by omega)
  have h_step_32966 : aux_sym_9236.C₃ * ν ≤ ζ := hζ ▸ Nat.mul_le_mul_right ν (by omega)
  obtain ⟨Γ, hΓ⟩ : ∃ Γ, Γ = 464 * ζ := ⟨_, rfl⟩
  obtain ⟨A₁, hA₁⟩ : ∃ A₁, k.a * (Γ + 2 * ζ) = A₁ := ⟨_, rfl⟩
  obtain ⟨α₀, hα₀⟩ : ∃ α₀, α₀ = 12 * A₁ + 11 * ζ := ⟨_, rfl⟩
  obtain ⟨I₂, hI₂⟩ : ∃ I₂, I₂ = Γ + 2 * α₀ := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A₂, k.a * I₂ = A₂ := ⟨_, rfl⟩
  obtain ⟨l₂, hl₂⟩ : ∃ l₂, l₂ = 1021 * (A₂ + I₂) := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = A₂ + l₂ + ζ := ⟨_, rfl⟩
  have h_step_20004 : τ = auxDef_3103 k.a * ζ := by subst_vars; unfold auxDef_3103 auxDef_8982; ring
  obtain ⟨l, hl⟩ : ∃ l, l = 1040 * τ + aux_sym_9236.C₂ * (2 * τ) := ⟨_, rfl⟩
  obtain ⟨μ, h_step_23756⟩ : ∃ μ, μ = 10 * l + S + aux_sym_9236.C₃ * (2 * τ) := ⟨_, rfl⟩
  have h_step_32508 : Γ + 2 * ζ ≤ A₁ := hA₁ ▸ Nat.le_mul_of_pos_left _ h1
  have h_step_22664 : I₂ ≤ A₂ := hA₂ ▸ Nat.le_mul_of_pos_left _ h1
  have hμ : aux_sym_10408 μ ν := by
    have e : μ = (10400 + 20 * aux_sym_9236.C₂ + 2 * aux_sym_9236.C₃) * auxDef_3103 k.a * (10000 + aux_sym_9236.C₃) * ν + S := by
      rw [h_step_23756, hl, h_step_20004, hζ]; ring
    have hS' : S ≤ S * ν := Nat.le_mul_of_pos_right _ (by omega)
    unfold aux_sym_10408
    rw [add_mul] at hc
    omega
  have aux_sym_7550 : 100 * μ ≤ 2 ^ (74 * ζ) :=
    aux_sym_8340 (aux_sym_10408.mul (aux_sym_10408.aux_lem_283 100) hμ) (aux_sym_9554.aux_lem_16339 _) (by show 100 + ν ≤ 74 * ζ; omega)
  have h_step_3248 : 100 * 2 ^ (74 * ζ) ≤ 2 ^ τ :=
    aux_sym_8340 (aux_sym_10408.mul (aux_sym_10408.aux_lem_283 100) (aux_sym_10408.aux_lem_16339 _)) (aux_sym_9554.aux_lem_16339 _) (by show 100 + 74 * ζ ≤ τ; omega)
  obtain ⟨aux_sym_9191, hwb⟩ : ∃ aux_sym_9191, aux_sym_9191 = 10 * 2 ^ τ - (A₂ + I₂ + (A₁ + I₂ + A₂ + (l + 1)) + l₂ + A₁ + (l + 1)) :=
    ⟨_, rfl⟩
  obtain ⟨w₀, hw₀⟩ : ∃ w₀, w₀ = aux_sym_9191 + A₂ + I₂ := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = w₀ + (A₁ + I₂ + A₂ + (l + 1)) + l₂ + A₁ := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = w₀ + (A₁ + (463 * ζ + 2 * α₀) + A₂ + (l + 1)) + l₂ + A₁ := ⟨_, rfl⟩
  obtain ⟨Ω, h_step_54887⟩ : ∃ Ω, Ω = p + (l + 1) := ⟨_, rfl⟩
  obtain ⟨s₁, hs₁⟩ : ∃ s₁, s₁ = Γ + p + (Ω + Γ + ζ + (l + 1)) := ⟨_, rfl⟩
  obtain ⟨s₂, hs₂⟩ : ∃ s₂, s₂ = aux_sym_9191 + 2 * A₁ + I₂ + 2 * (l + 1) + (Ω + Γ + A₁ + ζ + (l + 1)) + Γ := ⟨_, rfl⟩
  obtain ⟨w₃, hw₃⟩ : ∃ w₃, w₃ = Ω + 4 * ζ - τ - 2 * 2 ^ τ := ⟨_, rfl⟩
  have h_step_40307 : Ω = 10 * 2 ^ τ := by
    clear * - hwb hw₀ hp h_step_54887 aux_sym_7550 h_step_3248 h_step_23756 hl hτ hl₂ hI₂ hα₀ hS
    omega
  have h_step_1038 : w₃ + τ + 2 * 2 ^ τ = Ω + 4 * ζ := by
    clear * - hw₃ h_step_40307 aux_sym_7550 h_step_3248 h_step_23756 hl
    omega
  have hcon : 1000 + k.a + k.e + k.K + k.n₀ + k.cp + aux_sym_9236.x + aux_sym_9236.C + aux_sym_9236.C₂ + aux_sym_9236.C₃ + aux_sym_9236.n₀ + aux_sym_9236.β + aux_sym_9236.K +
      aux_sym_9236.C₃ * (2 * τ) ≤ μ := by
    clear * - h_step_23756 hS
    omega
  have h_step_28246 : 2 * τ ≤ aux_sym_9236.e' * ζ := by
    rw [he, h_step_20004]; ring_nf; omega
  let g : AuxStruct282 := ⟨ν, ζ, μ, τ, Γ, Ω, A₁, A₂, α₀, p, R, w₀, aux_sym_9191, w₃, s₁, s₂⟩
  refine ⟨auxDef_11533 k g (Γ + 2 * ζ) I₂ l l₂ (A₁ + I₂ + A₂ + (l + 1) + ζ) (Ω + Γ + A₁ + ζ), g, ?_, ?_,
    aux_lem_5464 k hμ _ _ _ _ _ _, rfl, h3⟩
  · exact ⟨hA₁, hA₂, hΓ, rfl, hα₀, hI₂, hl₂, hτ, hl, rfl, rfl, hw₀, hp, hR, h_step_54887, rfl, hs₁, hs₂, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl⟩
  · have h_step_42554 : 10 * l ≤ μ := by omega
    exact ⟨⟨hν, h_step_33184, h_step_32508, h_step_22664, h_step_42554, h_step_40307⟩, ⟨aux_sym_7550, h_step_3248⟩, hcon, h_step_32966, h_step_28246, h_step_1038⟩

end aux_sym_4249.AuxNs385
