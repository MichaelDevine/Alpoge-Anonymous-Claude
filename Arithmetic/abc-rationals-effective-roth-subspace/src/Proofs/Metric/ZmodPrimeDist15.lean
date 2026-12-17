import Proofs.Measure.MeasureMatrixDetDefs3
import Proofs.Measure.MeasurableMeasureZmodLe

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4781.AuxNs3552

open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4781.AuxNs6801

private theorem of_zmod_lem_71 {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] {E : σ → aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 fun ω α => E α ω) {α γ : σ}
    (aux_sym_8036 : α ≠ γ) {b : ZMod (p ^ n)} (hb : IsUnit b) (c : ZMod (p ^ n)) :
    AuxNs2909 fun ω δ => Function.update E α (fun ω => b * E α ω + c * E γ ω) δ ω := by
  convert hE.comp (aux_sym_1256.aux_lem_30302 (AuxNs594.auxDef_6973 α γ b c)
    (AuxNs594.aux_surjective_lem_35 aux_sym_8036 hb c)) using 1
  funext ω δ
  by_cases hδ : δ = α
  · subst hδ
    simp [AuxNs594.auxDef_6973]
  · simp [AuxNs594.auxDef_6973, hδ]

def zmodPrimeDistDef_4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : aux_sym_1256.zmodPrimeDef_17 p) (n : ℕ) (ζ : AuxNs5297 W n) (κ κ₁ : ℝ)
      (l : ℝ≥0)
    {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0) (k : ℕ) (e e₀ b : ℝ)
    (E : σ → aux_sym_1797 → ZMod (p ^ n)) (N : Fin k → ℤ) (s₁ s₂ : ℤ) (u : Fin k → W.M.F) (x : W.M.F),
    ZmodDistNnrealStruct ζ κ κ₁ l → aux_sym_2011 ζ κ α γ a k e → 0 < n → α ≠ γ → 0 < k → AuxNs2909 (fun ω α => E α ω) →
    Function.Injective (fun v => (N v : ZMod p)) → ¬ (p : ℤ) ∣ s₂ →
    (∀ v, dist (u v)
        (ζ (Function.update E α fun ω => E α ω + (N v : ZMod (p ^ n)) * E γ ω) a) ≤ e₀) →
    dist x (aux_decl_254 (K := AlgebraicClosure (ZMod p)) p (fun v => algHomZmodDef_7 (N v : ZMod p)) u
        (algHomZmodDef_7 ((s₁ : ZMod p) / s₂))) ≤ b →
    let aux_sym_991 := Function.update E α fun ω => (s₂ : ZMod (p ^ n)) * E α ω + (s₁ : ZMod (p ^ n)) * E γ ω
    let r := aux_sym_2804 (ζ E a)
    let δ := k * e₀ + b
    let μ := aux_sym_127 n κ (fun j => a (α, j)) - aux_sym_127 n κ (fun j => a (γ, j)) + e
    k * r ^ 2 - μ - δ * r ≤ aux_sym_6129 x (ζ aux_sym_991 a) ∧ dist ((k : ℝ≥0)⁻¹ • x) (ζ aux_sym_991 a) ≤ δ / k + √(2 * μ / k) ∧
      aux_sym_2804 x ≤ k * r + δ

theorem aux_lem_27456 : zmodPrimeDistDef_4 := by
  intro p _ _ W n ζ κ κ₁ l σ _ _ α γ a k e e₀ b E N s₁ s₂ u x hζ hcb hn aux_sym_8036 hk hE hN hs₂ hu hx
  dsimp only
  have h_step_44742 : ((s₂ : ℤ) : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hunit : IsUnit ((s₂ : ℤ) : ZMod (p ^ n)) := by
    rw [ZMod.coe_int_isUnit_iff_isCoprime, Nat.cast_pow]
    exact ((Nat.prime_iff_prime_int.1 Fact.out).coprime_iff_not_dvd.2 hs₂).pow_left
  have bound := hcb E (fun v => (N v : ZMod (p ^ n))) (s₂ : ZMod (p ^ n)) (s₁ : ZMod (p ^ n))
    ((s₁ : ZMod p) / s₂) hE (by simpa only [AuxNs2799.zmod_eq_lem_161 hn] using hN) hunit
    (by rw [AuxNs2799.zmod_eq_lem_161 hn, AuxNs2799.zmod_eq_lem_161 hn, div_mul_cancel₀ _ h_step_44742])
  simp only [AuxNs2799.zmod_eq_lem_161 hn] at bound
  have h_step_14318 : ∀ v, AuxNs2909 fun ω δ =>
      Function.update E α (fun ω => E α ω + (N v : ZMod (p ^ n)) * E γ ω) δ ω := fun v => by
    simpa only [one_mul] using of_zmod_lem_71 hE aux_sym_8036 isUnit_one (N v : ZMod (p ^ n))
  have h_step_14260 := AuxNs2799.eq_of_zmod_nnreal_lem_26 hζ (of_zmod_lem_71 hE aux_sym_8036 hunit (s₁ : ZMod (p ^ n))) hE a
  set z : Fin k → W.M.F := fun v =>
    ζ (Function.update E α fun ω => E α ω + (N v : ZMod (p ^ n)) * E γ ω) a
  set s := algHomZmodDef_7 ((s₁ : ZMod p) / (s₂ : ZMod p))
  set h := aux_decl_254 (K := AlgebraicClosure (ZMod p)) p (fun v => algHomZmodDef_7 (N v : ZMod p)) z s
  have hinj : Function.Injective fun v => algHomZmodDef_7 (N v : ZMod p) :=
    AuxNs2799.aux_injective_lem_13.comp hN
  have h_step_46876 : aux_sym_2804 h ≤ k * aux_sym_2804 (ζ E a) := (dist_sum_le_lem_23 W.mass p hinj z z s).2.trans_eq <| by
    simp [z, AuxNs2799.eq_of_zmod_nnreal_lem_26 hζ (h_step_14318 _) hE a]
  have hsum : ∑ v, dist (u v) (z v) ≤ k * e₀ :=
    (Finset.sum_le_sum fun v _ => hu v).trans_eq (by simp)
  have h_step_42453 : dist x h ≤ k * e₀ + b := by
    linarith [(dist_sum_le_lem_23 W.mass p hinj u z s).1,
      dist_triangle x (aux_decl_254 (K := AlgebraicClosure (ZMod p)) p (fun v => algHomZmodDef_7 (N v : ZMod p)) u s) h]
  have hip : k * aux_sym_2804 (ζ E a) ^ 2 - (aux_sym_127 n κ (fun j => a (α, j)) - aux_sym_127 n κ (fun j => a (γ, j)) + e)
      ≤ aux_sym_6129 h (ζ (Function.update E α fun ω =>
        (s₂ : ZMod (p ^ n)) * E α ω + (s₁ : ZMod (p ^ n)) * E γ ω) a) := by
    linarith
  have h_step_25907 := AuxNs2799.dist_nnreal_le_lem_3 hk h_step_46876 h_step_14260 hip h_step_42453
  refine ⟨h_step_25907.1, h_step_25907.2, ?_⟩
  have hx₀ : aux_sym_2804 x = dist x 0 := rfl
  have hh₀ : aux_sym_2804 h = dist h 0 := rfl
  linarith [dist_triangle x h 0]

end aux_sym_4781.AuxNs3552
