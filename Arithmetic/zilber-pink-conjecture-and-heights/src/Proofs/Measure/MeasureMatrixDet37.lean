module
public import Proofs.Measure.MeasureZmodPrime193
public import Proofs.Matrix.MatrixDetZmodEq24

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : aux_sym_1797 → ZMod (p ^ n)}

def AuxNs6901 (E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)) (v : OnePoint (ZMod p)) (L L' : aux_sym_1797 → ZMod (p ^ n)) : Prop :=
  ∃ g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ n)), IsUnit g.det ∧ L = aux_sym_378 (g 0) ![E₁, E₂] ∧
    L' = aux_sym_378 (g 1) ![E₁, E₂] ∧ ∃ u : (ZMod p)ˣ, ∀ ω, aux_sym_1611 p 0 (L ω) = u * aux_sym_1611 p 0 (aux_sym_4010 E₁ E₂ v ω)

omit [W.IsDense] in
theorem aux_eq_lem_9027 (h : ∀ i, ∀ μ ∈ aux_decl_165 p, a i μ = b i μ) : zmodPrimeNnrealDef_6 S n a = zmodPrimeNnrealDef_6 S n b := by
  have hc : ∀ m, aux_sym_9833.aux_sym_23 p (a m - a (m + 1)) = aux_sym_9833.aux_sym_23 p (b m - b (m + 1)) := by
    intro m
    funext μ
    by_cases hμ : μ ∈ aux_decl_165 p
    · simp [aux_sym_9833.aux_sym_23, hμ, h m μ hμ, h (m + 1) μ hμ]
    · simp [aux_sym_9833.aux_sym_23, hμ]
  funext E
  simp only [zmodPrimeNnrealDef_6, hc]

theorem eq_of_zmod_lem_261 (hb : AuxNs5949 n b) (he : AuxNs5949 n e)
    (hint : ∀ m, ∀ μ ∈ aux_decl_165 p, e m μ ≤ b m μ ∧ b (m + 1) μ ≤ e m μ) {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)}
    (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) {v : OnePoint (ZMod p)} {L L' : aux_sym_1797 → ZMod (p ^ n)} (hF : AuxNs6901 E₁ E₂ v L L') :
    zmodNnrealDef_14 S n b e E₁ E₂ v = zmodPrimeNnrealDef_6 S n b L ⊞₂ zmodPrimeNnrealDef_6 S n e L' := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ∀ (c : ℕ → ℝ → ℝ≥0) (F : aux_sym_1797 → ZMod (p ^ 0)), zmodPrimeNnrealDef_6 S 0 c F = 0 := by
      intro c F
      simp [zmodPrimeNnrealDef_6, aux_sym_4518]
    simp only [zmodNnrealDef_14, aux_sym_5829, h0]
  obtain ⟨g, hg, rfl, rfl, u, hu⟩ := hF
  obtain ⟨α, β, γ, δ, hL, hL', aux_sym_6395⟩ := zmod_eq_of_matrix_det_lem g hg E₁ E₂ v
  set X := aux_sym_4010 E₁ E₂ v with h_step_47152
  set Y := aux_sym_8286 E₁ E₂ v with h_step_47949
  have hXY : AuxNs2909 (aux_sym_352 X Y) := (aux_lem_14401 hE v).1
  haveI : Fact (1 < p ^ n) := ⟨Nat.one_lt_pow hn.ne' (Fact.out : p.Prime).one_lt⟩
  obtain ⟨ω₁, hω₁⟩ := eq_of_zmod_lem_111 hXY 1 0
  obtain ⟨h_step_36316, h_step_46737⟩ := eq_of_zmod_lem_111 hXY 0 1
  have hα : IsUnit α := by
    apply of_zmod_lem_232
    have h := hu ω₁
    rw [hL ω₁, hω₁.1, hω₁.2] at h
    simp only [mul_one, mul_zero, add_zero] at h
    rw [h, eq_of_zmod_lem_220 (1 : ZMod (p ^ n)), ZMod.val_one]
    simp
  obtain ⟨k, hk⟩ : ∃ k : ZMod (p ^ n), β = (p : ZMod (p ^ n)) * k := by
    apply zmod_eq_lem_56
    have h := hu h_step_36316
    rw [hL h_step_36316, h_step_46737.1, h_step_46737.2] at h
    simp only [mul_one, mul_zero, zero_add] at h
    rw [h, eq_of_zmod_lem_220 (0 : ZMod (p ^ n)), ZMod.val_zero]
    simp
  have h_step_12472 : ((hα.unit⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * α = 1 := hα.val_inv_mul
  have h1 : ∀ m, ∀ μ ∈ aux_decl_165 p, b (m + ((1 : Fin 2) : ℕ)) μ ≤ e m μ := fun m μ hμ => by
    simpa using (hint m μ hμ).2
  have s1 := zmod_lem_72 S hb he 1 h1 hα.unit k hXY
  have h_step_6491 : (fun ω => (hα.unit : ZMod (p ^ n)) * X ω + (p : ZMod (p ^ n)) ^ ((1 : Fin 2) : ℕ) * k * Y ω) =
      aux_sym_378 (g 0) ![E₁, E₂] := by
    funext ω
    rw [hL ω, hk]
    simp only [IsUnit.unit_spec, Fin.val_one, pow_one]
  rw [h_step_6491] at s1
  have h_step_44003 : AuxNs2909 (aux_sym_352 Y (aux_sym_378 (g 0) ![E₁, E₂])) := by
    refine AuxNs2909.aux_lem_15845 hXY fun ω ω' => ?_
    simp only [aux_sym_352, Prod.mk.injEq, hL]
    constructor
    · rintro ⟨hx, hy⟩
      exact ⟨hy, by rw [hx, hy]⟩
    · rintro ⟨hy, hx⟩
      refine ⟨?_, hy⟩
      have h2 : α * X ω = α * X ω' := by
        rw [hy] at hx
        linear_combination hx
      have h3 := congrArg (fun t => ((hα.unit⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * t) h2
      simpa [← mul_assoc, h_step_12472] using h3
  have h_step_29665 : IsUnit (((hα.unit⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * (α * δ - β * γ)) :=
    (Units.isUnit _).mul aux_sym_6395
  have h0 : ∀ m, ∀ μ ∈ aux_decl_165 p, e (m + ((0 : Fin 2) : ℕ)) μ ≤ b m μ := fun m μ hμ => by
    simpa using (hint m μ hμ).1
  have s2 := zmod_lem_72 S he hb 0 h0 h_step_29665.unit (γ * ((hα.unit⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n))) h_step_44003
  have h_step_30155 : (fun ω => (h_step_29665.unit : ZMod (p ^ n)) * Y ω + (p : ZMod (p ^ n)) ^ ((0 : Fin 2) : ℕ) *
      (γ * ((hα.unit⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n))) * aux_sym_378 (g 0) ![E₁, E₂] ω) = aux_sym_378 (g 1) ![E₁, E₂] := by
    funext ω
    simp only [IsUnit.unit_spec, Fin.val_zero, pow_zero, one_mul, hL ω, hL' ω]
    linear_combination (δ * Y ω + γ * X ω) * h_step_12472
  rw [h_step_30155] at s2
  show zmodPrimeNnrealDef_6 S n b X ⊞₂ zmodPrimeNnrealDef_6 S n e Y = _
  rw [← s1, aux_sym_7494, ← s2, aux_sym_7494]

end aux_sym_9833.Cone
