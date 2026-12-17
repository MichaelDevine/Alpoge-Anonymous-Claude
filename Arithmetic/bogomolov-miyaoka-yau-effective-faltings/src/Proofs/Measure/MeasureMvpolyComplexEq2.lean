import Proofs.Measure.MeasureMvpolyComplexNeZero3

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362
open AuxNs5459 (AuxStruct22 aux_sym_1914)

open AuxNs1357

private theorem eq_of_mvpoly_complex_lem_19 {Δ : MvPolynomial (Fin 1) ℂ} {r : ℝ}
    (hr : ∀ b : ℂ, MvPolynomial.eval (fun _ => b) Δ = 0 → ‖b‖ + r < r⁻¹ ∧
      ∀ b' : ℂ, MvPolynomial.eval (fun _ => b') Δ = 0 → b' ≠ b → 2 * r < ‖b' - b‖)
    {b b' : Option ℂ} (hb : ∀ c, b = some c → MvPolynomial.eval (fun _ => c) Δ = 0)
    (hb' : ∀ c, b' = some c → MvPolynomial.eval (fun _ => c) Δ = 0) {z : ℂ} (h : aux_sym_167 b z ∈ complexNormDef_42 1 r)
    (h' : aux_sym_167 b' z ∈ complexNormDef_42 1 r) : b = b' := by
  have key : ∀ c, MvPolynomial.eval (fun _ => c) Δ = 0 → aux_sym_167 none z ∈ complexNormDef_42 1 r →
      aux_sym_167 (some c) z ∉ complexNormDef_42 1 r := fun c hc h₁ h₂ => by
    have hz : 0 < ‖z‖ := norm_pos_iff.2 fun e => h₁.1 (by simp [aux_sym_167, e])
    have h₃ : ‖z‖⁻¹ < r := by simpa [aux_sym_167] using h₁.2
    have h₄ : ‖z - c‖ < r := by simpa [aux_sym_167] using h₂.2
    linarith [inv_lt_of_inv_lt₀ hz h₃, norm_sub_norm_le z c, (hr c hc).1]
  cases b with
  | none =>
    cases b' with
    | none => rfl
    | some c' => exact absurd h' (key c' (hb' c' rfl) h)
  | some c =>
    cases b' with
    | none => exact absurd h (key c (hb c rfl) h')
    | some c' =>
      by_contra aux_sym_8036
      have h₁ : ‖z - c‖ < r := by simpa [aux_sym_167] using h.2
      have h₂ : ‖z - c'‖ < r := by simpa [aux_sym_167] using h'.2
      have h₃ := (hr c (hb c rfl)).2 c' (hb' c' rfl) fun e => aux_sym_8036 (e ▸ rfl)
      have h₄ : c' - c = z - c - (z - c') := by ring
      linarith [norm_sub_le (z - c) (z - c'), h₄ ▸ h₃]

theorem aux_lem_15794 : auxDef_8989 := by
  intro pd X _ C hC
  have aux_sym_5944 := AuxNs329.mvpoly_eval_eq_zero_of_complex_lem hC.1
  obtain ⟨r, hr, hsep⟩ := aux_lem_8918 aux_sym_5944
  let B : Set (Option ℂ) := {b | ∀ c, b = some c → MvPolynomial.eval (fun _ => c) C.Δ = 0}
  have hB : B.Finite := ((aux_sym_5944.image some).insert none).subset fun b hb => by
    cases b with
    | none => exact mem_insert _ _
    | some c => exact mem_insert_of_mem _ ⟨c, hb c rfl, rfl⟩
  have := hB.to_subtype
  choose k e σ he hx using fun b : B =>
    complex_continuous_lt_of_mvpoly_lem pd hC b.1 hr fun t ht => mvpoly_eval_ne_zero_of_complex_lem_6 hsep b.2 ht
  have h : C.mvpolyComplexContinuousDef (fun i : Σ b, Fin (k b) => i.1.1) (fun i => e i.1 i.2) (fun i => σ i.1 i.2) r := by
    refine ⟨hr, hsep, fun i => ⟨(he i.1 i.2).1, i.1.2, (he i.1 i.2).2⟩, fun x h_step_30220 h_step_42453 => ?_⟩
    have hΔ : MvPolynomial.eval (fun _ => C.p x 0) C.Δ ≠ 0 := by
      rw [AuxNs329.aux_eq_lem_10858]
      exact hC.2.1 x h_step_30220
    obtain ⟨b, hb⟩ : ∃ b : B, aux_sym_167 b.1 (C.p x 0) ∈ complexNormDef_42 1 r := by
      rcases h_step_42453 with hz | ⟨c, hc, hz⟩
      · have hpos := (inv_pos.2 hr).trans hz
        refine ⟨⟨none, fun _ h => absurd h (by simp)⟩, inv_ne_zero (norm_pos_iff.1 hpos), ?_⟩
        simpa [aux_sym_167] using inv_lt_of_inv_lt₀ hr hz
      · refine ⟨⟨some c, fun _ h => Option.some.inj h ▸ hc⟩, sub_ne_zero.2 fun h => hΔ (h ▸ hc), ?_⟩
        simpa [aux_sym_167] using hz
    obtain ⟨z, hz, huniq⟩ := hx b x h_step_30220 hb
    refine ⟨(⟨b, z.1⟩, z.2), hz, ?_⟩
    rintro ⟨⟨b', i⟩, s⟩ ⟨hs, hsx⟩
    have hb' : aux_sym_167 b'.1 (C.p x 0) ∈ complexNormDef_42 1 r := by
      rw [(iff_of_complex_option_lem b'.1 (e b' i) _ s).2 (hsx ▸ ((he b' i).2.2 s hs).2)]
      exact ⟨pow_ne_zero _ hs.1, by simpa using hs.2⟩
    obtain rfl : b' = b := Subtype.ext (eq_of_mvpoly_complex_lem_19 hsep b'.2 b.2 hb' hb)
    rw [← huniq (i, s) ⟨hs, hsx⟩]
  exact ⟨_, _, _, _, r, of_complex_option_lem_14 h (Finite.equivFin _).symm⟩

end aux_sym_5167.aux_sym_7962.AuxNs362
