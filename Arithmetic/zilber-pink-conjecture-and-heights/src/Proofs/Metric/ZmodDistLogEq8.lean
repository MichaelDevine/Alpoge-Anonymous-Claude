module
public import Proofs.Metric.ZmodDistNnreal13
public import Proofs.Measure.MeasurableMeasureZmod59
public import Proofs.Metric.DistSqrtNnrealLe2
public import Proofs.Measure.MeasureZmodDistLe78

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020

theorem AuxNs1686.AuxStruct96.aux_sym_1710 (w : AuxNs1686) {ω : AuxNs26} {q n : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    {R B e τ ε τ' h : ℝ} (J : w.AuxStruct96 ω q n a R B e τ ε) (ha : AuxNs5949 n a) (aux_sym_4153 : ∀ m μ, a m μ ≤ 1)
    (hτ : τ ≤ τ') (hτ' : 2 * τ' ≤ 1) (hq : ∀ P ∈ ω.S, ((P : ℕ) : ℝ) ^ n / q ≤ τ)
    (hh : ∀ P ∈ ω.S, n * Real.log P ≤ h) :
    ∃ J' : w.AuxStruct96 ω q n a R B (e + 4 * aux_sym_406 (2 * τ') h) τ' ε, J'.Y = J.Y := by
  have hκ : ∀ t s, 0 ≤ aux_sym_406 t s := fun _ _ => Real.sqrt_nonneg _
  refine ⟨⟨J.Y, J.eqv, J.mean, J.fix,
    fun X hX => AuxNs1686.aux_sym_49.mono w (J.approx X hX) le_rfl le_rfl
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) (hκ (2 * τ') h))),
    fun X hX => ?_⟩, rfl⟩
  refine AuxNs26.AuxNs6603.mono ω (J.names X hX) le_rfl ?_
  intro P hP aux_sym_5952 E hE
  have h_step_31128 : 0 ≤ τ := le_trans (by positivity) (hq P hP)
  obtain ⟨E₀, h_step_35869⟩ := aux_lem_4050 (m := (P : ℕ) ^ n) hX
  have h_step_4528 : AuxNs2068 τ E₀ (aux_sym_1850 X) := h_step_35869.mono (by push_cast; exact hq P hP)
  have aux_sym_8036 : aux_sym_297 (fun o => E o ≠ E₀ o) ≤ 2 * τ' := by linarith [hE.aux_lem_22193 h_step_4528]
  have hU : ∀ F : aux_sym_1797 → ZMod ((P : ℕ) ^ n), AuxNs2909 F → AuxNs2909 fun o (_ : Unit) => F o := fun F hF => by
    have h' := aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_17925 hF (Equiv.funUnique Unit (ZMod ((P : ℕ) ^ n))).symm
    convert h' using 1
    funext o u
    simp
  have hd := w.dist_log_le_of_zmod_lem P (a := fun _ => a) (fun _ => ha) (ϱ := 1) (fun _ m μ => by exact_mod_cast aux_sym_4153 m μ)
    (E := fun _ => E) (E' := fun _ => E₀) (hU E hE.aux_sym_4795) (hU E₀ h_step_35869.aux_sym_4795) (by linarith) hτ' (fun _ => aux_sym_8036)
  have h_step_14909 : ∀ F : Unit → aux_sym_1797 → ZMod ((P : ℕ) ^ n), w.aux_decl_413 P n (fun _ => a) F = w.aux_decl_194 P n a (F ()) := by
    intro F
    simp only [AuxNs1686.aux_decl_413, Finset.univ_unique]
    exact aux_eq_lem_1467 _ _
  rw [h_step_14909, h_step_14909] at hd
  have hk : aux_sym_406 (2 * τ') (n * Real.log P) ≤ aux_sym_406 (2 * τ') h := by
    unfold aux_sym_406
    gcongr
    · linarith
    · exact hh P hP
  calc dist (w.A.auxDef_6224 P (J.Y X)) (w.aux_decl_194 P n a E)
      ≤ dist (w.A.auxDef_6224 P (J.Y X)) (w.aux_decl_194 P n a E₀) + dist (w.aux_decl_194 P n a E₀) (w.aux_decl_194 P n a E) := dist_triangle _ _ _
    _ ≤ e + 4 * aux_sym_406 (2 * τ') h := by
      rw [dist_comm (w.aux_decl_194 P n a E₀)]
      have := aux_sym_5952 E₀ h_step_4528
      simp only [Fintype.card_unit, Nat.cast_one, mul_one] at hd
      linarith

end aux_sym_9833
