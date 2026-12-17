module
public import Proofs.Measure.MeasureGaloisNumberField273
public import Proofs.Metric.ZmodDistLogLe21
public import Proofs.Measure.MeasurableMeasureIntegrableEq59
public import Proofs.Measure.MeasureDistLogLe22
public import Proofs.Measure.MeasureGaloisNumberFieldEq135
public import Proofs.Metric.ZmodDistLog12

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace GaloisNumberFieldNs73

theorem aux_le_lem_6676 (w : AuxNs1686 L) {q : ℕ} [NeZero q] {X : aux_sym_1797 → aux_sym_8728 w.D q} (hX : AuxNs2909 X) {Γ : Type} [Fintype Γ]
    (f : aux_sym_8728 w.D q → Γ) {T : ℝ} (hq : (Fintype.card w.D : ℝ) * Real.log q ≤ T) :
    aux_sym_2804 (aux_sym_9505 w.W (f ∘ X)) ≤ √T := by
  have h1 : H (f ∘ X) ≤ H X := aux_le_lem_9674 hX.1 (fun ω ω' h => by simp [Function.comp, h])
  rw [hX.H, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow] at h1
  rw [← Real.sqrt_sq (aux_sym_6881 _), aux_eq_lem_12804 (hX.1.comp f)]
  exact Real.sqrt_le_sqrt (h1.trans hq)

theorem alg_hom_card_eq_lem (w : AuxNs1686 L) : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card w.D := by
  rw [Fintype.card_eq_nat_card (α := L ≃ₐ[ℚ] L), IsGalois.card_aut_eq_finrank, Module.finrank_eq_card_basis w.b]

theorem aux_sym_10950 (sc : AuxStruct286) : sc.τ ≤ 1 := by
  have hT := sc.aux_sym_5686
  have he := sc.aux_sym_1729
  have hTi : 1 / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith [sc.aux_sym_2272]
  exact sc.fld_2523.trans (pow_le_one₀ (div_nonneg he.le (by linarith)) h1)

end GaloisNumberFieldNs73

open GaloisNumberFieldNs73

theorem card_le_of_alg_hom_log_lem (w : AuxNs1686 L) {sc : AuxStruct286} {M M₀ : ℕ} [NeZero M] [NeZero M₀]
    {a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : w.AuxNs3532 sc M a) (J' : w.AuxNs3532 sc M₀ a) (hc : w.aux_sym_9065 ≤ sc.T) (hM : M₀ ≤ M)
    {X : aux_sym_1797 → aux_sym_8728 w.D M} {X' : aux_sym_1797 → aux_sym_8728 w.D M₀} (hX : AuxNs2909 X) (hX' : AuxNs2909 X') {ρ : ℝ}
    (hρ : aux_sym_297 (fun o => w.algHomDef_175 1 X o ≠ w.algHomDef_175 1 X' o) ≤ ρ) (h_step_52297 : ρ ≤ sc.τ / 4) {Γ : Type} [Fintype Γ]
    (f : 𝓞 L → Γ) (hf : Real.log (Fintype.card Γ) ≤ sc.T) :
    aux_sym_6129 (w.aux_sym_8035 J X) (aux_sym_9505 w.W (f ∘ w.algHomDef_175 1 X)) ≤
      aux_sym_6129 (w.aux_sym_8035 J' X') (aux_sym_9505 w.W (f ∘ w.algHomDef_175 1 X')) + 40 * (Fintype.card w.D : ℝ) * sc.e * √sc.T +
        2 * aux_sym_2300 ρ sc.T * (aux_sym_2804 (w.aux_sym_8035 J X) + aux_sym_2804 (w.aux_sym_8035 J' X')) := by
  have hτ1 := aux_sym_10950 sc
  have aux_sym_9320 : ∀ τ : L ≃ₐ[ℚ] L, aux_sym_297 (fun o => w.algHomDef_175 τ X o ≠ w.algHomDef_175 τ X' o) ≤ sc.τ / 2 := fun τ => by
    refine le_trans (AuxNs325.aux_le_lem_3747 fun o h => ?_) (hρ.trans (by linarith [sc.aux_sym_3445]))
    intro h'
    exact h (by rw [AuxNs1686.eq_of_alg_hom_lem_149 w τ X o, AuxNs1686.eq_of_alg_hom_lem_149 w τ X' o, h'])
  have hdist : dist (w.aux_sym_8035 J X) (w.aux_sym_8035 J' X') ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (20 * sc.e) := by
    refine (dist_sum_le_of_finset_lem_2 _ _ _).trans ?_
    calc ∑ τ ∈ Finset.univ, dist ((J τ).Y X) ((J' τ).Y X') ≤ ∑ h_step_19962 ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), 20 * sc.e :=
          Finset.sum_le_sum fun τ _ => aux_sym_9833.Field.AuxNs305.AuxNs1686.AuxNs3805.dist_le_of_nnreal_lem_51 w (J τ) hc (J' τ) hX hX' (aux_sym_9320 τ)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hL : Loc (f ∘ w.algHomDef_175 1 X) := (w.aux_lem_14091 1 hX.1).comp f
  have hL' : Loc (f ∘ w.algHomDef_175 1 X') := (w.aux_lem_14091 1 hX'.1).comp f
  have hF : dist (aux_sym_9505 w.W (f ∘ w.algHomDef_175 1 X)) (aux_sym_9505 w.W (f ∘ w.algHomDef_175 1 X')) ≤ 2 * aux_sym_2300 ρ sc.T :=
    aux_sym_9833.dist_le_of_log_card_lem_3 w.W hL hL'
      (le_trans (AuxNs325.aux_le_lem_3747 fun o h => by intro h'; apply h; simp only [Function.comp_apply, h']) hρ) (by linarith) hf
  have h_step_52342 : aux_sym_2804 (aux_sym_9505 w.W (f ∘ w.algHomDef_175 1 X')) ≤ √sc.T := by
    rw [← Real.sqrt_sq (aux_sym_6881 _), aux_eq_lem_12804 hL']
    exact Real.sqrt_le_sqrt ((aux_sym_9833.log_card_le_lem_38 hL').trans hf)
  have hA := aux_le_lem_3977 (w.aux_sym_8035 J X) (aux_sym_9505 w.W (f ∘ w.algHomDef_175 1 X)) (aux_sym_9505 w.W (f ∘ w.algHomDef_175 1 X'))
  have hB := aux_le_lem_3977 (aux_sym_9505 w.W (f ∘ w.algHomDef_175 1 X')) (w.aux_sym_8035 J X) (w.aux_sym_8035 J' X')
  rw [aux_sym_876 (aux_sym_9505 _ _) (w.aux_sym_8035 J X), aux_sym_876 (aux_sym_9505 _ _) (w.aux_sym_8035 J' X')] at hB
  have he : 0 ≤ sc.e := sc.aux_sym_1729.le
  have hs : 0 ≤ √sc.T := Real.sqrt_nonneg _
  have hd : (0 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := Nat.cast_nonneg _
  have aux_sym_8343 : 0 ≤ aux_sym_2300 ρ sc.T := Real.sqrt_nonneg _
  have h_step_47421 : aux_sym_2804 (w.aux_sym_8035 J X) * dist (aux_sym_9505 w.W (f ∘ w.algHomDef_175 1 X)) (aux_sym_9505 w.W (f ∘ w.algHomDef_175 1 X')) ≤
      aux_sym_2804 (w.aux_sym_8035 J X) * (2 * aux_sym_2300 ρ sc.T) := mul_le_mul_of_nonneg_left hF (aux_sym_6881 _)
  have h_step_21788 : aux_sym_2804 (aux_sym_9505 w.W (f ∘ w.algHomDef_175 1 X')) * dist (w.aux_sym_8035 J X) (w.aux_sym_8035 J' X') ≤
      √sc.T * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (20 * sc.e)) :=
    mul_le_mul h_step_52342 hdist dist_nonneg hs
  have hA' := (le_abs_self _).trans hA
  have hB' := (le_abs_self _).trans hB
  have h3 : 0 ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * sc.e * √sc.T := mul_nonneg (mul_nonneg hd he) hs
  have h4 : √sc.T * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (20 * sc.e)) =
      20 * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * sc.e * √sc.T) := by ring
  have h5 : 0 ≤ aux_sym_2300 ρ sc.T * aux_sym_2804 (w.aux_sym_8035 J' X') := mul_nonneg aux_sym_8343 (aux_sym_6881 _)
  rw [← alg_hom_card_eq_lem w]
  nlinarith

end aux_sym_9833.Field.AuxNs305
