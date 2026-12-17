module
public import Proofs.Measure.MeasurableMeasureIntegrableEq52
public import Proofs.ZMod.Zmod6
public import Proofs.Measure.MeasurableMeasureIntegrableLe79
public import Proofs.Measure.MeasureGaloisNumberField365
public import Proofs.Ideal.IdealRingHomDistEq
public import Proofs.Ideal.IdealRingHomNnrealEq
public import Proofs.Ideal.IdealRingHom2
public import Proofs.Measure.MeasureEventuallyFilterLe58
public import Proofs.Measure.MeasureIntegrableIntegralLe35
public import Proofs.Topology.TendstoNhdsFilter34
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Measure.MeasureMatrixDet34

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem matrix_eq_of_ring_hom_lem_3 {K : Type} [CommRing K] (ι : 𝓞 L →+* K) (v : ℕ) :
    aux_sym_9362 K !![1, ((v : ℕ) : ℤ); 0, 1] = (!![1, ((v : ℕ) : 𝓞 L); 0, 1] : Matrix (Fin 2) (Fin 2) (𝓞 L)).map ι := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [aux_sym_9362]

private theorem matrix_lem_115 (v : ℕ) :
    toF (𝔽 := L) (!![1, ((v : ℕ) : 𝓞 L); 0, 1] : Matrix (Fin 2) (Fin 2) (𝓞 L)) =
      aux_sym_9362 L !![1, ((v : ℕ) : ℤ); 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [aux_sym_9362, toF]

theorem integral_dist_le_of_measurable_lem (w : AuxNs1686 L) {β : L ≃ₐ[ℚ] L} {P : Nat.Primes} (hP : P ∈ w.aux_sym_5458) {k : ℕ} (hk : 3 ≤ k)
    (aux_sym_10693 : k ≤ (P : ℕ))
    {f : ℝ → ℝ≥0} (hfm : Measurable f) {l : ℝ} (hl : 1 ≤ l) (hfl : ∀ μ, (f μ : ℝ) ≤ l)
    (hfμ : ∀ μ, 0 ≤ μ → (f μ : ℝ) ≤ μ) (hsupp : ∀ μ, f μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l)) (h_step_26212 : 2 * l < P)
    (h_step_41736 : 4 * k * l * √(Real.log P) / P ≤ 1)
    {q₀ q' : ℕ} [NeZero q₀] [NeZero q'] {X : aux_sym_1797 → aux_sym_8728 w.D q₀} {Y : aux_sym_1797 → aux_sym_8728 w.D q'} (hX : Loc X) (hY : Loc Y)
    {τ f₀ : ℝ} (hf₀ : 0 ≤ f₀) {y : w.W.M.F}
    (hy : ∀ E : aux_sym_1797 → ZMod ((P : ℕ) ^ 1), w.AuxNs4512 P 1 τ E (w.algHomDef_175 β X) →
      dist (w.aux_sym_27 P y) (w.aux_sym_345.aux_sym_2265 P (fun μ => f μ / l.toNNReal) (aux_sym_1611 (P : ℕ) 0 ∘ E)) ≤ f₀)
    {z : w.W.M.F} (hz : dist z (l.toNNReal • y) ≤ 2)
    (g : Fin k → auxDef_4947) (hg : ∀ v : Fin k, aux_decl_574 (g v) X = w.auxDef_6287 β X fun o => -((v : ℕ) : 𝓞 L) * w.algHomDef_175 β Y o)
    (E : w.AuxNs4061 k) (h_step_4522 : ∀ v, E.z v = g v • z) (h_step_6029 : ∀ v, E.aux_sym_9587 v = !![1, ((v : ℕ) : 𝓞 L); 0, 1])
    {R : ℕ} (h_step_6700 : ∀ v, E.R v = R) {Q : ℕ} (hQ : 1 ≤ Q)
    (h_step_52168 : ∀ E' : aux_sym_10033.AuxStruct29 (w.A.res P).M k, E.AuxNs3959 (w.auxDef_7721 P hP) E' →
      dist (w.aux_sym_27 P ((E.h w.W.mass).aux_sym_347 (((Q : ℤ) : L), ((1 : ℤ) : L))))
          ((E'.h (w.A.res P).mass).aux_sym_347 (((Q : ℤ) : aux_sym_7243 P), ((1 : ℤ) : aux_sym_7243 P))) ≤ 1 ∧
      ∀ v : Fin k, dist (w.aux_sym_27 P ((E.h w.W.mass).aux_sym_347 (((-((v : ℕ) : ℤ) : ℤ) : L), ((1 : ℤ) : L))))
          ((E'.h (w.A.res P).mass).aux_sym_347 (((-((v : ℕ) : ℤ) : ℤ) : aux_sym_7243 P), ((1 : ℤ) : aux_sym_7243 P))) ≤ 1)
    {E₁ E₂ : aux_sym_1797 → ZMod ((P : ℕ) ^ 1)} (hE : AuxNs2909 (aux_sym_352 E₁ E₂))
    (h_step_24901 : ∀ v : ℕ, v < k → w.AuxNs4512 P 1 τ (fun o => E₁ o - ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₂ o)
      (w.algHomDef_175 β (w.auxDef_6287 β X fun o => -(v : 𝓞 L) * w.algHomDef_175 β Y o))) :
    dist (w.aux_sym_27 P ((((k : ℝ≥0) * l.toNNReal)⁻¹ • E.aux_sym_347 (((Q : ℤ) : L), ((1 : ℤ) : L))).aux_sym_2728))
        (w.aux_sym_345.aux_sym_2265 P (fun μ => nnreal_aux_2 k f μ / l.toNNReal) (aux_sym_1611 (P : ℕ) 0 ∘ E₁) ⊞₂
          w.aux_sym_345.aux_sym_2265 P (fun μ => (f μ - nnreal_aux_2 k f μ) / l.toNNReal) (aux_sym_1611 (P : ℕ) 0 ∘ E₂)) ≤ f₀ + 4 / l ∧
      ∑ v, aux_sym_6129 (E.z v) (E.aux_sym_228.aux_sym_347 (((-((v : ℕ) : ℤ) : ℤ) : L), ((1 : ℤ) : L))) -
          aux_sym_2804 (E.aux_sym_347 (((Q : ℤ) : L), ((1 : ℤ) : L))) ^ 2 ≤
        k * (2 * (∫ μ, (nnreal_aux_2 k f μ : ℝ)) - ∫ μ, (f μ : ℝ)) +
          20 * (k : ℝ) ^ 2 * (l * f₀ + 4) * (l + l * f₀ + 4) := by
  classical
  have h_step_43051 : ∀ x : w.W.M.F, w.aux_sym_27 P x = (w.res (w.auxDef_7721 P hP)).auxDef_6224 x := fun x => by
    simp only [AuxNs1686.aux_sym_27, dif_pos hP]; rfl

  have h_step_18024 : ∀ (t : ℝ≥0) (x : w.W.M.F), w.aux_sym_27 P (t • x) = t • w.aux_sym_27 P x := fun t x => by
    rw [h_step_43051, h_step_43051]; exact (w.res (w.auxDef_7721 P hP)).eq_of_nnreal_lem_449 t x
  have h_step_9524 : ∀ x : w.W.M.F, w.aux_sym_27 P x.aux_sym_2728 = (w.aux_sym_27 P x).aux_sym_2728 := fun x => by
    rw [h_step_43051, h_step_43051]; exact (w.res (w.auxDef_7721 P hP)).aux_eq_lem_12875 x
  have h_step_34707 : ∀ x x' : w.W.M.F, dist (w.aux_sym_27 P x) (w.aux_sym_27 P x') ≤ dist x x' := fun x x' => by
    rw [h_step_43051, h_step_43051]; exact (w.res (w.auxDef_7721 P hP)).dist_le_lem_162 x x'
  have h_step_24958 : ∀ x x' : w.W.M.F, aux_sym_6129 x x' ≤ aux_sym_6129 (w.aux_sym_27 P x) (w.aux_sym_27 P x') := fun x x' => by
    rw [h_step_43051, h_step_43051]; exact (w.res (w.auxDef_7721 P hP)).aux_le_lem_2150 x x'
  have h_step_32881 : ∀ x : w.W.M.F, aux_sym_2804 (w.aux_sym_27 P x) = aux_sym_2804 x := fun x => by
    rw [h_step_43051]; exact ((w.res (w.auxDef_7721 P hP)).aux_eq_lem_3563 x).2
  set c := w.aux_sym_345.core P
  set D := w.aux_sym_345.digits P
  set F : ℝ → ℝ≥0 := aux_sym_23 P f with h_step_29193
  have h_step_41930 : aux_sym_4249.AuxNs4096.aux_decl_165 (P : ℕ) = Set.Ioo 1 ((P : ℕ) : ℝ) := w.aux_sym_545.1 P
  have h_step_17229 : (0 : ℝ) < l := by linarith
  have h_step_40189 : ((l.toNNReal : ℝ≥0) : ℝ) = l := Real.coe_toNNReal _ h_step_17229.le
  have h_step_25088 : ∀ μ, F μ ≤ f μ := fun μ => Set.indicator_le_self _ _ μ
  have h_step_6425 : Measurable F := measurable_lem_153 h_step_41930 hfm
  have h_step_53365 : ∀ μ, (F μ : ℝ) ≤ l := fun μ => le_trans (by exact_mod_cast h_step_25088 μ) (hfl μ)
  have h_step_27381 : ∀ μ, 0 ≤ μ → (F μ : ℝ) ≤ μ := fun μ h => le_trans (by exact_mod_cast h_step_25088 μ) (hfμ μ h)
  have hFs : ∀ μ, F μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l) := fun μ h =>
    hsupp μ fun h0 => h (le_antisymm (h0 ▸ h_step_25088 μ) bot_le)
  have h_step_9688 : ∀ μ, F μ ≤ l.toNNReal := fun μ => by
    rw [← NNReal.coe_le_coe, h_step_40189]; exact h_step_53365 μ
  have h_step_10666 : aux_sym_5666 (P : ℕ) F := of_measurable_nnreal_lem_29 h_step_6425 h_step_9688
  have h_step_54643 : aux_sym_5666 (P : ℕ) (nnreal_aux_2 k F) :=
    of_measurable_nnreal_lem_29 (measurable_of_nnreal_lem_10 k h_step_6425) fun μ => le_trans (aux_sym_9584 k F μ) (h_step_9688 μ)
  have h_step_29253 : aux_sym_5666 (P : ℕ) (F - nnreal_aux_2 k F) :=
    of_measurable_nnreal_lem_29 (h_step_6425.sub (measurable_of_nnreal_lem_10 k h_step_6425)) fun μ => le_trans tsub_le_self (h_step_9688 μ)
  set e₁ : aux_sym_1797 → ZMod (P : ℕ) := fun ω => aux_sym_1611 (P : ℕ) 0 (E₁ ω) - (Q : ZMod (P : ℕ)) * aux_sym_1611 (P : ℕ) 0 (E₂ ω)
  set e₂ : aux_sym_1797 → ZMod (P : ℕ) := aux_sym_1611 (P : ℕ) 0 ∘ E₂
  have hd : AuxNs2909 (aux_sym_352 (aux_sym_1611 (P : ℕ) 0 ∘ E₁) e₂) := aux_lem_1379 hE
  have he : AuxNs2909 (aux_sym_352 e₁ e₂) := aux_lem_15142 hd _
  have hint' : ∀ v, aux_sym_10033.AuxNs2652 (w.aux_sym_27 P (E.z v)) R := fun v => by
    rw [h_step_43051]; exact (w.res (w.auxDef_7721 P hP)).aux_lem_19919 (h_step_6700 v ▸ E.int v)
  set E' : aux_sym_10033.AuxStruct29 (w.A.res P).M k :=
    AuxNs284.auxDef_7061 (AuxNs284.aux_injective_lem_112 (aux_sym_7243 P) (P : ℕ) aux_sym_10693) (fun v => w.aux_sym_27 P (E.z v)) R hint'
  have h_step_23599 : E.AuxNs3959 (w.auxDef_7721 P hP) E' := by
    refine ⟨fun v => ?_, fun v => h_step_43051 _, funext fun v => (h_step_6700 v).symm⟩
    show aux_sym_9362 (aux_sym_7243 P) !![1, ((v : ℕ) : ℤ); 0, 1] = (E.aux_sym_9587 v).map (w.auxDef_7721 P hP).1.ι
    rw [h_step_6029 v]
    exact matrix_eq_of_ring_hom_lem_3 _ v
  have h_step_32489 : ∀ v, E'.g v = aux_sym_9362 _ !![1, ((v : ℕ) : ℤ); 0, 1] := fun v => rfl
  obtain ⟨h_step_16691, h_step_13826⟩ := h_step_52168 E' h_step_23599
  have hloc : ∀ v : ℕ, Loc (w.algHomDef_175 β (w.auxDef_6287 β X fun o => -(v : 𝓞 L) * w.algHomDef_175 β Y o)) := fun v =>
    (hX.aux_sym_352 hY).comp (fun x : aux_sym_8728 w.D q₀ × aux_sym_8728 w.D q' =>
      aux_sym_1850 (w.aux_decl_33 β) (auxDef_3892 (w.aux_decl_33 β) x.1 (-(v : 𝓞 L) * aux_sym_1850 (w.aux_decl_33 β) x.2)))
  have aux_sym_6080 : ∀ v : Fin k, dist (E'.z v) (c.aux_decl_62 (D.aux_sym_2265 F fun ω => e₁ ω - ((v : ℕ) : ZMod (P : ℕ)) * e₂ ω)) ≤
      l * f₀ + 2 := by
    intro v
    set aux_sym_774 : aux_sym_1797 → ZMod ((P : ℕ) ^ 1) := fun o => E₁ o - ((Q + (v : ℕ) : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₂ o
    have h_step_49496 := h_step_24901 v v.2
    have h_step_25121 : (fun ω => e₁ ω - ((v : ℕ) : ZMod (P : ℕ)) * e₂ ω) = aux_sym_1611 (P : ℕ) 0 ∘ aux_sym_774 := by
      funext ω
      simp only [e₁, e₂, aux_sym_774, Function.comp, zmod_eq_lem_102]
      push_cast
      ring
    have h_step_54005 : AuxNs2909 (aux_sym_1611 (P : ℕ) 0 ∘ aux_sym_774) := aux_sym_1928 h_step_49496.1
    have h_step_44598 : w.AuxNs4512 P 1 τ (aux_decl_574 (g v)⁻¹ aux_sym_774) (w.algHomDef_175 β X) := by
      have h1 := h_step_49496.aux_decl_574 (hloc v) (g v)⁻¹
      have h2 : aux_decl_574 (g v)⁻¹ (w.algHomDef_175 β (w.auxDef_6287 β X fun o => -((v : ℕ) : 𝓞 L) * w.algHomDef_175 β Y o)) = w.algHomDef_175 β X := by
        rw [← hg v]
        funext ω
        simp only [aux_decl_574, AuxNs1686.algHomDef_175, Function.comp_apply, InvMemClass.coe_inv, Equiv.Perm.inv_def,
          Equiv.symm_symm, Equiv.symm_apply_apply]
      rwa [h2] at h1
    have h_step_44527 : w.aux_sym_345.aux_sym_2265 P f (aux_sym_1611 (P : ℕ) 0 ∘ aux_decl_574 (g v)⁻¹ aux_sym_774) =
        l.toNNReal • w.aux_sym_345.aux_sym_2265 P (fun μ => f μ / l.toNNReal) (aux_sym_1611 (P : ℕ) 0 ∘ aux_decl_574 (g v)⁻¹ aux_sym_774) := by
      have hU : AuxNs2909 (aux_sym_1611 (P : ℕ) 0 ∘ aux_decl_574 (g v)⁻¹ aux_sym_774) := aux_sym_1928 h_step_44598.1
      unfold aux_sym_9833.AuxNs1686.aux_sym_2265
      rw [eq_of_nnreal_lem_259, D.smul h_step_10666 hU, c.eq_of_nnreal_lem_250, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
    rw [h_step_25121]
    show dist (w.aux_sym_27 P (E.z v)) (w.aux_sym_345.aux_sym_2265 P f (aux_sym_1611 (P : ℕ) 0 ∘ aux_sym_774)) ≤ l * f₀ + 2
    rw [h_step_4522 v]
    rw [w.dist_eq_of_zmod_nnreal_lem_2 P hP (g v) z h_step_10666 h_step_54005]
    calc dist (w.aux_sym_27 P z) (w.aux_sym_345.aux_sym_2265 P f (aux_sym_1611 (P : ℕ) 0 ∘ aux_decl_574 (g v)⁻¹ aux_sym_774))
        ≤ dist (w.aux_sym_27 P z) (w.aux_sym_27 P (l.toNNReal • y)) +
            dist (w.aux_sym_27 P (l.toNNReal • y)) (w.aux_sym_345.aux_sym_2265 P f (aux_sym_1611 (P : ℕ) 0 ∘ aux_decl_574 (g v)⁻¹ aux_sym_774)) :=
          dist_triangle _ _ _
      _ ≤ 2 + l * f₀ := by
          gcongr
          · exact le_trans (h_step_34707 z _) hz
          · rw [h_step_18024, h_step_44527]
            refine (le_of_eq (aux_sym_10020.dist_eq_of_nnreal_lem ..)).trans ?_
            rw [h_step_40189]
            exact mul_le_mul_of_nonneg_left (hy _ h_step_44598) h_step_17229.le
      _ = l * f₀ + 2 := by ring
  have hδ : 0 ≤ l * f₀ + 2 := by positivity
  have hf2 := integral_le_of_measurable_nnreal_lem_2 h_step_41930 hfm hl hfl hfμ hsupp
  set h : ℤ → (w.A.res P).M.F := fun s => w.aux_sym_27 P ((E.h w.W.mass).aux_sym_347 (((s : ℤ) : L), ((1 : ℤ) : L)))
    with h_step_41166
  have hQ' : dist (h Q) ((E'.h (w.A.res P).mass).aux_sym_347 (((Q : ℤ) : aux_sym_7243 P), 1)) ≤ 1 := by
    simpa [h] using h_step_16691
  have hv' : ∀ v : Fin k, dist (h (-((v : ℕ) : ℤ)))
      ((E'.h (w.A.res P).mass).aux_sym_347 (((-((v : ℕ) : ℤ) : ℤ) : aux_sym_7243 P), 1)) ≤ 1 := fun v => by
    simpa [h] using h_step_13826 v
  obtain ⟨hA, hB⟩ := integral_zmod_le_of_prime_lem c D hk aux_sym_10693 h_step_10666 hl hδ h_step_53365 h_step_27381 hFs hf2 h_step_41736 he (fun v => E'.z v) E' rfl
    h_step_32489 aux_sym_6080 (Q : ℤ) h hQ' hv'
  have hoff : E.aux_sym_10349 (((Q : ℤ) : L), ((1 : ℤ) : L)) := by
    refine AuxNs284.aux_lem_4366 E.toAuxStruct29 (fun v => ?_) (Q := (Q : ℤ)) (fun v => ?_)
    · rw [E.cast v, h_step_6029 v]
      exact matrix_lem_115 v
    · have : (0 : ℤ) < (Q : ℤ) + ((v : ℕ) : ℤ) := by omega
      exact_mod_cast this.ne'
  have h_step_6801 : w.aux_sym_27 P (E.aux_sym_347 (((Q : ℤ) : L), ((1 : ℤ) : L))) = h Q := by
    simp only [h]
    rw [show (E.h w.W.mass) = E.aux_sym_228 from rfl, aux_sym_10033.AuxStruct29.aux_eq_lem_13012 _ hoff]
  have aux_sym_8118 : AuxNs2909 E₁ := aux_sym_9113 hE
  have aux_sym_3777 : AuxNs2909 E₂ := aux_sym_10511 hE
  refine ⟨?_, ?_⟩
  · have h_step_56023 : (Q : ℤ) ∈ insert (Q : ℤ) ((Finset.univ : Finset (Fin k)).image fun v : Fin k => -((v : ℕ) : ℤ)) :=
      Finset.mem_insert_self _ _
    have hA1 := hA (Q : ℤ) h_step_56023
    have h_step_24235 : (fun ω => e₁ ω + (((Q : ℤ) : ℤ) : ZMod (P : ℕ)) * e₂ ω) = aux_sym_1611 (P : ℕ) 0 ∘ E₁ := by
      funext ω
      simp only [e₁, e₂, Function.comp, Int.cast_natCast]
      ring
    rw [h_step_24235] at hA1
    set T' := c.aux_decl_62 (D.aux_sym_2265 (nnreal_aux_2 k F) (aux_sym_1611 (P : ℕ) 0 ∘ E₁) ⊞₂ D.aux_sym_2265 (F - nnreal_aux_2 k F) e₂) with h_step_24242
    have hc1 : aux_sym_23 (P : ℕ) (nnreal_aux_2 k f) = nnreal_aux_2 k F := by
      simp only [F, aux_sym_23, indicator_eq_of_nnreal_lem_2]
    have aux_sym_514 : aux_sym_23 (P : ℕ) (fun μ => f μ - nnreal_aux_2 k f μ) = F - nnreal_aux_2 k F := by
      funext μ
      simp only [F, aux_sym_23, indicator_eq_of_nnreal_lem_2, Pi.sub_apply]
      by_cases hμ : μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 (P : ℕ)
      · simp [Set.indicator_of_mem hμ]
      · simp [Set.indicator_of_notMem hμ]
    have hT : w.aux_sym_345.aux_sym_2265 P (fun μ => nnreal_aux_2 k f μ / l.toNNReal) (aux_sym_1611 (P : ℕ) 0 ∘ E₁) ⊞₂
        w.aux_sym_345.aux_sym_2265 P (fun μ => (f μ - nnreal_aux_2 k f μ) / l.toNNReal) (aux_sym_1611 (P : ℕ) 0 ∘ E₂) = l.toNNReal⁻¹ • T' := by
      unfold aux_sym_9833.AuxNs1686.aux_sym_2265
      rw [eq_of_nnreal_lem_259, eq_of_nnreal_lem_259, hc1, aux_sym_514, D.smul h_step_54643 (aux_sym_1928 aux_sym_8118), D.smul h_step_29253 (aux_sym_1928 aux_sym_3777), c.eq_of_nnreal_lem_250,
        c.eq_of_nnreal_lem_250, h_step_24242, c.aux_eq_lem_1073, aux_sym_10020.aux_sym_7451]
    have : c.W'.IsDense := c.dense
    have h_step_47938 : T'.aux_sym_181 = 0 := by
      rw [h_step_24242, (c.aux_eq_lem_13823 _).2]
      exact AuxNs3846.aux_sym_181 (aux_sym_4249.AuxNs4096.AuxNs148.aux_lem_26905 (D.aux_sym_2841 h_step_54643) (D.aux_sym_2841 h_step_29253) hd)
    have h_step_55324 : (l.toNNReal⁻¹ • T').aux_sym_181 = 0 := by
      rw [aux_sym_6440.aux_sym_1080, h_step_47938, mul_zero]
    have h_step_42243 : aux_sym_4249.aux_sym_127 ((w.A.res P).M.Sub Unit) = 1 := by
      rw [aux_sym_3844.aux_sym_10508]
      exact (w.A.res P).mass
    erw [hT]
    rw [h_step_9524, h_step_18024, h_step_6801]
    have aux_sym_6142 : (k : ℝ≥0) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have h_step_51346 : l.toNNReal ≠ 0 := by simp; linarith
    have aux_sym_4595 : l.toNNReal⁻¹ • T' = ((k : ℝ≥0) * l.toNNReal)⁻¹ • ((k : ℝ≥0) • T') := by
      rw [smul_smul]
      congr 1
      field_simp
    calc dist ((((k : ℝ≥0) * l.toNNReal)⁻¹ • h Q).aux_sym_2728) (l.toNNReal⁻¹ • T')
        ≤ dist (((k : ℝ≥0) * l.toNNReal)⁻¹ • h Q) (l.toNNReal⁻¹ • T') := (dist_le_lem_184 h_step_42243 _ h_step_55324).1
      _ = ((((k : ℝ≥0) * l.toNNReal)⁻¹ : ℝ≥0) : ℝ) * dist (h Q) ((k : ℝ≥0) • T') := by
          rw [aux_sym_4595]; erw [aux_sym_10020.dist_eq_of_nnreal_lem]
      _ ≤ ((((k : ℝ≥0) * l.toNNReal)⁻¹ : ℝ≥0) : ℝ) * (k * (l * f₀ + 2) + 2) := by
          gcongr
          exact hA1
      _ ≤ f₀ + 4 / l := by
          have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
          rw [NNReal.coe_inv, NNReal.coe_mul, h_step_40189, NNReal.coe_natCast]
          rw [inv_mul_le_iff₀ (by positivity)]
          have : k * l * (f₀ + 4 / l) = k * l * f₀ + 4 * k := by field_simp
          rw [this]
          nlinarith
  · have hint := integral_of_measurable_nnreal_lem h_step_41930 k hfm hfl hsupp h_step_26212
    have hB' := hB
    rw [hint] at hB'
    have hsum : ∑ v, aux_sym_6129 (E.z v) (E.aux_sym_228.aux_sym_347 (((-((v : ℕ) : ℤ) : ℤ) : L), ((1 : ℤ) : L))) ≤
        ∑ v : Fin k, aux_sym_6129 (E'.z v) (h (-((v : ℕ) : ℤ))) :=
      Finset.sum_le_sum fun v _ => by
        show _ ≤ aux_sym_6129 (w.aux_sym_27 P (E.z v)) (w.aux_sym_27 P ((E.h w.W.mass).aux_sym_347 _))
        exact h_step_24958 _ _
    have h_step_14260 : aux_sym_2804 (E.aux_sym_347 (((Q : ℤ) : L), ((1 : ℤ) : L))) = aux_sym_2804 (h Q) := by
      rw [← h_step_6801, h_step_32881]
    have h_step_35653 : 20 * (k : ℝ) ^ 2 * (l * f₀ + 2 + 2) * (l + (l * f₀ + 2) + 2) =
        20 * (k : ℝ) ^ 2 * (l * f₀ + 4) * (l + l * f₀ + 4) := by ring
    have aux_sym_4104 : ∑ v : Fin k, aux_sym_6129 (E'.z v) (h (-((v : ℕ) : ℤ))) - aux_sym_2804 (h Q) ^ 2 ≤
        k * (2 * (∫ μ, (nnreal_aux_2 k f μ : ℝ)) - ∫ μ, (f μ : ℝ)) +
          20 * (k : ℝ) ^ 2 * (l * f₀ + 2 + 2) * (l + (l * f₀ + 2) + 2) := hB'
    rw [h_step_14260]
    linarith

end aux_sym_9833.Field.AuxNs305
