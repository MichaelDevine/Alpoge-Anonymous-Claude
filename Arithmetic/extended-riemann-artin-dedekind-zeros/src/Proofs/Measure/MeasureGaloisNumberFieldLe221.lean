module

public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.Measure.MeasureGaloisNumberField186

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.MeasureGaloisNs7
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field aux_sym_10207.AuxNs3964

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem zmod_dist_le_lem_43 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (b : ι → aux_sym_4209 L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)) (D : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ r))
      (H : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (E.auxDef_6353 r)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.AuxNs2627 m (b i) (q i)) → (∀ i, E.AuxNs421 m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) →
      AuxNs2909 (fun ω => ((fun i : ι => X i ω), (fun i : ι => D i ω), (fun i : ι => H i ω))) →
      dist (E.finsetDef_88 b q X ⊞₂ aux_sym_9505 E.w.W (fun ω (i : ι) => D i ω))
        (E.finsetDef_88 b q (fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ⊞₂
          aux_sym_9505 E.w.W (fun ω (i : ι) => D i ω)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  refine ⟨κ + k + 6, ?_⟩
  intro E hE ι _ _ m r b q _ X D H hι hr h_step_20527 h_step_52402 h_step_48655 hU
  obtain ⟨hcR, hZc, -⟩ := hE
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.aux_sym_5686
  have aux_sym_4786 : 0 < E.sc.T := by linarith
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ aux_sym_1266 (by omega)) hZc
  have hc : 1 ≤ E.aux_sym_2847 := by omega
  have hXD : AuxNs2909 (aux_sym_352 (fun o (i : ι) => X i o) (fun o (i : ι) => D i o)) := by
    have h2 := aux_sym_1069.aux_lem_17925 hU (Equiv.prodAssoc _ _ _).symm
    exact aux_sym_1069.aux_sym_9113 (E' := fun o (i : ι) => H i o) h2
  have h_step_4760 : ∀ i, AuxNs2909 (aux_sym_352 (X i) (D i)) := fun i => by
    have hb := aux_lem_30302 ((Pi.evalAddMonoidHom (fun i => aux_sym_8728 E.w.D (q i)) i).prodMap
      (Pi.evalAddMonoidHom (fun _ : ι => aux_sym_8728 E.w.D (E.P ^ r)) i))
      (fun p => ⟨(Pi.single i p.1, Pi.single i p.2), by simp⟩)
    exact aux_sym_4249.aux_sym_1256.AuxNs2909.comp hXD hb
  have hX' : ∀ i, AuxNs2909 (fun ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) := fun i =>
    MeasureGaloisNs168.aux_lem_4598 (h_step_4760 i)
  have hH : aux_sym_4249.aux_sym_1256.H (fun o (i : ι) => D i o) ≤ E.sc.T ^ 2 := by
    rw [AuxNs2909.H (aux_sym_1069.aux_sym_10511 hXD)]
    have hcard : (Fintype.card (ι → aux_sym_8728 E.w.D (E.P ^ r)) : ℝ) =
        (((E.P : ℝ) ^ r) ^ Fintype.card E.w.D) ^ Fintype.card ι := by
      simp [ZMod.card, aux_sym_9833.Field.aux_sym_8728]
    rw [hcard, Real.log_pow, Real.log_pow, Real.log_pow]
    have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by
      have : 1 ≤ E.P := le_trans (by norm_num) E.aux_sym_10850
      exact_mod_cast this
    have h_step_660 : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg hP1
    have h_step_23090 : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ E.Z := by
      have h_step_38512 : (E.P : ℝ) ^ Fintype.card E.w.D ≤ E.Z := by simpa [AuxNs3964.P] using E.pow_le
      have h2 : Real.log ((E.P : ℝ) ^ Fintype.card E.w.D) ≤ Real.log E.Z :=
        Real.log_le_log (by positivity) h_step_38512
      rw [Real.log_pow] at h2
      exact h2.trans (Real.log_le_self (by linarith))
    calc (Fintype.card ι : ℝ) * ((Fintype.card E.w.D : ℝ) * ((r : ℝ) * Real.log (E.P : ℝ)))
        = (Fintype.card ι : ℝ) * r * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by ring
      _ ≤ E.Z ^ κ * E.Z ^ 3 * E.Z := by
          have h0 : 0 ≤ (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) := by positivity
          have h1 : (Fintype.card ι : ℝ) * r ≤ E.Z ^ κ * E.Z ^ 3 :=
            mul_le_mul hι hr (by positivity) (by positivity)
          exact mul_le_mul h1 h_step_23090 h0 (by positivity)
      _ = E.Z ^ (κ + 4) := by ring
      _ ≤ E.Z ^ (κ + k + 6) := pow_le_pow_right₀ aux_sym_1266 (by omega)
      _ ≤ E.sc.T := hZc
      _ ≤ E.sc.T ^ 2 := le_self_pow₀ aux_sym_9572 (by norm_num)
  have h_step_3873 : ∀ i, aux_sym_297 (fun o => E.w.algHomDef_175 1 (fun ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) o ≠
      (1 : 𝓞 L) * E.w.algHomDef_175 1 (X i) o + (fun (i : ι) (z : ι → aux_sym_8728 E.w.D (E.P ^ r)) =>
        -(aux_sym_9833.Field.aux_sym_1850 (E.w.aux_decl_33 1) (z i))) i ((fun o (i : ι) => D i o) o)) ≤ E.sc.τ / 8 := by
    intro i
    have hind : aux_sym_4249.aux_sym_1256.Indep (X i) (fun ω => -(aux_sym_9833.Field.aux_sym_1850 (E.w.aux_decl_33 1) (D i ω))) :=
      (aux_sym_3104.1 (h_step_4760 i)).2.2.mono (fun ω ω' h => h) (fun ω ω' h => by rw [h])
    have hB : ∀ ω j, |(((E.w.aux_decl_33 1).repr (-(aux_sym_9833.Field.aux_sym_1850 (E.w.aux_decl_33 1) (D i ω))) j : ℤ) : ℝ)| ≤
        ((E.P ^ r : ℕ) : ℝ) := by
      intro ω j
      rw [map_neg, Finsupp.neg_apply, MeasureGaloisNs168.aux_eq_lem_7930]
      have := (D i ω j).val_lt
      push_cast
      rw [abs_neg, abs_of_nonneg (by positivity)]
      exact_mod_cast this.le
    have hp := aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs6814.card_le_lem_85 (E.w.aux_decl_33 1)
      (aux_sym_1069.aux_sym_9113 (h_step_4760 i)) hind hB
    refine le_trans (le_of_eq ?_) (hp.trans (MeasureGaloisNs168.aux_le_lem_5933 E (h_step_52402 i) hc hZT))
    congr 1
    funext ω
    simp only [aux_sym_9833.Field.AuxNs305.AuxNs1686.algHomDef_175, one_mul, MeasureGaloisNs168.zmod_eq_lem_225 (E.w.aux_decl_33 1), ← sub_eq_add_neg]
  have hν : (Fintype.card ι : ℝ) ≤ E.sc.T :=
    le_trans hι (le_trans (pow_le_pow_right₀ aux_sym_1266 (by omega : κ ≤ κ + k + 6)) hZc)
  have key := aux_sym_10207.AuxNs205.dist_finset_le_of_card_lem_3 E.ℛ hν hc
    (fun i => ⟨(h_step_20527 i).1, (h_step_20527 i).2.1, E.g, E.aux_sym_7415, E.fld_2971, (h_step_20527 i).2.2.2.1⟩)
    (fun i => (h_step_20527 i).2.2.2.2) (fun i => (h_step_20527 i).2.2.2.2) (X := X)
    (X' := fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) hXD hX' hH (fun _ => 1)
    (fun _ => Or.inl rfl) (fun i z => -(aux_sym_9833.Field.aux_sym_1850 (E.w.aux_decl_33 1) (z i))) h_step_3873
  unfold AuxNs3964.finsetDef_88
  rw [dist_comm]
  refine key.trans ?_
  obtain ⟨⟨⟨he, -⟩, -⟩, -⟩ := E.aux_sym_7415
  have h_step_1054 : 0 ≤ E.Z := by linarith
  have h_step_35489 : E.Z ^ k * E.sc.T ^ 2 ≤ E.sc.T ^ E.aux_sym_2847 := by
    calc E.Z ^ k * E.sc.T ^ 2 ≤ E.sc.T ^ k * E.sc.T ^ 2 := by gcongr
      _ = E.sc.T ^ (k + 2) := by ring
      _ ≤ E.sc.T ^ E.aux_sym_2847 := pow_le_pow_right₀ aux_sym_9572 (by omega)
  have h_step_45489 : 0 < E.Z ^ k := by positivity
  calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.aux_sym_2847)⁻¹ * E.sc.T ^ 2 := by gcongr
    _ ≤ (E.Z ^ k * E.sc.T ^ 2)⁻¹ * E.sc.T ^ 2 := by gcongr
    _ = (E.Z ^ k)⁻¹ := by field_simp

end aux_sym_10207.AuxNs3964.MeasureGaloisNs7

end
