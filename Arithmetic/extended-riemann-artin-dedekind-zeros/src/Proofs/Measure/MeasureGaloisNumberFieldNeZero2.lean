module

public import Proofs.Measure.MeasureGaloisNumberField185
public import Proofs.Measure.MeasurableMeasureGalois2
public import Proofs.Measure.MeasureGaloisNumberFieldLe172
public import Proofs.Measure.MeasureGaloisNumberFieldMem2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs4432
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem alg_hom_ne_zero_lem_13 (hH : AuxNs305.expNnrealDef_4 L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → AuxNs2220 L) (n m F : ℕ) (Λ : ℝ) (q : ℕ) [NeZero q]
      (X : aux_sym_1797 → aux_sym_8728 E.w.D q) (a : ι) (τ : L ≃ₐ[ℚ] L) (i : ℕ), E.AlgHomStruct2 f n m F Λ → f a τ i ≠ 0 →
      aux_sym_7570 E.w E.sc m q → E.auxDef_6628 m (2 * F) q → AuxNs2909 X →
      aux_sym_6129 (E.S.aux_sym_27 (E.ℛ.aux_sym_3555 (E.aux_sym_8338 (E.algHomDef_224 (E.algHomDef_215 (sumDef_185 f) (E.auxDef_12773 (τ, i))) F
               (E.auxDef_12773 (τ, i)))) q X))
        (E.S.aux_sym_27 (E.ℛ.aux_sym_3555 (E.aux_sym_8338 (algHomDef_159 E (E.algHomDef_215 (sumDef_185 f)) F (E.auxDef_12773 (τ, i)))) q X)) ≤
        (E.Z ^ k)⁻¹ := by
  classical
  intro k
  obtain ⟨c₁, h₁⟩ := aux_sym_10207.AuxNs3964.matrix_card_le_lem_15 hH 0 k
  refine ⟨c₁, fun E hE ι _ _ f n m F Λ q _ X a τ i hI aux_sym_8343 h_step_12497 h_step_52402 hX => ?_⟩
  obtain ⟨-, h_step_41594, h_step_41516, -, -, h_step_21772, h_step_117, h_step_31238, hdR, hap, h_step_25190, h_step_3264, h_step_43313⟩ := le_of_alg_hom_lem_58 E hI aux_sym_8343 h_step_12497
  have hS : E.AuxNs421 m F q := E.aux_lem_6145 h_step_52402
  have hm1 : 1 ≤ m := hI.aux_sym_1418.trans hI.n_le_m
  have aux_sym_5952 : E.auxDef_4480 (fun _ : Option Empty => X) := by
    unfold AuxNs3964.auxDef_4480
    exact aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_17925 hX (Equiv.funUnique (Option Empty) _).symm
  have hpr : ∀ j : Option Empty, aux_sym_297 (fun ω => E.aux_sym_81 F ((fun _ : Option Empty => X) j) ω ≠
      E.matrixSumDef_18 1 F (fun _ : Option Empty => X) j ω) ≤ E.sc.τ / 16 := by
    intro j
    have e : ∀ ω, E.matrixSumDef_18 1 F (fun _ : Option Empty => X) j ω = E.aux_sym_81 F X ω := by
      intro ω
      have hj : j = default := Subsingleton.elim j default
      subst hj
      simp only [AuxNs3964.matrixSumDef_18]
      rw [Fintype.sum_unique, Matrix.one_apply_eq, one_smul]
    simp only [e, ne_eq, not_true_eq_false]
    have h0 : aux_sym_297 (fun _ : aux_sym_1797 => False) = 0 := by simp [aux_sym_297]
    rw [h0]
    have := E.sc.aux_sym_3445
    positivity
  have h := h₁ E hE (μ := Empty) m F (aux_sym_7240 (E.auxDef_12773 (τ, i)).1 (E.auxDef_12773 (τ, i)).2 F)
    (aux_sym_6842 E F (E.auxDef_12773 (τ, i)))
    (fun _ => E.aux_sym_8338 (E.algHomDef_224 (E.algHomDef_215 (sumDef_185 f) (E.auxDef_12773 (τ, i))) F (E.auxDef_12773 (τ, i))))
    (fun _ => E.aux_sym_8338 (algHomDef_159 E (E.algHomDef_215 (sumDef_185 f)) F (E.auxDef_12773 (τ, i)))) 1 (fun _ => q) (fun _ => q)
    (fun _ => X) (fun _ => X) (Or.inl rfl) (by simp) hm1 hI.fld_90 hI.aux_sym_2600 h_step_31238 hdR hap h_step_25190 h_step_3264 h_step_43313
    (fun _ => h_step_41594) (fun _ => h_step_41516) (fun _ => h_step_21772) (fun _ => h_step_117) (fun _ => hS) (fun _ => hS) aux_sym_5952 aux_sym_5952 hpr
  simpa [AuxNs3964.finsetDef_88, Finset.univ_unique, aux_eq_lem_1467] using h

end aux_sym_10207.AuxNs3964.AuxNs4432

end
