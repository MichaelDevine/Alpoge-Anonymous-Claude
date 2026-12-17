module
public import Proofs.Measure.MeasureGaloisNumberField221
public import Proofs.Measure.MeasureGaloisNumberField3
public import Proofs.Measure.MeasurableMeasureGalois3
public import Proofs.Measure.MeasurableMeasureIntegrableEq32
public import Proofs.Galois.GaloisNumberFieldNnrealEq3

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs3204
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_3668 (hH : AuxNs305.expNnrealDef_4 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ F : E.AuxNs6642, (F.M : ℝ) ≤ E.Z ^ κ → ∀ j : Fin F.M,
      E.S.b F.aux_sym_4298 (E.auxDef_4623 (E.ℛ.aux_sym_3555 F.aux_decl_54 F.q F.X)) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.aux_sym_3555 F.y F.q (aux_sym_9758 F j)) (E.auxDef_4623 (E.ℛ.aux_sym_3555 F.aux_decl_54 F.q (aux_sym_9758 F j))) := by
  intro κ k
  refine ⟨0, ?_⟩
  intro E _ F _ j
  obtain ⟨g, hg⟩ := aux_sym_4249.aux_sym_1256.AuxNs2909.conj F.aux_sym_4795 (aux_lem_10837 F j)
  have h_step_40088 : aux_decl_574 g F.X = aux_sym_9758 F j := congrArg (fun Z : aux_sym_1797 → _ => fun ω => (Z ω).1) hg
  have hX : AuxNs2909 F.X := aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_sym_9113 (E' := fun ω k => F.aux_sym_2741 k ω) F.aux_sym_4795
  have hy : AuxNs5212 E.w E.sc E.aux_sym_2847 E.B F.m F.y :=
    ⟨F.fld_1701, F.m_le_n, E.g, E.aux_sym_7415, E.fld_2971, AuxNs3630.aux_sym_7704 (E := E) fun τ j' => by
      unfold aux_sym_7240
      split_ifs
      exacts [F.aux_sym_1246.trans F.r_le, Nat.zero_le _]⟩
  have hz : AuxNs5212 E.w E.sc E.aux_sym_2847 E.B F.m F.aux_decl_54 :=
    ⟨F.fld_1701, F.m_le_n, E.g, E.aux_sym_7415, E.fld_2971,
      AuxNs5495.MeasurableMeasureNs74.aux_lem_32151 E
        (fun τ j' k' => AuxNs5495.MeasurableMeasureNs74.le_of_alg_hom_lem_36 E F.r (fun _ _ k'' => F.fld_1136 k'') τ j' k')
        (fun τ j' k' => AuxNs5495.MeasurableMeasureNs74.le_of_alg_hom_lem_27 E F.r (fun _ _ => F.fld_670) τ j' k')
        (fun τ j' k' hk => AuxNs5495.MeasurableMeasureNs74.eq_zero_of_alg_hom_lem_14 E _ (le_trans F.r_le hk) τ j')⟩
  have aux_sym_5223 : E.ℛ.aux_sym_3555 F.y F.q (aux_sym_9758 F j) = g • F.aux_sym_4298 := by
    rw [← h_step_40088]
    exact ((E.ℛ.eqv hy F.adm) g F.X hX).symm
  have aux_sym_3994 : E.ℛ.aux_sym_3555 F.aux_decl_54 F.q (aux_sym_9758 F j) = g • E.ℛ.aux_sym_3555 F.aux_decl_54 F.q F.X := by
    rw [← h_step_40088]
    exact ((E.ℛ.eqv hz F.adm) g F.X hX).symm
  have aux_sym_2202 : ∀ u : E.w.W.M.F, E.auxDef_4623 (g • u) = g • E.auxDef_4623 u := by
    intro u
    unfold AuxNs3964.auxDef_4623
    rw [← smul_comm g E.A u]
    exact AuxNs2966.aux_sym_3378 (S := E.S) g _
  rw [aux_sym_5223, aux_sym_3994, aux_sym_2202, AuxNs2966.aux_sym_1591 (S := E.S)]
  have aux_sym_5944 : (0 : ℝ) ≤ E.Z ^ k := pow_nonneg (le_trans (by norm_num) E.aux_sym_5516) k
  have hβ : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_nonneg E.g.fld_2271.le (inv_nonneg.mpr aux_sym_5944)
  linarith

end aux_sym_10207.AuxNs3964.AuxNs3204

end
