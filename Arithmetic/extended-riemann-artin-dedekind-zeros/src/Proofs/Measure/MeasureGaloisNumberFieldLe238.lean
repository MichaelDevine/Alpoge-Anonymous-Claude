module

public import Proofs.Measure.MeasureGaloisNumberField221
public import Proofs.Measure.MeasureGaloisNumberFieldLe231
public import Proofs.Measure.MeasureGaloisNumberField113

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs3204
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_1370 (hH : AuxNs305.expNnrealDef_4 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ F : E.AuxNs6642, (F.M : ℝ) ≤ E.Z ^ κ → ∀ X₀ : aux_sym_1797 → aux_sym_8728 E.w.D F.q,
      AuxNs2909 (fun ω => (X₀ ω, fun k => F.aux_sym_2741 k ω)) →
      E.S.b (E.ℛ.aux_sym_3555 F.y F.q X₀) (E.auxDef_4623 (E.ℛ.aux_sym_3555 F.aux_decl_54 F.q X₀)) + E.S.b F.aux_sym_7479 (E.auxDef_4623 (finsetDef_124 F)) -
          E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b (auxDef_1587 F X₀) (E.auxDef_4623 (E.ℛ.aux_sym_3555 F.aux_decl_54 F.q X₀ ⊞₂ finsetDef_124 F)) := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := AuxNs4504.aux_le_lem_8170 hH κ
  obtain ⟨c₂, h₂⟩ := AuxNs4504.dist_le_lem_105 hH κ
  refine ⟨max (max c₁ c₂) (k + 2), fun E hE F hM X₀ hU => ?_⟩
  obtain ⟨h_step_241, hap⟩ := h₁ E (hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))) F hM X₀ hU
  obtain ⟨hz, hw, hd⟩ := h₂ E (hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))) F hM X₀ hU
  set y := E.ℛ.aux_sym_3555 F.y F.q X₀ with hy
  set u := E.ℛ.aux_sym_3555 F.aux_decl_54 F.q X₀ with hu
  have h_step_42663 : AuxNs2807 E.w.toExt {y} {F.aux_sym_7479} := by
    obtain ⟨g, I, I', hI, hA, hB⟩ := hap
    exact ⟨g, I, I', hI, fun v aux_sym_6589 => hA v (by rw [Set.mem_singleton_iff.1 aux_sym_6589]; exact Set.mem_insert _ _),
      fun v aux_sym_6589 => hB v (by rw [Set.mem_singleton_iff.1 aux_sym_6589]; exact Set.mem_insert _ _)⟩
  have h_step_56183 : AuxNs2807 E.w.toExt {u} {F.aux_sym_7479, finsetDef_124 F} := by
    obtain ⟨g, I, I', hI, hA, hB⟩ := hap
    exact ⟨g, I, I', hI, fun v aux_sym_6589 => hA v (by
      rw [Set.mem_singleton_iff.1 aux_sym_6589]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)), hB⟩
  have hvol : E.S.aux_sym_10069 (E.auxDef_4623 (u ⊞₂ finsetDef_124 F)) = 0 := (E.S.aux_sym_195.dist_nnreal_eq_zero_lem (E.A • (u ⊞₂ finsetDef_124 F)) (E.A • (u ⊞₂ finsetDef_124 F))).2.1
  have hsup : E.S.b y (E.auxDef_4623 (u ⊞₂ finsetDef_124 F)) + E.S.b F.aux_sym_7479 (E.auxDef_4623 (u ⊞₂ finsetDef_124 F)) - E.A * E.γ ≤
      E.S.b (y ⊞₂ F.aux_sym_7479) (E.auxDef_4623 (u ⊞₂ finsetDef_124 F)) :=
    E.indep.sup y u h_step_241 F.aux_sym_7479 hz h_step_42663 _ hvol hd
  have h_step_49583 : |E.S.b y (E.auxDef_4623 (u ⊞₂ finsetDef_124 F)) - E.S.b y (E.auxDef_4623 u)| ≤ E.A * E.γ :=
    E.indep.aux_sym_4038 y u h_step_241 F.aux_sym_7479 (finsetDef_124 F) hz hw hap
  have h_step_31071 : |E.S.b F.aux_sym_7479 (E.auxDef_4623 (u ⊞₂ finsetDef_124 F)) - E.S.b F.aux_sym_7479 (E.auxDef_4623 (finsetDef_124 F))| ≤ E.A * E.γ :=
    E.indep.drop y u h_step_241 F.aux_sym_7479 (finsetDef_124 F) hz hw h_step_56183
  obtain ⟨-, hZc, hγ⟩ := hE
  have h_step_34391 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := by linarith
  have h_step_1054 : (0 : ℝ) < E.Z := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.aux_sym_5686
  have hβ : 0 < E.g.β := E.g.fld_2271
  have hc : k + 2 ≤ max (max c₁ c₂) (k + 2) := le_max_right _ _
  have hγ' : E.γ ≤ (E.Z ^ (k + 2))⁻¹ := by
    refine hγ.trans (inv_anti₀ (by positivity) ?_)
    calc E.Z ^ (k + 2) ≤ E.Z ^ max (max c₁ c₂) (k + 2) := pow_le_pow_right₀ aux_sym_1266 hc
      _ ≤ E.sc.T := hZc
      _ ≤ E.sc.T ^ max (max c₁ c₂) (k + 2) := le_self_pow₀ aux_sym_9572 (by omega)
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    unfold AuxNs3964.A; exact Real.coe_toNNReal _ (by positivity)
  have he : E.Z * (E.Z ^ (k + 2))⁻¹ = (E.Z ^ k)⁻¹ * E.Z⁻¹ := by
    field_simp
    ring
  have h_step_12450 : 3 * E.Z⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one h_step_1054]; linarith
  have hpos : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := by positivity
  have h_step_1806 : 3 * ((E.A : ℝ) * E.γ) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    rw [hA]
    calc 3 * (E.g.β * E.Z * E.γ) ≤ 3 * (E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹) := by gcongr
      _ = E.g.β * (E.Z ^ k)⁻¹ * (3 * E.Z⁻¹) := by rw [mul_assoc E.g.β, he]; ring
      _ ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_le_of_le_one_right hpos h_step_12450
  have h₁' := (abs_le.1 h_step_49583).1
  have h₂' := (abs_le.1 h_step_31071).1
  show E.S.b y (E.auxDef_4623 u) + E.S.b F.aux_sym_7479 (E.auxDef_4623 (finsetDef_124 F)) - E.g.β * (E.Z ^ k)⁻¹ ≤
    E.S.b (y ⊞₂ F.aux_sym_7479) (E.auxDef_4623 (u ⊞₂ finsetDef_124 F))
  linarith

end aux_sym_10207.AuxNs3964.AuxNs3204

end
