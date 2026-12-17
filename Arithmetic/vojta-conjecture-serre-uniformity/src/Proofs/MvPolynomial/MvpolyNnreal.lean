import Proofs.WittVector.MeasureWittZmod

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs6222
open aux_sym_4249 aux_sym_4249.AuxNs4096 aux_sym_4249.AuxNs4096.AuxNs5507 aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

theorem aux_lem_14524 : primeDef_166 := by
  intro ι _ _ dep p _ Ω κ X P D m hch ok h_step_26491
  obtain ⟨π, e, χ, hd, h_step_32421, hl⟩ := hch p dep
  obtain ⟨ϱ, ν, hν, aux_sym_6778⟩ := hl _ D m.a.T m.a.rep fun I β => m.aux_sym_23 h_step_26491 I β
  have hΔ : 0 < P.Δ := pos_of_mul_pos_right (by linarith [ok.aux_sym_7269]) ok.ε_pos.le
  have aux_sym_6804 : 0 < P.N := pos_of_mul_pos_right (by linarith [ok.aux_sym_4008]) ok.ε_pos.le
  have hN : P.N ≤ p := by linarith [ok.fld_1518]
  obtain ⟨μ, hμ⟩ := AuxNs4409.mvpoly_alg_hom_eq_lem_25 (K := aux_sym_7932 p) ν fun β β' =>
    AuxNs4409.aux_lem_29027 m.a.rep (hν.aux_sym_9694 β) (hν.aux_sym_9694 β')
  obtain ⟨b, hb⟩ := AuxNs4409.aux_lem_44 (π P.N) {a | aux_sym_10383 p 1 a < P.N} (hd.surj P.N hN)
    ((hd.ker P.N hN).trans (congrArg (MvPolynomial.restrictSupport _) (Set.ext fun a => (not_lt (b := P.N)).symm)))
  exact ⟨⟨π, e, ϱ, μ, hd, (funext hμ).symm ▸ hν, b, hb⟩, χ, h_step_32421, aux_sym_6778⟩

end aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs6222
