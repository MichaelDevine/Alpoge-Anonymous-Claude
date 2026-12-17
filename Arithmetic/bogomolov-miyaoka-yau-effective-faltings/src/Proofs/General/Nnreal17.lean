import Proofs.Valuation.ValuationMatrixDet5

noncomputable section

namespace aux_sym_5167.AuxNs6225.Loc

open Module AuxNs6291 Val
open scoped NNReal Classical

theorem aux_lem_22256 : auxDef_8784 := by
  intro T hI L Ω F _ _ _ _ _ _ t₀ hB X b S M hM β
  have hC := T.aux_sym_6199.aux_sym_5632
  have aux_sym_8744 := T.aux_sym_6199.form.fld_2117 L Ω F t₀ hB X b S M hM β 1
  have aux_sym_9042 := T.loc.fld_2024 L Ω F t₀ hB X b
  have aux_sym_4658 : ∀ i a, M.aux_sym_4658 X 1 i (X.D a) ≤ M.v i a := fun i a => by
    rw [AuxStruct121.aux_sym_4658, zpow_one]
    exact (aux_sym_9042.1 _ _ (aux_sym_9042.2 S M.toAuxStruct285 hM.toAuxStruct159 i).1).2 a
  simp only [zpow_one] at aux_sym_8744
  have h1 : ∀ a ∈ M.ring hC β, M.gen X β * X.D a ∈ M.ring hC β := fun a h => by
    refine ⟨fun x hx => ?_, by rw [mul_comm, (aux_sym_8744 _).1]; exact (aux_sym_4658 _ a).trans h.2.1,
      by rw [mul_comm, (aux_sym_8744 _).2.1]; exact (aux_sym_4658 _ a).trans h.2.2⟩
    obtain ⟨-, -, -, -, c1, c2, -, -, aux_sym_10146, -⟩ := T.aux_sym_6199.fld_1918 Ω F X x _ (x.aux_eq_lem_12895 hC.fld_1474)
    have := (aux_sym_10146 1 0 (X.D a)).mpr ((c1 _ _).mpr fun l hl => by
      rw [zpow_one, c2]
      rcases (show l + 1 = 0 ∨ l + 1 < 0 by omega) with h' | h'
      · simp [h']
      · rw [(c1 0 a).mp (h.1 x hx) _ h', mul_zero])
    simpa using x.aux_sym_1014 hC.aux_sym_7194 (.inr ((T.loc.aux_sym_1281 L Ω F t₀ hB X b S M hM β).1 x hx).ge) this
  refine fun a h => ⟨h1 a h, fun hn => ?_⟩
  obtain ⟨e, -, u, hu, v, aux_sym_6589, rfl⟩ := (T.loc.split L Ω F t₀ hB X b S M hM β).2 a h
  have g1 : ∀ γ ∈ S.aux_decl_114, M.gen X γ * X.D (M.par γ) = M.par γ := fun γ h => by
    have := (T.aux_sym_10060 L Ω F t₀ hB X b S M hM).1.1.ne γ
    rw [Pi.inv_apply, AuxStruct121.gen, if_pos h] at this
    rw [AuxStruct121.gen, if_pos h, div_mul_cancel₀ _ fun h' => this (by simp [h'])]
  have g2 := g1 _ (S.aux_sym_1375.mpr hn)
  rw [(T.loc.fld_450 L Ω F t₀ hB X b S M hM β hn).1] at g2
  refine ⟨_, add_mem (h1 u hu) hu, _, sub_mem (h1 v aux_sym_6589) aux_sym_6589, ?_⟩
  simp only [map_add, X.D.map_algebraMap, X.D.leibniz, smul_eq_mul]
  linear_combination u * g1 β hn - v * g2

end aux_sym_5167.AuxNs6225.Loc
