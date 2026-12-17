import Proofs.Derivation.DerivationMatrixDet33

namespace aux_sym_5167.AuxNs6291.AuxNs253

open scoped Classical

namespace FinsetFinsuppNs2

variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]

theorem aux_lem_816 (hC : AuxNs2638) (X : Frame k F) (P : aux_sym_9762 k F) {q : F} (hq : q ∈ X.R 2 0) :
    P.aux_decl_218 (0 - 2 * X.K P) q := by
  have h := (hC.aux_sym_3971 k F _ q).1 hq P
  simpa [Finsupp.add_apply, Finsupp.smul_apply] using h

end FinsetFinsuppNs2

open FinsetFinsuppNs2 in
theorem aux_lem_11507 : auxDef_6452 := by
  intro hC h_step_26759 h_step_34763 k F _ _ _ _ X d a D z N hl hp q hq
  have hM := hC.aux_sym_7194
  unfold aux_sym_1211
  rw [finsum_eq_sum_of_support_subset _ (s := D) ?_]
  · refine Finset.sum_congr rfl fun P hP => ?_
    have hz := (hp.1 P hP).1
    obtain ⟨aux_sym_1264, -, -, -, aux_sym_1561, -, -, -, hK, hres⟩ := h_step_26759 k F X P (z P) hz
    have aux_sym_5649 := P.aux_eq_lem_12895 hC.fld_1474
    have hdiff := ((h_step_34763 k F X d a hl).2 P (z P) hz).2.2.1 P.aux_sym_350 aux_sym_5649
    have aux_sym_5010 := aux_lem_816 hC X P hq
    have aux_sym_8200 : P.aux_decl_218 (0 - 1 * X.K P) (q * (a P.aux_sym_350 / X.D P.aux_sym_350 - a (z P) / X.D (z P))) := by
      have := P.aux_sym_1014 hM aux_sym_5010 hdiff
      convert this using 1; ring
    have hreg := (hK 1 0 _).1 aux_sym_8200
    have aux_sym_6647 := (aux_sym_1561 0 _).1 (by simpa using hreg) (-1) (by norm_num)
    rw [hres]
    have key : q * a P.aux_sym_350 / X.D P.aux_sym_350 / X.D (z P) = q / X.D (z P) ^ 2 * a (z P) +
        q * (a P.aux_sym_350 / X.D P.aux_sym_350 - a (z P) / X.D (z P)) / X.D (z P) := by
      ring
    rw [key, aux_sym_1264, aux_sym_6647, add_zero]
  · intro P hP
    by_contra h_step_49761
    apply hP
    have aux_sym_5649 := P.aux_eq_lem_12895 hC.fld_1474
    obtain ⟨-, -, -, -, -, -, -, -, hK, -⟩ := h_step_26759 k F X P P.aux_sym_350 aux_sym_5649
    have aux_sym_5010 := (hK 2 0 q).1 (aux_lem_816 hC X P hq)
    have h1 : P.aux_decl_218 0 (q / X.D P.aux_sym_350 ^ (2 : ℤ) * a P.aux_sym_350) := by
      simpa using P.aux_sym_1014 hM aux_sym_5010 (hp.2 P h_step_49761)
    have h2 : P.aux_decl_218 (0 - 1 * X.K P) (q * a P.aux_sym_350 / X.D P.aux_sym_350) := by
      refine (hK 1 0 _).2 ?_
      convert h1 using 1; simp only [zpow_one, zpow_two]; ring
    exact hC.fld_2770 k F X P _ (by simpa using h2)

end aux_sym_5167.AuxNs6291.AuxNs253
