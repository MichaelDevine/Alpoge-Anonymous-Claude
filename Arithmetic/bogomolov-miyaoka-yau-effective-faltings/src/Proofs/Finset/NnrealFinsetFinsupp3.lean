import Proofs.Valuation.ValuationMatrixDet5

noncomputable section

namespace aux_sym_5167.AuxNs6225.Loc

open Module AuxNs6291 Val
open scoped NNReal Classical

theorem aux_lem_13435 : auxDef_10439 := by
  intro T L Ω F _ _ _ _ _ _ t hB X b S M hM
  have hC := T.aux_sym_6199.aux_sym_5632
  have hm := T.loc.fill L Ω F t hB X b S M hM
  have aux_sym_8744 := T.aux_sym_6199.form.fld_2117 L Ω F t hB X b S M hM
  have cn := fun n : ℕ => T.aux_sym_6199.form.aux_sym_5384 L Ω F t hB X b S M hM n (Int.natCast_nonneg n)
  have aux_sym_6713 : ∀ β, M.gen X β ≠ 0 := fun β h => by
    have := (T.loc.aux_sym_1281 L Ω F t hB X b S M hM β).2.1
    simp [h, AuxStruct121.aux_sym_4658] at this
  have aux_sym_5923 : ∀ (n : ℕ) q β x, M.Over x β → (x.aux_decl_218 0 (q * M.gen X β ^ n) ↔ x.aux_decl_218 (-(((n : ℤ) • X.K + 0) x)) q) :=
    fun n q β x hx => by
    by_cases hq : q = 0
    · simp [hq, aux_sym_9762.aux_decl_218]
    · have := (aux_sym_8744 β n q).2.2.1 hq x hx
      rw [zpow_natCast] at this
      rw [x.aux_iff_lem_967 hq, x.aux_iff_lem_967 (mul_ne_zero hq (pow_ne_zero _ (aux_sym_6713 β))), this]
      simp only [add_zero, Finsupp.smul_apply, smul_eq_mul]
      omega
  have key : ∀ (n : ℕ) q, q ∈ aux_decl_65 X b.1 n ↔ ∀ β, q * M.gen X β ^ n ∈ M.AuxStruct4 β := fun n q => by
    constructor
    · rintro ⟨h1, h2⟩ β
      rw [(cn n q h1).2, Finset.sup_le_iff] at h2
      refine ⟨fun x hx => (aux_sym_5923 n q β x hx).mpr ((hC.aux_sym_3971 Ω F _ q).mp h1 x), ?_, ?_⟩
      · rw [← zpow_natCast, (aux_sym_8744 β n q).1]
        exact h2 _ (Finset.mem_univ _)
      · rw [← zpow_natCast, (aux_sym_8744 β n q).2.1]
        exact h2 _ (Finset.mem_univ _)
    · intro h
      have h1 : q ∈ X.R n 0 := (hC.aux_sym_3971 Ω F _ q).mpr fun x =>
        (aux_sym_5923 n q _ x (M.aux_sym_9276 x)).mp ((h _).1 x (M.aux_sym_9276 x))
      refine ⟨h1, ?_⟩
      rw [(cn n q h1).2, Finset.sup_le_iff]
      intro i _
      obtain ⟨P⟩ := (hC.fld_2430 L (S.K i)).nonempty
      have := (h ⟨i, P⟩).2.1
      rwa [← zpow_natCast, (aux_sym_8744 ⟨i, P⟩ n q).1] at this
  intro n
  refine ⟨key n, ?_, fun q hq => (key n q).mpr fun β => ?_, ?_⟩
  · obtain ⟨i⟩ := S.pos
    refine (hm.dim (fun i => (X.D (M.z i) ^ (n : ℤ))⁻¹) (X.R n 0) (fun h => ?_) (hC.fld_1753 Ω F _)).congr
      fun q hq => ?_
    · exact inv_ne_zero (zpow_ne_zero _ (T.loc.vertex L Ω F t hB X b S M hM i).2.2) (congrFun h i)
    · simp only [(cn n q hq).2, AuxStruct121.aux_sym_4658, div_eq_mul_inv]
  · refine aux_lem_31439 (fun q => q * M.gen X β ^ n ∈ M.ring hC β) (by simp) (fun a h => (key n a).mp h β)
      (fun a a' h h' => add_mul a a' _ ▸ add_mem h h') (fun c a hc h => ?_) hq
    rw [Algebra.smul_def, mul_assoc]
    exact mul_mem (M.alg_hom_mem_of_valuation_nnreal_lem_2 hC hM.toAuxStruct159 β hc) h
  · rintro n' _ ⟨a, ha, a', ha', rfl⟩
    refine (key _ _).mpr fun β => ?_
    rw [pow_add, mul_mul_mul_comm]
    exact (M.ring hC β).mul_mem ((key _ _).mp ha β) ((key _ _).mp ha' β)

end aux_sym_5167.AuxNs6225.Loc
