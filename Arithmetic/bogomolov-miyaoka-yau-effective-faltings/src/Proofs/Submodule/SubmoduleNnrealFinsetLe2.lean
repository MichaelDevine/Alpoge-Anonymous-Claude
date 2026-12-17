import Proofs.Derivation.DerivationMatrixDet29
import Proofs.Valuation.ValuationRingHomAlgHomEq
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs3879

open Module Finset
open scoped NNReal Classical

set_option linter.unusedSectionVars false

namespace SubmoduleNnrealNs3

variable {L K : Type} [Field L] [Field K] [Algebra L K] [AuxNs699 L K]

theorem aux_le_lem_5585 (D : AuxNs84 L K) (h : ∀ Q, 0 ≤ D Q) (P : aux_sym_9762 L K) : D P ≤ D.aux_sym_377 := by
  classical
  unfold AuxNs84.aux_sym_377 Finsupp.sum
  by_cases h0 : D P = 0
  · rw [h0]; exact Finset.sum_nonneg fun Q _ => h Q
  · exact Finset.single_le_sum (f := fun Q => D Q) (fun Q _ => h Q) (Finsupp.mem_support_iff.2 h0)

theorem aux_lem_9884 (hC : AuxNs2638) (D : AuxNs84 L K) (P : aux_sym_9762 L K) (h : 2 * (aux_sym_2928 L K : ℤ) ≤ D.aux_sym_377) :
    ∃ q ∈ aux_sym_2217 L D, q ≠ 0 ∧ P.aux_sym_61 q = -(D P) := by
  have hI := hC.aux_sym_3971
  have hnb := hC.fld_2718 L K D P h
  have hle : D - Finsupp.single P 1 ≤ D := by
    intro Q
    rw [Finsupp.sub_apply, Finsupp.single_apply]
    split_ifs <;> omega
  have hlt : aux_sym_2217 L (D - Finsupp.single P 1) < aux_sym_2217 L D := by
    refine lt_of_le_of_ne (aux_le_lem_9854 hI hle) fun h => ?_
    rw [h] at hnb
    omega
  obtain ⟨q, hqm, hq'⟩ := SetLike.exists_of_lt hlt
  have hq := (hI L K D q).1 hqm
  rw [hI] at hq'
  obtain ⟨Q, hQ⟩ := not_forall.1 hq'
  have hQP : Q = P := by
    by_contra aux_sym_8036
    apply hQ
    have := hq Q
    rwa [Finsupp.sub_apply, Finsupp.single_apply, if_neg (Ne.symm aux_sym_8036), sub_zero]
  rw [hQP] at hQ
  have aux_sym_2439 : q ≠ 0 := fun h => hQ (Or.inl h)
  have h_step_28252 : P.aux_sym_61 q < -((D - Finsupp.single P 1 : AuxNs84 L K) P) := by
    by_contra h
    exact hQ (Or.inr (not_lt.1 h))
  have aux_sym_1561 := (P.aux_iff_lem_967 aux_sym_2439).1 (hq P)
  rw [Finsupp.sub_apply, Finsupp.single_eq_same] at h_step_28252
  exact ⟨q, hqm, aux_sym_2439, by omega⟩

end SubmoduleNnrealNs3

theorem aux_lem_23922 : auxDef_13066 := by
  classical
  intro hC h_step_30401 aux_sym_8794 L K _ _ _ _ X E φ e ζ d s hP P h_step_11403
  have hI := hC.aux_sym_3971
  have hM := hC.aux_sym_7194
  have hfr := (aux_sym_8794 L K X E φ e ζ d s hP).2.1
  have aux_sym_4448 := (aux_sym_8794 L K X E φ e ζ d s hP).2.2.1
  have : Module.Finite L (X.R 2 E) := hC.fld_1753 L K _
  obtain ⟨O', h_step_19358, h_step_7418⟩ := (h_step_30401 L K P).2 (X.R 2 E) inferInstance
  have hmem : ∀ q, q ∈ X.R 2 E ↔ ∀ Q : aux_sym_9762 L K, Q.aux_decl_218 (-(((2 : ℤ) • X.K + E) Q)) q :=
    fun q => hI L K ((2 : ℤ) • X.K + E) q
  have hpos : ∀ q ∈ X.R 2 E, q ≠ 0 → 1 ≤ P.aux_sym_61 q + 2 * X.K P + 2 := by
    intro q hq aux_sym_2439
    have := (P.aux_iff_lem_967 aux_sym_2439).1 ((hmem q).1 hq P)
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, h_step_11403] at this
    omega
  have h_step_3355 : ∀ n : ℕ, n ∈ O'.image (fun j => (j + 2 * X.K P + 2).toNat) ↔
      ∃ q ∈ X.R 2 E, q ≠ 0 ∧ P.aux_sym_61 q + 2 * X.K P + 2 = n := by
    intro n
    rw [Finset.mem_image]
    constructor
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨q, hq, aux_sym_2439, rfl⟩ := (h_step_7418 j).1 hj
      exact ⟨q, hq, aux_sym_2439, (Int.toNat_of_nonneg (by linarith [hpos q hq aux_sym_2439])).symm⟩
    · rintro ⟨q, hq, aux_sym_2439, aux_sym_5980⟩
      exact ⟨P.aux_sym_61 q, (h_step_7418 _).2 ⟨q, hq, aux_sym_2439, rfl⟩, by rw [aux_sym_5980]; simp⟩
  have hinj : Set.InjOn (fun j => (j + 2 * X.K P + 2).toNat) O' := by
    intro a ha b hb hab
    obtain ⟨q, hq, aux_sym_2439, rfl⟩ := (h_step_7418 a).1 ha
    obtain ⟨q', hq', h_step_20504, rfl⟩ := (h_step_7418 b).1 hb
    have h1 := hpos q hq aux_sym_2439
    have h2 := hpos q' hq' h_step_20504
    have e1 := Int.toNat_of_nonneg (show (0 : ℤ) ≤ P.aux_sym_61 q + 2 * X.K P + 2 by omega)
    have e2 := Int.toNat_of_nonneg (show (0 : ℤ) ≤ P.aux_sym_61 q' + 2 * X.K P + 2 by omega)
    have := congrArg (fun n : ℕ => (n : ℤ)) hab
    simp only at this
    rw [e1, e2] at this
    linarith
  refine ⟨O'.image (fun j => (j + 2 * X.K P + 2).toNat), ?_, ?_, ?_, ?_, fun j hj => (h_step_3355 j).1 hj⟩
  · rw [Finset.card_image_of_injOn hinj, h_step_19358, hfr]
  · intro n hn
    obtain ⟨q, hq, aux_sym_2439, aux_sym_5980⟩ := (h_step_3355 n).1 hn
    have h1 := hpos q hq aux_sym_2439
    have aux_sym_2075 := hC.fld_2902 L K q aux_sym_2439
    have hle := SubmoduleNnrealNs3.aux_le_lem_5585 (aux_decl_448 L q + ((2 : ℤ) • X.K + E)) (fun Q => by
        have := (Q.aux_iff_lem_967 aux_sym_2439).1 ((hmem q).1 hq Q)
        rw [Finsupp.add_apply, aux_sym_171 hC.fld_2726 aux_sym_2439]
        linarith) P
    rw [AuxNs84.aux_lem_25787, aux_sym_2075, zero_add, Finsupp.add_apply, aux_sym_171 hC.fld_2726 aux_sym_2439] at hle
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, h_step_11403] at hle
    constructor <;> omega
  · intro j hj1 h_step_4516
    rw [h_step_3355]
    have hs1 : AuxNs84.aux_sym_377 (Finsupp.single P (1 : ℤ) : AuxNs84 L K) = 1 := by simp [AuxNs84.aux_sym_377]
    have h_step_23302 := hP.deg
    obtain ⟨q, hq, aux_sym_2439, h_step_49821⟩ := SubmoduleNnrealNs3.aux_lem_9884 hC ((2 : ℤ) • X.K + E - ((j : ℤ) - 1) • Finsupp.single P 1) P
      (by rw [AuxNs84.aux_lem_22815, AuxNs84.aux_lem_9692, hs1]; omega)
    refine ⟨q, ?_, aux_sym_2439, ?_⟩
    · refine aux_le_lem_9854 hI ?_ hq
      intro Q
      rw [Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
      split_ifs <;> nlinarith
    · rw [h_step_49821]
      simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_same, h_step_11403]
      ring
  · intro hg1
    rw [h_step_3355]
    have h0 : (aux_sym_2217 L (0 : AuxNs84 L K)) ≠ ⊥ := by
      intro h
      have := alg_hom_mem_lem_73 (F := K) hI hC.fld_124 (1 : L)
      rw [h, map_one] at this
      exact one_ne_zero ((Submodule.mem_bot L).1 this)
    have hK0 : aux_sym_2217 L X.K ≠ ⊥ := by
      intro h
      have h_step_10213 := hC.aux_sym_3234 L K X 0
      rw [sub_zero, h, hg1] at h_step_10213
      simp [AuxNs84.aux_sym_377] at h_step_10213
      have := hC.fld_1753 L K 0
      exact h0 (Submodule.finrank_eq_zero.1 h_step_10213)
    obtain ⟨ω, hω, h_step_2164⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK0
    have h_step_47172 := (hI L K X.K ω).1 hω
    have aux_sym_2075 := hC.fld_2902 L K ω h_step_2164
    have hle := SubmoduleNnrealNs3.aux_le_lem_5585 (aux_decl_448 L ω + X.K) (fun Q => by
        have := (Q.aux_iff_lem_967 h_step_2164).1 (h_step_47172 Q)
        rw [Finsupp.add_apply, aux_sym_171 hC.fld_2726 h_step_2164]
        linarith) P
    rw [AuxNs84.aux_lem_25787, aux_sym_2075, zero_add, hC.fld_1093 L K X, hg1, Finsupp.add_apply,
      aux_sym_171 hC.fld_2726 h_step_2164] at hle
    have h_step_45739 := (P.aux_iff_lem_967 h_step_2164).1 (h_step_47172 P)
    refine ⟨ω ^ 2, ?_, pow_ne_zero _ h_step_2164, ?_⟩
    · rw [hmem]
      intro Q
      rw [Q.aux_iff_lem_967 (pow_ne_zero _ h_step_2164), Q.aux_lem_108 hM h_step_2164]
      have := (Q.aux_iff_lem_967 h_step_2164).1 (h_step_47172 Q)
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      rcases hP.red Q with h | h <;> rw [h] <;> push_cast <;> linarith
    · rw [P.aux_lem_108 hM h_step_2164]
      push_cast at hle ⊢
      linarith

end aux_sym_5167.AuxNs6291.AuxNs3879
