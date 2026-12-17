import Proofs.IntermediateField.IntermediateFieldMvpolyFinrankEqZero
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank26

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs4727

open Module AuxNs6291 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

section

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [AuxNs699 Ω F]

omit [AuxNs699 Ω F] in
theorem aux_ne_zero_lem_68 {ι : Type} [Fintype ι] (s : ι → F) (h : ∃ i, s i ≠ 0) (P : aux_sym_9762 Ω F) :
    (∃ i, s i ≠ 0 ∧ P.aux_sym_61 (s i) = low s P) ∧ ∀ i, s i ≠ 0 → low s P ≤ P.aux_sym_61 (s i) := by
  have hfin : {n : ℤ | ∃ i, s i ≠ 0 ∧ P.aux_sym_61 (s i) = n}.Finite :=
    (Set.finite_range fun i => P.aux_sym_61 (s i)).subset fun n ⟨i, _, e⟩ => ⟨i, e⟩
  obtain ⟨i, hi⟩ := h
  have aux_sym_8036 : {n : ℤ | ∃ i, s i ≠ 0 ∧ P.aux_sym_61 (s i) = n}.Nonempty := ⟨_, i, hi, rfl⟩
  refine ⟨Int.csInf_mem aux_sym_8036 hfin.bddBelow, fun j hj => ?_⟩
  exact csInf_le hfin.bddBelow ⟨j, hj, rfl⟩

theorem aux_eq_lem_10578 (hC : AuxNs2638) {ι : Type} [Fintype ι] (s : ι → F) (h : ∃ i, s i ≠ 0)
    (P : aux_sym_9762 Ω F) : aux_sym_6598 Ω s P = -low s P := by
  unfold aux_sym_6598
  apply AuxNs84.aux_eq_lem_7444
  have hsub : (Function.support fun P : aux_sym_9762 Ω F => -low s P) ⊆
      ⋃ i : {i // s i ≠ 0}, {P : aux_sym_9762 Ω F | P.aux_sym_61 (s i) ≠ 0} := by
    intro Q hQ
    rw [Function.mem_support] at hQ
    obtain ⟨⟨i, hi, e⟩, -⟩ := aux_ne_zero_lem_68 s h Q
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨⟨i, hi⟩, ?_⟩
    rw [e]
    intro h0
    apply hQ
    simp [h0]
  exact (Set.finite_iUnion fun i => hC.fld_2726 Ω F _ i.2).subset hsub

omit [AuxNs699 Ω F] in
theorem aux_le_lem_7035 {D : AuxNs84 Ω F} (h : ∀ P, 0 ≤ D P) : 0 ≤ D.aux_sym_377 :=
  Finsupp.sum_nonneg fun P _ => h P

omit [AuxNs699 Ω F] in
theorem aux_lt_lem_78 {D : AuxNs84 Ω F} (h : ∀ P, 0 ≤ D P) {P : aux_sym_9762 Ω F} (hP : 0 < D P) :
    0 < D.aux_sym_377 := by
  have hm : P ∈ D.support := Finsupp.mem_support_iff.mpr hP.ne'
  have := Finset.single_le_sum (f := fun Q => D Q) (fun Q _ => h Q) hm
  have e : D.aux_sym_377 = ∑ Q ∈ D.support, D Q := rfl
  omega

theorem ne_zero_of_finset_lem_16 (hC : AuxNs2638) (S : Finset F) (hS : aux_sym_6166 S) :
    (∀ s ∈ S, s ∈ aux_sym_2217 Ω (aux_sym_3308 Ω S)) ∧ 0 ≤ (aux_sym_3308 Ω S).aux_sym_377 ∧ ∀ P : aux_sym_9762 Ω F,
      aux_sym_3308 Ω S P = -low (fun s : S => (s : F)) P ∧ ∃ s ∈ S, s ≠ 0 ∧ P.aux_sym_61 s = -aux_sym_3308 Ω S P := by
  obtain ⟨s0, hs0, h_step_52723⟩ := hS
  have hex : ∃ i : S, (fun s : S => (s : F)) i ≠ 0 := ⟨⟨s0, hs0⟩, h_step_52723⟩
  have h_step_37899 : ∀ P, aux_sym_3308 Ω S P = -low (fun s : S => (s : F)) P := fun P => aux_eq_lem_10578 hC _ hex P
  refine ⟨fun s hs => ?_, ?_, fun P => ⟨h_step_37899 P, ?_⟩⟩
  · rw [hC.aux_sym_3971 Ω F]
    intro P
    by_cases h0 : s = 0
    · exact Or.inl h0
    · right
      rw [h_step_37899, neg_neg]
      exact (aux_ne_zero_lem_68 _ hex P).2 ⟨s, hs⟩ h0
  · have hle : ∀ P, 0 ≤ (aux_sym_3308 Ω S + aux_decl_448 Ω s0) P := by
      intro P
      rw [Finsupp.add_apply, h_step_37899, aux_sym_171 hC.fld_2726 h_step_52723]
      have := (aux_ne_zero_lem_68 _ hex P).2 ⟨s0, hs0⟩ h_step_52723
      simp only at this
      omega
    have := aux_le_lem_7035 hle
    rwa [AuxNs84.aux_lem_25787, hC.fld_2902 Ω F s0 h_step_52723, add_zero] at this
  · obtain ⟨i, hi, e⟩ := (aux_ne_zero_lem_68 _ hex P).1
    exact ⟨i, i.2, hi, by rw [h_step_37899, neg_neg]; exact e⟩

theorem aux_iff_lem_1468 (hC : AuxNs2638) (a : F) (E : AuxNs84 Ω F) (ha : a ≠ 0) (φ : F) :
    a * φ ∈ aux_sym_2217 Ω (E - aux_decl_448 Ω a) ↔ φ ∈ aux_sym_2217 Ω E := by
  rw [hC.aux_sym_3971 Ω F, hC.aux_sym_3971 Ω F]
  refine forall_congr' fun P => ?_
  rw [Finsupp.sub_apply, aux_sym_171 hC.fld_2726 ha]
  by_cases hφ : φ = 0
  · simp [hφ, aux_sym_9762.aux_decl_218]
  rw [P.aux_iff_lem_967 (mul_ne_zero ha hφ), P.aux_iff_lem_967 hφ, hC.aux_sym_7194 Ω F P a φ ha hφ]
  omega

theorem finset_lt_lem_2 (hC : AuxNs2638) (u : F) (hu : AuxNs2755 Ω [u]) :
    0 < (aux_sym_3308 Ω ({1, u} : Finset F)).aux_sym_377 := by
  have hnc : ∀ c : Ω, u ≠ algebraMap Ω F c := hu u (by simp)
  have hu0 : u ≠ 0 := by simpa using hnc 0
  obtain ⟨P, hP⟩ : ∃ P : aux_sym_9762 Ω F, ¬P.aux_decl_218 0 u := by
    by_contra h
    simp only [not_exists, not_not] at h
    obtain ⟨c, hc⟩ := hC.fld_1799 Ω F u h
    exact hnc c hc
  rw [P.aux_iff_lem_967 hu0] at hP
  have hm := (ne_zero_of_finset_lem_16 (Ω := Ω) hC ({1, u} : Finset F) (finset_lem_56 u)).1
  have h1 : ∀ Q : aux_sym_9762 Ω F, 0 ≤ aux_sym_3308 Ω ({1, u} : Finset F) Q := by
    intro Q
    have := (hC.aux_sym_3971 Ω F _ 1).mp (hm 1 (by simp)) Q
    rw [Q.aux_iff_lem_967 one_ne_zero, Q.aux_lem_603 hC.aux_sym_7194] at this
    omega
  have h2 := (hC.aux_sym_3971 Ω F _ u).mp (hm u (by simp)) P
  rw [P.aux_iff_lem_967 hu0] at h2
  exact aux_lt_lem_78 h1 (P := P) (by omega)

theorem alg_hom_le_lem_27 (hC : AuxNs2638) (u : F) (hu : AuxNs2755 Ω [u]) :
    {c : Ω | ∃ P : aux_sym_9762 Ω F, 2 ≤ P.aux_sym_61 (u - algebraMap Ω F c)}.Finite := by
  have hnc : ∀ c : Ω, u ≠ algebraMap Ω F c := hu u (by simp)
  obtain ⟨D, hD⟩ := hC.aux_sym_4124 Ω F u hnc
  let Φ : Frame Ω F := ⟨u, D, hD⟩
  refine ((Φ.K.support.finite_toSet).image fun P => P.val u).subset ?_
  rintro c ⟨P, hP⟩
  have aux_sym_8036 : u - algebraMap Ω F c ≠ 0 := sub_ne_zero.mpr (hnc c)
  have hg : P.aux_decl_218 1 (u - algebraMap Ω F c) := (P.aux_iff_lem_967 aux_sym_8036).mpr (by omega)
  refine ⟨P, ?_, P.aux_lem_611 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 hg⟩
  have hz := P.aux_eq_lem_12895 hC.fld_1474
  have h_step_18726 := P.aux_ne_zero_lem_266 hC.fld_1474
  obtain ⟨hDz, hK⟩ := Φ.aux_ne_zero_lem_1183 hC.fld_124 hC.aux_sym_4124 hC.fld_949 hC.fld_1197 P hz
  set z := P.aux_sym_350 with h_step_4499
  have h_step_24666 : D z ≠ 0 := hDz
  have hK' : Φ.K P = -(P.aux_sym_61 (D z)) := hK
  let a : Derivation ℤ F F := (D z)⁻¹ • D.restrictScalars ℤ
  have ha : ∀ f, a f = (D z)⁻¹ * D f := fun f => by
    simp only [a, Derivation.smul_apply, Derivation.restrictScalars_apply, smul_eq_mul]
  set h := (u - algebraMap Ω F c) / z with hh
  have hgh : u - algebraMap Ω F c = z * h := by rw [hh, mul_div_cancel₀ _ h_step_18726]
  have aux_sym_8602 : h ≠ 0 := div_ne_zero aux_sym_8036 h_step_18726
  have h_step_5250 : 1 ≤ P.aux_sym_61 h := by
    rw [hh, P.aux_eq_lem_10546 hC.aux_sym_7194 aux_sym_8036 h_step_18726, hz]
    omega
  have h_step_10149 : h ∈ P.R := (hC.aux_sym_1768 Ω F P h).mpr ((P.aux_iff_lem_967 aux_sym_8602).mpr (by omega))
  have key := (hC.fld_264 Ω F P z a 0 hz (fun c' => by simp [ha])).1.mpr
    (by rw [ha, inv_mul_cancel₀ h_step_24666]; exact P.R.one_mem) h h_step_10149
  have h_step_37184 : P.aux_decl_218 0 (a h) := (hC.aux_sym_1768 Ω F P _).mp key
  have h_step_30175 : a (u - algebraMap Ω F c) = (D z)⁻¹ := by
    rw [ha, map_sub, D.map_algebraMap, hD, sub_zero, mul_one]
  have h_step_49210 : a (u - algebraMap Ω F c) = z * a h + h * 1 := by
    rw [hgh, Derivation.leibniz, ha z, inv_mul_cancel₀ h_step_24666, smul_eq_mul, smul_eq_mul]
  have aux_sym_1561 : P.aux_decl_218 1 ((D z)⁻¹) := by
    rw [← h_step_30175, h_step_49210]
    refine hC.aux_sym_3120 Ω F P 1 _ _ ?_ ?_
    · simpa using P.aux_sym_1014 hC.aux_sym_7194 ((P.aux_iff_lem_967 h_step_18726).mpr hz.ge) h_step_37184
    · rw [mul_one]
      exact (P.aux_iff_lem_967 aux_sym_8602).mpr h_step_5250
  rw [P.aux_iff_lem_967 (inv_ne_zero h_step_24666), P.aux_eq_lem_15486 hC.aux_sym_7194 h_step_24666] at aux_sym_1561
  rw [Finset.mem_coe, Finsupp.mem_support_iff, hK']
  omega

end

theorem aux_lem_5255 : auxDef_8997 := by
  intro hB Ω F _ _ _ _
  exact ⟨fun S hS => ne_zero_of_finset_lem_16 hB.1 S hS, fun a E ha φ => aux_iff_lem_1468 hB.1 a E ha φ,
    fun u hu => ⟨alg_hom_le_lem_27 hB.1 u hu, finset_lt_lem_2 hB.1 u hu⟩⟩

end aux_sym_5167.AuxNs6225.AuxNs4727
