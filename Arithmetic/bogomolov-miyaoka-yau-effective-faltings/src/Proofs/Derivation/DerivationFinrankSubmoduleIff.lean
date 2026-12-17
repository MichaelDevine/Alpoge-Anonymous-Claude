import Proofs.IntermediateField.IntermediateFieldDerivationTrace
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

namespace aux_sym_5167.AuxNs6291

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]

private theorem submodule_iff_lem_20 {M : Type} [AddCommGroup M] [Module k M] (s : Set M)
    (h0 : (0 : M) ∈ s) (aux_sym_1264 : ∀ a b, a ∈ s → b ∈ s → a + b ∈ s)
    (aux_sym_2955 : ∀ (c : k) a, a ∈ s → c • a ∈ s) (x : M) : x ∈ Submodule.span k s ↔ x ∈ s := by
  let p : Submodule k M :=
    { carrier := s
      add_mem' := fun ha hb => aux_sym_1264 _ _ ha hb
      zero_mem' := h0
      smul_mem' := fun c _ hx => aux_sym_2955 c _ hx }
  exact ⟨fun hx => (Submodule.span_le (p := p)).mpr subset_rfl hx,
    fun hx => Submodule.subset_span hx⟩

private theorem aux_iff_lem_1579 (hM : auxDef_6758) (hA : auxDef_4433) (hC : algHomDef_173) (α : aux_sym_9762 k F → F) :
    α ∈ submoduleDef_28 k F ↔ {P : aux_sym_9762 k F | ¬ P.aux_decl_218 0 (α P)}.Finite := by
  unfold submoduleDef_28
  refine submodule_iff_lem_20 _ ?_ ?_ ?_ α
  · exact Set.finite_empty.subset fun P hP => hP (P.aux_sym_10205 0)
  · intro a b ha hb
    refine (Set.Finite.union ha hb).subset fun P hP => ?_
    simp only [Set.mem_ofPred_eq, Set.mem_union, Pi.add_apply] at hP ⊢
    by_contra h
    push Not at h
    exact hP (hA k F P 0 _ _ h.1 h.2)
  · intro c a ha
    refine Set.Finite.subset ha fun P hP => ?_
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, Algebra.smul_def] at hP ⊢
    intro h
    exact hP (by simpa using P.aux_sym_1014 hM (P.aux_sym_1816 hC c) h)

private theorem aux_iff_lem_1473 (hM : auxDef_6758) (hA : auxDef_4433) (hC : algHomDef_173) (E : AuxNs84 k F)
    (α : aux_sym_9762 k F → F) : α ∈ submoduleDef_21 E ↔ ∀ P : aux_sym_9762 k F, P.aux_decl_218 (-(E P)) (α P) := by
  unfold submoduleDef_21
  refine submodule_iff_lem_20 _ ?_ ?_ ?_ α
  · simp only [Set.mem_ofPred_eq, Pi.zero_apply]
    exact fun P => P.aux_sym_10205 _
  · intro a b ha hb
    simp only [Set.mem_ofPred_eq, Pi.add_apply] at ha hb ⊢
    exact fun P => hA k F P _ _ _ (ha P) (hb P)
  · intro c a ha
    simp only [Set.mem_ofPred_eq, Algebra.smul_def] at ha ⊢
    exact fun P => by simpa using P.aux_sym_1014 hM (P.aux_sym_1816 hC c) (ha P)

private theorem aux_mem_lem_464 (hM : auxDef_6758) (hA : auxDef_4433) (hC : algHomDef_173) (D : AuxNs84 k F)
    {α : aux_sym_9762 k F → F} (h : ∀ P : aux_sym_9762 k F, P.aux_decl_218 (-(D P)) (α P)) : α ∈ submoduleDef_28 k F := by
  rw [aux_iff_lem_1579 hM hA hC]
  refine D.support.finite_toSet.subset fun P hP => ?_
  simp only [Set.mem_ofPred_eq] at hP
  simp only [Finset.mem_coe, Finsupp.mem_support_iff]
  intro hD
  exact hP (by simpa [hD] using h P)

private theorem aux_mem_lem_1617 (hM : auxDef_6758) (hA : auxDef_4433) (hC : algHomDef_173) (D : AuxNs84 k F)
    {q : F} (hq : ∀ P : aux_sym_9762 k F, P.aux_decl_218 (-(D P)) q) {α : aux_sym_9762 k F → F} (hα : α ∈ submoduleDef_28 k F) :
    (fun P => q * α P) ∈ submoduleDef_28 k F := by
  rw [aux_iff_lem_1579 hM hA hC] at hα ⊢
  refine (Set.Finite.union hα D.support.finite_toSet).subset fun P hP => ?_
  simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.mem_coe, Finsupp.mem_support_iff] at hP ⊢
  by_contra h
  push Not at h
  exact hP (by simpa [h.2] using P.aux_sym_1014 hM (hq P) h.1)

private theorem aux_lem_319 (hC : algHomDef_173) (P : aux_sym_9762 k F) : P.val (1 : F) = 1 := by
  have h : ∃ c : k, P.aux_decl_218 1 (1 - algebraMap k F c) := ⟨1, Or.inl (by simp)⟩
  unfold aux_sym_9762.val
  split_ifs
  have hc := Classical.choose_spec h
  generalize Classical.choose h = c at hc ⊢
  rw [← map_one (algebraMap k F), ← map_sub] at hc
  exact (sub_eq_zero.mp (P.eq_zero_of_alg_hom_lem_28 hC hc)).symm

private theorem aux_ne_zero_lem_785 (hK : auxDef_10702) (hM : auxDef_6758) (hA : auxDef_4433) (Φ : Frame k F)
    (P : aux_sym_9762 k F) {z : F} (hz : P.aux_sym_61 z = 1) : Φ.D z ≠ 0 := by
  intro hDz
  have hx : Φ.x ≠ 0 := by
    intro h
    have h1 := Φ.hD
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  have h_step_18726 : z ≠ 0 := by
    intro h
    rw [h, P.aux_sym_210] at hz
    exact absurd hz (by norm_num)
  obtain ⟨N, hN2, h_step_21100⟩ : ∃ N : ℕ, 2 ≤ N ∧ 2 ≤ (N : ℤ) + P.aux_sym_61 Φ.x :=
    ⟨(2 - P.aux_sym_61 Φ.x).toNat + 2, by omega, by omega⟩
  have aux_sym_5848 : 2 ≤ P.aux_sym_61 (z ^ N * Φ.x) := by
    rw [hM k F P _ _ (pow_ne_zero _ h_step_18726) hx, P.aux_lem_108 hM h_step_18726, hz]
    omega
  have h_step_47014 : z + z ^ N * Φ.x ≠ 0 := by
    intro h
    rw [eq_neg_of_add_eq_zero_left h, P.aux_sym_285 hM] at hz
    omega
  have hzw : P.aux_sym_61 (z + z ^ N * Φ.x) = 1 := by
    have h1 : P.aux_decl_218 1 (z + z ^ N * Φ.x) :=
      hA k F P 1 _ _ (Or.inr hz.ge) (Or.inr (by omega))
    have h_step_48525 := (P.aux_iff_lem_967 h_step_47014).mp h1
    by_contra aux_sym_8036
    have h2 : P.aux_decl_218 2 (z + z ^ N * Φ.x - z ^ N * Φ.x) :=
      P.aux_sym_3675 hM hA (Or.inr (by omega)) (Or.inr aux_sym_5848)
    rw [add_sub_cancel_right, P.aux_iff_lem_967 h_step_18726] at h2
    omega
  have hD : Φ.D (z + z ^ N * Φ.x) = z ^ N := by
    rw [map_add, hDz, zero_add, Derivation.leibniz, Derivation.leibniz_pow, hDz, Φ.hD]
    simp
  have e1 := hK k F Φ P z hz
  have e2 := hK k F Φ P _ hzw
  rw [hDz, P.aux_sym_210] at e1
  rw [hD, P.aux_lem_108 hM h_step_18726, hz] at e2
  omega

private theorem aux_nonempty_lem_109 (hI : auxDef_4706) (h_step_51169 : auxDef_3804) : Nonempty (aux_sym_9762 k F) := by
  by_contra aux_sym_8036
  rw [not_nonempty_iff] at aux_sym_8036
  have htop : aux_sym_2217 k (0 : AuxNs84 k F) = ⊤ := by
    rw [eq_top_iff]
    intro f _
    rw [hI k F]
    intro P
    exact aux_sym_8036.elim P
  have hfin : FiniteDimensional k (⊤ : Submodule k F) := htop ▸ h_step_51169 k F 0
  have : FiniteDimensional k F := Module.Finite.equiv Submodule.topEquiv
  obtain ⟨x, hx, -⟩ := AuxNs699.aux_sym_1031 (k := k) (F := F)
  exact hx (Algebra.IsAlgebraic.isAlgebraic x)

private theorem finrank_eq_lem_23 (h_step_32482 : AuxNs266) (h_step_12387 : finrankDef_9) (h_step_28865 : linearMapFinsetSumDef_5) (hI : auxDef_4706)
    (h_step_51169 : auxDef_3804) (hRS : auxDef_2947) (hK : auxDef_10702) (hM : auxDef_6758) (hA : auxDef_4433) (hC : algHomDef_173)
    (hP : auxDef_7035) (Φ : Frame k F) (E : AuxNs84 k F) :
    finrankDef_20 k E = Module.finrank k (aux_sym_2217 k (Φ.K - E)) := by
  obtain ⟨γ, hγ⟩ := h_step_12387 k F
  have : FiniteDimensional k (aux_sym_4464 k E) := (hγ E).1
  have : FiniteDimensional k (aux_sym_2217 k (Φ.K - E)) := h_step_51169 k F _
  obtain ⟨lam, aux_sym_6910, hdiag⟩ := h_step_28865 k F Φ
  have hL : ∀ q : F, q ∈ aux_sym_2217 k (Φ.K - E) → ∀ P : aux_sym_9762 k F, P.aux_decl_218 (-((Φ.K - E) P)) q :=
    fun q hq => (hI k F _ q).mp hq
  have h_step_4225 : ∀ q : F, q ∈ aux_sym_2217 k (Φ.K - E) → ∀ a : aux_sym_9762 k F → F, ∀ P : aux_sym_9762 k F,
      P.aux_decl_218 (-(E P)) (a P) → P.aux_decl_218 (-(Φ.K P)) (q * a P) := by
    intro q hq a P ha
    have h := P.aux_sym_1014 hM (hL q hq P) ha
    rwa [Finsupp.sub_apply, show -(Φ.K P - E P) + -(E P) = -(Φ.K P) by ring] at h
  let C : aux_sym_2217 k (Φ.K - E) →ₗ[k] submoduleDef_28 k F →ₗ[k] k :=
    LinearMap.mk₂ k (fun q α => lam (fun P => (q : F) * (α : aux_sym_9762 k F → F) P))
      (fun q₁ q₂ α => by rw [← map_add]; congr 1; ext P; simp [add_mul])
      (fun c q α => by rw [← map_smul]; congr 1; ext P; simp [Algebra.smul_def, mul_assoc])
      (fun q α₁ α₂ => by rw [← map_add]; congr 1; ext P; simp [mul_add])
      (fun c q α => by rw [← map_smul]; congr 1; ext P; simp [Algebra.smul_def, mul_left_comm])
  have h_step_46426 : ∀ q α, C q α = lam (fun P => (q : F) * (α : aux_sym_9762 k F → F) P) := fun _ _ => rfl
  have aux_sym_5181 : Submodule.comap (submoduleDef_28 k F).subtype (submoduleDef_21 E ⊔ aux_decl_431 k F) ≤ LinearMap.ker C.flip := by
    intro α hα
    rw [LinearMap.mem_ker]
    ext q
    rw [LinearMap.flip_apply, h_step_46426, LinearMap.zero_apply]
    rw [Submodule.mem_comap, Submodule.mem_sup] at hα
    obtain ⟨y, hy, d, hd, h_step_33282⟩ := hα
    have hsplit : (fun P => (q : F) * (α : aux_sym_9762 k F → F) P) =
        (fun P => (q : F) * y P) + (fun P => (q : F) * d P) := by
      rw [Submodule.subtype_apply] at h_step_33282
      ext P
      rw [← h_step_33282]
      simp [mul_add]
    rw [hsplit, map_add]
    have hy' := (aux_iff_lem_1473 hM hA hC E y).mp hy
    have h1 : lam (fun P => (q : F) * y P) = 0 := by
      rw [aux_sym_6910 _ (aux_mem_lem_464 hM hA hC Φ.K fun P => h_step_4225 q q.2 y P (hy' P)) ∅
        (fun P _ => h_step_4225 q q.2 y P (hy' P)), Finset.sum_empty]
    have h2 : lam (fun P => (q : F) * d P) = 0 := by
      apply hdiag
      obtain ⟨f, rfl⟩ := hd
      exact ⟨(q : F) * f, by ext P; simp⟩
    rw [h1, h2, add_zero]
  have h_step_42838 : LinearMap.ker C.flip ≤ Submodule.comap (submoduleDef_28 k F).subtype (submoduleDef_21 E ⊔ aux_decl_431 k F) := by
    intro α hα
    rw [LinearMap.mem_ker] at hα
    have hα0 : ∀ q : aux_sym_2217 k (Φ.K - E), lam (fun P => (q : F) * (α : aux_sym_9762 k F → F) P) = 0 :=
      fun q => by rw [← h_step_46426, ← LinearMap.flip_apply, hα, LinearMap.zero_apply]
    set a : aux_sym_9762 k F → F := (α : aux_sym_9762 k F → F) with h_step_6211
    have ha : a ∈ submoduleDef_28 k F := α.2
    have hT : {P : aux_sym_9762 k F | ¬ P.aux_decl_218 (-(E P)) (a P)}.Finite := by
      refine (Set.Finite.union ((aux_iff_lem_1579 hM hA hC a).mp ha) E.support.finite_toSet).subset
        fun P hP => ?_
      simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.mem_coe, Finsupp.mem_support_iff] at hP ⊢
      by_contra h
      push Not at h
      exact hP (by simpa [h.2] using h.1)
    have hout : ∀ P ∉ hT.toFinset, P.aux_decl_218 (-(E P)) (a P) := by
      intro P hP
      by_contra h
      exact hP ((Set.Finite.mem_toFinset hT).mpr h)
    have hRE : Φ.R 1 (-E) = aux_sym_2217 k (Φ.K - E) := by
      unfold Frame.R
      rw [one_smul, sub_eq_add_neg]
    obtain ⟨f, aux_sym_3593, h_step_50096⟩ := (h_step_32482 k F Φ E hT.toFinset a).mpr (by
      intro q hq
      rw [hRE] at hq
      have h := aux_sym_6910 _ (aux_mem_lem_1617 hM hA hC _ (hL q hq) ha) hT.toFinset
        (fun P hP => h_step_4225 q hq a P (hout P hP))
      rw [hα0 ⟨q, hq⟩] at h
      rw [h]
      exact Finset.sum_congr rfl fun P _ => by rw [mul_comm])
    rw [Submodule.mem_comap, Submodule.subtype_apply, Submodule.mem_sup]
    refine ⟨a - fun _ => f, (aux_iff_lem_1473 hM hA hC E _).mpr fun P => ?_, fun _ => f, ⟨f, rfl⟩,
      sub_add_cancel _ _⟩
    rw [Pi.sub_apply]
    by_cases hP : P ∈ hT.toFinset
    · have h := P.aux_sym_7075 hM (aux_sym_3593 P hP)
      rwa [neg_sub] at h
    · exact P.aux_sym_3675 hM hA (hout P hP) (h_step_50096 P hP)
  let Ψ := (Submodule.comap (submoduleDef_28 k F).subtype (submoduleDef_21 E ⊔ aux_decl_431 k F)).liftQ C.flip aux_sym_5181
  have h_step_38437 : ∀ α q, Ψ (Submodule.Quotient.mk α) q = C q α := fun _ _ => rfl
  have hΨ : Function.Injective Ψ :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ h_step_42838)
  have hB : Function.Injective Ψ.flip := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    by_contra aux_sym_2439
    have h_step_20504 : (q : F) ≠ 0 := fun h => aux_sym_2439 (Subtype.ext h)
    obtain ⟨P⟩ := aux_nonempty_lem_109 (k := k) (F := F) hI h_step_51169
    have hz := P.aux_eq_lem_12895 hP
    have h_step_18726 : P.aux_sym_350 ≠ 0 := P.aux_ne_zero_lem_266 hP
    have hDz := aux_ne_zero_lem_785 hK hM hA Φ P hz
    let α₀ : aux_sym_9762 k F → F := fun Q => if Q = P then Φ.D P.aux_sym_350 / (P.aux_sym_350 * q) else 0
    have hα₀ : α₀ ∈ submoduleDef_28 k F := by
      rw [aux_iff_lem_1579 hM hA hC]
      refine (Set.finite_singleton P).subset fun Q hQ => ?_
      by_contra aux_sym_8036
      have hne' : Q ≠ P := Set.mem_singleton_iff.not.mp aux_sym_8036
      simp only [Set.mem_ofPred_eq, α₀, hne', ↓reduceIte] at hQ
      exact hQ (Q.aux_sym_10205 0)
    have aux_sym_1515 := LinearMap.congr_fun hq (Submodule.Quotient.mk ⟨α₀, hα₀⟩)
    rw [LinearMap.flip_apply, h_step_38437, h_step_46426, LinearMap.zero_apply] at aux_sym_1515
    have hsum := aux_sym_6910 _ (aux_mem_lem_1617 hM hA hC _ (hL q q.2) hα₀) {P} (fun Q hQ => by
      rw [Finset.mem_singleton] at hQ
      simp only [α₀, hQ, ↓reduceIte, mul_zero]
      exact Q.aux_sym_10205 _)
    rw [Finset.sum_singleton] at hsum
    have hqa : (q : F) * α₀ P = Φ.D P.aux_sym_350 / P.aux_sym_350 := by
      simp only [α₀, ↓reduceIte]
      field_simp
    have aux_sym_1561 : P.aux_decl_218 (-(Φ.K P) - 1) (Φ.D P.aux_sym_350 / P.aux_sym_350) := by
      right
      rw [P.aux_eq_lem_10546 hM hDz h_step_18726, hz, hK k F Φ P _ hz]
      omega
    have aux_sym_3753 : Φ.D P.aux_sym_350 / P.aux_sym_350 * P.aux_sym_350 / Φ.D P.aux_sym_350 = 1 := by
      field_simp
    rw [hqa, hRS k F Φ P _ _ hz aux_sym_1561, aux_sym_3753, aux_lem_319 hC P] at hsum
    exact one_ne_zero (hsum.symm.trans aux_sym_1515)
  have h1 := LinearMap.finrank_le_finrank_of_injective hΨ
  have h2 := LinearMap.finrank_le_finrank_of_injective hB
  have e1 : Module.finrank k (aux_sym_2217 k (Φ.K - E) →ₗ[k] k) = Module.finrank k (aux_sym_2217 k (Φ.K - E)) :=
    Subspace.dual_finrank_eq
  have e2 : Module.finrank k (aux_sym_4464 k E →ₗ[k] k) = Module.finrank k (aux_sym_4464 k E) :=
    Subspace.dual_finrank_eq
  unfold finrankDef_20
  exact le_antisymm (h1.trans e1.le) (h2.trans e2.le)

theorem aux_lem_5442 : auxDef_1723 := by
  intro h_step_32482 h_step_12387 h_step_28865 hI h_step_51169 h_step_16696 h_step_23890 hRS hK h_step_5623 hM hA hC h_step_49058 hP k F _ _ _ _ Φ E
  exact finrank_eq_lem_23 h_step_32482 h_step_12387 h_step_28865 hI h_step_51169 hRS hK hM hA hC hP Φ E

end aux_sym_5167.AuxNs6291
