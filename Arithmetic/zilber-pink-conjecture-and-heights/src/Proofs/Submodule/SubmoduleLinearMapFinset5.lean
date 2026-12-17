import Proofs.Polynomial.PolyMatrixTrace12
import Proofs.Matrix.MatrixTraceFinrankEq3

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3199.aux_sym_9640
open LieAlgebra LieModule Module

section
variable {F L : Type} [Field F] [CharZero F] [IsAlgClosed F] [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
  [IsKilling F L]

def aux_sym_9152 (H : LieSubalgebra F L) [H.IsCartanSubalgebra] (K : LieSubalgebra F L) : Set (H → F) :=
  {χ | ∃ e ∈ rootSpace H χ, e ≠ 0 ∧ e ∈ K}
variable {H : LieSubalgebra F L} [H.IsCartanSubalgebra] {K : LieSubalgebra F L}

theorem aux_sym_62 {α : Weight F H L} (z : α.IsNonZero) (h : ⇑α ∈ aux_sym_9152 H K) : ∀ a ∈ rootSpace H α, a ∈ K := by
  obtain ⟨e, e1, e0, eK⟩ := h
  intro a ha
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨e, e1⟩ : rootSpace H α) (fun h => e0 (congrArg Subtype.val h))).1
    (IsKilling.finrank_rootSpace_eq_one α z) ⟨a, ha⟩
  have : c • e = a := congrArg Subtype.val hc
  exact this ▸ K.smul_mem c eK

theorem aux_sym_191 [IsKilling F K] (le : H ≤ K) {χ : H → F} (h : χ ∈ aux_sym_9152 H K) : -χ ∈ aux_sym_9152 H K := by
  obtain ⟨e, e1, e0, eK⟩ := h
  by_contra n
  let N : LieSubmodule F H L := { K.toSubmodule with lie_mem := fun {h _} hy => K.lie_mem (le h.2) hy }
  have k : ∀ x ∈ N, ∃ hx : x ∈ K, killingForm F K ⟨e, eK⟩ ⟨x, hx⟩ = 0 := by
    intro x hx
    rw [eq_iSup_inf_genWeightSpace (N := N)] at hx
    refine LieSubmodule.iSup_induction _ (motive := fun x => ∃ hx : x ∈ K, killingForm F K ⟨e, eK⟩ ⟨x, hx⟩ = 0) hx
      (fun β y hy => ?_) ⟨K.zero_mem, map_zero _⟩ ?_
    · obtain ⟨aux_sym_5154, h_step_43599⟩ := (LieSubmodule.mem_inf _ _ _).1 hy
      refine ⟨aux_sym_5154, by_contra fun c => n ⟨y, ?_, ?_, aux_sym_5154⟩⟩
      · have : -χ = β := funext fun h => by
          have i := traceForm_apply_lie_apply' F K K ⟨h, le h.2⟩ ⟨e, eK⟩ ⟨y, aux_sym_5154⟩
          rw [show ⁅(⟨h, le h.2⟩ : K), (⟨e, eK⟩ : K)⁆ = χ h • (⟨e, eK⟩ : K) from
              Subtype.ext (IsKilling.lie_eq_smul_of_mem_rootSpace e1 h),
            show ⁅(⟨h, le h.2⟩ : K), (⟨y, aux_sym_5154⟩ : K)⁆ = β h • (⟨y, aux_sym_5154⟩ : K) from
              Subtype.ext (IsKilling.lie_eq_smul_of_mem_rootSpace h_step_43599 h),
            map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at i
          exact mul_right_cancel₀ c (by rw [Pi.neg_apply]; linear_combination -i)
        rw [this]; exact h_step_43599
      · rintro rfl; exact c (map_zero _)
    · rintro a b ⟨a1, a2⟩ ⟨aux_sym_8407, aux_sym_6691⟩
      exact ⟨K.add_mem a1 aux_sym_8407, (map_add _ (⟨a, a1⟩ : K) ⟨b, aux_sym_8407⟩).trans (by rw [a2, aux_sym_6691, add_zero])⟩
  have : (⟨e, eK⟩ : K) ∈ LinearMap.ker (killingForm F K) := LinearMap.ext fun x => (k x.1 x.2).snd
  rw [IsKilling.ker_killingForm_eq_bot] at this
  exact e0 (congrArg Subtype.val ((Submodule.mem_bot F).1 this))

theorem top [IsKilling F K] (le : H ≤ K) (q : ∀ α : Weight F H L, ⇑α ∈ AddSubgroup.closure (aux_sym_9152 H K)) (x : L) : x ∈ K := by
  classical
  let P := IsKilling.rootSystem H
  let S : Set H.root := {i | ⇑i.1 ∈ aux_sym_9152 H K}
  have g : ∀ χ ∈ aux_sym_9152 H K, ∃ l : List H.root, (∀ j ∈ l, j ∈ S) ∧ ⇑(l.map P.root).sum = χ := fun χ h => by
    by_cases z : χ = 0
    · exact ⟨[], by simp, z.symm⟩
    · have nb : genWeightSpace L χ ≠ ⊥ := by
        obtain ⟨e, e1, e0, -⟩ := h
        intro b
        rw [rootSpace, b] at e1
        exact e0 ((LieSubmodule.mem_bot _).1 e1)
      refine ⟨[⟨⟨χ, nb⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, z⟩⟩], fun j hj => ?_, ?_⟩
      · rw [List.mem_singleton.1 hj]; exact h
      · rw [List.map_singleton, List.sum_singleton]; rfl
  have aux_sym_2767 : ∀ χ ∈ AddSubgroup.closure (aux_sym_9152 H K), ∃ l : List H.root, (∀ j ∈ l, j ∈ S) ∧ ⇑(l.map P.root).sum = χ := by
    intro χ h
    induction h using AddSubgroup.closure_induction'' with
    | mem a h => exact g a h
    | neg_mem a h => exact g _ (aux_sym_191 le h)
    | zero => exact ⟨[], by simp, rfl⟩
    | add a b _ _ ha hb =>
      obtain ⟨l, l1, rfl⟩ := ha
      obtain ⟨m, m1, rfl⟩ := hb
      exact ⟨l ++ m, fun j hj => (List.mem_append.1 hj).elim (l1 j) (m1 j), by rw [List.map_append, List.sum_append]; rfl⟩
  have all : ∀ i, i ∈ S := fun i => by
    obtain ⟨l, l1, aux_sym_1247⟩ := aux_sym_2767 _ (q i.1)
    refine list_sum_eq_lem_3 P S (fun i hi k e => ?_) (fun i hi j hj k e => ?_) l l1 i (DFunLike.coe_injective aux_sym_1247.symm)
    · have : ⇑k.1 = -⇑i.1 := congrArg DFunLike.coe e
      show ⇑k.1 ∈ aux_sym_9152 H K
      rw [this]; exact aux_sym_191 le hi
    · have e' : ⇑k.1 = ⇑i.1 + ⇑j.1 := congrArg DFunLike.coe e
      obtain ⟨a, a1, b, aux_sym_8407, n⟩ := IsKilling.exists_mem_rootSpace_lie_ne_zero (β := j.1) (H.isNonZero_coe_root i)
        (e' ▸ k.1.genWeightSpace_ne_bot)
      show ⇑k.1 ∈ aux_sym_9152 H K
      rw [e']
      exact ⟨_, lie_mem_genWeightSpace_of_mem_genWeightSpace a1 aux_sym_8407, n,
        K.lie_mem (aux_sym_62 (H.isNonZero_coe_root i) hi a a1) (aux_sym_62 (H.isNonZero_coe_root j) hj b aux_sym_8407)⟩
  have hx : x ∈ (⊤ : LieSubmodule F H L) := trivial
  rw [← iSup_genWeightSpace_eq_top' F H L] at hx
  refine LieSubmodule.iSup_induction _ (motive := fun x => x ∈ K) hx (fun α y hy => ?_) K.zero_mem fun _ _ => K.add_mem
  by_cases z : α.IsNonZero
  · exact aux_sym_62 z (all ⟨α, Finset.mem_filter.2 ⟨Finset.mem_univ _, z⟩⟩) y hy
  · have : y ∈ rootSpace H 0 := (show ⇑α = 0 from not_not.1 z) ▸ hy
    rw [rootSpace_zero_eq] at this
    exact le this
end

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
theorem aux_lem_28417 : matrixSubmoduleSubgroupDef := by
  intro F ι _ _ _ _ _ 𝔱 𝔥 𝔫 𝔲 Γ hu h1 h2 h3 h4 h5 aux_sym_10106 hΓ ho
  haveI aux_sym_3546 := of_matrix_submodule_lem_4 W.aux_sym_4088 F ι 𝔱 𝔥 𝔫 𝔲 Γ hu h1 h2 h3 h5 aux_sym_10106 (fun γ g => (hΓ γ g).2) ho
  haveI := of_matrix_submodule_lem_7 W.aux_sym_4088 F ι 𝔱 𝔥 𝔫 𝔲 Γ hu h1 h2 h3 h4 h5 aux_sym_10106 (fun γ g => (hΓ γ g).1) ho
  haveI := of_matrix_submodule_lem_9 (h1.trans h2) h4 h5
  haveI := isKilling_of_equiv (LieSubalgebra.equivOfLe h2)
  refine ⟨le_antisymm h2 fun x hx => (LieSubalgebra.mem_ofLe h2 ⟨x, hx⟩).1 (top (H := matrixComapDef_2 𝔱 𝔫)
    (fun a ha => (LieSubalgebra.mem_ofLe h2 a).2 (h1 ha)) (fun α => AddSubgroup.closure_mono ?_ (mem_of_matrix_lem_19 𝔱 𝔫 𝔥
      (fun μ x hx => eq_of_matrix_submodule_lem_11 Γ (fun γ g => (hΓ γ g).1) ho (mem_of_matrix_lem_53 𝔱 𝔫 𝔥 h1 h2 μ) (matrix_lem_131 𝔱 𝔫 _) x (h3 hx)) α)) _), aux_sym_3546⟩
  rintro χ ⟨e, e1, e0, e2⟩
  exact ⟨e, e1, e0, (LieSubalgebra.mem_ofLe h2 e).2 e2⟩

end aux_sym_6671.aux_sym_3199.aux_sym_9640
