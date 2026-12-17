import Proofs.General.AuxLemmas303

open aux_sym_5167.V.aux_sym_956

namespace aux_sym_5167.AuxNs5459

namespace IdealFinsetNs

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem aux_lem_32058 (Y : AuxNs400 k K) (b : Fin (Y.M + 1)) :
    IsNoetherianRing (Y.aux_sym_7565 b) := by
  classical
  refine isNoetherianRing_of_fg ⟨(Set.finite_range fun i => Y.x i / Y.x b).toFinset, ?_⟩
  simp [AuxNs400.aux_sym_7565]

theorem aux_eq_lem_1615 (Y : AuxNs400 k K) (J : ∀ b, Ideal (Y.aux_sym_7565 b)) {b c : Fin (Y.M + 1)}
    {s : Y.aux_sym_7565 b} {e E : ℕ} (he : e ≤ E) {s' : Y.aux_sym_7565 c} (hs' : s' ∈ J c)
    (aux_sym_1515 : (s' : K) = s * (Y.x b / Y.x c) ^ e) :
    ∃ y : Y.aux_sym_7565 c, y ∈ J c ∧ (y : K) = s * Y.x b ^ E / Y.x c ^ E := by
  let u : Y.aux_sym_7565 c := ⟨Y.x b / Y.x c, Algebra.subset_adjoin ⟨b, rfl⟩⟩
  refine ⟨s' * u ^ (E - e), Ideal.mul_mem_right _ _ hs', ?_⟩
  have hu : (u : K) = Y.x b / Y.x c := rfl
  rw [mul_div_assoc, ← div_pow]
  push_cast
  rw [aux_sym_1515, hu, mul_assoc, ← pow_add, Nat.add_sub_cancel' he]

end IdealFinsetNs

open IdealFinsetNs in
theorem aux_lem_8391 : idealDef_52 := by
  intro k K _ _ _ Y J aux_sym_5952
  classical
  have hfg : ∀ b, (J b).FG := fun b =>
    haveI := aux_lem_32058 Y b
    IsNoetherian.noetherian (J b)
  choose S hS using hfg
  let ι := Σ b : Fin (Y.M + 1), (S b : Set (Y.aux_sym_7565 b))
  have hmem : ∀ i : ι, (i.2 : Y.aux_sym_7565 i.1) ∈ J i.1 := fun i => hS i.1 ▸ Ideal.subset_span i.2.2
  choose e a' ha' aux_sym_1515 using fun (i : ι) c => aux_sym_5952 i.1 c i.2 (hmem i)
  let E := Finset.univ.sup fun p : ι × Fin (Y.M + 1) => e p.1 p.2
  have he : ∀ i c, e i c ≤ E := fun i c =>
    Finset.le_sup (f := fun p : ι × Fin (Y.M + 1) => e p.1 p.2) (Finset.mem_univ (i, c))
  let G : ι → K := fun i => ((i.2 : Y.aux_sym_7565 i.1) : K) * Y.x i.1 ^ E
  choose y hy hyv using fun (i : ι) c => aux_eq_lem_1615 Y J (he i c) (ha' i c) (aux_sym_1515 i c)
  let eqv := Fintype.equivFin ι
  refine ⟨Fintype.card ι, E, fun l => G (eqv.symm l), fun c l => y (eqv.symm l) c,
    fun c => ⟨fun l => hyv _ _, le_antisymm ?_ ?_⟩⟩
  · rw [← hS c, Ideal.span_le]
    intro s hs
    have aux_sym_6294 : y ⟨c, ⟨s, hs⟩⟩ c = s := Subtype.ext <| by
      rw [hyv]
      exact mul_div_cancel_right₀ _ (pow_ne_zero _ (Y.x_ne c))
    refine Ideal.subset_span ⟨eqv ⟨c, ⟨s, hs⟩⟩, ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact aux_sym_6294
  · rw [Ideal.span_le]
    rintro _ ⟨l, rfl⟩
    exact hy _ _

end aux_sym_5167.AuxNs5459
