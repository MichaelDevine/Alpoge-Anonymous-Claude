import Proofs.Derivation.DerivationAlgHomSubringNeZero

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs4657.AuxNs4049

open aux_sym_5167.AuxNs6291

section Ext

variable {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F] [Field k'] [Field F']
  [Algebra k' F']

omit [AuxNs699 k F] in
theorem iff_of_ring_hom_lem_25 (j : F →+* F') (P : aux_sym_9762 k F) (P' : aux_sym_9762 k' F')
    (hP : ∀ f, P'.aux_sym_61 (j f) = P.aux_sym_61 f) (n : ℤ) (f : F) : P'.aux_decl_218 n (j f) ↔ P.aux_decl_218 n f := by
  unfold aux_sym_9762.aux_decl_218
  rw [hP, map_eq_zero_iff j j.injective]

theorem eq_of_ring_hom_alg_hom_lem_15 [AuxNs699 k' F'] (hL : AuxNs2638) (i : k →+* k') (j : F →+* F')
    (hc : ∀ c, j (algebraMap k F c) = algebraMap k' F' (i c)) (P : aux_sym_9762 k F) (P' : aux_sym_9762 k' F')
    (hP : ∀ f, P'.aux_sym_61 (j f) = P.aux_sym_61 f) {z : F} (hz : P.aux_sym_61 z = 1) (f : F) (l : ℤ) :
    P'.aux_decl_4 (j z) l (j f) = i (P.aux_decl_4 z l f) := by
  by_cases hl : l < P.aux_sym_61 f
  · have hl' : l < P'.aux_sym_61 (j f) := by rwa [hP]
    simp [aux_sym_9762.aux_decl_4, hl, hl']
  have hz' : P'.aux_sym_61 (j z) = 1 := by rw [hP, hz]
  have he := congrArg j (alg_hom_finset_eq_lem P hz f ((l - P.aux_sym_61 f).toNat + 1))
  simp only [map_add, map_sum, map_mul, map_zpow₀, hc] at he
  have hg := (iff_of_ring_hom_lem_25 j P P' hP 0 _).mpr (aux_lem_12546 hL P hz f ((l - P.aux_sym_61 f).toNat + 1))
  exact (hL.fld_1145 k' F' P' (j z) (j f) _ (P.aux_sym_61 f) _ (fun l => i (P.aux_decl_4 z l f)) hz' hg
    (by omega) he).2 l (by simp only [Finset.mem_Ico]; omega)

end Ext

theorem aux_sym_9545 (hL : AuxNs2638) (hA : derivationLinIndepRingHomDef) (hB : ringHomDef_128) : derivationRingHomDef_10 := by
  intro k F k' F' _ _ _ _ _ _ _ _ i j hE d a d' a' hl hl' hc
  obtain ⟨h_step_30410, -, -, -, aux_sym_7039, hex, -, -⟩ := hA k F k' F' i j hE
  have hgen : ∀ P' : aux_sym_9762 k' F', (∀ f, P'.aux_decl_218 0 (j f)) → ∀ z, P'.aux_sym_61 z = 1 → P'.aux_decl_218 0 (a' z) := by
    intro P' hP' z hz
    refine of_derivation_subring_lem hL P' d' a' hl' (Algebra.adjoin k' (Set.range j)).toSubring ?_ ?_ ?_ hz
    · intro f hf
      refine Algebra.adjoin_induction (p := fun x _ => a' x ∈ Algebra.adjoin k' (Set.range j))
        ?_ ?_ ?_ ?_ hf
      · rintro _ ⟨g, rfl⟩
        rw [hc]
        exact Algebra.subset_adjoin ⟨a g, rfl⟩
      · intro c
        rw [hl' c]
        exact Subalgebra.algebraMap_mem _ _
      · intro x y _ _ hx hy
        rw [map_add]
        exact add_mem hx hy
      · intro x y hx hy hx' hy'
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        exact add_mem (mul_mem hx hy') (mul_mem hy hx')
    · intro f hf
      refine (hL.aux_sym_1768 k' F' P' f).mp ?_
      refine Algebra.adjoin_induction (p := fun x _ => x ∈ P'.R) ?_ ?_ ?_ ?_ hf
      · rintro _ ⟨g, rfl⟩
        exact (hL.aux_sym_1768 k' F' P' _).mpr (hP' g)
      · exact P'.alg_hom_fld_13
      · intro x y _ _ hx hy
        exact add_mem hx hy
      · intro x y _ _ hx hy
        exact mul_mem hx hy
    · intro y
      have hy : y ∈ IntermediateField.adjoin k' (Set.range j) := by rw [hE.gen]; trivial
      exact IntermediateField.mem_adjoin_iff_div.mp hy
  refine ⟨⟨fun hF P' => ?_, fun hF' P => ?_⟩, ?_⟩
  · rcases aux_sym_7039 P' with ⟨P, hP⟩ | hg
    · have hz := P.aux_eq_lem_12895 hL.fld_1474
      have hz' : P'.aux_sym_61 (j P.aux_sym_350) = 1 := by rw [hP, hz]
      have h1 : P'.aux_decl_218 0 (a' (j P.aux_sym_350)) := by
        rw [hc]
        exact (iff_of_ring_hom_lem_25 j P P' hP 0 _).mpr (hF P)
      exact aux_sym_10934 hL P' d' a' hl' hz' (P'.aux_eq_lem_12895 hL.fld_1474) h1
    · exact hgen P' hg _ (P'.aux_eq_lem_12895 hL.fld_1474)
  · obtain ⟨P', hP', -⟩ := hex P
    have hz' : P'.aux_sym_61 (j P.aux_sym_350) = 1 := by rw [hP', P.aux_eq_lem_12895 hL.fld_1474]
    have h1 := aux_sym_10934 hL P' d' a' hl' (P'.aux_eq_lem_12895 hL.fld_1474) hz' (hF' P')
    rw [hc] at h1
    exact (iff_of_ring_hom_lem_25 j P P' hP' 0 _).mp h1
  intro X X' hx q hq
  obtain ⟨X'', hx'', h_step_24322, hR''⟩ := hB k F k' F' i j hE X
  have h_step_26865 : X' = X'' := by
    have hD := hL.fld_949 k' F' X''.D X'.D X''.x X''.hD
    rw [hx'', ← hx, X'.hD, one_smul] at hD
    have hxx : X'.x = X''.x := by rw [hx, hx'']
    cases X'
    cases X''
    simp only [Frame.mk.injEq]
    exact ⟨hxx, hD⟩
  subst h_step_26865
  have hq' : j q ∈ X'.R 2 0 := by
    rw [hR'' 2]
    exact Submodule.subset_span ⟨q, hq, rfl⟩
  let φ : aux_sym_9762 k F → aux_sym_9762 k' F' := fun P => (hex P).exists.choose
  have hφ : ∀ P f, (φ P).aux_sym_61 (j f) = P.aux_sym_61 f := fun P => (hex P).exists.choose_spec
  have hinj : Function.Injective φ := by
    intro P Q h
    have hPQ : ∀ f, P.aux_sym_61 f = Q.aux_sym_61 f := fun f => by rw [← hφ P f, ← hφ Q f, h]
    apply aux_sym_9762.aux_eq_lem_15170
    ext f
    rw [hL.aux_sym_1768 k F P f, hL.aux_sym_1768 k F Q f]
    unfold aux_sym_9762.aux_decl_218
    rw [hPQ]
  have hsub : ∀ P' ∈ Function.support
      (fun P' : aux_sym_9762 k' F' => X'.aux_sym_81 P' (j q * a' P'.aux_sym_350 / X'.D P'.aux_sym_350)),
      P' ∈ Set.range φ := by
    intro P' aux_sym_8036
    rcases aux_sym_7039 P' with ⟨P, hP⟩ | hg
    · exact ⟨P, (hex P).unique (hφ P) hP⟩
    · exact absurd (aux_eq_zero_lem_88 hL X' a' hq' P' (P'.aux_eq_lem_12895 hL.fld_1474)
        (hgen P' hg _ (P'.aux_eq_lem_12895 hL.fld_1474))) aux_sym_8036
  have h_step_12338 : ∀ P : aux_sym_9762 k F, X'.aux_sym_81 (φ P) (j q * a' (φ P).aux_sym_350 / X'.D (φ P).aux_sym_350) =
      i (X.aux_sym_81 P (q * a P.aux_sym_350 / X.D P.aux_sym_350)) := by
    intro P
    have hz := P.aux_eq_lem_12895 hL.fld_1474
    have hw : (φ P).aux_sym_61 (j P.aux_sym_350) = 1 := by rw [hφ, hz]
    have hz' := (φ P).aux_eq_lem_12895 hL.fld_1474
    rw [eq_of_derivation_lem_395 hL X' d' a' hl' hq' (φ P) hz' hw]
    unfold Frame.aux_sym_81
    rw [hL.fld_775 k' F' X' (φ P) _ _ _ hz' hw, hc, h_step_24322, ← map_mul, ← map_div₀, ← map_div₀]
    exact eq_of_ring_hom_alg_hom_lem_15 hL i j hE.comm P (φ P) (hφ P) hz _ _
  unfold aux_sym_1211
  rw [← finsum_mem_univ, finsum_mem_inter_support_eq' _ Set.univ (Set.range φ)
    (fun P' hP' => ⟨fun _ => hsub P' hP', fun _ => trivial⟩), finsum_mem_range hinj,
    finsum_congr h_step_12338]
  exact (i.toAddMonoidHom.map_finsum_of_injective i.injective _).symm

end aux_sym_5167.AuxNs6291.AuxNs4657.AuxNs4049

namespace aux_sym_5167.AuxNs6291.AuxNs4657

theorem aux_lem_27060 : auxDef_10793 := fun hL hA hB => AuxNs4049.aux_sym_9545 hL hA hB

end aux_sym_5167.AuxNs6291.AuxNs4657
