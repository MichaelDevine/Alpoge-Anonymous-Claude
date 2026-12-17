import Proofs.General.AuxDefs37

noncomputable section

namespace aux_sym_5167.AuxNs2369.AuxNs409



namespace AuxStruct20
open AlgebraicGeometry CategoryTheory AuxStruct314 TopologicalSpace

lemma aux_lem_30504 (Φ : AuxStruct314) : NoetherianSpace Φ.T := by
  have : IsLocallyNoetherian Φ.T := LocallyOfFiniteType.isLocallyNoetherian Φ.b
  have : CompactSpace Φ.T := QuasiCompact.compactSpace_of_compactSpace Φ.b
  have : IsNoetherian Φ.T := {}
  infer_instance

lemma compact_lem_5 (Φ : AuxStruct314) : CompactSpace Φ.X := by
  have : CompactSpace Φ.T := QuasiCompact.compactSpace_of_compactSpace Φ.b
  exact QuasiCompact.compactSpace_of_compactSpace Φ.π

lemma aux_sym_3634 {X : Scheme.{0}} {U : X.Opens} (hU : IsAffineOpen U) (x : Γ(X, U))
    (s : Set Γ(X, U)) (h : ∀ z ∈ X.basicOpen x, ∃ b ∈ s, z ∈ X.basicOpen b) :
    x ∈ (Ideal.span s).radical := by
  rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
  rintro p ⟨hp, hpp⟩
  by_contra hx
  let q : Spec Γ(X, U) := (⟨p, hpp⟩ : PrimeSpectrum Γ(X, U))
  have hq : q ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen x := by
    rw [hU.fromSpec_preimage_basicOpen]; exact hx
  obtain ⟨b, hb, hz⟩ := h _ hq
  have hq' : q ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen b := hz
  rw [hU.fromSpec_preimage_basicOpen] at hq'
  exact hq' (hp (Ideal.subset_span hb))

lemma aux_eq_lem_9268 (hS : AuxNs4564) (hC : auxDef_7615) (Φ : AuxStruct314) (χ : Φ.AuxStruct121) :
    ∃ P : Φ.AuxNs4935, P.U = χ.U := by
  have : NoetherianSpace Φ.T := aux_lem_30504 Φ
  have hft : Algebra.FiniteType χ.A χ.B := by
    obtain ⟨n, P, -⟩ := χ.fld_2489
    exact P.toGenerators.finiteType
  obtain ⟨n, u, hu, aux_sym_5952⟩ := hS _ _ χ.δ hft χ.nodal
  have hmem : ∀ b ∈ Ideal.span (Set.range χ.δ),
      ∃ c : Fin n → χ.B, ∑ l, c l * χ.δ (u l) = b := by
    intro b hb
    rw [← aux_sym_5952] at hb
    exact Ideal.mem_span_range_iff_exists_fun.mp hb
  choose γ hγ using fun l => hmem _ (hu l)
  let S : Set Φ.T := {τ | Φ.auxDef_13980 τ}
  have hSo : IsOpen S := (hC Φ).2.1
  let G : Set χ.A := {a | (Φ.T.basicOpen (U := χ.V) a : Set Φ.T) ⊆ S ∧
    algebraMap χ.A χ.B a ∈ Ideal.span (Set.range χ.δ)}
  have hcov : S ∩ χ.V ⊆ ⋃ a ∈ G, (Φ.T.basicOpen (U := χ.V) a : Set Φ.T) := by
    rintro τ ⟨h_step_24743, h_step_34913⟩
    obtain ⟨f, hf, hτ⟩ :=
      χ.fld_774.exists_basicOpen_le (V := χ.V ⊓ ⟨S, hSo⟩) ⟨τ, h_step_34913, h_step_24743⟩ h_step_34913
    have aux_sym_3593 : (Φ.T.basicOpen f : Set Φ.T) ⊆ S := fun t ht => (hf ht).2
    have h_step_3470 : algebraMap χ.A χ.B f ∈ (Ideal.span (Set.range χ.δ)).radical := by
      apply aux_sym_3634 χ.affine
      intro z hz
      change z ∈ Φ.X.basicOpen (Φ.π.appLE χ.V χ.U χ.le f) at hz
      rw [Scheme.basicOpen_appLE] at hz
      obtain ⟨h_step_25586, hzf⟩ := hz
      have aux_sym_4595 : Φ.auxDef_118 z := aux_sym_3593 hzf z rfl
      obtain ⟨b, hb⟩ := ((hC Φ).2.2 χ z h_step_25586).mp aux_sym_4595
      exact ⟨_, ⟨b, rfl⟩, hb⟩
    obtain ⟨k, hk⟩ := h_step_3470
    refine Set.mem_biUnion (x := f ^ (k + 1)) ⟨?_, ?_⟩ ?_
    · rw [Scheme.basicOpen_pow _ _ k.succ_pos]; exact aux_sym_3593
    · convert Ideal.mul_mem_right (algebraMap χ.A χ.B f) _ hk using 1
      exact (map_pow (algebraMap χ.A χ.B) f (k + 1)).trans (pow_succ _ _)
    · rw [Scheme.basicOpen_pow _ _ k.succ_pos]; exact hτ
  obtain ⟨g, h_step_47354, hgf, aux_sym_8786⟩ := (NoetherianSpace.isCompact (S ∩ χ.V)).elim_finite_subcover_image
    (fun a _ => (Φ.T.basicOpen (U := χ.V) a).isOpen) hcov
  have h_step_25680 : ∀ a : χ.A, ∃ c : Fin n → χ.B,
      a ∈ G → ∑ l, c l * χ.δ (u l) = algebraMap χ.A χ.B a := by
    intro a
    by_cases ha : a ∈ G
    · obtain ⟨c, hc⟩ := hmem _ ha.2
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => (ha h).elim⟩
  choose h hh using h_step_25680
  refine ⟨{
    toAuxStruct121 := χ
    n := n
    u := u
    γ := γ
    g := g
    h := h
    finite := hgf
    eq := fun l => (hγ l).symm
    eq' := fun a ha => (hh a (h_step_47354 ha)).symm
    smooth := ?_ }, rfl⟩
  intro τ hτ
  constructor
  · intro hs
    obtain ⟨a, ha, h_step_1968⟩ := Set.mem_iUnion₂.mp (aux_sym_8786 ⟨hs, hτ⟩)
    exact ⟨a, ha, h_step_1968⟩
  · rintro ⟨a, ha, h_step_1968⟩
    exact (h_step_47354 ha).1 h_step_1968

end AuxStruct20

theorem aux_lem_28987 : auxDef_897 := by
  intro _ hS hC Φ
  have := AuxStruct20.compact_lem_5 Φ
  have hP : ∀ y : Φ.X, ∃ P : Φ.AuxNs4935, y ∈ P.U := by
    intro y
    obtain ⟨χ, hy⟩ := Φ.aux_lem_7012 y
    obtain ⟨P, hP⟩ := AuxStruct20.aux_eq_lem_9268 hS hC Φ χ
    exact ⟨P, hP ▸ hy⟩
  choose P hP using hP
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun y => ((P y).U : Set Φ.X))
    (fun y => (P y).U.isOpen) (fun y _ => Set.mem_iUnion.mpr ⟨y, hP y⟩)
  refine ⟨t.card, fun j => P (t.equivFin.symm j), eq_top_iff.mpr fun z _ => ?_⟩
  obtain ⟨i, hi, hz⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ z))
  rw [TopologicalSpace.Opens.mem_iSup]
  exact ⟨t.equivFin ⟨i, hi⟩, by simpa using hz⟩

end aux_sym_5167.AuxNs2369.AuxNs409
