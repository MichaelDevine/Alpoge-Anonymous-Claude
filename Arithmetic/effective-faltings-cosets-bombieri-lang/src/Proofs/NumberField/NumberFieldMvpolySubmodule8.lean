module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldKaehler5
public import Proofs.Scheme.SchemeSheafNumberField7

@[expose] public section

noncomputable section

namespace aux_sym_5167.V.aux_sym_956

open AlgebraicGeometry NumberField Module MvPolynomial aux_sym_5167.V.aux_sym_7037 AuxNs4306

private theorem aux_sym_6714 {g g' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : aux_sym_388 g P)
    (hg : g ≤ g') : aux_sym_388 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem aux_sym_3880 {g g' : ℕ} {τ K : Type} [CommRing K] {w : τ → K} {x : K}
    (h : AuxNs6360 g w x) (hg : g ≤ g') : AuxNs6360 g' w x := by
  obtain ⟨a, b, ha, hb, aux_sym_8036, hab⟩ := h
  exact ⟨a, b, aux_sym_6714 ha hg, aux_sym_6714 hb hg, aux_sym_8036, hab⟩

private theorem aux_sym_10705 {g g' : ℕ} {τ K : Type} [CommRing K] {w : τ → K} {x : K}
    (h : aux_sym_9536 g w x) (hg : g ≤ g') : aux_sym_9536 g' w x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, aux_sym_6714 hb hg, hz⟩

private theorem aux_lem_13398 {σ : Type} (P : MvPolynomial σ ℤ) : ∃ g, aux_sym_388 g P := by
  refine ⟨P.totalDegree + ∑ a ∈ P.support, (P.coeff a).natAbs, by omega, ?_⟩
  calc ∑ a ∈ P.support, (P.coeff a).natAbs ≤ P.totalDegree + ∑ a ∈ P.support, (P.coeff a).natAbs :=
        Nat.le_add_left _ _
    _ ≤ 2 ^ (P.totalDegree + ∑ a ∈ P.support, (P.coeff a).natAbs) := Nat.lt_two_pow_self.le


private theorem eq_of_submodule_lem_27 {K Ω : Type*} [Field K] [AddCommGroup Ω] [Module K Ω]
    {n : ℕ} (v : Fin n → Ω) (aux_sym_6589 : Submodule.span K (Set.range v) = ⊤) (ω : ⋀[K]^n Ω) :
    ∃ f : K, ω = f • exteriorPower.ιMulti K n v := by
  have h_step_26873 := exteriorPower.ιMulti_family_span_of_span (n := n) K aux_sym_6589
  have hsub : Set.range (exteriorPower.ιMulti_family K n v) ⊆
      {exteriorPower.ιMulti K n v} := by
    rintro x ⟨s, rfl⟩
    rw [Set.mem_singleton_iff, exteriorPower.ιMulti_family]
    congr 1
    have aux_sym_8526 := (Set.powersetCard.ofFinEmbEquiv.symm s).strictMono.eq_id
    rw [aux_sym_8526]
    rfl
  have hmem : ω ∈ Submodule.span K {exteriorPower.ιMulti K n v} := by
    have := Submodule.span_mono (R := K) hsub
    rw [h_step_26873, top_le_iff] at this
    rw [this]
    exact Submodule.mem_top
  obtain ⟨f, hf⟩ := Submodule.mem_span_singleton.mp hmem
  exact ⟨f, hf.symm⟩


theorem aux_lem_32938 : auxDef_1564 := by
  intro h_step_49761 h_step_11496 _ h_step_5293 h_step_33053 k _ _ V D hD N ω
  obtain ⟨d⟩ := h_step_49761 k V D hD
  obtain ⟨T, hind, halg, h_step_26873⟩ := kaehler_submodule_eq_of_intermediate_field_lem h_step_11496 V d.θ d.intermediate_field_fld
  obtain ⟨t, u, hu⟩ := exists_of_sheaf_number_field_lem h_step_5293 h_step_33053 V D hD
  choose gb hgb using halg
  choose aux_sym_9835 hgu using fun l => aux_exists_lem_41 d.intermediate_field_fld (u l)
  choose f hf using fun i => eq_of_submodule_lem_27 _ h_step_26873 (ω i)
  choose aux_sym_4045 hgf using fun i => aux_exists_lem_41 d.intermediate_field_fld (f i)
  choose gp hgp using fun j => aux_lem_13398 (d.g j)
  have aux_sym_1767 {n : ℕ} (c : Fin n → ℕ) (i : Fin n) : c i ≤ ∑ j, c j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  refine ⟨(2 * V.M + 1) + d.r + N + t + ∑ b, gb b + ∑ l, aux_sym_9835 l + ∑ i, aux_sym_4045 i + ∑ j, gp j, d, T,
    ⟨⟨?_, hind, fun b => aux_sym_10705 (hgb b) ?_, fun j => aux_sym_6714 (hgp j) ?_⟩, ?_,
      ⟨t, ?_, u, fun l => aux_sym_3880 (hgu l) ?_, hu⟩,
      fun i => ⟨f i, aux_sym_3880 (hgf i) ?_, hf i⟩⟩⟩
  · change 2 * V.M + 1 + d.r ≤ _
    omega
  · have := aux_sym_1767 gb b
    omega
  · have := aux_sym_1767 gp j
    omega
  · omega
  · omega
  · have := aux_sym_1767 aux_sym_9835 l
    omega
  · have := aux_sym_1767 aux_sym_4045 i
    omega

end aux_sym_5167.V.aux_sym_956
