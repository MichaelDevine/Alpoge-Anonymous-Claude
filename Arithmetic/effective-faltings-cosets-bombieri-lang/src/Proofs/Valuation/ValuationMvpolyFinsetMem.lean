module
public import Proofs.NumberField.NumberFieldDerivationMvpoly42
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationIff2

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs5481
open MvPolynomial

variable (S : AuxNs1802)

theorem aux_mem_lem_258 {H₀ : AddSubgroup (S.G.AuxStruct13 S.E)} (hfi : (H₀.addSubgroupOf ⊤).FiniteIndex) :
    ∃ R : Set (S.G.AuxStruct13 S.E), R.Finite ∧ ∀ p, ∃ c ∈ R, -c + p ∈ H₀ := by
  have : Finite (↥(⊤ : AddSubgroup (S.G.AuxStruct13 S.E)) ⧸ H₀.addSubgroupOf ⊤) :=
    AddSubgroup.finite_quotient_of_finiteIndex
  refine ⟨Set.range fun a : ↥(⊤ : AddSubgroup (S.G.AuxStruct13 S.E)) ⧸ H₀.addSubgroupOf ⊤ =>
    ((Quotient.out a : ↥(⊤ : AddSubgroup (S.G.AuxStruct13 S.E))) : S.G.AuxStruct13 S.E), Set.finite_range _, fun p => ?_⟩
  let a : ↥(⊤ : AddSubgroup (S.G.AuxStruct13 S.E)) ⧸ H₀.addSubgroupOf ⊤ :=
    QuotientAddGroup.mk ⟨p, AddSubgroup.mem_top p⟩
  refine ⟨_, ⟨a, rfl⟩, ?_⟩
  have h : (QuotientAddGroup.mk (Quotient.out a) : ↥(⊤ : AddSubgroup (S.G.AuxStruct13 S.E)) ⧸ H₀.addSubgroupOf ⊤) =
      QuotientAddGroup.mk ⟨p, AddSubgroup.mem_top p⟩ := Quotient.out_eq a
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at h
  simpa using h

theorem aux_mem_lem_607 {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    {Z : S.G.AuxStruct13 K₀} (aux_sym_5944 : S.aux_sym_2671 Z = Set.univ) {R : Set (S.G.AuxStruct13 S.E)} (hR : R.Finite)
    (A : S.G.AuxStruct13 S.E → Set (S.G.AuxStruct13 S.E)) (hcov : ∀ p, ∃ c ∈ R, p ∈ A c) : ∃ c ∈ R, S.mvpolyAevalDef_87 (A c) Z := by
  classical
  by_contra hno
  push Not at hno
  have hq : ∀ c ∈ R, ∃ (q : MvPolynomial (Fin (S.r + 1)) S.E) (e : ℕ), q.IsHomogeneous e ∧
      (∀ p ∈ A c, aeval p.1.rep q = 0) ∧ aeval Z.1.rep q ≠ 0 := by
    intro c hc
    have h := hno c hc
    unfold AuxNs1802.mvpolyAevalDef_87 at h
    push Not at h
    exact h
  choose! q e h_step_12378 hqv h_step_43684 using hq
  have aux_sym_3246 : S.mvpolyAevalDef_87 Set.univ Z := aux_sym_5944 ▸ (AuxNs1802.aux_iff_lem_537 S Z Z).2 fun _ _ _ h => h
  have h0 := aux_sym_3246 (∏ c ∈ hR.toFinset, q c) (∑ c ∈ hR.toFinset, e c)
    (IsHomogeneous.prod _ _ _ fun c hc => h_step_12378 c (hR.mem_toFinset.1 hc)) fun p _ => by
      obtain ⟨c, hc, hcp⟩ := hcov p
      rw [map_prod]
      exact Finset.prod_eq_zero (hR.mem_toFinset.2 hc) (hqv c hc p hcp)
  rw [map_prod] at h0
  exact (Finset.prod_ne_zero_iff.2 fun c hc => h_step_43684 c (hR.mem_toFinset.1 hc)) h0

theorem aux_lem_10772 (hCE : AuxNs2887) {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀]
    [IsScalarTower S.k S.E K₀] {Z : S.G.AuxStruct13 K₀} (aux_sym_5944 : S.aux_sym_2671 Z = Set.univ) :
    AuxNs53 (⊤ : AddSubgroup (S.G.AuxStruct13 S.E)) := by
  obtain ⟨H₀, -, hfi, aux_sym_2075, K₁, _, _, _, _, Z₀, -, h_step_50784⟩ := hCE S ⊤ fun _ _ => AddSubgroup.mem_top _
  obtain ⟨R, hR, hcov⟩ := aux_mem_lem_258 S hfi
  obtain ⟨c, -, aux_sym_446⟩ := aux_mem_lem_607 S aux_sym_5944 hR (fun c => S.aux_sym_2671 (Z₀ + S.const K₁ c)) fun p => by
    obtain ⟨c, hc, hcp⟩ := hcov p
    refine ⟨c, hc, ?_⟩
    rw [AuxNs1802.IntermediateFieldNumberFieldNs34.aux_eq_lem_2865, h_step_50784, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
    exact hcp
  have aux_sym_2720 := (AuxNs1802.aux_iff_lem_537 S _ Z).1 aux_sym_446
  have hmem : ∀ p, -c + p ∈ H₀ := fun p => by
    have h_step_14199 : p ∈ S.aux_sym_2671 Z := aux_sym_5944 ▸ Set.mem_univ p
    have hp : p ∈ S.aux_sym_2671 (Z₀ + S.const K₁ c) := fun q e hq h => h_step_14199 q e hq (aux_sym_2720 q e hq h)
    rw [AuxNs1802.IntermediateFieldNumberFieldNs34.aux_eq_lem_2865, h_step_50784, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add] at hp
    exact hp
  have aux_sym_3246 : ∀ p, p ∈ H₀ := fun p => by
    have h := H₀.sub_mem (hmem p) (hmem 0)
    rwa [add_zero, add_sub_cancel_left] at h
  intro m hm s _
  obtain ⟨s', -, hs'⟩ := aux_sym_2075 m hm s (aux_sym_3246 s)
  exact ⟨s', AddSubgroup.mem_top s', hs'⟩

theorem aux_lem_4880 (hΛ : ∀ b, S.ω.Λ b = ∅) (O : ValuationSubring S.E) (p : S.G.AuxStruct13 S.E) :
    S.Integral O p := by
  obtain ⟨o, -, ho⟩ := Finset.exists_max_image Finset.univ (fun l => O.valuation (p.1.rep l)) Finset.univ_nonempty
  have aux_sym_8036 : p.1.rep o ≠ 0 := by
    intro h0
    apply (AuxNs3590.AuxStruct13.aux_lem_21389 p).aux_sym_356
    funext l
    have h := ho l (Finset.mem_univ l)
    rw [h0, map_zero] at h
    exact (Valuation.zero_iff _).1 (le_antisymm h zero_le)
  refine (AuxNs1802.aux_iff_lem_1041 S O (AuxNs3590.AuxStruct13.aux_lem_21389 p)).2 ⟨o, hΛ o, aux_sym_8036, fun l => ?_⟩
  rw [← O.valuation_le_one_iff, map_div₀]
  exact div_le_one_of_le₀ (ho l (Finset.mem_univ l)) zero_le

end AuxNs3019.AuxNs3294.AuxNs5481
