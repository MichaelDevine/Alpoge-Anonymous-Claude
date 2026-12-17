import Proofs.Scheme.SchemeIntermediateFieldDerivationEq2

noncomputable section
namespace aux_sym_5167.AuxNs99.aux_sym_5586
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential IsLocalRing
open AuxNs2369 AuxNs2369.AuxNs409 AuxNs2369.aux_sym_126
open AuxNs6399

namespace IntermediateFieldDerivationNs21

theorem aux_sym_6859 {A B L : Type} [CommRing A] [CommRing B] [Algebra A B] [Field L] (δ : Derivation A B B)
    (h : IsDualising2 δ) (h' : auxDef_4549 δ) (U : ValuationSubring L) (ρ : B →+* L) (m : ∀ b, ρ b ∈ U) (a : B)
    (ha : ρ (δ a) ≠ 0) : ∃ u, ρ (δ u) ≠ 0 ∧ U.valuation (ρ u) ≤ U.valuation (ρ (δ u)) := by
  obtain ⟨_, P, -⟩ := h
  obtain ⟨n, u, hu, e⟩ := aux_sym_6007.fld_2557 A B δ P.toGenerators.finiteType h'
  have key : ∀ c, (∀ l, U.valuation (ρ (δ (u l))) ≤ c) → ∀ b ∈ Ideal.span (Set.range δ), U.valuation (ρ b) ≤ c := by
    intro c hc b hb
    rw [← e] at hb
    induction hb using Submodule.span_induction with
    | mem x hx => obtain ⟨l, rfl⟩ := hx; exact hc l
    | zero => simp
    | add x y _ _ p q => rw [map_add]; exact U.valuation.map_add_le p q
    | smul r x _ p =>
      rw [smul_eq_mul, map_mul, map_mul]
      exact (mul_le_of_le_one_left' ((U.valuation_le_one_iff _).2 (m r))).trans p
  have k := fun c hc => key c hc _ (Ideal.subset_span ⟨a, rfl⟩)
  cases isEmpty_or_nonempty (Fin n) with
  | inl i => exact (ha (by simpa using k 0 i.elim)).elim
  | inr i =>
    obtain ⟨l, hl⟩ := Finite.exists_max fun l => U.valuation (ρ (δ (u l)))
    exact ⟨u l, fun z => ha (by simpa [z] using k _ hl), key _ hl _ (hu l)⟩

end IntermediateFieldDerivationNs21

theorem aux_lem_13456 (h : AuxStruct36) : AuxNs376 := by
  intro K L _ _ _ _ Φ d S U hU
  obtain ⟨γ, g⟩ := h.fld_2305 K L Φ d S
  obtain ⟨y, n⟩ := aux_decl_415 S hU
  obtain ⟨ν, O, P, a, top, r⟩ := AuxNs4174 aux_sym_6007 aux_sym_8186 (AuxNs3578 aux_sym_6007 (AuxNs1153 aux_sym_6007) aux_sym_8186)
    Φ.toAuxStruct323
  obtain ⟨j, aux_sym_10865⟩ := TopologicalSpace.Opens.mem_iSup.1 (top.ge (Set.mem_univ y))
  obtain ⟨-, sub, aux_sym_692, alt⟩ := r j
  have aux_sym_8180 := n.1.mem_open (O j).2 aux_sym_10865
  obtain ⟨ρ, hρ⟩ : ∃ ρ : (P j).B →+* L, ∀ s, algHomDef_4 S.q ((P j).ι s) (ρ s) := hom (P j).U (P j).mem (sub aux_sym_8180)
  have ul := (aux_sym_6007.fld_1671 Φ.X).2.2 (P j).U (P j).mem
  have m : ∀ b, ρ b ∈ U := fun b => aux_lem_40 (n.2 _ (ul b y (sub aux_sym_10865)).1) (hρ b)
  have aux_sym_6707 := aux_lem_133 ((P j).unit y (sub aux_sym_10865)) (aux_lem_15727 (aux_sym_692 y aux_sym_10865))
  obtain ⟨w, hw⟩ := ex (aux_sym_9398 n.1 aux_sym_6707).2.1
  have aux_sym_1377 := aux_lem_133 (aux_sym_692 _ aux_sym_8180) (((aux_sym_8186 Φ.toAuxStruct323).2.2 _).2.2 S.off)
  rw [div_mul_cancel₀ _ (aux_ne_zero_lem_300 (aux_sym_8186 _).1 _)] at aux_sym_1377
  have a0 := (aux_iff_lem_6 (hρ (a j))).2 aux_sym_1377
  have key : ∀ u, U.valuation (d (ρ u)) = U.valuation (ρ ((P j).δ u)) * U.valuation (ρ (a j)) * U.valuation (γ y) := by
    intro u
    rw [AuxNs336 g n.1 (((P j).slope u).trans ?_) (hρ u) (mul (mul (hρ ((P j).δ u)) (hρ (a j))) hw) U, map_mul, map_mul,
      aux_lem_13841 n aux_sym_6707 hw, mul_one]
    have := aux_sym_1377.1
    have := aux_ne_zero_lem_300 (aux_sym_8186 Φ.toAuxStruct323).1 y
    have := (aux_sym_6007.fld_2580 Φ.toAuxStruct314 y).1
    congr 1
    rw [AuxStruct323.aux_decl_95]
    field_simp
  rcases alt with c | c
  · obtain ⟨b, hb⟩ := ((aux_sym_6007.fld_735 Φ.toAuxStruct314).2.2 (P j).toAuxStruct121 _ (sub aux_sym_8180)).1 S.smooth
    obtain ⟨u, u0, aux_sym_6587⟩ := IntermediateFieldDerivationNs21.aux_sym_6859 (P j).δ (P j).fld_2489 (P j).nodal U ρ m b
      ((aux_iff_lem_6 (hρ _)).2 ((ul _ _ (sub aux_sym_8180)).2.2 hb))
    have k := key u
    rw [aux_lem_13841 n (c y aux_sym_10865) (hρ _), mul_one] at k
    have : ρ u ≠ 0 := fun z => by simp [z, u0, (g y n.1).1] at k
    refine ⟨γ y, ρ u, size g n, ?_⟩
    rw [map_div₀, le_div_iff₀ (zero_lt_iff.2 (by simpa using this)), k, mul_comm]
    gcongr
  · refine ⟨γ y, ρ (a j), size g n, ?_⟩
    rw [map_div₀, key, aux_lem_13841 n (c y aux_sym_10865) (hρ _), one_mul, mul_div_cancel_left₀ _ (by simpa using a0)]

end aux_sym_5167.AuxNs99.aux_sym_5586
