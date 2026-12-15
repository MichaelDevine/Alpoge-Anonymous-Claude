import Proofs.SchemesCurves.SchemesCurvesNs522MatrixLinearEq

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.SchemesCurvesNs522
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential IsLocalRing
open SmoothCurve SmoothCurve.AbelianHeightsStateNs SmoothCurve.SchemesCurvesNs12
open SchemesCurvesNs916

namespace SchemesCurvesNs360

theorem wittSubspaceDef_676 {A B L : Type} [CommRing A] [CommRing B] [Algebra A B] [Field L] (δ : Derivation A B B)
    (h : IsDualising δ) (h' : IsNodal δ) (U : ValuationSubring L) (ρ : B →+* L) (m : ∀ b, ρ b ∈ U) (a : B)
    (ha : ρ (δ a) ≠ 0) : ∃ u, ρ (δ u) ≠ 0 ∧ U.valuation (ρ u) ≤ U.valuation (ρ (δ u)) := by
  obtain ⟨_, P, -⟩ := h
  obtain ⟨n, u, hu, e⟩ := core_arithmetic_eq_lem_13762.val_fld_5788 A B δ P.toGenerators.finiteType h'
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

end SchemesCurvesNs360

theorem core_arithmetic_eq_lem_10402 (h : SchemesCurvesStruct10) : Log2 := by
  intro K L _ _ _ _ Φ d S U hU
  obtain ⟨γ, g⟩ := h.val_fld_5252 K L Φ d S
  obtain ⟨y, n⟩ := polynomial_rings_prop_lem_22 S hU
  obtain ⟨ν, O, P, a, top, r⟩ := SchemesCurvesNs594 core_arithmetic_eq_lem_13762 witt_subspace_eq_of_mvpoly_poly_lem_350 (SchemesCurvesNs514 core_arithmetic_eq_lem_13762 (SchemesCurvesNs140 core_arithmetic_eq_lem_13762) witt_subspace_eq_of_mvpoly_poly_lem_350)
    Φ.toAbelianHeightsNs544
  obtain ⟨j, polynomial_rings_eq_lem_7340⟩ := TopologicalSpace.Opens.mem_iSup.1 (top.ge (Set.mem_univ y))
  obtain ⟨-, sub, matrixLinearDef_96, alt⟩ := r j
  have val_mem_fld := n.1.mem_open (O j).2 polynomial_rings_eq_lem_7340
  obtain ⟨ρ, hρ⟩ : ∃ ρ : (P j).B →+* L, ∀ s, Value2 S.q ((P j).ι s) (ρ s) := hom (P j).U (P j).mem (sub val_mem_fld)
  have ul := (core_arithmetic_eq_lem_13762.val_fld_3774 Φ.X).2.2 (P j).U (P j).mem
  have m : ∀ b, ρ b ∈ U := fun b => coeff_mem_of_mvpoly_poly_lem (n.2 _ (ul b y (sub polynomial_rings_eq_lem_7340)).1) (hρ b)
  have zmodZmodDef_172 := schemes_curves_eq_lem_16 ((P j).unit y (sub polynomial_rings_eq_lem_7340)) (val_ne_zero_lem_50 (matrixLinearDef_96 y polynomial_rings_eq_lem_7340))
  obtain ⟨w, hw⟩ := ex (val_mem_lem_76 n.1 zmodZmodDef_172).2.1
  have artin_galois_eq_lem_1126 := schemes_curves_eq_lem_16 (matrixLinearDef_96 _ val_mem_fld) (((witt_subspace_eq_of_mvpoly_poly_lem_350 Φ.toAbelianHeightsNs544).2.2 _).2.2 S.off)
  rw [div_mul_cancel₀ _ (val_ne_zero_lem_28 (witt_subspace_eq_of_mvpoly_poly_lem_350 _).1 _)] at artin_galois_eq_lem_1126
  have a0 := (mvpoly_poly_iff_lem (hρ (a j))).2 artin_galois_eq_lem_1126
  have key : ∀ u, U.valuation (d (ρ u)) = U.valuation (ρ ((P j).δ u)) * U.valuation (ρ (a j)) * U.valuation (γ y) := by
    intro u
    rw [MatrixLinearNs108 g n.1 (((P j).slope u).trans ?_) (hρ u) (mul (mul (hρ ((P j).δ u)) (hρ (a j))) hw) U, map_mul, map_mul,
      val_eq_lem_210 n zmodZmodDef_172 hw, mul_one]
    have := artin_galois_eq_lem_1126.1
    have := val_ne_zero_lem_28 (witt_subspace_eq_of_mvpoly_poly_lem_350 Φ.toAbelianHeightsNs544).1 y
    have := (core_arithmetic_eq_lem_13762.val_fld_5828 Φ.toSchemesCurvesNs914 y).1
    congr 1
    rw [AbelianHeightsNs544.log_eq_lem_2]
    field_simp
  rcases alt with c | c
  · obtain ⟨b, hb⟩ := ((core_arithmetic_eq_lem_13762.val_fld_1656 Φ.toSchemesCurvesNs914).2.2 (P j).toComplexAnalyticNs64 _ (sub val_mem_fld)).1 S.smooth
    obtain ⟨u, u0, IsSubmoduleAbsExistsPred58⟩ := SchemesCurvesNs360.wittSubspaceDef_676 (P j).δ (P j).val_fld_5656 (P j).nodal U ρ m b
      ((mvpoly_poly_iff_lem (hρ _)).2 ((ul _ _ (sub val_mem_fld)).2.2 hb))
    have k := key u
    rw [val_eq_lem_210 n (c y polynomial_rings_eq_lem_7340) (hρ _), mul_one] at k
    have : ρ u ≠ 0 := fun z => by simp [z, u0, (g y n.1).1] at k
    refine ⟨γ y, ρ u, size g n, ?_⟩
    rw [map_div₀, le_div_iff₀ (zero_lt_iff.2 (by simpa using this)), k, mul_comm]
    gcongr
  · refine ⟨γ y, ρ (a j), size g n, ?_⟩
    rw [map_div₀, key, val_eq_lem_210 n (c y polynomial_rings_eq_lem_7340) (hρ _), one_mul, mul_div_cancel_left₀ _ (by simpa using a0)]

end Arithmetic2.CoreArithmeticNs50.SchemesCurvesNs522
