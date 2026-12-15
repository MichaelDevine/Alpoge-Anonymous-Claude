module
public import Proofs.PolynomialRings.CompleteVarietiesLePred22
public import Proofs.SchemesCurves.CompleteVarietiesSchemeLocalRing

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties.CoreArithmeticNs504
open NumberField Module TopologicalSpace Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.SchemeSetting Arithmetic2.CompleteVarieties SchemesCurvesPointsNs

private theorem coeff_le_of_mvpoly_poly_lem_60 {e : ℕ} {σ : Type} {H : MvPolynomial σ ℤ} (hH : Bounded2 e H)
    (s : σ →₀ ℕ) : (H.coeff s).natAbs ≤ 2 ^ e := by
  classical
  by_cases hs : s ∈ H.support
  · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs)
      (fun _ _ => Nat.zero_le _) hs).trans hH.2
  · rw [MvPolynomial.mem_support_iff, not_not] at hs
    simp [hs]

private theorem coeff_mem_of_mvpoly_poly_lem_58 {e : ℕ} {σ : Type} {H : MvPolynomial σ ℤ} (hH : Bounded2 e H)
    (s : σ →₀ ℕ) : H.coeff s ∈ Set.Icc (-(2 ^ e : ℤ)) (2 ^ e) := by
  have h : ((H.coeff s).natAbs : ℤ) ≤ 2 ^ e := by exact_mod_cast coeff_le_of_mvpoly_poly_lem_60 hH s
  rw [Int.natCast_natAbs] at h
  exact abs_le.mp h

private theorem core_arithmetic_le_lem_6780 {e : ℕ} {σ : Type} {H : MvPolynomial σ ℤ} (hH : Bounded2 e H)
    {s : σ →₀ ℕ} (hs : s ∈ H.support) (i : σ) : s i ≤ e :=
  (MvPolynomial.monomial_le_degreeOf i hs).trans ((MvPolynomial.degreeOf_le_totalDegree H i).trans hH.1)

private theorem mvpoly_poly_abs_finite_lem_2 (σ : Type) [Finite σ] (e : ℕ) :
    {H : MvPolynomial σ ℤ | Bounded2 e H}.Finite := by
  classical
  have hT : (Set.univ.pi fun _ : σ → Fin (e + 1) => Set.Icc (-(2 ^ e : ℤ)) (2 ^ e)).Finite :=
    Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine Set.Finite.of_finite_image (f := fun H : MvPolynomial σ ℤ => fun v : σ → Fin (e + 1) =>
    H.coeff (Finsupp.equivFunOnFinite.symm fun i => (v i : ℕ))) (hT.subset ?_) ?_
  · rintro _ ⟨H, hH, rfl⟩ v -
    exact coeff_mem_of_mvpoly_poly_lem_58 hH _
  · intro H hH H' h_lt_hyp_1960 h_step_hyp_20984
    ext s
    by_cases hs : s ∈ H.support ∨ s ∈ H'.support
    · have key : ∀ i, s i < e + 1 := fun i =>
        Nat.lt_succ_of_le (hs.elim (fun h => core_arithmetic_le_lem_6780 hH h i) fun h => core_arithmetic_le_lem_6780 h_lt_hyp_1960 h i)
      have h := congrFun h_step_hyp_20984 fun i => ⟨s i, key i⟩
      simpa only [Fin.val_mk, Finsupp.equivFunOnFinite_symm_coe] using h
    · rw [not_or, MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff, not_not, not_not] at hs
      rw [hs.1, hs.2]

private theorem mvpoly_poly_supp_exists_lem_4 {k : Type} [Field k] {V : SchemesCurvesPointsNs k} {F : Type} [Field F] [Algebra k F]
    (P : V.CoreArithmeticNs62 F) {σ : Type} (τ : σ → V.K) (hτ : ∀ j, PolynomialRingsNs314 P.pt (τ j)) (H : MvPolynomial σ ℤ) :
    PolynomialRingsNs314 P.pt (MvPolynomial.aeval τ H) ∧
      P.value_2 (MvPolynomial.aeval τ H) = MvPolynomial.aeval (P.value_2 ∘ τ) H := by
  induction H using MvPolynomial.induction_on with
  | C a =>
    have h : MvPolynomial.aeval τ (MvPolynomial.C a) = algebraMap k V.K (a : k) := by
      rw [MvPolynomial.aeval_C, eq_intCast, map_intCast]
    refine ⟨h ▸ schemes_curves_eq_lem_3922 _ _, ?_⟩
    rw [h, P.polynomial_rings_eq_zero_lem_12]
    simp
  | add p r hp hr =>
    rw [map_add, map_add, P.schemes_curves_eq_lem_556 hp.1 hr.1, hp.2, hr.2]
    exact ⟨(localRing P.pt).add_mem hp.1 hr.1, rfl⟩
  | mul_X p j hp =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, P.core_arithmetic_ne_zero_lem_250 hp.1 (hτ j), hp.2]
    exact ⟨(localRing P.pt).mul_mem hp.1 (hτ j), rfl⟩

private def polynomialRingsDef_596 {X : Type} [TopologicalSpace X] (U : Opens X) : Closeds X :=
  ⟨(U : Set X)ᶜ, U.isOpen.isClosed_compl⟩

private theorem polynomial_rings_ne_lem_8 {X : Type} [TopologicalSpace X] {U : Opens X} {x : X} (hx : x ∈ U) :
    polynomialRingsDef_596 U ≠ ⊤ := by
  intro h
  have : x ∈ (polynomialRingsDef_596 U : Set X) := by rw [h, Closeds.coe_top]; trivial
  exact this hx

theorem polynomial_rings_ne_lem_18 (hU : SchemesCurvesNs120) {k : Type} [Field k] [NumberField k] {V : SchemesCurvesPointsNs k} {q s : ℕ}
    (𝒜 : V.MatrixLinearNs52 q s) (h𝒜 : ∀ i, ∃ x, x ∈ (𝒜.U i).1) (E : Finset ℕ) (Φ : Finset V.K) (hΦ : 0 ∉ Φ) {ι : Type}
    [Finite ι] (D : ι → V.SchemesCurvesNs8) : ∃ Z : Closeds V.X, Z ≠ ⊤ ∧
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.CoreArithmeticNs62 F), P.pt ∉ Z →
        (∀ i, P.pt ∈ (𝒜.U i).1) ∧ (∀ f ∈ Φ, IsUnitAt P.pt f) ∧ (∀ a, P.pt ∉ (D a).supp_eventually_lem) ∧
          ∀ e ∈ E, ¬ Exceptional e (P.value_2 ∘ 𝒜.τ) := by
  obtain ⟨h_ideal_le_hyp_8, hsupp, hunion⟩ := hU k V
  set S : Set (MvPolynomial (Fin V.dim) ℤ) := {H | H ≠ 0 ∧ ∃ e ∈ E, Bounded2 e H}
  have h_finite_hyp_166 : S.Finite := by
    refine (Set.Finite.biUnion E.finite_toSet fun e _ => mvpoly_poly_abs_finite_lem_2 (Fin V.dim) e).subset ?_
    rintro H ⟨-, e, he, hH⟩
    exact Set.mem_biUnion he hH
  have coeff_ne_zero_of_val_lem : ∀ H ∈ S, MvPolynomial.aeval 𝒜.τ H ≠ 0 := by
    rintro H ⟨hH, -⟩ h
    have h' : MvPolynomial.aeval 𝒜.τ (MvPolynomial.map (algebraMap ℤ ℚ) H) = 0 := by
      rw [MvPolynomial.aeval_map_algebraMap, h]
    have h0 := (algebraicIndependent_iff.1 𝒜.independent) _ h'
    exact hH (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (h0.trans (map_zero _).symm))
  set Ψ : Set V.K := (Φ : Set V.K) ∪ (fun H => MvPolynomial.aeval 𝒜.τ H) '' S
  have h_finite_hyp_48 : Ψ.Finite := Φ.finite_toSet.union (h_finite_hyp_166.image _)
  have h_eq_hyp_3550 : (0 : V.K) ∉ Ψ := by
    rintro (h | ⟨H, hH, h⟩)
    · exact hΦ h
    · exact coeff_ne_zero_of_val_lem H hH h
  obtain ⟨Z₀, h_le_hyp_14048, h_step_hyp_13852⟩ := h_ideal_le_hyp_8 Ψ h_finite_hyp_48 h_eq_hyp_3550
  choose PolynomialRingsNs988 h_le_hyp_12500 h_step_hyp_8554 using fun a => hsupp (D a)
  let h_step_hyp_17728 : Unit ⊕ Fin (q + 1) ⊕ ι → Closeds V.X
    | .inl _ => Z₀
    | .inr (.inl i) => polynomialRingsDef_596 (𝒜.U i).1
    | .inr (.inr a) => PolynomialRingsNs988 a
  have core_arithmetic_eq_lem_7230 : ∀ j, h_step_hyp_17728 j ≠ ⊤ := by
    rintro (_ | i | a)
    · exact h_le_hyp_14048
    · obtain ⟨x, hx⟩ := h𝒜 i
      exact polynomial_rings_ne_lem_8 hx
    · exact h_le_hyp_12500 a
  obtain ⟨Z, IsConvexMeasureExistsPred82, h_prod_le_hyp_14⟩ := hunion _ h_step_hyp_17728 core_arithmetic_eq_lem_7230
  refine ⟨Z, IsConvexMeasureExistsPred82, fun F _ _ _ P hP => ?_⟩
  have hoff : ∀ j, P.pt ∉ (h_step_hyp_17728 j : Set V.X) := fun j h => hP (h_prod_le_hyp_14 j h)
  have hU' : ∀ i, P.pt ∈ (𝒜.U i).1 := fun i => by
    by_contra h
    exact hoff (.inr (.inl i)) h
  have h_mem_hyp_1206 : ∀ f ∈ Ψ, IsUnitAt P.pt f := h_step_hyp_13852 P.pt (hoff (.inl ()))
  refine ⟨hU', fun f hf => h_mem_hyp_1206 f (Or.inl hf), fun a h => hoff (.inr (.inr a)) (h_step_hyp_8554 a h), ?_⟩
  rintro e he ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, witt_subspace_eq_zero_lem_174⟩
  have hτ : ∀ l, PolynomialRingsNs314 P.pt (𝒜.τ l) := fun l =>
    ((𝒜.mvpolyPolyDef_1202 0) _).2 (Algebra.subset_adjoin (R := k) (Set.mem_range_self (𝒜.base l))) P.pt (hU' 0)
  have zmodDef_48 := (mvpoly_poly_supp_exists_lem_4 P 𝒜.τ hτ H).2
  have hunit := h_mem_hyp_1206 _ (Or.inr ⟨H, ⟨h_ne_zero_hyp_280, e, he, h_step_hyp_60686⟩, rfl⟩)
  exact (P.schemes_curves_iff_lem_154.2 hunit) (zmodDef_48.trans witt_subspace_eq_zero_lem_174)

end Arithmetic2.CompleteVarieties.CoreArithmeticNs504
