module
public import Proofs.MatrixLinear.PolynomialRingsNs86MatrixLinear144
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs86
open MvPolynomial Arithmetic2.V.EffectiveForm
open Fintype (card)

namespace HeightTransfer

theorem supp_coeff_le_of_mvpoly_poly_lem_102 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P - Q).support, ((P - Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  calc ∑ a ∈ (P - Q).support, ((P - Q).coeff a).natAbs
      ≤ ∑ a ∈ P.support ∪ Q.support, ((P - Q).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset (support_sub σ P Q)
    _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P.coeff a).natAbs + (Q.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by rw [coeff_sub]; exact Int.natAbs_sub_le _ _
    _ = ∑ a ∈ P.support ∪ Q.support, (P.coeff a).natAbs + ∑ a ∈ P.support ∪ Q.support, (Q.coeff a).natAbs :=
        Finset.sum_add_distrib
    _ = _ := by
        congr 1
        · exact (Finset.sum_subset Finset.subset_union_left fun a _ ha => by
            simp [notMem_support_iff.mp ha]).symm
        · exact (Finset.sum_subset Finset.subset_union_right fun a _ ha => by
            simp [notMem_support_iff.mp ha]).symm

theorem supp_coeff_mem_of_mvpoly_poly_lem_102 {σ : Type} (P : MvPolynomial σ ℤ) (u : σ) :
    ∑ a ∈ (P * X u).support, ((P * X u).coeff a).natAbs = ∑ a ∈ P.support, (P.coeff a).natAbs := by
  rw [support_mul_X, Finset.sum_map]
  simp [coeff_mul_X]

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1042 {σ : Type} {e : ℕ} (he : 1 ≤ e) {P : MvPolynomial σ ℤ} (hP : Bounded2 (e - 1) P)
    (u : σ) : Bounded2 e (P * X u - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hP
  refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) (by simp)), ?_⟩
  · rw [totalDegree_X]
    have := hP.1
    omega
  · refine (supp_coeff_le_of_mvpoly_poly_lem_102 _ _).trans ?_
    rw [supp_coeff_mem_of_mvpoly_poly_lem_102]
    have h1 : ∑ a ∈ (1 : MvPolynomial σ ℤ).support, ((1 : MvPolynomial σ ℤ).coeff a).natAbs ≤ 1 := by
      simp
    have h2 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h3 := hP.2
    rw [pow_succ]
    omega

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1020 {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (f : σ → τ) :
    Bounded2 g (rename f P) :=
  (combinatorics_graph_eq_lem_6106 σ τ g g P 0).2.2.2.2.2.2.2.2.2.1 hP f

theorem polynomial_rings_le_lem_1504 (M g : ℕ) : 1 ≤ matrixLinearDef_702 M g :=
  Nat.one_le_pow _ _ (by omega)

theorem mvpoly_poly_abs_le_lem_4 (M g : ℕ) : g ≤ matrixLinearDef_702 M g :=
  (by omega : g ≤ g + M + 3).trans (Nat.le_self_pow (by positivity) _)

def mvpolyPolyAbsDef_52 {σ γ κ' : Type} (V : κ' → MvPolynomial (σ ⊕ γ) ℤ) (R : Finset (MvPolynomial γ ℤ))
    (μ : MvPolynomial γ ℤ) : κ' ⊕ (R ⊕ Unit) → MvPolynomial (σ ⊕ (γ ⊕ Unit)) ℤ
  | .inl i => rename (Sum.map id Sum.inl) (V i)
  | .inr (.inl r) => rename (Sum.inr ∘ Sum.inl) r.1
  | .inr (.inr _) => rename (Sum.inr ∘ Sum.inl) μ * X (Sum.inr (Sum.inr ())) - 1

theorem polynomial_rings_iff_of_mvpoly_poly_lem_28 {σ γ κ' Ω : Type} [CommRing Ω] (V : κ' → MvPolynomial (σ ⊕ γ) ℤ)
    (R : Finset (MvPolynomial γ ℤ)) (μ : MvPolynomial γ ℤ) (t : σ → Ω) (y : γ ⊕ Unit → Ω) :
    (∀ i, aeval (Sum.elim t y) (mvpolyPolyAbsDef_52 V R μ i) = 0) ↔
      (∀ i, aeval (Sum.elim t (y ∘ Sum.inl)) (V i) = 0) ∧ (∀ r ∈ R, aeval (y ∘ Sum.inl) r = 0) ∧
        aeval (y ∘ Sum.inl) μ * y (Sum.inr ()) = 1 := by
  have e1 : Sum.elim t y ∘ Sum.map id Sum.inl = Sum.elim t (y ∘ Sum.inl) := by
    funext x
    cases x <;> rfl
  have e2 : Sum.elim t y ∘ (Sum.inr ∘ Sum.inl) = y ∘ Sum.inl := rfl
  simp only [Sum.forall, mvpolyPolyAbsDef_52, aeval_rename, e1, e2, map_sub, map_mul, aeval_X, map_one, sub_eq_zero,
    Sum.elim_inr, Subtype.forall]
  constructor
  · rintro ⟨hV, hR, hy⟩
    exact ⟨hV, hR, hy ()⟩
  · rintro ⟨hV, hR, hy⟩
    exact ⟨hV, hR, fun _ => hy⟩

def mvpolyPolyDef_30 (σ : Type) : σ → AlgebraicClosure (FractionRing (MvPolynomial σ ℚ)) :=
  ((algebraMap (FractionRing (MvPolynomial σ ℚ)) _).comp (algebraMap (MvPolynomial σ ℚ) _)).toRatAlgHom ∘ X

theorem mvpoly_poly_ne_zero_lem_64 (σ : Type) : AlgebraicIndependent ℚ (mvpolyPolyDef_30 σ) :=
  (algebraicIndependent_X σ ℚ).map'
    ((algebraMap (FractionRing (MvPolynomial σ ℚ)) _).injective.comp (IsFractionRing.injective _ _))

theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 {σ Ω : Type} [Field Ω] [CharZero Ω] {t : σ → Ω} (ht : AlgebraicIndependent ℚ t)
    {P : MvPolynomial σ ℤ} (hP : P ≠ 0) : aeval t P ≠ 0 := by
  intro h
  apply hP
  have h' : aeval t (map (algebraMap ℤ ℚ) P) = aeval t (0 : MvPolynomial σ ℚ) := by
    rw [aeval_map_algebraMap, h, map_zero]
  exact map_injective _ (algebraMap ℤ ℚ).injective_int ((ht h').trans (map_zero _).symm)

end HeightTransfer

open HeightTransfer in
theorem polynomial_rings_eq_lem_4544 : IsCoreArithmeticEqPred906 := by
  intro h_step_hyp_58062 σ γ ι κ κ' _ _ _ _ M g V Y _ hι hV hY hgen Ω _ _ _ t c hVc
  obtain ⟨μ, R, hμ, h_step_hyp_6602, hR, h_step_hyp_18884⟩ := h_step_hyp_58062 γ ι κ Ω M g Y c hι hY
  have he := polynomial_rings_le_lem_1504 M g
  have hB : ∀ i, Bounded2 (matrixLinearDef_702 M g) (mvpolyPolyAbsDef_52 V R μ i) := by
    rintro (i | r | _)
    · exact polynomial_rings_prop_of_mvpoly_poly_lem_1020 (witt_subspace_prop_of_mvpoly_poly_lem_190 (mvpoly_poly_abs_le_lem_4 M g) (hV i)) _
    · exact polynomial_rings_prop_of_mvpoly_poly_lem_1020 (hR r.1 r.2).1 _
    · exact polynomial_rings_prop_of_mvpoly_poly_lem_1042 he (polynomial_rings_prop_of_mvpoly_poly_lem_1020 hμ _) _
  have hcard : card (γ ⊕ Unit) ≤ M + 1 := by
    rw [Fintype.card_sum, Fintype.card_unit]
    omega
  have h_exists_hyp_20 : IsMvpolyPolyExistsPred234 (mvpolyPolyAbsDef_52 V R μ) t :=
    ⟨Sum.elim c fun _ => (aeval c μ)⁻¹, (polynomial_rings_iff_of_mvpoly_poly_lem_28 V R μ t _).2
      ⟨hVc, fun r hr => (hR r hr).2, mul_inv_cancel₀ h_step_hyp_6602⟩⟩
  obtain ⟨μs, PolynomialRingsNs1156, -, hμst, hRs, hS⟩ := h_step_hyp_58062 σ (γ ⊕ Unit) _ Ω (M + 1) _ (mvpolyPolyAbsDef_52 V R μ) t hcard hB
  by_cases hex : ∃ r ∈ PolynomialRingsNs1156, r ≠ 0
  · obtain ⟨r, hr, hr0⟩ := hex
    exact Or.inl ⟨r, hr0, (hRs r hr).1, (hRs r hr).2⟩
  push Not at hex
  right
  have hμs : μs ≠ 0 := by
    rintro rfl
    simp at hμst
  have h_step_hyp_46490 := mvpoly_poly_ne_zero_lem_64 σ
  obtain ⟨y, hy⟩ := (hS _ (mvpolyPolyDef_30 σ) (polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 h_step_hyp_46490 hμs)
    (fun r hr => by rw [hex r hr, map_zero])).2 h_exists_hyp_20
  obtain ⟨h_step_hyp_29564, h_le_hyp_2508, h_norm_lt_hyp_56⟩ := (polynomial_rings_iff_of_mvpoly_poly_lem_28 V R μ _ y).1 hy
  exact (h_step_hyp_18884 _ (y ∘ Sum.inl) (left_ne_zero_of_mul_eq_one h_norm_lt_hyp_56) h_le_hyp_2508).1 (hgen _ _ _ h_step_hyp_46490 h_step_hyp_29564)

end Arithmetic2.PolynomialRingsNs86
