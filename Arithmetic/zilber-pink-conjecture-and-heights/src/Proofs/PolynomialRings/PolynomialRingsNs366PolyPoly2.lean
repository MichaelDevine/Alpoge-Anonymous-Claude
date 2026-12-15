import Mathlib
import Proofs.ArtinGalois.ZHyp
import Proofs.PolynomialRings.PolynomialRingsNs576PolynomialRingsEq
import Proofs.CoreArithmetic.CCoreArithmeticEqPart2
import Proofs.CoreArithmetic.CCoreArithmeticEq
import Proofs.ArtinGalois.CMvpolyPoly430
import Proofs.MatrixLinear.MatrixLinearNs1378CoreArithmeticNs180
import Proofs.ComplexAnalytic.ComplexAnalyticNs84ComplexAnalyticEq
import Proofs.CoreArithmetic.ComplexAnalyticNs84Cont66
import Proofs.CoreArithmetic.PCoreArithmetic1240
import Proofs.CoreArithmetic.CoreArithmeticNs888NormNeZero
import Proofs.ComplexAnalytic.CoreArithmeticNs888AbsSumLe
import Proofs.CoreArithmetic.CoreArithmeticNs3272DiscrDiffOn
import Proofs.ComplexAnalytic.ComplexAnalyticNs116NormLe228

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TensorLiouvilleNs66.Z.PolynomialRingsNs366

open PolynomialRingsNs360 (IsPolynomialRingsExistsPred266 IsCM mvpolyPolyDef_1024 AlgebraicNumbers)

noncomputable section

def polyPolyDef_2 {n : ℕ} (i k : Fin n) (Ψ : Polynomial (Polynomial AlgebraicNumbers)) : MvPolynomial (Fin n) AlgebraicNumbers :=
  MvPolynomial.rename (Sum.elim Fin.elim0 ![i, k]) (PolynomialRingsNs360.C.ArtinGaloisNs866.mvpolyPolyDef_430 (r := 0) Ψ)

theorem mvpoly_poly_eq_lem_840 {n : ℕ} (i k : Fin n) (Ψ : Polynomial (Polynomial AlgebraicNumbers)) (v : Fin n → ℂ) :
    MvPolynomial.aeval v (polyPolyDef_2 i k Ψ) =
      Polynomial.evalEval (v i) (v k) (PolynomialRingsNs360.C.polyDef_30 AlgebraicNumbers Ψ) := by
  unfold polyPolyDef_2
  rw [MvPolynomial.aeval_rename, PolynomialRingsNs360.C.ArtinGaloisNs866.mvpoly_poly_eq_lem_1294]
  rfl

theorem polynomial_rings_prop_of_mvpoly_poly_lem_824 {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) (x : Fin n → ℂ)
    (hgen : ∀ F : MvPolynomial (Fin n) AlgebraicNumbers, MvPolynomial.aeval x F = 0 →
      MvPolynomial.map (algebraMap AlgebraicNumbers ℂ) F ∈ q)
    (N : ℕ) (i k : Fin n) (hN : IsPolynomialRingsExistsPred266 N (x i) (x k)) (y : Fin n → ℂ) (hy : y ∈ mvpolyPolyDef_1024 q) :
    IsPolynomialRingsExistsPred266 N (y i) (y k) := by
  have hN1 : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; exact absurd hN (PolynomialRingsNs360.polynomial_rings_eq_lem_5200 _ _)
    · exact h
  obtain ⟨m, Ψ, hΨ⟩ := PolynomialRingsNs360.C.core_arithmetic_eq_lem_9286 N hN1
  rw [hΨ] at hN ⊢
  intro j
  have h1 := hgen (polyPolyDef_2 i k (Ψ j)) (by rw [mvpoly_poly_eq_lem_840]; exact hN j)
  have h2 := hy _ h1
  rw [MvPolynomial.aeval_map_algebraMap, mvpoly_poly_eq_lem_840] at h2
  exact h2

theorem polynomial_rings_mem_lem_32 : TensorLiouvilleNs66.Z.PolynomialRingsNs768 := by
  intro n q _ x hx hgen
  have finrank_card_le_lem_54 : ∀ (N : ℕ) (i k : Fin n), IsPolynomialRingsExistsPred266 N (x i) (x k) → ∀ y ∈ mvpolyPolyDef_1024 q, IsPolynomialRingsExistsPred266 N (y i) (y k) :=
    fun N i k hN y hy => polynomial_rings_prop_of_mvpoly_poly_lem_824 q x hgen N i k hN y hy
  refine ⟨finrank_card_le_lem_54, fun r => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨T, hT, hi⟩ := h
    refine ⟨T, hT, fun i => ?_⟩
    rcases hi i with ⟨c, hc, h_exp_le_hyp_16⟩ | ⟨a, ha, N, hN⟩
    · exact Or.inl ⟨c, hc, fun y hy => by rw [Set.mem_singleton_iff.1 hy]; exact h_exp_le_hyp_16 x hx⟩
    · exact Or.inr ⟨a, ha, N, fun y hy => by rw [Set.mem_singleton_iff.1 hy]; exact hN x hx⟩
  · obtain ⟨T, hT, hi⟩ := h
    refine ⟨T, hT, fun i => ?_⟩
    rcases hi i with ⟨c, hc, h_exp_le_hyp_16⟩ | ⟨a, ha, N, hN⟩
    · left
      refine ⟨c, hc, fun y hy => ?_⟩
      have hxc : x i = c := h_exp_le_hyp_16 x (Set.mem_singleton x)
      obtain ⟨N, hN2, h_le_hyp_4490⟩ := (PolynomialRingsNs360.J.matrix_linear_eq_lem_2022 c).1 hc
      have h_eq_hyp_6320 : c ∈ algebraicClosure ℚ ℂ := PolynomialRingsNs360.C.core_arithmetic_eq_lem_9166 N hN2 c h_le_hyp_4490
      have h1 := hgen (MvPolynomial.X i - MvPolynomial.C (⟨c, h_eq_hyp_6320⟩ : AlgebraicNumbers)) (by
        rw [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, hxc]
        exact sub_eq_zero.2 rfl)
      have h2 := hy _ h1
      rw [MvPolynomial.aeval_map_algebraMap, map_sub, MvPolynomial.aeval_X,
        MvPolynomial.aeval_C] at h2
      exact sub_eq_zero.1 h2
    · right
      exact ⟨a, ha, N, fun y hy => finrank_card_le_lem_54 N a i (hN x (Set.mem_singleton x)) y hy⟩

end

end TensorLiouvilleNs66.Z.PolynomialRingsNs366

namespace TensorLiouvilleNs66.Z.PolynomialRingsNs366

open PolynomialRingsNs360 (IsPolynomialRingsExistsPred266 IsCM mvpolyPolyDef_1024 AlgebraicNumbers)

noncomputable section

theorem mvpoly_poly_eq_lem_632 {σ : Type} {K0 linear_recurrence_eq_lem_486 : IntermediateField ℚ ℂ} (h : K0 ≤ linear_recurrence_eq_lem_486) (y : σ → ℂ)
    (P : MvPolynomial σ K0) :
    MvPolynomial.aeval y (MvPolynomial.map (IntermediateField.inclusion h : K0 →+* linear_recurrence_eq_lem_486) P) =
      MvPolynomial.aeval y P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.aeval_def]
  rfl

theorem mvpoly_poly_eq_lem_908 {σ : Type} {K0 linear_recurrence_eq_lem_486 : IntermediateField ℚ ℂ} (h : K0 ≤ linear_recurrence_eq_lem_486)
    (P : MvPolynomial σ K0) :
    MvPolynomial.map (algebraMap linear_recurrence_eq_lem_486 ℂ)
        (MvPolynomial.map (IntermediateField.inclusion h : K0 →+* linear_recurrence_eq_lem_486) P) =
      MvPolynomial.map (algebraMap K0 ℂ) P := by
  rw [MvPolynomial.map_map]
  rfl

theorem polynomial_rings_prop_lem_1410 {ι : Type} {K0 linear_recurrence_eq_lem_486 : IntermediateField ℚ ℂ} (h : K0 ≤ linear_recurrence_eq_lem_486) {y : ι → ℂ}
    (hy : AlgebraicIndependent linear_recurrence_eq_lem_486 y) : AlgebraicIndependent K0 y := by
  rw [algebraicIndependent_iff] at hy ⊢
  intro P hP
  have h1 := hy _ (by rw [mvpoly_poly_eq_lem_632 h]; exact hP)
  exact MvPolynomial.map_injective _ (RingHom.injective _) (by rw [h1, map_zero])

theorem ideal_eq_of_mvpoly_poly_lem_4 {R : Type} [CommRing R] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) R))
    (F : MvPolynomial (Fin n) R) :
    MvPolynomial.aeval (fun i => Ideal.Quotient.mk p (MvPolynomial.X i)) F =
      Ideal.Quotient.mk p F := by
  have h : (MvPolynomial.aeval (fun i => Ideal.Quotient.mk p (MvPolynomial.X i)) :
      MvPolynomial (Fin n) R →ₐ[R] _) = Ideal.Quotient.mkₐ R p := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [MvPolynomial.aeval_X, Ideal.Quotient.mkₐ_eq_mk]
  rw [h, Ideal.Quotient.mkₐ_eq_mk]

theorem MvpolyPolyIdealStruct186 {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) [q.IsPrime] :
    ∃ (CurveReduction : Type) (_ : Finite CurveReduction) (g : CurveReduction → Fin n), Nat.card CurveReduction = TensorLiouvilleNs66.mvpolyPolyMvpolyDef_206 q ∧
      AlgebraicIndependent ℂ (fun s => Ideal.Quotient.mk q (MvPolynomial.X (g s))) := by
  classical
  let xC : Fin n → MvPolynomial (Fin n) ℂ ⧸ q := fun i => Ideal.Quotient.mk q (MvPolynomial.X i)
  haveI : FaithfulSMul ℂ (MvPolynomial (Fin n) ℂ ⧸ q) :=
    (faithfulSMul_iff_algebraMap_injective ℂ _).2 (RingHom.injective _)
  haveI : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range xC)) (MvPolynomial (Fin n) ℂ ⧸ q) := by
    constructor
    intro a
    obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hmem : Ideal.Quotient.mk q F ∈ Algebra.adjoin ℂ (Set.range xC) := by
      rw [← ideal_eq_of_mvpoly_poly_lem_4, Algebra.adjoin_range_eq_range_aeval]
      exact ⟨F, rfl⟩
    exact isAlgebraic_algebraMap (⟨_, hmem⟩ : Algebra.adjoin ℂ (Set.range xC))
  obtain ⟨CurveReduction, hSC, hB⟩ := exists_isTranscendenceBasis_subset (R := ℂ) (Set.range xC)
  haveI : Finite CurveReduction := ((Set.finite_range xC).subset hSC).to_subtype
  have hdim : TensorLiouvilleNs66.mvpolyPolyMvpolyDef_206 q = Nat.card CurveReduction := by
    unfold TensorLiouvilleNs66.mvpolyPolyMvpolyDef_206
    rw [← hB.cardinalMk_eq_trdeg]
    rfl
  let g : CurveReduction → Fin n := fun s => (hSC s.2).choose
  have hg : ∀ s, xC (g s) = s := fun s => (hSC s.2).choose_spec
  have h5 : (fun s => xC (g s)) = ((↑) : CurveReduction → MvPolynomial (Fin n) ℂ ⧸ q) := funext hg
  refine ⟨CurveReduction, inferInstance, g, hdim.symm, ?_⟩
  show AlgebraicIndependent ℂ (fun s => xC (g s))
  rw [h5]
  exact hB.1

theorem core_arithmetic_eq_lem_18102 {n : ℕ} (linear_recurrence_eq_lem_486 : IntermediateField ℚ ℂ) (q : Ideal (MvPolynomial (Fin n) ℂ))
    {CurveReduction : Type} (g : CurveReduction → Fin n)
    (hC : AlgebraicIndependent ℂ (fun s => Ideal.Quotient.mk q (MvPolynomial.X (g s)))) :
    AlgebraicIndependent linear_recurrence_eq_lem_486 (fun s => Ideal.Quotient.mk
      (q.comap (MvPolynomial.map (algebraMap linear_recurrence_eq_lem_486 ℂ))) (MvPolynomial.X (g s))) := by
  rw [algebraicIndependent_iff] at hC ⊢
  intro P hP
  have h1 : MvPolynomial.aeval (fun i => Ideal.Quotient.mk
      (q.comap (MvPolynomial.map (algebraMap linear_recurrence_eq_lem_486 ℂ))) (MvPolynomial.X i))
      (MvPolynomial.rename g P) = 0 := by
    rw [MvPolynomial.aeval_rename]
    exact hP
  rw [ideal_eq_of_mvpoly_poly_lem_4, Ideal.Quotient.eq_zero_iff_mem] at h1
  have h4 : MvPolynomial.aeval (fun i => Ideal.Quotient.mk q (MvPolynomial.X i))
      (MvPolynomial.rename g (MvPolynomial.map (algebraMap linear_recurrence_eq_lem_486 ℂ) P)) = 0 := by
    rw [← MvPolynomial.map_rename, ideal_eq_of_mvpoly_poly_lem_4]
    exact Ideal.Quotient.eq_zero_iff_mem.2 h1
  rw [MvPolynomial.aeval_rename] at h4
  have core_arithmetic_eq_lem_23628 := hC _ h4
  exact MvPolynomial.map_injective _ (RingHom.injective _) (by rw [core_arithmetic_eq_lem_23628, map_zero])

theorem polynomial_rings_eq_lem_1940 {K A : Type} [Field K] [CommRing A] [IsDomain A] [Algebra K A] {ι : Type}
    (v : ι → A) (core_arithmetic_eq_lem_15176 : ∀ a : A, a ∈ Algebra.adjoin K (Set.range v)) :
    Algebra.IsAlgebraic (Algebra.adjoin K (Set.range (fun i => algebraMap A (FractionRing A) (v i))))
      (FractionRing A) := by
  have hmem : ∀ c : A, algebraMap A (FractionRing A) c ∈
      IntermediateField.adjoin K (Set.range (fun i => algebraMap A (FractionRing A) (v i))) := by
    intro c
    apply IntermediateField.algebra_adjoin_le_adjoin
    have h1 : (IsScalarTower.toAlgHom K A (FractionRing A)) c ∈
        (Algebra.adjoin K (Set.range v)).map (IsScalarTower.toAlgHom K A (FractionRing A)) :=
      Subalgebra.mem_map.2 ⟨c, core_arithmetic_eq_lem_15176 c, rfl⟩
    rw [AlgHom.map_adjoin, ← Set.range_comp] at h1
    exact h1
  have htop : IntermediateField.adjoin K
      (Set.range (fun i => algebraMap A (FractionRing A) (v i))) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := A) z
    exact div_mem (hmem a) (hmem b)
  apply IntermediateField.isAlgebraic_adjoin_iff_top.1
  constructor
  intro z
  have hz : z ∈ IntermediateField.adjoin K
      (Set.range (fun i => algebraMap A (FractionRing A) (v i))) := by
    rw [htop]; exact IntermediateField.mem_top
  exact isAlgebraic_algebraMap (⟨z, hz⟩ : IntermediateField.adjoin K
      (Set.range (fun i => algebraMap A (FractionRing A) (v i))))

theorem polynomial_rings_eq_lem_7420 (h3a : IsArtinGaloisExistsPred314) (h_step_hyp_14808 : IsArtinGaloisExistsPred344) (linear_recurrence_eq_lem_486 : IntermediateField ℚ ℂ) (schemes_curves_mem_lem_272 : Countable linear_recurrence_eq_lem_486)
    {L : Type} [Field L] [Algebra linear_recurrence_eq_lem_486 L] {n : ℕ} (abelianHeightsDef_238 : Fin n → L)
    [Algebra.IsAlgebraic (Algebra.adjoin linear_recurrence_eq_lem_486 (Set.range abelianHeightsDef_238)) L] {CurveReduction : Type} (g : CurveReduction → Fin n)
    (hu : AlgebraicIndependent linear_recurrence_eq_lem_486 (fun s => abelianHeightsDef_238 (g s))) :
    ∃ ι : L →ₐ[linear_recurrence_eq_lem_486] ℂ, AlgebraicIndependent linear_recurrence_eq_lem_486 (fun s => ι (abelianHeightsDef_238 (g s))) := by
  classical
  obtain ⟨u, artin_galois_eq_lem_9628, hut, combinatoricsGraphDef_132⟩ := exists_isTranscendenceBasis_between (R := linear_recurrence_eq_lem_486)
    (Set.range (fun s => abelianHeightsDef_238 (g s))) (Set.range abelianHeightsDef_238) (by rintro _ ⟨s, rfl⟩; exact ⟨g s, rfl⟩)
    hu.to_subtype_range
  haveI : Finite u := ((Set.finite_range abelianHeightsDef_238).subset hut).to_subtype
  let e : u ≃ Fin (Nat.card u) := Finite.equivFin u
  let b : Fin (Nat.card u) → L := fun j => (e.symm j : L)
  have hb : AlgebraicIndependent linear_recurrence_eq_lem_486 b := combinatoricsGraphDef_132.1.comp e.symm e.symm.injective
  have core_arithmetic_eq_lem_22782 : Set.range b = Set.range ((↑) : u → L) := e.symm.surjective.range_comp _
  have h_step_hyp_46208 : Algebra.IsAlgebraic (IntermediateField.adjoin linear_recurrence_eq_lem_486 (Set.range b)) L := by
    rw [core_arithmetic_eq_lem_22782]
    exact combinatoricsGraphDef_132.isAlgebraic_field
  obtain ⟨t, ht⟩ := h3a linear_recurrence_eq_lem_486 schemes_curves_mem_lem_272 (Nat.card u)
  obtain ⟨ι, hι⟩ := h_step_hyp_14808 linear_recurrence_eq_lem_486 L (Nat.card u) b hb h_step_hyp_46208 t ht
  have hmem : ∀ s, abelianHeightsDef_238 (g s) ∈ u := fun s => artin_galois_eq_lem_9628 ⟨s, rfl⟩
  let φ : CurveReduction → Fin (Nat.card u) := fun s => e ⟨abelianHeightsDef_238 (g s), hmem s⟩
  have hφ : Function.Injective φ := by
    intro s s' h
    have h1 := e.injective h
    have h2 : abelianHeightsDef_238 (g s) = abelianHeightsDef_238 (g s') := congrArg Subtype.val h1
    exact hu.injective h2
  have hxφ : ∀ s, ι (abelianHeightsDef_238 (g s)) = t (φ s) := by
    intro s
    rw [← hι (φ s)]
    have hb' : b (φ s) = abelianHeightsDef_238 (g s) := by
      show ((e.symm (e ⟨abelianHeightsDef_238 (g s), hmem s⟩) : u) : L) = abelianHeightsDef_238 (g s)
      rw [Equiv.symm_apply_apply]
    rw [hb']
  have h3 : (fun s => ι (abelianHeightsDef_238 (g s))) = t ∘ φ := funext hxφ
  refine ⟨ι, ?_⟩
  rw [h3]
  exact ht.comp φ hφ

theorem polynomial_rings_eq_lem_3724 {K A : Type} [Field K] [CommRing A] [IsDomain A] [Algebra K A] {ι : Type}
    (v : ι → A) (h : AlgebraicIndependent K v) :
    AlgebraicIndependent K (fun i => algebraMap A (FractionRing A) (v i)) :=
  h.map' (f := IsScalarTower.toAlgHom K A (FractionRing A)) (IsFractionRing.injective A _)

theorem mvpoly_poly_eq_lem_1998 {K A B : Type} [Field K] [CommRing A] [IsDomain A] [Algebra K A] [CommRing B]
    [Algebra K B] {σ : Type} (v : σ → A) (ι : FractionRing A →ₐ[K] B) (F : MvPolynomial σ K) :
    MvPolynomial.aeval (fun i => ι (algebraMap A (FractionRing A) (v i))) F =
      ι (algebraMap A (FractionRing A) (MvPolynomial.aeval v F)) :=
  (DFunLike.congr_fun (MvPolynomial.comp_aeval v (ι.comp (IsScalarTower.toAlgHom K A
    (FractionRing A)))) F).symm

theorem mvpoly_poly_eq_zero_lem_142 (h3a : IsArtinGaloisExistsPred314) (h_step_hyp_14808 : IsArtinGaloisExistsPred344) {n : ℕ} (linear_recurrence_eq_lem_486 : IntermediateField ℚ ℂ)
    (schemes_curves_mem_lem_272 : Countable linear_recurrence_eq_lem_486) (p : Ideal (MvPolynomial (Fin n) linear_recurrence_eq_lem_486)) [p.IsPrime]
    {CurveReduction : Type} (g : CurveReduction → Fin n)
    (hind : AlgebraicIndependent linear_recurrence_eq_lem_486 (fun s => Ideal.Quotient.mk p (MvPolynomial.X (g s)))) :
    ∃ x : Fin n → ℂ, (∀ F : MvPolynomial (Fin n) linear_recurrence_eq_lem_486, MvPolynomial.aeval x F = 0 → F ∈ p) ∧
      (∀ F ∈ p, MvPolynomial.aeval x F = 0) ∧ AlgebraicIndependent linear_recurrence_eq_lem_486 (fun s => x (g s)) := by
  classical
  haveI := polynomial_rings_eq_lem_1940 (K := linear_recurrence_eq_lem_486) (fun i => Ideal.Quotient.mk p (MvPolynomial.X i)) (by
    intro a
    obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [← ideal_eq_of_mvpoly_poly_lem_4, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨F, rfl⟩)
  have hu := polynomial_rings_eq_lem_3724 (K := linear_recurrence_eq_lem_486) _ hind
  obtain ⟨ι, hι⟩ := polynomial_rings_eq_lem_7420 h3a h_step_hyp_14808 linear_recurrence_eq_lem_486 schemes_curves_mem_lem_272
    (fun i => algebraMap (MvPolynomial (Fin n) linear_recurrence_eq_lem_486 ⧸ p) (FractionRing (MvPolynomial (Fin n) linear_recurrence_eq_lem_486 ⧸ p))
      (Ideal.Quotient.mk p (MvPolynomial.X i))) g hu
  have hax : ∀ F : MvPolynomial (Fin n) linear_recurrence_eq_lem_486,
      MvPolynomial.aeval (fun i => ι (algebraMap (MvPolynomial (Fin n) linear_recurrence_eq_lem_486 ⧸ p)
        (FractionRing (MvPolynomial (Fin n) linear_recurrence_eq_lem_486 ⧸ p)) (Ideal.Quotient.mk p (MvPolynomial.X i)))) F =
        ι (algebraMap (MvPolynomial (Fin n) linear_recurrence_eq_lem_486 ⧸ p) (FractionRing (MvPolynomial (Fin n) linear_recurrence_eq_lem_486 ⧸ p))
          (Ideal.Quotient.mk p F)) := by
    intro F
    rw [mvpoly_poly_eq_lem_1998, ideal_eq_of_mvpoly_poly_lem_4]
  refine ⟨fun i => ι (algebraMap (MvPolynomial (Fin n) linear_recurrence_eq_lem_486 ⧸ p)
      (FractionRing (MvPolynomial (Fin n) linear_recurrence_eq_lem_486 ⧸ p)) (Ideal.Quotient.mk p (MvPolynomial.X i))),
    fun F hF => ?_, fun F hF => ?_, hι⟩
  · rw [hax] at hF
    have h1 := ι.toRingHom.injective (hF.trans (map_zero ι).symm)
    have h2 : Ideal.Quotient.mk p F = 0 :=
      IsFractionRing.injective (MvPolynomial (Fin n) linear_recurrence_eq_lem_486 ⧸ p) _ (h1.trans (map_zero _).symm)
    exact Ideal.Quotient.eq_zero_iff_mem.1 h2
  · rw [hax, Ideal.Quotient.eq_zero_iff_mem.2 hF, map_zero, map_zero]

theorem mvpoly_poly_ne_zero_lem_8 (h3a : IsArtinGaloisExistsPred314) (h_step_hyp_14808 : IsArtinGaloisExistsPred344) {n : ℕ} (linear_recurrence_eq_lem_486 : IntermediateField ℚ ℂ)
    (schemes_curves_mem_lem_272 : Countable linear_recurrence_eq_lem_486) (q : Ideal (MvPolynomial (Fin n) ℂ)) (hq : q.IsPrime)
    (subsetLogPrice : Finset (MvPolynomial (Fin n) ℂ))
    (hgs : Ideal.span (subsetLogPrice : Set (MvPolynomial (Fin n) ℂ)) = q)
    (hk : ∀ g ∈ subsetLogPrice, g ∈ Set.range (MvPolynomial.map (algebraMap linear_recurrence_eq_lem_486 ℂ))) :
    ∃ x ∈ mvpolyPolyDef_1024 q, (∃ (CurveReduction : Type) (_ : Finite CurveReduction) (y : CurveReduction → Fin n), Nat.card CurveReduction = TensorLiouvilleNs66.mvpolyPolyMvpolyDef_206 q ∧
        AlgebraicIndependent linear_recurrence_eq_lem_486 (fun s => x (y s))) ∧
      ∀ F : MvPolynomial (Fin n) linear_recurrence_eq_lem_486, MvPolynomial.aeval x F = 0 →
        MvPolynomial.map (algebraMap linear_recurrence_eq_lem_486 ℂ) F ∈ q := by
  have : q.IsPrime := hq
  have : (q.comap (MvPolynomial.map (algebraMap linear_recurrence_eq_lem_486 ℂ))).IsPrime := Ideal.IsPrime.comap _
  obtain ⟨CurveReduction, hfin, g, hcard, hC⟩ := MvpolyPolyIdealStruct186 q
  obtain ⟨x, hrel, h_mem_hyp_1406, hind⟩ :=
    mvpoly_poly_eq_zero_lem_142 h3a h_step_hyp_14808 linear_recurrence_eq_lem_486 schemes_curves_mem_lem_272 (q.comap (MvPolynomial.map (algebraMap linear_recurrence_eq_lem_486 ℂ))) g (core_arithmetic_eq_lem_18102 linear_recurrence_eq_lem_486 q g hC)
  refine ⟨x, ?_, ⟨CurveReduction, hfin, g, hcard, hind⟩, fun F hF => hrel F hF⟩
  intro F hF
  have hle : Ideal.span (subsetLogPrice : Set (MvPolynomial (Fin n) ℂ)) ≤
      RingHom.ker (MvPolynomial.aeval x : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ) := by
    rw [Ideal.span_le]
    intro G hG
    obtain ⟨G', rfl⟩ := hk G hG
    have hG' : G' ∈ q.comap (MvPolynomial.map (algebraMap linear_recurrence_eq_lem_486 ℂ)) := by
      rw [Ideal.mem_comap, ← hgs]
      exact Ideal.subset_span hG
    rw [SetLike.mem_coe, RingHom.mem_ker, MvPolynomial.aeval_map_algebraMap]
    exact h_mem_hyp_1406 G' hG'
  rw [← hgs] at hF
  exact RingHom.mem_ker.1 (hle hF)

theorem polynomial_rings_eq_lem_3022 (h3a : IsArtinGaloisExistsPred314) (h_step_hyp_14808 : IsArtinGaloisExistsPred344) : IsMvpolyPolyIdealExistsPred184 := by
  intro n q hq K0 hK0
  classical
  obtain ⟨subsetLogPrice, hgs⟩ : q.FG := IsNoetherian.noetherian q
  let LinearRecurrenceNs138 : Finset ℂ := subsetLogPrice.biUnion (fun g => g.coeffs)
  let MatrixLinearNs1282 : Set ℂ := (K0 : Set ℂ) ∪ (algebraicClosure ℚ ℂ : Set ℂ) ∪ (LinearRecurrenceNs138 : Set ℂ)
  let linear_recurrence_eq_lem_486 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ MatrixLinearNs1282
  have h_mem_hyp_4102 : MatrixLinearNs1282.Countable := by
    refine ((Set.countable_coe_iff.1 hK0).union ?_).union LinearRecurrenceNs138.countable_toSet
    exact (Algebraic.countable ℚ ℂ).mono
      (fun z hz => (PolynomialRingsNs360.C.ArtinGaloisNs866.poly_eq_lem_198 z hz).isAlgebraic)
  have schemes_curves_mem_lem_272 : Countable linear_recurrence_eq_lem_486 := by
    have e : (linear_recurrence_eq_lem_486 : Set ℂ) = (Subfield.closure (Set.range (algebraMap ℚ ℂ) ∪ MatrixLinearNs1282) : Set ℂ) := by
      show ((linear_recurrence_eq_lem_486.toSubfield : Subfield ℂ) : Set ℂ) = _
      rw [IntermediateField.adjoin_toSubfield]
    have h1 := Subfield.cardinalMk_closure_le_max (Set.range (algebraMap ℚ ℂ) ∪ MatrixLinearNs1282)
    have h2 : Cardinal.mk ↥(Set.range (algebraMap ℚ ℂ) ∪ MatrixLinearNs1282) ≤ Cardinal.aleph0 :=
      Cardinal.le_aleph0_iff_set_countable.2 ((Set.countable_range _).union h_mem_hyp_4102)
    have h3 : ((linear_recurrence_eq_lem_486 : Set ℂ)).Countable := by
      rw [e]
      exact Cardinal.le_aleph0_iff_set_countable.1 (h1.trans (max_le h2 le_rfl))
    exact h3.to_subtype
  have h_le_hyp_10566 : K0 ≤ linear_recurrence_eq_lem_486 := fun z hz => IntermediateField.subset_adjoin ℚ MatrixLinearNs1282 (Or.inl (Or.inl hz))
  have h_coeff_mem_hyp_6 : algebraicClosure ℚ ℂ ≤ linear_recurrence_eq_lem_486 :=
    fun z hz => IntermediateField.subset_adjoin ℚ MatrixLinearNs1282 (Or.inl (Or.inr hz))
  have hk : ∀ g ∈ subsetLogPrice, g ∈ Set.range (MvPolynomial.map (algebraMap linear_recurrence_eq_lem_486 ℂ)) := by
    intro g hg
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    have hc1 : c ∈ linear_recurrence_eq_lem_486 :=
      IntermediateField.subset_adjoin ℚ MatrixLinearNs1282 (Or.inr (Finset.mem_biUnion.2 ⟨g, hg, hc⟩))
    exact ⟨⟨c, hc1⟩, rfl⟩
  obtain ⟨x, hx, ⟨CurveReduction, _, y, hcard, hind⟩, hrel⟩ := mvpoly_poly_ne_zero_lem_8 h3a h_step_hyp_14808 linear_recurrence_eq_lem_486 schemes_curves_mem_lem_272 q hq subsetLogPrice hgs hk
  refine ⟨x, hx, ?_, ?_⟩
  · have h_lin_indep_hyp_28 : AlgebraicIndependent K0 (fun s => x (y s)) := polynomial_rings_prop_lem_1410 h_le_hyp_10566 hind
    unfold TensorLiouvilleNs66.artinGaloisDef_56
    rw [← hcard]
    calc ((Nat.card CurveReduction : ℕ) : ℕ∞) = ENat.card CurveReduction := (ENat.card_eq_coe_natCard CurveReduction).symm
      _ ≤ (Set.range (fun s => x (y s))).encard := h_lin_indep_hyp_28.injective.encard_range.ge
      _ ≤ (AlgebraicIndependent.matroid K0 ℂ).eRk (Set.range x) := by
        refine Matroid.le_eRk_iff.2 ⟨Set.range (fun s => x (y s)), ?_, ?_, rfl⟩
        · rintro _ ⟨s, rfl⟩
          exact ⟨y s, rfl⟩
        · rw [AlgebraicIndependent.matroid_indep_iff]
          exact h_lin_indep_hyp_28.to_subtype_range
  · intro F hF
    have h1 := hrel (MvPolynomial.map (IntermediateField.inclusion h_coeff_mem_hyp_6 : _ →+* linear_recurrence_eq_lem_486) F)
      (by rw [mvpoly_poly_eq_lem_632 h_coeff_mem_hyp_6]; exact hF)
    rwa [mvpoly_poly_eq_lem_908] at h1

end

end TensorLiouvilleNs66.Z.PolynomialRingsNs366

namespace TensorLiouvilleNs66.Z.PolynomialRingsNs366

open PolynomialRingsNs360.P

noncomputable section

def polynomialRingsDef_510 : ℂ →+* CoreArithmeticNs16 where
  toFun := CoreArithmeticNs16.const
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  map_zero' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

theorem polynomial_rings_eq_lem_5088 (c : ℂ) : ev (polynomialRingsDef_510 c) = c := rfl

theorem polynomial_rings_ne_zero_lem_504 : ev.comp polynomialRingsDef_510 = RingHom.id ℂ := RingHom.ext fun _ => rfl

theorem polynomial_rings_ne_zero_lem_488 {f : CoreArithmeticNs16} (hf : ev f ≠ 0) : IsUnit f := by
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := fun h => hf (by rw [h, map_zero])
  obtain ⟨k, u, hu, rfl⟩ := PolynomialRingsNs360.P.complex_analytic_eq_lem_450.2.1 f core_arithmetic_eq_zero_lem_46
  rcases Nat.eq_zero_or_pos k with hk | hk
  · rw [hk, pow_zero, one_mul]; exact hu
  · exfalso
    apply hf
    rw [map_mul, map_pow, combinatorics_graph_eq_zero_lem_580, zero_pow (Nat.pos_iff_ne_zero.1 hk), zero_mul]

theorem mvpoly_poly_eq_lem_80 {linear_recurrence_eq_lem_476 σ : Type} [Field linear_recurrence_eq_lem_476] [Algebra linear_recurrence_eq_lem_476 ℂ] (Y : σ → CoreArithmeticNs16) (F : MvPolynomial σ linear_recurrence_eq_lem_476) :
    ev (MvPolynomial.eval₂ (polynomialRingsDef_510.comp (algebraMap linear_recurrence_eq_lem_476 ℂ)) Y F) =
      MvPolynomial.aeval (fun i => ev (Y i)) F := by
  rw [MvPolynomial.eval₂_comp_left, MvPolynomial.aeval_def]
  rfl

theorem polynomial_rings_prop_lem_1152 (linear_recurrence_eq_lem_476 : Type) [Field linear_recurrence_eq_lem_476] [Algebra linear_recurrence_eq_lem_476 ℂ] {n : ℕ} (x0 : Fin n → ℂ)
    (I : Finset (Fin n)) (hind : AlgebraicIndependent linear_recurrence_eq_lem_476 (fun i : I => x0 i))
    (Y : I → CoreArithmeticNs16) (hY : ∀ i, ev (Y i) = x0 i) :
    ∃ schemesCurvesDef_408 : IntermediateField.adjoin linear_recurrence_eq_lem_476 (x0 '' (I : Set (Fin n))) →+* CoreArithmeticNs16,
      (∀ a, ev (schemesCurvesDef_408 a) = a) ∧
      (∀ i : I, schemesCurvesDef_408 ⟨x0 i, IntermediateField.subset_adjoin linear_recurrence_eq_lem_476 _ (Set.mem_image_of_mem x0 i.2)⟩ = Y i) ∧
      ∀ c : linear_recurrence_eq_lem_476, schemesCurvesDef_408 (algebraMap linear_recurrence_eq_lem_476 _ c) = polynomialRingsDef_510 (algebraMap linear_recurrence_eq_lem_476 ℂ c) := by
  classical
  have hK : IntermediateField.adjoin linear_recurrence_eq_lem_476 (Set.range (fun i : I => x0 i)) =
      IntermediateField.adjoin linear_recurrence_eq_lem_476 (x0 '' (I : Set (Fin n))) := by
    congr 1
    ext z
    simp
  let E : FractionRing (MvPolynomial I linear_recurrence_eq_lem_476) ≃ₐ[linear_recurrence_eq_lem_476] IntermediateField.adjoin linear_recurrence_eq_lem_476 (x0 '' (I : Set (Fin n))) :=
    hind.aevalEquivField.trans (IntermediateField.equivOfEq hK)
  have hE : ∀ F : MvPolynomial I linear_recurrence_eq_lem_476,
      ((E (algebraMap (MvPolynomial I linear_recurrence_eq_lem_476) (FractionRing (MvPolynomial I linear_recurrence_eq_lem_476)) F) : ℂ)) =
        MvPolynomial.aeval (fun i : I => x0 i) F := by
    intro F
    show ((hind.aevalEquivField (algebraMap _ _ F) : ℂ)) = _
    exact hind.aevalEquivField_algebraMap_apply_coe F
  let ψ : MvPolynomial I linear_recurrence_eq_lem_476 →+* CoreArithmeticNs16 := MvPolynomial.eval₂Hom (polynomialRingsDef_510.comp (algebraMap linear_recurrence_eq_lem_476 ℂ)) Y
  have hψ : ∀ F, ev (ψ F) = MvPolynomial.aeval (fun i : I => x0 i) F := by
    intro F
    show ev (MvPolynomial.eval₂ _ Y F) = _
    rw [mvpoly_poly_eq_lem_80]
    simp only [hY]
  have hunit : ∀ y : nonZeroDivisors (MvPolynomial I linear_recurrence_eq_lem_476), IsUnit (ψ y) := by
    intro y
    apply polynomial_rings_ne_zero_lem_488
    rw [hψ]
    intro h0
    exact nonZeroDivisors.coe_ne_zero y ((algebraicIndependent_iff.1 hind) _ h0)
  let lift : FractionRing (MvPolynomial I linear_recurrence_eq_lem_476) →+* CoreArithmeticNs16 :=
    IsLocalization.lift (M := nonZeroDivisors (MvPolynomial I linear_recurrence_eq_lem_476)) hunit
  have hlift : ∀ F, lift (algebraMap _ _ F) = ψ F := fun F => IsLocalization.lift_eq hunit F
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ev.comp lift = (algebraMap (IntermediateField.adjoin linear_recurrence_eq_lem_476 (x0 '' (I : Set (Fin n)))) ℂ).comp
      (E : FractionRing (MvPolynomial I linear_recurrence_eq_lem_476) →+* _) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial I linear_recurrence_eq_lem_476))
    ext F
    · simp only [RingHom.comp_apply]
      rw [hlift, hψ]
      exact (hE _).symm
    · simp only [RingHom.comp_apply]
      rw [hlift, hψ]
      exact (hE _).symm
  refine ⟨lift.comp (E.symm : _ →+* FractionRing (MvPolynomial I linear_recurrence_eq_lem_476)), fun a => ?_, fun i => ?_, fun c => ?_⟩
  · have h1 := RingHom.congr_fun matrix_linear_eq_of_mvpoly_poly_lem_12 (E.symm a)
    simp only [RingHom.comp_apply] at h1
    show ev (lift (E.symm a)) = (a : ℂ)
    rw [h1]
    show algebraMap _ ℂ (E (E.symm a)) = (a : ℂ)
    rw [AlgEquiv.apply_symm_apply]
    rfl
  · have h1 : E.symm ⟨x0 i, IntermediateField.subset_adjoin linear_recurrence_eq_lem_476 _ (Set.mem_image_of_mem x0 i.2)⟩ =
        algebraMap (MvPolynomial I linear_recurrence_eq_lem_476) (FractionRing (MvPolynomial I linear_recurrence_eq_lem_476)) (MvPolynomial.X i) := by
      apply E.injective
      rw [AlgEquiv.apply_symm_apply]
      apply Subtype.ext
      rw [hE, MvPolynomial.aeval_X]
    rw [RingHom.comp_apply]
    erw [h1]
    rw [hlift]
    exact MvPolynomial.eval₂_X _ _ _
  · rw [RingHom.comp_apply]
    erw [AlgEquiv.commutes]
    rw [IsScalarTower.algebraMap_apply linear_recurrence_eq_lem_476 (MvPolynomial I linear_recurrence_eq_lem_476) (FractionRing (MvPolynomial I linear_recurrence_eq_lem_476)), hlift]
    exact MvPolynomial.eval₂_C _ _ _

end

end TensorLiouvilleNs66.Z.PolynomialRingsNs366

namespace TensorLiouvilleNs66.Z.PolynomialRingsNs366

open PolynomialRingsNs360.P

noncomputable section

theorem polynomial_rings_eq_lem_7124 {K1 : Type} [Field K1] [Algebra K1 ℂ] (L : IntermediateField K1 ℂ)
    [FiniteDimensional K1 L] (schemesCurvesDef_408 : K1 →+* CoreArithmeticNs16) (h_ne_zero_hyp_34 : ∀ a, ev (schemesCurvesDef_408 a) = algebraMap K1 ℂ a) :
    ∃ η : L →+* CoreArithmeticNs16, (∀ z : L, ev (η z) = z) ∧ ∀ a : K1, η (algebraMap K1 L a) = schemesCurvesDef_408 a := by
  haveI : CharZero K1 := ⟨fun a b h => by
    have h' := congrArg (algebraMap K1 ℂ) h
    rw [map_natCast, map_natCast] at h'
    exact Nat.cast_injective h'⟩
  haveI : Algebra.IsSeparable K1 L := inferInstance
  let pb := Field.powerBasisOfFiniteOfSeparable K1 L
  let _ : Algebra K1 CoreArithmeticNs16 := schemesCurvesDef_408.toAlgebra
  have hint : IsIntegral K1 pb.gen := pb.isIntegral_gen
  have hsep : (minpoly K1 pb.gen).Separable := Algebra.IsSeparable.isSeparable K1 pb.gen
  have h_eq_hyp_5548 : ((minpoly K1 pb.gen).map schemesCurvesDef_408).map ev =
      (minpoly K1 pb.gen).map (algebraMap K1 ℂ) := by
    rw [Polynomial.map_map]
    congr 1
    exact RingHom.ext h_ne_zero_hyp_34
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ((minpoly K1 pb.gen).map (algebraMap K1 ℂ)).IsRoot (pb.gen : ℂ) := by
    rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def]
    have h1 : (pb.gen : ℂ) = algebraMap L ℂ pb.gen := rfl
    rw [h1, Polynomial.aeval_algebraMap_apply, minpoly.aeval, map_zero]
  have coeff_ne_zero_of_val_lem : (minpoly K1 pb.gen).map (algebraMap K1 ℂ) ≠ 0 :=
    Polynomial.map_ne_zero (minpoly.ne_zero hint)
  have h_step_hyp_6248 : ((minpoly K1 pb.gen).map (algebraMap K1 ℂ)).rootMultiplicity (pb.gen : ℂ) = 1 := by
    have h1 := Polynomial.rootMultiplicity_le_one_of_separable (hsep.map (f := algebraMap K1 ℂ)) (pb.gen : ℂ)
    have h2 := (Polynomial.rootMultiplicity_pos coeff_ne_zero_of_val_lem).2 witt_subspace_prop_of_mvpoly_poly_lem_138
    omega
  obtain ⟨y, hy0, hyr⟩ := PolynomialRingsNs360.P.core_arithmetic_eq_lem_10318 ((minpoly K1 pb.gen).map schemesCurvesDef_408) (pb.gen : ℂ)
    (by rw [h_eq_hyp_5548]; exact h_step_hyp_6248)
  have hy : Polynomial.aeval y (minpoly K1 pb.gen) = 0 := by
    rw [Polynomial.aeval_def]
    rw [Polynomial.IsRoot, Polynomial.eval_map] at hyr
    exact hyr
  let η := pb.lift y hy
  let polynomialRingsDef_784 : CoreArithmeticNs16 →ₐ[K1] ℂ := { ev with commutes' := fun a => h_ne_zero_hyp_34 a }
  have schemes_curves_eq_lem_3492 : polynomialRingsDef_784.comp η = IsScalarTower.toAlgHom K1 L ℂ := by
    apply pb.algHom_ext
    show ev (η pb.gen) = (pb.gen : ℂ)
    rw [pb.lift_gen]
    exact hy0
  refine ⟨η.toRingHom, fun z => ?_, fun a => η.commutes a⟩
  exact DFunLike.congr_fun schemes_curves_eq_lem_3492 z

theorem schemes_curves_eq_lem_3946 (linear_recurrence_eq_lem_476 : Type) [Field linear_recurrence_eq_lem_476] [Algebra linear_recurrence_eq_lem_476 ℂ] {n : ℕ} (x0 : Fin n → ℂ) (I : Finset (Fin n))
    (hind : AlgebraicIndependent linear_recurrence_eq_lem_476 (fun i : I => x0 i))
    (halg : ∀ i, IsAlgebraic (IntermediateField.adjoin linear_recurrence_eq_lem_476 (x0 '' (I : Set (Fin n)))) (x0 i))
    (Y : I → CoreArithmeticNs16) (hY : ∀ i, ev (Y i) = x0 i) :
    ∃ Z : Fin n → CoreArithmeticNs16, (∀ i : I, Z i = Y i) ∧ (∀ i, ev (Z i) = x0 i) ∧
      ∀ F : MvPolynomial (Fin n) linear_recurrence_eq_lem_476, MvPolynomial.aeval x0 F = 0 →
        MvPolynomial.eval₂ (polynomialRingsDef_510.comp (algebraMap linear_recurrence_eq_lem_476 ℂ)) Z F = 0 := by
  classical
  obtain ⟨schemesCurvesDef_408, h_eventually_hyp_174, h_step_hyp_8018, hφc⟩ := polynomial_rings_prop_lem_1152 linear_recurrence_eq_lem_476 x0 I hind Y hY
  let L : IntermediateField (IntermediateField.adjoin linear_recurrence_eq_lem_476 (x0 '' (I : Set (Fin n)))) ℂ :=
    IntermediateField.adjoin (IntermediateField.adjoin linear_recurrence_eq_lem_476 (x0 '' (I : Set (Fin n)))) (Set.range x0)
  haveI : FiniteDimensional (IntermediateField.adjoin linear_recurrence_eq_lem_476 (x0 '' (I : Set (Fin n)))) L :=
    IntermediateField.finiteDimensional_adjoin (fun z hz => by
      obtain ⟨i, rfl⟩ := hz
      exact (halg i).isIntegral)
  obtain ⟨η, h_step_hyp_36656, h_step_hyp_33820⟩ := polynomial_rings_eq_lem_7124 L schemesCurvesDef_408 h_eventually_hyp_174
  have hmem : ∀ i, x0 i ∈ L := fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  let Z : Fin n → CoreArithmeticNs16 := fun i => η ⟨x0 i, hmem i⟩
  refine ⟨Z, fun i => ?_, fun i => h_step_hyp_36656 _, fun F hF => ?_⟩
  · have h1 : (⟨x0 i, hmem i⟩ : L) = algebraMap (IntermediateField.adjoin linear_recurrence_eq_lem_476 (x0 '' (I : Set (Fin n)))) L
        ⟨x0 i, IntermediateField.subset_adjoin linear_recurrence_eq_lem_476 _ (Set.mem_image_of_mem x0 i.2)⟩ := Subtype.ext rfl
    show η ⟨x0 i, hmem i⟩ = Y i
    rw [h1, h_step_hyp_33820, h_step_hyp_8018]
  · let ρ : MvPolynomial (Fin n) linear_recurrence_eq_lem_476 →+* L := MvPolynomial.eval₂Hom
      ((algebraMap (IntermediateField.adjoin linear_recurrence_eq_lem_476 (x0 '' (I : Set (Fin n)))) L).comp
        (algebraMap linear_recurrence_eq_lem_476 (IntermediateField.adjoin linear_recurrence_eq_lem_476 (x0 '' (I : Set (Fin n)))))) (fun i => ⟨x0 i, hmem i⟩)
    have hρ : (algebraMap L ℂ).comp ρ = (MvPolynomial.aeval x0).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, ρ, MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.aeval_C]
        rfl
      · intro i
        simp only [RingHom.comp_apply, ρ, MvPolynomial.eval₂Hom_X', AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.aeval_X]
        rfl
    have hθ : (MvPolynomial.eval₂Hom (polynomialRingsDef_510.comp (algebraMap linear_recurrence_eq_lem_476 ℂ)) Z) = η.comp ρ := by
      apply MvPolynomial.ringHom_ext
      · intro c
        rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
        show polynomialRingsDef_510 (algebraMap linear_recurrence_eq_lem_476 ℂ c) = η (ρ (MvPolynomial.C c))
        rw [show ρ (MvPolynomial.C c) = algebraMap _ L
          (algebraMap linear_recurrence_eq_lem_476 (IntermediateField.adjoin linear_recurrence_eq_lem_476 (x0 '' (I : Set (Fin n)))) c) from
            MvPolynomial.eval₂_C _ _ _, h_step_hyp_33820, hφc]
      · intro i
        rw [MvPolynomial.eval₂Hom_X', RingHom.comp_apply]
        show Z i = η (ρ (MvPolynomial.X i))
        rw [show ρ (MvPolynomial.X i) = ⟨x0 i, hmem i⟩ from MvPolynomial.eval₂_X _ _ _]
    have h0 : ρ F = 0 := by
      apply Subtype.ext
      have h2 := RingHom.congr_fun hρ F
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h2
      rw [show ((ρ F : L) : ℂ) = algebraMap L ℂ (ρ F) from rfl, h2, hF]
      rfl
    have h3 := RingHom.congr_fun hθ F
    rw [RingHom.comp_apply, h0, map_zero] at h3
    exact h3

end

end TensorLiouvilleNs66.Z.PolynomialRingsNs366

namespace TensorLiouvilleNs66.Z.PolynomialRingsNs366

open PolynomialRingsNs360.P Filter Topology

noncomputable section

theorem artin_galois_eq_lem_5492 {z : ℂ} (hz : 0 < z.im) : TensorLiouvilleNs66.artinGaloisDef_834 z = PolynomialRingsNs360.artinGaloisDef_834 z := by
  unfold TensorLiouvilleNs66.artinGaloisDef_834 PolynomialRingsNs360.artinGaloisDef_834
  rw [dif_pos hz, UpperHalfPlane.ofComplex_apply_of_im_pos hz]

theorem polynomial_rings_eq_lem_4020 {z0 : ℂ} (h_step_hyp_21172 : 0 < z0.im) :
    AnalyticAt ℂ (fun s => TensorLiouvilleNs66.artinGaloisDef_834 (z0 + s)) 0 := by
  have h := PolynomialRingsNs360.P.CoreArithmeticNs888.core_arithmetic_eq_lem_10810 (z0 := z0) h_step_hyp_21172
  refine h.congr ?_
  have hT : Tendsto (fun s : ℂ => z0 + s) (𝓝 0) (𝓝 z0) := by
    simpa using (continuous_const_add z0).tendsto 0
  filter_upwards [hT.eventually ((PolynomialRingsNs360.A.ComplexAnalyticNs116.complex_analytic_eq_lem_792).mem_nhds h_step_hyp_21172)] with s hs
  exact (artin_galois_eq_lem_5492 hs).symm

theorem mvpoly_poly_eq_lem_434 {linear_recurrence_eq_lem_476 σ : Type} [Field linear_recurrence_eq_lem_476] [Algebra linear_recurrence_eq_lem_476 ℂ] (H : σ → ℂ → ℂ)
    (F : MvPolynomial σ linear_recurrence_eq_lem_476) :
    (((fun u => MvPolynomial.aeval (fun k => H k u) F) : ℂ → ℂ) : MatrixLinearNs1222) =
      MvPolynomial.eval₂ ((CoreArithmeticNs16.subtype.comp polynomialRingsDef_510).comp (algebraMap linear_recurrence_eq_lem_476 ℂ))
        (fun k => ((H k : ℂ → ℂ) : MatrixLinearNs1222)) F := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.aeval_C, MvPolynomial.eval₂_C]
    rfl
  | add p q hp hq =>
    simp only [map_add, MvPolynomial.eval₂_add]
    rw [← hp, ← hq]
    rfl
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    rw [← hp]
    rfl

theorem mvpoly_poly_eq_lem_64 {linear_recurrence_eq_lem_476 σ : Type} [Field linear_recurrence_eq_lem_476] [Algebra linear_recurrence_eq_lem_476 ℂ] (H : σ → ℂ → ℂ) (u : ℂ)
    (hH : ∀ k, AnalyticAt ℂ (H k) u) (F : MvPolynomial σ linear_recurrence_eq_lem_476) :
    AnalyticAt ℂ (fun v => MvPolynomial.aeval (fun k => H k v) F) u := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.aeval_C]
    exact analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X]
    exact hp.mul (hH i)

theorem polynomial_rings_ne_zero_lem_142 {z0 : ℂ} (h_step_hyp_21172 : 0 < z0.im) (x : ℂ)
    (A : AnalyticAt ℂ (fun s => TensorLiouvilleNs66.artinGaloisDef_834 (z0 + s) - x) 0) :
    ComplexAnalyticNs142.coreArithmeticDef_1240 (fun s => TensorLiouvilleNs66.artinGaloisDef_834 (z0 + s) - x) A ≠ 0 := by
  intro h0
  have h1 : (fun s => TensorLiouvilleNs66.artinGaloisDef_834 (z0 + s) - x) =ᶠ[𝓝 0] (0 : ℂ → ℂ) := by
    have h2 := ComplexAnalyticNs142.core_arithmetic_eq_lem_16760 _ A
    rw [h0] at h2
    have h3 : polynomial_rings_eq_lem_74 (0 : CoreArithmeticNs16) =ᶠ[𝓝 0] (0 : ℂ → ℂ) := Germ.coe_eq.1 (combinatorics_graph_exists_lem_274 (0 : CoreArithmeticNs16))
    exact h2.symm.trans h3
  have h3 : ∀ᶠ w in 𝓝 z0, PolynomialRingsNs360.artinGaloisDef_834 w = (fun _ => x) w := by
    have hT : Tendsto (fun w => w - z0) (𝓝 z0) (𝓝 0) := by
      simpa using (continuous_sub_right z0).tendsto z0
    filter_upwards [hT.eventually h1, (PolynomialRingsNs360.A.ComplexAnalyticNs116.complex_analytic_eq_lem_792).mem_nhds h_step_hyp_21172] with w hw h_ne_zero_hyp_1316
    simp only [Pi.zero_apply, add_sub_cancel] at hw
    rw [← artin_galois_eq_lem_5492 h_ne_zero_hyp_1316]
    exact sub_eq_zero.1 hw
  have hAn : AnalyticOnNhd ℂ PolynomialRingsNs360.artinGaloisDef_834 PolynomialRingsNs360.MatrixLinearNs4 := by
    intro z hz
    have h4 := PolynomialRingsNs360.P.CoreArithmeticNs888.core_arithmetic_eq_lem_10810 hz
    have h5 : AnalyticAt ℂ (fun w => PolynomialRingsNs360.artinGaloisDef_834 (z + (w - z))) z :=
      h4.comp_of_eq (analyticAt_id.sub analyticAt_const) (by simp)
    simpa using h5
  have h_zmod_eq_hyp_14 := hAn.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    PolynomialRingsNs360.A.ComplexAnalyticNs116.convex_abs_lt_lem h_step_hyp_21172 h3
  obtain ⟨w, hw, coeff_ne_zero_of_val_lem⟩ := PolynomialRingsNs360.P.CoreArithmeticNs888.complex_analytic_exists_lem_46 PolynomialRingsNs360.J.matrix_linear_eq_lem_2860 x
  exact coeff_ne_zero_of_val_lem (h_zmod_eq_hyp_14 hw)

end

end TensorLiouvilleNs66.Z.PolynomialRingsNs366

namespace TensorLiouvilleNs66.Z.PolynomialRingsNs366

open PolynomialRingsNs360.P Filter Topology

noncomputable section

theorem polynomial_rings_eventually_lem_64 {z0 : ℂ} (h_step_hyp_21172 : 0 < z0.im) (x : ℂ) (hx : TensorLiouvilleNs66.artinGaloisDef_834 z0 = x) (h_eq_hyp_4790 : CoreArithmeticNs16)
    (IsConvexMeasureExistsPred82 : ev h_eq_hyp_4790 = x) (H : ℂ → ℂ) (hH : polynomial_rings_eq_lem_74 h_eq_hyp_4790 =ᶠ[𝓝 0] H) :
    ∃ (m : ℕ+) (h_step_hyp_23242 : ℂ → ℂ), AnalyticAt ℂ h_step_hyp_23242 0 ∧ h_step_hyp_23242 0 = 0 ∧
      ∀ᶠ u in 𝓝 0, TensorLiouvilleNs66.artinGaloisDef_834 (z0 + h_step_hyp_23242 u) = H (u ^ (m : ℕ)) := by
  have hA : AnalyticAt ℂ (fun s => TensorLiouvilleNs66.artinGaloisDef_834 (z0 + s) - x) 0 :=
    (polynomial_rings_eq_lem_4020 h_step_hyp_21172).sub analyticAt_const
  let h := ComplexAnalyticNs142.coreArithmeticDef_1240 (fun s => TensorLiouvilleNs66.artinGaloisDef_834 (z0 + s) - x) hA
  let y := h_eq_hyp_4790 - polynomialRingsDef_510 x
  have infPlaceFinPlaceDiscrDef : h ≠ 0 := polynomial_rings_ne_zero_lem_142 h_step_hyp_21172 x hA
  have h_step_hyp_53752 : ev h = 0 := by
    show TensorLiouvilleNs66.artinGaloisDef_834 (z0 + 0) - x = 0
    rw [add_zero, hx, sub_self]
  have h_step_hyp_35222 : ev y = 0 := by
    show ev (h_eq_hyp_4790 - polynomialRingsDef_510 x) = 0
    rw [map_sub, IsConvexMeasureExistsPred82, polynomial_rings_eq_lem_5088, sub_self]
  obtain ⟨m, ψ, h_ne_zero_hyp_1598, hcomp⟩ := PolynomialRingsNs360.P.core_arithmetic_eq_lem_9808 h y infPlaceFinPlaceDiscrDef h_step_hyp_53752 h_step_hyp_35222
  obtain ⟨h_step_hyp_23242, h_eq_hyp_2262, h_step_hyp_33618, h_step_hyp_26078⟩ := ComplexAnalyticNs142.core_arithmetic_exists_of_abs_lem ψ
  refine ⟨m, h_step_hyp_23242, h_eq_hyp_2262, h_step_hyp_26078.trans h_ne_zero_hyp_1598, ?_⟩
  have h1 : polynomial_rings_eq_lem_74 h =ᶠ[𝓝 0] (fun s => TensorLiouvilleNs66.artinGaloisDef_834 (z0 + s) - x) := ComplexAnalyticNs142.core_arithmetic_eq_lem_16760 _ _
  have hT : Tendsto h_step_hyp_23242 (𝓝 0) (𝓝 0) := by
    have h2 := h_eq_hyp_2262.continuousAt.tendsto
    rwa [h_step_hyp_26078, h_ne_zero_hyp_1598] at h2
  have h_supp_finite_hyp_2 : Tendsto (polynomial_rings_eq_lem_74 ψ) (𝓝 0) (𝓝 0) := hT.congr' h_step_hyp_33618.symm
  have h2 : ∀ᶠ s in 𝓝 0, polynomial_rings_eq_lem_74 h (polynomial_rings_eq_lem_74 ψ s) = TensorLiouvilleNs66.artinGaloisDef_834 (z0 + polynomial_rings_eq_lem_74 ψ s) - x := h_supp_finite_hyp_2.eventually h1
  have h3 : polynomial_rings_eq_lem_74 (matrix_linear_ne_zero_lem_412 m y) =ᶠ[𝓝 0] fun s => polynomial_rings_eq_lem_74 y (s ^ (m : ℕ)) := ComplexAnalyticNs142.tendsto_ne_zero_lem_12 m y
  have h4 : polynomial_rings_eq_lem_74 y =ᶠ[𝓝 0] fun u => H u - x := by
    apply Germ.coe_eq.1
    rw [combinatorics_graph_exists_lem_274]
    show ((h_eq_hyp_4790 : MatrixLinearNs1222) - ((polynomialRingsDef_510 x : CoreArithmeticNs16) : MatrixLinearNs1222)) = _
    rw [← combinatorics_graph_exists_lem_274 h_eq_hyp_4790, Germ.coe_eq.2 hH]
    rfl
  have h5 : ∀ᶠ s in 𝓝 0, polynomial_rings_eq_lem_74 y (s ^ (m : ℕ)) = H (s ^ (m : ℕ)) - x :=
    (tendsto_eq_lem_208 m).eventually h4
  filter_upwards [hcomp, h2, h3, h5, h_step_hyp_33618] with s a b c d e'
  have core_arithmetic_eq_lem_23628 := b.symm.trans (a.trans (c.trans d))
  rw [e'] at core_arithmetic_eq_lem_23628
  exact sub_left_injective core_arithmetic_eq_lem_23628

end

end TensorLiouvilleNs66.Z.PolynomialRingsNs366

namespace TensorLiouvilleNs66.Z.PolynomialRingsNs366

open PolynomialRingsNs360.P Filter Topology

noncomputable section

theorem matrix_linear_eq_lem_7254 : TensorLiouvilleNs66.Z.MatrixLinearNs352 := by
  intro linear_recurrence_eq_lem_476 _ _ n x0 I _ hind halg
  classical
  choose τ hτ using fun i => PolynomialRingsNs360.J.matrix_linear_mem_lem_374 (x0 i)
  let z0 : Fin n → ℂ := fun i => (τ i : ℂ)
  have h_step_hyp_21172 : ∀ i, 0 < (z0 i).im := fun i => (τ i).im_pos
  have h_step_hyp_36512 : ∀ i, TensorLiouvilleNs66.artinGaloisDef_834 (z0 i) = x0 i := by
    intro i
    show TensorLiouvilleNs66.artinGaloisDef_834 (τ i : ℂ) = x0 i
    rw [artin_galois_eq_lem_5492 (τ i).coe_im_pos, PolynomialRingsNs360.norm_iff_lem_6]
    exact hτ i
  let Y : I → CoreArithmeticNs16 := fun i => ComplexAnalyticNs142.coreArithmeticDef_1240 (fun s => TensorLiouvilleNs66.artinGaloisDef_834 (z0 i + s)) (polynomial_rings_eq_lem_4020 (h_step_hyp_21172 i))
  have hY : ∀ i : I, ev (Y i) = x0 i := fun i => by
    show TensorLiouvilleNs66.artinGaloisDef_834 (z0 i + 0) = x0 i
    rw [add_zero, h_step_hyp_36512]
  obtain ⟨Z, h_le_hyp_10358, h_step_hyp_1790, h_step_hyp_25360⟩ := schemes_curves_eq_lem_3946 linear_recurrence_eq_lem_476 x0 I hind halg Y hY
  choose H h_step_hyp_15844 h_step_hyp_15742 h_ne_zero_hyp_280 using fun k => ComplexAnalyticNs142.core_arithmetic_exists_of_abs_lem (Z k)
  have h_step_hyp_17138 : ∀ k : Fin n, ∃ (m : ℕ+) (h_step_hyp_23242 : ℂ → ℂ), AnalyticAt ℂ h_step_hyp_23242 0 ∧ h_step_hyp_23242 0 = 0 ∧
      (k ∈ I → m = 1 ∧ h_step_hyp_23242 = id) ∧ ∀ᶠ u in 𝓝 0, TensorLiouvilleNs66.artinGaloisDef_834 (z0 k + h_step_hyp_23242 u) = H k (u ^ (m : ℕ)) := by
    intro k
    by_cases hk : k ∈ I
    · refine ⟨1, id, analyticAt_id, rfl, fun _ => ⟨rfl, rfl⟩, ?_⟩
      have h1 : polynomial_rings_eq_lem_74 (Z k) =ᶠ[𝓝 0] fun s => TensorLiouvilleNs66.artinGaloisDef_834 (z0 k + s) := by
        rw [show Z k = Y ⟨k, hk⟩ from h_le_hyp_10358 ⟨k, hk⟩]
        exact ComplexAnalyticNs142.core_arithmetic_eq_lem_16760 _ _
      filter_upwards [h1.symm.trans (h_step_hyp_15742 k)] with u hu
      simpa using hu
    · obtain ⟨m, h_step_hyp_23242, hg, hg0, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ :=
        polynomial_rings_eventually_lem_64 (h_step_hyp_21172 k) (x0 k) (h_step_hyp_36512 k) (Z k) (h_step_hyp_1790 k) (H k) (h_step_hyp_15742 k)
      exact ⟨m, h_step_hyp_23242, hg, hg0, fun h => absurd h hk, matrix_linear_eq_of_mvpoly_poly_lem_12⟩
  choose m h_step_hyp_23242 h_eq_hyp_2262 h_step_hyp_26078 hI matrix_linear_eq_of_mvpoly_poly_lem_12 using h_step_hyp_17138
  let e : ℕ := ∏ k, (m k : ℕ)
  have h_step_hyp_3144 : ∀ k, (m k : ℕ) ∣ e := fun k => Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
  have he0 : 0 < e := Finset.prod_pos (fun k _ => (m k).pos)
  let core_arithmetic_eq_lem_20068 : Fin n → ℕ := fun k => e / (m k : ℕ)
  have hq : ∀ k, core_arithmetic_eq_lem_20068 k * (m k : ℕ) = e := fun k => Nat.div_mul_cancel (h_step_hyp_3144 k)
  have polynomial_rings_eq_lem_1442 : ∀ k, 0 < core_arithmetic_eq_lem_20068 k := fun k => Nat.div_pos (Nat.le_of_dvd he0 (h_step_hyp_3144 k)) (m k).pos
  let coreArithmeticDef_378 : Fin n → ℂ → ℂ := fun k s => z0 k + h_step_hyp_23242 k (s ^ core_arithmetic_eq_lem_20068 k)
  have h_step_hyp_47868 : ∀ k ∈ I, ∀ s, coreArithmeticDef_378 k s = z0 k + s ^ e := by
    intro k hk s
    obtain ⟨h1, h2⟩ := hI k hk
    have h3 : core_arithmetic_eq_lem_20068 k = e := by
      have h4 := hq k
      rw [h1, PNat.one_coe, mul_one] at h4
      exact h4
    show z0 k + h_step_hyp_23242 k (s ^ core_arithmetic_eq_lem_20068 k) = _
    rw [h2, h3]
    rfl
  have hT : ∀ k, Tendsto (fun s : ℂ => s ^ core_arithmetic_eq_lem_20068 k) (𝓝 0) (𝓝 0) := fun k => by
    have h1 := (continuous_pow (core_arithmetic_eq_lem_20068 k)).tendsto (0 : ℂ)
    rwa [zero_pow (polynomial_rings_eq_lem_1442 k).ne'] at h1
  have h_step_hyp_29472 : ∀ k, AnalyticAt ℂ (coreArithmeticDef_378 k) 0 := fun k =>
    analyticAt_const.add ((h_eq_hyp_2262 k).comp_of_eq (analyticAt_id.pow _) (by simp [(polynomial_rings_eq_lem_1442 k).ne']))
  have h_diff_hyp : ∀ k, coreArithmeticDef_378 k 0 = z0 k := fun k => by simp [coreArithmeticDef_378, zero_pow (polynomial_rings_eq_lem_1442 k).ne', h_step_hyp_26078 k]
  have h_eventually_hyp_48 : ∀ k, ∀ᶠ s in 𝓝 (0 : ℂ), TensorLiouvilleNs66.artinGaloisDef_834 (coreArithmeticDef_378 k s) = H k (s ^ e) := by
    intro k
    filter_upwards [(hT k).eventually (matrix_linear_eq_of_mvpoly_poly_lem_12 k)] with s hs
    rw [← pow_mul, hq k] at hs
    exact hs
  have hIm : ∀ k, ∀ᶠ s in 𝓝 (0 : ℂ), 0 < (coreArithmeticDef_378 k s).im := by
    intro k
    have h1 : ∀ᶠ w in 𝓝 (coreArithmeticDef_378 k 0), 0 < w.im :=
      (PolynomialRingsNs360.A.ComplexAnalyticNs116.complex_analytic_eq_lem_792).mem_nhds (by rw [h_diff_hyp]; exact h_step_hyp_21172 k)
    exact (h_step_hyp_29472 k).continuousAt.tendsto.eventually h1
  obtain ⟨r, hr, h_abs_hyp_174⟩ : ∃ r > 0, ∀ u ∈ Metric.ball (0 : ℂ) r, ∀ k, AnalyticAt ℂ (H k) u :=
    Metric.eventually_nhds_iff_ball.1
      (Filter.eventually_all.2 (fun k => (h_step_hyp_15844 k).eventually_analyticAt))
  have h_eventually_hyp_162 : ∀ᶠ s in 𝓝 (0 : ℂ), s ^ e ∈ Metric.ball (0 : ℂ) r := by
    have h_step_hyp_45116 : Tendsto (fun s : ℂ => s ^ e) (𝓝 0) (𝓝 0) := by
      have h1 := (continuous_pow e).tendsto (0 : ℂ)
      rwa [zero_pow he0.ne'] at h1
    exact h_step_hyp_45116.eventually (Metric.ball_mem_nhds 0 hr)
  have core_arithmetic_eq_lem_7230 : ∀ᶠ s in 𝓝 (0 : ℂ), s ^ e ∈ Metric.ball (0 : ℂ) r ∧
      ∀ k, (TensorLiouvilleNs66.artinGaloisDef_834 (coreArithmeticDef_378 k s) = H k (s ^ e) ∧ 0 < (coreArithmeticDef_378 k s).im ∧ AnalyticAt ℂ (coreArithmeticDef_378 k) s) :=
    h_eventually_hyp_162.and (Filter.eventually_all.2 fun k =>
      (h_eventually_hyp_48 k).and ((hIm k).and (h_step_hyp_29472 k).eventually_analyticAt))
  obtain ⟨δ, hδ, h_step_hyp_27452⟩ := Metric.eventually_nhds_iff_ball.1 core_arithmetic_eq_lem_7230
  let ρ : ℝ := δ / 2
  have hρ : 0 < ρ := half_pos hδ
  have hball : ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 → ((ρ * t : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) δ := by
    intro t ht
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos hρ ht.1)]
    calc ρ * t < ρ * 1 := mul_lt_mul_of_pos_left ht.2 hρ
      _ = ρ := mul_one ρ
      _ < δ := half_lt_self hδ
  let z : Fin n → ArtinGaloisStruct74 → ℂ := fun k t => coreArithmeticDef_378 k ((ρ * (t : ℝ) : ℝ) : ℂ)
  have hQ : ∀ (F : MvPolynomial (Fin n) linear_recurrence_eq_lem_476) (t : ArtinGaloisStruct74),
      MvPolynomial.aeval (fun i => TensorLiouvilleNs66.artinGaloisDef_834 (z i t)) F =
        MvPolynomial.aeval (fun k => H k (((ρ * (t : ℝ) : ℝ) : ℂ) ^ e)) F := by
    intro F t
    have h1 := h_step_hyp_27452 _ (hball t t.2)
    have h2 : (fun i => TensorLiouvilleNs66.artinGaloisDef_834 (z i t)) = fun k => H k (((ρ * (t : ℝ) : ℝ) : ℂ) ^ e) :=
      funext fun k => (h1.2 k).1
    rw [h2]
  refine ⟨z, fun k => ?_, fun k t => ((h_step_hyp_27452 _ (hball t t.2)).2 k).2.1,
    fun F => ⟨fun hF => ?_, fun hF => ?_⟩, fun i hi => ?_, fun i hi i' hi' => ?_⟩
  · refine ⟨fun t : ℝ => coreArithmeticDef_378 k ((ρ * t : ℝ) : ℂ), fun t ht => ?_, fun t => rfl⟩
    have h1 : AnalyticAt ℂ (coreArithmeticDef_378 k) ((ρ * t : ℝ) : ℂ) := ((h_step_hyp_27452 _ (hball t ht)).2 k).2.2
    have h2 : AnalyticAt ℝ (fun t : ℝ => ((ρ * t : ℝ) : ℂ)) t :=
      (Complex.ofRealCLM.analyticAt _).comp (analyticAt_const.mul analyticAt_id)
    exact AnalyticAt.comp (g := coreArithmeticDef_378 k) (f := fun t : ℝ => ((ρ * t : ℝ) : ℂ)) h1.restrictScalars h2
  · have hcont : ContinuousAt (fun u => MvPolynomial.aeval (fun k => H k u) F) 0 :=
      (mvpoly_poly_eq_lem_64 H 0 (fun k => h_step_hyp_15844 k) F).continuousAt
    let G : ℝ → ℂ := fun t => MvPolynomial.aeval (fun k => H k (((ρ * t : ℝ) : ℂ) ^ e)) F
    have core_arithmetic_prop_lem_2620 : ContinuousAt (fun t : ℝ => ((ρ * t : ℝ) : ℂ) ^ e) 0 :=
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).pow e).continuousAt
    have h_eq_zero_hyp_18 : ((ρ * (0 : ℝ) : ℝ) : ℂ) ^ e = 0 := by simp [zero_pow he0.ne']
    have h_cont_hyp_150 : ContinuousAt G 0 := ContinuousAt.comp_of_eq (g := fun u => MvPolynomial.aeval (fun k => H k u) F)
      (f := fun t : ℝ => ((ρ * t : ℝ) : ℂ) ^ e) hcont core_arithmetic_prop_lem_2620 h_eq_zero_hyp_18
    have h_ne_zero_hyp_1506 : G 0 = 0 := by
      have h1 : Tendsto G (𝓝[>] 0) (𝓝 (G 0)) := h_cont_hyp_150.tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto G (𝓝[>] 0) (𝓝 0) := by
        apply tendsto_const_nhds.congr'
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
        exact ((hQ F ⟨t, ht⟩).symm.trans (hF ⟨t, ht⟩)).symm
      exact tendsto_nhds_unique h1 h2
    have h3 : G 0 = MvPolynomial.aeval x0 F := by
      show MvPolynomial.aeval (fun k => H k (((ρ * (0 : ℝ) : ℝ) : ℂ) ^ e)) F = _
      rw [h_eq_zero_hyp_18]
      have h4 : (fun k => H k 0) = x0 := funext fun k => by rw [h_ne_zero_hyp_280 k, h_step_hyp_1790 k]
      rw [h4]
    rw [← h3]
    exact h_ne_zero_hyp_1506
  · have h_step_hyp_46676 : (((fun u => MvPolynomial.aeval (fun k => H k u) F) : ℂ → ℂ) : MatrixLinearNs1222) =
        ((0 : ℂ → ℂ) : MatrixLinearNs1222) := by
      rw [mvpoly_poly_eq_lem_434]
      have h1 : (fun k => ((H k : ℂ → ℂ) : MatrixLinearNs1222)) = fun k => ((Z k : CoreArithmeticNs16) : MatrixLinearNs1222) := by
        funext k
        rw [← combinatorics_graph_exists_lem_274 (Z k)]
        exact (Germ.coe_eq.2 (h_step_hyp_15742 k)).symm
      rw [h1]
      have h2 := MvPolynomial.eval₂_comp_left CoreArithmeticNs16.subtype (polynomialRingsDef_510.comp (algebraMap linear_recurrence_eq_lem_476 ℂ)) Z F
      rw [h_step_hyp_25360 F hF, map_zero] at h2
      exact h2.symm
    have witt_subspace_eq_zero_lem_174 : (fun u => MvPolynomial.aeval (fun k => H k u) F) =ᶠ[𝓝 0] (0 : ℂ → ℂ) :=
      Germ.coe_eq.1 h_step_hyp_46676
    have han : AnalyticOnNhd ℂ (fun u => MvPolynomial.aeval (fun k => H k u) F)
        (Metric.ball 0 r) := fun u hu => mvpoly_poly_eq_lem_64 H u (fun k => h_abs_hyp_174 u hu k) F
    have h_zmod_eq_hyp_14 := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) r).isPreconnected (Metric.mem_ball_self hr) witt_subspace_eq_zero_lem_174
    intro t
    rw [hQ F t]
    exact h_zmod_eq_hyp_14 (h_step_hyp_27452 _ (hball t t.2)).1
  · refine ⟨⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 4, by norm_num, by norm_num⟩, ?_⟩
    show coreArithmeticDef_378 i ((ρ * (1 / 2 : ℝ) : ℝ) : ℂ) ≠ coreArithmeticDef_378 i ((ρ * (1 / 4 : ℝ) : ℝ) : ℂ)
    rw [h_step_hyp_47868 i hi, h_step_hyp_47868 i hi]
    intro h
    have h1 := add_left_cancel h
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.ofReal_inj] at h1
    have h2 : (ρ * (1 / 4 : ℝ)) ^ e < (ρ * (1 / 2 : ℝ)) ^ e :=
      pow_lt_pow_left₀ (by nlinarith) (by positivity) he0.ne'
    linarith
  · refine ⟨z0 i - z0 i', fun t => ?_⟩
    show coreArithmeticDef_378 i _ - coreArithmeticDef_378 i' _ = _
    rw [h_step_hyp_47868 i hi, h_step_hyp_47868 i' hi']
    ring

end

end TensorLiouvilleNs66.Z.PolynomialRingsNs366

namespace TensorLiouvilleNs66.Z.PolynomialRingsNs366

theorem polynomial_rings_eq_lem_2394 : TensorLiouvilleNs66.Z.IsMvpolyPolyIdealExistsPred184 := polynomial_rings_eq_lem_3022 TensorLiouvilleNs66.Z.PolynomialRingsNs576.polynomial_rings_eq_lem_6650 TensorLiouvilleNs66.Z.PolynomialRingsNs576.polynomial_rings_eq_lem_3688

end TensorLiouvilleNs66.Z.PolynomialRingsNs366
