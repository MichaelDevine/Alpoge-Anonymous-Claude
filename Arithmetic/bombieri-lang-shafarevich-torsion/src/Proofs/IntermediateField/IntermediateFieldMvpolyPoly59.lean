import Mathlib
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly38
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq19
import Proofs.General.AuxLemmas35
import Proofs.General.AuxLemmas20
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly79
import Proofs.Matrix.MatrixDetSubmodule5
import Proofs.Analytic.ComplexAnalyticEventuallyEq
import Proofs.Polynomial.PolyComplexAnalytic
import Proofs.Analytic.ComplexAnalyticDeriv4
import Proofs.Polynomial.PolyComplexAnalyticNeZero
import Proofs.MvPolynomial.MvpolyComplexAnalyticLe
import Proofs.Matrix.MatrixComplexAnalytic5
import Proofs.Convex.ConvexComplexDerivLe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_2662.Z.IntermediateFieldMvpolyNs10

open aux_sym_1422 (complexDef_349 complexDef_637 mvpolyIdealComplexDef_50 aux_sym_4014)

noncomputable section

def auxDef_3921 {n : ℕ} (i k : Fin n) (Ψ : Polynomial (Polynomial aux_sym_4014)) : MvPolynomial (Fin n) aux_sym_4014 :=
  MvPolynomial.rename (Sum.elim Fin.elim0 ![i, k]) (aux_sym_1422.C.AuxNs2065.mvpolyPolyEvalDef_2 (r := 0) Ψ)

theorem mvpoly_poly_of_complex_lem_2 {n : ℕ} (i k : Fin n) (Ψ : Polynomial (Polynomial aux_sym_4014)) (v : Fin n → ℂ) :
    MvPolynomial.aeval v (auxDef_3921 i k Ψ) =
      Polynomial.evalEval (v i) (v k) (aux_sym_1422.C.polyRingHomAlgHomDef_4 aux_sym_4014 Ψ) := by
  unfold auxDef_3921
  rw [MvPolynomial.aeval_rename, aux_sym_1422.C.AuxNs2065.mvpoly_aeval_eq_of_poly_lem_6]
  rfl

theorem of_mvpoly_ideal_lem_36 {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) (x : Fin n → ℂ)
    (hgen : ∀ F : MvPolynomial (Fin n) aux_sym_4014, MvPolynomial.aeval x F = 0 →
      MvPolynomial.map (algebraMap aux_sym_4014 ℂ) F ∈ q)
    (N : ℕ) (i k : Fin n) (hN : complexDef_349 N (x i) (x k)) (y : Fin n → ℂ) (hy : y ∈ mvpolyIdealComplexDef_50 q) :
    complexDef_349 N (y i) (y k) := by
  have hN1 : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; exact absurd hN (aux_sym_1422.of_complex_lem_649 _ _)
    · exact h
  obtain ⟨m, Ψ, hΨ⟩ := aux_sym_1422.C.aux_lem_12005 N hN1
  rw [hΨ] at hN ⊢
  intro j
  have h1 := hgen (auxDef_3921 i k (Ψ j)) (by rw [mvpoly_poly_of_complex_lem_2]; exact hN j)
  have h2 := hy _ h1
  rw [MvPolynomial.aeval_map_algebraMap, mvpoly_poly_of_complex_lem_2] at h2
  exact h2

theorem aux_lem_1624 : aux_sym_2662.Z.AuxNs2420 := by
  intro n q _ x hx hgen
  have aux_sym_9800 : ∀ (N : ℕ) (i k : Fin n), complexDef_349 N (x i) (x k) → ∀ y ∈ mvpolyIdealComplexDef_50 q, complexDef_349 N (y i) (y k) :=
    fun N i k hN y hy => of_mvpoly_ideal_lem_36 q x hgen N i k hN y hy
  refine ⟨aux_sym_9800, fun r => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨T, hT, hi⟩ := h
    refine ⟨T, hT, fun i => ?_⟩
    rcases hi i with ⟨c, hc, h_step_8070⟩ | ⟨a, ha, N, hN⟩
    · exact Or.inl ⟨c, hc, fun y hy => by rw [Set.mem_singleton_iff.1 hy]; exact h_step_8070 x hx⟩
    · exact Or.inr ⟨a, ha, N, fun y hy => by rw [Set.mem_singleton_iff.1 hy]; exact hN x hx⟩
  · obtain ⟨T, hT, hi⟩ := h
    refine ⟨T, hT, fun i => ?_⟩
    rcases hi i with ⟨c, hc, h_step_8070⟩ | ⟨a, ha, N, hN⟩
    · left
      refine ⟨c, hc, fun y hy => ?_⟩
      have hxc : x i = c := h_step_8070 x (Set.mem_singleton x)
      obtain ⟨N, hN2, h_step_16341⟩ := (aux_sym_1422.J.aux_lem_4817 c).1 hc
      have h_step_36346 : c ∈ algebraicClosure ℚ ℂ := aux_sym_1422.C.aux_lem_11870 N hN2 c h_step_16341
      have h1 := hgen (MvPolynomial.X i - MvPolynomial.C (⟨c, h_step_36346⟩ : aux_sym_4014)) (by
        rw [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, hxc]
        exact sub_eq_zero.2 rfl)
      have h2 := hy _ h1
      rw [MvPolynomial.aeval_map_algebraMap, map_sub, MvPolynomial.aeval_X,
        MvPolynomial.aeval_C] at h2
      exact sub_eq_zero.1 h2
    · right
      exact ⟨a, ha, N, fun y hy => aux_sym_9800 N a i (hN x (Set.mem_singleton x)) y hy⟩

end

end aux_sym_2662.Z.IntermediateFieldMvpolyNs10

namespace aux_sym_2662.Z.IntermediateFieldMvpolyNs10

open aux_sym_1422 (complexDef_349 complexDef_637 mvpolyIdealComplexDef_50 aux_sym_4014)

noncomputable section

theorem intermediate_field_mvpoly_of_complex_lem {σ : Type} {K0 aux_sym_5336 : IntermediateField ℚ ℂ} (h : K0 ≤ aux_sym_5336) (y : σ → ℂ)
    (P : MvPolynomial σ K0) :
    MvPolynomial.aeval y (MvPolynomial.map (IntermediateField.inclusion h : K0 →+* aux_sym_5336) P) =
      MvPolynomial.aeval y P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.aeval_def]
  rfl

theorem intermediate_field_mvpoly_lem {σ : Type} {K0 aux_sym_5336 : IntermediateField ℚ ℂ} (h : K0 ≤ aux_sym_5336)
    (P : MvPolynomial σ K0) :
    MvPolynomial.map (algebraMap aux_sym_5336 ℂ)
        (MvPolynomial.map (IntermediateField.inclusion h : K0 →+* aux_sym_5336) P) =
      MvPolynomial.map (algebraMap K0 ℂ) P := by
  rw [MvPolynomial.map_map]
  rfl

theorem of_intermediate_field_complex_lem_12 {ι : Type} {K0 aux_sym_5336 : IntermediateField ℚ ℂ} (h : K0 ≤ aux_sym_5336) {y : ι → ℂ}
    (hy : AlgebraicIndependent aux_sym_5336 y) : AlgebraicIndependent K0 y := by
  rw [algebraicIndependent_iff] at hy ⊢
  intro P hP
  have h1 := hy _ (by rw [intermediate_field_mvpoly_of_complex_lem h]; exact hP)
  exact MvPolynomial.map_injective _ (RingHom.injective _) (by rw [h1, map_zero])

theorem ideal_aeval_of_mvpoly_lem {R : Type} [CommRing R] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) R))
    (F : MvPolynomial (Fin n) R) :
    MvPolynomial.aeval (fun i => Ideal.Quotient.mk p (MvPolynomial.X i)) F =
      Ideal.Quotient.mk p F := by
  have h : (MvPolynomial.aeval (fun i => Ideal.Quotient.mk p (MvPolynomial.X i)) :
      MvPolynomial (Fin n) R →ₐ[R] _) = Ideal.Quotient.mkₐ R p := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [MvPolynomial.aeval_X, Ideal.Quotient.mkₐ_eq_mk]
  rw [h, Ideal.Quotient.mkₐ_eq_mk]

theorem mvpoly_ideal_eq_lem_17 {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) [q.IsPrime] :
    ∃ (aux_sym_3096 : Type) (_ : Finite aux_sym_3096) (g : aux_sym_3096 → Fin n), Nat.card aux_sym_3096 = aux_sym_2662.mvpolyIdealComplexDef_34 q ∧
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
      rw [← ideal_aeval_of_mvpoly_lem, Algebra.adjoin_range_eq_range_aeval]
      exact ⟨F, rfl⟩
    exact isAlgebraic_algebraMap (⟨_, hmem⟩ : Algebra.adjoin ℂ (Set.range xC))
  obtain ⟨aux_sym_3096, hSC, hB⟩ := exists_isTranscendenceBasis_subset (R := ℂ) (Set.range xC)
  haveI : Finite aux_sym_3096 := ((Set.finite_range xC).subset hSC).to_subtype
  have hdim : aux_sym_2662.mvpolyIdealComplexDef_34 q = Nat.card aux_sym_3096 := by
    unfold aux_sym_2662.mvpolyIdealComplexDef_34
    rw [← hB.cardinalMk_eq_trdeg]
    rfl
  let g : aux_sym_3096 → Fin n := fun s => (hSC s.2).choose
  have hg : ∀ s, xC (g s) = s := fun s => (hSC s.2).choose_spec
  have h5 : (fun s => xC (g s)) = ((↑) : aux_sym_3096 → MvPolynomial (Fin n) ℂ ⧸ q) := funext hg
  refine ⟨aux_sym_3096, inferInstance, g, hdim.symm, ?_⟩
  show AlgebraicIndependent ℂ (fun s => xC (g s))
  rw [h5]
  exact hB.1

theorem aux_sym_7831 {n : ℕ} (aux_sym_5336 : IntermediateField ℚ ℂ) (q : Ideal (MvPolynomial (Fin n) ℂ))
    {aux_sym_3096 : Type} (g : aux_sym_3096 → Fin n)
    (hC : AlgebraicIndependent ℂ (fun s => Ideal.Quotient.mk q (MvPolynomial.X (g s)))) :
    AlgebraicIndependent aux_sym_5336 (fun s => Ideal.Quotient.mk
      (q.comap (MvPolynomial.map (algebraMap aux_sym_5336 ℂ))) (MvPolynomial.X (g s))) := by
  rw [algebraicIndependent_iff] at hC ⊢
  intro P hP
  have h1 : MvPolynomial.aeval (fun i => Ideal.Quotient.mk
      (q.comap (MvPolynomial.map (algebraMap aux_sym_5336 ℂ))) (MvPolynomial.X i))
      (MvPolynomial.rename g P) = 0 := by
    rw [MvPolynomial.aeval_rename]
    exact hP
  rw [ideal_aeval_of_mvpoly_lem, Ideal.Quotient.eq_zero_iff_mem] at h1
  have h4 : MvPolynomial.aeval (fun i => Ideal.Quotient.mk q (MvPolynomial.X i))
      (MvPolynomial.rename g (MvPolynomial.map (algebraMap aux_sym_5336 ℂ) P)) = 0 := by
    rw [← MvPolynomial.map_rename, ideal_aeval_of_mvpoly_lem]
    exact Ideal.Quotient.eq_zero_iff_mem.2 h1
  rw [MvPolynomial.aeval_rename] at h4
  have aux_sym_10106 := hC _ h4
  exact MvPolynomial.map_injective _ (RingHom.injective _) (by rw [aux_sym_10106, map_zero])

theorem localization_alg_hom_lem_2 {K A : Type} [Field K] [CommRing A] [IsDomain A] [Algebra K A] {ι : Type}
    (v : ι → A) (aux_sym_6589 : ∀ a : A, a ∈ Algebra.adjoin K (Set.range v)) :
    Algebra.IsAlgebraic (Algebra.adjoin K (Set.range (fun i => algebraMap A (FractionRing A) (v i))))
      (FractionRing A) := by
  have hmem : ∀ c : A, algebraMap A (FractionRing A) c ∈
      IntermediateField.adjoin K (Set.range (fun i => algebraMap A (FractionRing A) (v i))) := by
    intro c
    apply IntermediateField.algebra_adjoin_le_adjoin
    have h1 : (IsScalarTower.toAlgHom K A (FractionRing A)) c ∈
        (Algebra.adjoin K (Set.range v)).map (IsScalarTower.toAlgHom K A (FractionRing A)) :=
      Subalgebra.mem_map.2 ⟨c, aux_sym_6589 c, rfl⟩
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

theorem alg_hom_complex_exists_of_intermediate_field_lem (h3a : auxDef_8364) (h_step_13057 : auxDef_8974) (aux_sym_5336 : IntermediateField ℚ ℂ) (aux_sym_6640 : Countable aux_sym_5336)
    {L : Type} [Field L] [Algebra aux_sym_5336 L] {n : ℕ} (aux_sym_2846 : Fin n → L)
    [Algebra.IsAlgebraic (Algebra.adjoin aux_sym_5336 (Set.range aux_sym_2846)) L] {aux_sym_3096 : Type} (g : aux_sym_3096 → Fin n)
    (hu : AlgebraicIndependent aux_sym_5336 (fun s => aux_sym_2846 (g s))) :
    ∃ ι : L →ₐ[aux_sym_5336] ℂ, AlgebraicIndependent aux_sym_5336 (fun s => ι (aux_sym_2846 (g s))) := by
  classical
  obtain ⟨u, aux_sym_10045, hut, aux_sym_1520⟩ := exists_isTranscendenceBasis_between (R := aux_sym_5336)
    (Set.range (fun s => aux_sym_2846 (g s))) (Set.range aux_sym_2846) (by rintro _ ⟨s, rfl⟩; exact ⟨g s, rfl⟩)
    hu.to_subtype_range
  haveI : Finite u := ((Set.finite_range aux_sym_2846).subset hut).to_subtype
  let e : u ≃ Fin (Nat.card u) := Finite.equivFin u
  let b : Fin (Nat.card u) → L := fun j => (e.symm j : L)
  have hb : AlgebraicIndependent aux_sym_5336 b := aux_sym_1520.1.comp e.symm e.symm.injective
  have aux_sym_9763 : Set.range b = Set.range ((↑) : u → L) := e.symm.surjective.range_comp _
  have h_step_40800 : Algebra.IsAlgebraic (IntermediateField.adjoin aux_sym_5336 (Set.range b)) L := by
    rw [aux_sym_9763]
    exact aux_sym_1520.isAlgebraic_field
  obtain ⟨t, ht⟩ := h3a aux_sym_5336 aux_sym_6640 (Nat.card u)
  obtain ⟨ι, hι⟩ := h_step_13057 aux_sym_5336 L (Nat.card u) b hb h_step_40800 t ht
  have hmem : ∀ s, aux_sym_2846 (g s) ∈ u := fun s => aux_sym_10045 ⟨s, rfl⟩
  let φ : aux_sym_3096 → Fin (Nat.card u) := fun s => e ⟨aux_sym_2846 (g s), hmem s⟩
  have hφ : Function.Injective φ := by
    intro s s' h
    have h1 := e.injective h
    have h2 : aux_sym_2846 (g s) = aux_sym_2846 (g s') := congrArg Subtype.val h1
    exact hu.injective h2
  have hxφ : ∀ s, ι (aux_sym_2846 (g s)) = t (φ s) := by
    intro s
    rw [← hι (φ s)]
    have hb' : b (φ s) = aux_sym_2846 (g s) := by
      show ((e.symm (e ⟨aux_sym_2846 (g s), hmem s⟩) : u) : L) = aux_sym_2846 (g s)
      rw [Equiv.symm_apply_apply]
    rw [hb']
  have h3 : (fun s => ι (aux_sym_2846 (g s))) = t ∘ φ := funext hxφ
  refine ⟨ι, ?_⟩
  rw [h3]
  exact ht.comp φ hφ

theorem localization_alg_hom_lem_10 {K A : Type} [Field K] [CommRing A] [IsDomain A] [Algebra K A] {ι : Type}
    (v : ι → A) (h : AlgebraicIndependent K v) :
    AlgebraicIndependent K (fun i => algebraMap A (FractionRing A) (v i)) :=
  h.map' (f := IsScalarTower.toAlgHom K A (FractionRing A)) (IsFractionRing.injective A _)

theorem mvpoly_localization_lem_10 {K A B : Type} [Field K] [CommRing A] [IsDomain A] [Algebra K A] [CommRing B]
    [Algebra K B] {σ : Type} (v : σ → A) (ι : FractionRing A →ₐ[K] B) (F : MvPolynomial σ K) :
    MvPolynomial.aeval (fun i => ι (algebraMap A (FractionRing A) (v i))) F =
      ι (algebraMap A (FractionRing A) (MvPolynomial.aeval v F)) :=
  (DFunLike.congr_fun (MvPolynomial.comp_aeval v (ι.comp (IsScalarTower.toAlgHom K A
    (FractionRing A)))) F).symm

theorem mvpoly_complex_eq_zero_of_intermediate_field_lem (h3a : auxDef_8364) (h_step_13057 : auxDef_8974) {n : ℕ} (aux_sym_5336 : IntermediateField ℚ ℂ)
    (aux_sym_6640 : Countable aux_sym_5336) (p : Ideal (MvPolynomial (Fin n) aux_sym_5336)) [p.IsPrime]
    {aux_sym_3096 : Type} (g : aux_sym_3096 → Fin n)
    (hind : AlgebraicIndependent aux_sym_5336 (fun s => Ideal.Quotient.mk p (MvPolynomial.X (g s)))) :
    ∃ x : Fin n → ℂ, (∀ F : MvPolynomial (Fin n) aux_sym_5336, MvPolynomial.aeval x F = 0 → F ∈ p) ∧
      (∀ F ∈ p, MvPolynomial.aeval x F = 0) ∧ AlgebraicIndependent aux_sym_5336 (fun s => x (g s)) := by
  classical
  haveI := localization_alg_hom_lem_2 (K := aux_sym_5336) (fun i => Ideal.Quotient.mk p (MvPolynomial.X i)) (by
    intro a
    obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [← ideal_aeval_of_mvpoly_lem, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨F, rfl⟩)
  have hu := localization_alg_hom_lem_10 (K := aux_sym_5336) _ hind
  obtain ⟨ι, hι⟩ := alg_hom_complex_exists_of_intermediate_field_lem h3a h_step_13057 aux_sym_5336 aux_sym_6640
    (fun i => algebraMap (MvPolynomial (Fin n) aux_sym_5336 ⧸ p) (FractionRing (MvPolynomial (Fin n) aux_sym_5336 ⧸ p))
      (Ideal.Quotient.mk p (MvPolynomial.X i))) g hu
  have hax : ∀ F : MvPolynomial (Fin n) aux_sym_5336,
      MvPolynomial.aeval (fun i => ι (algebraMap (MvPolynomial (Fin n) aux_sym_5336 ⧸ p)
        (FractionRing (MvPolynomial (Fin n) aux_sym_5336 ⧸ p)) (Ideal.Quotient.mk p (MvPolynomial.X i)))) F =
        ι (algebraMap (MvPolynomial (Fin n) aux_sym_5336 ⧸ p) (FractionRing (MvPolynomial (Fin n) aux_sym_5336 ⧸ p))
          (Ideal.Quotient.mk p F)) := by
    intro F
    rw [mvpoly_localization_lem_10, ideal_aeval_of_mvpoly_lem]
  refine ⟨fun i => ι (algebraMap (MvPolynomial (Fin n) aux_sym_5336 ⧸ p)
      (FractionRing (MvPolynomial (Fin n) aux_sym_5336 ⧸ p)) (Ideal.Quotient.mk p (MvPolynomial.X i))),
    fun F hF => ?_, fun F hF => ?_, hι⟩
  · rw [hax] at hF
    have h1 := ι.toRingHom.injective (hF.trans (map_zero ι).symm)
    have h2 : Ideal.Quotient.mk p F = 0 :=
      IsFractionRing.injective (MvPolynomial (Fin n) aux_sym_5336 ⧸ p) _ (h1.trans (map_zero _).symm)
    exact Ideal.Quotient.eq_zero_iff_mem.1 h2
  · rw [hax, Ideal.Quotient.eq_zero_iff_mem.2 hF, map_zero, map_zero]

theorem aux_lem_593 (h3a : auxDef_8364) (h_step_13057 : auxDef_8974) {n : ℕ} (aux_sym_5336 : IntermediateField ℚ ℂ)
    (aux_sym_6640 : Countable aux_sym_5336) (q : Ideal (MvPolynomial (Fin n) ℂ)) (hq : q.IsPrime)
    (aux_sym_7356 : Finset (MvPolynomial (Fin n) ℂ))
    (hgs : Ideal.span (aux_sym_7356 : Set (MvPolynomial (Fin n) ℂ)) = q)
    (hk : ∀ g ∈ aux_sym_7356, g ∈ Set.range (MvPolynomial.map (algebraMap aux_sym_5336 ℂ))) :
    ∃ x ∈ mvpolyIdealComplexDef_50 q, (∃ (aux_sym_3096 : Type) (_ : Finite aux_sym_3096) (y : aux_sym_3096 → Fin n), Nat.card aux_sym_3096 = aux_sym_2662.mvpolyIdealComplexDef_34 q ∧
        AlgebraicIndependent aux_sym_5336 (fun s => x (y s))) ∧
      ∀ F : MvPolynomial (Fin n) aux_sym_5336, MvPolynomial.aeval x F = 0 →
        MvPolynomial.map (algebraMap aux_sym_5336 ℂ) F ∈ q := by
  have : q.IsPrime := hq
  have : (q.comap (MvPolynomial.map (algebraMap aux_sym_5336 ℂ))).IsPrime := Ideal.IsPrime.comap _
  obtain ⟨aux_sym_3096, hfin, g, hcard, hC⟩ := mvpoly_ideal_eq_lem_17 q
  obtain ⟨x, hrel, h_step_17180, hind⟩ :=
    mvpoly_complex_eq_zero_of_intermediate_field_lem h3a h_step_13057 aux_sym_5336 aux_sym_6640 (q.comap (MvPolynomial.map (algebraMap aux_sym_5336 ℂ))) g (aux_sym_7831 aux_sym_5336 q g hC)
  refine ⟨x, ?_, ⟨aux_sym_3096, hfin, g, hcard, hind⟩, fun F hF => hrel F hF⟩
  intro F hF
  have hle : Ideal.span (aux_sym_7356 : Set (MvPolynomial (Fin n) ℂ)) ≤
      RingHom.ker (MvPolynomial.aeval x : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ) := by
    rw [Ideal.span_le]
    intro G hG
    obtain ⟨G', rfl⟩ := hk G hG
    have hG' : G' ∈ q.comap (MvPolynomial.map (algebraMap aux_sym_5336 ℂ)) := by
      rw [Ideal.mem_comap, ← hgs]
      exact Ideal.subset_span hG
    rw [SetLike.mem_coe, RingHom.mem_ker, MvPolynomial.aeval_map_algebraMap]
    exact h_step_17180 G' hG'
  rw [← hgs] at hF
  exact RingHom.mem_ker.1 (hle hF)

theorem aux_lem_13664 (h3a : auxDef_8364) (h_step_13057 : auxDef_8974) : intermediateFieldMvpolyIdealDef_11 := by
  intro n q hq K0 hK0
  classical
  obtain ⟨aux_sym_7356, hgs⟩ : q.FG := IsNoetherian.noetherian q
  let aux_sym_8737 : Finset ℂ := aux_sym_7356.biUnion (fun g => g.coeffs)
  let aux_sym_4990 : Set ℂ := (K0 : Set ℂ) ∪ (algebraicClosure ℚ ℂ : Set ℂ) ∪ (aux_sym_8737 : Set ℂ)
  let aux_sym_5336 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ aux_sym_4990
  have h_step_52683 : aux_sym_4990.Countable := by
    refine ((Set.countable_coe_iff.1 hK0).union ?_).union aux_sym_8737.countable_toSet
    exact (Algebraic.countable ℚ ℂ).mono
      (fun z hz => (aux_sym_1422.C.AuxNs2065.of_complex_lem_513 z hz).isAlgebraic)
  have aux_sym_6640 : Countable aux_sym_5336 := by
    have e : (aux_sym_5336 : Set ℂ) = (Subfield.closure (Set.range (algebraMap ℚ ℂ) ∪ aux_sym_4990) : Set ℂ) := by
      show ((aux_sym_5336.toSubfield : Subfield ℂ) : Set ℂ) = _
      rw [IntermediateField.adjoin_toSubfield]
    have h1 := Subfield.cardinalMk_closure_le_max (Set.range (algebraMap ℚ ℂ) ∪ aux_sym_4990)
    have h2 : Cardinal.mk ↥(Set.range (algebraMap ℚ ℂ) ∪ aux_sym_4990) ≤ Cardinal.aleph0 :=
      Cardinal.le_aleph0_iff_set_countable.2 ((Set.countable_range _).union h_step_52683)
    have h3 : ((aux_sym_5336 : Set ℂ)).Countable := by
      rw [e]
      exact Cardinal.le_aleph0_iff_set_countable.1 (h1.trans (max_le h2 le_rfl))
    exact h3.to_subtype
  have h_step_37679 : K0 ≤ aux_sym_5336 := fun z hz => IntermediateField.subset_adjoin ℚ aux_sym_4990 (Or.inl (Or.inl hz))
  have h_step_17065 : algebraicClosure ℚ ℂ ≤ aux_sym_5336 :=
    fun z hz => IntermediateField.subset_adjoin ℚ aux_sym_4990 (Or.inl (Or.inr hz))
  have hk : ∀ g ∈ aux_sym_7356, g ∈ Set.range (MvPolynomial.map (algebraMap aux_sym_5336 ℂ)) := by
    intro g hg
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    have hc1 : c ∈ aux_sym_5336 :=
      IntermediateField.subset_adjoin ℚ aux_sym_4990 (Or.inr (Finset.mem_biUnion.2 ⟨g, hg, hc⟩))
    exact ⟨⟨c, hc1⟩, rfl⟩
  obtain ⟨x, hx, ⟨aux_sym_3096, _, y, hcard, hind⟩, hrel⟩ := aux_lem_593 h3a h_step_13057 aux_sym_5336 aux_sym_6640 q hq aux_sym_7356 hgs hk
  refine ⟨x, hx, ?_, ?_⟩
  · have h_step_7201 : AlgebraicIndependent K0 (fun s => x (y s)) := of_intermediate_field_complex_lem_12 h_step_37679 hind
    unfold aux_sym_2662.aux_sym_332
    rw [← hcard]
    calc ((Nat.card aux_sym_3096 : ℕ) : ℕ∞) = ENat.card aux_sym_3096 := (ENat.card_eq_coe_natCard aux_sym_3096).symm
      _ ≤ (Set.range (fun s => x (y s))).encard := h_step_7201.injective.encard_range.ge
      _ ≤ (AlgebraicIndependent.matroid K0 ℂ).eRk (Set.range x) := by
        refine Matroid.le_eRk_iff.2 ⟨Set.range (fun s => x (y s)), ?_, ?_, rfl⟩
        · rintro _ ⟨s, rfl⟩
          exact ⟨y s, rfl⟩
        · rw [AlgebraicIndependent.matroid_indep_iff]
          exact h_step_7201.to_subtype_range
  · intro F hF
    have h1 := hrel (MvPolynomial.map (IntermediateField.inclusion h_step_17065 : _ →+* aux_sym_5336) F)
      (by rw [intermediate_field_mvpoly_of_complex_lem h_step_17065]; exact hF)
    rwa [intermediate_field_mvpoly_lem] at h1

end

end aux_sym_2662.Z.IntermediateFieldMvpolyNs10

namespace aux_sym_2662.Z.IntermediateFieldMvpolyNs10

open aux_sym_1422.P

noncomputable section

def ringHomComplexDef_28 : ℂ →+* AuxStruct4 where
  toFun := AuxStruct4.const
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  map_zero' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

theorem eq_of_complex_lem_758 (c : ℂ) : ev (ringHomComplexDef_28 c) = c := rfl

theorem ring_hom_complex_eq_lem_36 : ev.comp ringHomComplexDef_28 = RingHom.id ℂ := RingHom.ext fun _ => rfl

theorem aux_lem_31545 {f : AuxStruct4} (hf : ev f ≠ 0) : IsUnit f := by
  have aux_sym_706 : f ≠ 0 := fun h => hf (by rw [h, map_zero])
  obtain ⟨k, u, hu, rfl⟩ := aux_sym_1422.P.aux_lem_14565.2.1 f aux_sym_706
  rcases Nat.eq_zero_or_pos k with hk | hk
  · rw [hk, pow_zero, one_mul]; exact hu
  · exfalso
    apply hf
    rw [map_mul, map_pow, aux_eq_zero_lem_2010, zero_pow (Nat.pos_iff_ne_zero.1 hk), zero_mul]

theorem mvpoly_alg_hom_lem {aux_sym_5270 σ : Type} [Field aux_sym_5270] [Algebra aux_sym_5270 ℂ] (Y : σ → AuxStruct4) (F : MvPolynomial σ aux_sym_5270) :
    ev (MvPolynomial.eval₂ (ringHomComplexDef_28.comp (algebraMap aux_sym_5270 ℂ)) Y F) =
      MvPolynomial.aeval (fun i => ev (Y i)) F := by
  rw [MvPolynomial.eval₂_comp_left, MvPolynomial.aeval_def]
  rfl

theorem aux_eq_lem_9280 (aux_sym_5270 : Type) [Field aux_sym_5270] [Algebra aux_sym_5270 ℂ] {n : ℕ} (x0 : Fin n → ℂ)
    (I : Finset (Fin n)) (hind : AlgebraicIndependent aux_sym_5270 (fun i : I => x0 i))
    (Y : I → AuxStruct4) (hY : ∀ i, ev (Y i) = x0 i) :
    ∃ aux_sym_5027 : IntermediateField.adjoin aux_sym_5270 (x0 '' (I : Set (Fin n))) →+* AuxStruct4,
      (∀ a, ev (aux_sym_5027 a) = a) ∧
      (∀ i : I, aux_sym_5027 ⟨x0 i, IntermediateField.subset_adjoin aux_sym_5270 _ (Set.mem_image_of_mem x0 i.2)⟩ = Y i) ∧
      ∀ c : aux_sym_5270, aux_sym_5027 (algebraMap aux_sym_5270 _ c) = ringHomComplexDef_28 (algebraMap aux_sym_5270 ℂ c) := by
  classical
  have hK : IntermediateField.adjoin aux_sym_5270 (Set.range (fun i : I => x0 i)) =
      IntermediateField.adjoin aux_sym_5270 (x0 '' (I : Set (Fin n))) := by
    congr 1
    ext z
    simp
  let E : FractionRing (MvPolynomial I aux_sym_5270) ≃ₐ[aux_sym_5270] IntermediateField.adjoin aux_sym_5270 (x0 '' (I : Set (Fin n))) :=
    hind.aevalEquivField.trans (IntermediateField.equivOfEq hK)
  have hE : ∀ F : MvPolynomial I aux_sym_5270,
      ((E (algebraMap (MvPolynomial I aux_sym_5270) (FractionRing (MvPolynomial I aux_sym_5270)) F) : ℂ)) =
        MvPolynomial.aeval (fun i : I => x0 i) F := by
    intro F
    show ((hind.aevalEquivField (algebraMap _ _ F) : ℂ)) = _
    exact hind.aevalEquivField_algebraMap_apply_coe F
  let ψ : MvPolynomial I aux_sym_5270 →+* AuxStruct4 := MvPolynomial.eval₂Hom (ringHomComplexDef_28.comp (algebraMap aux_sym_5270 ℂ)) Y
  have hψ : ∀ F, ev (ψ F) = MvPolynomial.aeval (fun i : I => x0 i) F := by
    intro F
    show ev (MvPolynomial.eval₂ _ Y F) = _
    rw [mvpoly_alg_hom_lem]
    simp only [hY]
  have hunit : ∀ y : nonZeroDivisors (MvPolynomial I aux_sym_5270), IsUnit (ψ y) := by
    intro y
    apply aux_lem_31545
    rw [hψ]
    intro h0
    exact nonZeroDivisors.coe_ne_zero y ((algebraicIndependent_iff.1 hind) _ h0)
  let lift : FractionRing (MvPolynomial I aux_sym_5270) →+* AuxStruct4 :=
    IsLocalization.lift (M := nonZeroDivisors (MvPolynomial I aux_sym_5270)) hunit
  have hlift : ∀ F, lift (algebraMap _ _ F) = ψ F := fun F => IsLocalization.lift_eq hunit F
  have aux_sym_398 : ev.comp lift = (algebraMap (IntermediateField.adjoin aux_sym_5270 (x0 '' (I : Set (Fin n)))) ℂ).comp
      (E : FractionRing (MvPolynomial I aux_sym_5270) →+* _) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial I aux_sym_5270))
    ext F
    · simp only [RingHom.comp_apply]
      rw [hlift, hψ]
      exact (hE _).symm
    · simp only [RingHom.comp_apply]
      rw [hlift, hψ]
      exact (hE _).symm
  refine ⟨lift.comp (E.symm : _ →+* FractionRing (MvPolynomial I aux_sym_5270)), fun a => ?_, fun i => ?_, fun c => ?_⟩
  · have h1 := RingHom.congr_fun aux_sym_398 (E.symm a)
    simp only [RingHom.comp_apply] at h1
    show ev (lift (E.symm a)) = (a : ℂ)
    rw [h1]
    show algebraMap _ ℂ (E (E.symm a)) = (a : ℂ)
    rw [AlgEquiv.apply_symm_apply]
    rfl
  · have h1 : E.symm ⟨x0 i, IntermediateField.subset_adjoin aux_sym_5270 _ (Set.mem_image_of_mem x0 i.2)⟩ =
        algebraMap (MvPolynomial I aux_sym_5270) (FractionRing (MvPolynomial I aux_sym_5270)) (MvPolynomial.X i) := by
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
    rw [IsScalarTower.algebraMap_apply aux_sym_5270 (MvPolynomial I aux_sym_5270) (FractionRing (MvPolynomial I aux_sym_5270)), hlift]
    exact MvPolynomial.eval₂_C _ _ _

end

end aux_sym_2662.Z.IntermediateFieldMvpolyNs10

namespace aux_sym_2662.Z.IntermediateFieldMvpolyNs10

open aux_sym_1422.P

noncomputable section

theorem ring_hom_alg_hom_eq_of_intermediate_field_lem_3 {K1 : Type} [Field K1] [Algebra K1 ℂ] (L : IntermediateField K1 ℂ)
    [FiniteDimensional K1 L] (aux_sym_5027 : K1 →+* AuxStruct4) (h_step_1004 : ∀ a, ev (aux_sym_5027 a) = algebraMap K1 ℂ a) :
    ∃ η : L →+* AuxStruct4, (∀ z : L, ev (η z) = z) ∧ ∀ a : K1, η (algebraMap K1 L a) = aux_sym_5027 a := by
  haveI : CharZero K1 := ⟨fun a b h => by
    have h' := congrArg (algebraMap K1 ℂ) h
    rw [map_natCast, map_natCast] at h'
    exact Nat.cast_injective h'⟩
  haveI : Algebra.IsSeparable K1 L := inferInstance
  let pb := Field.powerBasisOfFiniteOfSeparable K1 L
  let _ : Algebra K1 AuxStruct4 := aux_sym_5027.toAlgebra
  have hint : IsIntegral K1 pb.gen := pb.isIntegral_gen
  have hsep : (minpoly K1 pb.gen).Separable := Algebra.IsSeparable.isSeparable K1 pb.gen
  have h_step_31921 : ((minpoly K1 pb.gen).map aux_sym_5027).map ev =
      (minpoly K1 pb.gen).map (algebraMap K1 ℂ) := by
    rw [Polynomial.map_map]
    congr 1
    exact RingHom.ext h_step_1004
  have aux_sym_5102 : ((minpoly K1 pb.gen).map (algebraMap K1 ℂ)).IsRoot (pb.gen : ℂ) := by
    rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def]
    have h1 : (pb.gen : ℂ) = algebraMap L ℂ pb.gen := rfl
    rw [h1, Polynomial.aeval_algebraMap_apply, minpoly.aeval, map_zero]
  have aux_sym_8036 : (minpoly K1 pb.gen).map (algebraMap K1 ℂ) ≠ 0 :=
    Polynomial.map_ne_zero (minpoly.ne_zero hint)
  have h_step_5457 : ((minpoly K1 pb.gen).map (algebraMap K1 ℂ)).rootMultiplicity (pb.gen : ℂ) = 1 := by
    have h1 := Polynomial.rootMultiplicity_le_one_of_separable (hsep.map (f := algebraMap K1 ℂ)) (pb.gen : ℂ)
    have h2 := (Polynomial.rootMultiplicity_pos aux_sym_8036).2 aux_sym_5102
    omega
  obtain ⟨y, hy0, hyr⟩ := aux_sym_1422.P.aux_lem_13358 ((minpoly K1 pb.gen).map aux_sym_5027) (pb.gen : ℂ)
    (by rw [h_step_31921]; exact h_step_5457)
  have hy : Polynomial.aeval y (minpoly K1 pb.gen) = 0 := by
    rw [Polynomial.aeval_def]
    rw [Polynomial.IsRoot, Polynomial.eval_map] at hyr
    exact hyr
  let η := pb.lift y hy
  let aux_sym_6737 : AuxStruct4 →ₐ[K1] ℂ := { ev with commutes' := fun a => h_step_1004 a }
  have aux_sym_9549 : aux_sym_6737.comp η = IsScalarTower.toAlgHom K1 L ℂ := by
    apply pb.algHom_ext
    show ev (η pb.gen) = (pb.gen : ℂ)
    rw [pb.lift_gen]
    exact hy0
  refine ⟨η.toRingHom, fun z => ?_, fun a => η.commutes a⟩
  exact DFunLike.congr_fun aux_sym_9549 z

theorem aux_lem_32278 (aux_sym_5270 : Type) [Field aux_sym_5270] [Algebra aux_sym_5270 ℂ] {n : ℕ} (x0 : Fin n → ℂ) (I : Finset (Fin n))
    (hind : AlgebraicIndependent aux_sym_5270 (fun i : I => x0 i))
    (halg : ∀ i, IsAlgebraic (IntermediateField.adjoin aux_sym_5270 (x0 '' (I : Set (Fin n)))) (x0 i))
    (Y : I → AuxStruct4) (hY : ∀ i, ev (Y i) = x0 i) :
    ∃ Z : Fin n → AuxStruct4, (∀ i : I, Z i = Y i) ∧ (∀ i, ev (Z i) = x0 i) ∧
      ∀ F : MvPolynomial (Fin n) aux_sym_5270, MvPolynomial.aeval x0 F = 0 →
        MvPolynomial.eval₂ (ringHomComplexDef_28.comp (algebraMap aux_sym_5270 ℂ)) Z F = 0 := by
  classical
  obtain ⟨aux_sym_5027, h_step_43550, h_step_7045, hφc⟩ := aux_eq_lem_9280 aux_sym_5270 x0 I hind Y hY
  let L : IntermediateField (IntermediateField.adjoin aux_sym_5270 (x0 '' (I : Set (Fin n)))) ℂ :=
    IntermediateField.adjoin (IntermediateField.adjoin aux_sym_5270 (x0 '' (I : Set (Fin n)))) (Set.range x0)
  haveI : FiniteDimensional (IntermediateField.adjoin aux_sym_5270 (x0 '' (I : Set (Fin n)))) L :=
    IntermediateField.finiteDimensional_adjoin (fun z hz => by
      obtain ⟨i, rfl⟩ := hz
      exact (halg i).isIntegral)
  obtain ⟨η, h_step_32347, h_step_29796⟩ := ring_hom_alg_hom_eq_of_intermediate_field_lem_3 L aux_sym_5027 h_step_43550
  have hmem : ∀ i, x0 i ∈ L := fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  let Z : Fin n → AuxStruct4 := fun i => η ⟨x0 i, hmem i⟩
  refine ⟨Z, fun i => ?_, fun i => h_step_32347 _, fun F hF => ?_⟩
  · have h1 : (⟨x0 i, hmem i⟩ : L) = algebraMap (IntermediateField.adjoin aux_sym_5270 (x0 '' (I : Set (Fin n)))) L
        ⟨x0 i, IntermediateField.subset_adjoin aux_sym_5270 _ (Set.mem_image_of_mem x0 i.2)⟩ := Subtype.ext rfl
    show η ⟨x0 i, hmem i⟩ = Y i
    rw [h1, h_step_29796, h_step_7045]
  · let ρ : MvPolynomial (Fin n) aux_sym_5270 →+* L := MvPolynomial.eval₂Hom
      ((algebraMap (IntermediateField.adjoin aux_sym_5270 (x0 '' (I : Set (Fin n)))) L).comp
        (algebraMap aux_sym_5270 (IntermediateField.adjoin aux_sym_5270 (x0 '' (I : Set (Fin n)))))) (fun i => ⟨x0 i, hmem i⟩)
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
    have hθ : (MvPolynomial.eval₂Hom (ringHomComplexDef_28.comp (algebraMap aux_sym_5270 ℂ)) Z) = η.comp ρ := by
      apply MvPolynomial.ringHom_ext
      · intro c
        rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
        show ringHomComplexDef_28 (algebraMap aux_sym_5270 ℂ c) = η (ρ (MvPolynomial.C c))
        rw [show ρ (MvPolynomial.C c) = algebraMap _ L
          (algebraMap aux_sym_5270 (IntermediateField.adjoin aux_sym_5270 (x0 '' (I : Set (Fin n)))) c) from
            MvPolynomial.eval₂_C _ _ _, h_step_29796, hφc]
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

end aux_sym_2662.Z.IntermediateFieldMvpolyNs10

namespace aux_sym_2662.Z.IntermediateFieldMvpolyNs10

open aux_sym_1422.P Filter Topology

noncomputable section

theorem eq_of_complex_lem_566 {z : ℂ} (hz : 0 < z.im) : aux_sym_2662.aux_sym_5590 z = aux_sym_1422.aux_sym_5590 z := by
  unfold aux_sym_2662.aux_sym_5590 aux_sym_1422.aux_sym_5590
  rw [dif_pos hz, UpperHalfPlane.ofComplex_apply_of_im_pos hz]

theorem complex_analytic_lem_77 {z0 : ℂ} (h_step_18726 : 0 < z0.im) :
    AnalyticAt ℂ (fun s => aux_sym_2662.aux_sym_5590 (z0 + s)) 0 := by
  have h := aux_sym_1422.P.AuxNs1651.complex_analytic_lem_61 (z0 := z0) h_step_18726
  refine h.congr ?_
  have hT : Tendsto (fun s : ℂ => z0 + s) (𝓝 0) (𝓝 z0) := by
    simpa using (continuous_const_add z0).tendsto 0
  filter_upwards [hT.eventually ((aux_sym_1422.A.AuxNs4138.aux_lem_25555).mem_nhds h_step_18726)] with s hs
  exact (eq_of_complex_lem_566 hs).symm

theorem mvpoly_alg_hom_lem_3 {aux_sym_5270 σ : Type} [Field aux_sym_5270] [Algebra aux_sym_5270 ℂ] (H : σ → ℂ → ℂ)
    (F : MvPolynomial σ aux_sym_5270) :
    (((fun u => MvPolynomial.aeval (fun k => H k u) F) : ℂ → ℂ) : aux_sym_4746) =
      MvPolynomial.eval₂ ((AuxStruct4.subtype.comp ringHomComplexDef_28).comp (algebraMap aux_sym_5270 ℂ))
        (fun k => ((H k : ℂ → ℂ) : aux_sym_4746)) F := by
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

theorem mvpoly_complex_lem_4 {aux_sym_5270 σ : Type} [Field aux_sym_5270] [Algebra aux_sym_5270 ℂ] (H : σ → ℂ → ℂ) (u : ℂ)
    (hH : ∀ k, AnalyticAt ℂ (H k) u) (F : MvPolynomial σ aux_sym_5270) :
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

theorem aux_lem_8732 {z0 : ℂ} (h_step_18726 : 0 < z0.im) (x : ℂ)
    (A : AnalyticAt ℂ (fun s => aux_sym_2662.aux_sym_5590 (z0 + s) - x) 0) :
    AuxNs4916.complexAnalyticDef_4 (fun s => aux_sym_2662.aux_sym_5590 (z0 + s) - x) A ≠ 0 := by
  intro h0
  have h1 : (fun s => aux_sym_2662.aux_sym_5590 (z0 + s) - x) =ᶠ[𝓝 0] (0 : ℂ → ℂ) := by
    have h2 := AuxNs4916.nhds_of_complex_analytic_lem_3 _ A
    rw [h0] at h2
    have h3 : aux_sym_262 (0 : AuxStruct4) =ᶠ[𝓝 0] (0 : ℂ → ℂ) := Germ.coe_eq.1 (complex_eq_lem_432 (0 : AuxStruct4))
    exact h2.symm.trans h3
  have h3 : ∀ᶠ w in 𝓝 z0, aux_sym_1422.aux_sym_5590 w = (fun _ => x) w := by
    have hT : Tendsto (fun w => w - z0) (𝓝 z0) (𝓝 0) := by
      simpa using (continuous_sub_right z0).tendsto z0
    filter_upwards [hT.eventually h1, (aux_sym_1422.A.AuxNs4138.aux_lem_25555).mem_nhds h_step_18726] with w hw h_step_36538
    simp only [Pi.zero_apply, add_sub_cancel] at hw
    rw [← eq_of_complex_lem_566 h_step_36538]
    exact sub_eq_zero.1 hw
  have hAn : AnalyticOnNhd ℂ aux_sym_1422.aux_sym_5590 aux_sym_1422.AuxNs14 := by
    intro z hz
    have h4 := aux_sym_1422.P.AuxNs1651.complex_analytic_lem_61 hz
    have h5 : AnalyticAt ℂ (fun w => aux_sym_1422.aux_sym_5590 (z + (w - z))) z :=
      h4.comp_of_eq (analyticAt_id.sub analyticAt_const) (by simp)
    simpa using h5
  have h_step_12015 := hAn.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    aux_sym_1422.A.AuxNs4138.aux_lem_17023 h_step_18726 h3
  obtain ⟨w, hw, aux_sym_8036⟩ := aux_sym_1422.P.AuxNs1651.ne_of_complex_lem_6 aux_sym_1422.J.aux_lem_6848 x
  exact aux_sym_8036 (h_step_12015 hw)

end

end aux_sym_2662.Z.IntermediateFieldMvpolyNs10

namespace aux_sym_2662.Z.IntermediateFieldMvpolyNs10

open aux_sym_1422.P Filter Topology

noncomputable section

theorem complex_analytic_eq_zero_lem_6 {z0 : ℂ} (h_step_18726 : 0 < z0.im) (x : ℂ) (hx : aux_sym_2662.aux_sym_5590 z0 = x) (h_step_27784 : AuxStruct4)
    (aux_sym_5944 : ev h_step_27784 = x) (H : ℂ → ℂ) (hH : aux_sym_262 h_step_27784 =ᶠ[𝓝 0] H) :
    ∃ (m : ℕ+) (h_step_20562 : ℂ → ℂ), AnalyticAt ℂ h_step_20562 0 ∧ h_step_20562 0 = 0 ∧
      ∀ᶠ u in 𝓝 0, aux_sym_2662.aux_sym_5590 (z0 + h_step_20562 u) = H (u ^ (m : ℕ)) := by
  have hA : AnalyticAt ℂ (fun s => aux_sym_2662.aux_sym_5590 (z0 + s) - x) 0 :=
    (complex_analytic_lem_77 h_step_18726).sub analyticAt_const
  let h := AuxNs4916.complexAnalyticDef_4 (fun s => aux_sym_2662.aux_sym_5590 (z0 + s) - x) hA
  let y := h_step_27784 - ringHomComplexDef_28 x
  have aux_sym_8602 : h ≠ 0 := aux_lem_8732 h_step_18726 x hA
  have h_step_47572 : ev h = 0 := by
    show aux_sym_2662.aux_sym_5590 (z0 + 0) - x = 0
    rw [add_zero, hx, sub_self]
  have h_step_31057 : ev y = 0 := by
    show ev (h_step_27784 - ringHomComplexDef_28 x) = 0
    rw [map_sub, aux_sym_5944, eq_of_complex_lem_758, sub_self]
  obtain ⟨m, ψ, h_step_43690, hcomp⟩ := aux_sym_1422.P.aux_lem_12662 h y aux_sym_8602 h_step_47572 h_step_31057
  obtain ⟨h_step_20562, h_step_13064, h_step_29611, h_step_23049⟩ := AuxNs4916.aux_lem_93 ψ
  refine ⟨m, h_step_20562, h_step_13064, h_step_23049.trans h_step_43690, ?_⟩
  have h1 : aux_sym_262 h =ᶠ[𝓝 0] (fun s => aux_sym_2662.aux_sym_5590 (z0 + s) - x) := AuxNs4916.nhds_of_complex_analytic_lem_3 _ _
  have hT : Tendsto h_step_20562 (𝓝 0) (𝓝 0) := by
    have h2 := h_step_13064.continuousAt.tendsto
    rwa [h_step_23049, h_step_43690] at h2
  have h_step_16102 : Tendsto (aux_sym_262 ψ) (𝓝 0) (𝓝 0) := hT.congr' h_step_29611.symm
  have h2 : ∀ᶠ s in 𝓝 0, aux_sym_262 h (aux_sym_262 ψ s) = aux_sym_2662.aux_sym_5590 (z0 + aux_sym_262 ψ s) - x := h_step_16102.eventually h1
  have h3 : aux_sym_262 (aux_sym_5212 m y) =ᶠ[𝓝 0] fun s => aux_sym_262 y (s ^ (m : ℕ)) := AuxNs4916.nhds_lem_15 m y
  have h4 : aux_sym_262 y =ᶠ[𝓝 0] fun u => H u - x := by
    apply Germ.coe_eq.1
    rw [complex_eq_lem_432]
    show ((h_step_27784 : aux_sym_4746) - ((ringHomComplexDef_28 x : AuxStruct4) : aux_sym_4746)) = _
    rw [← complex_eq_lem_432 h_step_27784, Germ.coe_eq.2 hH]
    rfl
  have h5 : ∀ᶠ s in 𝓝 0, aux_sym_262 y (s ^ (m : ℕ)) = H (s ^ (m : ℕ)) - x :=
    (complex_tendsto_lem_4 m).eventually h4
  filter_upwards [hcomp, h2, h3, h5, h_step_29611] with s a b c d e'
  have aux_sym_10106 := b.symm.trans (a.trans (c.trans d))
  rw [e'] at aux_sym_10106
  exact sub_left_injective aux_sym_10106

end

end aux_sym_2662.Z.IntermediateFieldMvpolyNs10

namespace aux_sym_2662.Z.IntermediateFieldMvpolyNs10

open aux_sym_1422.P Filter Topology

noncomputable section

theorem aux_lem_17005 : aux_sym_2662.Z.aux_sym_1183 := by
  intro aux_sym_5270 _ _ n x0 I _ hind halg
  classical
  choose τ hτ using fun i => aux_sym_1422.J.aux_lem_4689 (x0 i)
  let z0 : Fin n → ℂ := fun i => (τ i : ℂ)
  have h_step_18726 : ∀ i, 0 < (z0 i).im := fun i => (τ i).im_pos
  have h_step_32219 : ∀ i, aux_sym_2662.aux_sym_5590 (z0 i) = x0 i := by
    intro i
    show aux_sym_2662.aux_sym_5590 (τ i : ℂ) = x0 i
    rw [eq_of_complex_lem_566 (τ i).coe_im_pos, aux_sym_1422.complex_eq_lem_22]
    exact hτ i
  let Y : I → AuxStruct4 := fun i => AuxNs4916.complexAnalyticDef_4 (fun s => aux_sym_2662.aux_sym_5590 (z0 i + s)) (complex_analytic_lem_77 (h_step_18726 i))
  have hY : ∀ i : I, ev (Y i) = x0 i := fun i => by
    show aux_sym_2662.aux_sym_5590 (z0 i + 0) = x0 i
    rw [add_zero, h_step_32219]
  obtain ⟨Z, h_step_36932, h_step_1552, h_step_22433⟩ := aux_lem_32278 aux_sym_5270 x0 I hind halg Y hY
  choose H h_step_13979 h_step_13901 h_step_8519 using fun k => AuxNs4916.aux_lem_93 (Z k)
  have h_step_15124 : ∀ k : Fin n, ∃ (m : ℕ+) (h_step_20562 : ℂ → ℂ), AnalyticAt ℂ h_step_20562 0 ∧ h_step_20562 0 = 0 ∧
      (k ∈ I → m = 1 ∧ h_step_20562 = id) ∧ ∀ᶠ u in 𝓝 0, aux_sym_2662.aux_sym_5590 (z0 k + h_step_20562 u) = H k (u ^ (m : ℕ)) := by
    intro k
    by_cases hk : k ∈ I
    · refine ⟨1, id, analyticAt_id, rfl, fun _ => ⟨rfl, rfl⟩, ?_⟩
      have h1 : aux_sym_262 (Z k) =ᶠ[𝓝 0] fun s => aux_sym_2662.aux_sym_5590 (z0 k + s) := by
        rw [show Z k = Y ⟨k, hk⟩ from h_step_36932 ⟨k, hk⟩]
        exact AuxNs4916.nhds_of_complex_analytic_lem_3 _ _
      filter_upwards [h1.symm.trans (h_step_13901 k)] with u hu
      simpa using hu
    · obtain ⟨m, h_step_20562, hg, hg0, aux_sym_398⟩ :=
        complex_analytic_eq_zero_lem_6 (h_step_18726 k) (x0 k) (h_step_32219 k) (Z k) (h_step_1552 k) (H k) (h_step_13901 k)
      exact ⟨m, h_step_20562, hg, hg0, fun h => absurd h hk, aux_sym_398⟩
  choose m h_step_20562 h_step_13064 h_step_23049 hI aux_sym_398 using h_step_15124
  let e : ℕ := ∏ k, (m k : ℕ)
  have h_step_2717 : ∀ k, (m k : ℕ) ∣ e := fun k => Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
  have he0 : 0 < e := Finset.prod_pos (fun k _ => (m k).pos)
  let aux_sym_8633 : Fin n → ℕ := fun k => e / (m k : ℕ)
  have hq : ∀ k, aux_sym_8633 k * (m k : ℕ) = e := fun k => Nat.div_mul_cancel (h_step_2717 k)
  have aux_sym_2439 : ∀ k, 0 < aux_sym_8633 k := fun k => Nat.div_pos (Nat.le_of_dvd he0 (h_step_2717 k)) (m k).pos
  let aux_sym_1443 : Fin n → ℂ → ℂ := fun k s => z0 k + h_step_20562 k (s ^ aux_sym_8633 k)
  have h_step_42346 : ∀ k ∈ I, ∀ s, aux_sym_1443 k s = z0 k + s ^ e := by
    intro k hk s
    obtain ⟨h1, h2⟩ := hI k hk
    have h3 : aux_sym_8633 k = e := by
      have h4 := hq k
      rw [h1, PNat.one_coe, mul_one] at h4
      exact h4
    show z0 k + h_step_20562 k (s ^ aux_sym_8633 k) = _
    rw [h2, h3]
    rfl
  have hT : ∀ k, Tendsto (fun s : ℂ => s ^ aux_sym_8633 k) (𝓝 0) (𝓝 0) := fun k => by
    have h1 := (continuous_pow (aux_sym_8633 k)).tendsto (0 : ℂ)
    rwa [zero_pow (aux_sym_2439 k).ne'] at h1
  have h_step_26038 : ∀ k, AnalyticAt ℂ (aux_sym_1443 k) 0 := fun k =>
    analyticAt_const.add ((h_step_13064 k).comp_of_eq (analyticAt_id.pow _) (by simp [(aux_sym_2439 k).ne']))
  have h_step_1054 : ∀ k, aux_sym_1443 k 0 = z0 k := fun k => by simp [aux_sym_1443, zero_pow (aux_sym_2439 k).ne', h_step_23049 k]
  have h_step_10476 : ∀ k, ∀ᶠ s in 𝓝 (0 : ℂ), aux_sym_2662.aux_sym_5590 (aux_sym_1443 k s) = H k (s ^ e) := by
    intro k
    filter_upwards [(hT k).eventually (aux_sym_398 k)] with s hs
    rw [← pow_mul, hq k] at hs
    exact hs
  have hIm : ∀ k, ∀ᶠ s in 𝓝 (0 : ℂ), 0 < (aux_sym_1443 k s).im := by
    intro k
    have h1 : ∀ᶠ w in 𝓝 (aux_sym_1443 k 0), 0 < w.im :=
      (aux_sym_1422.A.AuxNs4138.aux_lem_25555).mem_nhds (by rw [h_step_1054]; exact h_step_18726 k)
    exact (h_step_26038 k).continuousAt.tendsto.eventually h1
  obtain ⟨r, hr, h_step_55866⟩ : ∃ r > 0, ∀ u ∈ Metric.ball (0 : ℂ) r, ∀ k, AnalyticAt ℂ (H k) u :=
    Metric.eventually_nhds_iff_ball.1
      (Filter.eventually_all.2 (fun k => (h_step_13979 k).eventually_analyticAt))
  have h_step_39150 : ∀ᶠ s in 𝓝 (0 : ℂ), s ^ e ∈ Metric.ball (0 : ℂ) r := by
    have h_step_39840 : Tendsto (fun s : ℂ => s ^ e) (𝓝 0) (𝓝 0) := by
      have h1 := (continuous_pow e).tendsto (0 : ℂ)
      rwa [zero_pow he0.ne'] at h1
    exact h_step_39840.eventually (Metric.ball_mem_nhds 0 hr)
  have aux_sym_3246 : ∀ᶠ s in 𝓝 (0 : ℂ), s ^ e ∈ Metric.ball (0 : ℂ) r ∧
      ∀ k, (aux_sym_2662.aux_sym_5590 (aux_sym_1443 k s) = H k (s ^ e) ∧ 0 < (aux_sym_1443 k s).im ∧ AnalyticAt ℂ (aux_sym_1443 k) s) :=
    h_step_39150.and (Filter.eventually_all.2 fun k =>
      (h_step_10476 k).and ((hIm k).and (h_step_26038 k).eventually_analyticAt))
  obtain ⟨δ, hδ, h_step_24278⟩ := Metric.eventually_nhds_iff_ball.1 aux_sym_3246
  let ρ : ℝ := δ / 2
  have hρ : 0 < ρ := half_pos hδ
  have hball : ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 → ((ρ * t : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) δ := by
    intro t ht
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos hρ ht.1)]
    calc ρ * t < ρ * 1 := mul_lt_mul_of_pos_left ht.2 hρ
      _ = ρ := mul_one ρ
      _ < δ := half_lt_self hδ
  let z : Fin n → auxDef_1609 → ℂ := fun k t => aux_sym_1443 k ((ρ * (t : ℝ) : ℝ) : ℂ)
  have hQ : ∀ (F : MvPolynomial (Fin n) aux_sym_5270) (t : auxDef_1609),
      MvPolynomial.aeval (fun i => aux_sym_2662.aux_sym_5590 (z i t)) F =
        MvPolynomial.aeval (fun k => H k (((ρ * (t : ℝ) : ℝ) : ℂ) ^ e)) F := by
    intro F t
    have h1 := h_step_24278 _ (hball t t.2)
    have h2 : (fun i => aux_sym_2662.aux_sym_5590 (z i t)) = fun k => H k (((ρ * (t : ℝ) : ℝ) : ℂ) ^ e) :=
      funext fun k => (h1.2 k).1
    rw [h2]
  refine ⟨z, fun k => ?_, fun k t => ((h_step_24278 _ (hball t t.2)).2 k).2.1,
    fun F => ⟨fun hF => ?_, fun hF => ?_⟩, fun i hi => ?_, fun i hi i' hi' => ?_⟩
  · refine ⟨fun t : ℝ => aux_sym_1443 k ((ρ * t : ℝ) : ℂ), fun t ht => ?_, fun t => rfl⟩
    have h1 : AnalyticAt ℂ (aux_sym_1443 k) ((ρ * t : ℝ) : ℂ) := ((h_step_24278 _ (hball t ht)).2 k).2.2
    have h2 : AnalyticAt ℝ (fun t : ℝ => ((ρ * t : ℝ) : ℂ)) t :=
      (Complex.ofRealCLM.analyticAt _).comp (analyticAt_const.mul analyticAt_id)
    exact AnalyticAt.comp (g := aux_sym_1443 k) (f := fun t : ℝ => ((ρ * t : ℝ) : ℂ)) h1.restrictScalars h2
  · have hcont : ContinuousAt (fun u => MvPolynomial.aeval (fun k => H k u) F) 0 :=
      (mvpoly_complex_lem_4 H 0 (fun k => h_step_13979 k) F).continuousAt
    let G : ℝ → ℂ := fun t => MvPolynomial.aeval (fun k => H k (((ρ * t : ℝ) : ℂ) ^ e)) F
    have aux_sym_7472 : ContinuousAt (fun t : ℝ => ((ρ * t : ℝ) : ℂ) ^ e) 0 :=
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).pow e).continuousAt
    have h_step_5343 : ((ρ * (0 : ℝ) : ℝ) : ℂ) ^ e = 0 := by simp [zero_pow he0.ne']
    have h_step_32086 : ContinuousAt G 0 := ContinuousAt.comp_of_eq (g := fun u => MvPolynomial.aeval (fun k => H k u) F)
      (f := fun t : ℝ => ((ρ * t : ℝ) : ℂ) ^ e) hcont aux_sym_7472 h_step_5343
    have h_step_41509 : G 0 = 0 := by
      have h1 : Tendsto G (𝓝[>] 0) (𝓝 (G 0)) := h_step_32086.tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto G (𝓝[>] 0) (𝓝 0) := by
        apply tendsto_const_nhds.congr'
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
        exact ((hQ F ⟨t, ht⟩).symm.trans (hF ⟨t, ht⟩)).symm
      exact tendsto_nhds_unique h1 h2
    have h3 : G 0 = MvPolynomial.aeval x0 F := by
      show MvPolynomial.aeval (fun k => H k (((ρ * (0 : ℝ) : ℝ) : ℂ) ^ e)) F = _
      rw [h_step_5343]
      have h4 : (fun k => H k 0) = x0 := funext fun k => by rw [h_step_8519 k, h_step_1552 k]
      rw [h4]
    rw [← h3]
    exact h_step_41509
  · have h_step_41252 : (((fun u => MvPolynomial.aeval (fun k => H k u) F) : ℂ → ℂ) : aux_sym_4746) =
        ((0 : ℂ → ℂ) : aux_sym_4746) := by
      rw [mvpoly_alg_hom_lem_3]
      have h1 : (fun k => ((H k : ℂ → ℂ) : aux_sym_4746)) = fun k => ((Z k : AuxStruct4) : aux_sym_4746) := by
        funext k
        rw [← complex_eq_lem_432 (Z k)]
        exact (Germ.coe_eq.2 (h_step_13901 k)).symm
      rw [h1]
      have h2 := MvPolynomial.eval₂_comp_left AuxStruct4.subtype (ringHomComplexDef_28.comp (algebraMap aux_sym_5270 ℂ)) Z F
      rw [h_step_22433 F hF, map_zero] at h2
      exact h2.symm
    have aux_sym_6647 : (fun u => MvPolynomial.aeval (fun k => H k u) F) =ᶠ[𝓝 0] (0 : ℂ → ℂ) :=
      Germ.coe_eq.1 h_step_41252
    have han : AnalyticOnNhd ℂ (fun u => MvPolynomial.aeval (fun k => H k u) F)
        (Metric.ball 0 r) := fun u hu => mvpoly_complex_lem_4 H u (fun k => h_step_55866 u hu k) F
    have h_step_12015 := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) r).isPreconnected (Metric.mem_ball_self hr) aux_sym_6647
    intro t
    rw [hQ F t]
    exact h_step_12015 (h_step_24278 _ (hball t t.2)).1
  · refine ⟨⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 4, by norm_num, by norm_num⟩, ?_⟩
    show aux_sym_1443 i ((ρ * (1 / 2 : ℝ) : ℝ) : ℂ) ≠ aux_sym_1443 i ((ρ * (1 / 4 : ℝ) : ℝ) : ℂ)
    rw [h_step_42346 i hi, h_step_42346 i hi]
    intro h
    have h1 := add_left_cancel h
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.ofReal_inj] at h1
    have h2 : (ρ * (1 / 4 : ℝ)) ^ e < (ρ * (1 / 2 : ℝ)) ^ e :=
      pow_lt_pow_left₀ (by nlinarith) (by positivity) he0.ne'
    linarith
  · refine ⟨z0 i - z0 i', fun t => ?_⟩
    show aux_sym_1443 i _ - aux_sym_1443 i' _ = _
    rw [h_step_42346 i hi, h_step_42346 i' hi']
    ring

end

end aux_sym_2662.Z.IntermediateFieldMvpolyNs10

namespace aux_sym_2662.Z.IntermediateFieldMvpolyNs10

theorem aux_lem_11004 : aux_sym_2662.Z.intermediateFieldMvpolyIdealDef_11 := aux_lem_13664 aux_sym_2662.Z.IntermediateFieldMvpolyNs15.aux_lem_29882 aux_sym_2662.Z.IntermediateFieldMvpolyNs15.aux_lem_16461

end aux_sym_2662.Z.IntermediateFieldMvpolyNs10
