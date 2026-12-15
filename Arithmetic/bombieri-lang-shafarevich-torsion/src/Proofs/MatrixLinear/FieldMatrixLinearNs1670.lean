module
public import Proofs.MatrixLinear.ConvexMeasureNs80SumEq722

@[expose] public section

noncomputable section
namespace Arithmetic2.V.PolynomialRingsNs106.MatrixLinearNs1894.Field
open MvPolynomial Arithmetic2.V.PolynomialRingsNs106.MatrixLinearNs1894.Derivation Arithmetic2.V.PolynomialRingsNs106.MatrixLinearNs1894.ConvexMeasureNs80

variable {S : System} {lead : S.B → S.σ} {p : Ideal (MvPolynomial (S.σ ⊕ S.ν) ℚ)} {K : Type} [Field K]
  [CharZero K] {f : MvPolynomial (S.σ ⊕ S.ν) ℚ →+* K}

structure MatrixLinearNs1670 (S : System) (lead : S.B → S.σ) (p : Ideal (MvPolynomial (S.σ ⊕ S.ν) ℚ))
    (f : MvPolynomial (S.σ ⊕ S.ν) ℚ →+* K) : Prop where
  val_fld_1102 : S.IsWittSubspaceEqPred1426 lead
  minimal : p ∈ ((mvpolyPolyIdealDef_156 S) lead).minimalPrimes
  val_fld_1822 : (mvpolyPolyMatrixDef_102 S).det ∉ p
  ker : ∀ r, f r = 0 ↔ r ∈ p
  mvpoly_poly_exists_lem_126 : IsPolynomialRingsExistsPred198 f

namespace MatrixLinearNs1670
variable (hc : MatrixLinearNs1670 S lead p f)
include hc

theorem matrix_linear_eq_zero_of_mvpoly_poly_lem {r : MvPolynomial (S.σ ⊕ S.ν) ℚ} (hr : r ∈ (mvpolyPolyIdealDef_156 S) lead) : f r = 0 :=
  (hc.ker r).2 (hc.minimal.1.2 hr)

theorem ideal_eq_zero_lem_44 (i : S.ν) : f ((mvpolyPolyIdealDef_178 S) i) = 0 :=
  hc.matrix_linear_eq_zero_of_mvpoly_poly_lem (Ideal.subset_span (Or.inl ⟨i, rfl⟩))

theorem ideal_det_ne_zero_lem (s : S.σ) : f (X (.inl (lead (S.β (.inl s))))) = 1 :=
  sub_eq_zero.1 (by rw [← map_one f, ← map_sub]; exact hc.matrix_linear_eq_zero_of_mvpoly_poly_lem (Ideal.subset_span (Or.inr ⟨s, rfl⟩)))

theorem det_ne_zero_lem_176 : f (mvpolyPolyMatrixDef_102 S).det ≠ 0 := fun h => hc.val_fld_1822 ((hc.ker _).1 h)

def tangent_2 (t : S.WittSubspaceNs64 lead) : Derivation ℚ K K :=
  (f (mvpolyPolyMatrixDef_102 S).det)⁻¹ • polynomialRingsDef_316 ((mvpolyPolyDerivDef_8 S) t.1) hc.mvpoly_poly_exists_lem_126 fun r hr => (hc.ker _).2
    (polynomial_rings_mem_of_ideal_prime_lem_4 _ ((matrix_linear_mem_lem_1622 S) lead hc.val_fld_1102 t) hc.minimal ((hc.ker r).1 hr))

theorem matrix_linear_eq_zero_lem_352 (t : S.WittSubspaceNs64 lead) (s : S.σ) : hc.tangent_2 t (f (X (.inl s))) = if t.1 = s then 1 else 0 := by
  simp only [tangent_2, Derivation.smul_apply, polynomial_rings_eq_lem_4482, deriv_eq_zero_lem_128, mvpolyPolyMatrixDef_92, Sum.elim_inl,
    smul_eq_mul]
  by_cases h : t.1 = s
  · subst h; simp [inv_mul_cancel₀ hc.det_ne_zero_lem_176]
  · simp [h, Ne.symm h]

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_60 (E : Derivation ℚ K K) (hE : ∀ s, E (f (X (.inl s))) = 0) : E = 0 := by
  have core_arithmetic_eq_lem_15176 : Matrix.mulVec (f.mapMatrix (mvpolyPolyMatrixDef_102 S)) (fun j => E (f (X (.inr j)))) = 0 := by
    ext i
    have h0 := congrArg E (hc.ideal_eq_zero_lem_44 i)
    rw [map_zero, polynomial_rings_eq_of_mvpoly_poly_lem_318 f ((mvpolyPolyIdealDef_178 S) i), deriv_eq_of_mvpoly_poly_lem_214, Fintype.sum_sum_type] at h0
    simp only [hE, mul_zero, Finset.sum_const_zero, zero_add] at h0
    simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, Pi.zero_apply]
    rw [← h0]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mvpolyPolyMatrixDef_102, Matrix.of_apply, polynomial_rings_eq_of_mvpoly_poly_lem_318 f]
  have diff_det_eq_of_matrix_lem_6 : (f.mapMatrix (mvpolyPolyMatrixDef_102 S)).det ≠ 0 := by
    rw [← RingHom.map_det]; exact hc.det_ne_zero_lem_176
  have core_arithmetic_eq_lem_7230 : ∀ l, E (f (X l)) = 0 := by
    rintro (s | j)
    · exact hE s
    · exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero diff_det_eq_of_matrix_lem_6 core_arithmetic_eq_lem_15176) j
  refine polynomial_rings_eq_zero_lem_400 hc.mvpoly_poly_exists_lem_126 E fun r => ?_
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_318 f r, deriv_eq_of_mvpoly_poly_lem_214]
  simp [core_arithmetic_eq_lem_7230]

omit hc in
abbrev linIndepCardDef (S : System) (lead : S.B → S.σ) : Fin (Fintype.card (S.WittSubspaceNs64 lead)) ≃ S.WittSubspaceNs64 lead :=
  (Fintype.equivFin _).symm

theorem lin_indep_eq_lem_60 :
    LinearIndependent K fun j => hc.tangent_2 (linIndepCardDef S lead j) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have h := congrArg (fun E : Derivation ℚ K K => E (f (X (.inl (linIndepCardDef S lead i).1)))) hg
  simp only [sum_eq_lem_722, matrix_linear_eq_zero_lem_352, Derivation.zero_apply] at h
  rw [Finset.sum_eq_single i] at h
  · simpa using h
  · intro j _ hji
    rw [if_neg, mul_zero]
    intro h'
    exact hji ((linIndepCardDef S lead).injective (Subtype.ext h'))
  · intro h'; exact absurd hi h'

theorem submodule_sum_le_lem : ⊤ ≤ Submodule.span K (Set.range fun j => hc.tangent_2 (linIndepCardDef S lead j)) := by
  intro E _
  have hE : E = ∑ j, E (f (X (.inl (linIndepCardDef S lead j).1))) • hc.tangent_2 (linIndepCardDef S lead j) := by
    rw [← sub_eq_zero]
    refine hc.polynomial_rings_eq_zero_of_mvpoly_poly_lem_60 _ fun s => ?_
    rw [Derivation.sub_apply, sum_eq_lem_722]
    by_cases hs : lead (S.β (.inl s)) = s
    · have h1 := hc.ideal_det_ne_zero_lem s
      rw [hs] at h1
      simp [h1]
    · simp only [matrix_linear_eq_zero_lem_352]
      rw [Finset.sum_eq_single ((linIndepCardDef S lead).symm ⟨s, hs⟩)]
      · simp
      · intro j _ hj
        rw [if_neg, mul_zero]
        intro h
        apply hj
        rw [Equiv.eq_symm_apply]
        exact Subtype.ext h
      · simp
  rw [hE]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

def cardDef_86 : Module.Basis (Fin (Fintype.card (S.WittSubspaceNs64 lead))) K (Derivation ℚ K K) :=
  Module.Basis.mk hc.lin_indep_eq_lem_60 hc.submodule_sum_le_lem

theorem matrix_linear_eq_of_card_lem_8 (j : Fin (Fintype.card (S.WittSubspaceNs64 lead))) :
    hc.cardDef_86 j = hc.tangent_2 (linIndepCardDef S lead j) :=
  Module.Basis.mk_apply _ _ _

end MatrixLinearNs1670

abbrev MvpolyPolyCardStruct62 (f : MvPolynomial (S.σ ⊕ S.ν) ℚ →+* K) : Type := {l : S.σ ⊕ S.ν // f (X l) ≠ 0}

def combinatorics_graph_eq_of_finrank_lem (f : MvPolynomial (S.σ ⊕ S.ν) ℚ →+* K) : Fin (Nat.card (MvpolyPolyCardStruct62 f) + 1) → K :=
  Fin.cons 1 fun i => f (X ((Finite.equivFin (MvpolyPolyCardStruct62 f)).symm i).1)

theorem matrix_linear_eq_lem_1628 (l : S.σ ⊕ S.ν) (hl : f (X l) ≠ 0) :
    combinatorics_graph_eq_of_finrank_lem f ((Finite.equivFin (MvpolyPolyCardStruct62 f) ⟨l, hl⟩).succ) = f (X l) := by
  simp [combinatorics_graph_eq_of_finrank_lem]

namespace MatrixLinearNs1670
variable (hc : MatrixLinearNs1670 S lead p f)
include hc

theorem matrix_linear_eq_lem_1924 : IntermediateField.adjoin ℚ (Set.range (combinatorics_graph_eq_of_finrank_lem f)) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  obtain ⟨a, b, hb, rfl⟩ := hc.mvpoly_poly_exists_lem_126 y
  have h1 : ∀ l, f (X l) ∈ IntermediateField.adjoin ℚ (Set.range (combinatorics_graph_eq_of_finrank_lem f)) := by
    intro l
    by_cases hl : f (X l) = 0
    · rw [hl]; exact zero_mem _
    · exact IntermediateField.subset_adjoin _ _ ⟨_, matrix_linear_eq_lem_1628 l hl⟩
  have hmem : ∀ r, f r ∈ IntermediateField.adjoin ℚ (Set.range (combinatorics_graph_eq_of_finrank_lem f)) := by
    intro r
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_318 f r]
    induction r using MvPolynomial.induction_on with
    | C q => rw [aeval_C]; exact IntermediateField.algebraMap_mem _ q
    | add r q hr hq => rw [map_add]; exact add_mem hr hq
    | mul_X r l hr => rw [map_mul, aeval_X]; exact mul_mem hr (h1 l)
  exact div_mem (hmem a) (hmem b)

def mvpoly_poly_eq_lem_28 : AbcStatement.Pair where
  K := K
  M := Nat.card (MvpolyPolyCardStruct62 f)
  x := combinatorics_graph_eq_of_finrank_lem f
  x_zero := rfl
  x_ne := by
    intro b
    refine Fin.cases ?_ (fun i => ?_) b
    · simp [combinatorics_graph_eq_of_finrank_lem]
    · simpa [combinatorics_graph_eq_of_finrank_lem] using ((Finite.equivFin (MvpolyPolyCardStruct62 f)).symm i).2
  adjoin_x := hc.matrix_linear_eq_lem_1924
  n := Fintype.card (S.WittSubspaceNs64 lead)
  deriv_sum_eq_of_coeff_lem := hc.cardDef_86
  r := 1
  g := fun _ => 1
  deg := fun _ => 0
  homogeneous := fun _ => isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

def convexMeasureDef_26 : S.ArtinGaloisNs80 lead where
  P := hc.mvpoly_poly_eq_lem_28
  X := fun l => f (X l)
  zero i := by
    show aeval (fun l => f (X l)) (S.ρ i) = 0
    rw [← (matrix_linear_eq_lem_2126 S), ← polynomial_rings_eq_of_mvpoly_poly_lem_318 f]
    exact hc.ideal_eq_zero_lem_44 i
  jacobian := by
    show (Matrix.of fun i j => aeval (fun l => f (X l)) (pderiv (.inr j) (S.ρ i))).det ≠ 0
    rw [← (matrix_det_eq_of_mvpoly_poly_lem_32 S), ← polynomial_rings_eq_of_mvpoly_poly_lem_318 f]
    exact hc.det_ne_zero_lem_176
  polynomial_rings_prop_of_matrix_det_lem_8 := hc.ideal_det_ne_zero_lem
  polynomial_rings_eq_lem_5546 := by
    intro b
    refine Fin.cases (Or.inl ?_) (fun i => Or.inr ⟨((Finite.equivFin (MvpolyPolyCardStruct62 f)).symm i).1, ?_⟩) b
    · exact hc.mvpoly_poly_eq_lem_28.x_zero
    · show combinatorics_graph_eq_of_finrank_lem f i.succ = _
      exact Fin.cons_succ _ _ _
  coord := by
    intro l
    by_cases hl : f (X l) = 0
    · exact Or.inl hl
    · exact Or.inr ⟨(Finite.equivFin (MvpolyPolyCardStruct62 f) ⟨l, hl⟩).succ, matrix_linear_eq_lem_1628 l hl⟩
  free := linIndepCardDef S lead
  dual := by
    intro j s
    have h := hc.matrix_linear_eq_of_card_lem_8 j
    show hc.cardDef_86 j (f (X (.inl s))) = _
    rw [h]
    exact hc.matrix_linear_eq_zero_lem_352 _ s

theorem matrix_linear_eq_of_mvpoly_poly_lem_40 {F : Type} [Field F] [CharZero F] (x : S.σ ⊕ S.ν → F)
    (hx : p ≤ RingHom.ker (aeval x : MvPolynomial (S.σ ⊕ S.ν) ℚ →ₐ[ℚ] F)) :
    ∃ φ : Algebra.adjoin ℚ (Set.range fun l => f (X l)) →ₐ[ℚ] F,
      ∀ l, φ ⟨f (X l), Algebra.subset_adjoin (Set.mem_range_self l)⟩ = x l := by
  let g : MvPolynomial (S.σ ⊕ S.ν) ℚ →ₐ[ℚ] K := aeval fun l => f (X l)
  have hg : ∀ r, g r = f r := fun r => (polynomial_rings_eq_of_mvpoly_poly_lem_318 f r).symm
  have det_exists_lem_30 : ∀ a ∈ RingHom.ker g, aeval x a = 0 := by
    intro r hr
    apply hx
    rw [RingHom.mem_ker, hg] at hr
    exact (hc.ker r).1 hr
  have hadj : Algebra.adjoin ℚ (Set.range fun l => f (X l)) = g.range := Algebra.adjoin_range_eq_range_aeval ℚ _
  let e₁ : Algebra.adjoin ℚ (Set.range fun l => f (X l)) ≃ₐ[ℚ] g.range :=
    Subalgebra.equivOfEq (Algebra.adjoin ℚ (Set.range fun l => f (X l))) g.range hadj
  let e₂ : (MvPolynomial (S.σ ⊕ S.ν) ℚ ⧸ RingHom.ker g) ≃ₐ[ℚ] g.range := Ideal.quotientKerEquivRange g
  refine ⟨(Ideal.Quotient.liftₐ (RingHom.ker g) (aeval x) det_exists_lem_30).comp (e₂.symm.toAlgHom.comp e₁.toAlgHom),
    fun l => ?_⟩
  have h1 : e₁ ⟨f (X l), Algebra.subset_adjoin (Set.mem_range_self l)⟩ = e₂ (Ideal.Quotient.mk _ (X l)) := by
    apply Subtype.ext
    simp [e₁, e₂, Ideal.quotientKerEquivRange, g]
  show Ideal.Quotient.liftₐ (RingHom.ker g) (aeval x) det_exists_lem_30 (e₂.symm (e₁ _)) = x l
  rw [h1, AlgEquiv.symm_apply_apply, Ideal.Quotient.liftₐ_apply]
  exact (Ideal.Quotient.lift_mk (RingHom.ker g) _ det_exists_lem_30).trans (by simp)

end MatrixLinearNs1670

end Arithmetic2.V.PolynomialRingsNs106.MatrixLinearNs1894.Field
