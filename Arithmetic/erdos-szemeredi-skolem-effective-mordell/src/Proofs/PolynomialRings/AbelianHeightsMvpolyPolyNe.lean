module
public import Proofs.WittSubspace.AbelianHeightsMvpolyPoly688
public import Proofs.CoreArithmetic.PolynomialRingsNs260CoreArithmeticEqPart2

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

theorem PolynomialRingsNs1208.mvpoly_poly_ne_zero_lem_8 (P : PolynomialRingsNs1208 g M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel τ) : ∃ v : P.η → ℂ, ∀ (G : MvPolynomial P.WittSubspaceNs16 ℤ) (F : combinatoricsGraphDef_64 g),
      aeval P.wittSubspaceDef_824 G = algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) F → ∀ x : absDef_104 g, x.1 none = 1 →
        matrixDef_182 x.1 = τ → aeval (Sum.elim (matrixDef_668 M τ) v) G = F.1 x := by
  classical
  have hC : ∀ {σ S : Type} [CommRing S] (f f' : MvPolynomial σ ℤ →+* S) (n : ℤ), f (C n) = f' (C n) :=
    fun f f' n => RingHom.congr_fun (RingHom.ext_int (f.comp C) (f'.comp C)) n
  obtain ⟨x₀, h_step_hyp_45024, h_step_hyp_42354⟩ := combinatorics_graph_eq_of_matrix_lem_146 hτ 1
  let j := algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g)
  have hj : Function.Injective j := IsFractionRing.injective (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g)
  let ι : MvPolynomial P.WittSubspaceNs16 ℤ ⧸ P.mvpolyPolyIdealDef_2 →+* WittSubspaceStruct322 g :=
    Ideal.Quotient.lift P.mvpolyPolyIdealDef_2 (aeval P.wittSubspaceDef_824).toRingHom fun a ha => ha
  have hι : Function.Injective ι := RingHom.lift_injective_of_ker_le_ideal _ _ le_rfl
  have h_step_hyp_10162 : ∀ G, ι (Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 G) = aeval P.wittSubspaceDef_824 G := fun G => rfl
  let e : combinatoricsGraphDef_64 g ≃+* j.range :=
    RingEquiv.ofBijective j.rangeRestrict
      ⟨fun a b h => hj (congrArg Subtype.val h), j.rangeRestrict_surjective⟩
  let A : Subring (MvPolynomial P.WittSubspaceNs16 ℤ ⧸ P.mvpolyPolyIdealDef_2) := j.range.comap ι
  let φ : A →+* ℂ := (Arithmetic2.PolynomialRingsNs260.MatrixLinearNs2920.value_2 x₀).toRingHom.comp
    (e.symm.toRingHom.comp ((ι.comp A.subtype).codRestrict j.range fun a => a.2))
  have hφ : ∀ (r : A) (F : combinatoricsGraphDef_64 g), ι r = j F → φ r = F.1 x₀ := by
    intro r F h
    have he : e.symm ⟨ι r, r.2⟩ = F := e.symm_apply_eq.mpr (Subtype.ext h)
    change Arithmetic2.PolynomialRingsNs260.MatrixLinearNs2920.value_2 x₀ (e.symm ⟨ι r, r.2⟩) = F.1 x₀
    rw [he]
    rfl
  have artin_galois_subset_lem_58 : ∀ a, Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 (X (Sum.inl a)) ∈ A := fun a =>
    ⟨matrixSumMatrixDef_10 M a, by simp [h_step_hyp_10162, PolynomialRingsNs1208.wittSubspaceDef_824, wittSubspaceDef_198, j]⟩
  let h_mvpoly_poly_hyp_146 : MvPolynomial (CoreArithmeticNs3768 g M) ℤ →+* A :=
    eval₂Hom (Int.castRingHom A) fun a => ⟨_, artin_galois_subset_lem_58 a⟩
  have h_step_hyp_13372 : ι.comp ((algebraMap A (MvPolynomial P.WittSubspaceNs16 ℤ ⧸ P.mvpolyPolyIdealDef_2)).comp h_mvpoly_poly_hyp_146) =
      eval₂Hom (Int.castRingHom (WittSubspaceStruct322 g)) (wittSubspaceDef_198 M) := by
    refine MvPolynomial.ringHom_ext (fun n => ?_) (fun a => ?_)
    · exact hC _ _ n
    · simp only [RingHom.comp_apply, h_mvpoly_poly_hyp_146, eval₂Hom_X']
      exact (h_step_hyp_10162 (X (Sum.inl a))).trans (by simp [PolynomialRingsNs1208.wittSubspaceDef_824])
  have hX : ∀ i, Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 (X i) ∈
      integralClosure A (MvPolynomial P.WittSubspaceNs16 ℤ ⧸ P.mvpolyPolyIdealDef_2) := by
    rintro (a | y)
    · exact (integralClosure A _).algebraMap_mem ⟨_, artin_galois_subset_lem_58 a⟩
    · obtain ⟨q, hq, polynomial_rings_eq_lem_1442⟩ := P.integral y
      refine ⟨q.map h_mvpoly_poly_hyp_146, hq.map h_mvpoly_poly_hyp_146, hι ?_⟩
      rw [Polynomial.eval₂_map, Polynomial.hom_eval₂, h_step_hyp_13372, map_zero, h_step_hyp_10162]
      simpa [PolynomialRingsNs1208.wittSubspaceDef_824] using polynomial_rings_eq_lem_1442
  have : Algebra.IsIntegral A (MvPolynomial P.WittSubspaceNs16 ℤ ⧸ P.mvpolyPolyIdealDef_2) := by
    refine ⟨fun r => ?_⟩
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective r
    change Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 G ∈ integralClosure A _
    induction G using MvPolynomial.induction_on with
    | C n =>
      rw [show Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 (C n) = (n : MvPolynomial P.WittSubspaceNs16 ℤ ⧸ P.mvpolyPolyIdealDef_2) from
        eq_intCast ((Ideal.Quotient.mk P.mvpolyPolyIdealDef_2).comp C) n]
      exact intCast_mem _ n
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul]; exact mul_mem hp (hX i)
  obtain ⟨ψ, hψ⟩ := Arithmetic2.PolynomialRingsNs260.core_arithmetic_eq_of_inj_lem_102
    (B := MvPolynomial P.WittSubspaceNs16 ℤ ⧸ P.mvpolyPolyIdealDef_2) φ (by
    intro a ha
    rw [RingHom.mem_ker] at ha ⊢
    rw [show a = 0 from Subtype.ext ha, map_zero])
  refine ⟨fun y => ψ (Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 (X (Sum.inr y))), ?_⟩
  intro G F h_le_hyp_14450 x hx1 h_step_hyp_61810
  have hx : x = x₀ := by
    refine Subtype.ext (funext fun o => ?_)
    rcases o with _ | p
    · exact hx1.trans h_step_hyp_42354.symm
    · exact congrFun (inj_eq_lem_530 (h_step_hyp_61810.trans h_step_hyp_45024.symm)) p
  subst hx
  have h_step_hyp_58592 : ∀ r : A, ψ r = φ r := fun r => RingHom.congr_fun hψ r
  have key : (aeval (Sum.elim (matrixDef_668 M τ) fun y =>
      ψ (Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 (X (Sum.inr y))))).toRingHom =
      ψ.comp (Ideal.Quotient.mk P.mvpolyPolyIdealDef_2) := by
    refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
    · exact hC _ _ n
    · rcases i with a | y
      · have h := h_step_hyp_58592 ⟨_, artin_galois_subset_lem_58 a⟩
        rw [hφ _ (matrixSumMatrixDef_10 M a) (by simp [h_step_hyp_10162, PolynomialRingsNs1208.wittSubspaceDef_824, wittSubspaceDef_198, j]),
          combinatorics_graph_eq_lem_210, hx1, h_step_hyp_61810, one_mul] at h
        simpa using h.symm
      · simp
  have hmem : Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 G ∈ A := ⟨F, by rw [h_step_hyp_10162, h_le_hyp_14450]⟩
  exact (RingHom.congr_fun key G).trans ((h_step_hyp_58592 ⟨_, hmem⟩).trans (hφ _ F (by rw [h_step_hyp_10162, h_le_hyp_14450])))

end Arithmetic2.AbelianHeights
