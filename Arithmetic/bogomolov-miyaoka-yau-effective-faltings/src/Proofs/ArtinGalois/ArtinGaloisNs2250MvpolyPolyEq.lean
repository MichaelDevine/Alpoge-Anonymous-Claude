module
public import Proofs.ArtinGalois.ArtinGaloisNs1294PolynomialRingsEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.MatrixLinearNs708.ArtinGaloisNs2250
open NumberField MvPolynomial PolynomialRingsNs1216 Pointwise
variable (S : MatrixLinearNs708) {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

private theorem mvpoly_poly_eq_lem_1484 (c : S.G.CoreArithmeticNs62 S.E) : S.const S.E c = c := by
  have := S.G.polynomial_rings_eq_lem_3870 S.homogeneous (IsScalarTower.toAlgHom S.k S.E S.E) (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 c)
  simp only [IsScalarTower.toAlgHom_apply, Algebra.algebraMap_self, RingHom.id_apply] at this
  exact CoreArithmeticNs62.ConvexMeasureNs74.ext this (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 c)

private theorem combinatorics_graph_eq_lem_32 (f : K →ₐ[S.E] L) (c : S.G.CoreArithmeticNs62 S.E) :
    S.G.map S.homogeneous (f.restrictScalars S.k) (S.const K c) = S.const L c := by
  unfold MatrixLinearNs708.const
  have e : (f.restrictScalars S.k).comp (IsScalarTower.toAlgHom S.k S.E K) = IsScalarTower.toAlgHom S.k S.E L :=
    AlgHom.ext fun t => f.commutes t
  rw [S.G.matrix_eq_lem_46, e]

private theorem mvpoly_poly_iff_lem_8 (P : S.G.CoreArithmeticNs62 K) : S.G.map S.homogeneous ((AlgHom.id S.E K).restrictScalars S.k) P = P :=
  CoreArithmeticNs62.ConvexMeasureNs74.ext (S.G.polynomial_rings_eq_lem_3870 S.homogeneous _ (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 P)) (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 P)

theorem artin_galois_eq_lem_1690 (P : S.G.CoreArithmeticNs62 K) (b : S.G.CoreArithmeticNs62 S.E) : S.abelianHeightsDef_224 (P + S.const K b) = b +ᵥ S.abelianHeightsDef_224 P := by
  ext p
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  constructor
  · intro hp
    have := ArtinGaloisNs1294.matrix_linear_prop_lem_350 S hp (-b)
    have e1 : P + S.const K b + S.const K (-b) = P := by rw [map_neg, add_neg_cancel_right]
    have e2 : p + S.const S.E (-b) = -b + p := by rw [mvpoly_poly_eq_lem_1484, add_comm]
    rw [e1, e2] at this
    exact this
  · intro hp
    have := ArtinGaloisNs1294.matrix_linear_prop_lem_350 S hp b
    have e : -b + p + S.const S.E b = p := by rw [mvpoly_poly_eq_lem_1484]; abel
    rw [e] at this
    exact this

private theorem matrix_linear_eq_lem_11782 (F : IntermediateField S.E K) {n : Type} (v : n → K) (core_arithmetic_eq_lem_15176 : ∀ s, v s ∈ F)
    (p : MvPolynomial n S.k) : aeval v p ∈ F := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, IsScalarTower.algebraMap_apply S.k S.E K]; exact F.algebraMap_mem _
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (core_arithmetic_eq_lem_15176 i)

private theorem artin_galois_le_lem_964 {Q : S.G.CoreArithmeticNs62 K} {x ξ : Fin (S.r + 1) → K} (hx : Q.ConvexMeasureNs74 x)
    (c : S.G.CoreArithmeticNs62 S.E) {b : Fin (S.r + 1)} (hξ : (Q - S.const K c).ConvexMeasureNs74 ξ) (hb : ξ b = 1) :
    IntermediateField.adjoin S.E (Set.range ξ) ≤ IntermediateField.adjoin S.E (Set.range x) := by
  let F := IntermediateField.adjoin S.E (Set.range x)
  have hc := S.G.polynomial_rings_eq_lem_3870 S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 c)
  obtain ⟨j, l, hjl⟩ := S.G.complete K Q (S.const K c) _ _ hx hc
  let w := fun m => aeval (Sum.elim x fun l => (IsScalarTower.toAlgHom S.k S.E K) (c.1.rep l)) (S.G.law j m)
  have hw : (Q - S.const K c).ConvexMeasureNs74 w := S.G.sound K Q (S.const K c) _ _ hx hc j l hjl
  have h_step_hyp_40286 : ∀ m, w m ∈ F := fun m => matrix_linear_eq_lem_11782 S F _ (by
    rintro (s | s)
    · exact IntermediateField.subset_adjoin _ _ ⟨s, rfl⟩
    · simpa using F.algebraMap_mem (c.1.rep s)) _
  obtain ⟨u, -, h_step_hyp_60898⟩ := hw.artin_galois_ne_zero_lem_280 hξ
  have hu : u = (w b)⁻¹ := by
    have := congrFun h_step_hyp_60898 b
    simp only [hb, Pi.smul_apply, smul_eq_mul] at this
    exact eq_inv_of_mul_eq_one_left this.symm
  rw [IntermediateField.adjoin_le_iff]
  rintro _ ⟨m, rfl⟩
  rw [h_step_hyp_60898, Pi.smul_apply, smul_eq_mul, hu]
  exact mul_mem (inv_mem (h_step_hyp_40286 b)) (h_step_hyp_40286 m)

theorem artin_galois_iff_lem_514 (P : S.G.CoreArithmeticNs62 K) (b : S.G.CoreArithmeticNs62 S.E) :
    b ∈ S.artinGaloisDef_1462 P ↔ ∀ p ∈ S.abelianHeightsDef_224 P, p + b ∈ S.abelianHeightsDef_224 P := by
  change b +ᵥ S.abelianHeightsDef_224 P = S.abelianHeightsDef_224 P ↔ _
  constructor
  · intro hb p hp
    rw [← hb, add_comm]
    exact Set.vadd_mem_vadd_set hp
  · intro h
    have hsub : b +ᵥ S.abelianHeightsDef_224 P ⊆ S.abelianHeightsDef_224 P := by
      rintro _ ⟨p, hp, rfl⟩
      change b + p ∈ S.abelianHeightsDef_224 P
      rw [add_comm]
      exact h p hp
    have h1 : P.Specialises S.E (P + S.const K b) := by
      rw [← ArtinGaloisNs1294.matrix_linear_iff_lem_322]
      intro q e hq h_mem_hyp_1406
      refine (ArtinGaloisNs1294.matrix_linear_iff_lem_322 S (P + S.const K b) (P + S.const K b)).2 (fun q e hq h0 => h0) q e hq
        fun p hp => h_mem_hyp_1406 p (hsub ?_)
      rwa [← artin_galois_eq_lem_1690]
    obtain ⟨matrix_linear_eq_lem_4104, ξ, x, h_step_hyp_44974, hpx, h_step_hyp_35494, hxc, -⟩ := h1.convex_measure_exists_lem_112 S.homogeneous
    have hle := artin_galois_le_lem_964 S hpx b (by rw [add_sub_cancel_right]; exact h_step_hyp_44974) h_step_hyp_35494.2.1
    have h2 : (P + S.const K b).Specialises S.E P := h1.artin_galois_prop_lem_134 h_step_hyp_44974 hpx h_step_hyp_35494.2.1 hxc.2.1
      (trdeg_le_of_injective (IntermediateField.inclusion hle) (IntermediateField.inclusion_injective hle))
    refine Set.Subset.antisymm hsub fun p hp => ?_
    rw [← artin_galois_eq_lem_1690]
    exact h2.trans hp

theorem CoreArithmeticNs18.core_arithmetic_prop_lem_1742 {P : S.G.CoreArithmeticNs62 K} (h : S.CoreArithmeticNs18 P) :
    ∃ τ : Multiplicative (S.artinGaloisDef_1462 P) →* (K ≃ₐ[S.E] K), ∀ b : S.artinGaloisDef_1462 P,
      S.G.map S.homogeneous ((τ (.ofAdd b) : K →ₐ[S.E] K).restrictScalars S.k) P = P + S.const K b := by
  have mvpoly_poly_submodule_exists_lem_6 : ∀ b : S.artinGaloisDef_1462 P, P.Specialises S.E (P + S.const K b) ∧ (P + S.const K b).Specialises S.E P := by
    intro b
    have hl : S.abelianHeightsDef_224 (P + S.const K b) = S.abelianHeightsDef_224 P := by
      rw [artin_galois_eq_lem_1690]
      exact AddAction.mem_stabilizer_iff.1 b.2
    refine ⟨?_, ?_⟩
    · rw [← ArtinGaloisNs1294.matrix_linear_iff_lem_322, ← hl, ArtinGaloisNs1294.matrix_linear_iff_lem_322]
      exact fun q e hq h0 => h0
    · rw [← ArtinGaloisNs1294.matrix_linear_iff_lem_322, hl, ArtinGaloisNs1294.matrix_linear_iff_lem_322]
      exact fun q e hq h0 => h0
  choose F hF using fun b => ArtinGaloisNs1294.CoreArithmeticNs18.matrix_linear_eq_of_mvpoly_poly_lem_40 S h (mvpoly_poly_submodule_exists_lem_6 b).1 (mvpoly_poly_submodule_exists_lem_6 b).2
  have hcomp : ∀ b c, (F b).comp (F c) = F (b + c) := fun b c => ArtinGaloisNs1294.CoreArithmeticNs18.artin_galois_eq_lem_130 S h (by
    have e : ((F b).comp (F c)).restrictScalars S.k = ((F b).restrictScalars S.k).comp ((F c).restrictScalars S.k) :=
      rfl
    rw [e, ← S.G.matrix_eq_lem_46, hF c, map_add, hF b, combinatorics_graph_eq_lem_32, hF (b + c), AddSubgroup.coe_add, map_add, add_assoc])
  have witt_subspace_eq_zero_lem_174 : F 0 = AlgHom.id S.E K := ArtinGaloisNs1294.CoreArithmeticNs18.artin_galois_eq_lem_130 S h (by
    rw [hF 0, mvpoly_poly_iff_lem_8, AddSubgroup.coe_zero, map_zero, add_zero])
  let e : S.artinGaloisDef_1462 P → (K ≃ₐ[S.E] K) := fun b => AlgEquiv.ofAlgHom (F b) (F (-b))
    (by rw [hcomp, add_neg_cancel, witt_subspace_eq_zero_lem_174]) (by rw [hcomp, neg_add_cancel, witt_subspace_eq_zero_lem_174])
  refine ⟨{ toFun := fun b => e b.toAdd, map_one' := ?_, map_mul' := ?_ }, fun b => hF b⟩
  · ext x
    show F 0 x = x
    rw [witt_subspace_eq_zero_lem_174]
    rfl
  · intro b c
    ext x
    show F (b.toAdd + c.toAdd) x = F b.toAdd (F c.toAdd x)
    rw [← hcomp]
    rfl

end Corollaries.LogCotangent.MatrixLinearNs708.ArtinGaloisNs2250
