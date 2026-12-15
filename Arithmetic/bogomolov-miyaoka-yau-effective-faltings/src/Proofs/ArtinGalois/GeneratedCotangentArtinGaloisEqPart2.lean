module
public import Proofs.PolynomialRings.GeneratedCotangentPolynomialRingsEqPart3
public import Proofs.PolynomialRings.GeneratedCotangentPolynomialRings308
public import Proofs.MatrixLinear.GeneratedCotangentSumEqMatrix

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open MvPolynomial

variable {ι F : Type} [Fintype ι] [Field F] {T : Finset ι}
  {mvpoly_poly_fld_6 : ι → MvPolynomial ι ℤ} {x : ι → F}
  {w : ι → MvPowerSeries T F} {r d : ℕ}
variable {k : Type} [Field k] [Algebra k F] {h_step_hyp_20042 : Type} {ρ : h_step_hyp_20042 → MvPolynomial (Fin (r + 1)) k}

private theorem artin_galois_eq_lem_5182 {E L : Type} [Field E] [Field L] [Algebra E L]
    (S : Set L) :
    IntermediateField.adjoin E (((↑) : IntermediateField.adjoin E S → L) ⁻¹' S) = ⊤ := by
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, Set.image_preimage_eq_of_subset]
  exact fun s hs => ⟨⟨s, IntermediateField.subset_adjoin E S hs⟩, rfl⟩

theorem artin_galois_prop_lem_2460 [CharZero F] (ω : ArtinGaloisHelpersNs4 ρ) (o : Fin (r + 1))
    (hx : Arithmetic2.V.EffectiveForm.IsMvpolyPolyPropPred238 T mvpoly_poly_fld_6 x) (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (h_mem_hyp_3222 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (mvpoly_poly_fld_6 i) = 0) (wittSubspaceDef_1026 : Fin (r + 1) → ι) {c : ℕ} (C : Fin c ⊕ Fin d ≃ T)
    (h_le_hyp_6934 : Fin d → T → MvPowerSeries T F) (hcU : ∀ j t, PolynomialRingsNs314 x w (h_le_hyp_6934 j t))
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (h_step_hyp_7622 : ∀ f, MvPowerSeries.constantCoeff (Φ f) =
      algebraMap F (AlgebraicClosure F) (MvPowerSeries.constantCoeff f))
    (h_mem_hyp_1606 : ∀ j f, MvPowerSeries.pderiv j (Φ f) = Φ (∑ t, h_le_hyp_6934 j t * MvPowerSeries.pderiv t f))
    (ψ : polynomialRingsDef_1004 x w →ₐ[F] artinGaloisDef_1238 Φ w wittSubspaceDef_1026)
    (hψ : ∀ f, (ψ f : ArtinGaloisStruct652 F d) = algebraMap _ (ArtinGaloisStruct652 F d) (Φ f))
    (Θ : Fin d → Derivation (AlgebraicClosure F) (artinGaloisDef_1238 Φ w wittSubspaceDef_1026) (artinGaloisDef_1238 Φ w wittSubspaceDef_1026))
    (hΘ : ∀ j f, Θ j (ψ f) = ψ ⟨∑ t, h_le_hyp_6934 j t * MvPowerSeries.pderiv t (f : MvPowerSeries T F),
      sum_prop_lem_28 (hcU j) fun t =>
        (polynomial_rings_iff_lem_302.mp f.2).mvpoly_poly_eq_of_computable_lem hx hw0 h_mem_hyp_3222 hw t⟩)
    (Q : Fin c → MvPowerSeries T F) (hQ : ∀ i, PolynomialRingsNs314 x w (Q i))
    (h_le_hyp_1918 : ∀ i j, ∑ t, h_le_hyp_6934 j t * MvPowerSeries.pderiv t (Q i) = 0)
    (h_step_hyp_13568 : MvPowerSeries.constantCoeff
      (Matrix.of fun i j => MvPowerSeries.pderiv (C (.inl j)) (Q i)).det ≠ 0)
    (P : Fin d → Fin ω.g)
    (hP : ∀ i j, ∑ t, h_le_hyp_6934 j t * derivSumDef_6 ω o w wittSubspaceDef_1026 (P i) t = if i = j then 1 else 0)
    (D : Derivation (AlgebraicClosure F) (artinGaloisDef_1238 Φ w wittSubspaceDef_1026) (artinGaloisDef_1238 Φ w wittSubspaceDef_1026)) :
    ∃ a : Fin d → artinGaloisDef_1238 Φ w wittSubspaceDef_1026, ∀ m, D m = ∑ j, a j * Θ j m := by
  classical
  let A : Matrix (Fin c) T (artinGaloisDef_1238 Φ w wittSubspaceDef_1026) := Matrix.of fun i t =>
    ψ ⟨MvPowerSeries.pderiv t (Q i), (hQ i).mvpoly_poly_eq_of_computable_lem hx hw0 h_mem_hyp_3222 hw t⟩
  let u : Fin d → T → artinGaloisDef_1238 Φ w wittSubspaceDef_1026 := fun j t => ψ ⟨h_le_hyp_6934 j t, hcU j t⟩
  let B : Matrix (Fin d) T (artinGaloisDef_1238 Φ w wittSubspaceDef_1026) := Matrix.of fun i t =>
    ψ ⟨derivSumDef_6 ω o w wittSubspaceDef_1026 (P i) t, polynomial_rings_prop_lem_1028 ω o hx hw0 h_mem_hyp_3222 hw wittSubspaceDef_1026 (P i) t⟩
  let y : T → artinGaloisDef_1238 Φ w wittSubspaceDef_1026 := fun t => D (ψ ⟨w t, polynomial_rings_eq_lem_6770 (t : ι)⟩)
  have h_eq_hyp_3242 := polynomial_rings_prop_lem_788 hx hw0 h_mem_hyp_3222 hw wittSubspaceDef_1026 h_le_hyp_6934 hcU Φ ψ Θ hΘ
  have hA : (Matrix.of fun i j => A i (C (.inl j))).det ≠ 0 :=
    polynomial_rings_prop_lem_772 hx hw0 h_mem_hyp_3222 hw wittSubspaceDef_1026 Φ ψ C Q hQ h_step_hyp_13568
  have hu : ∀ j, A.mulVec (u j) = 0 := by
    intro j
    funext i
    have h := polynomial_rings_prop_lem_308 hx hw0 h_mem_hyp_3222 hw wittSubspaceDef_1026 h_le_hyp_6934 Φ h_step_hyp_7622 h_mem_hyp_1606 ψ hψ Q hQ h_le_hyp_1918 (Θ j) i
    simp only [h_eq_hyp_3242] at h
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, A, u, Pi.zero_apply]
    rw [← h]
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  have hB : ∀ i j, (B.mulVec (u j)) i = if i = j then 1 else 0 := by
    intro i j
    have e : (∑ t, (⟨derivSumDef_6 ω o w wittSubspaceDef_1026 (P i) t,
        polynomial_rings_prop_lem_1028 ω o hx hw0 h_mem_hyp_3222 hw wittSubspaceDef_1026 (P i) t⟩ : polynomialRingsDef_1004 x w) *
        ⟨h_le_hyp_6934 j t, hcU j t⟩) = if i = j then 1 else 0 := by
      apply Subtype.ext
      simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul]
      rw [Finset.sum_congr rfl fun t _ => mul_comm _ _, hP i j]
      split_ifs <;> simp
    have e' := congrArg ψ e
    simp only [map_sum, map_mul] at e'
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, B, u]
    rw [e']
    split_ifs <;> simp
  have hy : A.mulVec y = 0 := by
    funext i
    have h := polynomial_rings_prop_lem_308 hx hw0 h_mem_hyp_3222 hw wittSubspaceDef_1026 h_le_hyp_6934 Φ h_step_hyp_7622 h_mem_hyp_1606 ψ hψ Q hQ h_le_hyp_1918 D i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, A, y, Pi.zero_apply]
    rw [← h]
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  have h_step_hyp_48096 := sum_eq_of_matrix_det_lem_20 C A hA u hu B hB hy
  refine ⟨B.mulVec y, ?_⟩
  set a := B.mulVec y
  let D' : Derivation (AlgebraicClosure F) (artinGaloisDef_1238 Φ w wittSubspaceDef_1026) (artinGaloisDef_1238 Φ w wittSubspaceDef_1026) :=
    Derivation.mk'
      { toFun := fun m => ∑ j, a j * Θ j m
        map_add' := fun m m' => by
          simp only [map_add, mul_add, Finset.sum_add_distrib]
        map_smul' := fun e m => by
          rw [RingHom.id_apply, Finset.smul_sum]
          exact Finset.sum_congr rfl fun j _ => by rw [(Θ j).map_smul, mul_smul_comm] }
      fun p q => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Derivation.leibniz, smul_eq_mul, mul_add,
          Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  have hD' : ∀ m, D' m = ∑ j, a j * Θ j m := fun m => rfl
  have h_step_hyp_46074 : ∀ t : T,
      D (ψ ⟨w t, polynomial_rings_eq_lem_6770 (t : ι)⟩) = D' (ψ ⟨w t, polynomial_rings_eq_lem_6770 (t : ι)⟩) := by
    intro t
    rw [hD']
    have h := congrFun h_step_hyp_48096 t
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    simp only [h_eq_hyp_3242]
    exact h
  have hreg : ∀ f, D (ψ f) = D' (ψ f) := by
    intro f
    have h1 : D (ψ f) = ∑ t : T, D (ψ ⟨w t, polynomial_rings_eq_lem_6770 (t : ι)⟩) *
        ψ ⟨MvPowerSeries.pderiv t (f : MvPowerSeries T F),
          (polynomial_rings_iff_lem_302.mp f.2).mvpoly_poly_eq_of_computable_lem hx hw0 h_mem_hyp_3222 hw t⟩ :=
      polynomial_rings_prop_of_mvpoly_poly_lem_88 hx hw0 h_mem_hyp_3222 hw ψ (D.restrictScalars F) f
    have h2 : D' (ψ f) = ∑ t : T, D' (ψ ⟨w t, polynomial_rings_eq_lem_6770 (t : ι)⟩) *
        ψ ⟨MvPowerSeries.pderiv t (f : MvPowerSeries T F),
          (polynomial_rings_iff_lem_302.mp f.2).mvpoly_poly_eq_of_computable_lem hx hw0 h_mem_hyp_3222 hw t⟩ :=
      polynomial_rings_prop_of_mvpoly_poly_lem_88 hx hw0 h_mem_hyp_3222 hw ψ (D'.restrictScalars F) f
    rw [h1, h2]
    simp only [h_step_hyp_46074]
  have h_eq_hyp_594 : D = D' := by
    refine artin_galois_eq_lem_6492 (artin_galois_eq_lem_5182 _) ?_
    rintro s ⟨l, hl⟩
    have hs : s = ψ ⟨w (wittSubspaceDef_1026 l), polynomial_rings_eq_lem_6770 (wittSubspaceDef_1026 l)⟩ := Subtype.ext (by rw [hψ]; exact hl.symm)
    rw [hs]
    exact hreg _
  intro m
  rw [← hD', ← h_eq_hyp_594]

end Corollaries.GeneratedCotangent
