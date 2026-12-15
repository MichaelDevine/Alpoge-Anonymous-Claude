import Proofs.PolynomialRings.AbelianSettingPolynomialRingsNs1340
import Proofs.ArtinGalois.LogCotangentMvpolyPolyIdeal
import Proofs.ArtinGalois.AbelianSettingArtinGaloisEqPart3
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2
import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField Module MvPolynomial Corollaries.LogCotangent Arithmetic2.V.EffectiveForm

namespace SchemesCurvesNs834

theorem polynomial_rings_eq_of_mvpoly_poly_lem_662 {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, IsPolyCoeffNatDegLePred6]
  ring

theorem tensor_liouville_iff_of_mvpoly_poly_lem_6 {k : Type} [Field k] {r : ℕ} {κ : Type} {ρ : κ → MvPolynomial (Fin (r + 1)) k}
    {ω : PolynomialRingsNs1216 ρ} {E L : Type} [Field E] [Field L] [Algebra k L] [Algebra E L] {P : ω.CoreArithmeticNs62 L}
    {x : Fin (r + 1) → L} (h : P.ConvexMeasureNs74 x) {q : MvPolynomial (Fin (r + 1)) E} {e : ℕ} (hq : q.IsHomogeneous e) :
    aeval P.1.rep q = 0 ↔ aeval x q = 0 := by
  obtain ⟨u, hu, hx⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.artin_galois_ne_zero_lem_280 h (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 P)
  rw [hx, polynomial_rings_eq_of_mvpoly_poly_lem_662 hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  (combinatorics_graph_eq_lem_6106 σ σ g g' P P).1 h hP

theorem polynomial_rings_prop_lem_1226 {k : Type} [Field k] {r g g' : ℕ} {θ : k} {p : MvPolynomial (Fin (r + 1)) k} (h : g ≤ g')
    (hp : Sized2 g θ p) : Sized2 g' θ p := by
  obtain ⟨q, hq, rfl⟩ := hp
  exact ⟨q, witt_subspace_prop_of_mvpoly_poly_lem_190 h hq, rfl⟩

theorem schemes_curves_prop_of_mvpoly_poly_lem_30 {k : Type} [Field k] {r : ℕ} {κ : Type} {ρ : κ → MvPolynomial (Fin (r + 1)) k}
    {ω : PolynomialRingsNs1216 ρ} {G : ω.PolynomialRingsNs1508} {g g' : ℕ} {θ : k} (h : g ≤ g') (hG : G.IsMvpolyPolyPropPred236 g θ) :
    G.IsMvpolyPolyPropPred236 g' θ := fun j l => by
  obtain ⟨q, hq, e⟩ := hG j l
  exact ⟨q, witt_subspace_prop_of_mvpoly_poly_lem_190 h hq, e⟩

theorem abelian_heights_le_lem_8 {G G' : ℕ → ℕ} (matrix_eq_zero_lem_168 : CoreArithmeticNs78 1 G G') (g : ℕ) : g ≤ G g := (matrix_eq_zero_lem_168.1.core_arithmetic_le_lem_36 g).le

theorem schemes_curves_le_lem_382 {G G' : ℕ → ℕ} (matrix_eq_zero_lem_168 : CoreArithmeticNs78 1 G G') (g : ℕ) : G (G g) ≤ G' g :=
  (CoreArithmeticNs78.lift (i := 0) matrix_eq_zero_lem_168).le (i := 2) le_rfl (by norm_num)

theorem schemes_curves_le_lem_34 {G G' : ℕ → ℕ} (matrix_eq_zero_lem_168 : CoreArithmeticNs78 1 G G') (g d : ℕ) : G (G g + d) ≤ G' (g + d) := by
  have hG := matrix_eq_zero_lem_168.1
  have h1 : G g ≤ G^[1] (g + d) := hG.1 (Nat.le_add_right g d)
  have h2 : d ≤ G^[1] (g + d) := hG.up (i := 0) (Nat.le_add_left d g) (by norm_num)
  exact (CoreArithmeticNs78.lift (i := 0) matrix_eq_zero_lem_168).le (hG.abelian_heights_le_lem_2 (hG.log_le_lem_14 h1 h2)) (by norm_num)

theorem schemes_curves_le_lem_246 {G G' : ℕ → ℕ} (matrix_eq_zero_lem_168 : CoreArithmeticNs78 1 G G') (g d : ℕ) : d * G (G g + d) ≤ G' (g + d) := by
  have hG := matrix_eq_zero_lem_168.1
  have h1 : G g ≤ G^[1] (g + d) := hG.1 (Nat.le_add_right g d)
  have h2 : d ≤ G^[1] (g + d) := hG.up (i := 0) (Nat.le_add_left d g) (by norm_num)
  have h3 : G (G g + d) ≤ G^[3] (g + d) := hG.abelian_heights_le_lem_2 (hG.log_le_lem_14 h1 h2)
  have h4 : d ≤ G^[3] (g + d) := hG.up (i := 0) (Nat.le_add_left d g) (by norm_num)
  exact (CoreArithmeticNs78.lift (i := 0) matrix_eq_zero_lem_168).le (hG.tensor_liouville_le_lem_8 h4 h3) (by norm_num)

variable {K : Ground} {A : AbelianVariety K} {r : ℕ} {c : A.WittSubspaceNs1084 (r + 1)}

theorem matrix_linear_prop_lem (val_fld_2044 : SchemesCurvesNs398) (presentation : WittSubspaceNs72) (core_arithmetic_eq_lem_16682 : SchemesCurvesNs708)
    {G : ℕ → ℕ} (resize : IsMvpolyPolyLePred48 G) [NumberField K] {g : ℕ} {θ : K} (hc : c.PolynomialRingsNs1340 g θ) :
    ∃ (m : ℕ) (ρ : Fin m → MvPolynomial (Fin (r + 1)) K) (ω : PolynomialRingsNs1216 ρ) (G₁ : ω.PolynomialRingsNs1508)
      (f : Additive (A.CoreArithmeticNs62 (algebraMap K Algebraic2)) ≃+ G₁.CoreArithmeticNs62 Algebraic2) (L : Type) (_ : Field L)
      (_ : Algebra K L) (o : Fin (r + 1)) (ζ : Fin (r + 1) → L), Homogeneous2 ρ ∧ ω.IsMvpolyPolySumExistsPred ∧ ω.Closed2 ∧
      (∀ b, ω.Λ b = ∅) ∧ PolynomialRingsNs1504 (G g) θ ρ ω ∧ G₁.IsMvpolyPolyPropPred236 g θ ∧ ω.IsMvpolyPolyEqZeroPred o ζ ∧
      ∀ P x, (f (.ofMul P)).ConvexMeasureNs74 x ↔ c.SchemesCurvesNs798 P x := by
  obtain ⟨hadj, h_step_hyp_41356, m, n, ρ, law, hsize, hρ, h_le_hyp_10892, h_step_hyp_41128, h_step_hyp_28838, h_step_hyp_50860⟩ := hc
  obtain ⟨n₀, ρ₀, h_step_hyp_41136, G₀, f₀, h_le_hyp_2296, h_step_hyp_32554, h_step_hyp_52486, h_le_hyp_13046, hf₀⟩ :=
    SchemesCurvesNs818.polynomial_rings_prop_of_mvpoly_poly_lem_454 val_fld_2044 presentation c
  have hirr := MatrixLinearNs2172.polynomial_rings_prop_lem_1138 core_arithmetic_eq_lem_16682 h_le_hyp_2296 h_le_hyp_13046 hf₀
  obtain ⟨L, _, _, o, ζ, h_step_hyp_19058, h_step_hyp_59830, h_step_hyp_28672, hζ⟩ := MatrixLinearNs2172.mvpoly_poly_eq_zero_lem_108 (E := Algebraic2) h_le_hyp_2296 hirr
  have hgen : h_step_hyp_41136.IsMvpolyPolyEqZeroPred o ζ := MatrixLinearNs2172.artin_galois_eq_lem_10544 h_le_hyp_2296 h_le_hyp_13046 h_step_hyp_19058 h_step_hyp_59830 h_step_hyp_28672
    fun q m hq => MatrixLinearNs2172.artin_galois_eq_zero_of_mvpoly_poly_lem_80 h_le_hyp_2296 hirr h_step_hyp_19058 hζ hq
  haveI : IsAlgClosure K Algebraic2 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  let S : MatrixLinearNs708 := @MatrixLinearNs708.mk K _ _ r (Fin n₀) ρ₀ h_le_hyp_2296 h_step_hyp_41136 G₀ h_step_hyp_32554 h_step_hyp_52486 Algebraic2 _ _ _
  have h_step_hyp_16948 : ∀ (p : G₀.CoreArithmeticNs62 Algebraic2) x, p.ConvexMeasureNs74 x → c.SchemesCurvesNs798 (f₀.symm p).toMul x := fun p x hp =>
    (hf₀ _ x).1 (by rw [ofMul_toMul, AddEquiv.apply_symm_apply]; exact hp)
  have h_step_hyp_746 : S.IsMvpolyPolyIdealIffPred12 ρ := fun q e hq => by
    rw [← h_step_hyp_50860 q e hq]
    constructor
    · intro h P y hy
      exact (tensor_liouville_iff_of_mvpoly_poly_lem_6 ((hf₀ P y).2 hy) hq).1 (h _)
    · intro h p
      exact h _ _ (h_step_hyp_16948 p _ (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 p))
  have h_eq_hyp_9320 : ∀ (P Q : S.G.CoreArithmeticNs62 S.E) x y, P.ConvexMeasureNs74 x → Q.ConvexMeasureNs74 y → (∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0) ∧
      ∀ j l, aeval (Sum.elim x y) (law j l) ≠ 0 → (P - Q).ConvexMeasureNs74 fun l => aeval (Sum.elim x y) (law j l) := by
    intro P Q x y hP hQ
    obtain ⟨h1, h2⟩ := h_step_hyp_28838 _ _ x y (Set.subset_univ _) (Set.subset_univ _) (h_step_hyp_16948 P x hP) (h_step_hyp_16948 Q y hQ)
    refine ⟨h1, fun j l hjl => ?_⟩
    have h3 := (hf₀ _ _).2 (h2 j l hjl)
    rwa [ofMul_mul, ofMul_inv, map_add, map_neg, ofMul_toMul, ofMul_toMul, AddEquiv.apply_symm_apply,
      AddEquiv.apply_symm_apply, ← sub_eq_add_neg] at h3
  obtain ⟨ω₁, G₁, e, prop_fld_688, h_step_hyp_48956, h_step_hyp_27026, h_step_hyp_17138, h_step_hyp_22066, h_le_hyp_1642, he⟩ :=
    resize S h_le_hyp_13046 L o ζ hgen g m n θ ρ law hadj h_step_hyp_41356 hsize hρ h_step_hyp_746 h_le_hyp_10892 h_step_hyp_41128 h_eq_hyp_9320
  exact ⟨m, ρ, ω₁, G₁, f₀.trans e, L, inferInstance, inferInstance, o, ζ, hρ, prop_fld_688, h_step_hyp_48956, h_step_hyp_27026, h_step_hyp_17138, h_step_hyp_22066,
    h_le_hyp_1642, fun P x => (he _ x).trans (hf₀ P x)⟩

end SchemesCurvesNs834

end AbelianSetting
