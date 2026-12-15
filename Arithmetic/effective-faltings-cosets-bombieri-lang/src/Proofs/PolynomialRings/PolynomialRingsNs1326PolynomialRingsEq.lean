module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsEqPart11
public import Proofs.ArtinGalois.ArtinGaloisNs266PolynomialRingsEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs1326
open MvPolynomial

variable {S : MatrixLinearNs708} {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_662 {R T σ : Type} [CommSemiring R] [CommSemiring T] [Algebra R T]
    [Finite σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : T) (x : σ → T) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  have := Fintype.ofFinite σ
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, IsPolyCoeffNatDegLePred6]
  ring

theorem polynomial_rings_eq_of_mvpoly_poly_lem_434 {w : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E} {x y : Fin (S.r + 1) → S.E}
    {u : S.E} (h : (fun l => eval x (w l)) = u • y) {F : MvPolynomial (Fin (S.r + 1)) S.E} {d : ℕ}
    (hF : F.IsHomogeneous d) : eval x (bind₁ w F) = u ^ d * eval y F := by
  change aeval x (bind₁ w F) = u ^ d * aeval y F
  have h' : (fun i => aeval x (w i)) = u • y := h
  rw [aeval_bind₁, h', polynomial_rings_eq_of_mvpoly_poly_lem_662 hF]

omit [Algebra S.k K] [IsScalarTower S.k S.E K] in
theorem mvpoly_poly_eq_lem_1136 {κ : Type} (c : κ → S.E) (P : MvPolynomial (Fin (S.r + 1) ⊕ κ) ℤ)
    (u : Fin (S.r + 1) → K) :
    aeval u (aeval (Sum.elim X fun i => C (c i)) P : MvPolynomial (Fin (S.r + 1)) S.E) =
      aeval (Sum.elim u fun i => algebraMap S.E K (c i)) P := by
  rw [← AlgHom.restrictScalars_apply ℤ, ← AlgHom.comp_apply, comp_aeval]
  refine congrArg (fun f => aeval f P) (funext fun s => ?_)
  rcases s with i | i <;> simp

variable (S) in
theorem polynomial_rings_prop_lem_1146 (H : Set (S.G.CoreArithmeticNs62 S.E)) (f : K →ₐ[S.E] L) {X : S.G.CoreArithmeticNs62 K} (h : S.IsMvpolyPolyEqZeroPred46 H X) :
    S.IsMvpolyPolyEqZeroPred46 H (S.G.map S.homogeneous (f.restrictScalars S.k) X) := by
  intro q e hq h_mem_hyp_1406
  have h1 := h q e hq h_mem_hyp_1406
  obtain ⟨u, hu, hrep⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.artin_galois_ne_zero_lem_280
    (S.G.polynomial_rings_eq_lem_3870 S.homogeneous (f.restrictScalars S.k) (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 X))
    (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 (S.G.map S.homogeneous (f.restrictScalars S.k) X))
  rw [hrep, polynomial_rings_eq_of_mvpoly_poly_lem_662 hq]
  have h2 : aeval (fun l => (f.restrictScalars S.k) (X.1.rep l)) q = f (aeval X.1.rep q) := by
    rw [← AlgHom.comp_apply, comp_aeval]
    rfl
  rw [h2, h1, map_zero, mul_zero]

variable (S) in
theorem polynomial_rings_eq_lem_1096 (H : Set (S.G.CoreArithmeticNs62 S.E)) {s : S.G.CoreArithmeticNs62 S.E} (hs : s ∈ H) : S.IsMvpolyPolyEqZeroPred46 H (S.const K s) := by
  have h0 : S.IsMvpolyPolyEqZeroPred46 H s := fun q e hq h_mem_hyp_1406 => h_mem_hyp_1406 s hs
  have h1 := polynomial_rings_prop_lem_1146 S H (Algebra.ofId S.E K) h0
  have h2 : (Algebra.ofId S.E K).restrictScalars S.k = IsScalarTower.toAlgHom S.k S.E K := AlgHom.ext fun _ => rfl
  rwa [h2] at h1

omit [IsScalarTower S.k S.E K] in
theorem polynomial_rings_mem_lem_622 {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]
    {δ : S.G.CoreArithmeticNs62 M} {H : AddSubgroup (S.G.CoreArithmeticNs62 S.E)} (hH : S.abelianHeightsDef_224 δ = H) {X : S.G.CoreArithmeticNs62 K}
    (hX : S.IsMvpolyPolyEqZeroPred46 (H : Set (S.G.CoreArithmeticNs62 S.E)) X) {p : S.G.CoreArithmeticNs62 S.E} (hp : X.Specialises S.E p) : p ∈ H := by
  have h : S.IsMvpolyPolyEqZeroPred46 (S.abelianHeightsDef_224 δ) p := fun q e hq h_mem_hyp_1406 => hp q e hq (hX q e hq (by rwa [← hH]))
  have h' : p ∈ S.abelianHeightsDef_224 δ := (S.matrix_linear_iff_lem_322 δ p).1 h
  rwa [hH] at h'

variable {x : Fin (S.r + 1) → S.E} {ζ : Fin (S.r + 1) → K} {J : AddSubgroup (S.G.CoreArithmeticNs62 K × S.G.CoreArithmeticNs62 S.E)}

theorem polynomial_rings_mem_of_mvpoly_poly_lem_262
    (matrix_eq_zero_lem_168 : ∀ (Q : S.G.CoreArithmeticNs62 K) (a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E),
      Q.ConvexMeasureNs74 (fun l => aeval ζ (a l)) → ∀ b, S.ω.Λ b = ∅ → eval x (a b) ≠ 0 →
        ∃ q : S.G.CoreArithmeticNs62 S.E, q.ConvexMeasureNs74 (fun l => eval x (a l)) ∧ (Q, q) ∈ J) (c : S.G.CoreArithmeticNs62 S.E) :
    (S.const K c, c) ∈ J := by
  obtain ⟨b, hb, hcb⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.polynomial_rings_eq_lem_40 (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 c)
  have hc : (S.const K c).ConvexMeasureNs74 fun l => aeval ζ (C (c.1.rep l)) := by
    simp only [aeval_C]
    exact S.G.polynomial_rings_eq_lem_3870 S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 c)
  obtain ⟨q, hq, h_le_hyp_14648⟩ := matrix_eq_zero_lem_168 _ _ hc b hb (by simpa using hcb)
  have hq' : q.ConvexMeasureNs74 c.1.rep := by simpa using hq
  rwa [PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.ext hq' (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 c)] at h_le_hyp_14648

omit [IsScalarTower S.k S.E K] in
theorem polynomial_rings_mem_of_mvpoly_poly_lem_142
    (matrix_eq_zero_lem_168 : ∀ (Q : S.G.CoreArithmeticNs62 K) (a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E),
      Q.ConvexMeasureNs74 (fun l => aeval ζ (a l)) → ∀ b, S.ω.Λ b = ∅ → eval x (a b) ≠ 0 →
        ∃ q : S.G.CoreArithmeticNs62 S.E, q.ConvexMeasureNs74 (fun l => eval x (a l)) ∧ (Q, q) ∈ J)
    {Z : S.G.CoreArithmeticNs62 K} {p : S.G.CoreArithmeticNs62 S.E} (IsConvexMeasureExistsPred82 : Z.ConvexMeasureNs74 ζ) (hp : p.ConvexMeasureNs74 x) {o : Fin (S.r + 1)} (hΛ : S.ω.Λ o = ∅)
    (hxo : x o = 1) : (Z, p) ∈ J := by
  obtain ⟨q, hq, h_le_hyp_14648⟩ := matrix_eq_zero_lem_168 Z (fun l => X l) (by simpa using IsConvexMeasureExistsPred82) o hΛ (by simp [hxo])
  have hq' : q.ConvexMeasureNs74 x := by simpa using hq
  rwa [PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.ext hq' hp] at h_le_hyp_14648

end Corollaries.LogCotangent.PolynomialRingsNs1326
