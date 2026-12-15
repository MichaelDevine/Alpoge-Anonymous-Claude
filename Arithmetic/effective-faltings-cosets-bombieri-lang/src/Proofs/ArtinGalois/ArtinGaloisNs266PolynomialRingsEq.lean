module
public import Proofs.MatrixLinear.MatrixLinearNs708ConvexMeasureEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArtinGaloisNs266
open MvPolynomial

variable (S : MatrixLinearNs708) {K K₀ : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_662 {R T σ : Type} [CommSemiring R] [CommSemiring T] [Algebra R T]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : T) (x : σ → T) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, IsPolyCoeffNatDegLePred6]
  ring

private theorem tensor_liouville_iff_of_mvpoly_poly_lem_6 {k : Type} [Field k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : PolynomialRingsNs1216 ρ} {E L : Type} [Field E] [Field L] [Algebra k L] [Algebra E L]
    {P : ω.CoreArithmeticNs62 L} {x}
    (h : P.ConvexMeasureNs74 x) {q : MvPolynomial (Fin (r + 1)) E} {e : ℕ} (hq : q.IsHomogeneous e) :
    aeval P.1.rep q = 0 ↔ aeval x q = 0 := by
  obtain ⟨u, hu, hx⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.artin_galois_ne_zero_lem_280 h (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 P)
  rw [hx, polynomial_rings_eq_of_mvpoly_poly_lem_662 hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

private theorem artin_galois_eq_of_mvpoly_poly_lem_32 {σ R A B : Type} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x : σ → A) (p : MvPolynomial σ R) :
    aeval (fun l => f (x l)) p = f (aeval x p) := by
  rw [← AlgHom.comp_apply, comp_aeval]

private theorem artin_galois_eq_of_mvpoly_poly_lem_176 (x : Fin (S.r + 1) → S.E) (F : MvPolynomial (Fin (S.r + 1)) S.E) :
    eval x F = aeval x F := rfl

private theorem artin_galois_eq_of_mvpoly_poly_lem_408 {A : Type} [CommRing A] [Algebra S.k A] [Algebra S.E A] [IsScalarTower S.k S.E A]
    (z : Fin (S.r + 1) → A) (a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E)
    (F : MvPolynomial (Fin (S.r + 1)) S.k) :
    aeval (fun l => aeval z (a l)) F = aeval z (bind₁ a (map (algebraMap S.k S.E) F)) := by
  rw [aeval_bind₁, aeval_map_algebraMap]

theorem artin_galois_eq_lem_8914 {P : S.G.CoreArithmeticNs62 K} {H : AddSubgroup (S.G.CoreArithmeticNs62 S.E)} (h : S.abelianHeightsDef_224 P = H) :
    S.artinGaloisDef_1462 P = H := by
  ext b
  rw [S.artin_galois_iff_lem_514 P b]
  constructor
  · intro hb
    have h0 : (0 : S.G.CoreArithmeticNs62 S.E) ∈ S.abelianHeightsDef_224 P := by rw [h]; exact H.zero_mem
    have h1 := hb 0 h0
    rw [h, zero_add] at h1
    exact h1
  · intro hb p hp
    rw [h] at hp ⊢
    exact H.add_mem hp hb

theorem artin_galois_eq_zero_of_mvpoly_poly_lem_94 {Z : S.G.CoreArithmeticNs62 K₀} {p : S.G.CoreArithmeticNs62 S.E} {ζ : Fin (S.r + 1) → K₀} {x : Fin (S.r + 1) → S.E}
    {o : Fin (S.r + 1)} (IsConvexMeasureExistsPred82 : Z.ConvexMeasureNs74 ζ) (hp : p.ConvexMeasureNs74 x) (hζ : ζ o = 1) (hx : x o = 1) (h : Z.Specialises S.E p)
    {F : MvPolynomial (Fin (S.r + 1)) S.E} (hF : aeval ζ F = 0) : eval x F = 0 := by
  rw [artin_galois_eq_of_mvpoly_poly_lem_176]
  exact (PolynomialRingsNs1216.CoreArithmeticNs62.mvpoly_poly_eq_zero_lem_170 (E := S.E) IsConvexMeasureExistsPred82 hp hζ hx).1 h F hF

theorem mvpoly_poly_exists_lem_240 {Z : S.G.CoreArithmeticNs62 K₀} {ζ : Fin (S.r + 1) → K₀} {o : Fin (S.r + 1)} (IsConvexMeasureExistsPred82 : Z.ConvexMeasureNs74 ζ)
    (hζ : ζ o = 1) {p : S.G.CoreArithmeticNs62 S.E} {x : Fin (S.r + 1) → S.E} (hp : p.ConvexMeasureNs74 x) (hx : x o = 1)
    (h_step_hyp_16092 : Z.Specialises S.E p) : ∃ J : AddSubgroup (S.G.CoreArithmeticNs62 K₀ × S.G.CoreArithmeticNs62 S.E),
      (∀ (Q : S.G.CoreArithmeticNs62 K₀) (a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E),
        Q.ConvexMeasureNs74 (fun l => aeval ζ (a l)) → ∀ b, S.ω.Λ b = ∅ → eval x (a b) ≠ 0 →
          ∃ q : S.G.CoreArithmeticNs62 S.E, q.ConvexMeasureNs74 (fun l => eval x (a l)) ∧ (Q, q) ∈ J) ∧
      (∀ Q q, (Q, q) ∈ J → ∃ a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E,
        Q.ConvexMeasureNs74 (fun l => aeval ζ (a l)) ∧ q.ConvexMeasureNs74 fun l => eval x (a l)) ∧
      ∀ Q q, (Q, q) ∈ J → Q.Specialises S.E q := by
  classical
  set ψ := (aeval ζ : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] K₀).rangeRestrict
  have hψ : Function.Surjective ψ := AlgHom.rangeRestrict_surjective _
  have h_step_hyp_34334 : ∀ F, ((ψ F : K₀)) = aeval ζ F := fun F => rfl
  have det_exists_lem_30 : ∀ F ∈ RingHom.ker ψ, (aeval x : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] S.E) F = 0 := by
    intro F hF
    rw [RingHom.mem_ker] at hF
    have h0 : aeval ζ F = 0 := by rw [← h_step_hyp_34334, hF]; rfl
    rw [← artin_galois_eq_of_mvpoly_poly_lem_176]
    exact artin_galois_eq_zero_of_mvpoly_poly_lem_94 S IsConvexMeasureExistsPred82 hp hζ hx h_step_hyp_16092 h0
  let φ := (Ideal.Quotient.liftₐ (RingHom.ker ψ) (aeval x) det_exists_lem_30).comp
    (Ideal.quotientKerAlgEquivOfSurjective hψ).symm.toAlgHom
  have hφ : ∀ F, φ (ψ F) = eval x F := by
    intro F
    have he : (Ideal.quotientKerAlgEquivOfSurjective hψ).symm (ψ F) = Ideal.Quotient.mk _ F := by
      rw [AlgEquiv.symm_apply_eq]; rfl
    change Ideal.Quotient.liftₐ (RingHom.ker ψ) (aeval x) det_exists_lem_30
      ((Ideal.quotientKerAlgEquivOfSurjective hψ).symm (ψ F)) = eval x F
    rw [he, Ideal.Quotient.liftₐ_apply]
    rfl
  obtain ⟨J, matrix_eq_zero_lem_168, -⟩ := S.convex_measure_eq_of_measurable_lem_46 (K := K₀) (L := S.E) (Subalgebra.val _) Subtype.val_injective φ
  have hb : ∀ Q q, (Q, q) ∈ J → ∃ a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E,
      Q.ConvexMeasureNs74 (fun l => aeval ζ (a l)) ∧ q.ConvexMeasureNs74 fun l => eval x (a l) := by
    intro Q q hQq
    obtain ⟨z, hQz, hqz⟩ := (matrix_eq_zero_lem_168 Q q).1 hQq
    choose a ha using fun l => hψ (z l)
    refine ⟨a, ?_, ?_⟩
    · convert hQz using 2 with l
      rw [← ha l]; rfl
    · convert hqz using 2 with l
      rw [← ha l, hφ]
  refine ⟨J, ?_, hb, ?_⟩
  · intro Q a hQ b polynomial_rings_eq_lem_496 coeff_ne_zero_of_val_lem
    have heq : ∀ i, aeval (fun l => eval x (a l)) (S.ρ i) = 0 := by
      intro i
      have h0 := PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.mvpoly_poly_iff_lem_6 S.homogeneous hQ i
      rw [artin_galois_eq_of_mvpoly_poly_lem_408] at h0
      have h1 := artin_galois_eq_zero_of_mvpoly_poly_lem_94 S IsConvexMeasureExistsPred82 hp hζ hx h_step_hyp_16092 h0
      rw [artin_galois_eq_of_mvpoly_poly_lem_176, ← artin_galois_eq_of_mvpoly_poly_lem_408] at h1
      exact h1
    obtain ⟨q, hq⟩ : ∃ q : S.G.CoreArithmeticNs62 S.E, q.ConvexMeasureNs74 fun l => eval x (a l) :=
      PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_prop_lem_754 S.homogeneous heq ⟨b, polynomial_rings_eq_lem_496, coeff_ne_zero_of_val_lem⟩
    refine ⟨q, hq, (matrix_eq_zero_lem_168 Q q).2 ⟨fun l => ψ (a l), ?_, ?_⟩⟩
    · exact hQ
    · convert hq using 2 with l
      exact hφ (a l)
  · intro Q q hQq
    unfold PolynomialRingsNs1216.CoreArithmeticNs62.Specialises
    intro F e hF h0
    obtain ⟨a, hQ, hq⟩ := hb Q q hQq
    rw [tensor_liouville_iff_of_mvpoly_poly_lem_6 hQ hF] at h0
    rw [tensor_liouville_iff_of_mvpoly_poly_lem_6 hq hF]
    have h1 : aeval ζ (bind₁ a F) = 0 := by rw [aeval_bind₁]; exact h0
    have h2 := artin_galois_eq_zero_of_mvpoly_poly_lem_94 S IsConvexMeasureExistsPred82 hp hζ hx h_step_hyp_16092 h1
    rw [artin_galois_eq_of_mvpoly_poly_lem_176, aeval_bind₁] at h2
    exact h2

theorem polynomial_rings_eq_zero_lem_498 {q : S.G.CoreArithmeticNs62 S.E} (h : (0 : S.G.CoreArithmeticNs62 K₀).Specialises S.E q) : q = 0 := by
  classical
  set e0 := (0 : S.G.CoreArithmeticNs62 S.E).1.rep
  have h0 : (0 : S.G.CoreArithmeticNs62 K₀).ConvexMeasureNs74 fun l => algebraMap S.E K₀ (e0 l) := by
    have h1 := S.G.polynomial_rings_eq_lem_3870 S.homogeneous (IsScalarTower.toAlgHom S.k S.E K₀)
      (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 (0 : S.G.CoreArithmeticNs62 S.E))
    rw [map_zero] at h1
    exact h1
  obtain ⟨m, hm⟩ : ∃ m, e0 m ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact (0 : S.G.CoreArithmeticNs62 S.E).1.rep_nonzero (funext hcon)
  have hrel : ∀ l, e0 m * q.1.rep l = e0 l * q.1.rep m := by
    intro l
    have hF : (C (e0 m) * X l - C (e0 l) * X m : MvPolynomial (Fin (S.r + 1)) S.E).IsHomogeneous 1 :=
      (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _)
    have h1 : aeval (0 : S.G.CoreArithmeticNs62 K₀).1.rep (C (e0 m) * X l - C (e0 l) * X m) = 0 := by
      rw [tensor_liouville_iff_of_mvpoly_poly_lem_6 h0 hF]
      simp only [map_sub, map_mul, aeval_C, aeval_X]
      ring
    have h2 := h _ 1 hF h1
    simp only [map_sub, map_mul, aeval_C, aeval_X, Algebra.algebraMap_self, RingHom.id_apply] at h2
    exact sub_eq_zero.1 h2
  set c := q.1.rep m / e0 m
  have hq : q.1.rep = c • e0 := funext fun l => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hm]
    linear_combination hrel l
  have hc : c ≠ 0 := fun hc0 => q.1.rep_nonzero (by rw [hq, hc0, zero_smul])
  have hq' : q.ConvexMeasureNs74 (c • e0) := by rw [← hq]; exact PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 q
  exact PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.ext hq' ((PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 (0 : S.G.CoreArithmeticNs62 S.E)).smul hc)

theorem mvpoly_poly_exists_lem_130 {ζ : Fin (S.r + 1) → K₀} {o : Fin (S.r + 1)}
    (hgen : IntermediateField.adjoin S.E (Set.range ζ) = ⊤) (hζ : ζ o = 1) (Ψ : S.G.CoreArithmeticNs62 K₀) :
    ∃ (d : ℕ) (a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E), (∀ l, (a l).IsHomogeneous d) ∧
      Ψ.ConvexMeasureNs74 fun l => aeval ζ (a l) := by
  classical
  have key : ∀ y : K₀, ∃ p s : MvPolynomial (Fin (S.r + 1)) S.E,
      aeval ζ s ≠ 0 ∧ y * aeval ζ s = aeval ζ p := by
    intro y
    have hy : y ∈ IntermediateField.adjoin S.E (Set.range ζ) := by rw [hgen]; exact IntermediateField.mem_top
    obtain ⟨u, hu, v, core_arithmetic_eq_lem_15176, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hy
    rw [Algebra.adjoin_range_eq_range_aeval] at hu core_arithmetic_eq_lem_15176
    obtain ⟨p, rfl⟩ := hu
    obtain ⟨s, rfl⟩ := core_arithmetic_eq_lem_15176
    by_cases hs : aeval ζ s = 0
    · exact ⟨0, 1, by simp, by simp [hs]⟩
    · exact ⟨p, s, hs, div_mul_cancel₀ _ hs⟩
  choose p s hs hps using fun l => key (Ψ.1.rep l)
  let c : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E := fun l => p l * ∏ m ∈ Finset.univ.erase l, s m
  have hu : ∏ m, aeval ζ (s m) ≠ 0 := Finset.prod_ne_zero_iff.2 fun m _ => hs m
  have hc : Ψ.ConvexMeasureNs74 fun l => aeval ζ (c l) := by
    have h1 := (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 Ψ).smul hu
    convert h1 using 1
    funext l
    simp only [c, map_mul, map_prod, Pi.smul_apply, smul_eq_mul, ← hps l, mul_assoc]
    rw [← Finset.mul_prod_erase Finset.univ (fun m => aeval ζ (s m)) (Finset.mem_univ l)]
    ring
  set N := Finset.univ.sup fun l => (c l).totalDegree
  have hN : ∀ l, (c l).totalDegree ≤ N := fun l =>
    Finset.le_sup (f := fun l => (c l).totalDegree) (Finset.mem_univ l)
  choose a ha hae using fun l => mvpoly_poly_eq_lem_2184 (c l) o N (hN l)
  refine ⟨N, a, ha, ?_⟩
  convert hc using 2 with l
  exact hae l K₀ ζ hζ

theorem artin_galois_exists_of_mvpoly_poly_lem_38 {Z : S.G.CoreArithmeticNs62 K₀} {ζ : Fin (S.r + 1) → K₀} {o : Fin (S.r + 1)} (IsConvexMeasureExistsPred82 : Z.ConvexMeasureNs74 ζ)
    (hζ : ζ o = 1) {F : MvPolynomial (Fin (S.r + 1)) S.E} {d : ℕ} (hF : F.IsHomogeneous d) (h : aeval ζ F ≠ 0) :
    ∃ p ∈ S.abelianHeightsDef_224 Z, ∃ x, p.ConvexMeasureNs74 x ∧ x o = 1 ∧ eval x F ≠ 0 := by
  classical
  by_contra hcon
  push_neg at hcon
  have polynomial_rings_eq_lem_148 : S.IsMvpolyPolyEqZeroPred46 (S.abelianHeightsDef_224 Z) Z := (S.matrix_linear_iff_lem_322 Z Z).2 (by intro q e hq h0; exact h0)
  have h_eq_hyp_9686 : (X o * F).IsHomogeneous (1 + d) := (isHomogeneous_X _ o).mul hF
  have h_mem_hyp_1406 : ∀ p ∈ S.abelianHeightsDef_224 Z, aeval p.1.rep (X o * F) = 0 := by
    intro p hp
    by_cases hpo : p.1.rep o = 0
    · simp [hpo]
    · have hx : p.ConvexMeasureNs74 ((p.1.rep o)⁻¹ • p.1.rep) := (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 p).smul (inv_ne_zero hpo)
      have h1 := hcon p hp _ hx (by simp [hpo])
      rw [tensor_liouville_iff_of_mvpoly_poly_lem_6 hx h_eq_hyp_9686, map_mul, ← artin_galois_eq_of_mvpoly_poly_lem_176 S _ F, h1, mul_zero]
  have h1 := polynomial_rings_eq_lem_148 (X o * F) _ h_eq_hyp_9686 h_mem_hyp_1406
  rw [tensor_liouville_iff_of_mvpoly_poly_lem_6 IsConvexMeasureExistsPred82 h_eq_hyp_9686, map_mul, aeval_X, hζ, one_mul] at h1
  exact h h1

theorem mvpoly_poly_eq_lem_332 {Z : S.G.CoreArithmeticNs62 K₀} {ζ : Fin (S.r + 1) → K₀} {o : Fin (S.r + 1)} (IsConvexMeasureExistsPred82 : Z.ConvexMeasureNs74 ζ)
    (hζ : ζ o = 1) {p : S.G.CoreArithmeticNs62 S.E} {x : Fin (S.r + 1) → S.E} (hp : p.ConvexMeasureNs74 x) (hx : x o = 1)
    (h_step_hyp_16092 : Z.Specialises S.E p) (c : S.G.CoreArithmeticNs62 S.E) : ∃ w : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E,
      (Z + S.const K₀ c).ConvexMeasureNs74 (fun l => aeval ζ (w l)) ∧ (p + c).ConvexMeasureNs74 fun l => eval x (w l) := by
  classical
  set y := (-c : S.G.CoreArithmeticNs62 S.E).1.rep
  have hy : (-c : S.G.CoreArithmeticNs62 S.E).ConvexMeasureNs74 y := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 _
  obtain ⟨j, l₀, hjl⟩ := S.G.complete S.E p (-c) x y hp hy
  let w : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E := fun l =>
    bind₁ (Sum.elim X fun m => C (y m)) (map (algebraMap S.k S.E) (S.G.law j l))
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ {A : Type} [Field A] [Algebra S.k A] [Algebra S.E A] [IsScalarTower S.k S.E A]
      (z : Fin (S.r + 1) → A) (l : Fin (S.r + 1)),
      aeval z (w l) = aeval (Sum.elim z fun m => algebraMap S.E A (y m)) (S.G.law j l) := by
    intro A _ _ _ _ z l
    have h_eq_hyp_9734 : (fun t => aeval z (Sum.elim X (fun m => C (y m)) t)) = Sum.elim z fun m => algebraMap S.E A (y m) := by
      funext t
      cases t <;> simp
    simp only [w, aeval_bind₁, aeval_map_algebraMap, h_eq_hyp_9734]
  have h_step_hyp_27818 : ∀ l, eval x (w l) = aeval (Sum.elim x y) (S.G.law j l) := by
    intro l
    (rw [artin_galois_eq_of_mvpoly_poly_lem_176, matrix_linear_eq_of_mvpoly_poly_lem_12]) <;> rfl
  have hc' : (S.const K₀ (-c)).ConvexMeasureNs74 fun m => algebraMap S.E K₀ (y m) :=
    S.G.polynomial_rings_eq_lem_3870 S.homogeneous (IsScalarTower.toAlgHom S.k S.E K₀) hy
  have coeff_ne_zero_of_val_lem : aeval (Sum.elim ζ fun m => algebraMap S.E K₀ (y m)) (S.G.law j l₀) ≠ 0 := by
    intro h0
    rw [← matrix_linear_eq_of_mvpoly_poly_lem_12] at h0
    exact hjl (by rw [← h_step_hyp_27818]; exact artin_galois_eq_zero_of_mvpoly_poly_lem_94 S IsConvexMeasureExistsPred82 hp hζ hx h_step_hyp_16092 h0)
  refine ⟨w, ?_, ?_⟩
  · have h1 : (Z - S.const K₀ (-c)).ConvexMeasureNs74 fun l =>
        aeval (Sum.elim ζ fun m => algebraMap S.E K₀ (y m)) (S.G.law j l) :=
      S.G.sound K₀ Z (S.const K₀ (-c)) _ _ IsConvexMeasureExistsPred82 hc' j l₀ coeff_ne_zero_of_val_lem
    rw [map_neg, sub_neg_eq_add] at h1
    convert h1 using 2 with l
    exact matrix_linear_eq_of_mvpoly_poly_lem_12 ζ l
  · have h1 : (p - -c).ConvexMeasureNs74 fun l => aeval (Sum.elim x y) (S.G.law j l) := S.G.sound S.E p (-c) x y hp hy j l₀ hjl
    rw [sub_neg_eq_add] at h1
    convert h1 using 2 with l
    exact h_step_hyp_27818 l

theorem artin_galois_eq_of_mvpoly_poly_lem_320 {Z Ψ : S.G.CoreArithmeticNs62 K₀} {ζ : Fin (S.r + 1) → K₀} (IsConvexMeasureExistsPred82 : Z.ConvexMeasureNs74 ζ) (f : K₀ →ₐ[S.E] K₀)
    {w : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E}
    (hw : (S.G.map S.homogeneous (f.restrictScalars S.k) Z).ConvexMeasureNs74 fun l => aeval ζ (w l))
    {a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E} {d : ℕ} (ha : ∀ l, (a l).IsHomogeneous d)
    (hΨ : Ψ.ConvexMeasureNs74 fun l => aeval ζ (a l)) :
    (S.G.map S.homogeneous (f.restrictScalars S.k) Ψ).ConvexMeasureNs74 fun l => aeval ζ (bind₁ w (a l)) := by
  have h1 : (S.G.map S.homogeneous (f.restrictScalars S.k) Z).ConvexMeasureNs74 fun l => f (ζ l) :=
    S.G.polynomial_rings_eq_lem_3870 S.homogeneous (f.restrictScalars S.k) IsConvexMeasureExistsPred82
  obtain ⟨u, hu, hfu⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.artin_galois_ne_zero_lem_280 hw h1
  have h2 : (S.G.map S.homogeneous (f.restrictScalars S.k) Ψ).ConvexMeasureNs74 fun l => f (aeval ζ (a l)) :=
    S.G.polynomial_rings_eq_lem_3870 S.homogeneous (f.restrictScalars S.k) hΨ
  have h3 : ∀ l, f (aeval ζ (a l)) = u ^ d * aeval ζ (bind₁ w (a l)) := by
    intro l
    rw [← artin_galois_eq_of_mvpoly_poly_lem_32 f ζ (a l), hfu, polynomial_rings_eq_of_mvpoly_poly_lem_662 (ha l), aeval_bind₁]
  have h4 := h2.smul (inv_ne_zero (pow_ne_zero d hu))
  convert h4 using 1
  funext l
  rw [Pi.smul_apply, smul_eq_mul, h3, inv_mul_cancel_left₀ (pow_ne_zero d hu)]

end Corollaries.LogCotangent.ArtinGaloisNs266
