import Proofs.CoreArithmetic.NCoreArithmeticEq
import Proofs.MatrixLinear.OptimalSubvarietiesLogCardSum
import Proofs.MatrixLinear.OptimalSubvarietiesMatrixLinearLe

set_option autoImplicit false
noncomputable section
namespace MixedShimura.N
open Matrix Complex Filter Topology Metric MvPolynomial PureShimura PureShimura.N PureShimura.N.CoreArithmeticNs322 CoreArithmeticNs3622
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 artinGaloisDef_1040 ConvexMeasureNs1122 IsMvpolyPolyMatrixExistsPred142 combinatoricsGraphDef_32)
open MatrixLinearNs2372.Count2 (polynomial_rings_eq_lem_5644)
open MatrixLinearNs2372.Count2.PolynomialRingsNs410 (matrixDef_724)
open PureShimura.N.PolynomialRingsNs328 (polynomialRingsDef_854)
open PureShimura.N.CoreArithmeticNs2508 (complexAnalyticDef_2 polynomial_rings_prop_lem_12)
open OptimalSubvarieties.N (matrix_linear_eq_lem_14106)
variable {g r : ℕ} {B : CoreArithmeticNs3622 g} {α β : Type}

abbrev MatrixLinearNs1568 (B : CoreArithmeticNs3622 g) (r : ℕ) := ((artinGaloisDef_1040 (g + r) × artinGaloisDef_1040 (g + r)) × artinGaloisDef_1040 (g + r) × artinGaloisDef_1040 (g + r)) ⊕ Fin B.E.n × Fin B.E.n
def polynomial_rings_eq_lem_7108 {R : Type} (d : MatrixLinearNs1568 B r → R) : CoreArithmeticNs1920 B.E.n R := of fun i j => d (.inr (i, j))
def PolynomialRingsNs2058 (μ : ℕ × ℕ) (d : MatrixLinearNs1568 B r → ℂ) (T : ArtinGaloisNs1088 (g + r)) : Prop :=
  OptimalSubvarieties.finrankSubmoduleDef_2 (matrix_linear_eq_lem_14106 fun e => d (.inl e)) T ≤ μ.1 ∧ OptimalSubvarieties.finrankSubmoduleDef_8 (matrix_linear_eq_lem_14106 fun e => d (.inl e)) T ≤ μ.2
def PolynomialRingsNs756 (μ : ℕ × ℕ) (d : MatrixLinearNs1568 B r → ℂ) (x : B.P r) : Prop := PolynomialRingsNs2058 μ d x.1 ∧ B.E.WittSubspacePointsNs4 (polynomial_rings_eq_lem_7108 d) (B.IsMatrixLinearLePred x)
def polynomial_rings_eq_lem_7224 (l : B.L r) (x : B.P r) : ℕ × ℕ := (OptimalSubvarieties.finrankSubmoduleDef_2 (OptimalSubvarieties.core_arithmetic_le_lem l.1) x.1, OptimalSubvarieties.finrankSubmoduleDef_8 (OptimalSubvarieties.core_arithmetic_le_lem l.1) x.1)
structure ArtinGaloisNs2300 (l : B.L r) (Y : ℝ) (v : MatrixLinearNs1568 B r → ℤ) : Prop where
  IsMvpolyPolyCardExistsPred10 : ∀ e, |(v e : ℝ)| ≤ Y
  sp : (matrix_linear_eq_lem_14106 fun e => (v (.inl e) : ℂ)) = OptimalSubvarieties.core_arithmetic_le_lem l.1
  du : ∃ L : artinGaloisDef_1040 (g + r) × artinGaloisDef_1040 (g + r) → AbelianHeightsNs14 (g + r) ℤ, (∀ k i j, |(L k i j : ℝ)| ≤ Y) ∧
    ∀ W, W ∈ OptimalSubvarieties.core_arithmetic_le_lem l.1 ↔ ∀ k, (OptimalSubvarieties.toC (combinatoricsGraphDef_32 (L k)) * W).trace = 0
  pj : ∃ N, B.E.MatrixLinearNs80 l.2 N (polynomial_rings_eq_lem_7108 v)
theorem mvpoly_poly_eq_of_lin_indep_lem_2 (a : CoreArithmeticStruct268) (b : CoreArithmeticStruct38) {l : B.L r} {Y v} (h : ArtinGaloisNs2300 l Y v) {p x : B.P r} (hp : ConvexMeasureNs1540 l p) (hx : x ∈ B.X r) :
    PolynomialRingsNs756 (polynomial_rings_eq_lem_7224 l p) (fun e => v e) x ↔ ConvexMeasureNs1540 l x := by
  obtain ⟨N, pj⟩ := h.pj
  refine and_congr (by rw [PolynomialRingsNs2058, h.sp]; exact (((a.l.val_fld_678 g r).1 _ _ hp.1).1 _ hx.1).symm)
    (((b.core_arithmetic_le_lem_6338 _ _ _ (ArtinGaloisNs2422.matrix_linear_exists_lem_634 hp.2)).2.2.2.2.2.2.2.2 N _ pj _ (matrix_linear_mem_lem_328 hx)).trans ⟨fun u => ?_, ArtinGaloisNs2422.matrix_linear_exists_lem_634⟩)
  exact ((b.val_fld_5530 _ _ _).1 hp.2).1 _ (ArtinGaloisNs2422.artin_galois_iff_lem_678 b.core_arithmetic_le_lem_6338 b.val_fld_3436 hp.2 u)

abbrev ArtinGaloisNs1316 (α β : Type) (δ : ℕ) := {f : β → MvPolynomial α ℂ // ∀ k, ∃ e ≤ δ, (f k).IsHomogeneous e}
variable (Θ : B.P r → α → ℂ) {δ : ℕ}
def PolynomialRingsNs2228 (c : ℝ) (f : ArtinGaloisNs1316 α β δ) (Y : ℝ) (p : B.P r) (l : B.L r) : Prop :=
  (∀ k, eval (Θ p) (f.1 k) = 0) ∧ OptimalSubvarieties.IsSubmoduleMatrixAbsLePred c p.1 ∧ ConvexMeasureNs1540 l p ∧ ∃ v, ArtinGaloisNs2300 l Y v
def TensorRestricts (f : ArtinGaloisNs1316 α β δ) (p : B.P r) (l : B.L r) : Prop := ∃ (Y : ℝ) (v : MatrixLinearNs1568 B r → ℤ) (p' : B.P r) (x : ℂ → B.P r) (d : ℂ → MatrixLinearNs1568 B r → ℂ),
  ArtinGaloisNs2300 l Y v ∧ ConvexMeasureNs1540 l p' ∧ ArtinGaloisNs2220 x ∧ x 0 = p ∧ MatrixLinearNs2372.ComplexAnalyticNs154 d ∧ (d 0 = fun e => (v e : ℂ)) ∧ IsMvpolyPolyMatrixExistsPred142 1 d ∧
    ∀ t ∈ ball (0 : ℂ) 1, (∀ k, eval (Θ (x t)) (f.1 k) = 0) ∧ PolynomialRingsNs756 (polynomial_rings_eq_lem_7224 l p') (d t) (x t)
variable {Θ}
theorem polynomial_rings_iff_lem_532 (f : ArtinGaloisNs1316 α β δ) {x y : α → ℂ} (h : ConvexMeasureNs1122 x y) : (∀ k, eval x (f.1 k) = 0) ↔ ∀ k, eval y (f.1 k) = 0 := by
  obtain ⟨s, s0, rfl⟩ := h
  refine forall_congr' fun k => ?_
  obtain ⟨e, -, u⟩ := f.2 k
  rw [PolynomialRingsNs328.hom u, mul_eq_zero, or_iff_right (pow_ne_zero _ s0)]
theorem matrix_eq_lem_866 {D : PolynomialRingsNs280} {u v G G' : CoreArithmeticNs1920 D.n ℂ} (a : MatrixLinearNs34 D G) (a' : MatrixLinearNs34 D G') (e : G' = u * G) (c : u * v = v * u) :
    complexAnalyticDef_2 G' * v * G' = complexAnalyticDef_2 G * v * G := by
  refine det_ne_zero_lem_136 a'.1.ne_zero ?_
  rw [← mul_assoc, ← mul_assoc, polynomial_rings_prop_lem_12 a', one_mul, e, mul_assoc u, ← mul_assoc G, ← mul_assoc G, polynomial_rings_prop_lem_12 a, one_mul, ← mul_assoc,
    ← mul_assoc, c]
theorem matrix_exists_lem_222 {D : PolynomialRingsNs280} {x : IsPolynomialRingsEqPred490 D.n ℂ} (h : IsPolynomialRingsMemPred8 x) (i j : Fin D.n) : ad D.L ℂ x i j ∈ (⊥ : Subring ℂ) := by
  simp only [PureShimura.ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul]
  exact sum_mem fun k _ => mul_mem (h k) (intCast_mem _ _)

theorem forms {K : ℕ} {κ : Type} {Λ : (Fin K → ℂ) →ₗ[ℂ] ArtinGaloisNs1088 (g + r)} {Z : (Fin K → ℂ) →ₗ[ℂ] IsPolynomialRingsEqPred490 B.E.n ℂ} {A : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ}
    (z : (∀ ζ, IsPolynomialRingsMemPred8 ζ → ∀ a b, Λ ζ a b ∈ (⊥ : Subring ℂ)) ∧ IsMvpolyPolyNeZeroPred28 Z ∧ IsMvpolyPolyNeZeroPred28 A) {c : ℝ} (hc : 0 ≤ c) : ∃ c' : ℝ, 1 ≤ c' ∧
    ∀ (l : B.L r) Y v, 1 ≤ Y → ArtinGaloisNs2300 l Y v → ∃ A' : (Fin K → ℂ) →ₗ[ℂ] ((artinGaloisDef_1040 (g + r) × artinGaloisDef_1040 (g + r)) ⊕ OptimalSubvarieties.EuclideanPlaneR2 B.E.n) ⊕ κ → ℂ, IsMvpolyPolyNeZeroPred28 A' ∧
      (∀ s, A' s = 0 → matrixDef_724 (Λ s) ∈ OptimalSubvarieties.core_arithmetic_le_lem l.1 ∧ Commute (polynomial_rings_eq_lem_7108 fun e => (v e : ℂ)) (ad B.E.L ℂ (Z s)) ∧ A s = 0) ∧
      ∀ ζ, ∀ W ∈ OptimalSubvarieties.core_arithmetic_le_lem l.1, ∀ w, (∀ i j, ‖matrixDef_724 (Λ ζ) i j - W i j‖ ≤ c) → Commute (polynomial_rings_eq_lem_7108 fun e => (v e : ℂ)) (ad B.E.L ℂ w) →
        ‖Z ζ + w‖ ≤ c → (∀ k, ‖A ζ k‖ ≤ c) → ∀ k, ‖A' ζ k‖ ≤ c' * Y := by
  obtain ⟨b, matrix_linear_eq_lem_4104, hb⟩ := PolynomialRingsNs328.IsCoreArithmeticLtPred24 (D := B.E)
  obtain ⟨m, m0, hm⟩ : ∃ m : ℝ, 0 ≤ m ∧ m = (g + r : ℕ) + (g + r : ℕ) := ⟨_, by positivity, rfl⟩
  have p1 : 0 ≤ m * m * c := by positivity
  have p2 : 0 ≤ b * c := by positivity
  refine ⟨m * m * c + b * c + c + 1, by linarith, fun l Y v y h => ?_⟩
  obtain ⟨L, l1, sqrtNormIntegralDef⟩ := h.du
  have PolynomialRingsNs1990 : ‖(fun i j => (v (.inr (i, j)) : ℂ) : CoreArithmeticNs2252 B.E.n)‖ ≤ Y := (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i =>
    (pi_norm_le_iff_of_nonneg (by linarith)).2 fun j => (Complex.norm_intCast _).trans_le (h.IsMvpolyPolyCardExistsPred10 _)
  replace hb : ∀ w i j, ‖(ad B.E.L ℂ w * (polynomial_rings_eq_lem_7108 fun e => (v e : ℂ)) - (polynomial_rings_eq_lem_7108 fun e => (v e : ℂ)) * ad B.E.L ℂ w) i j‖ ≤ _ := fun w => hb w _
  have MatrixLinearNs1474 : ∀ i j, (polynomial_rings_eq_lem_7108 fun e => (v e : ℂ)) i j ∈ (⊥ : Subring ℂ) := fun _ _ => intCast_mem _ _
  generalize (polynomial_rings_eq_lem_7108 fun e => (v e : ℂ)) = V at *
  refine ⟨sum_mem_of_mvpoly_poly_lem_16 (sum_mem_of_mvpoly_poly_lem_16 (LinearMap.pi fun k => traceLinearMap _ ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ (OptimalSubvarieties.toC (combinatoricsGraphDef_32 (L k))) ∘ₗ matrixDef_724 ∘ₗ Λ)
    (IsSumLtPred24 ∘ₗ (LinearMap.mulRight ℂ V - LinearMap.mulLeft ℂ V) ∘ₗ ArtinGaloisNs2422.matrixDef_478 B.E.L ℂ ∘ₗ Z)) A, fun ζ u => ?_, fun s u =>
      ⟨(sqrtNormIntegralDef _).2 fun k => congrFun u (.inl (.inl k)), (sub_eq_zero.1 (Matrix.ext fun i j => congrFun u (.inl (.inr (i, j))))).symm,
        funext fun k => congrFun u (.inr k)⟩, fun ζ W abelianHeightsDef_260 w complexAnalyticDef_38 complexAnalyticDef_128 complexAnalyticDef_66 h_le_hyp_11112 => ?_⟩
  · rintro ((k | ⟨i, j⟩) | k)
    · exact (OptimalSubvarieties.N.matrix_linear_eq_of_sum_lem_66 (L k) (Λ ζ)).subst (motive := (· ∈ (⊥ : Subring ℂ)))
        (sum_mem fun e _ => mul_mem (intCast_mem _ _) (z.1 ζ u _ _))
    · exact sub_mem (sum_mem (t := Finset.univ) fun e _ => mul_mem (matrix_exists_lem_222 (z.2.1 ζ u) i e) (MatrixLinearNs1474 e j))
        (sum_mem (t := Finset.univ) fun e _ => mul_mem (MatrixLinearNs1474 i e) (matrix_exists_lem_222 (z.2.1 ζ u) e j))
    · exact z.2.2 ζ u k
  · rintro ((k | ⟨i, j⟩) | k)
    · have := OptimalSubvarieties.N.artin_galois_le_lem_1308 (Y := matrixDef_724 (Λ ζ) - W) (l1 k) complexAnalyticDef_38
      rw [Matrix.mul_sub, trace_sub, (sqrtNormIntegralDef W).1 abelianHeightsDef_260 k, sub_zero, ← hm] at this
      exact this.trans (by nlinarith)
    · have := (hb (Z ζ + w) i j).trans (mul_le_mul (mul_le_mul_of_nonneg_left complexAnalyticDef_66 matrix_linear_eq_lem_4104) PolynomialRingsNs1990 (norm_nonneg _) p2)
      rw [ArtinGaloisNs2422.matrix_linear_eq_lem_7480, add_mul, mul_add, complexAnalyticDef_128.eq, add_sub_add_right_eq_sub] at this
      exact this.trans (by nlinarith)
    · exact (h_le_hyp_11112 k).trans (by nlinarith)

section
variable {K : ℕ} {κ : Type} {X : (Fin K → ℂ) → B.P r} {Λ z₀ G Z} {A : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ} {ArtinGaloisNs2926 𝔉 c F}
  (h : IsAbsExistsPred250 Θ X Λ z₀ G Z A ArtinGaloisNs2926 𝔉 c F) (μ : ℕ × ℕ)
def CoreArithmeticNs286 (_ : IsAbsExistsPred250 Θ X Λ z₀ G Z A ArtinGaloisNs2926 𝔉 c F) (μ : ℕ × ℕ) (d : MatrixLinearNs1568 B r → ℂ) (ζ : Fin K → ℂ) : Prop :=
  (PolynomialRingsNs2058 μ d (Λ ζ) ∧ B.E.WittSubspacePointsNs4 (complexAnalyticDef_2 (G ζ) * polynomial_rings_eq_lem_7108 d * G ζ) z₀) ∧ ArtinGaloisNs2926 ζ
theorem polynomial_rings_eq_lem_6954 (a : CoreArithmeticStruct268) : ArtinGaloisNs40 (polynomialRingsDef_854 (MatrixLinearNs1568 B r ⊕ Fin K)) fun x => CoreArithmeticNs286 h μ (fun e => x (.inl e)) fun j => x (.inr j) := by
  obtain ⟨L, _, R, hR⟩ := OptimalSubvarieties.N.matrixLinearDef_14 a.k (g + r) μ.1 μ.2 (artinGaloisDef_1040 (g + r) × artinGaloisDef_1040 (g + r))
  have p : MatrixLinearNs2564 (polynomialRingsDef_854 (MatrixLinearNs1568 B r ⊕ Fin K)) fun x j => x (.inr j) := fun j => mvpoly_poly_mem_lem_222 (Sum.inr j)
  obtain ⟨p1, p2⟩ := h.pm _ _ p
  have core_arithmetic_ne_zero_lem_70 : PolynomialRingsRingNs (polynomialRingsDef_854 (MatrixLinearNs1568 B r ⊕ Fin K)) fun x => polynomial_rings_eq_lem_7108 fun e => x (.inl e) := fun i j => mvpoly_poly_mem_lem_222 (Sum.inl (Sum.inr (i, j)))
  have matrix_linear_le_lem_512 : MatrixLinearNs2564 (polynomialRingsDef_854 (MatrixLinearNs1568 B r ⊕ Fin K)) fun x => Sum.elim (fun e => x (.inl (.inl e))) (OptimalSubvarieties.matrix_linear_eq_lem_166 (Λ fun j => x (.inr j))) := by
    rintro (e | e)
    exacts [mvpoly_poly_mem_lem_222 (Sum.inl (Sum.inl e)), polynomial_rings_mem_lem_50 p (IsSumLtPred24 ∘ₗ Λ) e]
  have core_arithmetic_iff_lem_736 : ArtinGaloisNs40 (polynomialRingsDef_854 (MatrixLinearNs1568 B r ⊕ Fin K)) fun x => PolynomialRingsNs2058 μ (fun e => x (.inl e)) (Λ fun j => x (.inr j)) :=
    ⟨L, inferInstance, fun x l => eval (Sum.elim (fun e => x (.inl (.inl e))) (OptimalSubvarieties.matrix_linear_eq_lem_166 (Λ fun j => x (.inr j)))) (R l),
      fun l => mvpoly_poly_abs_mem_lem_16 matrix_linear_le_lem_512 (R l), fun x => (hR _ _).1.symm⟩
  exact (core_arithmetic_iff_lem_736.core_arithmetic_eq_lem_264 (polynomial_rings_eq_lem_5408 (((polynomial_rings_eq_lem_342 p1).mul core_arithmetic_ne_zero_lem_70).mul p1) z₀)).core_arithmetic_eq_lem_264 p2
variable {μ}
theorem submodule_matrix_iff_lem_20 (b : CoreArithmeticStruct38) {ζ d} (t : IsTensorLiouvilleMemPred2 B.E (G ζ) z₀ (B.IsMatrixLinearLePred (X ζ))) : CoreArithmeticNs286 h μ d ζ ↔ PolynomialRingsNs756 μ d (X ζ) ∧ ArtinGaloisNs2926 ζ := by
  rw [CoreArithmeticNs286, PolynomialRingsNs756, h.fst, (((b.aut _).2.2 _ h.mem).2.2.2 _ _ (h.aut ζ) t).2.2, inv_eq_right_inv (polynomial_rings_prop_lem_12 (h.aut ζ))]
theorem tensor_liouville_eq_lem_414 (a : CoreArithmeticStruct268) {l : B.L r} {Y v p} (core_arithmetic_eq_lem_15176 : ArtinGaloisNs2300 l Y v) (hp : ConvexMeasureNs1540 l p) {ζ t} (e1 : matrixDef_724 (Λ t) ∈ OptimalSubvarieties.core_arithmetic_le_lem l.1)
    (e2 : Commute (polynomial_rings_eq_lem_7108 fun e => (v e : ℂ)) (ad B.E.L ℂ (Z t))) (matrix_linear_eq_lem_9940 : A t = 0) (u : CoreArithmeticNs286 h μ (fun e => v e) ζ) :
    CoreArithmeticNs286 h μ (fun e => v e) (ζ + t) := by
  obtain ⟨matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308⟩ := ((a.l.val_fld_678 g r).1 _ _ hp.1).2.1 (Λ ζ) (Λ t) e1
  rw [CoreArithmeticNs286, matrix_eq_lem_866 (h.aut ζ) (h.aut _) (h.add ζ t matrix_linear_eq_lem_9940).1
    (((Commute.one_right _).add_right e2).add_right ((e2.pow_right 2).smul_right _)).eq.symm, PolynomialRingsNs2058, core_arithmetic_eq_lem_15176.sp, map_add, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308, ← core_arithmetic_eq_lem_15176.sp]
  exact ⟨u.1, (h.add ζ t matrix_linear_eq_lem_9940).2 u.2⟩
theorem tensor_liouville_le_lem_2 (b : CoreArithmeticStruct38) {l : B.L r} {Y v p'} (core_arithmetic_eq_lem_15176 : ArtinGaloisNs2300 l Y v) (hp' : ConvexMeasureNs1540 l p') (f : ArtinGaloisNs1316 α β δ) {p} (hp : p ∈ 𝔉)
    (k : MatrixLinearNs2372.Count2.Germ (fun d ζ => (∀ k, eval (F (polynomial_rings_eq_lem_5644 ζ)) (f.1 k) = 0) ∧ CoreArithmeticNs286 h (polynomial_rings_eq_lem_7224 l p') d ζ) v p) : TensorRestricts Θ f (X p) l := by
  obtain ⟨d, ζ, h1, h2, rfl, h4, h5, core_arithmetic_eq_lem_23628, h7⟩ := k
  choose H H0 hH using h7
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := h.abs_ne_zero_of_mvpoly_poly_lem_22 ζ h2 hp
  obtain ⟨ρ, r1, r2⟩ := PolynomialRingsNs328.matrix_linear_prop_lem_2074 (mvpoly_poly_eq_lem_1986.eventually_analyticAt.and (h1.eventually_analyticAt.and (polynomial_rings_eq_lem_4406.and
    (core_arithmetic_eq_lem_23628.and (eventually_all.2 fun e => eventually_all.2 (hH e))))))
  have o := PolynomialRingsNs328.artin_galois_prop_lem_1672 (f := fun s => diff_deriv_eq_lem (X (ζ s))) fun t ht => (r1 t ht).1
  refine ⟨Y, v, p', fun t => X (ζ (ρ * t)), fun t => d (ρ * t), core_arithmetic_eq_lem_15176, hp', ⟨⟨fun i => o (.inl i), fun t ht => (r1 t ht).2.2.1.1.1⟩,
      fun i => o (.inr i), fun t ht => (r1 t ht).2.2.1.1.2, by_contra fun n => h5 (r2 (fun s => ζ s = ζ 0) fun t ht =>
        (r1 t ht).2.2.1.2.2.2 (r1 t ht).2.2.2.1.2.2 (by_contra fun m => n ⟨t, ht, by simpa only [mul_zero] using m⟩))⟩,
    by simp only [mul_zero], PolynomialRingsNs328.artin_galois_prop_lem_1672 (f := d) fun t ht => (r1 t ht).2.1, by simp only [mul_zero, h4],
    fun j => ⟨H (j 0) (j 1), H0 _ _, fun t ht => ?_⟩, fun t ht => ⟨(polynomial_rings_iff_lem_532 f (r1 t ht).2.2.1.2.2.1).1 (r1 t ht).2.2.2.1.1,
      ((submodule_matrix_iff_lem_20 h b (r1 t ht).2.2.1.2.1).1 (r1 t ht).2.2.2.1.2).1⟩⟩
  refine (congrArg (eval · _) (funext fun i => ?_)).trans ((r1 t ht).2.2.2.2 (j 0) (j 1))
  fin_cases i <;> rfl
end

theorem card_le_of_mvpoly_poly_lem_20 (a : CoreArithmeticStruct268) (b : CoreArithmeticStruct38) [Fintype α] [Fintype β] {𝔊} (h : CoreArithmeticNs684 Θ 𝔊) {c₁ ε : ℝ} (hc : 0 < c₁) (hε : 0 < ε) (μ : ℕ × ℕ) :
    MatrixLinearNs2450 ε (PolynomialRingsNs2228 (β := β) (δ := δ) Θ c₁) (TensorRestricts Θ) {q | q.1 ∈ 𝔊 ∧ polynomial_rings_eq_lem_7224 q.2 q.1 = μ} := by
  classical
  obtain ⟨K, κ, _, X, Λ, z₀, G, Z, A, ArtinGaloisNs2926, 𝔉, c, F, h, s⟩ := h
  obtain ⟨C₁, norm_sum_eq_lem_28⟩ := (a.l.val_fld_678 g r).2 c₁ hc
  obtain ⟨C, hC⟩ := mvpoly_poly_prop_lem_134 a.G.val_fld_2540 δ (((artinGaloisDef_1040 (g + r) × artinGaloisDef_1040 (g + r)) ⊕ OptimalSubvarieties.EuclideanPlaneR2 B.E.n) ⊕ κ) β (fun ζ m => (h.box ζ m).1) h.matrix_linear_eq_lem_6810
    (polynomial_rings_eq_lem_6954 h μ a) hε
  obtain ⟨x₁, x1⟩ := Finite.exists_le fun e : Fin K × artinGaloisDef_1040 (g + r) × artinGaloisDef_1040 (g + r) => ‖matrixDef_724 (Λ (Pi.single e.1 1)) e.2.1 e.2.2 - 0‖
  obtain ⟨x₂, core_arithmetic_le_lem_5742⟩ := Finite.exists_le fun j : Fin K => ‖Z (Pi.single j 1) + 0‖
  obtain ⟨x₃, core_arithmetic_le_lem_5916⟩ := Finite.exists_le fun e : Fin K × κ => ‖A (Pi.single e.1 1) e.2‖
  obtain ⟨c₂, c0⟩ := Finite.exists_le ![0, c, C₁, x₁, x₂, x₃]
  obtain ⟨c', combinatoricsGraphDef_634, polynomial_rings_eq_lem_4466⟩ := forms h.int (c0 0)
  refine ⟨C * c' ^ ε, fun f Y S l y hS hcard => ?_⟩
  obtain ⟨S', hS', rfl⟩ := (Finset.subset_set_image_iff (s := 𝔉) (f := X)).1 fun p hp => s (hS p hp).1.1
  replace hS := fun ζ (m : ζ ∈ S') => hS _ (Finset.mem_image_of_mem _ m)
  have rk : ∀ ζ ∈ S', polynomial_rings_eq_lem_7224 (l (X ζ)) (X ζ) = μ := fun ζ m => (hS ζ m).1.2
  choose! v core_arithmetic_eq_lem_15176 using fun ζ m => (hS ζ m).2.2.2.2
  have y' : Y ≤ c' * Y := le_mul_of_one_le_left (by linarith) combinatoricsGraphDef_634
  have core_arithmetic_eq_lem_4396 := fun ζ (m : ζ ∈ S') => (h.abs_ne_zero_of_mvpoly_poly_lem_22 (fun _ => ζ) analyticAt_const (hS' m)).2.self_of_nhds
  have ad : ∀ p' ∈ S', ∀ p ∈ S', PolynomialRingsNs756 μ (fun e => v p' e) (X p) ↔ ConvexMeasureNs1540 (l (X p')) (X p) := fun p' m' p m => by
    rw [← rk p' m']
    exact mvpoly_poly_eq_of_lin_indep_lem_2 a b (core_arithmetic_eq_lem_15176 p' m') (hS p' m').2.2.2.1 (core_arithmetic_eq_lem_4396 p m).1
  obtain ⟨p, hp, p', hp', k⟩ := hC (c' * Y) S' v f.1 (y.trans y')
    (fun k => (f.2 k).elim fun e u => u.2.totalDegree_le.trans u.1)
    (fun p m => ⟨hS' m, (polynomial_rings_iff_lem_532 f (core_arithmetic_eq_lem_4396 p m).2.2.1).2 (hS p m).2.1, (submodule_matrix_iff_lem_20 h b (core_arithmetic_eq_lem_4396 p m).2.1).2 ⟨(ad p m p m).2 (hS p m).2.2.2.1,
      (h.box p (hS' m)).2.2.2⟩, fun e => ((core_arithmetic_eq_lem_15176 p m).IsMvpolyPolyCardExistsPred10 e).trans y'⟩)
    (fun p' m' => by
      obtain ⟨A', a1, a2, a3⟩ := polynomial_rings_eq_lem_4466 _ Y _ y (core_arithmetic_eq_lem_15176 p' m')
      refine ⟨A', a1, fun j => a3 _ 0 (zero_mem _) 0 (fun i i' => (x1 (j, i, i')).trans (c0 3))
        (by rw [ArtinGaloisNs2422.matrix_linear_eq_zero_lem_210]; exact Commute.zero_right _) ((core_arithmetic_le_lem_5742 j).trans (c0 4)) fun k => (core_arithmetic_le_lem_5916 (j, k)).trans (c0 5),
        fun t ζ e => tensor_liouville_eq_lem_414 h a (core_arithmetic_eq_lem_15176 p' m') (hS p' m').2.2.2.1 (a2 t e).1 (a2 t e).2.1 (a2 t e).2.2, fun p m u => ?_⟩
      have u1 := ((submodule_matrix_iff_lem_20 h b (core_arithmetic_eq_lem_4396 p m).2.1).1 u).1
      obtain ⟨W, abelianHeightsDef_260, complexAnalyticDef_38⟩ := norm_sum_eq_lem_28 _ _ (hS p m).2.2.1 ((ad p' m' p m).1 u1).1
      obtain ⟨-, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -⟩ := h.box p (hS' m)
      rw [h.fst] at complexAnalyticDef_38
      refine a3 p W abelianHeightsDef_260 _ (fun i j => (complexAnalyticDef_38 i j).trans (c0 2)) ?_ (polynomial_rings_eq_lem_4406.trans (c0 1)) fun k => (mvpoly_poly_eq_lem_1986 k).trans (c0 1)
      rw [ArtinGaloisNs2422.matrix_linear_eq_zero_lem_1314]
      exact Commute.smul_right (PolynomialRingsNs328.sum_iff_lem b.aut (matrix_linear_mem_lem_328 (core_arithmetic_eq_lem_4396 p m).1) (v := polynomial_rings_eq_lem_7108 (v p')) u1.2) _)
    (by
      rw [Real.mul_rpow (by linarith) (by linarith), ← mul_assoc]
      exact hcard.trans_le (Nat.cast_le.2 Finset.card_image_le))
  rw [← rk p' hp'] at k
  exact ⟨_, Finset.mem_image_of_mem _ hp, _, Finset.mem_image_of_mem _ hp', tensor_liouville_le_lem_2 h b (core_arithmetic_eq_lem_15176 p' hp') (hS p' hp').2.2.2.1 f (hS' hp) k⟩
end MixedShimura.N
