import Proofs.ArtinGalois.MatrixLinearNs2048ArtinGaloisEqPart3
import Proofs.SchemesCurves.CMatrixLinearNs2678
import Proofs.MatrixLinear.MatrixLinearNs1452MatrixCardLe
import Proofs.MatrixLinear.MatrixLinearNs1452WittSubspaceNs628

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs1452
open Matrix PureShimura PureShimura.L PureShimura.MatrixLinearNs1452 PureShimura.MatrixLinearNs2048 PolynomialRingsNs274 IsLocalRing
open ArtinGaloisNs1838.MatrixLinearNs2294 (matrix_iff_lem_156 matrix_linear_eq_lem_10736)
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {R b : ℕ}

theorem artin_galois_exists_lem_364 {s : CoreArithmeticNs3762.WittSubspaceNs8} {l} {H : ArtinGaloisNs1828 s.N l} {μ} (d : s.L = H.L ∧ Std H ∧ ∀ i, ((s.w i : ℕ) : ℤ) = 1 - H.wt i ⬝ᵥ μ) (hR : ContainsSpecialLinear R)
    (sz : Sc R H.L) (e : PolynomialRingsNs922 R 6 ≤ b) : ∃ 𝒬, C.MvpolyPolyStruct294 b s H μ 𝒬 := by
  have σ := d.2.1
  have h := core_arithmetic_le_lem_5504 hR
  obtain ⟨c, c1, 𝒬, q, sep⟩ := matrix_linear_exists_lem_44 H σ hR sz
  obtain ⟨c', c2, core_arithmetic_eq_of_matrix_lem_476⟩ := matrix_linear_exists_lem_1250 H σ hR sz
  obtain ⟨c'', matrix_linear_eq_lem_12938, -, matrixLinearDef_900⟩ := abelian_heights_eq_lem_20 _ l H σ R hR sz
  obtain ⟨S, s1, s2⟩ := coreArithmeticDef_2400 σ sz h
  have abelianHeightsDef_526 : R ≤ b := (polynomial_rings_le_lem_384 6 R).trans e
  have matrix_linear_le_lem_238 : PolynomialRingsNs922 R 3 ≤ b := (polynomial_rings_le_lem_1484 (by omega) R).trans e
  have z : ∀ {x : ℤ}, MatrixLinearNs1892 R 1 x → |x| ≤ b := fun a => by rw [Int.abs_eq_natAbs]; exact Nat.cast_le.2 ((a.trans_eq (pow_one R)).trans abelianHeightsDef_526)
  refine ⟨𝒬, ⟨d, ⟨max c c', fun k _ _ ok g => ⟨sep k (matrix_linear_eq_lem_7236 (le_max_left _ _) ok) g, fun μ =>
    ⟨matrix_linear_ne_zero_lem_438 ⊤ g, fun h => core_arithmetic_eq_of_matrix_lem_476 k (matrix_linear_eq_lem_7236 (le_max_right _ _) ok) μ g h.1 h.2⟩⟩⟩, ⟨S, s2⟩,
      matrix_linear_eq_zero_lem_588 ArtinGaloisNs688 core_arithmetic_mem_lem_478 core_arithmetic_eq_lem_6936 MatrixLinearNs2.combinatorics_graph_eq_lem_1340 PureShimura.CoreArithmeticNs1734.CoreArithmeticNs1206.core_arithmetic_eq_lem_10828 H σ⟩, ⟨d.1 ▸ ⟨sz.1.trans abelianHeightsDef_526, fun i j k => z (sz.c i j k)⟩,
    ((card_le_lem_6 σ).trans sz.1).trans abelianHeightsDef_526, fun i a => z (sz.wt σ i a), fun a => z ?_, fun Q u => ⟨(q Q u).1.trans matrix_linear_le_lem_238, fun m =>
      ((q Q u).2 m).trans (Nat.cast_le.2 matrix_linear_le_lem_238)⟩⟩, ⟨S, fun δ u i j => polynomial_rings_le_lem_1476 (s1 δ u i j) e, s2⟩, fun p n k _ _ _ hp lt n0 g a1 a2 a3 => ?_⟩
  · obtain ⟨i, f⟩ := σ.base.1 a
    have := d.2.2 i
    have := (s.w i).2
    rw [f, single_one_dotProduct] at *
    rw [MatrixLinearNs1892, pow_one]; omega
  have un : ∀ c ≤ CombinatoricsGraphNs618 R 7, IsUnit (c.factorial : k) := fun c u => Ne.isUnit fun o => (hp.dvd_factorial.1 ((CharP.cast_eq_zero_iff k p _).1 o)).not_gt
    (((u.trans (combinatorics_graph_le_lem_170 h)).trans ((polynomial_rings_le_lem_1484 (by omega) R).trans e)).trans_lt lt)
  have h2 : (2 : k) ≠ 0 := by simpa using (un 2 (le_trans (by omega) (core_arithmetic_le_lem_5336 h))).ne_zero
  have w : ∀ u : CoreArithmeticNs1920 s.N k, Commute u (convexMeasureDef_422 s k) ↔ IsMatrixLinearNeZeroPred66 H μ u := fun u => (artin_galois_iff_lem_732 h2 u).trans
    (forall₃_congr fun i j _ => by have := d.2.2 i; have := d.2.2 j; omega)
  replace sep := sep k (MatrixLinearNs2.core_arithmetic_le_lem_408 (un c c1))
  obtain ⟨g', g1, g2⟩ := MatrixLinearNs2.matrix_linear_exists_lem_162 (combinatorics_graph_eq_lem_4614 σ sz h le_rfl k (un _ (abs_le_lem_734 h (by omega)))).1.toArtinGaloisNs636
    (core_arithmetic_eq_of_matrix_lem_476 k (MatrixLinearNs2.core_arithmetic_le_lem_408 (un c' (c2.trans (abs_le_lem_734 h (by omega))))) μ g ((sep g).2 ⟨a1, a3⟩) ((w g).1 a2))
  haveI : ExpChar k p := .prime hp
  haveI : IsAdicComplete (maximalIdeal k) k := by rw [maximalIdeal_eq_bot]; infer_instance
  haveI : IsAlgClosed (ResidueField k) := .of_ringEquiv k _ (.ofBijective (residue k) ⟨(residue k).injective, Ideal.Quotient.mk_surjective⟩)
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := matrixLinearDef_900 (polynomial_rings_eq_lem_776 ⊤ μ) k (iterateFrobenius k p n) (p ^ n) 1 (hp.two_le.trans (Nat.le_self_pow n0.ne' p))
    (MatrixLinearNs2.core_arithmetic_le_lem_408 (un c'' (matrix_linear_eq_lem_12938.trans (abs_le_lem_734 h (by omega))))) (fun a => by simp [iterateFrobenius_def]) ⟨isUnit_one, fun y => by simp⟩
    (fun i j o => by rw [not_not.1 (mt one_apply_ne o)]) g' g1
  obtain ⟨wittMvpolyPolyDef_84, u4⟩ := matrix_linear_ne_zero_lem_438 ⊤ u u1
  rw [mul_one, one_mul] at core_arithmetic_eq_lem_20322
  exact ⟨u, ((sep u).1 wittMvpolyPolyDef_84).1, (w u).2 u4, ((sep u).1 wittMvpolyPolyDef_84).2, (congrArg (· * g) core_arithmetic_eq_lem_20322.symm).trans (by rw [mul_assoc, mul_eq_one_comm.1 g2, mul_one])⟩
theorem artin_galois_exists_lem_718 (o : IsCoreArithmeticExistsPred270) (D : PolynomialRingsNs280) (hR : ContainsSpecialLinear R) (c : D.n ≤ R) (e : A 1 R ≤ b) :
    ∃ (s : CoreArithmeticNs3762.WittSubspaceNs8) (l : ℕ) (H : ArtinGaloisNs1828 s.N l), ∃ ν 𝒬 E₀, C.MvpolyPolyStruct294 b s H ν 𝒬 ∧ ArtinGaloisNs1484 D s E₀ := by
  obtain ⟨s, l, H, ν, -, E, ⟨⟨d1, σ, d2⟩, -⟩, mvpoly_poly_eq_lem_1986, ⟨f1, f2, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836, linear_recurrence_eq_lem_360⟩, polynomial_rings_eq_lem_4406⟩ := o D
  have h := core_arithmetic_le_lem_5504 hR
  obtain ⟨H', w, σ', sz, β, u, sh, hm⟩ := mvpoly_poly_deriv_eq_lem_24 σ ((f1 ▸ E.rank_le_width).trans c) h
  obtain ⟨β', i⟩ := u.exists_right_inv
  have u' := isUnit_det_of_left_inverse i
  have t : ∀ a j, β' a j ≠ 0 → s.w j = s.w a := fun a j z => Fin.ext (Int.natCast_inj.1 (by
    rw [d2, d2, not_not.1 (mt (MatrixLinearNs2.CombinatoricsGraphNs4.core_arithmetic_eq_lem_90 (H := H) (w := .refl _) (fun i j r => sh i j (sub_ne_zero.2 r)) i a j) z)]; rfl))
  have k : ∀ a (M M' : Matrix (Fin s.N) (Fin D.n) ℂ), (∀ j, s.w j = s.w a → M j = M' j) → (β' * M) a = (β' * M') a := fun a M M' z =>
    funext fun x => by
      rw [mul_apply, mul_apply]
      exact Finset.sum_congr rfl fun j _ => (em (β' a j = 0)).elim (fun r => by rw [r, zero_mul, zero_mul]) fun r => by rw [z j (t a j r)]
  rw [← w] at d2
  have matrixLinearDef_1292 : ∀ a j k, H'.L.c a k j ≠ 0 → (s.w k : ℕ) + 1 = s.w a + s.w j := fun a j k z => by
    have := d2 k
    rw [H'.matrixLinearDef_1292 _ _ _ z, add_dotProduct] at this
    have := d2 a
    have := d2 j
    omega
  obtain ⟨𝒬, q⟩ := artin_galois_exists_lem_364 (s := ⟨s.N, H'.L, s.w, matrixLinearDef_1292, s.m, s.low⟩) ⟨rfl, σ', d2⟩ (hR.trans (core_arithmetic_le_lem_5336 h)) sz (((submodule_abs_le_lem_32.iterate 6 (combinatorics_graph_le_lem_170 h)).trans ((combinatorics_graph_le_lem_1108 6 2).le.trans (mvpoly_poly_le_lem_174 hR))).trans e)
  refine ⟨⟨s.N, H'.L, s.w, matrixLinearDef_1292, s.m, s.low⟩, l, H', ν, 𝒬, β' * E, q, mvpoly_poly_eq_lem_1986, ⟨(rank_mul_eq_right_of_isUnit_det _ _ u').trans f1, matrix_iff_lem_156.1 (((matrix_iff_lem_156.2 hm).core_arithmetic_eq_lem_90 i).mul (matrix_iff_lem_156.2 (d1 ▸ f2))),
    fun x => by rw [← linear_recurrence_eq_lem_228, ← mulVec_mulVec, (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 u')).eq_iff' (mulVec_zero _)],
    by rw [Matrix.mul_assoc, rank_mul_eq_right_of_isUnit_det _ _ u', linear_recurrence_eq_lem_836], fun a => ⟨fun z => ?_, fun z => ?_⟩⟩, ?_⟩
  · exact (congrFun (Matrix.mul_assoc β' E _) a).trans ((k a (E * D.mvpoly_poly_coeff_ne_zero_lem D.y₀) 0 fun j r => (linear_recurrence_eq_lem_360 j).1 (r.trans_ne z)).trans (congrFun (Matrix.mul_zero β') a))
  · exact (congrFun (Matrix.mul_assoc β' E _) a).trans (k a (E * D.pm D.y₀) E fun j r => (linear_recurrence_eq_lem_360 j).2 (r.trans z))
  · change β' * E * (-Complex.I • D.artinGaloisDef_152 D.y₀) = convexMeasureDef_422 s ℂ * (β' * E)
    rw [Matrix.mul_assoc, polynomial_rings_eq_lem_4406, ← Matrix.mul_assoc, ← Matrix.mul_assoc, convexMeasureDef_422, matrix_linear_eq_lem_10736.2 fun a j z => by rw [t a j z]]

end PureShimuraBounds.MatrixLinearNs1452
