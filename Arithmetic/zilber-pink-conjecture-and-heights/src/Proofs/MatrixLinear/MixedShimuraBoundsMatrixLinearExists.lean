import Proofs.PolynomialRings.MixedShimuraBoundsMatrixLinear2552
import Proofs.CoreArithmetic.MixedShimuraBoundsAbsLe1170
import Proofs.MatrixLinear.MixedShimuraAbsExists138
import Proofs.MatrixLinear.PPolynomialRingsNs2228
import Proofs.MatrixLinear.MatrixLinearNs1036MatrixLinearAbs

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds
open MixedShimura PureShimura PureShimura.L MixedShimura.CoreArithmeticNs3622 MatrixLinearNs2372.F MixedShimura.TensorLiouvilleNs24 MvPolynomial Module Matrix
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open PureShimuraBounds (ContainsSpecialLinear PolynomialRingsNs410 ArtinGaloisNs818 IsCombinatoricsGraphLePred60)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem matrix_linear_exists_lem_1242 (x : CoreArithmeticStruct38) (prod_mem_of_submodule_lem_12 : MatrixLinearNs806.IsMvpolyPolyExistsPred266) {D : PolynomialRingsNs280} {c N' : ℕ} (hN : ∀ (U V : MatrixLinearNs1520 D.n) y, D.ArtinGaloisNs1668 U y → D.ArtinGaloisNs1668 V y → D.ArtinGaloisNs1668 (U ⊔ V) y →
    (∃ n ≤ c, D.SchemesCurvesNs30 U n) → (∃ n ≤ c, D.SchemesCurvesNs30 V n) → ∃ n ≤ N', D.SchemesCurvesNs30 (U ⊔ V) n) {U : MatrixLinearNs1520 D.n} {y y' t} (h : D.ArtinGaloisNs1668 U y)
    (s : D.submoduleAbsDef U y ⊆ D.submoduleAbsDef (D.submoduleDef_14 y) y) (w : y' ∈ D.submoduleAbsDef U y) (p : MatrixLinearNs806.MatrixLinearNs946 D U t y') (deriv_norm_integral_le_lem_2 : ∃ n ≤ c, D.SchemesCurvesNs30 U n) (matrix_linear_le_lem_2338 : H.ConvexMeasurePermNs D y' c) :
    ∃ V, D.ArtinGaloisNs1668 V y ∧ D.submoduleAbsDef V y ⊆ D.submoduleAbsDef (D.submoduleDef_14 y) y ∧ D.finrankDef_12 U y < D.finrankDef_12 V y ∧ ∃ n ≤ N', D.SchemesCurvesNs30 V n := by
  obtain ⟨V, m, v0, v1, v2, v3, matrix_linear_le_lem_1238⟩ := matrix_linear_le_lem_2338
  have h' := matrix_linear_le_lem_94 h w
  have nm := abelian_heights_eq_lem_404 (matrix_linear_eq_lem_13516 h.1)
  have am := ((x.val_fld_5530 D _ y).1 (matrix_linear_eq_lem_13516 h.1)).1 y' (s w)
  have polynomial_rings_eq_lem_7108 : V ≤ D.submoduleDef_14 y := v2.trans (sInf_le ⟨am.2.1, am.2.2⟩)
  have k : D.ArtinGaloisNs1668 (U ⊔ V) y' := by
    refine ⟨w.1, fun a ha b hb => ?_, fun a ha => ?_⟩
    · obtain ⟨a, a1, a', a2, rfl⟩ := Submodule.mem_sup.1 ha
      obtain ⟨b, mvpoly_poly_eq_lem_1986, b', polynomial_rings_eq_lem_4406, rfl⟩ := Submodule.mem_sup.1 hb
      rw [matrix_linear_eq_lem_7480, add_mulVec, mulVec_add, mulVec_add, matrix_eq_lem_1910 a b']
      exact add_mem (Submodule.mem_sup_left (add_mem (h.2.1 a a1 b mvpoly_poly_eq_lem_1986) (neg_mem (matrix_linear_mem_lem_2466 h' b' (v2 polynomial_rings_eq_lem_4406) a a1))))
        (add_mem (Submodule.mem_sup_left (matrix_linear_mem_lem_2466 h' a' (v2 a2) b mvpoly_poly_eq_lem_1986)) (Submodule.mem_sup_right (v1.1.2.1 a' a2 b' polynomial_rings_eq_lem_4406)))
    · obtain ⟨a, a1, a', a2, rfl⟩ := Submodule.mem_sup.1 ha
      rw [matrix_linear_eq_lem_13676, mulVec_add, matrix_linear_eq_lem_5590]
      exact Submodule.add_mem_sup (h'.2.2 a a1) (v1.1.2.2 a' a2)
  have k' : D.ArtinGaloisNs1668 (U ⊔ V) y := matrix_linear_le_lem_94 k ⟨h.1, matrix_linear_iff_lem_238.2 le_sup_left (by simpa using neg_mem w.2)⟩
  refine ⟨_, k', matrix_linear_subset_lem_56 x.hc x.coe k' nm fun z hz => ?_, not_le.1 fun le => v0 ?_,
    hN U V y' h' v1.1 k deriv_norm_integral_le_lem_2 ⟨m, by exact_mod_cast matrix_linear_le_lem_1238, v3⟩⟩
  · obtain ⟨a, a1, b, mvpoly_poly_eq_lem_1986, rfl⟩ := Submodule.mem_sup.1 (matrix_linear_eq_lem_5590.le hz.1)
    rw [← neg_mem_iff, ← matrix_linear_eq_lem_10982 h.1 hz.2, mulVec_add, mulVec_add]
    exact add_mem (finrank_submodule_le_lem_28 h nm (matrix_linear_le_lem_2434 x h nm s) ⟨matrix_linear_mem_of_submodule_lem_232 h.2.2 _ (matrix_linear_mem_of_submodule_lem_232 h.2.2 a a1), _, rfl⟩)
      (matrix_linear_mem_of_submodule_lem_232 nm.2.2 _ (matrix_linear_mem_of_submodule_lem_232 nm.2.2 b (matrix_linear_iff_lem_238.2 polynomial_rings_eq_lem_7108 mvpoly_poly_eq_lem_1986)))
  · have e := ((x.val_fld_3436 D U y' h').2.1 _ k (matrix_linear_le_lem_2412 le_sup_left)).2 (((finrank_le_lem_46 k' w.1).trans le).trans (finrank_le_lem_46 h' h.1))
    have val_iff_lem_340 := ((x.val_fld_3346 D V y').2 v1).2.2 U y' h' ((matrix_linear_le_lem_2412 le_sup_right).trans e.ge)
    have prod_eq_of_matrix_sum_lem := matrix_linear_iff_lem_1120.1 ((((prod_mem_of_submodule_lem_12 D).2 y' w.1).1 _).2 (p.2 _ p.1 (matrix_linear_eq_zero_lem_986 _)))
    refine le_bot_iff.1 (v1.2 ⊥ (fun a _ b hb => by rw [show b = 0 from hb, mulVec_zero]; exact zero_mem _) fun z hz => ?_)
    have : ad D.L ℝ y' *ᵥ z = 0 := matrix_linear_mem_of_submodule_lem_232 (W := ⊥) (fun a ha => p.2 a (val_iff_lem_340 ha) (prod_eq_of_matrix_sum_lem a (v2 ha))) z hz.1
    rw [← neg_mem_iff, ← matrix_linear_eq_lem_10982 w.1 hz.2, this, mulVec_zero]; exact zero_mem _
theorem matrix_linear_le_lem_2262 {D : PolynomialRingsNs280} {R R' : ℕ} (h : ArtinGaloisNs818 D R) (l : R ≤ R') : ArtinGaloisNs818 D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩, fun j =>
    let ⟨P, a, b, c, d⟩ := h.2.2 j; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩⟩
theorem matrix_linear_le_lem_362 {g : ℕ} {B : CoreArithmeticNs3622 g} {R R' : ℕ} (h : MatrixLinearNs2200 B R) (l : R ≤ R') : MatrixLinearNs2200 B R' :=
  ⟨matrix_linear_le_lem_2262 h.1 l, matrix_linear_le_lem_2262 h.2.1 l, matrix_linear_le_lem_2262 h.2.2.1 l, fun i j k =>
    let ⟨P, a, b, c, d⟩ := h.2.2.2 i j k; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩⟩
theorem matrix_linear_lt_lem_134 {g M : ℕ} {a : MatrixLinearNs1568 g M} {R R' : ℕ} (h : CombinatoricsGraphNs938 a R) (l : R ≤ R') : CombinatoricsGraphNs938 a R' := ⟨ArtinGaloisNs298.P.submodule_le_lem_28 h.1 l, matrix_linear_le_lem_362 h.2 l⟩
theorem matrix_linear_ne_zero_lem_228 {n : ℕ} (h : 0 < n) : PolynomialRingsNs410 n (MatrixLinearNs2372.ex (1 / n)) := by
  have : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  refine ⟨Polynomial.X ^ n - Polynomial.C 1, Polynomial.X_pow_sub_C_ne_zero h 1, Polynomial.natDegree_X_pow_sub_C.le, fun i => ?_, ?_⟩
  · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    split_ifs <;> simp <;> omega
  · rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one, MatrixLinearNs2372.ex, ← Complex.exp_nat_mul, sub_eq_zero]
    exact (congrArg Complex.exp (by field_simp)).trans Complex.exp_two_pi_mul_I
theorem matrix_linear_eq_lem_7880 (h0 : OptimalSubvarieties.MatrixLinearNs1842.CardStruct) {S : TensorLiouvilleNs24} {R c c' : ℕ} (h : IsPolynomialRingsExistsPred442 S R c) (l : c ≤ c') (m : ∀ p, S.Id c p → S.Id c' p) : IsPolynomialRingsExistsPred442 S R c' :=
  fun μ hμ 𝒢 g a d H t p hp a1 a2 IsAbsExistsPred342 => (h μ hμ 𝒢 g a d H t p hp a1 a2 IsAbsExistsPred342).imp (fun ⟨k, n, y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ => ⟨k, n, y, core_arithmetic_le_lem_1694, y2,
    h_val_hyp_172.trans (pow_le_pow_right₀ (by linarith [(ArtinGaloisNs298.P.artin_galois_le_lem_1020 h0 a1).2.2, Nat.cast_nonneg (α := ℝ) d]) l)⟩)
      fun ⟨σ, q, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ => ⟨σ, q, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, m q polynomial_rings_eq_lem_3516⟩

structure MatrixLinearNs1768 {g M : ℕ} (b : MatrixLinearNs1568 g M) {E' E₂ : PolynomialRingsNs280} {e' : Fin b.B.CoreArithmeticNs3580.n ⊕ Fin b.B.E.n ≃ Fin E'.n} (h : MatrixLinearNs806.MatrixLinearStruct24 e')
    (e₂ : Fin b.B.E.n ⊕ Fin E'.n ≃ Fin E₂.n) (R : ℕ) where
  l : b.B.L b.r
  (n c : ℕ)
  (𝔮 val_fld_1926 : MatrixLinearNs2372.Lie (g + b.r))
  val_fld_1400 : OptimalSubvarieties.Sub b.r
  val_fld_376 : OptimalSubvarieties.TensorLiouvilleNs16 g b.r M val_fld_1400
  t : IsPolynomialRingsEqPred490 b.B.E.n ℤ
  x : b.B.P b.r
  le : R ≤ c
  submoduleDef_50 : ArtinGaloisNs298.ArtinGaloisNs1154 val_fld_376 c
  sc : Sc h e₂ l 𝔮 val_fld_1926 val_fld_1400 t c
  tac_step_4 : ArtinGaloisNs636 b.𝔲 n l x
  q : OptimalSubvarieties.ConvexMeasureNs1540 𝔮 x.1
abbrev MatrixLinearNs1768.primeDef_258 {g M : ℕ} {b : MatrixLinearNs1568 g M} {E' E₂ : PolynomialRingsNs280} {e'} (h : MatrixLinearNs806.MatrixLinearStruct24 (E := E') e') {e₂ : _ ≃ Fin E₂.n} {R : ℕ} (j : MatrixLinearNs1768 b h e₂ R) : MatrixLinearNs1568 g M :=
  ⟨b.r, j.val_fld_1400, j.val_fld_376, b.B.up h⟩

set_option maxHeartbeats 800000 in
theorem matrix_linear_prop_lem_2022 (a : CoreArithmeticStruct268) (x₀ : CoreArithmeticStruct38) (y₀ : CoreArithmeticStruct132) (matrix_linear_iff_of_submodule_lem_24 : MatrixLinearNs1216.MatrixStruct20) (convex_measure_eq_lem_2560 : IsAbsIffPred12) (poly_exists_lem_24 : IsComplexAnalyticExistsPred34) (l1 : IsFinrankIffPred4) (mvpolyPolySumDef_62 : IsFinrankLePred80) (sg : IsLogNcardNormLePred) (matrix_linear_eq_lem_9136 : IsComplexAnalyticLtPred4)
    (mvpolyPolyDef_182 : WittSubspaceNs918.IsArtinGaloisIffPred40 9) (rel : WittSubspaceNs918.IsWittSubspaceDvdPred6 9) (polynomial_rings_lt_lem_158 : WittSubspaceNs918.IsMvpolyPolyMatrixExistsPred34 9) (al : WittSubspaceNs918.IsMatrixLinearEqPred1630 9) (am : OptimalSubvarieties.IsMvpolyPolyFinrankLePred10 9) (norm_abs_le_lem_8 : ∀ g M, ArtinGaloisNs298.ConvexMeasureSitesNs 9 g M → 3 ∣ M) : IsCoreArithmeticEqPred2838 := by
  rintro artin_galois_eq_lem_6632 Φ S polynomialRingsDef_452 ⟨pd, mk, matrix_linear_eq_lem_1770, core_arithmetic_eq_lem_22920, matrix_linear_prop_lem_1178, matrix_linear_eq_lem_6180, fac, artin_galois_eq_lem_3910⟩ g M lv b fb R₀ h_step_hyp_7958
  have matrixLinearDef_1292 := polynomialRingsDef_452.matrixLinearDef_1292.toPolynomialRingsNs712
  have val_lt_lem_128 := y₀.conj
  have h3 := norm_abs_le_lem_8 g M lv
  have M0 := lv.1
  have lF := fun x => (core_arithmetic_le_lem_4074 matrixLinearDef_1292 x).le
  obtain ⟨E', e', h, artinGaloisDef_678⟩ := pd _ _ R₀ h_step_hyp_7958.2.2.1 h_step_hyp_7958.2.2.2.1
  obtain ⟨E₂, e₂, h₂, h_step_hyp_49086⟩ := pd _ _ _ (matrix_linear_le_lem_2262 h_step_hyp_7958.2.2.2.1 (lF _)) artinGaloisDef_678
  obtain ⟨R, hR⟩ : ∃ R, R = Φ (Φ R₀) := ⟨_, rfl⟩
  rw [← hR] at h_step_hyp_49086
  replace artinGaloisDef_678 := matrix_linear_le_lem_2262 artinGaloisDef_678 ((lF _).trans hR.ge)
  have scheme_eq_lem_284 := matrix_linear_lt_lem_134 h_step_hyp_7958 (((lF _).trans (lF _)).trans hR.ge)
  obtain ⟨matrix_linear_mem_of_mvpoly_poly_lem_134, IsMatrixLinearExistsPred124⟩ := ArtinGaloisNs298.P.card_le_lem_282 lv scheme_eq_lem_284.1.1
  replace mk := mk g M (lv.mono (by norm_num) le_rfl) b fb R scheme_eq_lem_284
  replace am := am g M lv
  choose f hf using fac g M lv
  have fj : ∀ j : MatrixLinearNs1768 b h e₂ R, CombinatoricsGraphNs938 (j.primeDef_258 h) j.c := fun j => ⟨j.submoduleDef_50, matrix_linear_le_lem_362 (B := b.B.up h) ⟨scheme_eq_lem_284.2.2.2.1, scheme_eq_lem_284.2.2.1, artinGaloisDef_678, scheme_eq_lem_284.2.2.2.2⟩ j.le⟩
  choose s2 PolynomialRingsNs756 witt_subspace_eq_lem_2272 witt_subspace_eq_lem_3180 using fun j : MatrixLinearNs1768 b h e₂ R =>
    matrix_linear_prop_lem_2552 a x₀ convex_measure_eq_lem_2560 poly_exists_lem_24 l1 mvpolyPolySumDef_62 sg matrix_linear_eq_lem_9136 mvpolyPolyDef_182 rel polynomial_rings_lt_lem_158 al lv h3 h₂ fb (f (j.primeDef_258 h)) j.tac_step_4.1 j.q j.tac_step_4.2.1 j.sc
  replace mvpolyPolyDef_182 := mvpolyPolyDef_182 g M lv
  replace al := al g M lv
  have bs := fun D => (S.C D).base M M0 h3
  have L := (l1 g b.r b.B).2
  have ad := fun (b : MatrixLinearNs1568 g M) x hx => ((l1 g b.r b.B).1 b.𝔲 b.𝒟.symm x hx).1
  have h_step_hyp_41640 : ∀ (b : MatrixLinearNs1568 g M) (φ : CoreArithmeticNs1898 S b), ∀ x ∈ b.B.X b.r, φ.coreArithmeticDef_62.sd x + finrank ℚ b.𝔲 = finrankDef_12 (tensorLiouvilleDef_70 b.𝔲 x) x := fun b _ x hx =>
    (al b.r b.𝔲 b.𝒟 h3 b.B _ _ _ (bs _).1 _ x (((l1 g b.r b.B).2 _ x).1 (ad b x hx)).1 le_sup_right).2
  have inv : ∀ (b : MatrixLinearNs1568 g M), ∀ p ∈ b.B.X b.r, ∀ x ∈ abelian_heights_le_lem_94 M {p}, x ∈ b.B.X b.r ∧ finrankDef_12 (tensorLiouvilleDef_70 b.𝔲 x) x = finrankDef_12 (tensorLiouvilleDef_70 b.𝔲 p) p ∧
      OptimalSubvarieties.finrankDef_12 (OptimalSubvarieties.tensorLiouvilleDef_70 b.𝔲 x.1) x.1 = OptimalSubvarieties.finrankDef_12 (OptimalSubvarieties.tensorLiouvilleDef_70 b.𝔲 p.1) p.1 ∧ b.B.E.sd (b.B.IsMatrixLinearLePred x) = b.B.E.sd (b.B.IsMatrixLinearLePred p) ∧
      b.B.D.sd x.2 = b.B.D.sd p.2 ∧ ∀ c, b.CoreArithmeticNs90 c p → b.CoreArithmeticNs90 c x := by
    rintro b p hp _ ⟨γ, u, δ, v, p₀, e, rfl⟩
    rw [show p₀ = p from e]
    have i := OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l u
    have d := core_arithmetic_le_lem_6248 x₀.lv _ h3 v
    have t := (mvpoly_poly_eq_lem_1896 (𝔲 := b.𝔲) a x₀ poly_exists_lem_24 i d).1 p hp
    exact ⟨t.1, (artin_galois_mem_lem_78 poly_exists_lem_24 l1 b.𝒟.symm i d hp).2.2, ((OptimalSubvarieties.matrix_linear_dvd_lem_14 a.G a.l i (OptimalSubvarieties.tensor_liouville_prop_lem_220 a.G a.l i _ hp.1)).2.2 _ hp.1).2.2.2, t.2,
      polynomial_rings_eq_lem_3068 x₀ (((x₀.lv _ 3).1 δ).1 d).1 hp.2, fun c => Or.imp (matrix_linear_eq_lem_2528 a b.𝒟.symm i) (matrix_linear_eq_lem_12118 x₀ matrix_linear_iff_of_submodule_lem_24 d)⟩
  have IsNormLePred22 : ∀ (b : MatrixLinearNs1568 g M) (σ : ℂ ≃+* ℂ) p p₁, σ (MatrixLinearNs2372.ex (1 / (2 * M ^ 2))) = MatrixLinearNs2372.ex (1 / (2 * M ^ 2)) → σ ((S.C b.B.D).ζ M) = (S.C b.B.D).ζ M →
      ArtinGaloisNs4 (b.B.X b.r) (b.θ S) σ p p₁ → OptimalSubvarieties.finrankDef_12 (OptimalSubvarieties.tensorLiouvilleDef_70 b.𝔲 p₁.1) p₁.1 = OptimalSubvarieties.finrankDef_12 (OptimalSubvarieties.tensorLiouvilleDef_70 b.𝔲 p.1) p.1 ∧ b.B.D.sd p₁.2 = b.B.D.sd p.2 := by
    rintro b σ p p₁ matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 ⟨h1, h2, h⟩
    obtain ⟨u, v⟩ := artin_galois_prop_lem_1230 (u := fun i => σ (b.𝒟.θ p.1 i)) (v := fun i => σ ((S.C b.B.D).θ M p.2 i))
      (by simp only [artin_galois_exists_lem_240, map_mul] at h; exact h) (b.𝒟.matrix_linear_ne_zero_of_matrix_lem_2 h2.1) ((bs _).1.model.ne _ h2.2)
    have e1 := (((a.G.f.val_fld_6206 _ _ _ _ _ _ _ _ _ b.𝒟.model (am _ _ b.𝒟).1).2.2 σ matrix_linear_mem_lem_1776).2 _ _ ⟨h1.1, h2.1, u⟩).1
    have e2 := OptimalSubvarieties.TensorLiouvilleNs16.finrank_eq_lem_24 a.l (D := b.𝒟) (am _ _ _) h1.1
    have matrix_linear_eq_lem_9940 := OptimalSubvarieties.TensorLiouvilleNs16.finrank_eq_lem_24 a.l (D := b.𝒟) (am _ _ _) h2.1
    obtain ⟨x1, core_arithmetic_le_lem_5742⟩ := (S.C b.B.D).ex M σ M0 h3 matrix_linear_ne_zero_lem_38
    obtain ⟨y, w, m1, log_sum_prod_exists_lem⟩ := x1 _ h1.2
    obtain ⟨-, core_arithmetic_le_lem_1694, s, s0, y2⟩ := core_arithmetic_le_lem_5742 _ _ _ m1 log_sum_prod_exists_lem
    obtain ⟨s', h_step_hyp_57694, h_val_hyp_172⟩ := v
    obtain ⟨δ, d, e⟩ := ((bs _).1.sep y core_arithmetic_le_lem_1694 _ h2.2).1 ⟨s' * s⁻¹, mul_ne_zero h_step_hyp_57694 (inv_ne_zero s0), by
      rw [y2, h_val_hyp_172, mul_smul, inv_smul_smul₀ s0]⟩
    exact ⟨matrix_linear_eq_lem_9940.symm.trans ((congrArg (· + _) e1).trans e2), by rw [e, polynomial_rings_eq_lem_3068 x₀ (((x₀.lv _ M).1 δ).1 d).1 core_arithmetic_le_lem_1694, (val_lt_lem_128 S _ σ _ _ _ m1).1]⟩
  let G := fun (j : MatrixLinearNs1768 b h e₂ R) (p : b.B.P b.r) (p' : (b.B.up h).P b.r) => p ∈ b.B.X b.r ∧ p' ∈ (b.B.up h).X b.r ∧
    ∃ x ∈ abelian_heights_le_lem_94 M {p}, ∃ x' ∈ abelian_heights_le_lem_94 (B := b.B.up h) M {p'}, OptimalSubvarieties.ConvexMeasureNs1540 j.𝔮 x.1 ∧ PolynomialRingsNs1906 j.l j.val_fld_1926 j.t x x' ∧ ArtinGaloisNs636 b.𝔲 j.n j.l x
  have matrix_linear_eq_lem_7802 : ∀ c n l, R ≤ c → MatrixLinearNs466 l c → ∀ p ∈ b.B.X b.r, ∀ x ∈ abelian_heights_le_lem_94 M {p}, ArtinGaloisNs636 b.𝔲 n l x → ∃ j p', j.n = n ∧ j.c = Φ c ∧ G j p p' := by
    rintro c n l lc sz p hp x u ⟨g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278, artin_galois_eq_lem_1364⟩
    obtain ⟨𝔟, 𝔮, val_fld_1926, val_fld_1400, val_fld_376, t, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208, polynomial_rings_eq_lem_2634⟩ := matrix_linear_prop_lem_1178 g M (lv.mono (by norm_num) le_rfl) b fb c (matrix_linear_lt_lem_134 scheme_eq_lem_284 lc) E' E₂ e' h e₂ h₂
      (matrix_linear_le_lem_2262 artinGaloisDef_678 lc) (matrix_linear_le_lem_2262 h_step_hyp_49086 lc) l x g1 g2 sz
    have nb : OptimalSubvarieties.ArtinGaloisNs1668 𝔟 x.1 := (((a.l.val_fld_3830 g b.r).2.2 _ witt_subspace_eq_lem_336.1).2.2.2.1 𝔟 fun A h => witt_subspace_eq_lem_336.2.1 A (polynomial_rings_eq_lem_2634.sl.le.1 h)).2 ((witt_subspace_eq_lem_336.matrix_linear_le_lem_1848 a.l).trans polynomial_rings_eq_lem_2634.sl.le.2.1)
    have tac_step_4 : ArtinGaloisNs636 b.𝔲 n (𝔟, l.2) x := ⟨⟨nb, g1.2⟩, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334.le.trans coreArithmeticDef_2204, artin_galois_eq_lem_10278, by
      rw [← artin_galois_eq_lem_1364, le_antisymm ((OptimalSubvarieties.tensor_liouville_le_lem_246 a.l g1.1 nb matrix_linear_ne_zero_lem_334.ge).trans (OptimalSubvarieties.finrank_submodule_le_lem_6 inf_le_right _))
        ((OptimalSubvarieties.tensor_liouville_le_lem_246 a.l nb g1.1 matrix_linear_ne_zero_lem_334.le).trans (OptimalSubvarieties.finrank_submodule_le_lem_6 inf_le_right _))]⟩
    let j : MatrixLinearNs1768 b h e₂ R := ⟨_, n, _, 𝔮, val_fld_1926, val_fld_1400, val_fld_376, t, x, lc.trans (lF c), core_arithmetic_exists_lem_1208, polynomial_rings_eq_lem_2634, tac_step_4, witt_subspace_eq_lem_336⟩
    obtain ⟨x', w⟩ := (s2 j x tac_step_4.1 witt_subspace_eq_lem_336).2
    exact ⟨j, x', rfl, rfl, hp, ⟨w.2.1.1, w.2.2.2.1.1⟩, x, u, x', artin_galois_mem_lem_1248 rfl, witt_subspace_eq_lem_336, w, tac_step_4⟩
  have matrixLinearDef_936 : ∀ p ∈ b.B.X b.r, ArtinGaloisNs636 b.𝔲 (finrank ℚ b.𝔲) (OptimalSubvarieties.subsetEqualIndicator g b.𝔲, ⊥) p := fun p hp => by
    have n := ((l1 g b.r b.B).1 b.𝔲 b.𝒟.symm p hp).2.1
    have e := finrank_eq_lem_152 n.2
    have z : finrank ℝ ↥(matrixLinearDef_666 (⊥ : MatrixLinearNs1520 b.B.E.n) ⊓ b.B.E.pp (b.B.IsMatrixLinearLePred p)) ≤ 0 :=
      (Submodule.finrank_mono inf_le_left).trans (finrank_eq_lem_338.trans (finrank_bot _ _)).le
    have m := (((a.l.val_fld_3830 g b.r).2.2 _ hp.1).2.2.2.2.2 _ b.𝒟.symm).2.2.1
    exact ⟨n, le_rfl, OptimalSubvarieties.submodule_exists_lem_20 le_sup_right _, matrix_linear_le_lem_2412 bot_le, by dsimp only at e ⊢; omega⟩
  have cl : ∀ j p p' q q', (PolynomialRingsNs756 j).R p p' → q ∈ b.B.X b.r → q' ∈ (b.B.up h).X b.r → ConvexMeasureNs1122 (b.θ S p) (b.θ S q) →
      ConvexMeasureNs1122 ((j.primeDef_258 h).θ S p') ((j.primeDef_258 h).θ S q') → (PolynomialRingsNs756 j).R q q' := by
    rintro j p p' q q' r m m' ⟨s, s0, e⟩ ⟨s', h_step_hyp_57694, e'⟩
    obtain ⟨𝓡, -, r2⟩ := (PolynomialRingsNs756 j).cl
    refine (r2 q m q' m' 1 1 one_ne_zero one_ne_zero).1 fun P u => ?_
    rw [one_smul, one_smul]
    exact (congrArg₂ (fun v v' => eval (Sum.elim v v') P) e e').trans
      ((r2 p ((PolynomialRingsNs756 j).mem _ _ r).1 p' ((PolynomialRingsNs756 j).mem _ _ r).2.1 s s' s0 h_step_hyp_57694).2 r P u)
  have core_arithmetic_eq_lem_16174 : ∀ (b : MatrixLinearNs1568 g M), ∀ p ∈ b.B.X b.r, ∀ x ∈ abelian_heights_le_lem_94 M {p}, ConvexMeasureNs1122 (b.θ S p) (b.θ S x) := fun b p hp x u =>
    ((mvpolyPolyDef_182 b.r b.𝔲 b.𝒟 h3 b.B _ _ _ (bs _).1).2 p hp x (inv b p hp x u).1).2 (matrix_linear_subset_lem_24 (Set.singleton_subset_iff.2
      (((l1 g b.r b.B).2 _ p).2 ((l1 g b.r b.B).1 b.𝔲 b.𝒟.symm p hp).2.1).1) u)
  have ptr : ∀ {κ : Type} {x y z : κ → ℂ}, ConvexMeasureNs1122 x y → ConvexMeasureNs1122 x z → ConvexMeasureNs1122 y z := by
    rintro κ x _ _ ⟨s, s0, rfl⟩ ⟨s', h_step_hyp_57694, rfl⟩
    exact ⟨s' * s⁻¹, mul_ne_zero h_step_hyp_57694 (inv_ne_zero s0), by rw [mul_smul, inv_smul_smul₀ s0]⟩
  have combinatoricsGraphDef_88 : ∀ j, PolynomialRingsNs748 (PolynomialRingsNs756 j) (Φ j.c) := fun j => by
    obtain ⟨𝔥, G₂, t1, t2, matrix_linear_le_lem_2088, absDef_436⟩ := j.sc.two
    have := matrix_linear_eq_lem_6180 g M lv b fb j.c (matrix_linear_lt_lem_134 scheme_eq_lem_284 j.le) _ j.val_fld_376 (b.B.up h) E₂ e₂ 𝔥 G₂ (fj j) h₂ (matrix_linear_le_lem_2262 h_step_hyp_49086 j.le) t1 t2
      fun Y u => let ⟨T, T', e, _⟩ := (matrix_linear_le_lem_2088 Y).1 u; ⟨T, T', e⟩
    refine fun w v w' v' e ⟨p, p', r, c1, c2⟩ => ?_
    obtain ⟨hp, hp', x, u, x', u', q⟩ := (witt_subspace_eq_lem_3180 j p p').1 r
    obtain ⟨z, z', k, d⟩ := this w v w' v' e ⟨x, x', (absDef_436 x x').2 q, ptr (core_arithmetic_eq_lem_16174 b p hp x u) c1, ptr (core_arithmetic_eq_lem_16174 (j.primeDef_258 h) p' hp' x' u') c2⟩
    have k' := (absDef_436 z z').1 k
    exact ⟨z, z', (witt_subspace_eq_lem_3180 j z z').2 ⟨((L _ z).2 k'.2.1).2.1 ((L _ z).2 k'.2.1).1, ⟨k'.2.2.1.1, k'.2.2.2.2.1.1⟩, z, artin_galois_mem_lem_1248 rfl, z', artin_galois_mem_lem_1248 rfl, k'⟩, d⟩
  have it : ∀ {x y}, x ≤ Φ (Φ (Φ (Φ (Φ y)))) → x ≤ IsCombinatoricsGraphLePred60 Φ y := fun u => u.trans (core_arithmetic_le_lem_5572 (m := 5) (n := 99) matrixLinearDef_1292 (by norm_num) _)
  refine ⟨MatrixLinearNs1768 b h e₂ R, fun j => (f (j.primeDef_258 h)).coreArithmeticDef_62, PolynomialRingsNs756, G, MatrixLinearNs1768.n, fun j => Φ j.c, fun p hp => ?_, fun j => ⟨?_, hf _ _ (fj j), combinatoricsGraphDef_88 j,
    fun R' l => matrix_linear_eq_lem_7880 a.h0 (artin_galois_eq_lem_3910 g M (lv.mono (by norm_num) le_rfl) _ _ R' (matrix_linear_lt_lem_134 (fj j) ((lF _).trans l)))
      (it ((((lF _).trans (lF _)).trans (lF _)).trans (lF _))) fun p => ?_, ?_, ?_, fun c zc => ?_⟩⟩
  · obtain ⟨j, p', -, e, k⟩ := matrix_linear_eq_lem_7802 R _ (OptimalSubvarieties.subsetEqualIndicator g b.𝔲, ⊥) le_rfl ⟨OptimalSubvarieties.MatrixLinearNs1036.matrix_linear_eq_lem_12184 a.l g scheme_eq_lem_284.1.2.2.2, 1, le_trans (by norm_num) matrix_linear_mem_of_mvpoly_poly_lem_134, one_pos,
      fun _ => ⟨0, funext fun _ => Int.cast_zero, fun x u => by rw [show x = 0 from u, mulVec_zero, dotProduct_zero]⟩⟩ p hp p (artin_galois_mem_lem_1248 rfl) (matrixLinearDef_936 p hp)
    exact ⟨j, p', it ((congrArg Φ (e.trans (congrArg Φ hR))).le.trans (lF _)), k⟩
  · refine j.tac_step_4.2.2.2.2.ge.trans ((add_le_add (Submodule.finrank_le _) ((Nat.div_le_self _ _).trans (Submodule.finrank_le _))).trans
      (it (le_trans (b := CoreArithmeticNs1418.E 1 R) ?_ ((core_arithmetic_le_lem_354 (m := 0) matrixLinearDef_1292 matrix_linear_mem_of_mvpoly_poly_lem_134 le_rfl).trans ((congrArg Φ hR).le.trans ((lF _).trans (lF _)))))))
    rw [finrank_matrix, finrank_self, mul_one, finrank_fintype_fun_eq_card]
    simp only [Fintype.card_fin]
    exact CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 matrix_linear_mem_of_mvpoly_poly_lem_134 (CoreArithmeticNs1418.Le.mono (j := 2) (CoreArithmeticNs1418.Le.add (CoreArithmeticNs1418.Le.mul (CoreArithmeticNs1418.Le.coreArithmeticDef_56 scheme_eq_lem_284.1.1.2) (CoreArithmeticNs1418.Le.coreArithmeticDef_56 scheme_eq_lem_284.1.1.2)) (CoreArithmeticNs1418.Le.coreArithmeticDef_56 scheme_eq_lem_284.2.2.2.1.2.1.1)))
  · have l' := it (y := R') ((((lF (Φ R')).trans (lF _)).trans (lF _)).trans (lF _))
    exact Or.imp (fun ⟨𝔫, a1, a2, a3, polynomial_rings_le_lem_1128⟩ => ⟨𝔫, a1, a2, a3, OptimalSubvarieties.convex_measure_eventually_lem_94 polynomial_rings_le_lem_1128 l'⟩)
      fun ⟨U, Y, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ => ⟨U, Y, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056.trans (Nat.cast_le.2 l')⟩
  · rintro p p' ⟨hp, hp', x, u, x', v, q, w, g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278, -⟩
    refine ⟨(witt_subspace_eq_lem_3180 j p p').2 ⟨hp, hp', x, u, x', v, q, w⟩, ?_⟩
    obtain ⟨sumDef_200, core_arithmetic_le_lem_1694, -⟩ := inv b p hp x u
    exact (by omega : ∀ s' la s u u₁ m m' m₁ m₁' k o o' : ℕ, m = m' → m₁ = m₁' → s' + u₁ = m₁' → s + u = m' → m₁ + k = m + u₁ → o ≤ k →
      o = o' → la + u = o' → s' + la ≤ s) _ _ _ _ _ _ _ _ _ _ _ _ core_arithmetic_le_lem_1694 (inv (j.primeDef_258 h) p' hp' x' v).2.1 (h_step_hyp_41640 (j.primeDef_258 h) _ p' hp') (h_step_hyp_41640 b fb p hp)
      (mvpolyPolySumDef_62 g b.r b.B _ _ h _ _ _ b.𝔲 _ _ x x' j.sc.sl g2 q w).1
      ((((L _ x).2 g1).2.2.2 _ ((L _ x).1 (ad b x sumDef_200)).1).2.2.2.1 fun z q => ⟨coreArithmeticDef_2204 q.1, artin_galois_eq_lem_10278 q.2⟩) (s2 j x g1 q).1 (witt_subspace_eq_lem_2272 j)
  · rintro σ hσ p p' p₁ p₁' ⟨hp, hp', x, u, x', v, q, w, g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278, artin_galois_eq_lem_1364⟩ c1 c2
    have IsMatrixLinearExistsPred640 := le_refl (Φ j.c)
    have h_eq_hyp_6650 : σ (MatrixLinearNs2372.ex (1 / (2 * M ^ 2))) = MatrixLinearNs2372.ex (1 / (2 * M ^ 2)) := by
      have := hσ _ (artin_galois_le_lem_3056 (matrix_linear_ne_zero_lem_228 (n := 2 * M ^ 2) (by positivity)) (((CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 matrix_linear_mem_of_mvpoly_poly_lem_134 (CoreArithmeticNs1418.Le.mono (j := 3) (CoreArithmeticNs1418.Le.mul CoreArithmeticNs1418.Le.abelian_heights_le_lem_14
        (CoreArithmeticNs1418.Le.pow (CoreArithmeticNs1418.Le.coreArithmeticDef_56 IsMatrixLinearExistsPred124) CoreArithmeticNs1418.Le.abelian_heights_le_lem_14)))).trans (core_arithmetic_le_lem_354 (m := 0) matrixLinearDef_1292 matrix_linear_mem_of_mvpoly_poly_lem_134 le_rfl)).trans (matrixLinearDef_1292.mono j.le)))
      exact_mod_cast this
    have h_step_hyp_48712 := hσ _ (artin_galois_le_lem_3056 (polynomialRingsDef_452.nm.nm _ M R scheme_eq_lem_284.2.1 ⟨M0, h3, IsMatrixLinearExistsPred124⟩).ζ (matrixLinearDef_1292.mono j.le))
    have h_norm_hyp_106 := hσ _ (artin_galois_le_lem_3056 (polynomialRingsDef_452.nm.nm _ M R scheme_eq_lem_284.2.2.2.1 ⟨M0, h3, IsMatrixLinearExistsPred124⟩).ζ (matrixLinearDef_1292.mono j.le))
    obtain ⟨-, -, y, u', y', v', q', w'⟩ := (witt_subspace_eq_lem_3180 j p₁ p₁').1 (by
      obtain ⟨T, T', r, d1, d2⟩ := combinatoricsGraphDef_88 j () (b.θ S p, (j.primeDef_258 h).θ S p') () (σ ∘ b.θ S p, σ ∘ (j.primeDef_258 h).θ S p') (fun P Q u1 core_arithmetic_eq_lem_20322 => by
        have ev : ∀ P, PureShimuraBounds.PolynomialRingsNs8 (Φ j.c) P → PureShimuraBounds.ev (K := ℂ) (σ ∘ b.θ S p, σ ∘ (j.primeDef_258 h).θ S p') P = σ (PureShimuraBounds.ev (b.θ S p, (j.primeDef_258 h).θ S p') P) :=
          fun P u => by
            rw [PureShimuraBounds.ev, PureShimuraBounds.ev, eval_eq, eval_eq, map_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [map_mul, hσ _ (u.2 m), map_prod]
            exact congrArg _ (Finset.prod_congr rfl fun i _ => by rw [map_pow]; rcases i with i | i <;> rfl)
        exact σ.apply_eq_iff_eq.symm.trans (Eq.congr (ev P u1) (ev Q core_arithmetic_eq_lem_20322)).symm) ⟨p, p', (witt_subspace_eq_lem_3180 j p p').2 ⟨hp, hp', x, u, x', v, q, w⟩,
          ⟨1, one_ne_zero, (one_smul _ _).symm⟩, 1, one_ne_zero, (one_smul _ _).symm⟩
      have norm_le_lem_972 : ∀ {κ : Type} (x : κ → ℂ), ConvexMeasureNs1122 x x := fun x => ⟨1, one_ne_zero, (one_smul _ _).symm⟩
      exact cl j T T' _ _ r c1.2.1 c2.2.1 (ptr (ptr d1 (norm_le_lem_972 _)) c1.2.2) (ptr (ptr d2 (norm_le_lem_972 _)) c2.2.2))
    refine ⟨c1.2.1, c2.2.1, y, u', y', v', q', w', w'.1, g2, ?_⟩
    obtain ⟨a0, -, a1, a2, -⟩ := inv b p hp x u
    obtain ⟨matrix_linear_eq_lem_4104, -, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -⟩ := inv b p₁ c1.2.1 y u'
    obtain ⟨-, -, a3 : OptimalSubvarieties.finrankDef_12 (OptimalSubvarieties.tensorLiouvilleDef_70 j.val_fld_1400 x'.1) x'.1 = OptimalSubvarieties.finrankDef_12 (OptimalSubvarieties.tensorLiouvilleDef_70 j.val_fld_1400 p'.1) p'.1, -, polynomial_rings_le_lem_1128 : b.B.E.sd x'.2 = b.B.E.sd p'.2, -⟩ :=
      inv (j.primeDef_258 h) p' hp' x' v
    obtain ⟨-, -, polynomial_rings_eq_lem_3516 : OptimalSubvarieties.finrankDef_12 (OptimalSubvarieties.tensorLiouvilleDef_70 j.val_fld_1400 y'.1) y'.1 = OptimalSubvarieties.finrankDef_12 (OptimalSubvarieties.tensorLiouvilleDef_70 j.val_fld_1400 p₁'.1) p₁'.1, -, polynomial_rings_exists_lem_690 : b.B.E.sd y'.2 = b.B.E.sd p₁'.2, -⟩ :=
      inv (j.primeDef_258 h) p₁' c2.2.1 y' v'
    have d1 := (IsNormLePred22 b σ _ _ h_eq_hyp_6650 h_step_hyp_48712 c1).1
    obtain ⟨d2 : OptimalSubvarieties.finrankDef_12 (OptimalSubvarieties.tensorLiouvilleDef_70 j.val_fld_1400 p₁'.1) p₁'.1 = OptimalSubvarieties.finrankDef_12 (OptimalSubvarieties.tensorLiouvilleDef_70 j.val_fld_1400 p'.1) p'.1, d3 : b.B.E.sd p₁'.2 = b.B.E.sd p'.2⟩ :=
      IsNormLePred22 (j.primeDef_258 h) σ _ _ h_eq_hyp_6650 h_norm_hyp_106 c2
    obtain ⟨m, hm⟩ := mk σ (fun z u => hσ z (artin_galois_le_lem_3056 u ((matrixLinearDef_1292.mono j.le).trans IsMatrixLinearExistsPred640))) _ _ c1
    have core_arithmetic_le_lem_3474 := (val_lt_lem_128 S _ σ _ _ _ hm).1
    obtain ⟨e1, e2, -⟩ := a.l.val_fld_3704 g b.r _ _ _ b.𝔲 _ _ _ j.sc.sl g2 q w.2.1 w.2.2.1
    obtain ⟨matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, -⟩ := a.l.val_fld_3704 g b.r _ _ _ b.𝔲 _ _ _ j.sc.sl g2 q' w'.2.1 w'.2.2.1
    have matrix_linear_eq_lem_8308 := q.submodule_mem_lem_382 a.l q'
    have core_arithmetic_eq_lem_18972 := w.2.2.1.submodule_mem_lem_382 a.l w'.2.2.1
    have h_eq_hyp_5750 : _ ≤ OptimalSubvarieties.finrankDef_12 (_ ⊓ OptimalSubvarieties.tensorLiouvilleDef_70 b.𝔲 x.1) x.1 := OptimalSubvarieties.tensor_liouville_le_lem_246 a.l g1.1 ((ad b x a0).1.matrix_linear_prop_lem_2132 a.l) coreArithmeticDef_2204
    have f1 := (mvpolyPolySumDef_62 g b.r b.B _ _ h _ _ _ b.𝔲 _ _ x x' j.sc.sl g2 q w).2.1
    have f2 := (mvpolyPolySumDef_62 g b.r b.B _ _ h _ _ _ b.𝔲 _ _ y y' j.sc.sl g2 q' w').2.1
    have linear_recurrence_eq_lem_228 := matrix_linear_le_lem_2434 x₀ g1.2 (abelian_heights_eq_lem_404 (matrix_linear_eq_lem_13516 g1.2.1)) artin_galois_eq_lem_10278
    have linear_recurrence_eq_lem_836 := finrank_le_lem_46 g1.2 w'.1.2.1
    have linear_recurrence_eq_lem_360 := finrank_le_lem_46 w'.1.2 g1.2.1
    exact ⟨((a.l.val_fld_546 g b.r _ _ w'.1.1).2.2.2.1 (OptimalSubvarieties.tensorLiouvilleDef_70 b.𝔲 y.1) ((ad b y matrix_linear_eq_lem_4104).1.matrix_linear_prop_lem_2132 a.l)).2.2.2.1.2 (by omega),
      MatrixLinearStruct130 x₀ w'.1.2 (abelian_heights_eq_lem_404 (matrix_linear_eq_lem_13516 w'.1.2.1)) (by omega), by omega⟩
  · rintro p p' ⟨hp, hp', x, u, x', v, q, w, g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278, artin_galois_eq_lem_1364⟩ id
    have IsDerivExistsPred14 : j.c ≤ c := (lF _).trans zc
    have CoreArithmeticNs286 := j.le.trans IsDerivExistsPred14
    obtain ⟨n1, polynomial_rings_not_lem_24⟩ := j.sc.sz
    obtain ⟨n, l, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ : ∃ n l, j.n < n ∧ ArtinGaloisNs636 b.𝔲 n l x ∧ MatrixLinearNs466 l (Φ c) := by
      rcases (inv (j.primeDef_258 h) p' hp' x' v).2.2.2.2.2 c id with i | i
      · obtain ⟨𝔪, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812, val_fld_5106⟩ := matrix_linear_eq_lem_1770 g b.r c (matrix_linear_mem_of_mvpoly_poly_lem_134.trans CoreArithmeticNs286) (scheme_eq_lem_284.1.1.2.trans CoreArithmeticNs286) _ _ _ _ _ _ _ b.𝒟.symm j.val_fld_376.symm j.sc.sl g2 q g1.1
          w.2.1 w.2.2.1 coreArithmeticDef_2204 (OptimalSubvarieties.convex_measure_eventually_lem_94 n1 IsDerivExistsPred14) i
        exact ⟨_, (𝔪, j.l.2), by dsimp only; omega, ⟨⟨m1, g1.2⟩, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, artin_galois_eq_lem_10278, rfl⟩, val_fld_5106, polynomial_rings_not_lem_24.imp fun _ q => ⟨(q.1.trans IsDerivExistsPred14).trans (lF _), q.2⟩⟩
      · obtain ⟨V, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812⟩ := matrix_linear_exists_lem_1242 x₀ y₀.prod_mem_of_submodule_lem_12 (core_arithmetic_eq_lem_22920 _ c (matrix_linear_le_lem_2262 scheme_eq_lem_284.2.2.2.1 CoreArithmeticNs286)) g1.2 artin_galois_eq_lem_10278 w.2.2.2.1 w.2.2.2.2
          (polynomial_rings_not_lem_24.imp fun _ q => ⟨q.1.trans IsDerivExistsPred14, q.2⟩) i
        exact ⟨_, (j.l.1, V), by dsimp only; omega, ⟨⟨g1.1, m1⟩, g2, coreArithmeticDef_2204, log_sum_prod_exists_lem, rfl⟩, OptimalSubvarieties.convex_measure_eventually_lem_94 n1 (IsDerivExistsPred14.trans (lF _)), val_fld_1812⟩
    obtain ⟨j', p'', e1, e2, k⟩ := matrix_linear_eq_lem_7802 _ n l (CoreArithmeticNs286.trans (lF c)) linear_recurrence_eq_lem_320 p hp x u linear_recurrence_eq_lem_500
    exact ⟨j', p'', linear_recurrence_eq_lem_486.trans_eq e1.symm, it ((congrArg Φ e2).le.trans ((lF _).trans (lF _))), k⟩
end MixedShimuraBounds
