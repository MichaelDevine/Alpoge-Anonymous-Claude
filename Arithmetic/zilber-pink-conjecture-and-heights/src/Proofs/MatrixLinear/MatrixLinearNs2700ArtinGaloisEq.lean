import Proofs.ArtinGalois.PolynomialRingsNs1402PolynomialRingsNs402
import Proofs.MatrixLinear.MatrixLinearNs1586SumExists68
import Proofs.PolynomialRings.UCoeffNatDeg
import Proofs.MatrixLinear.MatrixLinearNs2322CoreArithmeticIff
import Proofs.WittSubspace.KSumIff54
import Proofs.PolynomialRings.VMatrixLinearNs838
import Proofs.PolynomialRings.MatrixLinearNs2118PolynomialRingsLt

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs1402.MatrixLinearNs2700
open PureShimura PureShimura.PolynomialRingsNs280 MvPolynomial Matrix PureShimura.W.PolynomialRingsNs1122 PureShimura.PolynomialRingsNs1568.A PureShimura.PolynomialRingsNs1568.K PureShimura.CoreArithmeticNs3740.PolynomialRingsNs1004 PureShimura.CombinatoricsGraphNs1064.P Filter Topology
open W (Int CoreArithmeticNs146 deriv_eq_zero_lem)
open CoreArithmeticNs3740.U (polynomial_rings_exists_lem_386 mvpoly_poly_exists_lem_258)
theorem artin_galois_eq_lem_4524 : IsMvpolyPolyLinIndepExistsPred := by
  intro e Δ A κ _ Y z V complex_analytic_eq_zero_of_mvpoly_poly_lem_12 hd ⟨M, ind⟩ x hx j P hP v
  classical
  have : IsDomain (PolynomialRingsNs1660 Y 1 z) := mvpoly_poly_iff_lem_90 complex_analytic_eq_zero_of_mvpoly_poly_lem_12 (by_contra fun hn => one_ne_zero (ind 0 1 (isHomogeneous_one _ _) fun y hy => absurd ⟨y, hy⟩ hn))
  obtain ⟨a, nn⟩ := K.MatrixLinearNs1586.sum_exists_lem_68 (Y := Y) (z := z) hd
  refine polynomial_rings_iff_of_mvpoly_poly_lem_54.1 ((mvpoly_poly_weighted_homog_iff_lem_2 hP).2 v) x (by_contra fun n => ?_)
  obtain ⟨b, hb⟩ := (Set.ne_univ_iff_exists_notMem _).1 (Subspace.biUnion_ne_univ_of_top_notMem
    (s := (nn.convex_measure_eq_lem_120 (idealSumDef a x ∘ some)).toFinset.image fun v => LinearMap.ker (dotProductBilin ℂ ℂ (v - x))) fun m => by
      obtain ⟨v, v1, v2⟩ := Finset.mem_image.1 m
      exact n (sub_eq_zero.1 (dotProduct_eq_zero _ fun w => v2.ge (Submodule.mem_top (x := w))) ▸ ((Set.Finite.mem_toFinset _).1 v1).1))
  obtain ⟨-, n, n1, H, mvpolyPolyDef_182, val_iff_lem_160⟩ := witt_subspace_eq_lem_6 hd _ ((ideal_iff_of_mvpoly_poly_lem_4 (Y := Y) (u := z) (g := L fun p => M p.1 p.2) (polynomial_rings_eq_lem_7448 _)).2 (by
    simp only [mvpoly_poly_eq_lem_1494]; exact ind)) 1 (L (core_arithmetic_prop_of_inj_lem_8 a b)) (fun o => by rw [mvpoly_poly_deriv_exists_lem_26]; exact polynomial_rings_eq_lem_7448 _ o) nn
  have hH := polynomial_rings_eq_of_mvpoly_poly_lem_730 (core_arithmetic_prop_of_inj_lem_8 a b) (show H.IsHomogeneous n by simpa only [mvpoly_poly_deriv_exists_lem_26, mul_one, IsHomogeneous] using mvpolyPolyDef_182.hom)
  obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38⟩ := up (L (core_arithmetic_prop_of_inj_lem_8 a b)) (fun T t s => nn T t fun j => s (some j)) (idealSumDef (core_arithmetic_prop_of_inj_lem_8 a b) x) fun F hF => by
    obtain ⟨G, rfl⟩ := (val_iff_lem_160 F).1 hF
    rw [map_mul, ← mvpoly_poly_eq_lem_320, hx n n1 _ hH ((mvpoly_poly_weighted_homog_iff_lem_2 hH).1 ((val_iff_lem_160 H).2 dvd_rfl)), zero_mul]
  simp only [mvpoly_poly_eq_lem_1494] at complexAnalyticDef_38
  refine hb (Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).2
    ⟨abelianHeightsDef_260, funext fun j => complexAnalyticDef_38 (some j)⟩))) (show (w - x) ⬝ᵥ b = 0 from ?_))
  rw [dotProduct_comm, dotProduct_sub]
  exact sub_eq_zero.2 (complexAnalyticDef_38 none)

section
variable {A κ : Type} [Fintype κ] {Y : Set A} {k : ℕ} {z : A → κ → ℂ} {f : A → ℂ}
theorem mvpoly_poly_ne_zero_lem_84 {u : A → Option κ → ℂ} [IsDomain (PolynomialRingsNs1660 Y (core_arithmetic_eq_lem_20546 k) u)] (all : ∀ T, ConvexMeasureGenNs T → (∀ i, ConvexMeasureNs736 Y (core_arithmetic_eq_lem_20546 k) u (X (some i)) ∈ T) → ∀ x, x ∈ T)
    (pt : ∀ R, ConvexMeasureNs736 Y (core_arithmetic_eq_lem_20546 k) u (rename some R) ≠ 0 → ∃ x ∈ ArtinGaloisNs2926 Y (core_arithmetic_eq_lem_20546 k) u, eval x (rename some R) ≠ 0 ∧ ∀ x' ∈ MatrixLinearNs332 Y (core_arithmetic_eq_lem_20546 k) u,
      x' ∘ some = x ∘ some → x' = x) : ∃ P Q : MvPolynomial κ ℂ, ConvexMeasureNs736 Y (core_arithmetic_eq_lem_20546 k) u (rename some Q) ≠ 0 ∧
        ConvexMeasureNs736 Y (core_arithmetic_eq_lem_20546 k) u (X none) * ConvexMeasureNs736 Y (core_arithmetic_eq_lem_20546 k) u (rename some Q) = ConvexMeasureNs736 Y (core_arithmetic_eq_lem_20546 k) u (rename some P) := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = ConvexMeasureNs736 Y (core_arithmetic_eq_lem_20546 k) u := ⟨_, rfl⟩
  have mvpoly_poly_ideal_mem_lem_34 : Function.Surjective Φ.toRingHom := hΦ ▸ surj_eq_lem_46
  have pi : ∀ P, Φ P = 0 ↔ ∀ x ∈ ArtinGaloisNs2926 Y (core_arithmetic_eq_lem_20546 k) u, eval x P = 0 := fun P => hΦ ▸ cont_iff_lem
  let S := (Φ.comp (rename some)).range
  haveI : Algebra.IsIntegral S (PolynomialRingsNs1660 Y (core_arithmetic_eq_lem_20546 k) u) := ⟨polynomial_rings_prop_lem_536 _ all S fun i => ⟨⟨_, X i, rfl⟩, hΦ ▸ congrArg Φ (rename_X _ i)⟩⟩
  haveI : Algebra.FiniteType ℂ (PolynomialRingsNs1660 Y (core_arithmetic_eq_lem_20546 k) u) := .of_surjective Φ mvpoly_poly_ideal_mem_lem_34
  haveI := Algebra.FiniteType.of_restrictScalars_finiteType ℂ S (PolynomialRingsNs1660 Y (core_arithmetic_eq_lem_20546 k) u)
  haveI : Module.Finite S (PolynomialRingsNs1660 Y (core_arithmetic_eq_lem_20546 k) u) := Algebra.IsIntegral.finite
  haveI : CharZero S := charZero_of_injective_algebraMap (algebraMap ℂ S).injective
  obtain ⟨⟨_, R, rfl⟩, abelianHeightsDef_526, H⟩ := polynomial_rings_exists_lem_386 S (PolynomialRingsNs1660 Y (core_arithmetic_eq_lem_20546 k) u)
  obtain ⟨x, x1, core_arithmetic_le_lem_5742, cont_eq_zero_lem⟩ := pt R (by rw [← hΦ]; exact fun z => abelianHeightsDef_526 (Subtype.ext z))
  obtain ⟨ψ, hψ⟩ : ∃ ψ : PolynomialRingsNs1660 Y (core_arithmetic_eq_lem_20546 k) u →+* ℂ, ∀ P, ψ (Φ P) = eval x P := ⟨Φ.toRingHom.liftOfSurjective mvpoly_poly_ideal_mem_lem_34
    ⟨eval x, fun P z => (pi P).1 z x x1⟩, Φ.toRingHom.liftOfRightInverse_comp_apply _ _ _⟩
  obtain ⟨⟨_, P, rfl⟩, ⟨_, Q, rfl⟩, q0, e⟩ := H ψ ((hψ _).trans_ne core_arithmetic_le_lem_5742) (fun ψ' c => by
    have e2 : ∀ Q, ψ' (Φ (rename some Q)) = eval x (rename some Q) := fun Q => (c ⟨_, Q, rfl⟩).trans (hψ _)
    have matrix_linear_eq_lem_9940 : ∀ P, ψ' (Φ P) = eval (fun o => ψ' (Φ (X o))) P := RingHom.congr_fun (ringHom_ext (f := ψ'.comp Φ.toRingHom)
      (g := eval fun o => ψ' (Φ (X o))) (fun c => by
        have := e2 (C c)
        rw [rename_C, eval_C] at this
        exact this.trans (eval_C c).symm) fun o => (eval_X (f := fun o => ψ' (Φ (X o))) o).symm)
    have := cont_eq_zero_lem (fun o => ψ' (Φ (X o))) (fun P z => by rw [← matrix_linear_eq_lem_9940, (pi P).2 z, map_zero])
      (funext fun i => by
        have := e2 (X i)
        rwa [rename_X, eval_X] at this)
    exact RingHom.ext (mvpoly_poly_ideal_mem_lem_34.forall.2 fun P => (matrix_linear_eq_lem_9940 P).trans ((congrArg (eval · P) this).trans (hψ P).symm))) (Φ (X none))
  rw [← hΦ]
  exact ⟨P, Q, fun z => q0 (Subtype.ext z), e⟩
theorem mvpoly_poly_ne_zero_lem_320 {u : A → Option κ → ℂ} [IsDomain (PolynomialRingsNs1660 Y (core_arithmetic_eq_lem_20546 k) u)] (all : ∀ T, ConvexMeasureGenNs T → (∀ i, ConvexMeasureNs736 Y (core_arithmetic_eq_lem_20546 k) u (X (some i)) ∈ T) → ∀ x, x ∈ T)
    (pt : ∀ R, ConvexMeasureNs736 Y (core_arithmetic_eq_lem_20546 k) u (rename some R) ≠ 0 → ∃ x ∈ ArtinGaloisNs2926 Y (core_arithmetic_eq_lem_20546 k) u, eval x (rename some R) ≠ 0 ∧ ∀ x' ∈ MatrixLinearNs332 Y (core_arithmetic_eq_lem_20546 k) u,
      x' ∘ some = x ∘ some → x' = x) : ∃ (i : ℕ) (P Q : MvPolynomial κ ℂ), P.IsHomogeneous (i + k) ∧ Q.IsHomogeneous i ∧
        (∃ y ∈ Y, eval (u y ∘ some) Q ≠ 0) ∧ ∀ y ∈ Y, u y none * eval (u y ∘ some) Q = eval (u y ∘ some) P := by
  obtain ⟨P, Q, q0, e⟩ := mvpoly_poly_ne_zero_lem_84 all pt
  have combinatoricsGraphDef_88 := mvpoly_poly_exists_lem_258 (Y := Y) (w := core_arithmetic_eq_lem_20546 k) (u := u) (ι := some) fun _ => rfl
  rw [← map_mul, ← sub_eq_zero, ← map_sub, surj_iff_of_mvpoly_poly_lem, map_sub, map_mul, sub_eq_zero, combinatoricsGraphDef_88, combinatoricsGraphDef_88] at e
  rw [Ne, surj_iff_of_mvpoly_poly_lem, combinatoricsGraphDef_88] at q0
  obtain ⟨i, -, y, hy⟩ := coeff_nat_deg_exists_of_mvpoly_poly_lem_2 Y 1 (u · ∘ some) Q q0
  rw [matrix_linear_prop_of_zmod_lem_10] at hy
  refine ⟨i, weightedHomogeneousComponent 1 (i + k) P, weightedHomogeneousComponent 1 i Q,
    weightedHomogeneousComponent_isWeightedHomogeneous (i + k) P, weightedHomogeneousComponent_isWeightedHomogeneous i Q,
    ⟨y, y.2, hy⟩, fun y m => ?_⟩
  have := congrArg (Polynomial.coeff · (i + k)) (congrFun e ⟨y, m⟩)
  beta_reduce at this
  rwa [Pi.mul_apply, poly_eq_of_mvpoly_lem_60 Y (core_arithmetic_eq_lem_20546 k) u (j := k) (isWeightedHomogeneous_X ℂ (core_arithmetic_eq_lem_20546 k) none), eval_X, mul_assoc,
    Polynomial.coeff_X_pow_mul, Polynomial.coeff_C_mul, matrix_linear_prop_of_zmod_lem_10, matrix_linear_prop_of_zmod_lem_10] at this
omit [Fintype κ] in
theorem matrix_linear_exists_of_mvpoly_poly_lem_86 {σ 𝔄 : Type} [CommRing 𝔄] [IsDomain 𝔄] [Algebra ℂ 𝔄] (Φ : MvPolynomial σ ℂ →ₐ[ℂ] 𝔄) (mvpoly_poly_ideal_mem_lem_34 : Function.Surjective Φ) (ι : κ → σ)
    (al : ∀ T, ConvexMeasureGenNs T → (∀ i, Φ (X (ι i)) ∈ T) → ∀ x, x ∈ T) {χ} (c : Φ χ ≠ 0) : ∃ h q, Φ (rename ι h) ≠ 0 ∧ Φ (rename ι h - χ * q) = 0 := by
  obtain ⟨⟨_, h, rfl⟩, h0, q, hq⟩ := (polynomial_rings_prop_lem_536 _ al (Φ.comp (rename ι)).range (fun i => ⟨⟨_, X i, rfl⟩, congrArg Φ (rename_X _ i)⟩)
    (Φ χ)).isAlgebraic.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero c)
  obtain ⟨q, rfl⟩ := mvpoly_poly_ideal_mem_lem_34 q
  exact ⟨h, q, fun e => h0 (Subtype.ext e), by rw [map_sub, map_mul]; exact sub_eq_zero.2 hq⟩
theorem matrix_linear_eq_of_matrix_lem_730 {τ : Type} [Fintype τ] {M : Matrix τ κ ℂ} (h : Int Y Set.univ k f fun y => M *ᵥ z y) : Int Y Set.univ k f z := by
  obtain ⟨P, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := h
  refine ⟨P.map (aeval (L fun p => M p.1 p.2)).toRingHom, p1.map _, fun m => ⟨?_, fun _ => trivial⟩, fun y m => ?_⟩
  · rw [p1.natDegree_map, Polynomial.coeff_map]
    exact polynomial_rings_eq_of_mvpoly_poly_lem_730 _ (p2 m).1
  · rw [Polynomial.eval₂_map]
    exact (congrArg (P.eval₂ · _) (RingHom.ext (mvpoly_poly_eq_lem_320 _ _))).trans (core_arithmetic_ne_zero_lem_70 y m)
theorem norm_le_lem_846 (h : Int Y Set.univ k f z) (n : ∀ y ∈ Y, z y ≠ 0) : ∃ C : ℝ, ∀ y ∈ Y, ‖f y‖ ≤ C * ‖z y‖ ^ k := by
  obtain ⟨P, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := h
  obtain ⟨C, c⟩ := PolynomialRingsNs1568.V.core_arithmetic_eq_lem_244 P p1 0
  obtain ⟨ε, e0, c⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 c
  refine ⟨C / ε ^ k, fun y m => ?_⟩
  have z0 := norm_pos_iff.2 (n y m)
  have l : ‖((ε / ‖z y‖ : ℝ) : ℂ)‖ = ε / ‖z y‖ := Complex.norm_of_nonneg (div_pos e0 z0).le
  have := c (x := ((ε / ‖z y‖ : ℝ) : ℂ) • z y) (by rw [mem_closedBall_zero_iff, norm_smul, l, div_mul_cancel₀ _ z0.ne']) _
    ((W.PolynomialRingsNs2178.nat_deg_eq_of_mvpoly_poly_lem_12 (RingHom.id ℂ) (fun m => (p2 m).1) _ (f y) (z y)).trans (mul_eq_zero_of_right _ (core_arithmetic_ne_zero_lem_70 y m)))
  rwa [norm_mul, norm_pow, l, div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos z0 k), ← le_div_iff₀' (pow_pos e0 k),
    ← div_mul_eq_mul_div] at this
omit [Fintype κ] in
theorem matrix_linear_prop_lem_304 {n : ℕ} {p : Fin n → MvPolynomial κ ℂ} (h : ∀ i, (p i).IsHomogeneous ((n - i) * k))
    (e : ∀ y ∈ Y, f y ^ n + ∑ i, eval (z y) (p i) * f y ^ (i : ℕ) = 0) : Int Y Set.univ k f z := by
  refine MatrixLinearNs1676.MatrixLinearNs2118.hint (Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt p)) fun y m l _ => ?_
  rw [← mul_zero ((l ^ k) ^ n), ← e y m, mul_add, Finset.mul_sum]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, mul_pow]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_856 (h i), mul_comm _ k, pow_mul, ← pow_sub_mul_pow (l ^ k) i.2.le]
  ring
end

variable {D : PolynomialRingsNs280} {M w r j d δ : ℕ} {z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ} {f g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} {β : Fin (deriv_eq_zero_lem D) → IsPolynomialRingsEqPred490 D.n ℂ} {cd : IsPolynomialRingsEqPred490 D.n ℝ → Fin (deriv_eq_zero_lem D) → ℂ}
variable (D M w z) in
structure MatrixLinearNs1250 : Prop where
  m0 : 0 < M
  abelian_heights_eq_lem_2914 : 3 ∣ M
  polynomial_rings_lt_lem_158 : 0 < w
  polynomial_rings_iff_lem_218 : ∀ i, D.ArtinGaloisNs1316 M w (z · i)
  ne : ∀ y ∈ D.X, z y ≠ 0
  IsMvpolyPolyCardExistsPred10 : ∀ k f, D.ArtinGaloisNs1316 M (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k
  sep : ∀ x ∈ D.X, ∀ x' ∈ D.X, MatrixLinearNs2372.ConvexMeasureNs1122 (z x) (z x') → ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, x' = arithmeticAction γ x
theorem MatrixLinearNs1250.ev (S : MatrixLinearNs1250 D M w z) {P : MvPolynomial (Fin r) ℂ} (h : P.IsHomogeneous j) : D.ArtinGaloisNs1316 M (w * j) fun y => eval (z y) P := by
  exact witt_subspace_eq_of_mvpoly_poly_lem_6 (wt := 1) (by simpa using S.polynomial_rings_iff_lem_218) h
theorem MatrixLinearNs1250.IsMatrixSumEqPred2 (S : MatrixLinearNs1250 D M w z) (hf : D.ArtinGaloisNs1316 M (w * j) f) : PolynomialRingsNs1568.K.PolynomialRingsNs2078 M w z (core_arithmetic_eq_lem_20546 j) (fun y o => o.elim (f y) (z y)) some := by
  exact ⟨fun o => by cases o; exacts [hf, by simpa using S.polynomial_rings_iff_lem_218 _], fun _ => rfl, fun _ _ => rfl⟩
variable (c : MatrixLinearNs1998 D β cd)
include c
theorem artin_galois_le_lem_3698 {a b : IsPolynomialRingsEqPred490 D.n ℝ → ℝ} (ha : ContinuousOn a D.X) (hb : ContinuousOn b D.X) (hg : D.ComplexAnalyticNs154 g) (matrixLinearDef_936 : ∃ y ∈ D.X, g y ≠ 0)
    (h : ∀ y ∈ D.X, g y ≠ 0 → a y ≤ b y) : ∀ y ∈ D.X, a y ≤ b y := by
  intro y m
  obtain ⟨x, x1, core_arithmetic_le_lem_5742⟩ := matrixLinearDef_936
  have o := c.op.mem_nhds (c.inv y m).1
  have t : ∀ a : IsPolynomialRingsEqPred490 D.n ℝ → ℝ, ContinuousOn a D.X → Tendsto (fun v => a (PolynomialRingsNs1568.IsConvexMeasureExistsPred2 D β v)) (𝓝 (cd y)) (𝓝 (a y)) := fun a ha =>
    ((ha.comp c.cp fun v q => (c.mem v q).1).continuousAt o).tendsto.mono_right (congrArg (fun x => 𝓝 (a x)) (c.inv y m).2).le
  refine le_of_tendsto_of_tendsto_of_frequently (t a ha) (t b hb) fun n => core_arithmetic_le_lem_5742 ?_
  rw [← (c.inv x x1).2]
  refine (c.matrix_linear_eq_lem_6810 hg).eqOn_zero_of_preconnected_of_eventuallyEq_zero c.IsNormLePred22.isPreconnected (c.inv y m).1 ?_ (c.inv x x1).1
  filter_upwards [n, o] with v a q
  exact by_contra fun e => a (h _ (c.mem v q).1 e)
theorem MatrixLinearNs1250.matrixLinearDef_1116 (S : MatrixLinearNs1250 D M w z) (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (h_step_hyp_5834 : CombinatoricsGraphNs1064.IsTensorLiouvilleIffPred8) (sum_le_lem_556 : MatrixLinearNs1676.IsDiffContNormExistsPred) {R 𝒟 : MvPolynomial (Fin r) ℂ} (hR : R.IsHomogeneous (δ + d))
    (h_step_hyp_27998 : 𝒟.IsHomogeneous δ) (d0 : ∃ y ∈ D.X, eval (z y) 𝒟 ≠ 0)
    (h : Int {y ∈ D.X | eval (z y) 𝒟 ≠ 0} Set.univ d (fun y => eval (z y) R / eval (z y) 𝒟) z) :
    ∃ φ, D.ArtinGaloisNs1316 M (w * d) φ ∧ ∀ y ∈ D.X, eval (z y) R = φ y * eval (z y) 𝒟 := by
  obtain ⟨C, hC⟩ := norm_le_lem_846 h fun y m => S.ne y m.1
  have a := S.ev hR
  have b := S.ev h_step_hyp_27998
  have submoduleDef_248 : ContinuousOn (fun y => C * ‖z y‖ ^ d) D.X :=
    continuousOn_const.mul ((continuousOn_pi.2 fun i => c.cont_eq_lem (S.polynomial_rings_iff_lem_218 i).1.1).norm.pow d)
  obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := sum_le_lem_556 _ _ _ _ c.op c.IsNormLePred22.isPreconnected (c.artin_galois_prop_lem_1672.1 a.1.1) (c.artin_galois_prop_lem_1672.1 b.1.1)
    (d0.elim fun y m => ⟨_, (c.inv y m.1).1, by rw [(c.inv y m.1).2]; exact m.2⟩) fun v m => ⟨_, by
      filter_upwards [((submoduleDef_248.comp c.cp fun v q => (c.mem v q).1).continuousAt (c.op.mem_nhds m)).eventually_lt continuousAt_const
        (lt_add_one _), c.op.mem_nhds m] with x l o
      exact (artin_galois_le_lem_3698 c (c.cont_eq_lem a.1.1).norm (submoduleDef_248.mul (c.cont_eq_lem b.1.1).norm) b.1.1 d0 (fun y m n => (div_le_iff₀ (norm_pos_iff.2 n)).1
        ((norm_div _ _).ge.trans (hC y ⟨m, n⟩))) _ (c.mem x o).1).trans (mul_le_mul_of_nonneg_right l.le (norm_nonneg _))⟩
  have e : ∀ y ∈ D.X, eval (z y) R = q (cd y) * eval (z y) 𝒟 := fun y m => by simpa only [(c.inv y m).2] using core_arithmetic_exists_lem_182 _ (c.inv y m).1
  have ho : D.ComplexAnalyticNs154 fun y => q (cd y) := c.artin_galois_prop_lem_1672.2 (witt_subspace_eq_lem_336.congr fun v m => by rw [(c.mem v m).2])
  have finrankDef_12 : (fun y => q (cd y)) ∈ D.IsNormAbsExistsPred8 := by
    choose K k hk using fun i => (S.polynomial_rings_iff_lem_218 i).1.2
    refine ⟨ho, |C| * (∑ i, |K i|) ^ d, (∑ i, k i) * d, fun y m => (artin_galois_le_lem_3698 c (c.cont_eq_lem ho).norm submoduleDef_248 b.1.1 d0 (fun y m n => by
      simpa only [e y m, mul_div_cancel_right₀ _ n] using hC y ⟨m, n⟩) y m).trans ?_⟩
    rw [pow_mul, mul_assoc, ← mul_pow]
    refine mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
      (hk i y m).trans (mul_le_mul ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |K i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i))) (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (Finset.single_le_sum
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))) (by positivity) (by positivity))) d) (by positivity) (abs_nonneg _)
  refine ⟨_, ⟨finrankDef_12, fun γ m y x => ?_⟩, e⟩
  have artinGaloisDef_260 := CoreArithmeticNs3740.MatrixLinearNs2322.polynomial_rings_eq_lem_90 ((MatrixLinearNs1676.MatrixLinearNs2118.polynomial_rings_prop_lem_952 S.m0 S.abelian_heights_eq_lem_2914).1 m)
  refine (div_eq_iff (pow_ne_zero _ (schemesCurvesDef_654 cn artinGaloisDef_260 x).1)).1 (sub_eq_zero.1 ((c.schemes_curves_eq_zero_of_diff_on_diff_lem ((CoreArithmeticNs3660 D).sub_mem (((h_step_hyp_5834 D).2.2 γ (w * d) _ artinGaloisDef_260).1 finrankDef_12) finrankDef_12).1
    b.1.1 fun y x => ?_).resolve_right (fun n => d0.elim fun y m => m.2 (n y m.1)) y x)) |>.trans (mul_comm _ _)
  have ideal_zmod_eventually_lem := (schemesCurvesDef_654 cn artinGaloisDef_260 x).1
  have e1 := e _ (polynomial_rings_mem_lem_578 artinGaloisDef_260 x)
  rw [show eval _ R = D.detDef_26 (CombinatoricsGraphNs1064.IsAbsPropPred2 D γ) y ^ _ * eval _ R from a.2 γ m y x, show eval _ 𝒟 = D.detDef_26 (CombinatoricsGraphNs1064.IsAbsPropPred2 D γ) y ^ _ * eval _ 𝒟 from
    b.2 γ m y x, e y x, mul_add, pow_add, mul_assoc, mul_left_comm (q _)] at e1
  simp only [Pi.sub_apply, CombinatoricsGraphNs1064.idealIdealDef]
  field_simp
  linear_combination -(mul_left_cancel₀ (pow_ne_zero _ ideal_zmod_eventually_lem) e1)
omit c in
theorem matrix_linear_eq_lem_2322 {r' k : ℕ} {u : _ → Option (Fin r) → ℂ} {θ : _ → Fin r' → ℂ} (IsMatrixSumEqPred2 : PolynomialRingsNs1568.K.PolynomialRingsNs2078 M w z (core_arithmetic_eq_lem_20546 j) u some) (polynomial_rings_lt_lem_158 : 0 < w)
    (it : ∀ k f, D.ArtinGaloisNs1316 M (w * k) f → Int D.X Set.univ k f z) (val_fld_632 : ∀ i, D.ArtinGaloisNs1316 M k (θ · i)) (T) (t : ConvexMeasureGenNs T)
    (s : ∀ i, ConvexMeasureNs736 D.X (Sum.elim (fun o => w * core_arithmetic_eq_lem_20546 j o) fun _ => k) (fun y => Sum.elim (u y) (θ y)) (X (.inl (some i))) ∈ T) (x) : x ∈ T := by
  have tensorLiouvilleDef_118 := isWeightedHomogeneous_X ℂ (Sum.elim (fun o : Option (Fin r) => w * core_arithmetic_eq_lem_20546 j o) fun _ : Fin r' => k)
  have x1 := fun i => tensorLiouvilleDef_118 (.inl (some i))
  simp only [Sum.elim_inl, IsMatrixSumEqPred2.one, mul_one] at x1
  refine gen T (fun o => ?_) x
  cases o with
  | inl o =>
    refine matrix_linear_mem_of_mvpoly_poly_lem_196 (a := w) (k := core_arithmetic_eq_lem_20546 j o) (g := fun i : Fin r => (X (Sum.inl (some i)) : MvPolynomial (Option (Fin r) ⊕ Fin r') ℂ))
      x1 ?_ ?_ t s
    · have := tensorLiouvilleDef_118 (.inl o)
      rwa [Sum.elim_inl] at this
    · simp only [eval_X, Sum.elim_inl, IsMatrixSumEqPred2.eq]
      exact it _ _ (IsMatrixSumEqPred2.polynomial_rings_iff_lem_218 o)
  | inr i =>
    refine witt_subspace_eq_lem_2496 t polynomial_rings_lt_lem_158 ?_
    rw [← map_pow (ConvexMeasureNs736 D.X _ _)]
    refine matrix_linear_mem_of_mvpoly_poly_lem_196 (a := w) (k := k) (g := fun i : Fin r => (X (Sum.inl (some i)) : MvPolynomial (Option (Fin r) ⊕ Fin r') ℂ))
      x1 ?_ ?_ t s
    · have := (tensorLiouvilleDef_118 (.inr i)).pow w
      rwa [Sum.elim_inr, smul_eq_mul] at this
    · simp only [map_pow, eval_X, Sum.elim_inl, Sum.elim_inr, IsMatrixSumEqPred2.eq]
      exact it _ _ (mvpoly_poly_weighted_homog_eq_lem_16 (val_fld_632 i) w)
theorem MatrixLinearNs1250.IsTensorLiouvilleLtPred (S : MatrixLinearNs1250 D M w z) (poly_prop_of_coeff_lem_4 : IsConvexMeasureEqPred2) (it : ∀ k f, D.ArtinGaloisNs1316 M (w * k) f → Int D.X Set.univ k f z) {u : _ → Option (Fin r) → ℂ}
    (IsMatrixSumEqPred2 : PolynomialRingsNs1568.K.PolynomialRingsNs2078 M w z (core_arithmetic_eq_lem_20546 j) u some) : ∃ h i, (∃ x ∈ ArtinGaloisNs2926 D.X (core_arithmetic_eq_lem_20546 j) u, eval (x ∘ some) h ≠ 0) ∧ ∀ x ∈ MatrixLinearNs332 D.X (core_arithmetic_eq_lem_20546 j) u,
      eval (x ∘ some) h ≠ 0 → x ∈ ArtinGaloisNs2926 D.X (core_arithmetic_eq_lem_20546 j) u ∧ x (some i) ≠ 0 := by
  obtain ⟨r', θ, 𝒯, b⟩ := poly_prop_of_coeff_lem_4 D M S.m0 S.abelian_heights_eq_lem_2914
  obtain ⟨k, linear_recurrence_eq_lem_476, hk⟩ := b.full
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero linear_recurrence_eq_lem_476.ne'
  have val_fld_632 : ∀ i, D.ArtinGaloisNs1316 M (k + 1) (θ · i) := fun i => by simpa using (hk 1 _).2 ⟨X i, isHomogeneous_X ℂ i, fun y _ => (eval_X i).symm⟩
  have := c.matrix_linear_prop_of_mvpoly_poly_lem_2 (k := 1) (wt := Sum.elim (fun o => w * core_arithmetic_eq_lem_20546 j o) fun _ => k + 1) (u := fun y => Sum.elim (u y) (θ y)) fun o => by
    rw [one_mul]
    cases o
    exacts [IsMatrixSumEqPred2.polynomial_rings_iff_lem_218 _, val_fld_632 _]
  have al := matrix_linear_eq_lem_2322 IsMatrixSumEqPred2 S.polynomial_rings_lt_lem_158 it val_fld_632
  obtain ⟨T, t1, t2⟩ := b.model.polynomial_rings_prop_of_mvpoly_poly_lem_412 _ mvpoly_poly_coeff_le_lem_62
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 (b.model.ne _ mvpoly_poly_coeff_le_lem_62)
  obtain ⟨i₁, hi₁⟩ := Function.ne_iff.1 (S.ne _ mvpoly_poly_coeff_le_lem_62)
  obtain ⟨h, q, h0, hq⟩ := matrix_linear_exists_of_mvpoly_poly_lem_86 (ConvexMeasureNs736 D.X (Sum.elim (fun o => w * core_arithmetic_eq_lem_20546 j o) fun _ => k + 1) fun y => Sum.elim (u y) (θ y)) surj_eq_lem_46
    (fun i => .inl (some i)) al (χ := X (.inl (some i₁)) * (X (.inr i₀) * ∏ i ∈ T, X (.inr i))) fun e => by
      have := cont_iff_lem.1 e _ ⟨_, mvpoly_poly_coeff_le_lem_62, 1, rfl⟩
      simp only [map_mul, map_prod, eval_X, one_pow, one_mul, Sum.elim_inl, Sum.elim_inr, IsMatrixSumEqPred2.eq] at this
      exact mul_ne_zero hi₁ (mul_ne_zero hi₀ t2) this
  rw [cont_iff_lem] at hq
  refine ⟨h, i₁, by_contra fun n => h0 (cont_iff_lem.2 ?_), fun x a e => ?_⟩
  · rintro _ ⟨y, m, l, rfl⟩
    rw [eval_rename]
    refine by_contra fun e => n ⟨_, ⟨y, m, l ^ w, rfl⟩, ?_⟩
    simp only [Function.comp_def, Sum.elim_inl, pow_mul l w] at e ⊢
    exact e
  have := up (Y := D.X) (w := Sum.elim (fun o => w * core_arithmetic_eq_lem_20546 j o) fun _ : Fin r' => k + 1) (u := fun y => Sum.elim (u y) (θ y))
    fun o : Option (Fin r) => (X (Sum.inl o) : MvPolynomial (Option (Fin r) ⊕ Fin r') ℂ)
  obtain ⟨v, v1, v2⟩ := this (fun T t s => al T t fun i => s (some i)) x fun F hF => a F (by
    rintro _ ⟨y, hy, l, rfl⟩
    obtain ⟨l, rfl⟩ := IsAlgClosed.exists_pow_nat_eq l S.polynomial_rings_lt_lem_158
    have := cont_iff_lem.1 hF _ ⟨y, hy, l, rfl⟩
    rw [sum_exists_of_mvpoly_poly_lem_4] at this
    simpa only [eval_X, Sum.elim_inl, pow_mul] using this)
  simp only [eval_X] at v2
  obtain rfl : v ∘ .inl = x := funext v2
  have e2 := v1 _ hq
  rw [map_sub, sub_eq_zero, eval_rename, show (v ∘ fun i => Sum.inl (some i)) = (v ∘ .inl) ∘ some from rfl] at e2
  have matrix_linear_eq_lem_9940 := e2.symm.trans_ne e
  simp only [map_mul, map_prod, eval_X, mul_ne_zero_iff] at matrix_linear_eq_lem_9940
  exact ⟨witt_subspace_mem_of_mvpoly_poly_lem_92 IsMatrixSumEqPred2 b.model (fun j f a => (hk j f).1 a) v1 matrix_linear_eq_lem_9940.1.1 (Function.ne_iff.2 ⟨i₀, matrix_linear_eq_lem_9940.1.2.1⟩) ⟨T, t1, matrix_linear_eq_lem_9940.1.2.2⟩, matrix_linear_eq_lem_9940.1.1⟩
theorem MatrixLinearNs1250.mvpoly_poly_exists_lem_200 (S : MatrixLinearNs1250 D M w z) (poly_prop_of_coeff_lem_4 : IsConvexMeasureEqPred2) (it : ∀ k f, D.ArtinGaloisNs1316 M (w * k) f → Int D.X Set.univ k f z) {u : _ → Option (Fin r) → ℂ}
    (IsMatrixSumEqPred2 : PolynomialRingsNs1568.K.PolynomialRingsNs2078 M w z (core_arithmetic_eq_lem_20546 j) u some) : ∃ (i : ℕ) (P Q : MvPolynomial (Fin r) ℂ), P.IsHomogeneous (i + j) ∧ Q.IsHomogeneous i ∧
      (∃ y ∈ D.X, eval (z y) Q ≠ 0) ∧ ∀ y ∈ D.X, u y none * eval (z y) Q = eval (z y) P := by
  simp only [show ∀ y, z y = u y ∘ some from fun y => funext fun i => (IsMatrixSumEqPred2.eq y i).symm]
  obtain ⟨h, i₁, ⟨x, x1, core_arithmetic_le_lem_5742⟩, hh⟩ := S.IsTensorLiouvilleLtPred c poly_prop_of_coeff_lem_4 it IsMatrixSumEqPred2
  have := c.matrix_linear_prop_of_mvpoly_poly_lem_2 IsMatrixSumEqPred2.polynomial_rings_iff_lem_218
  refine mvpoly_poly_ne_zero_lem_320 (fun T t s => gen T fun o => matrix_linear_mem_of_mvpoly_poly_lem_196 (a := 1) (k := core_arithmetic_eq_lem_20546 j o) (g := fun i => X (some i))
    (fun i => isWeightedHomogeneous_X ℂ (core_arithmetic_eq_lem_20546 j) (some i)) (by rw [one_mul]; exact isWeightedHomogeneous_X ℂ (core_arithmetic_eq_lem_20546 j) o)
    (by simpa only [eval_X, IsMatrixSumEqPred2.eq] using it _ _ (IsMatrixSumEqPred2.polynomial_rings_iff_lem_218 o)) t s) fun R abelianHeightsDef_526 => ?_
  obtain ⟨_, ⟨y, m, l, rfl⟩, e1⟩ : ∃ x ∈ ArtinGaloisNs2926 D.X (core_arithmetic_eq_lem_20546 j) u, eval x (rename some R * rename some h) ≠ 0 := by
    by_contra! n
    rw [← cont_iff_lem, map_mul] at n
    exact mul_ne_zero abelianHeightsDef_526 (fun e => core_arithmetic_le_lem_5742 (by rw [← eval_rename]; exact cont_iff_lem.1 e x x1)) n
  rw [map_mul, mul_ne_zero_iff] at e1
  refine ⟨_, ⟨y, m, l, rfl⟩, e1.1, fun x' a e => ?_⟩
  obtain ⟨⟨y', m', l', rfl⟩, n1⟩ := hh x' a (by rw [e, ← eval_rename]; exact e1.2)
  have matrix_linear_eq_lem_8308 := congrFun e
  simp only [Function.comp, IsMatrixSumEqPred2.one, IsMatrixSumEqPred2.eq, pow_one] at matrix_linear_eq_lem_8308 n1
  have polynomial_rings_not_lem_24 := mul_ne_zero_iff.1 ((matrix_linear_eq_lem_8308 i₁).symm.trans_ne n1)
  have convexMeasureDef_106 := left_ne_zero_of_mul n1
  obtain ⟨γ, a1, rfl⟩ := S.sep y m y' m' ⟨l / l', div_ne_zero polynomial_rings_not_lem_24.1 convexMeasureDef_106,
    funext fun i => by rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← matrix_linear_eq_lem_8308, mul_div_cancel_left₀ _ convexMeasureDef_106]⟩
  have core_arithmetic_eq_lem_18972 := matrix_linear_eq_lem_8308 i₁
  rw [show z _ i₁ = _ * z y i₁ from (S.polynomial_rings_iff_lem_218 i₁).2 γ a1 y m, ← mul_assoc, mul_left_inj' polynomial_rings_not_lem_24.2] at core_arithmetic_eq_lem_18972
  exact funext fun o => by rw [show u _ o = _ * u y o from (IsMatrixSumEqPred2.polynomial_rings_iff_lem_218 o).2 γ a1 y m, ← core_arithmetic_eq_lem_18972, mul_pow, pow_mul, mul_assoc]
theorem MatrixLinearNs1250.artin_galois_prop_of_mvpoly_poly_lem_186 (S : MatrixLinearNs1250 D M w z) (poly_prop_of_coeff_lem_4 : IsConvexMeasureEqPred2) (it : ∀ k f, D.ArtinGaloisNs1316 M (w * k) f → Int D.X Set.univ k f z) (hf : D.ArtinGaloisNs1316 M (w * j) f) :
    ∃ (i : ℕ) (P Q : MvPolynomial (Fin r) ℂ), P.IsHomogeneous (i + j) ∧ Q.IsHomogeneous i ∧ (∃ y ∈ D.X, eval (z y) Q ≠ 0) ∧
      ∀ y ∈ D.X, f y * eval (z y) Q = eval (z y) P := by
  simpa only [Option.elim_none] using S.mvpoly_poly_exists_lem_200 c poly_prop_of_coeff_lem_4 it (S.IsMatrixSumEqPred2 hf)

end PureShimuraBounds.PolynomialRingsNs1402.MatrixLinearNs2700
