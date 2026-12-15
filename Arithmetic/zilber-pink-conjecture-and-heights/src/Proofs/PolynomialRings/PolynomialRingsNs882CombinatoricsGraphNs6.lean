import Proofs.PolynomialRings.PolynomialRingsNs882MatrixLinearMvpoly
import Proofs.CoreArithmetic.PolynomialRingsNs1402MonoEq66
import Proofs.PolynomialRings.KCoreArithmeticExists

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
namespace PureShimuraBounds.PolynomialRingsNs1402.PolynomialRingsNs882
open PureShimura PureShimuraBounds.K Matrix MvPolynomial
open CoreArithmeticNs3740.J (matrix_linear_lt_lem_86 polynomial_rings_prop_lem_952)
variable {D : PolynomialRingsNs280} {κ : Type} [Fintype κ] {F : ℕ → ℕ} {M w r j k R B Z : ℕ} (lv : PureShimura.F.CanonicalHeights) (poly_prop_of_coeff_lem_4 : IsConvexMeasureEqPred2) (it : AbelianHeightsNs16.CoreArithmeticNs1416) (ho : AbelianHeightsNs16.IsAnalyticContNormExistsPred)

theorem CombinatoricsGraphNs6 (g : PolynomialRingsNs712 F) (h : k ≤ A 1 B) : k ≤ F B := h.trans ((core_arithmetic_le_lem_4240 (by omega) B).trans (g.le B))
theorem primeDef_258 (g : PolynomialRingsNs712 F) (s : ArtinGaloisNs818 D B) (m : ConvexMeasureSitesNs M B) : M ^ D.n ^ 2 ≤ F B :=
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 s.1) M 0 := ⟨m.2.2⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 s.1) D.n 0 := ⟨s.2.1.1⟩
  CombinatoricsGraphNs6 g (polynomial_rings_le_of_abs_lem_2 s.1 _)
include lv
theorem core_arithmetic_eq_lem_9302 (g : PolynomialRingsNs712 F) (q : CoreArithmeticNs842 F D R) (b : R ≤ B) (m : ConvexMeasureSitesNs M B) (l : k ≤ F B) {u} (h : D.ArtinGaloisNs1316 M k u) :
    (∀ y, CoreArithmeticNs782 D (F (F B)) y → u y = 0) → ∀ y ∈ D.X, u y = 0 :=
  q.core_arithmetic_eq_lem_9302 (F B) (b.trans (abs_eq_lem_1510 g B)) _ k l u (core_arithmetic_le_lem_1238 (polynomial_rings_prop_lem_952 lv m.1) (primeDef_258 g (matrix_linear_eq_lem_12628 q.sd b) m)) (matrix_linear_lt_lem_86 h)
include poly_prop_of_coeff_lem_4 it ho
theorem polynomial_rings_prop_of_card_lem_26 {η : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ} {f : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} {𝒞 : IsPolynomialRingsEqPred490 D.n ℝ → Prop} (p : 0 < M) (z : ContainsSpecialLinear Z)
    (l : r ≤ Z ∧ j ≤ Z ∧ Fintype.card κ ≤ Z) (W : AbelianHeightsNs16.ConvexMeasureNs1494 D M η w) (m : ∀ i, D.ArtinGaloisNs1316 M (w * j) (f · i)) (d : AbelianHeightsNs490 D (w * j) f)
    (s : ∀ k ≤ w * j + w * j, ∀ u, D.ArtinGaloisNs1316 M k u → (∀ y, 𝒞 y → u y = 0) → ∀ y ∈ D.X, u y = 0)
    (v : ∀ y, 𝒞 y → y ∈ D.X ∧ PolynomialRingsNs402 Z (η y) ∧ PolynomialRingsNs402 Z (f y)) : CoreArithmeticNs1462 D (PolynomialRingsNs410 (A 4 Z)) j η f := by
  classical
  obtain ⟨y₀, c₀⟩ : ∃ y, 𝒞 y := by_contra fun n => one_ne_zero (s 0 (Nat.zero_le _) (fun _ => 1) ⟨AbelianHeightsNs16.mvpoly_poly_mem_lem_186 1, fun _ _ _ _ => by simp⟩
    (fun y c => absurd ⟨y, c⟩ n) _ (mem_connectedComponentIn D.mem))
  obtain ⟨i₀, n₀⟩ := Function.ne_iff.1 (v y₀ c₀).2.2.1
  choose σ h_step_hyp_7516 σ1 using fun y : {y // 𝒞 y} => (v y y.2).2.1.2
  choose τ h_lt_hyp_930 h_le_hyp_8912 using fun y : {y // 𝒞 y} => (v y y.2).2.2.2
  choose P PolynomialRingsNs244 BinaryPolynomial using fun i => (W.2 j _).1 (m i)
  obtain ⟨x, hx⟩ : ∃ x : {y // 𝒞 y} → Fin r → ℂ, ∀ y, x y = fun i => σ y * η y i := ⟨_, fun _ => rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : {y // 𝒞 y} → κ → ℂ, ∀ y i, u y i = τ y * f y i := ⟨_, fun _ _ => rfl⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 z) r 0 := ⟨l.1⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 z) j 0 := ⟨l.2.1⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 z) (Fintype.card κ) 0 := ⟨l.2.2⟩
  have : ∀ y, LinearRecurrenceNs138 ℂ (witt_subspace_le_lem_560 z) (x y) 0 := fun y => ⟨fun i => by rw [hx]; exact σ1 y i.1⟩
  have : ∀ y i, LinearRecurrenceNs138 ℂ (witt_subspace_le_lem_560 z) (u y i) 0 := fun y i => ⟨fun _ => by rw [hu]; exact h_le_hyp_8912 y i⟩
  have supp_coeff_eq_lem_16 : IsArtinGaloisEqPred1512 (A 1 Z) fun c : Unit × (κ → CoreArithmeticNs2062 (Fin r) j → ℂ) =>
      (∀ i (μ : {μ : CoreArithmeticNs2062 (Fin r) j // Finsupp.weight 1 (mvpolyPolyDef_182 μ) ≠ j}), c.2 i μ.1 = 0) ∧
      (∀ y i i', eval (x y) (combinatorics_graph_eq_lem_5482 (c.2 i)) * u y i' = eval (x y) (combinatorics_graph_eq_lem_5482 (c.2 i')) * u y i) ∧ eval (x ⟨y₀, c₀⟩) (combinatorics_graph_eq_lem_5482 (c.2 i₀)) ≠ 0 := polynomial_rings_prop_of_abs_lem_6 z
  have cc : diff_deriv_eq_lem ℂ (κ → CoreArithmeticNs2062 (Fin r) j → ℂ) ≤ A 1 Z := polynomial_rings_le_of_abs_lem_2 z _
  have e0 : ∀ y i, eval (x y) (combinatorics_graph_eq_lem_5482 fun μ : CoreArithmeticNs2062 (Fin r) j => (P i).coeff (mvpolyPolyDef_182 μ)) = σ y ^ j * f y i := fun y i => by
    rw [mvpoly_poly_coeff_mem_lem_2 (PolynomialRingsNs244 i).totalDegree_le, hx, hom (PolynomialRingsNs244 i), ← BinaryPolynomial i y (v y y.2).1]
  obtain ⟨c, ⟨c1, c2, matrix_linear_eq_lem_12938⟩, combinatoricsGraphDef_634⟩ := (CoreArithmeticNs186.polynomial_rings_eq_lem_1386 Unit _ (A 1 Z) ((coreArithmeticDef_2880 z).abs_lt_lem_418 1) (Nat.zero_le _) cc _ supp_coeff_eq_lem_16 () () (fun i μ => (P i).coeff (mvpolyPolyDef_182 μ))
    ⟨fun i μ => by_contra fun n => μ.2 (PolynomialRingsNs244 i n), fun y i i' => by simp only [e0, hu]; ring,
      (e0 _ _).trans_ne (mul_ne_zero (pow_ne_zero _ (h_step_hyp_7516 _)) n₀)⟩).1
  rw [mono_eq_lem_66] at combinatoricsGraphDef_634
  have al : IsArtinGaloisEqPred1018 ℂ (A 1 (A 3 Z)) c := CoreArithmeticNs186.artin_galois_ne_zero_of_mvpoly_poly_lem_36.1 Unit _ _ ((coreArithmeticDef_2880 z).abs_lt_lem_418 3) (Nat.zero_le _) (cc.trans (core_arithmetic_le_lem_4240 (by omega) Z)) _ _ (·.elim) combinatoricsGraphDef_634
  rw [mono_eq_lem_66] at al
  have hm : ∀ i, (combinatorics_graph_eq_lem_5482 (c i)).IsHomogeneous j := fun i μ n => by
    obtain ⟨μ, rfl⟩ : μ ∈ Set.range mvpolyPolyDef_182 := by_contra fun q => n (mvpoly_poly_coeff_eq_zero_lem_10 _ q)
    exact by_contra fun q => n ((coeff_eq_zero_lem_318 _ _).trans (c1 i ⟨μ, q⟩))
  have fa := fun i => (W.2 j fun y => eval (η y) (combinatorics_graph_eq_lem_5482 (c i))).2 ⟨_, hm i, fun _ _ => rfl⟩
  obtain ⟨t, ht⟩ := polynomial_rings_mem_lem_96 lv poly_prop_of_coeff_lem_4 it ho (a := fun y i => eval (η y) (combinatorics_graph_eq_lem_5482 (c i))) (polynomial_rings_prop_lem_952 lv p) (fun i => ⟨matrix_linear_lt_lem_86 (fa i), matrix_linear_lt_lem_86 (m i)⟩) d
    fun y q i i' => sub_eq_zero.1 (s _ le_rfl (fun y => eval (η y) (combinatorics_graph_eq_lem_5482 (c i)) * f y i' - eval (η y) (combinatorics_graph_eq_lem_5482 (c i')) * f y i)
      ⟨(AbelianHeightsNs16.finrankDef_12 D).sub_mem ((AbelianHeightsNs16.finrankDef_12 D).mul_mem (fa i).1 (m i').1) ((AbelianHeightsNs16.finrankDef_12 D).mul_mem (fa i').1 (m i).1), fun γ g y q =>
        (congrArg₂ (· - ·) (congrArg₂ (· * ·) ((fa i).2 γ g y q) ((m i').2 γ g y q))
          (congrArg₂ (· * ·) ((fa i').2 γ g y q) ((m i).2 γ g y q))).trans (by ring)⟩ (fun y e => by
        have := c2 ⟨y, e⟩ i i'
        simp only [hx, hom (hm _), hu] at this
        exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero j (h_step_hyp_7516 ⟨y, e⟩)) (h_lt_hyp_930 ⟨y, e⟩)) (by linear_combination this)) y q)
  have t0 : t ≠ 0 := fun e => matrix_linear_eq_lem_12938 (by
    simp only [hx, hom (hm _)]
    exact mul_eq_zero_of_right _ ((congrFun (ht y₀ (v y₀ c₀).1) i₀).trans (mul_eq_zero_of_left e _)))
  exact ⟨t⁻¹, fun i => combinatorics_graph_eq_lem_5482 (c i), inv_ne_zero t0, fun i => ⟨hm i, (polynomial_rings_mem_of_card_lem_2 (fun μ => al (i, μ, ())) ((polynomial_rings_le_of_abs_lem_2 z _).trans (core_arithmetic_le_lem_4240 (by omega) Z))).2,
    fun y q => (eq_inv_mul_iff_mul_eq₀ t0).2 (congrFun (ht y q) i).symm⟩⟩
theorem artin_galois_prop_lem_2328 (g : PolynomialRingsNs712 F) : IsCardLePred126 F := fun D R q B b M w r η j κ _ f m l u v polynomial_rings_iff_lem_218 d v' => by
  have z : ContainsSpecialLinear B := le_trans q.sd.1 b
  have a : B ≤ F (F B) := (abs_eq_lem_1510 g _).trans (abs_eq_lem_1510 g _)
  have a' := a.trans (abs_eq_lem_1510 g _)
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 z) w 0 := ⟨le_trans (by omega) l⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 z) j 0 := ⟨le_trans (by omega) l⟩
  exact (polynomial_rings_prop_of_card_lem_26 lv poly_prop_of_coeff_lem_4 it ho m.1 (le_trans z a') (by omega) u.2 polynomial_rings_iff_lem_218 d (fun k e _ => core_arithmetic_eq_lem_9302 lv g q b m (e.trans (CombinatoricsGraphNs6 g (polynomial_rings_le_of_abs_lem_2 z _))))
    fun y c => ⟨c.1.1, v _ a y c, v' _ a y c⟩).mono fun _ h =>
      matrix_linear_le_lem_554 h (((core_arithmetic_le_lem_4240 (by omega) _).trans (g.le _)).trans (polynomial_rings_le_lem_860 g (j := 4) (k := 9) (by omega) B))

end PureShimuraBounds.PolynomialRingsNs1402.PolynomialRingsNs882
