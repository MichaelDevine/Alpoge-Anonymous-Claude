import Proofs.ArtinGalois.MatrixLinearNs748ExpNormEq

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs748
open Matrix Complex NumberField OptimalSubvarieties.MatrixLinearNs1842
open MatrixLinearNs790 (artinGaloisDef_26 matrixNormSumDef artinGaloisDef_98 matrix_linear_exists_lem SchemesCurvesNs116 CoreArithmeticNs1748 MatrixLinearNs2040 Std IsSumMatrixExistsPred det_eq_lem_278 IsRat matrixMatrixDef_106 submoduleMatrixMatrixDef_2 InjTypeclass ConvexMeasurePermNs zmodZmodDef)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {θ : (ι → ℝ) → ℂ}

theorem artin_galois_prop_of_card_lem_60 (witt_subspace_eq_lem_336 : CoreArithmeticNs1878) (k : AlgClosureLoc10) [NumberField k] {T R C : Type} [AddCommGroup T] [Finite T] [Fintype R] [Finite C]
    (S₀ : AddSubgroup T) (w : T) (n ν ρ : ℕ) (π : C → T) (Φ : R → C → ℂ) (η ε : ℝ) (y : Fin (2 * ρ + 1) → R)
    (h1 : 2 ^ n • w ∈ S₀) (h2 : Nat.card {x : T // 2 • x = 0} ≤ ν) (val_fld_3528 : 0 ≤ η) (ε0 : 0 < ε)
    (h3 : ∀ b, PolynomialRingsNs410 (Φ · b) ∧ (Φ · b) ≠ 0 ∧ absDef_560 (Φ · b) ≤ η)
    (h4 : ∀ σ, SchemesCurvesNs450 k σ → ∃ φ : T ≃ₗ[ℤ] T, (∀ x ∈ S₀, φ x ∈ S₀) ∧ ∃ (p : R ≃ R) (f : C ≃ C), ∀ b, π (f b) = φ (π b) ∧
      ∃ c, ∀ a, σ (Φ a b) = c * Φ (p a) (f b))
    (h5 : ∀ (a : Fin (2 * ρ + 1) → R) (ξ : Fin (2 * ρ + 1) → ℂ) (b : C) (j : ℤ),
      (∀ b', π b' - (π b - j • w) ∈ S₀ → ∑ i, ξ i * Φ (a i) b' = 0) →
        ‖∑ i, ξ i * Φ (a i) b‖ ≤ ε * ((∑ i, ‖ξ i‖) * ⨆ a, ‖Φ a b‖))
    (core_arithmetic_eq_lem_23628 : ∃ P : Finset C, P.card ≤ ρ ∧ ∀ b, π b ∈ S₀ → ∃ p ∈ P, ∃ c : ℂ, ∀ i, Φ (y i) b = c * Φ (y i) p)
    (h7 : 2 * ν * Module.finrank ℚ k * (η + Real.log (2 * ρ + 1)) < -Real.log ε) :
    ∃ ξ : Fin (2 * ρ + 1) → ℂ, ξ ≠ 0 ∧ ∀ b (j : ℤ), π b - j • w ∈ S₀ → ∑ i, ξ i * Φ (y i) b = 0 := by
  obtain ⟨K, _, _, le, hK, ex⟩ := MatrixLinearNs790.polynomial_rings_eq_lem_3572 k (Set.range fun p : R × C => Φ p.1 p.2) (Set.finite_range _) (by
    rintro _ ⟨p, rfl⟩
    exact ((h3 p.2).1 p.1).isIntegral)
  have : NumberField K := {}
  obtain ⟨Ψ, rfl⟩ : ∃ Ψ : R → C → K, Φ = fun a b => (Ψ a b : ℂ) := ⟨fun a b => ⟨_, hK ⟨(a, b), rfl⟩⟩, rfl⟩
  have : Finite (T ≃ₗ[ℤ] T) := DFunLike.finite _
  obtain ⟨G, hG, derivSumDef_2⟩ := finrank_card_le_of_galois_lem k K le (A := T ≃ₗ[ℤ] T) ⟨⟨{γ | (∀ x ∈ S₀, γ.2 x ∈ S₀) ∧ ∃ (p : R ≃ R) (f : C ≃ C),
      ∀ b, π (f b) = γ.2 (π b) ∧ ∃ c, c ≠ 0 ∧ ∀ a, γ.1 (Ψ a b) = c * Ψ (p a) (f b)}, by
      rintro γ δ ⟨a1, p, f, a2⟩ ⟨mvpoly_poly_eq_lem_1986, q, e, polynomial_rings_eq_lem_4406⟩
      refine ⟨fun x hx => a1 _ (mvpoly_poly_eq_lem_1986 x hx), q.trans p, e.trans f, fun b => ⟨(a2 _).1.trans (congrArg _ (polynomial_rings_eq_lem_4406 b).1), ?_⟩⟩
      obtain ⟨c, c0, hc⟩ := (a2 (e b)).2
      obtain ⟨d, d0, hd⟩ := (polynomial_rings_eq_lem_4406 b).2
      exact ⟨γ.1 d * c, mul_ne_zero ((map_ne_zero _).2 d0) c0, fun a =>
        (congrArg γ.1 (hd a)).trans (by rw [map_mul, hc, mul_assoc]; rfl)⟩⟩,
      fun _ h => h, .refl _, .refl _, fun b => ⟨rfl, 1, one_ne_zero, fun a => (one_mul _).symm⟩⟩ fun σ hσ => by
    obtain ⟨σ', e⟩ := ex σ
    obtain ⟨φ, a1, p, f, a2⟩ := h4 σ' fun x hx => (e ⟨x, le hx⟩).trans (congrArg _ (hσ _ hx))
    refine ⟨φ, a1, p, f, fun b => ⟨(a2 b).1, ?_⟩⟩
    obtain ⟨c, hc⟩ := (a2 b).2
    obtain ⟨a, ha⟩ := Function.ne_iff.1 (h3 b).2.1
    have := mul_ne_zero_iff.1 (hc a ▸ (map_ne_zero σ').2 ha)
    obtain ⟨c, rfl⟩ : ∃ d : K, d = c := ⟨σ (Ψ a b) / Ψ (p a) (f b), by
      rw [IntermediateField.coe_div, ← e, hc, mul_div_cancel_right₀ _ this.2]⟩
    exact ⟨c, fun h => this.1 (congrArg _ h), fun a => Subtype.ext ((e _).symm.trans (hc a))⟩
  let := DistribMulAction.compHom T ((MonoidHom.snd _ _).comp G.subtype)
  refine witt_subspace_eq_lem_336 K T G R C _ S₀ w n ν _ ρ π Ψ η ε y (fun γ => (hG γ γ.2).1) h1 h2 derivSumDef_2 val_fld_3528 ε0 (fun b => (h3 b).2.2)
    (fun γ => ?_) h5 core_arithmetic_eq_lem_23628 h7
  obtain ⟨-, p, f, h⟩ := hG γ γ.2
  choose h c c0 hc using h
  exact ⟨p, f, fun b => c b, fun b => ⟨fun e => c0 b (Subtype.ext e), h b, fun a => congrArg Subtype.val (hc b a)⟩⟩

def tensor_liouville_eq_lem_910 (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (N : ℕ) (a x : ι → ZMod (2 * N ^ 2)) : (ι → ℝ) → ℂ :=
  SchemesCurvesNs116 E (matrix_linear_exists_lem N fun i => (x i).val) (SchemesCurvesNs116 E (matrix_linear_exists_lem N fun i => (a i).val) θ)

omit [Fintype ι] [DecidableEq ι] in
theorem combinatorics_graph_exists_of_prime_zmod_lem {N : ℕ} (h : 0 < N) (x : ι → ZMod (2 * N ^ 2)) : zmodZmodDef N (fun i => (x i).val) = x := by
  have : NeZero (2 * N ^ 2) := ⟨by positivity⟩
  ext i
  simp [zmodZmodDef]

def matrixLinearDef_284 (N : ℕ) : (ι → ℤ) →+ ι → ZMod (2 * N ^ 2) := (Int.castAddHom _).compLeft ι

theorem artin_galois_eq_lem_3160 (T : CoreArithmeticNs1748 E J θ) {N : ℕ} (h : 0 < N) (a x : ι → ℤ) :
    tensor_liouville_eq_lem_910 E θ N (matrixLinearDef_284 N a) (matrixLinearDef_284 N x) = SchemesCurvesNs116 E (matrix_linear_exists_lem N x) (SchemesCurvesNs116 E (matrix_linear_exists_lem N a) θ) := by
  rw [tensor_liouville_eq_lem_910, core_arithmetic_eq_of_matrix_lem_796, core_arithmetic_eq_of_matrix_lem_796, ← artin_galois_lt_lem_932, ← artin_galois_lt_lem_932, artin_galois_eq_lem_6888 h (a' := a) (b' := x) (combinatorics_graph_exists_of_prime_zmod_lem h (matrixLinearDef_284 N a)) (combinatorics_graph_exists_of_prime_zmod_lem h (matrixLinearDef_284 N x)),
    artin_galois_eq_lem_6438 T h (a' := x + a) (((matrixLinearDef_284 N).map_add _ _).trans ((congrArg₂ _ (combinatorics_graph_exists_of_prime_zmod_lem h (matrixLinearDef_284 N x)) (combinatorics_graph_exists_of_prime_zmod_lem h (matrixLinearDef_284 N a))).trans
      ((matrixLinearDef_284 N).map_add x a).symm))]

theorem artin_galois_exists_lem_918 (T : CoreArithmeticNs1748 E J θ) {N : ℕ} (h : 0 < N) {σ : ℂ ≃+* ℂ} {u w c} (H : IsMatrixExistsPred38 E θ N σ u w c) (j : ℤ) (x : ι → ℤ) :
    ∃ s, ∀ a, σ (tensor_liouville_eq_lem_910 E θ N (matrixLinearDef_284 N a) (matrixLinearDef_284 N x) (((j : ℝ) / N) • w)) =
      s * tensor_liouville_eq_lem_910 E θ N (matrixLinearDef_284 N (u *ᵥ a)) (matrixLinearDef_284 N (j • c + u *ᵥ x)) (((j : ℝ) / N) • w) := by
  obtain ⟨s, hs⟩ := H.1 j
  refine ⟨s * (MatrixLinearNs790.complexAnalyticDef_42 (artinGaloisDef_26 E (matrix_linear_exists_lem N (u *ᵥ x)) (matrix_linear_exists_lem N (j • c)) / 2) / MatrixLinearNs790.complexAnalyticDef_42 (artinGaloisDef_26 E (matrix_linear_exists_lem N (j • c)) (((j : ℝ) / N) • w) / 2)), fun a => ?_⟩
  have e := congrFun (core_arithmetic_eq_of_matrix_lem_796 (E := E) (matrix_linear_exists_lem N (j • c)) (matrix_linear_exists_lem N (u *ᵥ x)) (SchemesCurvesNs116 E (matrix_linear_exists_lem N (u *ᵥ a)) θ)) (((j : ℝ) / N) • w)
  rw [SchemesCurvesNs116, core_arithmetic_eq_of_matrix_lem_796, ← artin_galois_lt_lem_932, ← artin_galois_lt_lem_932, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at e
  rw [artin_galois_eq_lem_3160 T h, artin_galois_eq_lem_3160 T h, core_arithmetic_eq_of_matrix_lem_796, ← artin_galois_lt_lem_932, Pi.smul_apply, smul_eq_mul, map_mul, artin_galois_eq_lem_4760 H, hs, mulVec_add, smul_add,
    show ((j : ℝ) / N) • artinGaloisDef_98 c = matrix_linear_exists_lem N (j • c) from funext fun i => by simp [matrix_linear_exists_lem, artinGaloisDef_98]; ring, mul_left_comm, mul_assoc,
    div_mul_eq_mul_div, ← e, mul_div_cancel_left₀ _ (tensor_liouville_ne_zero_lem_10 _)]

theorem complex_analytic_eq_of_inj_lem (T : CoreArithmeticNs1748 E J θ) {N : ℕ} (h : 0 < N) {σ : ℂ ≃+* ℂ} {u w c} (H : IsMatrixExistsPred38 E θ N σ u w c) :
    ∃ U : (ι → ZMod (2 * N ^ 2)) ≃ₗ[ZMod (2 * N ^ 2)] ι → ZMod (2 * N ^ 2), ∀ a, U (matrixLinearDef_284 N a) = matrixLinearDef_284 N (u *ᵥ a) := by
  obtain ⟨x, y, e⟩ := (MatrixLinearNs790.polynomial_rings_eq_lem_1542 ι E 0 σ u N h).2 T.matrix_linear_eq_of_mvpoly_poly_lem_274.threeSiteGhzOrWittVar ⟨⟨0, 0, fun a => by simp⟩, artin_galois_eq_lem_4760 H⟩
  have : IsUnit ((Int.castRingHom (ZMod (2 * N ^ 2))).mapMatrix u).det := by
    refine .of_mul_eq_one_right (x : ZMod _) ?_
    have z : ((2 * (N : ℤ) ^ 2 : ℤ) : ZMod (2 * N ^ 2)) = 0 := by exact_mod_cast ZMod.natCast_self (2 * N ^ 2)
    rw [← RingHom.map_det, ← Int.cast_one, ← e, Int.cast_add, Int.cast_mul, Int.cast_mul y, z, mul_zero, add_zero]
    rfl
  exact ⟨toLinearEquiv' _ (invertibleOfIsUnitDet _ this), fun a => funext fun i =>
    (RingHom.map_mulVec (Int.castRingHom _) u a i).symm⟩

omit [DecidableEq ι] in
theorem polynomial_rings_le_lem_1046 (y p : ι → ℝ) (f : (ι → ℝ) → ℂ) : SchemesCurvesNs116 E y f p = MatrixLinearNs790.complexAnalyticDef_42 (artinGaloisDef_26 E y p / 2) * f (p + y) := rfl

theorem core_arithmetic_exists_lem_182 (h1 : AbelianHeightsNs24) (p1 : PolynomialRingsNs244) (witt_subspace_eq_lem_336 : CoreArithmeticNs1878) : IsValProdExistsPred := by
  refine fun ι _ _ => ⟨12 * 2 ^ Fintype.card (Option ι) + 2, fun E J θ k _ η N' R w => ?_⟩
  rw [show 4 * R + 3 = 2 * (2 * R + 1) + 1 by ring]
  intro y T MatrixLinearNs996 h_norm_le_hyp_56 hw G A lo num n
  obtain ⟨N, hN⟩ : ∃ N, N = 2 ^ n * N' := ⟨_, rfl⟩
  have n0 : 0 < N := hN ▸ by positivity
  have : NeZero (2 * N ^ 2) := ⟨by positivity⟩
  have sj : ∀ {P : (ι → ZMod (2 * N ^ 2)) → Prop}, (∀ x, P (matrixLinearDef_284 N x)) → ∀ x, P x := fun h x => combinatorics_graph_exists_of_prime_zmod_lem n0 x ▸ h _
  have artin_galois_eq_lem_2998 : ∀ j : ℤ, j ∈ Finset.Icc (-(R * 2 ^ n : ℤ)) (R * 2 ^ n) ↔ |(j : ℝ) / 2 ^ n| ≤ R := fun j => by
    rw [Finset.mem_Icc, ← abs_le, abs_div, div_le_iff₀ (by positivity), abs_of_pos (a := (2 : ℝ) ^ n) (by positivity)]
    norm_cast
  replace A : ∀ j : Finset.Icc (-(R * 2 ^ n : ℤ)) (R * 2 ^ n), WittSubspaceNs1056 (core_arithmetic_eq_lem_154 E θ N (((j : ℝ) / 2 ^ n) • w)) ∧
      absDef_560 (core_arithmetic_eq_lem_154 E θ N (((j : ℝ) / 2 ^ n) • w)) ≤ η := fun j => by
    have := A N n0 (hN ▸ dvd_mul_left _ _) (j / 2 ^ n) (by exact_mod_cast (artin_galois_eq_lem_2998 j).1 j.2)
    exact_mod_cast this
  choose t t0 ht using fun j => (artin_galois_ne_zero_lem_50 (A j).1).2
  have f1 : ∀ a : ι → ℤ, matrix_linear_exists_lem N (2 ^ n • a) = matrix_linear_exists_lem N' a := fun a => hN ▸ matrix_linear_ne_lem_118 (by positivity) N' a
  have f2 : ∀ a : ι → ℤ, matrix_linear_exists_lem N (N • a) = artinGaloisDef_98 a := artin_galois_eq_lem_4228 n0
  have mvpoly_poly_eq_lem_1152 : ∀ x a p, ‖tensor_liouville_eq_lem_910 E θ N (matrixLinearDef_284 N (2 ^ n • a - x)) (matrixLinearDef_284 N x) p‖ = ‖SchemesCurvesNs116 E (matrix_linear_exists_lem N' a) θ p‖ := fun x a p => by
    rw [artin_galois_eq_lem_3160 T n0, core_arithmetic_eq_of_matrix_lem_796, ← artin_galois_lt_lem_932, add_sub_cancel, f1, Pi.smul_apply, norm_smul, exp_norm_eq_lem_42, one_mul]
  let ψ : ℤ × (ι → ℤ) →+ ZMod (2 * N ^ 2) × (ι → ZMod (2 * N ^ 2)) :=
    .prodMap (2 ^ n • Int.castAddHom _) (N • N' • matrixLinearDef_284 N)
  have hψ : ∀ i z, ψ (i, z) = (((2 ^ n * i : ℤ) : ZMod _), matrixLinearDef_284 N (N • N' • z)) := fun i z =>
    Prod.ext (by simp [ψ]) (by rw [map_nsmul, map_nsmul]; rfl)
  clear_value ψ
  refine (artin_galois_prop_of_card_lem_60 witt_subspace_eq_lem_336 k ψ.range (1, 0) n (2 ^ Fintype.card (Option ι)) (2 * R + 1)
    (fun b : Finset.Icc (-(R * 2 ^ n : ℤ)) (R * 2 ^ n) × _ => ((b.1 : ℤ), b.2))
    (fun a b => t b.1 * tensor_liouville_eq_lem_910 E θ N a b.2 (((b.1 : ℝ) / 2 ^ n) • w)) η (Real.exp (η - R / 2)) (fun i => matrixLinearDef_284 N (2 ^ n • y i))
    ⟨(1, 0), by clear * - hψ; simp [hψ]⟩ ?_ (by linarith) (Real.exp_pos _) (fun ⟨j, x⟩ => ?_) (fun σ hσ => ?_) (fun a ξ ⟨j₀, x⟩ j h => ?_)
    ?_ ?_).imp fun ξ ⟨h_step_hyp_62758, H⟩ => ⟨h_step_hyp_62758, fun j hj a => ?_⟩
  rotate_right
  · have := H (⟨j, Finset.mem_Icc.2 (abs_le.1 hj)⟩, matrixLinearDef_284 N (N • N' • a)) j ⟨(0, a), by clear * - hψ; simp [hψ]⟩
    simp only [artin_galois_eq_lem_3160 T n0, f1, f2] at this
    simp only [polynomial_rings_le_lem_1046 (artinGaloisDef_98 _), mul_left_comm (ξ _), ← Finset.mul_sum] at this
    exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (t0 _))).resolve_left (tensor_liouville_ne_zero_lem_10 _)
  · refine le_trans (Nat.card_le_card_of_injective (fun x => ⟨fun o => o.elim x.1.1 x.1.2, funext fun o => by
      cases o
      exacts [congrArg Prod.fst x.2, congrFun (congrArg Prod.snd x.2) _]⟩) fun x y h => ?_)
      ((MatrixLinearNs790.matrix_linear_eq_lem_5544 (Option ι)).2 N n0)
    have := congrFun (congrArg Subtype.val h)
    exact Subtype.ext (Prod.ext (this none) (funext fun i => this (some i)))
  · induction x using sj with | _ x => ?_
    have le := h1.1 _ _ (fun a => t j * tensor_liouville_eq_lem_910 E θ N a (matrixLinearDef_284 N x) (((j : ℝ) / 2 ^ n) • w)) _ 0
      (artin_galois_le_of_sum_lem_10 (y := t j • core_arithmetic_eq_lem_154 E θ N (((j : ℝ) / 2 ^ n) • w)) (sj fun a => by
        obtain ⟨z, c, matrix_linear_mem_lem_1776, e⟩ := artin_galois_exists_lem_640 T n0 (x + a)
        refine ⟨MatrixLinearNs790.complexAnalyticDef_42 (artinGaloisDef_26 E (matrix_linear_exists_lem N a) (matrix_linear_exists_lem N x) / 2) * z, 2 * (N * N), c, by positivity, by
          rw [mul_pow, MatrixLinearNs790.D.combinatorics_graph_eq_of_matrix_lem_136 E n0 n0, ← mul_assoc, pow_mul, matrix_linear_mem_lem_1776, one_pow, one_mul], ?_⟩
        rw [artin_galois_eq_lem_3160 T n0, core_arithmetic_eq_of_matrix_lem_796, ← artin_galois_lt_lem_932, Pi.smul_apply, e, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring))
    obtain ⟨z, hz⟩ := Function.ne_iff.1 T.ne
    obtain ⟨a, ha⟩ := lo (((j : ℝ) / 2 ^ n) • w) z
    have ne : (fun a => t j * tensor_liouville_eq_lem_910 E θ N a (matrixLinearDef_284 N x) (((j : ℝ) / 2 ^ n) • w)) ≠ 0 := fun h => by
      rw [← mvpoly_poly_eq_lem_1152 x, (mul_eq_zero.1 (congrFun h _)).resolve_left (t0 j), norm_zero, mul_zero] at ha
      exact hz (norm_le_zero_iff.1 ha)
    have s := (h1.2.1 _ _ (A j).1).1 _ (t0 j)
    exact ⟨le.1 (ht j), ne, (le.2 s.1 ne).2.trans (by rw [s.2, Nat.cast_zero, add_zero]; exact (A j).2)⟩
  · obtain ⟨u, b, H⟩ := G σ hσ N n0
    obtain ⟨U, hU⟩ := complex_analytic_eq_of_inj_lem T n0 H
    let φ := ((LinearEquiv.refl _ (ZMod (2 * N ^ 2))).skewProd U
      (LinearMap.toSpanSingleton _ _ (matrixLinearDef_284 N (N' • N' • b)))).restrictScalars ℤ
    have hφ : ∀ (j : ℤ) x, φ (j, matrixLinearDef_284 N x) = ((j : ZMod _), matrixLinearDef_284 N ((j * N') • N' • b + u *ᵥ x)) := fun j x => by
      simp only [φ, LinearEquiv.restrictScalars_apply, LinearEquiv.skewProd_apply, LinearEquiv.refl_apply, hU,
        LinearMap.toSpanSingleton_apply, Int.cast_smul_eq_zsmul, map_add, mul_smul, natCast_zsmul, map_zsmul, add_comm]
    refine ⟨φ, ?_, U.toEquiv, Equiv.prodCongrRight fun j => U.toEquiv.trans (Equiv.addRight
      (((j : ℤ) : ZMod (2 * N ^ 2)) • matrixLinearDef_284 N (N' • N' • b))), fun ⟨j, x⟩ => ⟨rfl, ?_⟩⟩
    · rintro _ ⟨⟨i, z⟩, rfl⟩
      refine ⟨(i, i • b + u *ᵥ z), ?_⟩
      rw [hψ, hψ, hφ, mulVec_smul, mulVec_smul, smul_add, smul_add]
      congr 3
      ext l
      simp [hN]
      ring
    · induction x using sj with | _ x => ?_
      obtain ⟨s, hs⟩ := artin_galois_exists_lem_918 T n0 H (j * N') x
      rw [show (((j * N' : ℤ) : ℝ) / N) = j / 2 ^ n by
        rw [hN]; push_cast; exact mul_div_mul_right _ _ (by positivity)] at hs
      refine ⟨σ (t j) * s / t j, sj fun a => ?_⟩
      change _ = _ * (t j * tensor_liouville_eq_lem_910 E θ N (U _) (φ (j, matrixLinearDef_284 N x)).2 (((j : ℝ) / 2 ^ n) • w))
      rw [map_mul, hs, hU, hφ, ← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ (t0 j)]
  · induction x using sj with | _ x => ?_
    obtain ⟨-, a2, a3⟩ := MatrixLinearNs790.matrix_linear_le_lem_136 ι E J
    have submoduleDef_184 := norm_pos_iff.2 (t0 j₀)
    have := p1 ι E J _ (Real.exp η * ((∑ i, ‖ξ i‖) * ⨆ a, ‖t j₀ * tensor_liouville_eq_lem_910 E θ N a (matrixLinearDef_284 N x) (((j₀ : ℝ) / 2 ^ n) • w)‖))
      ((j₀ - j) / 2 ^ n) 0 w R (a3 _ (fun i => ξ i * t j₀) (fun i => tensor_liouville_eq_lem_910 E θ N (a i) (matrixLinearDef_284 N x)) fun i => a2 _ _ (a2 _ _ T.artin_galois_prop_lem_1672))
      (fun z => ?_) ((eq_or_ne w 0).elim (by rintro rfl; simp [matrixNormSumDef, artinGaloisDef_26]) fun h => (T.matrix_linear_eq_of_mvpoly_poly_lem_274.pos w h).le) hw
      (fun i hi => ?_) _ ((artin_galois_eq_lem_2998 _).1 j₀.2)
    · simp only [zero_add, mul_assoc] at this
      exact this.trans_eq (by rw [sub_eq_add_neg, Real.exp_add]; ring)
    · rw [Finset.sum_mul, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [mul_assoc, norm_mul, mul_left_comm, norm_mul, tensor_liouville_eq_lem_910, SchemesCurvesNs116, SchemesCurvesNs116, norm_mul, norm_mul, exp_norm_eq_lem_42, exp_norm_eq_lem_42, one_mul, one_mul]
      obtain ⟨c, hc⟩ := lo (((j₀ : ℝ) / 2 ^ n) • w) (z + _ + _)
      refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hc submoduleDef_184.le).trans ?_) (norm_nonneg _)
      rw [mul_left_comm, ← mvpoly_poly_eq_lem_1152 x, ← norm_mul]
      exact mul_le_mul_of_nonneg_left (Finite.le_ciSup (fun a => ‖t j₀ * tensor_liouville_eq_lem_910 E θ N a (matrixLinearDef_284 N x) _‖) _) (Real.exp_pos _).le
    · have e : ((j₀ : ℝ) - j) / 2 ^ n + i = (j₀ - j + 2 ^ n * i : ℤ) / 2 ^ n := by
        push_cast
        field_simp
      rw [e] at hi ⊢
      have := h (⟨_, (artin_galois_eq_lem_2998 _).2 hi⟩, matrixLinearDef_284 N x) ⟨(i, 0), by clear * - hψ; simp [hψ]⟩
      simp only [mul_left_comm (ξ _), ← Finset.mul_sum] at this
      simp only [zero_add, mul_assoc, mul_left_comm (ξ _), ← Finset.mul_sum]
      exact mul_eq_zero_of_right _ ((mul_eq_zero.1 this).resolve_left (t0 _))
  · classical
    refine ⟨Finset.univ.filter fun b => 2 ^ n ∣ (b.1 : ℤ) ∧ b.2 = 0, (Finset.card_le_card_of_injOn
      (t := Finset.Icc (-R : ℤ) R) (fun b => (b.1 : ℤ) / 2 ^ n) ?_ ?_).trans (by simp; omega), ?_⟩
    · rintro ⟨⟨_, h⟩, _⟩ hb
      obtain ⟨⟨i, rfl⟩, -⟩ := (Finset.mem_filter.1 hb).2
      have := (artin_galois_eq_lem_2998 _).1 h
      rw [Int.cast_mul, Int.cast_pow, Int.cast_two, mul_div_cancel_left₀ _ (by positivity)] at this
      simpa [← abs_le] using (show |i| ≤ R by exact_mod_cast this)
    · intro b hb c hc e
      have hb := (Finset.mem_filter.1 hb).2
      have hc := (Finset.mem_filter.1 hc).2
      exact Prod.ext (Subtype.ext ((Int.ediv_left_inj hb.1 hc.1).1 e)) (hb.2.trans hc.2.symm)
    · rintro ⟨j, x⟩ ⟨⟨i, z⟩, e⟩
      rw [hψ, Prod.mk.injEq, ZMod.intCast_eq_intCast_iff_dvd_sub] at e
      obtain ⟨e, rfl⟩ := e
      obtain ⟨c, hc⟩ := (MatrixLinearNs790.IsComplexAnalyticEqPred178 MatrixLinearNs790.matrix_linear_le_lem_136 ι E J θ T).2.1 (AddSubgroup.zmultiples (N' • z))
        (((j : ℝ) / 2 ^ n) • w) _ (AddSubgroup.mem_zmultiples _)
      refine ⟨(j, 0), Finset.mem_filter.2 ⟨Finset.mem_univ _, (dvd_sub_left (dvd_mul_right _ i)).1
        (Dvd.dvd.trans ⟨2 * N' * N, by rw [hN]; push_cast; ring⟩ e), rfl⟩,
        MatrixLinearNs790.complexAnalyticDef_42 (artinGaloisDef_26 E (artinGaloisDef_98 (N' • z)) (((j : ℝ) / 2 ^ n) • w) / 2) * c, fun l => ?_⟩
      rw [← map_zero (matrixLinearDef_284 N), ← smul_zero (A := ι → ℤ) N]
      simp only [artin_galois_eq_lem_3160 T n0, f1, f2]
      rw [polynomial_rings_le_lem_1046 (artinGaloisDef_98 _), polynomial_rings_le_lem_1046 (artinGaloisDef_98 0), show artinGaloisDef_98 (0 : ι → ℤ) = 0 from funext fun _ => Int.cast_zero, hc,
        show ∀ p, artinGaloisDef_26 E 0 p = 0 from fun _ => zero_dotProduct _, zero_div, exp_norm_eq_lem_52, add_zero]
      · ring
      · rintro _ ⟨m, rfl⟩
        refine ⟨y l ⬝ᵥ E *ᵥ (m • z), ?_⟩
        simp only [artinGaloisDef_26, matrix_linear_exists_lem, artinGaloisDef_98, dotProduct, mulVec, map_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        simp only [nsmul_eq_mul]
        push_cast
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by field_simp
  · have d1 : (1 : ℝ) ≤ Module.finrank ℚ k := by exact_mod_cast Module.finrank_pos
    have convexMeasureDef_642 : 0 ≤ Real.log (R + 1) := Real.log_nonneg (by simp)
    have l1 : Real.log (2 * (2 * R + 1 : ℕ) + 1) ≤ 2 + Real.log (R + 1) := by
      rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add, Real.exp_log (by positivity)]
      push_cast
      nlinarith [Real.quadratic_le_exp_of_nonneg zero_le_two, Nat.cast_nonneg (α := ℝ) R]
    rw [Real.log_exp]
    push_cast at num l1 ⊢
    have v0 : (0 : ℝ) ≤ 2 ^ Fintype.card (Option ι) * Module.finrank ℚ k := by positivity
    nlinarith [mul_le_mul_of_nonneg_left l1 v0, mul_nonneg v0 convexMeasureDef_642, mul_nonneg v0 (sub_nonneg.2 h_norm_le_hyp_56),
      mul_nonneg (sub_nonneg.2 d1) (add_nonneg (zero_le_one.trans h_norm_le_hyp_56) convexMeasureDef_642)]

end OptimalSubvarieties.MatrixLinearNs748
