import Proofs.CoreArithmetic.CoreArithmeticNs1206AbsNeZero
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.MatrixLinearNs1452CoreArithmeticLePart3
import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmeticNs3068
import Proofs.CoreArithmetic.ArtinGaloisNs1064PrimeExistsPred112
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.CoreArithmeticNs1206
open Matrix CoreArithmeticNs2402 Polynomial
theorem core_arithmetic_eq_lem_16204 (hW : IsNcardAbsExistsPred22) (hI : MatrixLinearNs1452.IsCoreArithmeticExistsPred186) (hC : MatrixLinearNs1452.IsCoreArithmeticExistsPred142) (hF : ArtinGaloisNs1064.IsAbsExistsPred200) (hT : ArtinGaloisNs1064.IsPolyNatDegExistsPred2) : IsCoreArithmeticExistsPred512 := fun s => by
  obtain ⟨c0, c, -, h0⟩ := s.hH.1.core_arithmetic_le_lem_5920
  obtain ⟨c1, -, h1⟩ := hI _ _ s.H s.hH.1
  obtain ⟨c2, -, h2⟩ := hC _ _ s.H s.hH.1
  obtain ⟨matrix_linear_eq_lem_12938, -, h3⟩ := hF _ _ s.H s.hH.1
  obtain ⟨combinatoricsGraphDef_634, -, h4⟩ := hT _ _ s.H s.hH.1
  refine ⟨c0 + c1 + c2 + matrix_linear_eq_lem_12938 + (s.s.N * combinatoricsGraphDef_634 + combinatoricsGraphDef_634), by omega, ?_⟩
  rintro p e rfl hc r Λ b
  have pp := e.v.hp.1
  have hp : ¬ IsUnit (p : e.W) := (IsLocalRing.mem_maximalIdeal _).1
    ((IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal e.W) bot_ne_top).le (matrix_linear_eq_lem_128 r.tensorPower.1.1))
  have ok : ∀ c, c < p → MatrixLinearNs1452.ConvexMeasureSitesNs2 c e.W.toSubring := fun c h => by
    obtain ⟨a, t⟩ := (core_arithmetic_eq_of_prime_lem_112 pp hp h).exists_left_inv
    exact ⟨a.1, a.2, by simpa using congrArg e.W.subtype t⟩
  have val_iff_lem_160 := (hW.2 p e).1
  have hι : Function.Injective e.W.subtype := Subtype.val_injective
  have hσ : e.σ.toRingHom.comp e.W.subtype = e.W.subtype.comp e.artinGaloisDef_1360 := RingHom.ext fun _ => rfl
  have p0 : (p : e.K) ≠ 0 := e.hϖ ▸ e.ϖ.ne_zero
  have h_eq_hyp_1798 := h0 c0 le_rfl e.W (core_arithmetic_eq_of_prime_lem_112 pp hp (by omega))
  have γ := (h_eq_hyp_1798.map e.W.subtype).toArtinGaloisNs636
  have h_eq_hyp_7834 := ((h_eq_hyp_1798.map e.W.subtype).map (C : e.K →+* e.K[X])).toArtinGaloisNs636
  let 𝒦 := coreArithmeticDef_302 Λ e.W.toSubring γ
  let 𝒢 := coreArithmeticDef_302 Λ ⊤ γ
  let ℒ := coreArithmeticDef_302 Λ (mapRingHom e.W.subtype).range h_eq_hyp_7834
  let σ := matrix_linear_le_lem_562 (n := e.s.N) e.σ.toRingHom
  let ι := matrix_linear_le_lem_562 (n := e.s.N) e.W.subtype
  let π := fun ν => coreArithmeticDef_2424 e.H ν e.ϖ
  have h_le_hyp_9456 : ∀ ν, σ (π ν) = π ν := core_arithmetic_eq_lem_11304 e
  have sj : ∀ x, ∃ y, σ y = x := fun x => ⟨_, matrix_mem_lem_74 e.σ x⟩
  have submoduleMatrixSubmoduleDef : ∀ x, σ x ∈ 𝒦 ↔ x ∈ 𝒦 := fun x => ⟨fun h => Eq.mp (congrArg (· ∈ 𝒦) (matrix_mem_lem_74 e.σ.symm x))
    (matrix_linear_mem_lem_1398 (A := e.W.toSubring) (A' := e.W.toSubring) e.σ.symm.toRingHom γ.two (fun a h => (core_arithmetic_mem_lem_1062 e _).1 (Eq.mpr (congrArg (· ∈ e.W) (e.σ.apply_symm_apply a)) h)) h),
    matrix_linear_mem_lem_1398 (A := e.W.toSubring) (A' := e.W.toSubring) e.σ.toRingHom γ.two fun a => (core_arithmetic_mem_lem_1062 e a).2⟩
  have coreArithmeticDef_1832 : ∀ x ∈ 𝒢, σ x ∈ 𝒢 := fun x => matrix_linear_mem_lem_1398 (A := ⊤) (A' := ⊤) e.σ.toRingHom γ.two fun _ _ => trivial
  have IdealClosedMatrixStruct : ∀ x ∈ 𝒦, x ∈ 𝒢 := fun x => matrix_linear_mem_lem_1398 (A := e.W.toSubring) (A' := ⊤) (RingHom.id _) γ.two fun _ _ => trivial
  have h_step_hyp_53400 : ∀ ν, π ν ∈ 𝒢 := fun ν => MatrixLinearNs1452.matrix_linear_ne_zero_lem_222 (A := ⊤) (MatrixLinearNs1452.matrix_linear_ne_zero_lem_494 ν (u := e.ϖ) trivial trivial)
  have h_step_hyp_62784 : ∀ x ∈ 𝒦, ∃ y, IsArtinGaloisNeZeroPred6 e.H Λ y.1 ∧ ι y = x := fun x => core_arithmetic_eq_of_inj_lem_56 (A' := e.W.toSubring) hι h_eq_hyp_1798.toArtinGaloisNs636 fun a h => ⟨⟨a, h⟩, rfl⟩
  have coreArithmeticDef_2134 : ∀ h, e.artinGaloisDef_1172 Λ e.μ b h → ∃ h' ∈ 𝒢, ∃ k ∈ 𝒦, ∃ j ∈ 𝒦, h'.1 = h ∧ (h' * (k * π e.μ * σ j) * (σ h')⁻¹).1 = b := by
    rintro h ⟨a, k, linear_recurrence_eq_lem_486, j, mvpolyPolyDef_950, E⟩
    obtain ⟨h, rfl⟩ := (γ.matrix_linear_prop_lem_1686 a).1
    obtain ⟨k, rfl⟩ := (γ.matrix_linear_prop_lem_1686 linear_recurrence_eq_lem_486).1
    obtain ⟨j, rfl⟩ := (γ.matrix_linear_prop_lem_1686 mvpolyPolyDef_950).1
    obtain ⟨j, rfl⟩ := sj j
    exact ⟨h, a, k, linear_recurrence_eq_lem_486, j, (submoduleMatrixSubmoduleDef j).1 mvpolyPolyDef_950, rfl, core_arithmetic_iff_lem_394 E⟩
  have wf : ∀ b ∈ 𝒢, ∀ h G, e.CoreArithmeticNs2910 Λ b.1 h G → ∃ h' ∈ 𝒢, ∃ g, h'.1 = h ∧ G = coeffDef_30 p e.H e.μ e.W * g.1 ∧ ι g ∈ 𝒦 ∧
      h'⁻¹ * b * σ h' = (ι g)⁻¹ * π e.μ := by
    rintro b mvpoly_poly_eq_lem_1986 h _ ⟨a, ⟨g, g1, rfl⟩, E⟩
    obtain ⟨h, rfl⟩ := (γ.matrix_linear_prop_lem_1686 a).1
    obtain ⟨g, rfl⟩ := g1.1.1
    replace E : h⁻¹ * b * σ h = (ι g)⁻¹ * π e.μ := (core_arithmetic_iff_lem_504 (core_arithmetic_eq_lem_10070 e) p0 b h g).1 E
    have : ι g ∈ 𝒢 := by
      convert mul_mem (h_step_hyp_53400 e.μ) (inv_mem (mul_mem (mul_mem (𝒢.inv_mem a) mvpoly_poly_eq_lem_1986) (coreArithmeticDef_1832 _ a))) using 1
      rw [E]; group
    exact ⟨h, a, g, rfl, rfl, (h1 Λ _ e.W (ok _ (by omega)) _ this).1 fun i j => (g.1 i j).2, E⟩
  refine ⟨fun h a => ?_, fun h G a mvpoly_poly_eq_lem_1986 => ?_, fun N h h' G₀ G₀' a w w' sz => ?_⟩
  · obtain ⟨h, a', k, linear_recurrence_eq_lem_486, j, mvpolyPolyDef_950, rfl, rfl⟩ := coreArithmeticDef_2134 h a
    obtain ⟨g, g1, E⟩ := h_step_hyp_62784 _ (inv_mem (mul_mem mvpolyPolyDef_950 linear_recurrence_eq_lem_486))
    refine ⟨j⁻¹.1, 𝒦.inv_mem mvpolyPolyDef_950, _, 𝒢.mul_mem a' (IdealClosedMatrixStruct _ (inv_mem mvpolyPolyDef_950)), ⟨_, g1, rfl⟩, (core_arithmetic_iff_lem_504 (σ := e.σ.toRingHom) (core_arithmetic_eq_lem_10070 e) p0 _ (h * j⁻¹) g).2 ?_⟩
    show _ * σ _ = (ι g)⁻¹ * π e.μ
    rw [E, map_mul, map_inv]; group
  · obtain ⟨b, rfl⟩ := (γ.matrix_linear_prop_lem_1686 mvpoly_poly_eq_lem_1986).1
    obtain ⟨h, a', g, rfl, -, g1, E⟩ := wf b mvpoly_poly_eq_lem_1986 h G a
    exact ⟨a', _, 𝒦.inv_mem g1, 1, one_mem _, by rw [mul_one, ← coe_units_inv]; exact congrArg Units.val E⟩
  obtain ⟨b, mvpoly_poly_eq_lem_1986, rfl⟩ : ∃ b' ∈ 𝒢, b'.1 = b := let ⟨_, a, _, k, _, j, _, E⟩ := coreArithmeticDef_2134 h a
    ⟨_, mul_mem (mul_mem a (mul_mem (mul_mem (IdealClosedMatrixStruct _ k) (h_step_hyp_53400 _)) (coreArithmeticDef_1832 _ (IdealClosedMatrixStruct _ j)))) (inv_mem (coreArithmeticDef_1832 _ a)), E⟩
  obtain ⟨h, a1, g, rfl, rfl, g1, E⟩ := wf b mvpoly_poly_eq_lem_1986 _ _ w
  obtain ⟨h', a2, g', rfl, rfl, g2, E'⟩ := wf b mvpoly_poly_eq_lem_1986 _ _ w'
  have a3 := mul_mem (inv_mem a1) a2
  rw [← coe_units_inv] at sz
  obtain ⟨γ₀, hγ, up⟩ := witt_subspace_prop_lem_944 (p := p) (N := N) hι h_eq_hyp_1798.matrix_linear_mem_lem_2370 (matrix_linear_prop_lem_1686 γ a3) (γ' := of fun i j => ⟨_, sz i j⟩) rfl
  have CoreArithmeticNs3744 : (h⁻¹ * h')⁻¹ * ((ι g)⁻¹ * π e.μ) * σ (h⁻¹ * h') = (ι g')⁻¹ * π e.μ := by rw [← E, ← E', map_mul, map_inv]; group
  obtain ⟨ν, ⟨-, k₁, linear_recurrence_eq_lem_486, k₂, linear_recurrence_eq_lem_500, PolynomialRingsNs1206⟩, -⟩ := h2 Λ _ e.W e.ϖ val_iff_lem_160 (ok _ (by omega)) _ a3
  obtain ⟨k₁, rfl⟩ := (γ.matrix_linear_prop_lem_1686 linear_recurrence_eq_lem_486).1
  obtain ⟨k₂, rfl⟩ := (γ.matrix_linear_prop_lem_1686 linear_recurrence_eq_lem_500).1
  replace PolynomialRingsNs1206 : h⁻¹ * h' = k₁ * π ν * k₂ := Units.ext PolynomialRingsNs1206
  obtain ⟨μ', k₀, k, j, -, m₀, mk, matrix_linear_mem_of_norm_lem_8, E2⟩ := h3 Λ _ e.W e.ϖ val_iff_lem_160 (ok _ (by omega)) e.μ ν (k₁⁻¹ * ((ι g)⁻¹ * π e.μ) * σ k₁).1 (polynomial_rings_le_lem_1686 e.toPolynomialRingsNs1658)
    ⟨_, 𝒦.mul_mem (𝒦.inv_mem linear_recurrence_eq_lem_486) (inv_mem g1), _, (submoduleMatrixSubmoduleDef _).2 linear_recurrence_eq_lem_486, congrArg Units.val (show _ = k₁⁻¹ * (ι g)⁻¹ * π e.μ * σ k₁ by group)⟩
    ⟨_, 𝒦.mul_mem linear_recurrence_eq_lem_500 (inv_mem g2), _, 𝒦.inv_mem ((submoduleMatrixSubmoduleDef _).2 linear_recurrence_eq_lem_500), congrArg Units.val
      (show (π ν)⁻¹ * (k₁⁻¹ * ((ι g)⁻¹ * π e.μ) * σ k₁) * π ν = k₂ * (ι g')⁻¹ * π e.μ * (σ k₂)⁻¹ by
        rw [mul_assoc k₂, ← CoreArithmeticNs3744, PolynomialRingsNs1206, map_mul, map_mul, h_le_hyp_9456]; group)⟩
  obtain ⟨k₀, rfl⟩ := (γ.matrix_linear_prop_lem_1686 m₀.1).1
  obtain ⟨k, rfl⟩ := (γ.matrix_linear_prop_lem_1686 mk.1).1
  obtain ⟨j, rfl⟩ := (γ.matrix_linear_prop_lem_1686 matrix_linear_mem_of_norm_lem_8.1).1
  obtain ⟨k, rfl⟩ := sj k
  obtain ⟨j, rfl⟩ := sj j
  have sumDef_80 : ∀ ν x, ArtinGaloisNs1064.IsAbsIffPred30 e.H Λ e.W.toSubring e.ϖ ν (σ x).1 → x ∈ 𝒦 ∧ (π ν)⁻¹ * x * π ν ∈ 𝒦 := fun ν x a =>
    ⟨(submoduleMatrixSubmoduleDef _).1 a.1, (submoduleMatrixSubmoduleDef _).1 (by rw [map_mul, map_mul, map_inv, h_le_hyp_9456]; exact a.2)⟩
  have matrix_linear_le_lem_368 : ∀ ν x, x ∈ 𝒦 ∧ (π ν)⁻¹ * x * π ν ∈ 𝒦 → ∃ U : (CoreArithmeticNs1920 e.s.N e.K[X])ˣ, CoreArithmeticNs3762 combinatoricsGraphDef_634 U.1 ∧ matrix_linear_le_lem_562 (evalRingHom 0) U = x ∧
      matrix_linear_le_lem_562 (evalRingHom 1) U ∈ ConvexMeasureNs208 e.K e.s.N ∧ U ∈ ℒ ∧ (matrix_linear_le_lem_562 C (π ν))⁻¹ * U * matrix_linear_le_lem_562 C (π ν) ∈ ℒ := fun ν x a => by
    obtain ⟨U, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4, h_lt_hyp_1872⟩ := h4 Λ _ e.W e.ϖ val_iff_lem_160.2.1 (ok _ (by omega)) ν x.1 a
    obtain ⟨U, rfl⟩ := (h_eq_hyp_7834.matrix_linear_prop_lem_1686 u4).1
    exact ⟨U, u1, Units.ext core_arithmetic_eq_lem_20322, MatrixLinearNs1452.matrix_linear_exists_lem_568 wittMvpolyPolyDef_84, u4, by rw [det_inj_exists_lem]; exact h_lt_hyp_1872⟩
  replace m₀ : k₀ ∈ 𝒦 ∧ (π ν)⁻¹ * k₀ * π ν ∈ 𝒦 := m₀
  replace mk := sumDef_80 _ _ mk
  replace matrix_linear_mem_of_norm_lem_8 := sumDef_80 _ _ matrix_linear_mem_of_norm_lem_8
  obtain ⟨U, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4⟩ := matrix_linear_le_lem_368 ν (j * k₀)⁻¹ ⟨inv_mem (mul_mem matrix_linear_mem_of_norm_lem_8.1 m₀.1), by convert inv_mem (mul_mem matrix_linear_mem_of_norm_lem_8.2 m₀.2) using 1; group⟩
  obtain ⟨V, v1, v2, v3, matrix_linear_le_lem_1238⟩ := matrix_linear_le_lem_368 _ _ mk
  have h_step_hyp_4332 : ∀ ν μ, π (ν + μ) = π ν * π μ := fun ν μ => core_arithmetic_eq_lem_20380 ν μ _
  rw [h_step_hyp_4332] at mk matrix_linear_le_lem_1238
  obtain ⟨α, α', β, β', G, G', witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208, polynomial_rings_eq_lem_2634, core_arithmetic_eq_lem_8902, h_le_hyp_9824, core_arithmetic_exists_lem_160, h_le_hyp_1460⟩ := matrix_linear_prop_of_matrix_lem hι hσ hp (fun i => e.H.wt i ⬝ᵥ e.μ = 1)
    (u := fun i => (p : e.W) ^ (1 - e.H.wt i ⬝ᵥ e.μ).toNat) (fun i (t : _ = _) => by simp [t])
    (fun i (t : ¬ _ = _) => mt (isUnit_pow_iff (by have := abs_le.1 (polynomial_rings_le_lem_1686 e.toPolynomialRingsNs1658 i); omega)).1 hp) (core_arithmetic_eq_lem_10070 e) (combinatorics_graph_eq_lem_442 r.tensorPower.1.2.2.1 r.tensorPower.1.2.2.2)
    (IsArtinGaloisNeZeroPred6 e.H Λ) 𝒦 (ConvexMeasureNs208 e.K e.s.N) ℒ (fun x a => (h_step_hyp_62784 x a).imp fun _ a => a.2)
    (fun x a => (core_arithmetic_eq_of_inj_lem_56 (φ := mapRingHom e.W.subtype) (A' := (mapRingHom e.W.subtype).range) (Polynomial.map_injective _ hι)
      (h_eq_hyp_1798.map C).toArtinGaloisNs636 (fun _ a => a) a).imp fun _ a => ⟨polynomial_rings_prop_lem_392 a.1 _, a.2⟩) (fun _ a => a)
    (fun x => matrix_linear_mem_lem_1398 (A := e.W.toSubring) (A' := (mapRingHom e.W.subtype).range) C γ.two fun a h => ⟨C ⟨a, h⟩, map_C _⟩)
    (fun x => matrix_linear_mem_lem_1398 (A := (mapRingHom e.W.subtype).range) (A' := e.W.toSubring) (evalRingHom 1) h_eq_hyp_7834.two
      (by rintro _ ⟨q, rfl⟩; exact Eq.mpr (congrArg (· ∈ e.W.toSubring) (eval_one_map e.W.subtype q)) (q.eval 1).2)) submoduleMatrixSubmoduleDef abs_le_lem_1330
    hγ ⟨h_le_hyp_9456 _, h_le_hyp_9456 _, h_le_hyp_9456 _⟩ (by rw [← h_step_hyp_4332, add_comm, h_step_hyp_4332]) ⟨g1, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ m₀ mk matrix_linear_mem_of_norm_lem_8 u4 matrix_linear_le_lem_1238 ⟨⟨_, rfl⟩, ⟨_, rfl⟩, wittMvpolyPolyDef_84, v3⟩ PolynomialRingsNs1206 CoreArithmeticNs3744 (Units.ext E2) core_arithmetic_eq_lem_20322 v2 u1 v1
    (linear_recurrence_eq_lem_474 (p := p) (H := e.H) (μ := e.μ) (MvPowerSeries.C : e.W →+* MatrixLinearNs1250 1 e.W))
  refine ⟨G, G', _, ⟨_, _, γ₀, w, w', ?_, ⟨⟨w.2.1, w'.2.1⟩, up, matrix_linear_eq_lem_13202 hι hσ (core_arithmetic_eq_lem_10070 e) hγ (by simp) CoreArithmeticNs3744⟩,
    ⟨_, α, α', β, β', rfl, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208, polynomial_rings_eq_lem_2634, rfl⟩, core_arithmetic_eq_lem_8902, h_le_hyp_9824⟩, fun i j => finrank_le_lem_238.1 ((core_arithmetic_exists_lem_160 i j).mono ?_), fun i j => finrank_le_lem_238.1 ((h_le_hyp_1460 i j).mono (by omega))⟩
  · rw [hγ, mul_smul_comm, ← Units.val_mul, _root_.mul_inv_rev, mul_inv_cancel_left, inv_inv]
  · rw [add_mul, add_mul (_ * combinatoricsGraphDef_634)]
    exact le_add_left (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ pp.pos) _)
end PureShimura.CoreArithmeticNs1734.CoreArithmeticNs1206
