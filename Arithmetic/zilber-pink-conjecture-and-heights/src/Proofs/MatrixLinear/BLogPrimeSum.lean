import Proofs.CoreArithmetic.BArtinGaloisLt

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.B
open Matrix PolynomialRingsNs280 K Polynomial IsLocalRing
open L (MatrixLinearNs2814)
open Lie (MatrixLinearNs34)
open PolynomialRingsNs1684 (matrixMatrixDef_106 ArtinGaloisNs1828)
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem)
open E (core_arithmetic_eq_lem_218)

theorem logPrimeSumDef {p : ℕ} [i : Fact p.Prime] (e : Loc p) : ∃ ι : ℚ_[p] →+* ℂ, ∀ x, e.v.ν (ι x) = ‖x‖ := by
  obtain ⟨i', J, h⟩ := e.cp
  obtain rfl : i = i' := rfl
  refine ⟨J.symm.toRingHom.comp (algebraMap ℚ_[p] ℂ_[p]), fun x => ?_⟩
  rw [h, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, J.apply_symm_apply, norm_algebraMap']
variable {p n l : ℕ} [Fact p.Prime]
theorem prime_norm_exists_lem_8 {z : ℤ} (h : z ≠ 0) (l : z.natAbs < p) : ‖(z : ℚ_[p])‖ = 1 :=
  (Padic.norm_int_le_one z).eq_of_not_lt fun c => (Nat.le_of_dvd (Int.natAbs_pos.2 h)
    (Int.natCast_dvd.1 (Padic.norm_intCast_lt_one_iff.1 c))).not_gt l

theorem prime_norm_exists_lem {a : ℂ} (h : IsAlgebraic ℚ a) : ∃ c : ℕ, ∀ (p : ℕ) [Fact p.Prime] (e : Loc p) (ι : ℚ_[p] →+* ℂ), c < p →
    (∀ x, e.v.ν (ι x) = ‖x‖) → e.v.σ a = a → ∃ x, ι x = a ∧ a ∈ e.w.V := by
  obtain ⟨d, d0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h).exists_integral_multiple
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = d • a := ⟨_, rfl⟩
  rw [← hθ] at i
  have f1 : aeval θ (derivative (minpoly ℤ θ)) ≠ 0 := by
    have := (minpoly.irreducible (i.tower_top (A := ℚ))).separable.aeval_derivative_ne_zero (minpoly.aeval ℚ θ)
    rwa [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ i, derivative_map, aeval_map_algebraMap] at this
  obtain ⟨Δ, h_ne_zero_hyp_52, i'⟩ := (IsIntegral.of_mem_of_fg _ i.fg_adjoin_singleton _
    (aeval_mem_adjoin_singleton ℤ θ (p := derivative (minpoly ℤ θ)))).isAlgebraic.inv.exists_integral_multiple
  have linear_recurrence_eq_lem_96 := minpoly.aeval ℤ θ
  generalize minpoly ℤ θ = f at linear_recurrence_eq_lem_96 f1 i'
  refine ⟨d.natAbs + Δ.natAbs, fun p _ e ι l n s => ?_⟩
  have core_arithmetic_iff_lem_206 : ∀ x : ℂ, IsIntegral ℤ x → ∃ y : e.w.V, (y : ℂ) = x := fun x h => IsIntegrallyClosed.isIntegral_iff.1 (h.tower_top (A := e.w.V))
  obtain ⟨θ, rfl⟩ := core_arithmetic_iff_lem_206 θ i
  obtain ⟨w, hw⟩ := core_arithmetic_iff_lem_206 _ i'
  let j : ℤ_[p] →+* e.w.V := (ι.comp PadicInt.Coe.ringHom).codRestrict _ fun z => (e.matrixDetDef_36 _).2 ((n _).trans_le z.2)
  have r : ∀ z, residue _ (j z) = 0 ↔ ‖z‖ < 1 := fun z => by
    rw [residue_eq_zero_iff, e.w.V.valuation_lt_one_iff, ← val_iff_lem_44]; exact iff_of_eq (congrArg (· < 1) (n z))
  have ev : ∀ g : ℤ[X], ((aeval θ g : e.w.V) : ℂ) = aeval (θ : ℂ) g := fun g => (aeval_algHom_apply e.w.V.subtype.toIntAlgHom θ g).symm
  have matrixLinearDef_936 : aeval θ f = 0 := Subtype.ext ((ev f).trans linear_recurrence_eq_lem_96)
  have g1 : IsUnit (aeval θ (derivative f)) := isUnit_of_mul_isUnit_right (x := w) (by
    rw [show w * _ = j Δ from Subtype.ext (by
      rw [map_intCast, MulMemClass.coe_mul, hw, ev, zsmul_eq_mul, inv_mul_cancel_right₀ f1]; rfl)]
    exact (PadicInt.isUnit_iff.2 (prime_norm_exists_lem_8 h_ne_zero_hyp_52 (by omega))).map j)
  haveI : CharP (ResidueField e.w.V) p := (CharP.charP_iff_prime_eq_zero combinatorics_graph_prop_lem_2).2 (by
    rw [← map_natCast ((residue _).comp j)]; exact (r p).2 Padic.norm_p_lt_one)
  obtain ⟨m, hm⟩ := (mem_bot_iff_intCast p _).1 ((Subfield.mem_bot_iff_pow_eq_self _ p).2 (show residue _ θ ^ p = _ by
    obtain ⟨_, t⟩ := coeff_eq_lem_654 e θ 1
    rw [pow_one p] at t
    exact t.symm.trans (congrArg _ (Subtype.ext (show e.v.σ _ = _ by rw [hθ, map_zsmul, s])))))
  have k : ∀ g : ℤ[X], residue _ (j (aeval (m : ℤ_[p]) g)) = residue _ (aeval θ g) := fun g =>
    (aeval_algHom_apply ((residue _).comp j).toIntAlgHom _ g).symm.trans ((congrArg (aeval · g) ((map_intCast _ m).trans hm)).trans
      (aeval_algHom_apply (residue _).toIntAlgHom θ g))
  have u : ‖aeval (m : ℤ_[p]) (derivative f)‖ = 1 := (PadicInt.norm_le_one _).eq_of_not_lt fun c =>
    (g1.map (residue _)).ne_zero ((k _).symm.trans ((r _).2 c))
  obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, -⟩ := hensels_lemma (F := f) (a := (m : ℤ_[p])) (by
    rw [u, one_pow]; exact (r _).1 (by rw [k, matrixLinearDef_936, map_zero]))
  obtain rfl : θ = j z := IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub (f := f.map (algebraMap ℤ _)) ((eval_map_algebraMap _ _).trans matrixLinearDef_936)
    ((eval_map_algebraMap _ _).trans ((aeval_algHom_apply j.toIntAlgHom z f).trans (by rw [matrix_linear_mem_lem_1776, map_zero]))) (fun c =>
      (c.map (residue _)).ne_zero (by
        have := (r _).2 (matrix_linear_ne_zero_lem_38.trans_eq u)
        rw [map_sub, map_sub, map_intCast, map_intCast, hm, sub_eq_zero] at this
        rw [map_sub, this, sub_self])) (by rwa [derivative_map, eval_map_algebraMap])
  have x : ι (z / d) = a := by
    rw [map_div₀, map_intCast, div_eq_iff (Int.cast_ne_zero.2 d0), mul_comm, ← zsmul_eq_mul]; exact hθ
  exact ⟨_, x, (e.matrixDetDef_36 _).2 (by rw [← x, n, norm_div, prime_norm_exists_lem_8 d0 (by omega), div_one]; exact z.2)⟩

variable {H : ArtinGaloisNs1828 n l}
theorem abs_exists_lem_176 {t : CoreArithmeticNs1920 n ℚ_[p]} (h : t ∈ MatrixLinearNs1452.T H ⊤) : ∃ (ν : Fin l → ℤ) (d : IsPolynomialRingsEqPred490 n ℚ_[p]), t = diagonal d ∧
    ∀ i, ‖d i‖ = (p : ℝ)⁻¹ ^ (H.wt i ⬝ᵥ ν) := by
  have p0 : (p : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 combinatorics_graph_prop_lem_2.ne_zero)
  induction h using Submonoid.closure_induction with
  | mem g h =>
    obtain ⟨ν, z, -, -, rfl⟩ := h
    exact ⟨z.1.valuation • ν, _, rfl, fun i => by
      rw [Units.val_zpow_eq_zpow_val, norm_zpow, Padic.norm_eq_zpow_neg_valuation z.ne_zero, dotProduct_smul, smul_eq_mul,
        _root_.zpow_mul, ← _root_.inv_zpow']⟩
  | one => exact ⟨0, 1, diagonal_one.symm, fun i => by simp⟩
  | mul a b _ _ h h' =>
    obtain ⟨ν, d, rfl, e⟩ := h
    obtain ⟨ν', d', rfl, e'⟩ := h'
    exact ⟨ν + ν', _, diagonal_mul_diagonal _ _, fun i => by rw [norm_mul, e, e', dotProduct_add, zpow_add₀ p0]⟩
theorem matrix_linear_eq_lem_10674 (σ : MatrixLinearNs1452.Std H) (ν : Fin l → ℤ) : ∃ h : IsPolynomialRingsEqPred490 n ℂ, MatrixLinearNs1452.SchemesCurvesNs156 H h ∧ ad H.L ℂ h = diagonal fun i => ((H.wt i ⬝ᵥ ν : ℤ) : ℂ) := by
  have γ : MatrixLinearNs1452.ArtinGaloisNs636 H ℂ := σ.tac_step_4 le_rfl (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
  obtain ⟨h, e⟩ := γ.tot_deg_ne_zero_lem_2 (δ := diagonal fun i => ((H.wt i ⬝ᵥ ν : ℤ) : ℂ)) fun i => Matrix.ext fun k j => by
    rw [diagonal_mulVec_single, ← smul_eq_mul, Pi.single_smul', L.matrix_linear_eq_zero_lem_1314, MatrixLinearNs1452.deriv_coeff_nat_deg_eq_lem_10, Matrix.sub_apply, diagonal_mul, mul_diagonal,
      Matrix.smul_apply, map_apply, smul_eq_mul]
    by_cases c : H.L.c i k j = 0
    · simp [c]
    · rw [H.matrixLinearDef_1292 i j k c, add_dotProduct, Int.cast_add]; ring
  exact ⟨h, fun i o => γ.coreArithmeticDef_100 (S := {0}) (fun a b c => by
    rw [← e]; exact diagonal_apply_ne _ fun z => c (by rw [z, sub_self]; rfl)) o, e.symm⟩
theorem matrix_linear_eq_zero_lem_1632 (σ : MatrixLinearNs1452.Std H) {g : CoreArithmeticNs1920 n ℂ} (a : MatrixLinearNs2814 H.L g) (f : ∀ x, MatrixLinearNs1452.SchemesCurvesNs156 H x → g *ᵥ x = x) : diagonal g.diag = g :=
  IsDiag.diagonal_diag fun i j o => by
    by_cases z : H.wt j = 0
    · have := congrFun (f (Pi.single j 1) fun k c => Pi.single_eq_of_ne (fun e : k = j => c (by rw [e]; exact z)) _) i
      rwa [mulVec_single_one, Pi.single_eq_of_ne o] at this
    by_contra c
    refine o (H.one j i (funext fun k => ?_) z).symm
    obtain ⟨h, h1, h2⟩ := matrix_linear_eq_lem_10674 σ (Pi.single k 1)
    have := congrFun₂ (a h) i j
    rw [f h h1, h2, mul_diagonal, diagonal_mul, mul_comm] at this
    simpa using mul_right_cancel₀ c this
theorem matrix_linear_prop_lem_2028 {R : Type} [CommRing R] {L L' : MatrixMatrixSumStruct n} {P Q g : CoreArithmeticNs1920 n R} (i : P * Q = 1) (e : ∀ x, P * ad L R x = ad L' R (P *ᵥ x) * P)
    (h : MatrixLinearNs2814 L' g) : MatrixLinearNs2814 L (Q * g * P) := fun x => (IsUnit.of_mul_eq_one _ i).mul_left_cancel (by
  have k : P * (Q * g * P) = g * P := by rw [← mul_assoc, ← mul_assoc, i, one_mul]
  rw [← mul_assoc, k, ← mul_assoc P, e, mul_assoc _ P (_ * P), k, mulVec_mulVec, k, mul_assoc, e, ← mul_assoc, h, mulVec_mulVec,
    mul_assoc])

variable {D : PolynomialRingsNs280}
variable (D p) in
def CoreArithmeticNs4008 : Submonoid (CoreArithmeticNs1920 D.n ℚ) where
  carrier := {β | (∃ j, ArtinGaloisNs3002 D D (p ^ j) β) ∧ matrix_linear_prop_lem_860 p β ∈ matrix_linear_exists_lem_1216 D p 3}
  one_mem' := ⟨⟨0, complex_analytic_ne_zero_lem_18⟩, by rw [convex_measure_eq_lem_3208]; exact core_arithmetic_mem_lem_1244⟩
  mul_mem' := fun ⟨⟨i, a⟩, b⟩ ⟨⟨j, a'⟩, b'⟩ => ⟨⟨i + j, by rw [pow_add]; exact complex_analytic_prop_lem_10 a a'⟩, by rw [matrix_eq_lem_1392]; exact matrix_mem_lem_130 b b'⟩
theorem matrix_le_lem_132 (matrix_linear_eq_lem_1756 : E.IsMatrixLinearExistsPred252) (core_arithmetic_le_lem_4224 : E.ArtinGaloisNs452 D) (h3 : 3 < p) :
    U D.L ℚ_[p] ≤ ((CoreArithmeticNs4008 p D).map (Rat.castHom ℚ_[p]).mapMatrix).topologicalClosure := by
  refine Submonoid.closure_le.2 ?_
  rintro _ ⟨Z, z, rfl⟩
  refine (Metric.mem_closure_iff (α := Fin D.n → Fin D.n → ℚ_[p])).2 fun ε ε0 => ?_
  obtain ⟨α, ⟨a1, ⟨j, a2, a3, A, A', polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩, polynomial_rings_exists_lem_148⟩, a7⟩ := matrix_linear_eq_lem_1756 D p 3 Z core_arithmetic_le_lem_4224 three_pos (matrix_linear_eq_lem_12938 h3) z ε ε0
  have k := complex_analytic_iff_lem_66.2 ⟨a2, mul_nonsing_inv _ a3.isUnit, a1, core_arithmetic_eq_of_det_lem_16 a1 a3, ⟨A, polynomial_rings_le_lem_1128⟩, A', polynomial_rings_le_lem_1056⟩
  exact ⟨_, ⟨α, ⟨⟨j, k⟩, coprime_lt_lem_4 k polynomial_rings_exists_lem_148⟩, rfl⟩, (dist_pi_lt_iff ε0).2 fun i => (dist_pi_lt_iff ε0).2 fun j =>
    (dist_eq_norm' _ _).trans_lt (a7 i j)⟩
theorem coprime_exists_of_norm_lem {d : ℕ} {α : CoreArithmeticNs1920 D.n ℚ} (h : ArtinGaloisNs3002 D D d α) (i : ∀ i j, ‖(α i j : ℚ_[p])‖ ≤ 1) : ∃ d', Nat.Coprime d' p ∧ ArtinGaloisNs3002 D D d' α := by
  obtain ⟨-, h1, h2, h3, -⟩ := complex_analytic_iff_lem_66.1 h
  obtain ⟨d, A, d0, d1, e⟩ := core_arithmetic_ne_zero_lem_692 (p := 0) {⟨⟨p, combinatorics_graph_prop_lem_2⟩, combinatorics_graph_prop_lem_2.ne_zero⟩} one_pos (α := α) (by
    rintro _ rfl; rw [Nat.cast_one, norm_one]; exact i)
  have c := (combinatorics_graph_prop_lem_2.coprime_iff_not_dvd.2 (d1 _ rfl)).symm
  rw [Nat.cast_one, one_smul] at e
  have k := congrArg det (MatrixLinearNs2814.matrix_linear_mem_lem_2370 h2.1 h1)
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_left_eq_self₀, or_iff_left (L.det_ne_zero_lem_14 D.mem)] at k
  obtain ⟨s, hs⟩ : ∃ s : ℤ, α.det = s := (mul_self_eq_one_iff.1 k).elim (fun e => ⟨1, by simpa using e⟩) fun e => ⟨-1, by simpa using e⟩
  have z : ∀ (s : ℤ) (A : CoreArithmeticNs1920 D.n ℤ), matrixMatrixDef_106 (s • A) = (s : ℚ) • matrixMatrixDef_106 A := fun s A => Matrix.ext fun _ _ => Int.cast_mul _ _
  refine ⟨d * d ^ (Fintype.card (Fin D.n) - 1), c.mul_left (c.pow_left _), complex_analytic_iff_lem_66.2 ⟨by positivity, h1, h2, h3,
    ⟨(d ^ (Fintype.card (Fin D.n) - 1) : ℤ) • A, ?_⟩, (d * s) • A.adjugate, ?_⟩⟩
  · rw [z, ← e, smul_smul, mul_comm]; norm_cast
  · rw [z, show matrixMatrixDef_106 A.adjugate = (matrixMatrixDef_106 A).adjugate from (Int.castRingHom ℚ).map_adjugate A, ← e, adjugate_smul,
      inv_eq_right_inv (B := α.det • α.adjugate) (by rw [mul_smul_comm, mul_adjugate, smul_smul, k, one_smul]), smul_smul, smul_smul, hs]
    congr 1
    push_cast
    ring

theorem norm_exists_lem_76 (matrix_linear_eq_lem_1756 : E.IsMatrixLinearExistsPred252) (core_arithmetic_le_lem_4224 : E.ArtinGaloisNs452 D) (h3 : 3 < p) {v : CoreArithmeticNs1920 D.n ℚ_[p]} (h : v ∈ U D.L ℚ_[p]) (A B : CoreArithmeticNs1920 D.n ℚ_[p])
    (k : ∀ i j, ‖(A * v * B) i j‖ ≤ 1) : ∃ γ ∈ CoreArithmeticNs4008 p D, ∀ i j, ‖(A * core_arithmetic_eq_lem_218 γ * B : CoreArithmeticNs1920 D.n ℚ_[p]) i j‖ ≤ 1 := by
  have o : IsOpen (⋂ i, ⋂ j, (fun x : CoreArithmeticNs1920 D.n ℚ_[p] => (A * x * B) i j) ⁻¹' Metric.closedBall 0 1) :=
    isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => (IsUltrametricDist.isOpen_closedBall 0 one_ne_zero).preimage
      (((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).matrix_elem i j)
  obtain ⟨_, x1, γ, core_arithmetic_le_lem_5742, rfl⟩ := _root_.mem_closure_iff.1 (matrix_le_lem_132 matrix_linear_eq_lem_1756 core_arithmetic_le_lem_4224 h3 h) _ o
    (Set.mem_iInter₂.2 fun i j => Set.mem_preimage.2 (mem_closedBall_zero_iff.2 (k i j)))
  exact ⟨γ, core_arithmetic_le_lem_5742, fun i j => mem_closedBall_zero_iff.1 (Set.mem_preimage.1 (Set.mem_iInter₂.1 x1 i j))⟩
theorem mvpoly_poly_exists_of_ideal_prime_lem {R : Type} [Ring R] {A V B P Q U T W : R} (i : P * Q = 1) (u : P * U = V * P) (b : B * P = P * (T * W)) :
    P * (Q * A * P * (U * T)) * W * Q = A * V * B := by
  linear_combination (norm := noncomm_ring) i * A * P * U * T * W * Q + A * u * T * W * Q - A * V * b * Q + A * V * B * i
theorem submodule_mem_lem_104 {V : ValuationSubring ℂ} {d : IsPolynomialRingsEqPred490 n ℂ} (h : ∀ i, d i ∈ V) : diagonal d ∈ V.toSubring.matrix := fun i j => by
  show diagonal d i j ∈ V
  rw [diagonal_apply]
  split_ifs
  exacts [h i, zero_mem V]
theorem polynomialRingsDef_842 {𝔱 : MatrixLinearNs1520 n} {β : CoreArithmeticNs1920 n ℚ} (h : ∀ a ∈ 𝔱, β *ᵥ a = a) {x : IsPolynomialRingsEqPred490 n ℂ} (m : x ∈ Submodule.span ℂ (mvpoly_poly_eq_lem_10 '' (matrixLinearDef_666 𝔱 : Set (IsPolynomialRingsEqPred490 n ℝ)))) :
    coeff_deg_sum_mem_lem β *ᵥ x = x := by
  refine LinearMap.mem_eqLocus.1 ((Submodule.span_le (p := LinearMap.eqLocus (coeff_deg_sum_mem_lem β).mulVecLin .id)).2 ?_ m)
  rintro _ ⟨y, m, rfl⟩
  have : submoduleMatrixMatrixDef_2 β *ᵥ y = y := LinearMap.mem_eqLocus.1 ((L.submodule_iff_lem_198 (W := LinearMap.eqLocus (submoduleMatrixMatrixDef_2 β).mulVecLin .id)).2
    (fun a m => (L.matrix_eq_lem_1592 β a).trans (congrArg matrix_linear_prop_of_prime_lem_26 (h a m))) m)
  have e : coeff_deg_sum_mem_lem β = (submoduleMatrixMatrixDef_2 β).map Complex.ofReal := Matrix.ext fun _ _ => (Complex.ofReal_ratCast _).symm
  show coeff_deg_sum_mem_lem β *ᵥ mvpoly_poly_eq_lem_10 y = mvpoly_poly_eq_lem_10 y
  rw [e, ← L.matrix_linear_eq_of_matrix_lem_1158, this]
theorem matrix_linear_exists_of_submodule_lem_52 {C : D.LinearRecurrenceNs6} (e : ConvexMeasureNs1330 D C p) {H : ArtinGaloisNs1828 D.n l} (σ : MatrixLinearNs1452.Std H) {P Q : CoreArithmeticNs1920 D.n ℂ} (i₀ : P * Q = 1)
    (e₀ : ∀ x, P * ad H.L ℂ x = ad D.L ℂ (P *ᵥ x) * P)
    (matrix_deriv_coeff_eq_lem : ∀ x, MatrixLinearNs1452.SchemesCurvesNs156 H x → P *ᵥ x ∈ Submodule.span ℂ (mvpoly_poly_eq_lem_10 '' (matrixLinearDef_666 e.𝔱 : Set (IsPolynomialRingsEqPred490 D.n ℝ)))) (ν : Fin l → ℤ) :
    ∃ β ∈ CoreArithmeticNs4008 p D, ∃ w, coeff_deg_sum_mem_lem β * P = P * diagonal w ∧ ∀ i, w i / (p : ℂ) ^ (H.wt i ⬝ᵥ ν) ∈ e.w.V := by
  obtain ⟨h₀, h1, h2⟩ := matrix_linear_eq_lem_10674 σ ν
  have eg : ad D.L ℂ (P *ᵥ h₀) * P = P * diagonal fun i => ((H.wt i ⬝ᵥ ν : ℤ) : ℂ) := by rw [← e₀, h2]
  have matrix_linear_eq_lem_5414 := mulVec_injective_of_isUnit (IsUnit.of_mul_eq_one _ i₀)
  have ev : ∀ (A : CoreArithmeticNs1920 D.n ℂ) w, A * P = P * diagonal w → ∀ i, A *ᵥ P *ᵥ Pi.single i 1 = w i • P *ᵥ Pi.single i 1 := fun A w k i => by
    rw [mulVec_mulVec, k, ← mulVec_mulVec, diagonal_mulVec_single, ← smul_eq_mul, Pi.single_smul', mulVec_smul]
  obtain ⟨β, ⟨j, h_le_hyp_11092⟩, h_le_hyp_1686, h_card_le_hyp_254, h_finrank_hyp_72⟩ := e.prod_mem_of_submodule_lem_12.convex_measure_eq_lem_4730 _ (matrix_deriv_coeff_eq_lem _ h1) fun x μ x0 c => by
    obtain ⟨x, rfl⟩ : ∃ y, P *ᵥ y = x := ⟨Q *ᵥ x, by rw [mulVec_mulVec, i₀, one_mulVec]⟩
    obtain ⟨i, c'⟩ := Function.ne_iff.1 (show x ≠ 0 from fun z => x0 (by rw [z, mulVec_zero]))
    rw [mulVec_mulVec, eg, ← mulVec_mulVec, ← mulVec_smul] at c
    exact ⟨_, mul_right_cancel₀ c' ((congrFun (matrix_linear_eq_lem_5414 c) i).symm.trans (mulVec_diagonal _ _ i))⟩
  have dg : coeff_deg_sum_mem_lem β * P = P * diagonal (Q * coeff_deg_sum_mem_lem β * P).diag := by
    rw [matrix_linear_eq_zero_lem_1632 σ (matrix_linear_prop_lem_2028 (g := coeff_deg_sum_mem_lem β) i₀ e₀ (artin_galois_eq_lem_9362 (Rat.castHom ℂ) h_le_hyp_11092.2.1.1)) fun x m => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, polynomialRingsDef_842 h_le_hyp_1686 (matrix_deriv_coeff_eq_lem x m), mulVec_mulVec, mul_eq_one_comm.1 i₀, one_mulVec], ← mul_assoc,
      ← mul_assoc, i₀, one_mul]
  refine ⟨β, ⟨⟨j, h_le_hyp_11092⟩, coprime_lt_lem_4 h_le_hyp_11092 h_card_le_hyp_254⟩, _, dg, fun i => (e.w.V.valuation_le_one_iff _).1 ?_⟩
  rw [map_div₀, map_zpow₀, h_finrank_hyp_72 _ _ _ (fun z => one_ne_zero (α := ℂ) (Pi.single_eq_zero_iff.1 (matrix_linear_eq_lem_5414 (z.trans (mulVec_zero _).symm))))
    (ev _ _ eg i) (ev _ _ dg i)]
  exact div_self_le_one _

theorem matrix_linear_eq_lem_11916 (rel : MatrixLinearNs1452.MvpolyPolyStruct108) (aut : MatrixLinearNs1452.IsArtinGaloisExistsPred448) (matrix_exists_lem_156 : MatrixLinearNs1452.IsMatrixLinearExistsPred484) (matrix_linear_eq_lem_1756 : E.IsMatrixLinearExistsPred252) (artin_galois_exists_lem_806 : IsArtinGaloisExistsPred554) : IsDetNeZeroPred4 := fun D C g s => by
  have core_arithmetic_le_lem_4224 := (artin_galois_exists_lem_806 D _ s g.matrix_linear_mem_of_mvpoly_poly_lem_134).1
  obtain ⟨σ, u₀, al, e₀, matrix_deriv_coeff_eq_lem⟩ := g.artin_galois_exists_lem_806
  obtain ⟨c₁, -, rel⟩ := rel _ _ _ σ
  obtain ⟨c₂, -, aut⟩ := aut _ _ _ σ
  obtain ⟨c₃, -, matrix_exists_lem_156⟩ := matrix_exists_lem_156 _ _ _ σ
  obtain ⟨𝒟, -, aut⟩ := aut ⊤
  obtain ⟨Q₀, i₀, h_step_hyp_47316⟩ : ∃ Q₀, g.P₀ * Q₀ = 1 ∧ ∀ i j, IsAlgebraic ℚ (Q₀ i j) := by
    obtain ⟨P, e⟩ : ∃ P : CoreArithmeticNs1920 D.n (algebraicClosure ℚ ℂ), (algebraMap _ ℂ).mapMatrix P = g.P₀ :=
      ⟨fun i j => ⟨_, mem_algebraicClosure_iff.2 (al i j)⟩, rfl⟩
    rw [← e, isUnit_iff_isUnit_det, ← RingHom.map_det, isUnit_map_iff] at u₀
    exact ⟨(algebraMap _ ℂ).mapMatrix P⁻¹, by rw [← e, ← map_mul, mul_nonsing_inv _ u₀, map_one],
      fun i j => mem_algebraicClosure_iff.1 (P⁻¹ i j).2⟩
  choose c hc using fun x : Fin D.n × Fin D.n => prime_norm_exists_lem (al x.1 x.2)
  choose c' hc' using fun x : Fin D.n × Fin D.n => prime_norm_exists_lem (h_step_hyp_47316 x.1 x.2)
  refine ⟨c₁ + c₂ + c₃ + Finset.univ.sup c + Finset.univ.sup c' + 3, by positivity, fun p _ e eg l d α h => ?_⟩
  subst eg
  have h3 : 3 < p := by omega
  obtain ⟨ι, hι⟩ := logPrimeSumDef e.toLoc
  have matrixMatrixDef_222 : e.v.σ.mapMatrix Q₀ = Q₀ := right_inv_eq_right_inv (by
    rw [← show e.v.σ.mapMatrix _ = e.toCoreArithmeticNs3436.P₀ from Matrix.ext e.fix.2.2, ← map_mul]
    exact (congrArg _ i₀).trans (map_one _)) i₀
  choose P PolynomialRingsNs244 BinaryPolynomial using fun i j => hc (i, j) p e.toLoc ι ((Finset.le_sup (Finset.mem_univ _)).trans_lt (by omega)) hι (e.fix.2.2 i j)
  choose Q CoreArithmeticNs1878 IsValProdExistsPred using fun i j => hc' (i, j) p e.toLoc ι ((Finset.le_sup (Finset.mem_univ _)).trans_lt (by omega)) hι (congrFun₂ matrixMatrixDef_222 i j)
  obtain ⟨P, PolynomialRingsNs244⟩ : ∃ P, ι.mapMatrix P = e.toCoreArithmeticNs3436.P₀ := ⟨P, Matrix.ext PolynomialRingsNs244⟩
  obtain ⟨Q, rfl⟩ : ∃ Q, ι.mapMatrix Q = Q₀ := ⟨Q, Matrix.ext CoreArithmeticNs1878⟩
  rw [← PolynomialRingsNs244] at e₀ matrix_deriv_coeff_eq_lem i₀ BinaryPolynomial
  have mvpolyPolyAbsDef_78 : Function.Injective (ι.mapMatrix (m := Fin D.n)) := Matrix.map_injective ι.injective
  have i₁ : P * Q = 1 := mvpolyPolyAbsDef_78 (by rw [map_mul, i₀, map_one])
  have e₁ : ∀ x, P * ad e.toCoreArithmeticNs3436.H₀.L _ x = ad D.L _ (P *ᵥ x) * P := fun x => mvpolyPolyAbsDef_78 (by
    rw [map_mul, map_mul, ι.mapMatrix_apply (ad _ _ _), ι.mapMatrix_apply (ad _ _ _), matrix_sum_eq_lem_132, matrix_sum_eq_lem_132, e₀]
    exact congrArg (ad D.L ℂ · * _) (funext (ι.map_mulVec P x)).symm)
  let φ := (Rat.castHom ℚ_[p]).mapMatrix (m := Fin D.n)
  have matrixInjDef : ∀ β, ι.mapMatrix (φ β) = coeff_deg_sum_mem_lem β := fun β => Matrix.ext fun _ _ => map_ratCast ι _
  have ok : ∀ c, c < p → MatrixLinearNs1452.ConvexMeasureSitesNs2 c (e.w.V.comap ι).toSubring := fun c l => ⟨_, (e.matrixDetDef_36 _).2 ((hι _).trans_le (by
    rw [norm_inv, Padic.norm_natCast_eq_one_iff.2 (combinatorics_graph_prop_lem_2.coprime_iff_not_dvd.2 (mt combinatorics_graph_prop_lem_2.dvd_factorial.1 l.not_ge)), inv_one])),
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 c.factorial_ne_zero)⟩
  have h_eq_hyp_5822 : ∀ c, c < p → MatrixLinearNs1452.ConvexMeasureSitesNs2 c (⊤ : Subring ℚ_[p]) := fun c l => (ok c l).imp fun _ h => ⟨trivial, h.2⟩
  obtain ⟨r1, r2, -⟩ := rel ⊤ _ _ (h_eq_hyp_5822 c₁ (by omega))
  obtain ⟨-, matrix_linear_le_lem_238, -⟩ := rel ⊤ _ _ (ok c₁ (by omega))
  obtain ⟨δ, -, k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := ((aut _ (h_eq_hyp_5822 c₂ (by omega)) (Q * φ α * P)).1 ⟨((IsUnit.of_mul_eq_one_right _ i₁).mul
    ((IsUnit.of_mul_eq_one _ (core_arithmetic_eq_lem_13728 h)).map φ)).mul (.of_mul_eq_one _ i₁), matrix_linear_prop_lem_2028 i₁ e₁ (artin_galois_eq_lem_9362 _ h.2.1.1)⟩).exists
  obtain ⟨k', linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ := (r2 k (r1 ▸ linear_recurrence_eq_lem_486)).2.2
  obtain ⟨u, u1, t, t1, k₀, linear_recurrence_eq_lem_372, rfl⟩ := (matrix_exists_lem_156 ⊤ _ _ (ok c₃ (by omega)) k' linear_recurrence_eq_lem_320).2
  obtain ⟨k₁, core_arithmetic_le_of_matrix_zmod_lem, core_arithmetic_eq_lem_21820⟩ := (matrix_linear_le_lem_238 k₀ linear_recurrence_eq_lem_372).2.2
  obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := ok c₂ (by omega)
  have m₁ : ι.mapMatrix (Q * φ α * P * (u * t)) ∈ e.w.V.toSubring.matrix := by
    rw [← one_smul ℚ_[p] (Q * φ α * P), ← polynomial_rings_eq_lem_4406, mul_smul, linear_recurrence_eq_lem_500, ← smul_mul_assoc, mul_assoc, ← mul_one (u * t), ← core_arithmetic_eq_lem_21820, ← mul_assoc (u * t),
      ← mul_assoc k, linear_recurrence_eq_lem_844, one_mul, map_mul]
    exact mul_mem (fun i j => (e.w.V.comap ι).toSubring.mul_mem mvpoly_poly_eq_lem_1986 (intCast_mem _ _)) (matrix_linear_le_lem_238 k₁ core_arithmetic_le_of_matrix_zmod_lem).2.1
  obtain ⟨v, v1, v2⟩ := matrix_linear_exists_of_matrix_lem_22 i₁ e₁ (matrix_linear_eq_zero_lem_1402 σ _ u1)
  obtain ⟨ν, τ, rfl, t2⟩ := abs_exists_lem_176 t1
  obtain ⟨β, h_le_hyp_11092, w, dg, h_le_hyp_1686⟩ := matrix_linear_exists_of_submodule_lem_52 e σ i₀ e₀ matrix_deriv_coeff_eq_lem ν
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 combinatorics_graph_prop_lem_2.ne_zero
  have h_lt_hyp_930 : ∀ i, ι (τ i) ≠ 0 := fun i => (_root_.map_ne_zero ι).2 (norm_ne_zero_iff.1 ((t2 i).trans_ne
    (zpow_ne_zero _ (inv_ne_zero (Nat.cast_ne_zero.2 combinatorics_graph_prop_lem_2.ne_zero)))))
  have m₂ : (diagonal fun i => w i / ι (τ i)) ∈ e.w.V.toSubring.matrix := submodule_mem_lem_104 fun i => by
    rw [← div_mul_div_cancel₀ (zpow_ne_zero (e.toCoreArithmeticNs3436.H₀.wt i ⬝ᵥ ν) p0)]
    refine mul_mem (h_le_hyp_1686 i) ((e.matrixDetDef_36 _).2 ?_)
    rw [map_div₀, map_zpow₀, hι, t2, e.v.hp.2]
    exact div_self_le_one _
  have MatrixLinearNs1854 : ι.mapMatrix P ∈ e.w.V.toSubring.matrix := BinaryPolynomial
  have CoreArithmeticNs3668 : ι.mapMatrix Q ∈ e.w.V.toSubring.matrix := IsValProdExistsPred
  have m₃ := mul_mem (mul_mem (mul_mem MatrixLinearNs1854 m₁) m₂) CoreArithmeticNs3668
  rw [map_mul, map_mul, map_mul, map_mul, mvpoly_poly_exists_of_ideal_prime_lem (V := ι.mapMatrix v) (B := ι.mapMatrix (φ β)) i₀ (by rw [← map_mul, v2, map_mul]) (by
    rw [matrixInjDef, dg, ι.mapMatrix_apply (diagonal τ), diagonal_map (map_zero ι), diagonal_mul_diagonal]
    exact congrArg (fun d => _ * diagonal d) (funext fun i => (mul_div_cancel₀ (w i) (h_lt_hyp_930 i)).symm)), ← map_mul, ← map_mul] at m₃
  obtain ⟨γ, core_arithmetic_le_lem_5742, x1⟩ := norm_exists_lem_76 matrix_linear_eq_lem_1756 core_arithmetic_le_lem_4224 h3 v1 (φ α) (φ β) fun i j => (hι _).symm.trans_le ((e.matrixDetDef_36 _).1 (m₃ i j))
  obtain ⟨⟨j, core_arithmetic_le_lem_1694⟩, y2⟩ := mul_mem core_arithmetic_le_lem_5742 h_le_hyp_11092
  obtain ⟨d', matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := coprime_exists_of_norm_lem (p := p) (complex_analytic_prop_lem_10 h core_arithmetic_le_lem_1694) fun i j => by
    have : ‖(φ α * φ γ * φ β) i j‖ ≤ 1 := x1 i j
    rw [← map_mul, ← map_mul, mul_assoc] at this
    exact this
  exact ⟨d', _, j, _, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, core_arithmetic_eq_lem_25606 core_arithmetic_le_lem_1694, polynomial_rings_prop_of_abs_lem_30 three_pos (by rw [← norm_lt_lem_98 core_arithmetic_le_lem_1694, convex_measure_eq_lem_3208]; exact (coprime_exists_lem_14 h3 y2).2.1),
    by rw [mul_assoc, core_arithmetic_eq_lem_13728 core_arithmetic_le_lem_1694, mul_one]⟩

end PureShimura.CoreArithmeticNs1734.B
