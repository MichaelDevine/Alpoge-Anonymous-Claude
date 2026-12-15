import Proofs.MatrixLinear.MatrixLinearNs310ArtinGaloisStruct252
import Proofs.MatrixLinear.KMatrixLinearEqPart6
import Proofs.PolynomialRings.KCoreArithmeticExists
import Proofs.MatrixLinear.MatrixLinearNs126MatrixMemDet
import Proofs.MatrixLinear.MatrixLinearNs1270ArtinGaloisExists

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs310.CoreArithmeticNs2084
open PureShimura Matrix NormedSpace Filter Topology PureShimura.L PureShimura.MatrixLinearNs1676 PureShimura.MatrixLinearNs1676.CoreArithmeticNs170 PureShimura.MatrixLinearNs1676.MatrixLinearNs1370 PureShimura.CoreArithmeticNs3740.A PureShimuraBounds.K
open W (artin_galois_iff_lem_86 CoreArithmeticNs4008)
open CoreArithmeticNs3740 (euclid_norm_eq_lem_8 ArtinGaloisNs2300)
variable {D : PolynomialRingsNs280} {m n : ℕ} {Q g g' u : CoreArithmeticNs1920 D.n ℝ} {y : IsPolynomialRingsEqPred490 D.n ℝ}

def MatrixLinearNs1586 (Q g g' : CoreArithmeticNs1920 n ℝ) : Prop := ∀ (μ : ℝ) (w : IsPolynomialRingsEqPred490 n ℝ), gᵀ * Q = Q * g' ∧ g * g' = g' * g ∧ ((g + g') *ᵥ w = μ • w → ¬ w = 0 → 0 < μ)
theorem norm_sum_eq_lem_28 (h : y ∈ D.X) (a : N.MatrixLinearNs34 D g) (k : MatrixLinearNs1586 (D.exp_norm_exists_lem_6 y) g g') : g ∈ CoreArithmeticNs4008 D := by
  obtain ⟨n1, d⟩ := MatrixLinearNs126.mvpoly_poly_abs_eq_lem (MatrixLinearNs126.core_arithmetic_lt_lem_192 (matrix_linear_mem_lem_2604 h)) (c := MatrixLinearNs126.artinGaloisDef_132 g) (c' := MatrixLinearNs126.artinGaloisDef_132 g') (by
    rw [MatrixLinearNs126.matrix_eq_lem_1090, ← map_mul, ← map_mul]; exact congrArg _ (k 0 0).1) (by rw [← map_mul, (k 0 0).2.1, map_mul])
  have re : ∀ a ∈ MatrixLinearNs126.PolynomialRingsNs1928 (MatrixLinearNs126.artinGaloisDef_132 g), 0 < a.re := fun a ⟨v, v0, e⟩ => by
    have e' : MatrixLinearNs126.artinGaloisDef_132 (g + g') *ᵥ v = ((2 * a.re : ℝ) : ℂ) • v := by rw [map_add, add_mulVec, e, n1 a v e, ← add_smul, ← Complex.add_conj]; rfl
    refine pos_of_mul_pos_right (a := 2) (by_contra fun c => v0 (funext fun i => Complex.ext
      (congrFun (not_not.1 (mt ((k _ fun j => (v j).re).2.2 (funext fun j => ?_)) c)) i)
      (congrFun (not_not.1 (mt ((k _ fun j => (v j).im).2.2 (funext fun j => ?_)) c)) i))) zero_le_two
    · simpa [mulVec, dotProduct] using congrArg Complex.re (congrFun e' j)
    · simpa [mulVec, dotProduct] using congrArg Complex.im (congrFun e' j)
  have z : ∀ a ∈ MatrixLinearNs126.PolynomialRingsNs1928 (MatrixLinearNs126.artinGaloisDef_132 g), a ≠ 0 := fun a h e => (re a h).ne' (congrArg _ e)
  have ar := fun a h => abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (.inl (re a h)))
  obtain ⟨Z, a1, a2⟩ := MatrixLinearNs126.deriv_sum_eq_of_coeff_lem (matrix_linear_mem_lem_2604 h) (MatrixLinearNs126.core_arithmetic_eq_of_matrix_lem_304 a.2) d (ψ := Complex.log) (fun a ha b hb => (Complex.log_mul_eq_add_log_iff (z a ha) (z b hb)).2
    ⟨by linarith [(ar a ha).1, (ar b hb).1], by linarith [(ar a ha).2, (ar b hb).2]⟩) (g := 1) (fun x => by simp) (mul_one _) fun a h =>
    ⟨star a, Complex.log_conj a (by linarith [(ar a h).2, Real.pi_pos]), fun v e => by
      rw [map_one, one_mulVec, ← star_smul, ← e, MatrixLinearNs126.matrix_linear_eq_lem_1428, MatrixLinearNs126.matrix_eq_lem_2524]⟩
  rw [map_one, one_mulVec] at a1
  obtain ⟨Z, rfl⟩ := MatrixLinearNs126.log_le_lem a1
  exact MatrixLinearNs126.matrix_inj_eq_lem_34 (d.ext fun a ha v e => by rw [MatrixLinearNs126.matrix_linear_eq_lem_5216, a2 a v e, Complex.exp_log (z a ha), e] : MatrixLinearNs126.artinGaloisDef_132 g = MatrixLinearNs126.artinGaloisDef_132 (exp (ad D.L ℝ Z))) ▸ matrix_linear_mem_lem_1518 Z
theorem norm_le_of_matrix_abs_lem_2 {S g g' : CoreArithmeticNs1920 n ℝ} (p : S.PosDef) {μ : ℝ} {w} (a : ¬ w = 0 → 0 < w ⬝ᵥ S *ᵥ g *ᵥ w ∧ 0 < w ⬝ᵥ S *ᵥ g' *ᵥ w) (e : (g + g') *ᵥ w = μ • w)
    (z : ¬ w = 0) : 0 < μ := by
  have := add_pos (a z).1 (a z).2
  rw [← dotProduct_add, ← mulVec_add, ← add_mulVec, e, mulVec_smul, dotProduct_smul] at this
  exact pos_of_mul_pos_left this (p.dotProduct_mulVec_pos z).le
theorem matrix_linear_eq_lem_2540 {S : CoreArithmeticNs1920 n ℝ} (p : S.PosDef) (v w : IsPolynomialRingsEqPred490 n ℝ) : v ⬝ᵥ S *ᵥ w = w ⬝ᵥ S *ᵥ v := by
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, show Sᵀ = S from p.1]
theorem matrix_linear_lt_lem_188 : IsComplexAnalyticEventuallyPred2 := fun D y g g' h a b c k => norm_sum_eq_lem_28 h a fun _ w => ⟨b, c, norm_le_of_matrix_abs_lem_2 (WittSubspaceNs26.matrix_linear_eq_zero_lem_1240 h) fun z => ⟨k w z, by
  rw [mulVec_mulVec, ← b, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, matrix_linear_eq_lem_2540 (WittSubspaceNs26.matrix_linear_eq_zero_lem_1240 h)]; exact k w z⟩⟩
variable (D Q u) in
def IsMatrixLinearExistsPred300 : Prop := ∃ a b b' : CoreArithmeticNs1920 D.n ℝ, N.MatrixLinearNs34 D a ∧ N.MatrixLinearNs34 D b ∧ MatrixLinearNs1586 Q a a ∧ MatrixLinearNs1586 Q b b' ∧ u = a * b
theorem matrixDef_20 (h : y ∈ D.X) (m : u ∈ CoreArithmeticNs4008 D) (k : (D.exp_norm_exists_lem_6 y * u + (D.exp_norm_exists_lem_6 y * u)ᵀ).PosDef) : IsMatrixLinearExistsPred300 D (D.exp_norm_exists_lem_6 y) u := by
  have p := WittSubspaceNs26.matrix_linear_eq_zero_lem_1240 h
  have k' : ∀ w, ¬ w = 0 → 0 < w ⬝ᵥ D.exp_norm_exists_lem_6 y *ᵥ u *ᵥ w := fun w z => by
    have := k.dotProduct_mulVec_pos z
    rw [star_trivial, add_mulVec, dotProduct_add, mulVec_transpose, dotProduct_comm w (_ ᵥ* _), ← dotProduct_mulVec, ← mulVec_mulVec] at this
    linarith
  obtain ⟨v, coreArithmeticDef_584, e, -⟩ := combinatorics_graph_exists_lem_98 h ((closed_abs_eq_lem_4 m).2 y h)
  have q : (D.exp_norm_exists_lem_6 y * exp (ad D.L ℝ v)).PosDef := by
    have := (MatrixLinearNs2128.ex (matrix_linear_mem_lem_2604 h) (Y := -v) ((mulVec_neg _ _).trans (congrArg _ coreArithmeticDef_584))).2.2.1
    rwa [matrix_linear_eq_lem_11984, neg_neg] at this
  have matrix_eq_lem_2602 := matrix_linear_mem_lem_1518 (D := D) v
  generalize exp (ad D.L ℝ v) = a at e q matrix_eq_lem_2602
  obtain ⟨b, coreArithmeticDef_2492, rfl⟩ : ∃ b ∈ CoreArithmeticNs4008 D, u = a * b := ⟨_, matrix_linear_mem_lem_2124 (matrix_eventually_lem matrix_eq_lem_2602) m, by rw [← mul_assoc, (cont_eq_lem_10 matrix_eq_lem_2602).1, one_mul]⟩
  have f := CombinatoricsGraphNs1064.P.matrix_linear_eq_zero_lem_1236 (closed_abs_eq_lem_4 coreArithmeticDef_2492).1 y
  rw [mulVec_injective_of_isUnit (.of_mul_eq_one _ (cont_eq_lem_10 matrix_eq_lem_2602).1) ((mulVec_mulVec y a b).trans e)] at f
  refine ⟨a, b, b⁻¹, (closed_abs_eq_lem_4 matrix_eq_lem_2602).1, (closed_abs_eq_lem_4 coreArithmeticDef_2492).1, fun _ w => ⟨(congrArg (aᵀ * ·) p.1.symm).trans ((transpose_mul _ a).symm.trans q.1), rfl,
    norm_le_of_matrix_abs_lem_2 p fun z => and_self_iff.2 (mulVec_mulVec w _ a ▸ q.dotProduct_mulVec_pos z)⟩, fun _ w => ⟨(congrArg (bᵀ * ·) f).trans (by
      rw [← mul_assoc, ← transpose_mul, (cont_eq_lem_10 coreArithmeticDef_2492).2, transpose_one, one_mul]), (cont_eq_lem_10 coreArithmeticDef_2492).1.trans (cont_eq_lem_10 coreArithmeticDef_2492).2.symm, norm_le_of_matrix_abs_lem_2 q fun z => ⟨?_, ?_⟩⟩, rfl⟩
  · simpa only [← mulVec_mulVec] using k' w z
  have := k' (b⁻¹ *ᵥ w) fun c => z (by rw [← one_mulVec w, ← (cont_eq_lem_10 coreArithmeticDef_2492).1, ← mulVec_mulVec, c, mulVec_zero])
  rwa [mulVec_mulVec w, mul_assoc, (cont_eq_lem_10 coreArithmeticDef_2492).1, mul_one, mulVec_mulVec, matrix_linear_eq_lem_2540 q] at this
theorem matrix_linear_eventually_lem_8 (A : CoreArithmeticNs1920 m ℝ) : ∀ᶠ B in 𝓝 A, ∃ P Q, A = P * B * Q := by
  obtain ⟨r, e⟩ := (toLin' A).rangeRestrict.exists_rightInverse_of_surjective (toLin' A).range_rangeRestrict
  obtain ⟨b, rfl⟩ := r.exists_extend
  obtain ⟨b, rfl⟩ := toLin'.surjective b
  have i : A * (b * A) = A := ext_iff_mulVec.2 fun v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec]; exact congrArg Subtype.val (LinearMap.congr_fun e ⟨_, v, rfl⟩)
  refine (((show Continuous fun B : CoreArithmeticNs1920 m ℝ => 1 + b * (B - A) by fun_prop).matrix_det.tendsto' A 1 (by simp)).eventually_ne one_ne_zero).mono
    fun B h => ⟨A * (1 + b * (B - A))⁻¹ * b, b * A, ?_⟩
  rw [mul_assoc, mul_assoc, show b * (B * (b * A)) = (1 + b * (B - A)) * (b * A) by
    rw [add_mul, one_mul, mul_assoc, sub_mul, i, mul_sub, add_sub_cancel], mul_assoc, nonsing_inv_mul_cancel_left _ _ h.isUnit, i]
section
variable (r : Fin n → CoreArithmeticNs1920 m ℝ) (ψ a : CoreArithmeticNs1920 m ℝ) (t : CoreArithmeticNs1920 n ℝ)
def MatrixLinearNs2588 (Y : CoreArithmeticNs1920 m ℝ) : Prop := ∀ x : IsPolynomialRingsEqPred490 n ℝ, Y * a = a * Y ∧ (t *ᵥ x = x → Y * ∑ k, x k • r k = (∑ k, x k • r k) * Y)
def MatrixLinearNs356 (E : CoreArithmeticNs1920 m ℝ) : Prop := ∀ Y : CoreArithmeticNs1920 m ℝ, E * E = E ∧ MatrixLinearNs2588 r a t E ∧ (MatrixLinearNs2588 r a t Y → E * Y = Y * E)
def SchemesCurvesNs922 (h : CoreArithmeticNs1920 n ℝ) (A : CoreArithmeticNs1920 m ℝ) : Prop := ∀ x : IsPolynomialRingsEqPred490 n ℝ, Aᵀ * ψ * A = ψ ∧ A * a = a * A ∧ A * ∑ k, x k • r k = (∑ k, (h *ᵥ x) k • r k) * A
end
variable (D Q) in
def ConvexMeasureNs736 (r : Fin D.n → CoreArithmeticNs1920 m ℝ) (ψ a : CoreArithmeticNs1920 m ℝ) (t : Fin 2 → CoreArithmeticNs1920 D.n ℝ) (c : ℝ) : Prop := ∀ l : Fin 2 → CoreArithmeticNs1920 D.n ℝ,
  (∀ i, N.MatrixLinearNs34 D (l i) ∧ l i * l i = 1 ∧ ∀ w : IsPolynomialRingsEqPred490 D.n ℝ, c * ((l i - t i) *ᵥ w) ⬝ᵥ Q *ᵥ (l i - t i) *ᵥ w ≤ w ⬝ᵥ Q *ᵥ w) →
    ∃ (u : Fin 2 → CoreArithmeticNs1920 D.n ℝ) (U : Fin 2 → CoreArithmeticNs1920 m ℝ) (V : CoreArithmeticNs1920 m ℝ), (∀ i, IsMatrixLinearExistsPred300 D Q (u i) ∧ SchemesCurvesNs922 r ψ a (u i) (U i) ∧ l i * u i = u i * t i) ∧
      V * U 1 = 1 ∧ ∀ N E : CoreArithmeticNs1920 m ℝ, MatrixLinearNs356 r a (t 0) N → MatrixLinearNs356 r a (t 1) E → ∃ P P' : CoreArithmeticNs1920 m ℝ, E * N = P * (E * V * U 0 * N) * P'
section
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
variable (s : K.Sc) [ArtinGaloisNs1484 IsArtinGaloisLePred46 s] [K.PolynomialRingsNs1906 s D.L 0] [CoreArithmeticNs1070 s m 0] (Q) (r : Fin D.n → CoreArithmeticNs1920 m ℝ) (ψ a : CoreArithmeticNs1920 m ℝ) [LinearRecurrenceNs138 ℝ s Q 20] [LinearRecurrenceNs138 ℝ s r 0] [LinearRecurrenceNs138 ℝ s ψ 0] [LinearRecurrenceNs138 ℝ s a 0]
theorem matrix_linear_eq_lem_1834 : CoreArithmeticNs2824 IsArtinGaloisLePred46 s (fun _ u => IsMatrixLinearExistsPred300 D Q u) 90 := by
  have : CoreArithmeticNs2824 IsArtinGaloisLePred46 s (fun _ (p : CoreArithmeticNs1920 D.n ℝ × CoreArithmeticNs1920 D.n ℝ) => MatrixLinearNs1586 Q p.1 p.2) 40 := by unfold MatrixLinearNs1586; exact CoreArithmeticNs2824.up inferInstance (by decide)
  have := this.comp₂
  unfold IsMatrixLinearExistsPred300; exact CoreArithmeticNs2824.up inferInstance (by decide)
theorem discrDef_14 (t : CoreArithmeticNs1920 D.n ℝ) [LinearRecurrenceNs138 ℝ s t 0] : CoreArithmeticNs2824 IsArtinGaloisLePred46 s (fun _ E => MatrixLinearNs356 r a t E) 90 := by
  have : CoreArithmeticNs2824 IsArtinGaloisLePred46 s (fun _ Y => MatrixLinearNs2588 r a t Y) 40 := by unfold MatrixLinearNs2588; exact CoreArithmeticNs2824.up inferInstance (by decide)
  have := this.comp
  unfold MatrixLinearNs356; exact CoreArithmeticNs2824.up inferInstance (by decide)
theorem coeffDef_30 (t : Fin 2 → CoreArithmeticNs1920 D.n ℝ) [LinearRecurrenceNs138 ℝ s t 0] : CoreArithmeticNs2824 IsArtinGaloisLePred46 s (fun _ c => ConvexMeasureNs736 D Q r ψ a t c) 200 := by
  have : CoreArithmeticNs2824 IsArtinGaloisLePred46 s (fun _ (p : CoreArithmeticNs1920 D.n ℝ × CoreArithmeticNs1920 m ℝ) => SchemesCurvesNs922 r ψ a p.1 p.2) 40 := by unfold SchemesCurvesNs922; exact CoreArithmeticNs2824.up inferInstance (by decide)
  have := this.comp₂
  have := (matrix_linear_eq_lem_1834 Q s).comp
  have := fun i => (discrDef_14 s r a (t i)).comp
  unfold ConvexMeasureNs736; exact CoreArithmeticNs2824.up inferInstance (by decide)
end
variable {ρ : Fin D.n → CoreArithmeticNs1920 m ℚ} {ψ a : CoreArithmeticNs1920 m ℚ} {z A : CoreArithmeticNs1920 m ℝ} {t : Fin 2 → CoreArithmeticNs1920 D.n ℚ} {e : Fin 2 → CoreArithmeticNs1920 m ℚ} (d : ArtinGaloisNs2300 ρ ψ a y z t e)
theorem sum_prop_of_coeff_lem {t Y} : MatrixLinearNs2588 (fun i => artin_galois_iff_lem_86 (ρ i)) (artin_galois_iff_lem_86 a) (artin_galois_iff_lem_86 t) Y ↔ MatrixLinearNs332 ρ a Y t := ⟨fun h => ⟨(h 0).1, fun x => (h x).2⟩, fun h x => ⟨h.1, h.2 x⟩⟩
include d
theorem mvpoly_poly_tot_deg_exists_lem_18 (i) : CombinatoricsGraphNs1064.CoreArithmeticNs1730 D (artin_galois_iff_lem_86 (t i)) :=
  ⟨⟨isUnit_det_of_right_inverse (coeff_abs_eq_zero_lem d.pair.1 i), submodule_abs_mem_lem_16 (d.pair.1.inv i).1.2.2⟩, (d.pair.1.inv i).1.2.2.2⟩
theorem torusFourierDef {i} (h : g ∈ CoreArithmeticNs4008 D) (k : g * artin_galois_iff_lem_86 (t i) = artin_galois_iff_lem_86 (t i) * g) (u : Lift ρ ψ a g A) :
    MatrixLinearNs356 (fun i => artin_galois_iff_lem_86 (ρ i)) (artin_galois_iff_lem_86 a) (artin_galois_iff_lem_86 (t i)) (A * artin_galois_iff_lem_86 (e i) * A⁻¹) := fun Y => by
  have q := d.pair.1
  refine ⟨matrix_linear_exists_lem_1232 q u i, sum_prop_of_coeff_lem.2 ((show MatrixLinearNs332 ρ a (artin_galois_iff_lem_86 (e i)) (t i) from ⟨matrix_linear_eq_lem_13958 q i, fun x f => ((MatrixLinearNs150.matrix_linear_iff_lem_1178 (R := ℝ) q i x).1 f).symm⟩).val_lt_lem_128 u (artin_galois_le_lem_3720 q h u)
    (cont_eq_lem_10 h).1 (matrix_eq_lem_2070 (cont_eq_lem_10 h).2 k)), fun z => ?_⟩
  replace z := (sum_prop_of_coeff_lem.1 z).val_lt_lem_128 (artin_galois_le_lem_3720 q h u) u (cont_eq_lem_10 h).2 k
  have : artin_galois_iff_lem_86 (e i) * _ = _ * artin_galois_iff_lem_86 (e i) := matrix_linear_mem_of_submodule_lem_230 (W := (Subalgebra.centralizer ℝ {artin_galois_iff_lem_86 (e i)}).toSubmodule)
    (S := (fun b => (b, b)) '' insert a {b | ∃ x, t i *ᵥ x = x ∧ b = ∑ k, x k • ρ k}) (fun c h => by
      rintro _ rfl
      exact Commute.map (d.cen i c (h _ ⟨a, .inl rfl, rfl⟩) fun x f => h _ ⟨_, .inr ⟨x, f, rfl⟩, rfl⟩).symm matrixDef_730) (x := A⁻¹ * Y * A) (by
      rintro _ ⟨_, rfl | ⟨x, f, rfl⟩, rfl⟩
      exacts [z.1, show _ * artin_galois_iff_lem_86 _ = artin_galois_iff_lem_86 _ * _ from sum_eq_lem_2360 (ρ := ρ) x ▸ z.2 _ ((matrix_eq_lem_1592 _ x).trans (congrArg matrix_linear_prop_of_prime_lem_26 f))]) _ rfl
  simpa only [mul_assoc, (det_abs_eq_lem_8 q u).2.1, mul_one, ← mul_assoc A A⁻¹, one_mul] using congrArg (A * · * A⁻¹) this
theorem log_eventually_lem_8 : ∀ᶠ c in atTop, ConvexMeasureNs736 D (D.exp_norm_exists_lem_6 y) (fun i => artin_galois_iff_lem_86 (ρ i)) (artin_galois_iff_lem_86 ψ) (artin_galois_iff_lem_86 a) (fun i => artin_galois_iff_lem_86 (t i)) c := by
  have q := d.pair.1
  have hy := d.cut.matrix_linear_eq_lem_14106.2.2.2
  have p := WittSubspaceNs26.matrix_linear_eq_zero_lem_1240 hy
  have artin_galois_mem_lem_526 := fun i => matrix_linear_eq_lem_9672 (S := {E | MatrixLinearNs356 (fun i => artin_galois_iff_lem_86 (ρ i)) (artin_galois_iff_lem_86 a) (artin_galois_iff_lem_86 (t i)) E}) (fun _ h => (h 0).1) fun _ h y k => (h y).2.2 (k 0).2.1
  have c := (contDef_18 ρ).continuous_of_finiteDimensional
  obtain ⟨h_step_hyp_54108, h₀, O₁, h₁, hO⟩ := mem_nhds_prod_iff.1 ((eventually_all_finite (artin_galois_mem_lem_526 0)).2 fun N _ => (eventually_all_finite (artin_galois_mem_lem_526 1)).2 fun E _ =>
    ((show Continuous fun x : IsPolynomialRingsEqPred490 D.n ℝ × IsPolynomialRingsEqPred490 D.n ℝ => E * exp (-contDef_18 ρ x.2) * exp (contDef_18 ρ x.1) * N from ((continuous_const.mul
      (cont_matrix_mem_lem.comp (c.comp continuous_snd).neg)).mul (cont_matrix_mem_lem.comp (c.comp continuous_fst))).mul continuous_const).tendsto'
        (0, 0) (E * N) (by simp)).eventually (matrix_linear_eventually_lem_8 _))
  choose η val_fld_3528 hη using fun i => artin_galois_eq_lem_3022 p (matrix_linear_eventually_lem_72 (mvpoly_poly_tot_deg_exists_lem_18 d i) (coeff_abs_eq_zero_lem q i) ((sum_ne_zero_of_abs_lem (inter_mem h₀ h₁)).and
    (((show Continuous fun u : CoreArithmeticNs1920 D.n ℝ => D.exp_norm_exists_lem_6 y * u + (D.exp_norm_exists_lem_6 y * u)ᵀ by fun_prop).tendsto' 1 _ (by
      rw [mul_one, show (D.exp_norm_exists_lem_6 y)ᵀ = _ from p.1])).eventually (MatrixLinearNs1270.matrix_linear_eventually_of_matrix_lem_2 (p.add p)))))
  refine (eventually_all.2 fun i => eventually_ge_atTop (η i)⁻¹).mono fun c k l h => ?_
  choose u o e using fun i => hη i _ (fun w => (inv_mul_le_iff₀ (val_fld_3528 i)).1 ((mul_le_mul_of_nonneg_right (k i) (MatrixLinearNs2072.matrix_linear_le_lem_2120 hy _)).trans
    ((h i).2.2 w))) (h i).1 (h i).2.1
  choose x o' e' using fun i => (o i).2.1 (closed_abs_eq_lem_4 (o i).1).1
  exact ⟨u, fun i => exp (combinatoricsGraphDef_26 ρ (x i)), exp (-combinatoricsGraphDef_26 ρ (x 1)), fun i => ⟨matrixDef_20 hy (o i).1 ((o i).2.2 (by
    rw [transpose_add, transpose_transpose, add_comm])), fun w => have := e' i ▸ matrix_linear_eq_lem_616 q (x i); ⟨this.1, this.2.1, this.2.2 w⟩, e i⟩,
    mul_eq_one_comm.1 (core_arithmetic_eq_lem_19690 _), fun N E a b => hO (Set.mk_mem_prod (o' 0).1 (o' 1).2) N a E b⟩

omit d in
theorem IsConvexMeasureLePred {F : ℕ → ℕ} (matrixLinearDef_1292 : PolynomialRingsNs712 F) : IsPolyEqPred8 F := fun D m ρ ψ a y z t e R b sl submodule_iff_lem_122 ay al d => by
  have : K.PolynomialRingsNs1906 (witt_subspace_le_lem_560 b) D.L 0 := ⟨⟨sl.1, fun i j k => show _ ≤ (R : ℤ) by simpa [ad, Pi.single_apply] using sl.2 i j k⟩⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 b) m 0 := ⟨submodule_iff_lem_122⟩
  have : LinearRecurrenceNs138 ℝ (witt_subspace_le_lem_560 b) y 0 := ⟨ay⟩
  have : LinearRecurrenceNs138 ℝ (witt_subspace_le_lem_560 b) (D.exp_norm_exists_lem_6 y) 20 := ⟨core_arithmetic_le_lem (witt_subspace_le_lem_560 b) 20⟩
  have : LinearRecurrenceNs138 ℝ (witt_subspace_le_lem_560 b) (fun i => artin_galois_iff_lem_86 (ρ i)) 0 := ⟨fun j => al (.inl j)⟩
  have : LinearRecurrenceNs138 ℝ (witt_subspace_le_lem_560 b) (artin_galois_iff_lem_86 ψ) 0 := ⟨fun j => al (.inr (.inl j))⟩
  have : LinearRecurrenceNs138 ℝ (witt_subspace_le_lem_560 b) (artin_galois_iff_lem_86 a) 0 := ⟨fun j => al (.inr (.inr (.inl j)))⟩
  have : LinearRecurrenceNs138 ℝ (witt_subspace_le_lem_560 b) (fun i => artin_galois_iff_lem_86 (t i)) 0 := ⟨fun j => al (.inr (.inr (.inr (.inl j))))⟩
  have absDef_232 := (CoreArithmeticNs186.convex_measure_eq_lem_4730 (PureShimuraBounds.A 1 R) (b.trans (lt_ack_right 6 R).le)).1 _ (polynomial_rings_prop_of_abs_lem_6 b (h := coeffDef_30 _ (witt_subspace_le_lem_560 b) _ _ _ _)) (log_eventually_lem_8 d).frequently (F R) (Nat.cast_le.2
    ((Function.monotone_iterate_of_id_le (fun n => (lt_ack_right 6 n).le) (by omega : 2 ≤ 9) R).trans (matrixLinearDef_1292.le R)))
  obtain ⟨p, mp, p0, pp, gen⟩ := d.gen
  have q := d.pair.1
  refine ⟨p, mp, p0, pp, fun g A h => ?_⟩
  obtain ⟨u, U, V, k, core_arithmetic_iff_lem_206, r₄⟩ := absDef_232 (fun i => g i * artin_galois_iff_lem_86 (t i) * (g i)⁻¹) fun i => by
    have m := (h i).1
    have s : g i * artin_galois_iff_lem_86 (t i) * (g i)⁻¹ * (g i * artin_galois_iff_lem_86 (t i) * (g i)⁻¹) = 1 := by
      rw [mul_assoc, mul_assoc (g i) _ _⁻¹, ← mul_assoc _⁻¹, (cont_eq_lem_10 m).2, one_mul, mul_assoc, ← mul_assoc (artin_galois_iff_lem_86 _), coeff_abs_eq_zero_lem q, one_mul, (cont_eq_lem_10 m).1]
    exact ⟨⟨isUnit_det_of_right_inverse s, MatrixLinearNs2814.mul (MatrixLinearNs2814.mul (closed_abs_eq_lem_4 m).1.2 (mvpoly_poly_tot_deg_exists_lem_18 d i).1.2) (closed_abs_eq_lem_4 (matrix_eventually_lem m)).1.2⟩, s, (h i).2.2⟩
  have mu : ∀ i, u i ∈ CoreArithmeticNs4008 D := fun i => let ⟨_, _, _, a, b, c, f, e⟩ := (k i).1
    e ▸ matrix_linear_mem_lem_2124 (norm_sum_eq_lem_28 d.cut.matrix_linear_eq_lem_14106.2.2.2 a c) (norm_sum_eq_lem_28 d.cut.matrix_linear_eq_lem_14106.2.2.2 b f)
  have IsSubmoduleAbsExistsPred58 : ∀ i, Lift ρ ψ a (u i) (U i) := fun i => ⟨((k i).2.1 0).1, ((k i).2.1 0).2.1, fun x => ((k i).2.1 x).2.2⟩
  obtain ⟨c, C, w⟩ : ∃ (c : Fin 2 → _) (C : Fin 2 → _), ∀ i, c i ∈ CoreArithmeticNs4008 D ∧ c i * artin_galois_iff_lem_86 (t i) = artin_galois_iff_lem_86 (t i) * c i ∧ Lift ρ ψ a (c i) (C i) ∧ A i = U i * C i :=
    ⟨_, _, fun i => ⟨matrix_linear_mem_lem_2124 (matrix_eventually_lem (mu i)) (h i).1, by
      rw [← mul_assoc, ← matrix_eq_lem_2070 (cont_eq_lem_10 (mu i)).2 (k i).2.2.symm, mul_assoc, mul_assoc, mul_assoc, (cont_eq_lem_10 (h i).1).2, mul_one],
      matrix_linear_eq_lem_102 (artin_galois_le_lem_3720 q (mu i) (IsSubmoduleAbsExistsPred58 i)) (h i).2.1, by rw [← mul_assoc, (det_abs_eq_lem_8 q (IsSubmoduleAbsExistsPred58 i)).2.1, one_mul]⟩⟩
  choose polynomial_rings_eq_of_matrix_lem_166 k v e₁ using w
  have r₁ := matrix_linear_mem_lem_1292 (E := fun i => artin_galois_iff_lem_86 (e i)) (fun i => (det_abs_eq_lem_8 q (v i)).1) (linear_recurrence_eq_of_matrix_lem_16 (v 0).2.1 mp)
  have r₂ := matrix_linear_mem_lem_1292 (E := fun i => C i * artin_galois_iff_lem_86 (e i) * (C i)⁻¹) (fun i => (det_abs_eq_lem_8 q (IsSubmoduleAbsExistsPred58 i)).1) (linear_recurrence_eq_of_matrix_lem_16 (IsSubmoduleAbsExistsPred58 0).2.1 mp)
  have r₃ := gen c C fun i => ⟨polynomial_rings_eq_of_matrix_lem_166 i, k i, .of_mul_eq_one _ (det_abs_eq_lem_8 q (v i)).2.1, (v i).2.1, fun j => by
    rw [← submodule_mem_lem_64, (v i).2.2, mulVec_single_one]; rfl⟩
  have c₀ := torusFourierDef d (polynomial_rings_eq_of_matrix_lem_166 0) (k 0) (v 0)
  obtain ⟨P, P', r₅⟩ := r₄ (C 0 * artin_galois_iff_lem_86 (e 0) * (C 0)⁻¹ * p) _ (fun Y => by
    generalize C 0 * artin_galois_iff_lem_86 (e 0) * (C 0)⁻¹ = E at c₀
    have z := sum_prop_of_coeff_lem.1 (c₀ 0).2.1
    exact ⟨by rw [mul_assoc, ← mul_assoc p, ← linear_recurrence_eq_of_matrix_lem_16 z.1 mp, mul_assoc _ p, pp, ← mul_assoc, (c₀ 0).1], sum_prop_of_coeff_lem.2 ⟨z.1.mul_left (linear_recurrence_eq_of_matrix_lem_16 rfl mp).symm,
      fun x f => (z.2 x f).mul_left (linear_recurrence_eq_of_matrix_lem_16 (matrix_linear_eq_lem_3282 q x) mp).symm⟩, fun k => Commute.mul_left ((c₀ Y).2.2 k) (linear_recurrence_eq_of_matrix_lem_16 (k 0).1 mp).symm⟩)
    (torusFourierDef d (polynomial_rings_eq_of_matrix_lem_166 1) (k 1) (v 1))
  have r₆ := (congrArg rank r₅).trans_le ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))
  simp only [e₁, Matrix.mul_inv_rev, ← inv_eq_left_inv core_arithmetic_iff_lem_206, mul_assoc] at r₁ r₂ r₃ r₆ ⊢
  omega

end PureShimuraBounds.MatrixLinearNs310.CoreArithmeticNs2084
