import Proofs.MatrixLinear.CAbs232
import Proofs.CoreArithmetic.CLogHeightFinrank

set_option autoImplicit false
noncomputable section
namespace MixedShimura.C
open Matrix Complex
open PureShimura (MatrixMatrixSumStruct ad matrix_linear_mem_lem_2370 mvpoly_poly_eq_lem_10 arithmeticAction)
open PureShimura.L (MatrixLinearNs2814 det_ne_zero_lem_14 sum_eq_zero_lem_176 artinGaloisDef_1108 matrix_linear_eq_lem_8980 det_ne_zero_lem_166)
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {J₀ J : Fin n → ℝ} {Γ : Subgroup (GL (Fin n) ℤ)} {k : ℕ}

variable (L J₀ Γ) in
structure ArtinGaloisNs1316 {d : ℕ} (k : ℕ) (f : (Fin n → Fin d → ℂ) → ℂ) : Prop where
  holo : AnalyticOn ℂ f {B | ∃ J, mvpolyPolyDef_48 L J₀ J B}
  wt : ∀ J B, mvpolyPolyDef_48 L J₀ J B → ∀ g : Matrix (Fin d) (Fin d) ℂ, g.det ≠ 0 → f (of B * g :) * g.det ^ k = f B
  inv : ∀ γ ∈ Γ, ∀ J B, mvpolyPolyDef_48 L J₀ J B → f (artinGaloisDef_1108 ℂ γ * of B :) = f B
  bdd : ∃ C : ℝ, ∀ J B, mvpolyPolyDef_48 L J₀ J B → ‖f B‖ ^ 2 * ‖((of B)ᴴ * matrix_linear_mem_lem_2370 L ℂ * of B).det‖ ^ k ≤ C
variable (L J₀ Γ) in
def norm_ne_zero_of_deriv_inj_lem (d : ℕ) : Set ((Fin n → ℝ) → ℂ) := {F | ∃ (k : ℕ) (f : (Fin n → Fin d → ℂ) → ℂ), ArtinGaloisNs1316 L J₀ Γ k f ∧
  ∀ J ∈ PureShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀, F J = 0 ↔ ∀ B, mvpolyPolyDef_48 L J₀ J B → f B = 0}

theorem artin_galois_eq_lem_2050 : PureShimura.Closed2 L J₀ Γ = OptimalSubvarieties.Closed2 (PureShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀) (norm_ne_zero_of_deriv_inj_lem L J₀ Γ (PureShimura.matrixLinearDef_510 L J₀)) := by
  classical
  ext W
  constructor
  · rintro ⟨T, t, rfl⟩
    refine ⟨(fun f J => if ∀ B, mvpolyPolyDef_48 L J₀ J B → f B = 0 then 0 else 1) '' T, ?_, Set.ext fun J => and_congr_right fun _ => ?_⟩
    · rintro _ ⟨f, m, rfl⟩
      obtain ⟨k, a, b, c, d⟩ := t f m
      exact ⟨k, f, ⟨a, b, c, d⟩, fun J _ => by simp⟩
    · rw [Set.forall_mem_image]
      exact forall₂_congr fun f _ => show (∀ B, mvpolyPolyDef_48 L J₀ J B → f B = 0) ↔ _ by simp
  · rintro ⟨T, t, rfl⟩
    refine ⟨{f | (∃ k, PureShimura.IsForm L J₀ Γ k f) ∧ ∃ F ∈ T, ∀ J ∈ PureShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀, F J = 0 ↔ ∀ B, mvpolyPolyDef_48 L J₀ J B → f B = 0},
      fun f m => m.1, Set.ext fun J => and_congr_right fun j => ⟨fun e f ⟨_, F, p, q⟩ => (q J j).1 (e F p), fun e F p => ?_⟩⟩
    obtain ⟨k, f, ⟨a, b, c, d⟩, q⟩ := t p
    exact (q J j).2 (e f ⟨⟨k, a, b, c, d⟩, F, p, q⟩)

theorem core_arithmetic_eq_of_matrix_lem_842 {d : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (s : Set (Fin n → Fin d → ℂ)) :
    AnalyticOn ℂ (fun B : Fin n → Fin d → ℂ => (fun i j => (M * of B) i j : Fin n → Fin d → ℂ)) s :=
  (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := Fin n → Fin d → ℂ) (F' := Fin n → Fin d → ℂ)
    { toFun := fun B i j => (M * of B) i j
      map_add' := fun a b => Matrix.mul_add M (of a) (of b)
      map_smul' := fun c a => Matrix.mul_smul M c (of a) }).analyticOn s

theorem IsArtinGaloisLtPred2 (μ₀ : Fin n → ℂ) (f : MatrixLinearNs718 (coreArithmeticDef_2132 L) μ₀ → ℂ) (s : Fin n → ℂ) (hs : s ∈ matrixLinearDef_1292 L 0 ℂ 2) (B : MatrixLinearNs718 (coreArithmeticDef_2132 L) μ₀) :
    f ((1 + ad L ℂ s)ᵀ * of B :) = OptimalSubvarieties.complexAnalyticDef_42 (matrix_det_eq_lem_2 ℂ 0 ⬝ᵥ s) * f B := by
  rw [mvpoly_poly_mem_lem_80 two_ne_zero hs, sum_eq_zero_lem_176, add_zero, transpose_one, Matrix.one_mul, dotProduct_zero, OptimalSubvarieties.complexAnalyticDef_42, mul_zero, exp_zero, one_mul]
  rfl

theorem coeff_prop_of_nat_deg_sum_lem_6 {μ₀ : Fin n → ℂ} {s : Finset (Fin n → ℚ)} {f : (Fin n → ℚ) → MatrixLinearNs718 (coreArithmeticDef_2132 L) μ₀ → ℂ}
    (h : ∀ χ ∈ s, IsForm (coreArithmeticDef_2132 L) μ₀ Γ k χ (f χ)) : IsForm (coreArithmeticDef_2132 L) μ₀ Γ k 0 fun B => ∑ χ ∈ s, f χ B where
  holo := Finset.analyticOn_fun_sum s fun χ m => (h χ m).holo
  wt μ B b g e := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun χ m => (h χ m).wt μ B b g e
  inv γ c μ B b := Finset.sum_congr rfl fun χ m => (h χ m).inv γ c μ B b
  index t ht _ B _ := IsArtinGaloisLtPred2 μ₀ (fun B => ∑ χ ∈ s, f χ B) t ht B
  bdd μ B b := by
    choose! C c using fun χ m => (h χ m).bdd μ B b
    exact ⟨∑ χ ∈ s, C χ, fun a p => (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ m => c χ m a p)⟩

theorem matrix_linear_iff_lem_386 (h : J₀ ∈ PureShimura.matrix_linear_nonempty_lem_12 L) {d : ℕ} (hd : d = PureShimura.matrixLinearDef_510 L J₀) {f : (Fin n → Fin d → ℂ) → ℂ} (m : ArtinGaloisNs1316 L J₀ Γ k f)
    {F : Fin n → Fin d → ℂ} (p : mvpolyPolyDef_48 L J₀ J F) : (∀ B, mvpolyPolyDef_48 L J₀ J B → f B = 0) ↔ f F = 0 := by
  refine ⟨fun e => e F p, fun e B q => ?_⟩
  obtain ⟨B₀, b, c⟩ := frames h hd p.1
  obtain ⟨-, u, u1, core_arithmetic_eq_lem_20322⟩ := c F p
  obtain ⟨-, v, v1, v2⟩ := c B q
  have e1 : f F * u.det ^ k = f B₀ := (congrArg (fun x => f x * u.det ^ k) core_arithmetic_eq_lem_20322).trans (m.wt J B₀ b u u1)
  have e2 : f B * v.det ^ k = f B₀ := (congrArg (fun x => f x * v.det ^ k) v2).trans (m.wt J B₀ b v v1)
  rw [← e1, e, zero_mul] at e2
  exact (mul_eq_zero.1 e2).resolve_right (pow_ne_zero _ v1)

theorem matrix_mem_lem_10 (γ : GL (Fin n) ℤ) : (γ.1.map (Int.cast : ℤ → ℝ)).map ofReal = artinGaloisDef_1108 ℂ γ := Matrix.ext fun _ _ => ofReal_intCast _

theorem up (h : J₀ ∈ PureShimura.matrix_linear_nonempty_lem_12 L) (ar : ∀ γ ∈ Γ, PureShimura.IsMatrixLinearEqPred634 L J₀ γ) {f : MatrixLinearNs718 (coreArithmeticDef_2132 L) (absDef_232 J₀) → ℂ} (m : ArtinGaloisNs1316 L J₀ Γ k f) :
    IsForm (coreArithmeticDef_2132 L) (absDef_232 J₀) Γ k 0 fun B => f fun i j => ((matrix_linear_mem_lem_2370 L ℂ)⁻¹ * of B) i j := by
  have c : ∀ F : Matrix (Fin n) (Fin (matrixLinearDef_510 (coreArithmeticDef_2132 L) (absDef_232 J₀))) ℂ, (matrix_linear_mem_lem_2370 L ℂ)⁻¹ * (matrix_linear_mem_lem_2370 L ℂ * F) = F := fun F =>
    nonsing_inv_mul_cancel_left _ F (det_ne_zero_lem_14 (R := ℂ) h).isUnit
  refine ⟨m.holo.comp (core_arithmetic_eq_of_matrix_lem_842 _ _) ?_, fun μ B b g e => ?_, fun γ g μ B b => ?_,
    fun s hs _ B _ => IsArtinGaloisLtPred2 _ (fun B => f fun i j => ((matrix_linear_mem_lem_2370 L ℂ)⁻¹ * of B) i j) s hs B, fun μ B b => ?_⟩
  · rintro B ⟨μ, b⟩
    obtain ⟨J, F, p, rfl, rfl⟩ := submodule_eq_lem_74 h b
    exact ⟨J, show mvpolyPolyDef_48 L J₀ J ((matrix_linear_mem_lem_2370 L ℂ)⁻¹ * (matrix_linear_mem_lem_2370 L ℂ * of F) :) by rwa [c]⟩
  all_goals obtain ⟨J, F, p, rfl, rfl⟩ := submodule_eq_lem_74 h b
  · show f ((matrix_linear_mem_lem_2370 L ℂ)⁻¹ * (matrix_linear_mem_lem_2370 L ℂ * of F * g) :) * _ = f ((matrix_linear_mem_lem_2370 L ℂ)⁻¹ * (matrix_linear_mem_lem_2370 L ℂ * of F) :)
    rw [Matrix.mul_assoc, c, c]
    exact m.wt J F p g e
  · obtain ⟨J', F', p', -, e1, e2, -⟩ := matrix_linear_prop_lem_1724 h ((matrix_linear_iff_lem_828 h).2 (ar γ g)) p
    rw [matrix_mem_lem_10] at e1 e2
    show f ((matrix_linear_mem_lem_2370 L ℂ)⁻¹ * ((artinGaloisDef_1108 ℂ γ)ᵀ * (matrix_linear_mem_lem_2370 L ℂ * of F)) :) = f ((matrix_linear_mem_lem_2370 L ℂ)⁻¹ * (matrix_linear_mem_lem_2370 L ℂ * of F) :)
    rw [e2, c, c, e1]
    exact (m.inv γ g J' F' p').symm
  · obtain ⟨C, q⟩ := m.bdd
    obtain ⟨B₀, -, r⟩ := frames h (abs_mem_of_submodule_matrix_lem_4 h) p.1
    have r := pow_pos (norm_pos_iff.2 (r F p).1) k
    refine ⟨√(C / ‖((of F)ᴴ * matrix_linear_mem_lem_2370 L ℂ * of F).det‖ ^ k), fun a u => Real.le_sqrt_of_sq_le ((le_div_iff₀ r).2 ?_)⟩
    obtain ⟨J', F', p', -, -, e2, matrix_linear_eq_lem_9940⟩ := matrix_linear_prop_lem_1724 h u p
    show ‖f ((matrix_linear_mem_lem_2370 L ℂ)⁻¹ * ((a.map ofReal)ᵀ * (matrix_linear_mem_lem_2370 L ℂ * of F)) :)‖ ^ 2 * _ ≤ C
    rw [e2, c, matrix_linear_eq_lem_9940]
    exact q J' F' p'

theorem ideal_prime_eq_zero_lem (h : J₀ ∈ PureShimura.matrix_linear_nonempty_lem_12 L) (ar : ∀ γ ∈ Γ, PureShimura.IsMatrixLinearEqPred634 L J₀ γ) {f : MatrixLinearNs718 (coreArithmeticDef_2132 L) (absDef_232 J₀) → ℂ}
    (m : IsForm (coreArithmeticDef_2132 L) (absDef_232 J₀) Γ k 0 f) : ArtinGaloisNs1316 L J₀ Γ k fun F => f fun i j => (matrix_linear_mem_lem_2370 L ℂ * of F) i j := by
  refine ⟨m.holo.comp (core_arithmetic_eq_of_matrix_lem_842 _ _) fun F ⟨J, p⟩ => ⟨_, (matrix_linear_iff_lem_922 h F).2 p⟩, fun J F p g e => ?_, fun γ g J F p => ?_, ?_⟩
  · show f (matrix_linear_mem_lem_2370 L ℂ * (of F * g) :) * _ = _
    rw [← Matrix.mul_assoc]
    exact m.wt _ _ ((matrix_linear_iff_lem_922 h F).2 p) g e
  · refine Eq.trans (congrArg f ?_) (m.inv γ⁻¹ (inv_mem g) _ _ ((matrix_linear_iff_lem_922 h F).2 p))
    show matrix_linear_mem_lem_2370 L ℂ * (artinGaloisDef_1108 ℂ γ * of F) = (artinGaloisDef_1108 ℂ γ⁻¹)ᵀ * (matrix_linear_mem_lem_2370 L ℂ * of F)
    conv_lhs => rw [← det_ne_zero_lem_166 (ar _ (inv_mem g))]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (artinGaloisDef_1108 ℂ γ⁻¹), (matrix_linear_eq_lem_8980 γ).2, Matrix.one_mul, Matrix.mul_assoc]
  · obtain ⟨B₀, b, c⟩ := frames h (abs_mem_of_submodule_matrix_lem_4 h) (mem_connectedComponentIn h)
    obtain ⟨C, q⟩ := m.bdd _ _ ((matrix_linear_iff_lem_922 h B₀).2 b)
    refine ⟨C ^ 2 * ‖((of B₀)ᴴ * matrix_linear_mem_lem_2370 L ℂ * of B₀).det‖ ^ k, fun J F p => ?_⟩
    obtain ⟨a, u, e⟩ := trans h p.1
    obtain ⟨J', F', p', e0, -, e2, matrix_linear_eq_lem_9940⟩ := matrix_linear_prop_lem_1724 h u b
    obtain rfl : J' = J := mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 u.1.isUnit) (e0.trans e.symm)
    obtain ⟨B, -, r⟩ := frames h (abs_mem_of_submodule_matrix_lem_4 h) p.1
    obtain ⟨-, v, v1, v2⟩ := r F p
    obtain ⟨-, w, abelianHeightsDef_260, complexAnalyticDef_38⟩ := r F' p'
    have z : of F = of F' * (w⁻¹ * v) := by rw [v2, complexAnalyticDef_38, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ abelianHeightsDef_260.isUnit]
    have matrix_linear_mem_lem_1776 : (w⁻¹ * v).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero (isUnit_nonsing_inv_det _ abelianHeightsDef_260.isUnit).ne_zero v1
    generalize w⁻¹ * v = t at z matrix_linear_mem_lem_1776
    have y := m.wt _ _ ((matrix_linear_iff_lem_922 h F').2 p') t matrix_linear_mem_lem_1776
    have x := q a u
    change ‖f ((a.map ofReal)ᵀ * (matrix_linear_mem_lem_2370 L ℂ * of B₀) :)‖ ≤ C at x
    change f (matrix_linear_mem_lem_2370 L ℂ * of F' * t :) * _ = f (matrix_linear_mem_lem_2370 L ℂ * of F' :) at y
    rw [e2, ← y, Matrix.mul_assoc, ← z, norm_mul, norm_pow] at x
    show ‖f (matrix_linear_mem_lem_2370 L ℂ * of F :)‖ ^ 2 * _ ≤ _
    generalize ‖f (matrix_linear_mem_lem_2370 L ℂ * of F :)‖ = N, norm_nonneg (f (matrix_linear_mem_lem_2370 L ℂ * of F :)) = hN at x ⊢
    rw [matrix_linear_eq_lem_9940, z, MatrixLinearNs642.MatrixLinearNs1136.matrixMatrixDef_4, mul_pow, ← mul_assoc, ← pow_mul, mul_comm 2 k, pow_mul, ← mul_pow]
    gcongr

theorem ideal_submodule_iff_lem_10 (U : Set (Fin n → ℚ)) :
    absDef_232 J ∈ OptimalSubvarieties.submoduleDef_192 ℂ U ↔ J ∈ Submodule.span ℝ ((fun (x : Fin n → ℚ) (i : Fin n) => (x i : ℝ)) '' U) := by
  refine ⟨fun m => ?_, fun m => Submodule.smul_mem _ (-I) (x := mvpoly_poly_eq_lem_10 J) ?_⟩
  · rw [← inj_eq_lem_158 J, ← one_smul ℂ (absDef_232 J)]
    generalize absDef_232 J = z at m
    generalize (1 : ℂ) = c
    induction m using Submodule.span_induction generalizing c with
    | mem x p =>
      obtain ⟨x, p, rfl⟩ := p
      convert Submodule.smul_mem _ (-c.im) (Submodule.subset_span (Set.mem_image_of_mem _ p)) using 1
      funext i; simp [mvpolyPolyIdealDef_138]
    | zero => convert Submodule.zero_mem _; funext i; simp [mvpolyPolyIdealDef_138]
    | add x y _ _ p q => convert Submodule.add_mem _ (p c) (q c) using 1; funext i; simp [mvpolyPolyIdealDef_138]; ring
    | smul a x _ p => rw [smul_smul]; exact p _
  · induction m using Submodule.span_induction with
    | mem x p =>
      obtain ⟨x, p, rfl⟩ := p
      exact Submodule.subset_span ⟨x, p, funext fun i => by simp [mvpoly_poly_eq_lem_10]⟩
    | zero => convert Submodule.zero_mem _; funext i; simp [mvpoly_poly_eq_lem_10]
    | add x y _ _ p q => convert Submodule.add_mem _ p q using 1; funext i; simp [mvpoly_poly_eq_lem_10]
    | smul a x _ p => convert Submodule.smul_mem _ (a : ℂ) p using 1; funext i; simp [mvpoly_poly_eq_lem_10]

theorem matrix_linear_iff_lem_632 {J' : Fin n → ℝ} : Eqv (coreArithmeticDef_2132 L) Γ (absDef_232 J) (absDef_232 J') ↔ ∃ γ ∈ Γ, J' = arithmeticAction γ J := by
  have e : ∀ γ : GL (Fin n) ℤ, (γ.1.map (Int.cast : ℤ → ℂ) * (1 + ad L ℂ 0)) *ᵥ absDef_232 J = absDef_232 (arithmeticAction γ J) := fun γ => by
    rw [sum_eq_zero_lem_176, add_zero, mul_one, arithmeticAction, ← matrix_linear_ne_zero_of_matrix_lem_26, matrix_mem_lem_10]
  refine exists_congr fun γ => and_congr_right fun _ => ⟨fun ⟨s, m, p⟩ => ?_, fun p => ⟨0, zero_mem _, p ▸ (e γ).symm⟩⟩
  obtain rfl : s = 0 := by
    refine (Submodule.mem_bot ℂ).1 (Submodule.span_le.2 ?_ m)
    rintro _ ⟨x, p, rfl⟩
    obtain rfl : x = 0 := p
    exact funext fun i => Rat.cast_zero
  exact inj_eq_lem_140 (p.trans (e γ))

theorem matrix_linear_eq_lem_10662 : IsCoreArithmeticEqPred1584 := fun H n L J₀ Γ h ar => by
  have z := H n (coreArithmeticDef_2132 L) (absDef_232 J₀) Γ (core_arithmetic_mem_lem_1060 L J₀ h) ⟨fun γ g => (matrix_linear_iff_lem_828 h).2 (ar.1 γ g),
    ar.2.imp fun T t => ⟨t.1, fun γ g => t.2 γ ((matrix_linear_iff_lem_828 h).1 g)⟩⟩
  have mp : Set.MapsTo absDef_232 (PureShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀) (MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 (coreArithmeticDef_2132 L) (absDef_232 J₀)) := fun J j => (core_arithmetic_mem_lem_390 h).2 j
  have ac : ∀ γ ∈ Γ, ∀ J ∈ PureShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀, arithmeticAction γ J ∈ PureShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀ := fun γ g J j => (ar.1 γ g).2.le ⟨J, j, rfl⟩
  have deriv_norm_integral_le_lem_2 : ∀ U, IsAbsExistsPred6 (coreArithmeticDef_2132 L) (absDef_232 J₀) U = absDef_232 '' PureShimura.IsAbsExistsPred6 L J₀ U := fun U => Set.ext fun μ =>
    ⟨fun m => by
      obtain ⟨J, j, rfl⟩ := (closed_eq_lem_2 h).le m.1
      exact ⟨J, ⟨j, (ideal_submodule_iff_lem_10 _).1 m.2⟩, rfl⟩, by
      rintro ⟨J, j, rfl⟩
      exact ⟨mp j.1, (ideal_submodule_iff_lem_10 _).2 j.2⟩⟩
  have hl : ∀ U, {J | ∃ γ ∈ Γ, ∃ J' ∈ PureShimura.IsAbsExistsPred6 L J₀ U, J = arithmeticAction γ J'} =
      PureShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀ ∩ absDef_232 ⁻¹' OptimalSubvarieties.IsAbsExistsPred14 (Eqv (coreArithmeticDef_2132 L) Γ) (IsAbsExistsPred6 (coreArithmeticDef_2132 L) (absDef_232 J₀) U) := fun U => Set.ext fun J => by
    rw [deriv_norm_integral_le_lem_2]
    constructor
    · rintro ⟨γ, g, J', j, rfl⟩
      exact ⟨ac γ g J' j.1, _, ⟨J', j, rfl⟩, matrix_linear_iff_lem_632.2 ⟨γ, g, rfl⟩⟩
    · rintro ⟨-, _, ⟨J', j, rfl⟩, e⟩
      obtain ⟨γ, g, e⟩ := matrix_linear_iff_lem_632.1 e
      exact ⟨γ, g, J', j, e⟩
  replace z := core_arithmetic_eq_lem_6820 (𝓕 := norm_ne_zero_of_deriv_inj_lem L J₀ Γ (matrixLinearDef_510 (coreArithmeticDef_2132 L) (absDef_232 J₀))) (S := PureShimura.WittSubspaceNs904 L J₀ Γ) (R := fun p q => ∃ γ ∈ Γ, q = arithmeticAction γ p)
    (𝓖 := forms (coreArithmeticDef_2132 L) (absDef_232 J₀) Γ) (T := WittSubspaceNs904 (coreArithmeticDef_2132 L) (absDef_232 J₀) Γ) (R' := Eqv (coreArithmeticDef_2132 L) Γ) (closed_eq_lem_2 h).symm
    (log_height_finrank_ne_zero_lem_6 mp fun F ⟨k, s, f, a, b⟩ => ⟨F ∘ absDef_232, ⟨k, _, ideal_prime_eq_zero_lem h ar.1 (coeff_prop_of_nat_deg_sum_lem_6 fun χ m => (a χ m).1), fun J j => by
      obtain ⟨B, p, -⟩ := frames h (abs_mem_of_submodule_matrix_lem_4 h) j
      exact ⟨fun e B p => (b _ _ ((matrix_linear_iff_lem_922 h B).2 p)).1 e, fun e => (b _ _ ((matrix_linear_iff_lem_922 h B).2 p)).2 (e B p)⟩⟩,
      fun _ _ => Iff.rfl⟩)
    (log_height_finrank_exists_lem_10 mp fun F ⟨k, f, a, b⟩ => ⟨F ∘ mvpolyPolyIdealDef_138, ⟨k, {0}, fun _ B => f fun i j => ((matrix_linear_mem_lem_2370 L ℂ)⁻¹ * of B) i j, fun χ m => by
      rw [Finset.mem_singleton.1 m]
      exact ⟨up h ar.1 a, fun χ' m' x _ => by rw [Finset.mem_singleton.1 m']⟩, fun μ B p => by
      obtain ⟨J, E, q, rfl, rfl⟩ := submodule_eq_lem_74 h p
      rw [Finset.sum_singleton, Function.comp_apply, inj_eq_lem_158, b J q.1, matrix_linear_iff_lem_386 h (abs_mem_of_submodule_matrix_lem_4 h) a q]
      show _ ↔ f ((matrix_linear_mem_lem_2370 L ℂ)⁻¹ * (matrix_linear_mem_lem_2370 L ℂ * of E) :) = 0
      rw [nonsing_inv_mul_cancel_left _ _ (det_ne_zero_lem_14 (R := ℂ) h).isUnit]
      rfl⟩, fun J _ => by rw [Function.comp_apply, inj_eq_lem_158]⟩)
    (fun W => ⟨fun ⟨U, a, b, c⟩ => ⟨_, ⟨U, a, bot_le, deriv_norm_integral_le_lem_2 U ▸ b.image _, rfl⟩, c.trans (hl U)⟩,
      fun ⟨_, ⟨U, a, _, b, c⟩, e⟩ => ⟨U, a, (deriv_norm_integral_le_lem_2 U ▸ b).of_image, by rw [e, c, hl]⟩⟩)
    (fun p hp q => ⟨fun ⟨γ, g, e⟩ => ⟨e ▸ ac γ g p hp, matrix_linear_iff_lem_632.2 ⟨γ, g, e⟩⟩, fun e => matrix_linear_iff_lem_632.1 e.2⟩) z
  rw [show Module.finrank ℚ (coreArithmeticDef_2132 L).u = 0 from finrank_bot ℚ _, Nat.sub_zero, abs_mem_of_submodule_matrix_lem_4 h] at z
  unfold PureShimura.WellDefined PureShimura.AtypFinite PureShimura.Atypical PureShimura.Optimal PureShimura.defect PureShimura.dim PureShimura.chains_2 PureShimura.Subvariety
  rw [artin_galois_eq_lem_2050]
  refine ⟨⟨fun x hx => ?_, z.1.2.2⟩, z.2⟩
  have := z.1.1 x hx
  rwa [show OptimalSubvarieties.IsAbsExistsPred14 (fun p q => ∃ γ ∈ Γ, q = arithmeticAction γ p) {x} = {q | ∃ γ ∈ Γ, q = arithmeticAction γ x} from
    Set.ext fun _ => exists_eq_left] at this
end MixedShimura.C
