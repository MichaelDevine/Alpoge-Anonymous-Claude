import Proofs.Submodule.FinrankSubmoduleLinearMapEqZero4
import Proofs.MvPolynomial.MvpolyMatrixDet245
import Proofs.General.AuxLeLemmas198
import Proofs.Polynomial.PolyMatrixRingHomEqZero
import Proofs.Matrix.MatrixRingHomComplex5
import Proofs.Matrix.MatrixDetTrace45
import Proofs.Matrix.MatrixSubmoduleLinearMap79

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs475.AuxNs2754
open aux_sym_6671 aux_sym_6671.AuxStruct54 aux_sym_6671.L Matrix Complex Filter Topology
open aux_sym_6671.N.A (AuxStruct67 aux_sym_6353)
open aux_sym_6671.N (AuxNs120 complexDef_122)
open aux_sym_6671.N.aux_sym_10325 (aux_sym_4428 aux_decl_176 aux_decl_511 aux_sym_1750)
open aux_sym_6671.N.MatrixDetNs5 (aux_sym_5904 aux_sym_9621 subalgebraComplexAnalyticDef_2 complex_analytic_iff_lem_4 aux_sym_5776)
open aux_sym_6671.aux_sym_10665.Y (aux_sym_489 aux_lem_340 aux_sym_8472 aux_lem_30529 aux_lem_12298 aux_eq_lem_1009 aux_eq_lem_5899 grw aux_eq_lem_11619 aux_sym_6847)
open scoped aux_sym_6671.N.aux_sym_10325
variable {D : AuxStruct54} {x y e h f a b a' b' : aux_sym_3583 D.n ℝ} {t : ℝ}

abbrev Q (y : aux_sym_3583 D.n ℝ) := aux_sym_6353 (aux_sym_4428 D) (aux_decl_176 D y)
theorem aux_sym_10146 {A : aux_sym_5046 D.n ℝ} (m : ad D.L ℝ y ^ 3 = A) (u : aux_sym_3583 D.n ℝ) : ⁅y, ⁅y, ⁅y, u⁆⁆⁆ = A *ᵥ u := by
  rw [← m, pow_three, ← mulVec_mulVec, ← mulVec_mulVec]; rfl
theorem aux_sym_283 (m : y ∈ aux_sym_8060 D.L) : aux_sym_3628 (aux_sym_4428 D) (aux_decl_176 D y) y := { aux_decl_511 m with
  aux_sym_5344 := fun u => by
    show (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) *ᵥ u = u + (2 : ℝ) • ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ u
    rw [add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_mulVec]
  aux_sym_3044 := fun u => (aux_sym_10146 m.1 u).trans (neg_mulVec _ _) }
theorem aux_sym_9222 (T : AuxNs2322 e h f) : aux_sym_6445 e h f := ⟨fun u => (aux_sym_10146 T.1 u).trans (zero_mulVec u), T.2.1, T.2.2.1, T.2.2.2.trans (neg_smul _ _).symm⟩
theorem aux_sym_1323 (m : y ∈ aux_sym_8060 D.L) (u : aux_sym_3583 D.n ℝ) : Q y ⁅y, u⁆ ⁅y, u⁆ ≤ Q y u u := by
  have P := aux_sym_283 m
  have := P.aux_sym_4426 (u + ⁅y, ⁅y, u⁆⁆)
  simp only [map_add, LinearMap.add_apply, P.aux_sym_1492, P.aux_eq_lem_11920 ⁅y, ⁅y, u⁆⁆ u] at this
  linarith [P.aux_decl_331 u ⁅y, u⁆, P.aux_decl_331 ⁅y, u⁆ u, P.aux_decl_130 y u ⁅y, u⁆]
theorem aux_lem_420 (m : y ∈ aux_sym_8060 D.L) (u v : aux_sym_3583 D.n ℝ) : Q y (u - v) (u - v) ≤ 2 * (Q y u u + Q y v v) ∧ 2 * Q y u v ≤ Q y u u + Q y v v := by
  have a := (aux_sym_283 m).aux_sym_4426 (u + v)
  have b := (aux_sym_283 m).aux_sym_4426 (u - v)
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, (aux_sym_283 m).aux_eq_lem_11920 v u] at a b ⊢
  constructor <;> linarith

def aux_sym_822 (a b : aux_sym_3583 D.n ℝ) : aux_sym_3583 D.n ℂ := aux_sym_135 a + I • aux_sym_135 b
theorem aux_eq_lem_10035 (v : aux_sym_3583 D.n ℂ) : ∃ a b, v = aux_sym_822 a b := ⟨fun i => (v i).re, fun i => (v i).im, funext fun i => by simp [aux_sym_822, aux_sym_135, mul_comm I]⟩
theorem aux_eq_lem_16185 : aux_sym_135 a = aux_sym_822 a 0 := funext fun i => by simp [aux_sym_822, aux_sym_135]
theorem aux_lem_26493 (k : aux_sym_822 a b = aux_sym_822 a' b') : a = a' ∧ b = b' :=
  ⟨funext fun i => by simpa [aux_sym_822, aux_sym_135] using congrArg re (congrFun k i), funext fun i => by simpa [aux_sym_822, aux_sym_135] using congrArg im (congrFun k i)⟩
theorem aux_eq_lem_15375 : I • aux_sym_822 a b = aux_sym_822 (-b) a := funext fun i => by apply Complex.ext <;> simp [aux_sym_822, aux_sym_135]
theorem aux_eq_lem_7954 (M : aux_sym_5046 D.n ℝ) : M.map ofReal *ᵥ aux_sym_822 a b = aux_sym_822 (M *ᵥ a) (M *ᵥ b) := by rw [aux_sym_822, mulVec_add, mulVec_smul, aux_eq_lem_11619, aux_eq_lem_11619, aux_sym_822]
theorem aux_eq_lem_10303 : ad D.L ℂ (aux_sym_135 y) *ᵥ aux_sym_822 a b = aux_sym_822 ⁅y, a⁆ ⁅y, b⁆ := by rw [complex_eq_lem_106, aux_eq_lem_7954]; rfl
theorem aux_eq_lem_8649 : (star (aux_sym_822 a b) ⬝ᵥ (D.aux_sym_6532 y).map ofReal *ᵥ aux_sym_822 a' b').re = Q y a a' + Q y b b' := by
  rw [aux_eq_lem_7954, aux_sym_1750, aux_sym_1750]
  generalize D.aux_sym_6532 y *ᵥ a' = c, D.aux_sym_6532 y *ᵥ b' = d
  simp [dotProduct, aux_sym_822, aux_sym_135, Finset.sum_add_distrib]
theorem aux_eq_lem_2024 : aux_sym_228 D y (aux_sym_135 a) = Q y a a := by rw [aux_eq_lem_16185, aux_sym_228, aux_eq_lem_8649]; simp
theorem aux_eq_lem_11129 (m : y ∈ aux_sym_8060 D.L) : D.pm y *ᵥ aux_sym_822 a b = aux_sym_822 ((-2⁻¹ : ℝ) • ⁅y, ⁅y, a - ⁅y, b⁆⁆⁆) ((2⁻¹ : ℝ) • ⁅y, a - ⁅y, b⁆⁆) := by
  rw [AuxStruct54.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, AuxStruct54.aux_sym_905, aux_eq_lem_10303, aux_eq_lem_10303, lie_sub, lie_sub, (aux_sym_283 m).aux_sym_3044]
  generalize ⁅y, ⁅y, a⁆⁆ = p, ⁅y, ⁅y, b⁆⁆ = q
  generalize ⁅y, a⁆ = r, ⁅y, b⁆ = s
  funext i
  apply Complex.ext <;> simp [aux_sym_822, aux_sym_135] <;> ring
theorem aux_eq_lem_8684 (m : y ∈ aux_sym_8060 D.L) : aux_sym_228 D y (D.pm y *ᵥ aux_sym_822 a b) = Q y ⁅y, a - ⁅y, b⁆⁆ ⁅y, a - ⁅y, b⁆⁆ / 2 := by
  rw [aux_eq_lem_11129 m, aux_sym_228, aux_eq_lem_8649]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, (aux_sym_283 m).aux_sym_1492]
  ring
theorem aux_lem_32270 : D.e2 ((I * t) • aux_sym_135 e) *ᵥ aux_sym_822 a b =
    aux_sym_822 (a - (t ^ 2 / 2) • ⁅e, ⁅e, a⁆⁆ - t • ⁅e, b⁆) (b + t • ⁅e, a⁆ - (t ^ 2 / 2) • ⁅e, ⁅e, b⁆⁆) := by
  simp only [AuxStruct54.e2, aux_sym_8511, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, mulVec_smul, aux_eq_lem_10303]
  generalize ⁅e, ⁅e, a⁆⁆ = p, ⁅e, ⁅e, b⁆⁆ = q
  generalize ⁅e, a⁆ = r, ⁅e, b⁆ = s
  funext i
  apply Complex.ext <;> simp [aux_sym_822, aux_sym_135] <;> ring
theorem aux_decl_43 (m : y ∈ aux_sym_8060 D.L) (r w : aux_sym_3583 D.n ℂ) : ‖star r ⬝ᵥ (D.aux_sym_6532 y).map ofReal *ᵥ w‖ ≤ (aux_sym_228 D y r + aux_sym_228 D y w) / 2 := by
  obtain ⟨c, c1, k⟩ := exists_norm_eq_mul_self (star r ⬝ᵥ (D.aux_sym_6532 y).map ofReal *ᵥ w)
  have g : aux_sym_228 D y (c • w) = aux_sym_228 D y w := by
    rw [aux_sym_228, aux_sym_228, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, star_def, conj_mul', c1]; simp
  rw [← smul_eq_mul, ← dotProduct_smul, ← mulVec_smul] at k
  obtain ⟨a, b, rfl⟩ := aux_eq_lem_10035 r
  obtain ⟨a', b', s⟩ := aux_eq_lem_10035 (c • w)
  rw [← g, ← ofReal_re ‖_‖, k, s, aux_sym_228, aux_sym_228, aux_eq_lem_8649, aux_eq_lem_8649, aux_eq_lem_8649]
  linarith [(aux_lem_420 m a a').2, (aux_lem_420 m b b').2]

theorem aux_decl_416 (c : ad D.L ℝ e ^ 3 = 0) (z : ℂ) : AuxNs120 D (D.e2 (z • aux_sym_135 e)) ∧ ∀ z', D.e2 ((z + z') • aux_sym_135 e) = D.e2 (z • aux_sym_135 e) * D.e2 (z' • aux_sym_135 e) := by
  have k : ad D.L ℂ (aux_sym_135 e) ^ 3 = 0 := by
    rw [complex_eq_lem_106]; exact (map_pow ofRealHom.mapMatrix _ 3).symm.trans (by rw [c, map_zero])
  refine ⟨(aux_lem_11768 D).1 _ (by rw [aux_sym_8511, smul_pow, k, smul_zero]), fun z' => ?_⟩
  rw [add_smul, AuxStruct54.e2, aux_sym_5935]
  rw [pow_three'] at k
  exact aux_eq_lem_7702 (by simp [aux_sym_8511, smul_comm z]) (by simp [aux_sym_8511, k]) (by simp [aux_sym_8511, k])
def aux_sym_7356 (e : aux_sym_3583 D.n ℝ) (s : ℝ) : aux_sym_5046 D.n ℝ := 1 + s • ad D.L ℝ e + (s ^ 2 / 2) • (ad D.L ℝ e * ad D.L ℝ e)
theorem complex_eq_lem_504 (s : ℝ) : D.e2 ((s : ℂ) • aux_sym_135 e) = (aux_sym_7356 e s).map ofReal := by
  rw [AuxStruct54.e2, aux_sym_8511, complex_eq_lem_106, smul_pow, pow_two (Matrix.map _ _)]
  ext i j
  simp [aux_sym_7356, mul_apply, one_apply, apply_ite]
  ring
theorem aux_eq_lem_369 {g : aux_sym_5046 D.n ℝ} (k : AuxNs120 D (g.map ofReal)) : (∀ u v : aux_sym_3583 D.n ℝ, ⁅g *ᵥ u, g *ᵥ v⁆ = g *ᵥ ⁅u, v⁆) ∧
    ∀ y u v, Q (g *ᵥ y) (g *ᵥ u) (g *ᵥ v) = Q y u v := by
  have j : AuxNs120 D g := ⟨isUnit_iff_ne_zero.2 fun z => k.1.ne_zero ((ofRealHom.map_det g).symm.trans (by rw [z, map_zero])), fun u =>
    Matrix.map_injective ofReal_injective ((Matrix.map_mul (f := ofRealHom)).trans (Eq.trans
      (by have := k.2 (aux_sym_135 u); simp only [aux_eq_lem_11619, complex_eq_lem_106] at this; exact this) (Matrix.map_mul (f := ofRealHom)).symm))⟩
  refine ⟨fun u v => (aux_sym_10576.aux_sym_1028 j.2 u v).symm, fun y u v => ?_⟩
  rw [aux_sym_1750, aux_sym_1750, aux_sym_10665.P.aux_eq_lem_12043 j, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, mulVec_mulVec v,
    nonsing_inv_mul _ j.1, one_mulVec, one_mulVec]
theorem aux_sym_79 {g : aux_sym_5046 D.n ℂ} (hx : x ∈ D.X) (k : AuxNs120 D g) (T : complexDef_122 D g x y) (v : aux_sym_3583 D.n ℂ) : (D.pm x *ᵥ v = 0 → D.pm y *ᵥ g *ᵥ v = 0) ∧
    (D.aux_sym_905 x *ᵥ v = I • v → D.aux_sym_905 y *ᵥ g *ᵥ v = I • g *ᵥ v) := by
  have i := mul_nonsing_inv g k.1
  have u : aux_sym_10408 D.L (aux_sym_135 y) (aux_sym_135 y - g *ᵥ aux_sym_135 x) := by have := T.2; rwa [aux_eq_lem_15987] at this
  have aux_sym_1371 := aux_lem_30361 (aux_sym_10142 T.1)
  refine ⟨fun z => ?_, fun z => (aux_iff_lem_705 (aux_sym_10142 T.1)).1 ?_⟩
  · rw [aux_eq_lem_16556, ← (aux_sym_4638 aux_sym_1371 (u.rel aux_sym_1371)).1, aux_sym_10576.aux_decl_427 k.2 i, aux_eq_lem_10122 (mul_eq_one_comm.1 i), ← aux_eq_lem_16556 D x, ← mulVec_mulVec, ← mulVec_mulVec,
      mulVec_mulVec v, mul_eq_one_comm.1 i, one_mulVec, ← mulVec_mulVec, z, mulVec_zero, mulVec_zero]
  · rw [← aux_iff_lem_705 (aux_sym_10142 hx)] at z
    rw [aux_eq_lem_15987] at z ⊢
    exact (u.aux_sym_1626 aux_sym_1371 (aux_sym_10576.aux_sym_3044 k.2 i (aux_lem_30361 (aux_sym_10142 hx))) _).2 (aux_sym_10576.up k.2 i z)

theorem aux_lem_14866 {F : ℂ → ℂ} {A M : ℝ} {e : ℕ} (d : ∀ ζ : ℂ, 0 ≤ ζ.im → DifferentiableAt ℂ F ζ)
    (g : ∀ ζ : ℂ, 0 ≤ ζ.im → ‖F ζ‖ ≤ A * (1 + ‖ζ‖) ^ e) (b : ∀ s : ℝ, ‖F s‖ ≤ M) : ‖F I‖ ≤ M := by
  have q : ∀ w : ℂ, 0 ≤ w.re → 0 ≤ w.im → 0 ≤ ((2⁻¹ : ℝ) * (w * w)).im := fun w a b => by
    rw [im_ofReal_mul, mul_im]; nlinarith [mul_nonneg a b]
  have := PhragmenLindelof.quadrant_I (f := fun w => F ((2⁻¹ : ℝ) * (w * w))) (C := M) (z := 1 + I)
    (DifferentiableOn.diffContOnCl fun w m => by
      rw [closure_reProdIm, closure_Ioi] at m
      exact ((d _ (q w m.1 m.2)).comp w (f := fun w : ℂ => (2⁻¹ : ℝ) * (w * w)) (by fun_prop)).differentiableWithinAt)
    ⟨1, one_lt_two, e, Asymptotics.IsBigO.of_bound |A| (eventually_inf_principal.2 (.of_forall fun w m => by
      rw [Real.rpow_one, Real.exp_nat_mul, Real.norm_of_nonneg (by positivity)]
      refine (g _ (q w (le_of_lt m.1) (le_of_lt m.2))).trans (mul_le_mul (le_abs_self A) (pow_le_pow_left₀ (by positivity) ?_ e)
        (by positivity) (abs_nonneg A))
      rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (by norm_num)]
      linarith [Real.quadratic_le_exp_of_nonneg (norm_nonneg w), norm_nonneg w]))⟩
    (fun s _ => by simpa only [ofReal_mul] using b (2⁻¹ * (s * s)))
    (fun s _ => by
      rw [show ((2⁻¹ : ℝ) : ℂ) * (s * I * (s * I)) = (-(2⁻¹ * (s * s)) : ℝ) by push_cast; linear_combination 2⁻¹ * s * s * I_mul_I]
      exact b _) (by simp) (by simp)
  rwa [show ((2⁻¹ : ℝ) : ℂ) * ((1 + I) * (1 + I)) = I by push_cast; linear_combination 2⁻¹ * I_mul_I] at this

theorem aux_sym_3496 (aux_sym_6407 : N.auxDef_13518) (ch : AuxStruct23.auxDef_11976) {R : ℝ} (aux_sym_7579 : 0 ≤ R) (c : ad D.L ℝ e ^ 3 = 0) (p : AuxNs11 e) (t0 : 0 ≤ t) (hx : x ∈ D.X)
    (k : ∀ y ∈ D.X, ∀ v, aux_sym_228 D D.y₀ (D.pm D.y₀ *ᵥ D.e2 (-D.co D.y₀ y) *ᵥ v) ≤ R * aux_sym_228 D y (D.pm y *ᵥ v))
    (T : D.aux_sym_1065 ((I * t) • aux_sym_135 e) x D.y₀) (v : aux_sym_3583 D.n ℂ) : aux_sym_228 D D.y₀ (D.pm D.y₀ *ᵥ D.e2 ((I * t) • aux_sym_135 e) *ᵥ v) ≤ R * aux_sym_228 D x v := by
  generalize hr : D.pm D.y₀ *ᵥ D.e2 ((I * t) • aux_sym_135 e) *ᵥ v = r
  have m0 : ∀ {X : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {z : X → ℂ}, z ∈ 𝓡 → aux_sym_5904 𝓡 fun q => D.e2 ((z q * t) • aux_sym_135 e) := fun {_ 𝓡 _} z =>
    aux_sym_9621.e2 fun i => mul_mem (mul_mem z (𝓡.algebraMap_mem t)) (𝓡.algebraMap_mem (e i))
  have m1 : ∀ {X : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {z : X → ℂ} {ξ : X → aux_sym_3583 D.n ℂ}, z ∈ 𝓡 → aux_sym_9621 𝓡 ξ → (fun q => star r ⬝ᵥ
      (D.aux_sym_6532 D.y₀).map ofReal *ᵥ D.pm D.y₀ *ᵥ D.e2 (-ξ q) *ᵥ D.e2 ((z q * t) • aux_sym_135 e) *ᵥ v) ∈ 𝓡 := fun z ξ =>
    aux_sym_5776 (aux_sym_9621.const _) ((aux_sym_5904.const _).aux_sym_192 ((aux_sym_5904.const _).aux_sym_192 (ξ.aux_sym_191.e2.aux_sym_192 ((m0 z).aux_sym_192 (aux_sym_9621.const v)))))
  have o : ∀ z : ℂ, 0 ≤ z.im → complexDef_122 D _ x (aux_sym_489 x (D.e2 ((z * t) • aux_sym_135 e))) := fun z i => aux_lem_340 (p _ (by simpa using mul_nonneg i t0) x hx)
  obtain ⟨B, hB⟩ := (ch D).2.1.exists_norm_le
  obtain ⟨C, j, -, g⟩ := m1 (𝓡 := grw (fun q : {z : ℂ // 0 ≤ z.im} => 1 + ‖q.1‖) fun q => le_add_of_nonneg_right (norm_nonneg _))
    (z := (·.1)) (ξ := fun q => D.co D.y₀ (aux_sym_489 x (D.e2 ((q.1 * t) • aux_sym_135 e)))) ⟨1, 1, one_pos.le, fun q => by simp⟩ fun i =>
      ⟨|B|, 0, abs_nonneg B, fun q => (norm_le_pi_norm _ i).trans ((hB _ ⟨_, (o _ q.2).1, rfl⟩).trans (by simp [le_abs_self]))⟩
  have := aux_lem_14866 (M := (aux_sym_228 D D.y₀ r + R * aux_sym_228 D x v) / 2) (fun z i => AnalyticAt.differentiableAt (m1 (𝓡 := subalgebraComplexAnalyticDef_2 z) analyticAt_id
    (complex_analytic_iff_lem_4.2 (aux_sym_8472 aux_lem_11768 aux_sym_6407 hx (m0 analyticAt_id) (fun q => (aux_decl_416 c _).1) (o z i)).2.2))) (fun z i => g ⟨z, i⟩) fun s =>
      (aux_decl_43 D.mem _ _).trans (by
        have u := o s (ofReal_im s).ge
        refine div_le_div_of_nonneg_right (add_le_add_right ((k _ u.1 _).trans (mul_le_mul_of_nonneg_left ?_ aux_sym_7579)) _) two_pos.le
        have w := (aux_decl_416 c (s * t)).1
        obtain ⟨a, b, rfl⟩ := aux_eq_lem_10035 v
        rw [id, ← ofReal_mul, complex_eq_lem_504] at *
        rw [aux_eq_lem_7954, aux_eq_lem_8684 (aux_sym_10142 u.1), aux_eq_lem_5899 u, (aux_eq_lem_369 w).1, ← mulVec_sub, (aux_eq_lem_369 w).1, (aux_eq_lem_369 w).2, aux_sym_228, aux_eq_lem_8649, lie_sub]
        linarith [(aux_lem_420 (aux_sym_10142 hx) ⁅x, a⁆ ⁅x, ⁅x, b⁆⁆).1, aux_sym_1323 (aux_sym_10142 hx) a, aux_sym_1323 (aux_sym_10142 hx) b, (aux_sym_283 (aux_sym_10142 hx)).aux_sym_1492 b])
  rw [id, aux_lem_30529 aux_lem_11768 hx (aux_decl_416 c _).1 T, aux_sym_6847, neg_zero, aux_eq_lem_1009, one_mulVec, hr] at this
  have z : aux_sym_228 D D.y₀ r ≤ _ := (re_le_norm _).trans this
  linarith

theorem aux_sym_5336 (aux_sym_6407 : N.auxDef_13518) (ch : AuxStruct23.auxDef_11976) : AuxNs249 := fun D R e G c p t t0 x hx y T => by
  have X := aux_eq_lem_12938 T.1
  refine ⟨aux_sym_3496 (D := ⟨D.n, D.L, y, aux_sym_10142 T.1⟩) aux_sym_6407 ch R.cast_nonneg c (fun w i z m => (p w i z (X.le m)).imp fun _ k => ⟨X.ge k.1, k.2⟩) t0
    (X.ge hx) (fun z m => G.aux_sym_10015 z (X.le m) y T.1) ⟨X.ge T.1, T.2⟩, ?_⟩
  rcases t0.eq_or_lt with rfl | t1
  · simp
  have o : ∀ z ∈ Metric.ball (0 : ℂ) t, complexDef_122 D _ y (aux_sym_489 y (D.e2 (z • aux_sym_135 e))) := fun z i => aux_lem_340 ((p (z + I * t) (by
    have := (abs_le.1 (abs_im_le_norm z)).1
    rw [mem_ball_zero_iff] at i
    simp; linarith) x hx).imp fun _ k => (aux_lem_12298 aux_lem_11768 hx (aux_decl_416 c _).1 T (aux_decl_416 c _).1).2 (by rwa [← (aux_decl_416 c _).2]))
  have s := G.aux_sym_5608 _ 0 t (fun z i => (o z i).1) fun z i => (aux_sym_8472 aux_lem_11768 aux_sym_6407 T.1
    (aux_sym_9621.e2 fun j => mul_mem (S := Subalgebra ℂ (ℂ → ℂ)) analyticAt_id ((subalgebraComplexAnalyticDef_2 z).algebraMap_mem (e j))) (fun q => (aux_decl_416 c _).1) (o z i)).2.2
  have k : ∀ s : ℝ, |s| = t / 2 → ∀ v, Q y (aux_sym_7356 e s *ᵥ v) (aux_sym_7356 e s *ᵥ v) ≤ 2 ^ R * Q y v v := fun r i v => by
    have m : (r : ℂ) ∈ Metric.ball (0 : ℂ) t := by simp [i, t1]
    have u := o r m
    have w := (aux_decl_416 c r).1
    have := (s r m (aux_sym_7356 e r *ᵥ v)).2
    rw [complex_eq_lem_504] at u w this
    rwa [aux_eq_lem_5899 u, zero_smul, aux_eq_lem_1009, aux_lem_30529 aux_lem_11768 T.1 N.MatrixDetNs5.aux_lem_2885 (N.MatrixDetNs5.aux_lem_778 T.1), ← aux_sym_1750, ← aux_sym_1750, (aux_eq_lem_369 w).2, sub_zero,
      norm_real, Real.norm_eq_abs, i, sub_half, div_div_cancel₀ t1.ne'] at this
  have := aux_sym_8090 (aux_decl_511 (aux_sym_10142 T.1)) (u := t • e) (B := 4 * 2 ^ R) fun v => by
    rw [show ⁅t • e, v⁆ = aux_sym_7356 e (t / 2) *ᵥ v - aux_sym_7356 e (-(t / 2)) *ᵥ v by
      rw [← sub_mulVec]; exact congrArg (· *ᵥ v) (by rw [aux_sym_8511, aux_sym_7356, aux_sym_7356]; module)]
    linarith [(aux_lem_420 (aux_sym_10142 T.1) (aux_sym_7356 e (t / 2) *ᵥ v) (aux_sym_7356 e (-(t / 2)) *ᵥ v)).1, k _ (abs_of_pos (half_pos t1)) v,
      k _ ((abs_neg _).trans (abs_of_pos (half_pos t1))) v]
  have n : D.n * (4 * 2 ^ R) ≤ A 1 R := by
    have b : 65536 ≤ R := G.aux_sym_10448.1
    refine le_trans ?_ ((Nat.pow_le_pow_left (show 2 * (4 * 2) ≤ R by omega) R).trans (AuxNs4961.aux_sym_212 R))
    rw [mul_pow, mul_pow]
    exact Nat.mul_le_mul (G.aux_sym_10448.2.1.trans Nat.lt_two_pow_self.le) (Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) 4))
  rw [Module.finrank_fin_fun, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← pow_two, ← aux_eq_lem_2024] at this
  exact this.trans (by exact_mod_cast n)

theorem aux_lem_504 {n : ℕ} {φ : Fin n → ℝ} {B R : ℝ} (l : n ≤ R) (aux_sym_9577 : 0 ≤ B) (k : ∀ i, |φ i| ≤ B) : |∑ i, φ i| ≤ R * B :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ B fun i _ => k i).trans (by simp; gcongr))
theorem aux_sym_10448 {R : ℕ} (s : aux_sym_270 D.L R) (a : aux_sym_3583 D.n ℝ) : (∀ b : aux_sym_3583 D.n ℝ, ‖ad D.L ℝ a *ᵥ b‖ ≤ R ^ 3 * (‖a‖ * ‖b‖)) ∧
    ∀ b, |a ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ b| ≤ R ^ 6 * (‖a‖ * ‖b‖) := by
  have l : (D.n : ℝ) ≤ R := by exact_mod_cast s.1
  have k : ∀ (a : aux_sym_3583 D.n ℝ) i j, |ad D.L ℝ a i j| ≤ R * (‖a‖ * R) := fun a i j => by
    rw [ad, Matrix.sum_apply]
    exact aux_lem_504 l (by positivity) fun m => (abs_mul _ _).trans_le
      (mul_le_mul (norm_le_pi_norm a m) (by rw [map_apply]; exact_mod_cast s.2 m i j) (abs_nonneg _) (norm_nonneg _))
  refine ⟨fun b => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (aux_lem_504 l (by positivity) fun j => (abs_mul _ _).trans_le
    (mul_le_mul (k a i j) (norm_le_pi_norm b j) (abs_nonneg _) (by positivity))).trans_eq (by ring), fun b => ?_⟩
  rw [trace_eq_lem_82]
  exact (aux_lem_504 l (by positivity) fun i => aux_lem_504 l (by positivity) fun j => (abs_mul _ _).trans_le
    (mul_le_mul (k a i j) (k b j i) (abs_nonneg _) (by positivity))).trans_eq (by ring)

theorem aux_decl_399 : AuxNs238 := fun D R e h f y t B s m T ne _ aux_sym_1319 t0 k l w a => by
  have b : 65536 ≤ R := B
  have r : (2 : ℝ) ≤ R := by exact_mod_cast le_trans (by norm_num) b
  have aux_sym_1403 : ∀ {i j : ℕ}, i ≤ j → (R : ℝ) ^ i ≤ R ^ j := pow_le_pow_right₀ (by linarith)
  have n : 200 * (R ^ 4) ^ 10 ≤ aux_sym_8248 4 R := by
    have i : ∀ z : ℕ, z ≤ 2 ^ z := fun _ => Nat.lt_two_pow_self.le
    calc _ ≤ R ^ 41 := by rw [← pow_mul, pow_succ' R 40]; exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ (2 ^ R) ^ R := (Nat.pow_le_pow_right (by omega) (by omega)).trans (Nat.pow_le_pow_left (i R) R)
      _ ≤ 2 ^ (2 ^ R * 2 ^ R) := by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul (i R) (i R))
      _ ≤ 2 ^ 2 ^ 2 ^ 2 ^ R := by
        rw [← pow_add, ← two_mul]
        exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos ((Nat.mul_le_pow (by norm_num) R).trans (i _)))
  have o : ∀ {e : aux_sym_3583 D.n ℝ}, ‖e‖ ≤ R → ∀ u : aux_sym_3583 D.n ℝ, ‖ad D.L ℝ e *ᵥ u‖ ≤ R ^ 4 * ‖u‖ := fun ne u =>
    ((aux_sym_10448 s _).1 u).trans (by rw [pow_succ _ 3, mul_assoc]; gcongr)
  rw [aux_eq_lem_2024]
  refine (aux_sym_10965 (aux_sym_283 m) (aux_sym_9222 T) (normSeminorm ℝ _) (c := R ^ 4) (one_le_pow₀ (by linarith)) t0
    (fun a b => ((aux_sym_10448 s a).1 b).trans (mul_le_mul_of_nonneg_right (aux_sym_1403 (by norm_num)) (by positivity))) (fun a => ?_) ?_ (o ne) (o aux_sym_1319)
    (fun u z i => ?_) l a).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast n) (sq_nonneg _))
  · refine ((neg_le_abs _).trans ((aux_sym_10448 s a).2 a)).trans ?_
    rw [mul_pow, ← pow_mul, ← pow_two]
    exact mul_le_mul_of_nonneg_right (aux_sym_1403 (by norm_num)) (sq_nonneg _)
  · refine (aux_sym_8090 (aux_decl_511 m) (B := 1) fun v => (aux_sym_1323 m v).trans_eq (one_mul _).symm).trans ?_
    rw [Module.finrank_fin_fun, mul_one, ← pow_mul]
    exact le_trans (by exact_mod_cast s.1) (le_self_pow₀ (by linarith) (by norm_num))
  · have := k (aux_sym_135 u)
    rw [show ‖aux_sym_135 u‖ = ‖u‖ by simp [aux_sym_135, Pi.norm_def], aux_eq_lem_16185 (a := u), aux_lem_32270, aux_eq_lem_8684 m] at this
    simp only [lie_zero, smul_zero, sub_zero, zero_add, ← i] at this
    rw [mul_pow, ← pow_mul]
    exact (show _ ≤ (2 * R : ℝ) * ‖u‖ ^ 2 by linarith).trans
      (mul_le_mul_of_nonneg_right (le_trans (by nlinarith) (aux_sym_1403 (i := 2) (by norm_num))) (sq_nonneg _))

theorem aux_sym_1032 (aux_sym_5336 : AuxNs249) (g : auxDef_12761) (T : AuxNs2322 e h f) (p : AuxNs11 e) (hx : x ∈ D.X) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ∀ y,
    D.aux_sym_1065 ((I * t) • aux_sym_135 e) x y → ∀ l w, aux_sym_5957 h l w → Q y w w * (1 + t) ^ l ≤ C * ‖w‖ ^ 2 := by
  obtain ⟨_, g⟩ := g D
  obtain ⟨R₀, G₀, -⟩ := g.exists
  have u := fun z : ℝ => tendsto_natCast_atTop_atTop.eventually_ge_atTop z
  obtain ⟨R, ⟨G, -⟩, i, j, k, l⟩ := (g.and ((u ‖e‖).and ((u ‖h‖).and ((u ‖f‖).and (u (R₀ * ∑ i, ∑ j, |D.aux_sym_6532 x i j|)))))).exists
  refine ⟨_, Nat.cast_nonneg _, fun t t0 y z m w a => aux_eq_lem_2024 (y := y) ▸ aux_decl_399 D R e h f y t G.aux_sym_10448.1 G.aux_sym_10448.2 (aux_sym_10142 z.1) T i j k t0 (fun v =>
    ((aux_sym_5336 D R₀ e G₀ T.1 p t t0 x hx y z).1 v).trans (le_trans ?_ (mul_le_mul_of_nonneg_right l (sq_nonneg _)))) m w a⟩
  rw [mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left ((re_le_norm _).trans (norm_sum_le_of_le _ fun i _ => ?_)) R₀.cast_nonneg
  rw [norm_mul, pow_two, mul_left_comm, Finset.sum_mul]
  exact mul_le_mul (by simpa using norm_le_pi_norm v i) ((norm_sum_le Finset.univ fun j => (D.aux_sym_6532 x i j : ℂ) * v j).trans (Finset.sum_le_sum fun j _ => by
    simpa using mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (abs_nonneg _))) (norm_nonneg _) (norm_nonneg _)

theorem aux_decl_152 (aux_sym_5336 : AuxNs249) (g : auxDef_12761) : aux_sym_4730 := fun D e h f T p x hx => by
  obtain ⟨C, C0, o⟩ := aux_sym_1032 aux_sym_5336 g T p hx
  have aux_sym_3055 : ∀ {u}, aux_sym_5957 h 1 u ↔ ⁅h, u⁆ = (1 : ℝ) • u := by simp only [aux_sym_5957, Int.cast_one]; rfl
  have aux_sym_2416 : ∀ {u}, aux_sym_5957 h 2 u ↔ ⁅h, u⁆ = (2 : ℝ) • u := by simp only [aux_sym_5957, Int.cast_ofNat]; rfl
  have T' := aux_sym_9222 T
  obtain ⟨u, v, c, u1, v1, c1, k⟩ := (aux_sym_283 (aux_sym_10142 hx)).star T' fun a m w i j n ε ε0 => by
    have t0 : 0 ≤ C * ‖w‖ ^ 2 / ε := by positivity
    obtain ⟨y, z⟩ := p (I * (C * ‖w‖ ^ 2 / ε : ℝ)) (by rwa [I_mul_im, ofReal_re]) x hx
    have b := o _ t0 y z 1 w (aux_sym_3055.2 n)
    have d := (aux_sym_79 hx (aux_decl_416 T.1 _).1 z (aux_sym_822 a m)).2 (by rw [AuxStruct54.aux_sym_905, aux_eq_lem_10303, aux_eq_lem_15375, i, j])
    rw [aux_lem_32270, AuxStruct54.aux_sym_905, aux_eq_lem_10303, aux_eq_lem_15375] at d
    refine ⟨C * ‖w‖ ^ 2 / ε, _, aux_decl_511 (aux_sym_10142 z.1), le_of_mul_le_mul_right (a := 1 + C * ‖w‖ ^ 2 / ε) ?_ (by linarith), ?_⟩
    · rw [zpow_one] at b
      rw [mul_add ε, mul_div_cancel₀ _ ε0.ne']
      linarith
    · rw [(aux_sym_283 (aux_sym_10142 z.1)).aux_sym_5344, (aux_lem_26493 d).2, (aux_lem_26493 d).1]; module
  refine ⟨u, v, aux_sym_3055.2 u1, aux_sym_2416.2 v1, fun z y aux_sym_7014 r => ?_⟩
  rw [aux_sym_2416] at aux_sym_7014
  have aux_sym_2634 : ad D.L ℝ z ^ 3 = 0 := aux_lem_10768 fun _ q => congrArg _ (by
    obtain ⟨a, b, c, d, g, rfl, a1, aux_sym_8407, c1, d1, g1⟩ := T'.aux_decl_456 q
    have := fun {l q} (m : ⁅h, q⁆ = (l : ℝ) • q) => T'.aux_sym_7269 aux_sym_7014 (N.A.aux_eq_lem_4061 aux_sym_7014 (N.A.aux_eq_lem_4061 aux_sym_7014 m))
    simp [← aux_sym_10146 rfl, this a1 (by norm_num), this aux_sym_8407 (by norm_num), this c1 (by norm_num), this d1 (by norm_num), this g1 (by norm_num)])
  have d := (aux_sym_79 hx (aux_decl_416 aux_sym_2634 I).1 r (aux_sym_822 (h + u + v) c)).1 (by rw [aux_eq_lem_11129 (aux_sym_10142 hx), k]; funext i; simp [aux_sym_822, aux_sym_135])
  have aux_sym_2648 : ⁅z, h + u + v⁆ = (-2 : ℝ) • z := by
    rw [lie_add, lie_add, T'.aux_sym_7269 aux_sym_7014 u1 (by norm_num), T'.aux_sym_7269 aux_sym_7014 v1 (by norm_num), ← lie_skew, aux_sym_7014]; module
  rw [← mul_one I, ← ofReal_one, aux_lem_32270, aux_eq_lem_11129 (aux_sym_10142 r.1), show (0 : aux_sym_3583 D.n ℂ) = aux_sym_822 0 0 from funext fun i => by simp [aux_sym_822, aux_sym_135]] at d
  refine (aux_sym_283 (aux_sym_10142 r.1)).aux_sym_191 T' u1 v1 (c := c + (-2 : ℝ) • z) (by rw [lie_add, lie_smul, c1, aux_sym_7014]; module) ?_
  simpa only [aux_sym_2648, T'.aux_sym_7269 aux_sym_7014 c1 (by norm_num), lie_smul, lie_self, lie_zero, smul_zero, sub_zero, one_smul, smul_eq_zero, inv_eq_zero,
    two_ne_zero, false_or] using (aux_lem_26493 d).2

end aux_sym_4729.AuxNs475.AuxNs2754
