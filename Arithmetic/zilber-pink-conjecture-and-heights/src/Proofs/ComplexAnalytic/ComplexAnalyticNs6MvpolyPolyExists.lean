import Proofs.ComplexAnalytic.ComplexAnalyticNs6AbsEq1334
import Proofs.ComplexAnalytic.MatrixLinearNs1428PolynomialRingsMvpoly
import Proofs.MatrixLinear.LMvpolyPolyCoeff
set_option autoImplicit false
noncomputable section
namespace PureShimura.ComplexAnalyticNs6
open Matrix Complex Filter Topology Metric MatrixLinearNs2372.MatrixLinearNs1428 OptimalSubvarieties.MatrixLinearNs1428
open MatrixLinearNs2372 (ConvexMeasureNs1122 IsMvpolyPolyMatrixExistsPred142)
open PureShimura.CombinatoricsGraphNs1064 (IsAbsPropPred2)

theorem mvpoly_poly_exists_lem_126 {κ : Type} [Fintype κ] {Ω : Set (κ → ℂ)} (op : IsOpen Ω) {𝓗 : Subalgebra ℂ ((κ → ℂ) → ℂ)}
    (matrix_linear_eq_lem_6810 : ∀ F ∈ 𝓗, AnalyticOnNhd ℂ F Ω) (deriv_sum_eq_of_coeff_lem : ∀ F ∈ 𝓗, ∀ z, (fun v => fderiv ℂ F v z) ∈ 𝓗) {h : (κ → ℂ) → ℂ} (hh : h ∈ 𝓗) :
    ∃ 𝓠 : Subalgebra ℂ ((κ → ℂ) → ℂ), 𝓗 ≤ 𝓠 ∧ (∀ φ ∈ 𝓠, (∀ v ∈ Ω, h v ≠ 0 → AnalyticAt ℂ φ v) ∧
      (∀ z, (fun v => fderiv ℂ φ v z) ∈ 𝓠) ∧ ∃ e : ℕ, ∃ F ∈ 𝓗, ∀ v ∈ Ω, h v ≠ 0 → φ v * h v ^ e = F v) ∧
      ∀ φ : (κ → ℂ) → ℂ, ∀ ψ ∈ 𝓠, (∀ v ∈ Ω, h v ≠ 0 → φ v * ψ v = h v) → (fun v => (φ v)⁻¹) ∈ 𝓠 := by
  refine ⟨{ carrier := {φ | ∃ e : ℕ, ∃ F ∈ 𝓗, ∀ v ∈ Ω, h v ≠ 0 → φ v * h v ^ e = F v}
            mul_mem' := fun ⟨e, F, a, b⟩ ⟨e', F', a', b'⟩ => ⟨e + e', _, mul_mem a a', fun v x y => by
              rw [Pi.mul_apply, Pi.mul_apply, ← b v x y, ← b' v x y]; ring⟩
            add_mem' := fun ⟨e, F, a, b⟩ ⟨e', F', a', b'⟩ => ⟨e + e', _, add_mem (mul_mem a (pow_mem hh e'))
              (mul_mem a' (pow_mem hh e)), fun v x y => by
                simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, ← b v x y, ← b' v x y]; ring⟩
            algebraMap_mem' := fun c => ⟨0, _, 𝓗.algebraMap_mem c, fun v _ _ => by simp⟩ },
    fun F a => ⟨0, F, a, fun v _ _ => by simp⟩, fun φ ⟨e, F, a, b⟩ => ?_, fun φ ψ ⟨e, F, a, b⟩ k =>
      ⟨e + 1, F, a, fun v x y => by
        rw [← b v x y, pow_succ', ← mul_assoc]
        nth_rewrite 1 [← k v x y]
        rw [inv_mul_cancel_left₀ (left_ne_zero_of_mul (k v x y ▸ y))]⟩⟩
  have ev : ∀ v ∈ Ω, h v ≠ 0 → ∀ᶠ y in 𝓝 v, y ∈ Ω ∧ h y ≠ 0 := fun v x y =>
    Filter.Eventually.and (op.mem_nhds x) ((matrix_linear_eq_lem_6810 h hh v x).continuousAt.eventually_ne y)
  have a1 : ∀ v ∈ Ω, h v ≠ 0 → AnalyticAt ℂ φ v := fun v x y =>
    ((matrix_linear_eq_lem_6810 F a v x).div ((matrix_linear_eq_lem_6810 h hh v x).pow e) (pow_ne_zero e y)).congr ((ev v x y).mono fun u z =>
      (eq_div_of_mul_eq (pow_ne_zero e z.2) (b u z.1 z.2)).symm)
  refine ⟨a1, fun z => ⟨e + e, _, sub_mem (mul_mem (deriv_sum_eq_of_coeff_lem F a z) (pow_mem hh e)) (mul_mem a (deriv_sum_eq_of_coeff_lem _ (pow_mem hh e) z)),
    fun v x y => ?_⟩, e, F, a, b⟩
  have : F =ᶠ[𝓝 v] φ * h ^ e := (ev v x y).mono fun u z => (b u z.1 z.2).symm
  simp only [Pi.sub_apply, Pi.mul_apply, this.fderiv_eq, ← b v x y, fderiv_mul (a1 v x y).differentiableAt
    (matrix_linear_eq_lem_6810 _ (pow_mem hh e) v x).differentiableAt, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    Pi.pow_apply]
  ring
theorem complex_analytic_eq_of_matrix_det_lem {X n : Type} [Fintype n] [DecidableEq n] {𝓜 : Subalgebra ℂ (X → ℂ)} {f : X → Matrix n n ℂ} (h : MatrixLinearNs382 𝓜 f)
    (d : (fun v => (f v).det⁻¹) ∈ 𝓜) : MatrixLinearNs382 𝓜 fun v => (f v)⁻¹ := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  exact h.matrix_linear_eventually_lem_2.smul d
theorem det_card_eq_lem_6 {N : ℕ} (t : ℂ) (x d : Fin N → ℂ) (J : Matrix (Fin N) (Fin N) ℂ) {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    (h0 : W 0 = Fin.cons t d) (h : ∀ k, W k.succ = Fin.cons (x k * t) fun p => t * J k p + x k * d p) :
    W.det = t ^ (N + 1) * J.det := by
  rw [det_eq_of_forall_row_eq_smul_add_const (B := of (Fin.cons (Fin.cons t d) fun k => Fin.cons 0 ((t • J) k)))
    (Fin.cons 0 x) 0 rfl fun i j => by
      refine Fin.cases ?_ (fun k => ?_) i
      · simp [h0]
      · refine Fin.cases ?_ (fun p => ?_) j <;> simp [h], det_succ_column_zero, Fin.sum_univ_succ,
    Finset.sum_eq_zero fun k _ => by simp, pow_succ', mul_assoc t, show t ^ N * J.det = (t • J).det by simp]
  simp only [Fin.val_zero, pow_zero, one_mul, add_zero]
  rfl
theorem complex_analytic_eq_zero_lem_12 {D : PolynomialRingsNs280} (ch : N.PolynomialRingsMapsNs) (aut : N.IsArtinGaloisExistsPred448) {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) :
    (1 - D.mvpoly_poly_coeff_ne_zero_lem D.y₀) * D.e2 (-D.co D.y₀ y) * D.mvpoly_poly_coeff_ne_zero_lem y = 0 := by
  obtain ⟨a1, a2, -⟩ := ((ch D).1 _ WittSubspaceNs1056.matrix_linear_mem_lem_1022).2 y hy
  have i := WittSubspaceNs1056.core_arithmetic_eq_zero_lem_140 D.mem (a1 ▸ WittSubspaceNs1056.core_arithmetic_eq_lem_19226 D.mem _ : D.artinGaloisDef_152 D.y₀ *ᵥ D.co D.y₀ y = -I • D.co D.y₀ y)
  have g := ((aut D).1 _ (((aut D).2.2 _ WittSubspaceNs1056.matrix_linear_mem_lem_1022).2.1 _ a1)).2 (mvpoly_poly_eq_lem_10 D.y₀)
  refine Matrix.ext_of_mulVec_single fun k => ?_
  have e := WittSubspaceNs1056.core_arithmetic_eq_lem_9828 (WittSubspaceNs1056.core_arithmetic_mem_lem_1270 hy) (Pi.single k 1)
  have z := WittSubspaceNs1056.polynomial_rings_lt_lem_158 (E := (D.artinGaloisDef_152 y).mulVecLin) (W := (ad D.L ℂ (mvpoly_poly_eq_lem_10 y - D.e2 (D.co D.y₀ y) *ᵥ mvpoly_poly_eq_lem_10 D.y₀)).mulVecLin) I_mul_I
    (WittSubspaceNs1056.convexMeasureDef_696 (WittSubspaceNs1056.core_arithmetic_mem_lem_1270 hy)) (WittSubspaceNs1056.shift (a2.2 ▸ WittSubspaceNs1056.core_arithmetic_eq_lem_9828 (WittSubspaceNs1056.core_arithmetic_mem_lem_1270 hy) _)) e
  rw [mulVecLin_apply, L.matrix_linear_eq_lem_7996, sub_mulVec, sub_eq_zero] at z
  rw [← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec, zero_mulVec, WittSubspaceNs1056.matrix_linear_mem_lem_1780 (y := D.y₀), sub_self]
  rw [← mulVec_smul, ← e, show D.artinGaloisDef_152 y *ᵥ _ = _ from z, mulVec_mulVec _ (D.artinGaloisDef_152 _), mulVec_mulVec _ (D.e2 _), PolynomialRingsNs280.artinGaloisDef_152,
    ← mul_one (ad D.L ℂ (_ *ᵥ _)), ← mul_eq_one_comm.1 i, ← mul_assoc (ad _ _ _), ← g, ← mul_assoc, ← mul_assoc, i, one_mul]

def matrix_linear_eq_lem_128 {N : ℕ} (x : Fin N → (Fin N → ℂ) → ℂ) (v : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  of fun k p => fderiv ℂ (x k) v (Pi.single p 1)
theorem deriv_eq_lem_138 {N : ℕ} (x : Fin N → (Fin N → ℂ) → ℂ) (v w : Fin N → ℂ) (k : Fin N) : fderiv ℂ (x k) v w = (matrix_linear_eq_lem_128 x v *ᵥ w) k := by
  conv_lhs => rw [pi_eq_sum_univ' w, map_sum]
  exact Finset.sum_congr rfl fun p _ => by rw [map_smul, smul_eq_mul, mul_comm]; rfl
section
variable {N n : ℕ} (x : Fin N → (Fin N → ℂ) → ℂ) (G : (Fin N → ℂ) → CoreArithmeticNs1920 n ℂ)
def artinGaloisDef_92 (k : Fin N) (v : Fin N → ℂ) : CoreArithmeticNs1920 n ℂ := ∑ p, (matrix_linear_eq_lem_128 x v)⁻¹ p k • ((G v)⁻¹ * convexMeasureDef_96 ℂ G v (Pi.single p 1))
variable {x G} {v : Fin N → ℂ}
theorem sum_eq_of_det_lem_6 (h : IsUnit (matrix_linear_eq_lem_128 x v).det) (h' : IsUnit (G v).det) (w : Fin N → ℂ) :
    convexMeasureDef_96 ℂ G v w = G v * ∑ k, (matrix_linear_eq_lem_128 x v *ᵥ w) k • artinGaloisDef_92 x G k v := by
  simp only [artinGaloisDef_92, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, Finset.mul_sum]
  conv_lhs => rw [pi_eq_sum_univ' w, sum_eq_of_matrix_lem_96]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_smul, mul_smul_comm, mul_nonsing_inv_cancel_left _ _ h']
  congr 1
  conv_lhs => rw [← one_mulVec w, ← nonsing_inv_mul _ h, ← mulVec_mulVec]
  generalize matrix_linear_eq_lem_128 x v *ᵥ w = u
  simp only [mulVec, dotProduct, mul_comm]
theorem complex_analytic_eq_of_diff_det_lem {s : (Fin N → ℂ) → Fin N → ℂ} {z : CoreArithmeticNs1920 n ℂ} (core_arithmetic_eq_lem_10620 : DifferentiableAt ℂ s v)
    (h : ∀ u, u = v ∨ u = s v → IsUnit (matrix_linear_eq_lem_128 x u).det ∧ IsUnit (G u).det ∧ (∀ k, AnalyticAt ℂ (x k) u) ∧
      ∀ i l, AnalyticAt ℂ (fun y => G y i l) u) (e : ∀ᶠ y in 𝓝 v, G (s y) = z * G y ∧ ∀ k, x k y = x k (s y)) (k : Fin N) :
    artinGaloisDef_92 x G k (s v) = artinGaloisDef_92 x G k v := by
  obtain ⟨a1, a2, -, polynomial_rings_le_lem_1128⟩ := h v (.inl rfl)
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := h _ (.inr rfl)
  have e2 : ∀ w, matrix_linear_eq_lem_128 x (s v) *ᵥ fderiv ℂ s v w = matrix_linear_eq_lem_128 x v *ᵥ w := fun w => funext fun l => by
    have : x l =ᶠ[𝓝 v] x l ∘ s := e.mono fun y hy => hy.2 l
    rw [← deriv_eq_lem_138, ← deriv_eq_lem_138, this.fderiv_eq, fderiv_comp v (polynomial_rings_eq_lem_3516 l).differentiableAt core_arithmetic_eq_lem_10620]
    rfl
  have matrix_linear_eq_lem_9940 := sum_eq_of_det_lem_6 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 (fderiv ℂ s v ((matrix_linear_eq_lem_128 x v)⁻¹ *ᵥ Pi.single k 1))
  rw [← deriv_eq_of_diff_matrix_lem_4 (fun i l => (polynomial_rings_exists_lem_690 i l).differentiableAt) core_arithmetic_eq_lem_10620, complex_analytic_eq_of_matrix_lem_34 (e.mono fun _ hy => hy.1), matrix_linear_eq_of_matrix_lem_930 _ polynomial_rings_le_lem_1128,
    sum_eq_of_det_lem_6 a1 a2, e2, ← mul_assoc, ← e.self_of_nhds.1, mulVec_mulVec, mul_nonsing_inv _ a1, one_mulVec] at matrix_linear_eq_lem_9940
  simpa [Pi.single_apply] using (((isUnit_iff_isUnit_det _).2 polynomial_rings_eq_lem_4406).mul_left_cancel matrix_linear_eq_lem_9940).symm
theorem complex_analytic_prop_of_det_deriv_lem {Ω : Set (Fin N → ℂ)} {𝓠 : Subalgebra ℂ ((Fin N → ℂ) → ℂ)} {h t ArtinGaloisNs2734 : (Fin N → ℂ) → ℂ} {j k' : ℕ}
    {T : Fin N → (Fin N → ℂ) → ℂ} (witt_subspace_eq_lem_336 : ∀ φ ∈ 𝓠, ∀ z, (fun v => fderiv ℂ φ v z) ∈ 𝓠)
    (core_arithmetic_exists_lem_182 : ∀ φ : (Fin N → ℂ) → ℂ, ∀ ψ ∈ 𝓠, (∀ v ∈ Ω, h v ≠ 0 → φ v * ψ v = h v) → (fun v => (φ v)⁻¹) ∈ 𝓠) (m0 : t ∈ 𝓠)
    (matrix_linear_ne_zero_lem_350 : ∀ k, T k ∈ 𝓠) (mG : MatrixLinearNs382 𝓠 G) (log_sum_prod_exists_lem : ArtinGaloisNs2734 ∈ 𝓠) (artin_galois_eq_lem_8148 : ∀ v, h v = (G v).det ^ 2 * t v * ArtinGaloisNs2734 v ^ (k' + 1))
    (primeSpectrumIdealPrimeSpectrumDef_10 : ∀ v ∈ Ω, t v ≠ 0 → ArtinGaloisNs2734 v = t v ^ (N + 1) * (matrix_linear_eq_lem_128 (fun k y => T k y / t y) v).det) :
    (∀ k, (fun y => T k y / t y) ∈ 𝓠) ∧ (MatrixLinearNs382 𝓠 fun v => (t v ^ j)⁻¹ • G v) ∧
      ∀ k, MatrixLinearNs382 𝓠 (artinGaloisDef_92 (fun k y => T k y / t y) (fun v => (t v ^ j)⁻¹ • G v) k) := by
  have n1 : ∀ v, h v ≠ 0 → t v ≠ 0 := fun v n => right_ne_zero_of_mul (left_ne_zero_of_mul (artin_galois_eq_lem_8148 v ▸ n))
  have m1 := mG.det
  have abelian_heights_eq_lem_2914 := core_arithmetic_exists_lem_182 t _ (mul_mem (pow_mem m1 2) (pow_mem log_sum_prod_exists_lem (k' + 1))) fun v _ _ => by
    simp only [artin_galois_eq_lem_8148, Pi.mul_apply, Pi.pow_apply]; ring
  have val_fld_1812 : MatrixLinearNs382 𝓠 fun v => (t v ^ j)⁻¹ • G v := by
    simp only [← inv_pow]
    exact MatrixLinearNs382.smul (pow_mem abelian_heights_eq_lem_2914 j) mG
  have val_fld_5106 := complex_analytic_eq_of_matrix_det_lem val_fld_1812 (core_arithmetic_exists_lem_182 _ _ (mul_mem (pow_mem (pow_mem m0 j) n) (mul_mem (mul_mem m1 m0) (pow_mem log_sum_prod_exists_lem (k' + 1))))
    fun v _ z => by
      have := n1 v z
      simp only [artin_galois_eq_lem_8148, Pi.mul_apply, Pi.pow_apply, det_smul, Fintype.card_fin, inv_pow]
      clear * - this
      field_simp)
  have IsMatrixLinearLePred76 : ∀ k, (fun y => T k y / t y) ∈ 𝓠 := fun k => by
    simp only [div_eq_mul_inv]
    exact mul_mem (matrix_linear_ne_zero_lem_350 k) abelian_heights_eq_lem_2914
  have val_fld_4138 := complex_analytic_eq_of_matrix_det_lem (f := matrix_linear_eq_lem_128 fun k y => T k y / t y) (fun k p => witt_subspace_eq_lem_336 _ (IsMatrixLinearLePred76 k) _) (core_arithmetic_exists_lem_182 _ _ (mul_mem (pow_mem m0 (N + 1))
    (mul_mem (mul_mem (pow_mem m1 2) m0) (pow_mem log_sum_prod_exists_lem k'))) fun v core_arithmetic_eq_lem_15176 z => by
      simp only [artin_galois_eq_lem_8148, Pi.mul_apply, Pi.pow_apply]
      rw [← mul_assoc, mul_comm (det _), ← primeSpectrumIdealPrimeSpectrumDef_10 v core_arithmetic_eq_lem_15176 (n1 v z)]; ring)
  refine ⟨IsMatrixLinearLePred76, val_fld_1812, fun k i l => ?_⟩
  simp only [artinGaloisDef_92, Matrix.sum_apply]
  exact sum_mem_lem_2140 _ fun p => MatrixLinearNs382.smul (val_fld_4138 p k) (val_fld_5106.mul fun i l => witt_subspace_eq_lem_336 _ (val_fld_1812 i l) _) i l
theorem det_deriv_eq_lem_4 {t : (Fin N → ℂ) → ℂ} {T : Fin N → (Fin N → ℂ) → ℂ} (a0 : AnalyticAt ℂ t v) (a : ∀ k, AnalyticAt ℂ (T k) v)
    (z : t v ≠ 0) {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} (h0 : W 0 = Fin.cons (t v) fun p => fderiv ℂ t v (Pi.single p 1))
    (h : ∀ k, W k.succ = Fin.cons (T k v) fun p => fderiv ℂ (T k) v (Pi.single p 1)) :
    W.det = t v ^ (N + 1) * (matrix_linear_eq_lem_128 (fun k y => T k y / t y) v).det := by
  refine det_card_eq_lem_6 _ (fun k => T k v / t v) _ _ h0 fun k => ?_
  have : T k =ᶠ[𝓝 v] t * fun y => T k y / t y := (a0.continuousAt.eventually_ne z).mono
    fun y hy => (mul_div_cancel₀ _ hy).symm
  rw [h, div_mul_cancel₀ _ z, this.fderiv_eq, fderiv_mul a0.differentiableAt ((a k).fun_div a0 z).differentiableAt]
  rfl
end

variable {D : PolynomialRingsNs280} {c : ComplexAnalyticNs30 D} {M : ℕ} (a : D.core_arithmetic_eq_of_matrix_lem_476 M → (Fin c.N → ℂ) → Fin c.N → ℂ) (𝓗 : Subalgebra ℂ ((Fin c.N → ℂ) → ℂ))
def ComplexAnalyticNs88 (w : ℕ) (F : (Fin c.N → ℂ) → ℂ) : Prop := F ∈ 𝓗 ∧ ∀ γ, ∀ v ∈ c.Ω, F (a γ v) = D.detDef_26 (IsAbsPropPred2 D γ.1) (c.pt v) ^ w * F v
variable {a 𝓗} {w w' : ℕ} {F F' : (Fin c.N → ℂ) → ℂ}
theorem ComplexAnalyticNs88.mul (x : ComplexAnalyticNs88 a 𝓗 w F) (y : ComplexAnalyticNs88 a 𝓗 w' F') : ComplexAnalyticNs88 a 𝓗 (w + w') (F * F') :=
  ⟨mul_mem x.1 y.1, fun γ v core_arithmetic_eq_lem_15176 => by rw [Pi.mul_apply, Pi.mul_apply, x.2 γ v core_arithmetic_eq_lem_15176, y.2 γ v core_arithmetic_eq_lem_15176]; ring⟩
theorem ComplexAnalyticNs88.pow (x : ComplexAnalyticNs88 a 𝓗 w F) (e : ℕ) : ComplexAnalyticNs88 a 𝓗 (w * e) (F ^ e) :=
  ⟨pow_mem x.1 e, fun γ v core_arithmetic_eq_lem_15176 => by rw [Pi.pow_apply, Pi.pow_apply, x.2 γ v core_arithmetic_eq_lem_15176, mul_pow, pow_mul]⟩
theorem ComplexAnalyticNs88.det {G : (Fin c.N → ℂ) → CoreArithmeticNs1920 D.n ℂ} (m : MatrixLinearNs382 𝓗 G)
    (e : ∀ γ, ∀ v ∈ c.Ω, G (a γ v) = D.detDef_26 (IsAbsPropPred2 D γ.1) (c.pt v) ^ w • (IsAbsPropPred2 D γ.1 * G v)) :
    ComplexAnalyticNs88 a 𝓗 (w * (D.n * 2)) ((fun v => (G v).det) ^ 2) := ⟨pow_mem m.det 2, fun γ v core_arithmetic_eq_lem_15176 => by
  have : (IsAbsPropPred2 D γ.1).det ^ 2 = 1 := by
    rw [IsAbsPropPred2, ← Int.cast_det, ← Int.cast_pow, Int.isUnit_sq (Matrix.isUnits_det_units _), Int.cast_one]
  rw [Pi.pow_apply, Pi.pow_apply, e γ v core_arithmetic_eq_lem_15176, det_smul, det_mul, Fintype.card_fin, mul_pow, mul_pow, this, one_mul, ← pow_mul,
    ← pow_mul]⟩
theorem ComplexAnalyticNs88.abelian_heights_le_lem_14 {h φ : (Fin c.N → ℂ) → ℂ} {e : ℕ} (x : ComplexAnalyticNs88 a 𝓗 w h) (m : F ∈ 𝓗) (b : ∀ v ∈ c.Ω, h v ≠ 0 → φ v * h v ^ e = F v)
    (i : ∀ γ, ∀ v ∈ c.Ω, h v ≠ 0 → a γ v ∈ c.Ω ∧ h (a γ v) ≠ 0 ∧ φ (a γ v) = φ v) : ComplexAnalyticNs88 a 𝓗 (w * (e + 1)) (F * h) :=
  ⟨mul_mem m x.1, fun γ v core_arithmetic_eq_lem_15176 => by
    rw [Pi.mul_apply, Pi.mul_apply]
    by_cases n : h v = 0
    · rw [x.2 γ v core_arithmetic_eq_lem_15176, n, mul_zero, mul_zero, mul_zero, mul_zero]
    · obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670⟩ := i γ v core_arithmetic_eq_lem_15176 n
      rw [← b v core_arithmetic_eq_lem_15176 n, ← b _ core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670, x.2 γ v core_arithmetic_eq_lem_15176, pow_mul]
      ring⟩

theorem pre (matrix_linear_mem_lem_394 : CombinatoricsGraphNs1064.IsDetEventuallyPred) (finrankDef_12 : ArtinGaloisStruct8) (polynomial_rings_eq_lem_2490 : IsMatrixDetDerivEqPred) {ρ MatrixLinearNs1262 WittSubspaceNs282} (polynomial_rings_eq_lem_4404 : ComplexAnalyticNs74 c M a ρ MatrixLinearNs1262 WittSubspaceNs282)
    (h₁ : ∀ γ, ∀ v ∈ c.Ω, a γ v ∈ c.Ω ∧ AnalyticAt ℂ (a γ) v) {κ : Type} [Fintype κ] {θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} {𝒯} (hM : 0 < M)
    (h3 : 3 ∣ M) (hB : D.Base M θ 𝒯) (c₀ : κ) (f : Fin c.N → κ) {v1} (hv1 : v1 ∈ c.Ω) :
    ∃ (G : (Fin c.N → ℂ) → CoreArithmeticNs1920 D.n ℂ) (μ h : (Fin c.N → ℂ) → ℂ), IsAnalyticMatrixMatrixEqPred ℂ G c.Ω ∧ AnalyticOnNhd ℂ μ c.Ω ∧ AnalyticOnNhd ℂ h c.Ω ∧
      (∀ v ∈ c.Ω, (1 - D.mvpoly_poly_coeff_ne_zero_lem (c.pt v)) * G v * D.mvpoly_poly_coeff_ne_zero_lem D.y₀ = 0 ∧ ∀ γ, ∃ s : ℂ, s ≠ 0 ∧ G (a γ v) = s • (IsAbsPropPred2 D γ.1 * G v)) ∧
      (θ (c.pt v1) c₀ ≠ 0 → IsUnit (matrix_linear_eq_lem_128 (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v1).det → h v1 ≠ 0) ∧
      (∀ v ∈ c.Ω, h v ≠ 0 → (μ v ≠ 0 ∧ (G v).det ≠ 0) ∧ IsUnit (matrix_linear_eq_lem_128 (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v).det ∧
        IsUnit ((μ v)⁻¹ • G v).det) ∧ ∀ k i l, ∃ Q Q' : MvPolynomial κ ℂ, ∀ v ∈ c.Ω, h v ≠ 0 →
        AnalyticAt ℂ (fun y => artinGaloisDef_92 (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) (fun v => (μ v)⁻¹ • G v) k y i l) v ∧
        MvPolynomial.eval (MatrixLinearNs2372.F.linear_recurrence_le_lem θ c₀ (c.pt v)) Q' ≠ 0 ∧
        artinGaloisDef_92 (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) (fun v => (μ v)⁻¹ • G v) k v i l =
          MvPolynomial.eval (MatrixLinearNs2372.F.linear_recurrence_le_lem θ c₀ (c.pt v)) Q * (MvPolynomial.eval (MatrixLinearNs2372.F.linear_recurrence_le_lem θ c₀ (c.pt v)) Q')⁻¹ := by
  obtain ⟨𝓗, hH, deriv_sum_eq_of_coeff_lem, -, artin_galois_prop_lem_1672⟩ := finrankDef_12 D c
  have mvpolyPolyIdealDef_20 := fun v core_arithmetic_eq_lem_15176 => (c.bij.1 v core_arithmetic_eq_lem_15176).1
  have matrix_linear_eq_lem_6810 : ∀ F ∈ 𝓗, AnalyticOnNhd ℂ F c.Ω := fun F h =>
    ((artin_galois_prop_lem_1672 _).1 ((hH F).1 h).1).congr c.op.1 fun v core_arithmetic_eq_lem_15176 => congrArg F (c.bij.1 v core_arithmetic_eq_lem_15176).2
  have up : ∀ φ ∈ D.IsNormAbsExistsPred8, (fun v => φ (c.pt v)) ∈ 𝓗 := fun φ h =>
    (hH _).2 (core_arithmetic_mem_lem_1202 h fun y hy => congrArg φ (c.bij.2 y hy).2.1)
  have f1 : ∀ {w φ}, D.ArtinGaloisNs1316 M w φ → ComplexAnalyticNs88 a 𝓗 w fun v => φ (c.pt v) := fun {_ φ} h => ⟨up _ h.1, fun γ v core_arithmetic_eq_lem_15176 =>
    (congrArg φ (polynomial_rings_eq_lem_4404.IsConvexMeasureExistsPred2 γ core_arithmetic_eq_lem_15176)).trans (h.2 _ γ.2 _ (mvpolyPolyIdealDef_20 v core_arithmetic_eq_lem_15176))⟩
  obtain ⟨k₀, linear_recurrence_eq_lem_476, full⟩ := hB.full
  have f2 : ∀ {w F}, ComplexAnalyticNs88 a 𝓗 (k₀ * w) F → ∃ Q : MvPolynomial κ ℂ, ∀ v ∈ c.Ω, θ (c.pt v) c₀ ≠ 0 →
      F v = θ (c.pt v) c₀ ^ w * MvPolynomial.eval (MatrixLinearNs2372.F.linear_recurrence_le_lem θ c₀ (c.pt v)) Q := fun {w F} x => by
    obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := (full w fun y => F (c.cd y)).1 ⟨(hH F).1 x.1, fun γ hγ y hy => by
      have := x.2 ⟨γ, hγ⟩ _ (c.bij.2 y hy).1
      rwa [(polynomial_rings_eq_lem_4404.1 _ _).1, (c.bij.2 y hy).2.1] at this⟩
    refine ⟨Q, fun v core_arithmetic_eq_lem_15176 n => ?_⟩
    rw [← OptimalSubvarieties.MatrixLinearNs1428.artin_galois_eq_zero_of_mvpoly_poly_lem_26 witt_subspace_eq_lem_336, ← congrArg F (c.bij.1 v core_arithmetic_eq_lem_15176).2, core_arithmetic_exists_lem_182 _ (mvpolyPolyIdealDef_20 v core_arithmetic_eq_lem_15176)]
    exact congrArg (MvPolynomial.eval · Q) (funext fun k => (mul_div_cancel₀ _ n).symm)
  have val_fld_632 : ∀ k, D.ArtinGaloisNs1316 M k₀ fun y => θ y k := fun k => mul_one k₀ ▸ (full 1 _).2
    ⟨.X k, MvPolynomial.isHomogeneous_X ℂ k, fun y _ => (MvPolynomial.eval_X k).symm⟩
  have h_mem_hyp_3918 : ∀ k γ, ∀ v ∈ c.Ω, θ (c.pt (a γ v)) k = D.detDef_26 (IsAbsPropPred2 D γ.1) (c.pt v) ^ k₀ * θ (c.pt v) k := fun k => (f1 (val_fld_632 k)).2
  have h_step_hyp_56342 := fun k => (f1 (val_fld_632 k)).1
  have ideal_zmod_eventually_lem : ∀ γ : D.core_arithmetic_eq_of_matrix_lem_476 M, ∀ v ∈ c.Ω, D.detDef_26 (IsAbsPropPred2 D γ.1) (c.pt v) ≠ 0 := fun γ v core_arithmetic_eq_lem_15176 z => hB.model.ne _ (mvpolyPolyIdealDef_20 _ (h₁ γ v core_arithmetic_eq_lem_15176).1)
    (funext fun k => (h_mem_hyp_3918 k γ v core_arithmetic_eq_lem_15176).trans (by rw [z, zero_pow linear_recurrence_eq_lem_476.ne', zero_mul]; rfl))
  obtain ⟨j, IsPrimeAbsMemPred, g1, g2, coreArithmeticDef_2204⟩ := ((tendsto_id.const_mul_atTop' linear_recurrence_eq_lem_476).eventually (matrix_linear_mem_lem_394 D M hM h3 _ (mvpolyPolyIdealDef_20 _ hv1))).exists
  have artin_galois_eq_lem_10278 : ∀ γ, ∀ v ∈ c.Ω, IsPrimeAbsMemPred (c.pt (a γ v)) = D.detDef_26 (IsAbsPropPred2 D γ.1) (c.pt v) ^ (k₀ * j) • (IsAbsPropPred2 D γ.1 * IsPrimeAbsMemPred (c.pt v)) :=
    fun γ v core_arithmetic_eq_lem_15176 => (congrArg IsPrimeAbsMemPred (polynomial_rings_eq_lem_4404.IsConvexMeasureExistsPred2 γ core_arithmetic_eq_lem_15176)).trans ((coreArithmeticDef_2204 _ (mvpolyPolyIdealDef_20 v core_arithmetic_eq_lem_15176)).2 _ γ.2)
  have mG : MatrixLinearNs382 𝓗 fun v => IsPrimeAbsMemPred (c.pt v) := fun i l => up _ (g1 i l)
  obtain ⟨ArtinGaloisNs2734, IsProdLePred14, primeSpectrumIdealPrimeSpectrumDef_10⟩ : ∃ ArtinGaloisNs2734, ComplexAnalyticNs88 a 𝓗 ((c.N + 1) * k₀ + 1) ArtinGaloisNs2734 ∧ ∀ v ∈ c.Ω, θ (c.pt v) c₀ ≠ 0 →
      ArtinGaloisNs2734 v = θ (c.pt v) c₀ ^ (c.N + 1) * (matrix_linear_eq_lem_128 (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v).det :=
    ⟨_, f1 (polynomial_rings_eq_lem_2490 D c M k₀ (fun i y => θ y (Fin.cons (α := fun _ => κ) c₀ f i)) fun i => val_fld_632 _), fun v core_arithmetic_eq_lem_15176 n => by
      rw [(c.bij.1 v core_arithmetic_eq_lem_15176).2]
      exact det_deriv_eq_lem_4 (matrix_linear_eq_lem_6810 _ (h_step_hyp_56342 c₀) v core_arithmetic_eq_lem_15176) (fun k => matrix_linear_eq_lem_6810 _ (h_step_hyp_56342 (f k)) v core_arithmetic_eq_lem_15176) n rfl fun _ => rfl⟩
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero linear_recurrence_eq_lem_476.ne'
  obtain ⟨h, w, sum_exists_lem_330, artin_galois_eq_lem_8148⟩ : ∃ h w, ComplexAnalyticNs88 a 𝓗 ((k' + 1) * w) h ∧
      ∀ v, h v = (IsPrimeAbsMemPred (c.pt v)).det ^ 2 * θ (c.pt v) c₀ * ArtinGaloisNs2734 v ^ (k' + 1) :=
    ⟨_, j * (D.n * 2) + 1 + ((c.N + 1) * (k' + 1) + 1), cast (congrArg (ComplexAnalyticNs88 a 𝓗 · _) (by ring))
      (((ComplexAnalyticNs88.det mG artin_galois_eq_lem_10278).mul (f1 (val_fld_632 c₀))).mul (IsProdLePred14.pow (k' + 1))), fun _ => rfl⟩
  clear f1 val_fld_632 full hH artin_galois_prop_lem_1672 up matrix_linear_mem_lem_394 finrankDef_12 polynomial_rings_eq_lem_2490
  obtain ⟨𝓠, le, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := mvpoly_poly_exists_lem_126 c.op.1 matrix_linear_eq_lem_6810 deriv_sum_eq_of_coeff_lem sum_exists_lem_330.1
  obtain ⟨m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩ := complex_analytic_prop_of_det_deriv_lem (j := j) (G := fun v => IsPrimeAbsMemPred (c.pt v)) (fun φ x => (witt_subspace_eq_lem_336 φ x).2.1) core_arithmetic_exists_lem_182 (le (h_step_hyp_56342 c₀))
    (fun k => le (h_step_hyp_56342 (f k))) (fun i l => le (mG i l)) (le IsProdLePred14.1) artin_galois_eq_lem_8148 primeSpectrumIdealPrimeSpectrumDef_10
  have n1 : ∀ v, h v ≠ 0 → θ (c.pt v) c₀ ≠ 0 := fun v n => right_ne_zero_of_mul (left_ne_zero_of_mul (artin_galois_eq_lem_8148 v ▸ n))
  have polynomial_rings_not_lem_24 : ∀ v ∈ c.Ω, h v ≠ 0 → (θ (c.pt v) c₀ ^ j ≠ 0 ∧ (IsPrimeAbsMemPred (c.pt v)).det ≠ 0) ∧
      IsUnit (matrix_linear_eq_lem_128 (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v).det ∧
      IsUnit ((θ (c.pt v) c₀ ^ j)⁻¹ • IsPrimeAbsMemPred (c.pt v)).det := fun v core_arithmetic_eq_lem_15176 n => by
    have x := pow_ne_zero j (n1 v n)
    have y := n1 v n
    rw [artin_galois_eq_lem_8148, primeSpectrumIdealPrimeSpectrumDef_10 v core_arithmetic_eq_lem_15176 y] at n
    have z := (pow_ne_zero_iff two_ne_zero).1 (left_ne_zero_of_mul (left_ne_zero_of_mul n))
    exact ⟨⟨x, z⟩, (right_ne_zero_of_mul ((pow_ne_zero_iff k'.succ_ne_zero).1 (right_ne_zero_of_mul n))).isUnit,
      ((det_smul _ _).trans_ne (mul_ne_zero (pow_ne_zero _ (inv_ne_zero x)) z)).isUnit⟩
  refine ⟨fun v => IsPrimeAbsMemPred (c.pt v), fun v => θ (c.pt v) c₀ ^ j, h, fun i l => matrix_linear_eq_lem_6810 _ (mG i l), matrix_linear_eq_lem_6810 _ (pow_mem (h_step_hyp_56342 c₀) j), matrix_linear_eq_lem_6810 _ sum_exists_lem_330.1,
    fun v core_arithmetic_eq_lem_15176 => ⟨(coreArithmeticDef_2204 _ (mvpolyPolyIdealDef_20 v core_arithmetic_eq_lem_15176)).1, fun γ => ⟨_, pow_ne_zero _ (ideal_zmod_eventually_lem γ v core_arithmetic_eq_lem_15176), artin_galois_eq_lem_10278 γ v core_arithmetic_eq_lem_15176⟩⟩, fun x y => ?_, polynomial_rings_not_lem_24, fun k i l => ?_⟩
  · rw [artin_galois_eq_lem_8148, primeSpectrumIdealPrimeSpectrumDef_10 v1 hv1 x]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ g2) x) (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ x) y.ne_zero))
  obtain ⟨a1, -, e, F, mF, IsArtinGaloisLtPred82⟩ := witt_subspace_eq_lem_336 _ (abelian_heights_eq_lem_2914 k i l)
  obtain ⟨Q', p2⟩ := f2 (mul_assoc (k' + 1) w (e + 1) ▸ sum_exists_lem_330.pow (e + 1))
  obtain ⟨Q, p1⟩ := f2 (mul_assoc (k' + 1) w (e + 1) ▸ sum_exists_lem_330.abelian_heights_le_lem_14 mF IsArtinGaloisLtPred82 fun γ v core_arithmetic_eq_lem_15176 n => by
    have n' : h (a γ v) ≠ 0 := (sum_exists_lem_330.2 γ v core_arithmetic_eq_lem_15176).trans_ne (mul_ne_zero (pow_ne_zero _ (ideal_zmod_eventually_lem γ v core_arithmetic_eq_lem_15176)) n)
    have k := fun u hu z => And.intro (polynomial_rings_not_lem_24 u hu z).2.1 (And.intro (polynomial_rings_not_lem_24 u hu z).2.2
      (And.intro (fun k => (witt_subspace_eq_lem_336 _ (m1 k)).1 u hu z) fun i l => (witt_subspace_eq_lem_336 _ (log_sum_prod_exists_lem i l)).1 u hu z))
    refine ⟨(h₁ γ v core_arithmetic_eq_lem_15176).1, n', congrFun (congrFun (complex_analytic_eq_of_diff_det_lem (z := IsAbsPropPred2 D γ.1) (h₁ γ v core_arithmetic_eq_lem_15176).2.differentiableAt
      (by rintro _ (rfl | rfl); exacts [k _ core_arithmetic_eq_lem_15176 n, k _ (h₁ γ v core_arithmetic_eq_lem_15176).1 n'])
      (mem_of_superset (c.op.1.mem_nhds core_arithmetic_eq_lem_15176) fun y hy => ⟨?_, fun k => ?_⟩) _) i) l⟩
    · have := pow_ne_zero ((k' + 1) * j) (ideal_zmod_eventually_lem γ y hy)
      beta_reduce
      rw [artin_galois_eq_lem_10278 γ y hy, h_mem_hyp_3918 c₀ γ y hy, mul_pow, ← pow_mul, mul_smul_comm, smul_smul, _root_.mul_inv_rev,
        inv_mul_cancel_right₀ this]
    · beta_reduce
      rw [h_mem_hyp_3918 _ γ y hy, h_mem_hyp_3918 _ γ y hy, mul_div_mul_left _ _ (pow_ne_zero _ (ideal_zmod_eventually_lem γ y hy))])
  refine ⟨Q, Q', fun v core_arithmetic_eq_lem_15176 n => ?_⟩
  have nz := right_ne_zero_of_mul ((p2 v core_arithmetic_eq_lem_15176 (n1 v n)).symm.trans_ne (pow_ne_zero (e + 1) n))
  refine ⟨a1 v core_arithmetic_eq_lem_15176 n, nz, (eq_mul_inv_iff_mul_eq₀ nz).2 (mul_left_cancel₀ (pow_ne_zero (w * (e + 1)) (n1 v n)) ?_)⟩
  rw [← p1 v core_arithmetic_eq_lem_15176 (n1 v n), mul_left_comm, ← p2 v core_arithmetic_eq_lem_15176 (n1 v n), Pi.mul_apply, Pi.pow_apply, ← IsArtinGaloisLtPred82 v core_arithmetic_eq_lem_15176 n, pow_succ, mul_assoc]

theorem derivSumDef : IsMatrixLinearEqPred940 := by
  intro _ _ n0 ch aut matrix_linear_mem_lem_394 finrankDef_12 polynomial_rings_eq_lem_2490 abs_eq_lem_1334 D c M a ρ MatrixLinearNs1262 WittSubspaceNs282 h₁ h₂ polynomial_rings_eq_lem_4404 κ _ θ 𝒯 U P c₀ f hM h3 hB hP hU v1 hv1 inj
  have sub : ∀ v ∈ U.Ω, v ∈ c.Ω := U.schemes_curves_eq_lem_3268 1 (one_mem _)
  obtain ⟨G, μ, h, a1, a2, a3, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := pre matrix_linear_mem_lem_394 finrankDef_12 polynomial_rings_eq_lem_2490 polynomial_rings_eq_lem_4404
    (fun γ v core_arithmetic_eq_lem_15176 => ⟨((h₁ v core_arithmetic_eq_lem_15176).2 γ).1, ((h₁ v core_arithmetic_eq_lem_15176).2 γ).2.1⟩) hM h3 hB c₀ f (sub _ hv1)
  have artin_galois_eq_lem_1126 : ∀ v ∈ U.Ω, ∀ k w, fderiv ℂ (fun y => U.x y (some (f k))) v w =
      (matrix_linear_eq_lem_128 (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v *ᵥ w) k := fun v core_arithmetic_eq_lem_15176 k w =>
    (DFunLike.congr_fun (Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) (mem_of_superset (U.isOpen.mem_nhds core_arithmetic_eq_lem_15176)
      fun y hy => (hU y hy).2 (f k))) w).trans (deriv_eq_lem_138 (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v w k)
  have complex_analytic_eq_of_nat_deg_lem : ∀ v ∈ U.Ω, Function.Injective (fderiv ℂ (fun y p => U.x y (some (f p))) v) ↔
      IsUnit (matrix_linear_eq_lem_128 (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v).det := fun v core_arithmetic_eq_lem_15176 => by
    rw [fderiv_pi fun p => (analyticAt_pi_iff.1 (U.matrix_linear_eq_lem_6810 v core_arithmetic_eq_lem_15176) _).differentiableAt, ← isUnit_iff_isUnit_det,
      ← mulVec_injective_iff_isUnit]
    exact iff_of_eq (congrArg _ (funext fun w => funext fun k => artin_galois_eq_lem_1126 v core_arithmetic_eq_lem_15176 k w))
  have al : ∀ l, ComplexAnalyticNs22 {v ∈ U.Ω | h v ≠ 0} (fun v p => U.x v (some (f p))) fun v => U.x v l := fun l =>
    (abs_eq_lem_1334 _ _ U P (fun p => some (f p)) hP l).imp fun _ z => ⟨z.1, fun v core_arithmetic_eq_lem_15176 => z.2 v core_arithmetic_eq_lem_15176.1⟩
  refine ⟨⟨G, μ, fun p => some (f p), {v ∈ U.Ω | h v ≠ 0}, _, fun i l => (a1 i l).mono sub, fun γ _ v core_arithmetic_eq_lem_15176 => ?_,
    fun v core_arithmetic_eq_lem_15176 => ?_, isOpen_iff_mem_nhds.2 fun v core_arithmetic_eq_lem_15176 => Filter.Eventually.and (U.isOpen.mem_nhds core_arithmetic_eq_lem_15176.1)
      ((a3 v (sub v core_arithmetic_eq_lem_15176.1)).continuousAt.eventually_ne core_arithmetic_eq_lem_15176.2), ⟨hv1, polynomial_rings_eq_lem_4406 (hU _ hv1).1 ((complex_analytic_eq_of_nat_deg_lem _ hv1).1 inj)⟩, fun _ core_arithmetic_eq_lem_15176 => core_arithmetic_eq_lem_15176.1,
    fun v core_arithmetic_eq_lem_15176 => (complex_analytic_eq_of_nat_deg_lem v core_arithmetic_eq_lem_15176.1).2 (polynomial_rings_eq_lem_3516 v (sub v core_arithmetic_eq_lem_15176.1) core_arithmetic_eq_lem_15176.2).2.1, fun v core_arithmetic_eq_lem_15176 => a2 v (sub v core_arithmetic_eq_lem_15176.1),
    fun v core_arithmetic_eq_lem_15176 => (polynomial_rings_eq_lem_3516 v (sub v core_arithmetic_eq_lem_15176.1) core_arithmetic_eq_lem_15176.2).1, fun k i l v core_arithmetic_eq_lem_15176 => (polynomial_rings_exists_lem_690 k i l).elim fun _ x => x.elim fun _ y =>
      (y v (sub v core_arithmetic_eq_lem_15176.1) core_arithmetic_eq_lem_15176.2).1, fun v core_arithmetic_eq_lem_15176 z => (sum_eq_of_det_lem_6 (polynomial_rings_eq_lem_3516 v (sub v core_arithmetic_eq_lem_15176.1) core_arithmetic_eq_lem_15176.2).2.1 (polynomial_rings_eq_lem_3516 v (sub v core_arithmetic_eq_lem_15176.1) core_arithmetic_eq_lem_15176.2).2.2 z).trans
        (congrArg _ (Finset.sum_congr rfl fun k _ => congrArg (· • _) (artin_galois_eq_lem_1126 v core_arithmetic_eq_lem_15176.1 k z).symm)), al, fun k i l => ?_⟩, rfl⟩
  · rw [complex_analytic_eq_lem_334 γ (sub v core_arithmetic_eq_lem_15176)]
    exact ((mvpoly_poly_eq_lem_1986 v (sub v core_arithmetic_eq_lem_15176)).2 γ).imp fun s x => ⟨x.1, x.2.trans
      (congrArg (fun z : CoreArithmeticNs1920 D.n ℤ => s • (z.map (Int.cast : ℤ → ℂ) * G v)) (polynomial_rings_eq_lem_4404.1 γ v).2.symm)⟩
  · have e := (mvpoly_poly_eq_lem_1986 v (sub v core_arithmetic_eq_lem_15176)).1
    have core_arithmetic_eq_lem_15176 := sub v core_arithmetic_eq_lem_15176
    change (1 - D.mvpoly_poly_coeff_ne_zero_lem D.y₀) * WittSubspaceNs282.map (MvPolynomial.eval v) * G v * D.mvpoly_poly_coeff_ne_zero_lem D.y₀ = 0
    rw [mul_assoc, sub_mul, one_mul, sub_eq_zero] at e
    rw [(polynomial_rings_eq_lem_4404.2 v).2, ← c.co core_arithmetic_eq_lem_15176, mul_assoc, e, ← mul_assoc, complex_analytic_eq_zero_lem_12 ch aut (c.bij.1 v core_arithmetic_eq_lem_15176).1, zero_mul]
  · obtain ⟨Q, Q', p⟩ := polynomial_rings_exists_lem_690 k i l
    obtain ⟨r1, -, r2, matrix_linear_le_lem_238, -⟩ := n0 _ _ {v ∈ U.Ω | h v ≠ 0} fun v p => U.x v (some (f p))
    have ar : ∀ k, ComplexAnalyticNs22 {v ∈ U.Ω | h v ≠ 0} (fun v p => U.x v (some (f p))) fun v => MatrixLinearNs2372.F.linear_recurrence_le_lem θ c₀ (c.pt v) k := fun k =>
      (al (some k)).imp fun _ z => ⟨z.1, fun v core_arithmetic_eq_lem_15176 => (congrArg _ ((hU v core_arithmetic_eq_lem_15176.1).2 k).symm).trans (z.2 v core_arithmetic_eq_lem_15176)⟩
    exact (r2 _ _ (r1 _ _ Q ar) (matrix_linear_le_lem_238 _ (r1 _ _ Q' ar) fun v core_arithmetic_eq_lem_15176 => (p v (sub v core_arithmetic_eq_lem_15176.1) core_arithmetic_eq_lem_15176.2).2.1)).2.imp fun R z =>
      ⟨z.1, fun v core_arithmetic_eq_lem_15176 => (congrArg _ (p v (sub v core_arithmetic_eq_lem_15176.1) core_arithmetic_eq_lem_15176.2).2.2).trans (z.2 v core_arithmetic_eq_lem_15176)⟩
end PureShimura.ComplexAnalyticNs6
