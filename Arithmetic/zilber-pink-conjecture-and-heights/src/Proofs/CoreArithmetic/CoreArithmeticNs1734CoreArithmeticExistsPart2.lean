import Proofs.LinearRecurrence.CoreArithmeticNs1734LinearRecurrenceMem
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.MatrixLinearNs1452CoreArithmeticLe
import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmeticNs494
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734
open Matrix Polynomial MatrixLinearNs1452
open ArtinGaloisNs1064 (ConvexMeasureNs1968)
section
variable {n : ℕ} {Lt : MatrixMatrixSumStruct n} {F : Type} [Field F] [CharZero F]
variable {l : ℕ} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 n l} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs l} {μ ν ρ : Fin l → ℤ} {O : ValuationSubring F} {ϖ : Fˣ} {g : CoreArithmeticNs1920 n F}
end
def IsCoreArithmeticExistsPred360 : Prop := CoreArithmeticNs3716 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 2)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun e _ => ∀ x b j : CoreArithmeticNs1920 e.s.N e.K, x ∈ G e.H ⊤ ⊤ → x.map e.σ = x → b.map e.σ = b → j.map e.σ = j →
  Commute b x → Commute j x → e.artinGaloisDef_1172 ⊤ e.μ b 1 → j ∈ G e.H ⊤ e.W.toSubring → ¬ CoreArithmeticNs3092 x → ∃ h : ℕ → CoreArithmeticNs1920 e.s.N e.K, ∀ i,
    (h i).map e.σ = h i ∧ e.artinGaloisDef_1172 ⊤ e.μ b (h i) ∧ e.CoreArithmeticNs2776 (h i) (j * h i) ∧
    ∀ i', i < i' → ∀ g ∈ G e.H ⊤ ⊤, g.map e.σ = g → Commute g x → ¬ e.CoreArithmeticNs2776 (h i) (g * h i')
theorem core_arithmetic_eq_lem_9296 (coeff_nat_deg_sum_iff_lem : IsNcardAbsExistsPred22) : IsCoreArithmeticExistsPred360 := fun s => by
  obtain ⟨c, c0, submoduleZmodDef_2⟩ := s.hH.1.core_arithmetic_le_lem_1712
  refine ⟨c, c0, fun p e sum_eq_lem_1098 hc x b j x1 core_arithmetic_le_lem_5742 polynomial_rings_eq_lem_4406 core_arithmetic_eq_lem_9840 polynomial_rings_eq_lem_3516 prop_fld_68 coreArithmeticDef_2134 mvpolyPolyDef_950 deriv_norm_integral_le_lem => ?_⟩
  subst sum_eq_lem_1098
  have σ := e.hH.1
  have val_iff_lem_160 := (coeff_nat_deg_sum_iff_lem.2 p e).1
  have hϖ : e.ϖ.1 ∈ e.W.toSubring := val_iff_lem_160.2.1
  let F := RingHom.eqLocusField e.σ.toRingHom (RingHom.id _)
  have up : ∀ y : CoreArithmeticNs1920 e.s.N e.K, y.map e.σ = y → ∃ y₀ : CoreArithmeticNs1920 e.s.N F, y = y₀.map F.subtype := fun y h =>
    ⟨.of fun i j => ⟨y i j, congrFun (congrFun h i) j⟩, rfl⟩
  have cm : ∀ {y y' : CoreArithmeticNs1920 e.s.N F}, Commute (y.map F.subtype) (y'.map F.subtype) → Commute y y' := fun h =>
    Matrix.map_injective F.subtype.injective (Matrix.map_mul.trans (h.eq.trans Matrix.map_mul.symm))
  have u : e.v.ν (c.factorial : ℂ)⁻¹ ≤ 1 := by
    rw [map_inv₀, e.nu_2 (e.v.hp.1.coprime_iff_not_dvd.2 (mt e.v.hp.1.dvd_factorial.1 hc.not_ge)).symm, inv_one]
  obtain ⟨γ, δ⟩ := submoduleZmodDef_2 c le_rfl _ (val_eq_lem_256 e.W.toSubring c.factorial_ne_zero ((e.matrixDetDef_36 _).2 u))
  obtain ⟨x, rfl⟩ := up x core_arithmetic_le_lem_5742
  obtain ⟨k₀, linear_recurrence_eq_lem_476, ν, z, z0, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := linear_recurrence_exists_lem_2 (O := e.W.comap F.subtype) (submoduleZmodDef_2 c le_rfl _ (val_eq_lem_256
    (e.W.comap F.subtype).toSubring c.factorial_ne_zero
    ((e.matrixDetDef_36 _).2 u))).2 (linear_recurrence_eq_lem_676 _ ((core_arithmetic_exists_lem_1322 σ _).matrix_linear_prop_lem_1686 x1)) (mt (CoreArithmeticNs3092.map _) deriv_norm_integral_le_lem)
  have linear_recurrence_eq_lem_486 : k₀.map F.subtype ∈ G e.H ⊤ e.W.toSubring := core_arithmetic_mem_lem_442 two_ne_zero.isUnit _ (fun _ h => h) linear_recurrence_eq_lem_476
  have linear_recurrence_eq_lem_500 : (k₀.map F.subtype).map e.σ = k₀.map F.subtype := Matrix.ext fun i j => (k₀ i j).2
  have witt_subspace_eq_lem_336 : ∀ (i : ℕ) y, y.map e.σ = y → Commute y (x.map F.subtype) →
      CoreArithmeticNs3732 e.H ((i : ℤ) • ν) (k₀.map F.subtype * y * (k₀.map F.subtype)⁻¹) := fun i y a b => by
    obtain ⟨y, rfl⟩ := up y a
    rw [← map_inv' (core_arithmetic_mem_lem_664 σ linear_recurrence_eq_lem_476), ← Matrix.map_mul, ← Matrix.map_mul]
    refine fun a a' f => (p1 y (cm b)).map _ a a' ?_
    rw [dotProduct_smul, dotProduct_smul] at f
    exact lt_of_mul_lt_mul_left f i.cast_nonneg
  have core_arithmetic_exists_lem_182 : ∀ i, (k₀.map F.subtype *ᵥ F.subtype ∘ z) i ≠ 0 → 0 < e.H.wt i ⬝ᵥ ν := fun i a => p2 i fun f => a
    ((RingHom.map_mulVec _ _ _ i).symm.trans (by rw [f, map_zero]))
  generalize k₀.map F.subtype = k at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182
  obtain ⟨i0, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := polynomial_rings_mem_lem_516 σ linear_recurrence_eq_lem_486
  have core_arithmetic_iff_lem_206 : ∀ ν, k⁻¹ * e.H.tensorPower (-ν) e.ϖ * (e.H.tensorPower ν e.ϖ * k) = 1 := fun ν => by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ k, core_arithmetic_eq_lem_15172, Matrix.one_mul, core_arithmetic_le_lem_2850]
  have hσ : ∀ ν, (k⁻¹ * e.H.tensorPower ν e.ϖ).map e.σ = k⁻¹ * e.H.tensorPower ν e.ϖ := fun ν => Matrix.map_mul.trans (congrArg₂ _
    ((map_inv' (core_arithmetic_mem_lem_664 σ linear_recurrence_eq_lem_486) e.σ.toRingHom).trans (congrArg _ linear_recurrence_eq_lem_500)) ((convex_measure_eq_of_matrix_lem_154 e.σ.toRingHom ν e.ϖ).trans
      (congrArg _ (Units.ext (show e.σ e.ϖ.1 = e.ϖ.1 by rw [e.hϖ, map_natCast])))))
  refine ⟨fun i => k⁻¹ * e.H.tensorPower (-((i : ℤ) • ν)) e.ϖ, fun i => ⟨hσ _, ⟨mul_mem (tensor_liouville_le_lem_202 le_rfl le_top i0) (matrix_linear_ne_zero_lem_222 (MatrixLinearNs2.core_arithmetic_mem_lem_1110 _ _)), ?_⟩,
    ⟨_, abs_le_of_det_lem_2 δ hϖ (mul_mem (mul_mem linear_recurrence_eq_lem_486 mvpolyPolyDef_950) i0) (witt_subspace_eq_lem_336 i j core_arithmetic_eq_lem_9840 prop_fld_68), ?_⟩, fun i' lt g g1 g2 coreArithmeticDef_2204 ⟨r, r1, r2⟩ => z0 ?_⟩⟩
  · obtain ⟨-, a, a1, a', a2, f⟩ := coreArithmeticDef_2134
    rw [inv_one, Matrix.one_mul, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one] at f
    have := linear_recurrence_prop_lem_132 (μ := e.μ) γ δ val_iff_lem_160 (fun i => by have := e.hH.2.2 i; have := (e.s.w i).2; omega)
      ⟨_, mul_mem linear_recurrence_eq_lem_486 a1, _, mul_mem a2 i0, by rw [f]; simp only [Matrix.mul_assoc]⟩ (witt_subspace_eq_lem_336 i b polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516)
    rw [hσ, inv_eq_right_inv (core_arithmetic_iff_lem_206 _)]
    simpa only [Matrix.mul_assoc] using this
  · rw [← Matrix.one_mul (j * _), ← core_arithmetic_iff_lem_206 ((i : ℤ) • ν)]
    simp only [Matrix.mul_assoc]
  · obtain ⟨g, rfl⟩ := up g g2
    have h1 : g.map F.subtype *ᵥ F.subtype ∘ z = F.subtype ∘ z := funext fun a => (RingHom.map_mulVec _ _ _ a).symm.trans
      (by rw [core_arithmetic_ne_zero_lem_70 g (linear_recurrence_eq_lem_676 _ ((core_arithmetic_exists_lem_1322 σ _).matrix_linear_prop_lem_1686 g1)) (cm coreArithmeticDef_2204)]; rfl)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt lt
    let d : Fin e.s.N → e.K := fun a => if 0 < e.H.wt a ⬝ᵥ ν then (e.ϖ ^ ((m + 1) * e.H.wt a ⬝ᵥ ν)).1 else 0
    have h2 : diagonal d *ᵥ (e.H.tensorPower ((i : ℤ) • ν) e.ϖ * k) *ᵥ F.subtype ∘ z =
        (e.H.tensorPower (((i + m + 1 : ℕ) : ℤ) • ν) e.ϖ * k) *ᵥ F.subtype ∘ z := funext fun a => by
      simp only [← mulVec_mulVec, PolynomialRingsNs1684.ArtinGaloisNs1828.tensorPower, mulVec_diagonal, d]
      split_ifs with f
      · rw [← mul_assoc, ← Units.val_mul, ← _root_.zpow_add, dotProduct_smul, dotProduct_smul]
        congr 3
        push_cast
        simp only [smul_eq_mul]
        ring
      · rw [not_not.1 (mt (core_arithmetic_exists_lem_182 a) f), mul_zero, mul_zero, mul_zero]
    have h3 := Loc.S.polynomial_rings_exists_lem (Loc.S.mul (matrix_linear_mem_lem_2114 δ.two r1) (g' := diagonal d) fun a a' => by
      rw [diagonal_apply]
      simp only [d]
      split_ifs with f f'
      · rw [Units.val_zpow_eq_zpow_val, e.hϖ]
        refine lt_of_eq_of_lt (congrArg e.v.ν (map_zpow₀ e.K.subtype _ _)) ?_
        rw [map_zpow₀, map_natCast]
        exact zpow_lt_one₀ (e.v.ν.pos (Nat.cast_ne_zero.2 e.v.hp.1.ne_zero)) (e.core_arithmetic_le_lem_36.1 e.w.lt) (by positivity)
      all_goals simp) (w := (e.H.tensorPower ((i : ℤ) • ν) e.ϖ * k) *ᵥ F.subtype ∘ z) (by
      rw [← mulVec_mulVec, h2, mulVec_mulVec, ← Matrix.one_mul r, ← mul_eq_one_comm.1 (core_arithmetic_iff_lem_206 ((i : ℤ) • ν)), Matrix.mul_assoc _ _ r,
        ← r2, Matrix.mul_assoc, Matrix.mul_assoc (g.map _), core_arithmetic_iff_lem_206, Matrix.mul_one, ← mulVec_mulVec, h1])
    suffices F.subtype ∘ z = 0 from funext fun a => F.subtype.injective (congrFun this a)
    rw [← one_mulVec (_ ∘ z), ← core_arithmetic_iff_lem_206 ((i : ℤ) • ν), ← mulVec_mulVec, h3, mulVec_zero]
end PureShimura.CoreArithmeticNs1734
