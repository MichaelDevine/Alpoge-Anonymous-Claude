import Proofs.Galois.GaloisIntermediateFieldNumberFieldEq
import Proofs.Matrix.MatrixLinearMapComplexIff2

namespace AuxNs4304

open AuxNs2092.K SchemeGaloisNs Matrix CategoryTheory

variable {K : AuxStruct297} {A : AuxNs4256 K} {σ : K →+* ℂ} {g k N m : ℕ} (X : AuxNs1145 A σ g k N m)

namespace AuxNs1145

noncomputable def AuxNs334 : V (Fin g) →+ aux_sym_3628 A σ :=
  .mk' (fun x => X.exp (X.linear *ᵥ aux_sym_5201 X.Ω x)) fun a b => by rw [aux_eq_lem_8190, mulVec_add, map_add]

private def aux_sym_271 : aux_sym_1701.AuxStruct9 A.X (Fin m) :=
  let c := X.aux_sym_10633
  ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩

theorem aux_surjective_lem_79 : Function.Surjective X.AuxNs334 := fun Q => by
  obtain ⟨v, rfl⟩ := X.exp_fld_19.surj Q
  obtain ⟨w, rfl⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 X.det_ne_zero.isUnit) v
  obtain ⟨R, hR⟩ := X.aux_sym_5808.aux_lem_29120
  obtain ⟨x, rfl⟩ := R.surjective w
  exact ⟨x, by rw [hR]; rfl⟩

theorem aux_eq_zero_lem_1691 (l) : X.AuxNs334 ((k : ℝ) • aux_sym_5846 l) = 0 := by
  rw [Nat.cast_smul_eq_nsmul, map_nsmul]
  exact X.exponent _ ⟨Sum.elim l.1 l.2, (aux_sym_4240.aux_sym_7528.complex_eq_of_matrix_lem_102 X.Ω (Sum.elim l.1 l.2)).symm⟩

theorem aux_lem_157 (l) : AuxNs6166 (2 * k) X.Ω (N ^ 2) (X.form l) :=
  ⟨X.aux_sym_4241 l, fun v => X.periodic l _ (Eq.trans (congrArg X.AuxNs334 (by ext <;> simp [aux_sym_5846] <;> ring))
    (X.aux_eq_zero_lem_1691 (2 • v)))⟩

theorem iff_of_ring_hom_complex_lem_7 {R : Type} [Field R] (ψ : R →+* ℂ) {i : K →+* R} (hi : ψ.comp i = σ) {P : aux_sym_3628 A i} {y : Fin m → R}
    (h : X.aux_sym_10633.AuxNs2941 P.aux_decl_92 y) (x) : aux_sym_3628.map A ψ hi P = X.AuxNs334 x ↔ AuxNs352 ψ y (X.form · x) := by
  have k : X.aux_sym_271.aux_sym_6738 (aux_sym_3628.map A ψ hi P).hom.left fun l => ψ (y l) := aux_sym_1701.AuxStruct9.aux_sym_6738.map X.aux_sym_271 ψ h
  refine ⟨fun e => ?_, fun ⟨κ, aux_sym_6518, e⟩ => aux_sym_1701.AuxStruct9.aux_sym_6738.ext X.aux_sym_271
    ((aux_sym_1701.AuxStruct9.aux_sym_6738.smul X.aux_sym_271 k).2 ⟨Units.mk0 κ aux_sym_6518, e⟩) (X.aux_sym_9165 x)⟩
  rw [e] at k
  obtain ⟨u, hu⟩ := (aux_sym_1701.AuxStruct9.aux_sym_6738.smul X.aux_sym_271 k).1 (X.aux_sym_9165 x)
  exact ⟨u, u.ne_zero, hu⟩

theorem aux_lem_29750 {R : Type} [Field R] {i : K →+* R} (P : aux_sym_3628 A i) : ∃ y, X.aux_sym_10633.AuxNs2941 P.aux_decl_92 y :=
  X.aux_sym_271.aux_sym_4273 P.aux_decl_92

private theorem aux_ne_zero_lem_216 (x) : (X.form · x) ≠ 0 := fun z => by
  obtain ⟨l, -, u, -⟩ := X.aux_sym_9165 x
  exact u.ne_zero (congrFun z l)

private theorem complex_iff_lem_15 (x y) : X.AuxNs334 x = X.AuxNs334 y ↔ ∃ c : ℂ, (X.form · x) = c • (X.form · y) := by
  have k : X.aux_sym_271.aux_sym_6738 (X.AuxNs334 y).hom.left (X.form · y) := X.aux_sym_9165 y
  refine ⟨fun e => ?_, fun ⟨c, e⟩ => aux_sym_1701.AuxStruct9.aux_sym_6738.ext X.aux_sym_271 (X.aux_sym_9165 x) ((aux_sym_1701.AuxStruct9.aux_sym_6738.smul X.aux_sym_271 k).2
    ⟨Units.mk0 c (left_ne_zero_of_smul (e ▸ X.aux_ne_zero_lem_216 x)), e⟩)⟩
  rw [← e] at k
  obtain ⟨u, hu⟩ := (aux_sym_1701.AuxStruct9.aux_sym_6738.smul X.aux_sym_271 k).1 (X.aux_sym_9165 x)
  exact ⟨u, hu⟩

theorem complex_iff_lem_49 (N₀ : N ≠ 0) (hN : Even N) : ∃ f Λ, AuxNs1173 f Λ ∧ (∀ x, aux_sym_5201 X.Ω x ∈ Λ ↔ X.AuxNs334 x = 0) ∧
    ∀ x, ∃ κ : ℂ, κ ≠ 0 ∧ (X.form · x) = κ • f (aux_sym_5201 X.Ω x) := by
  choose f hf e using X.aux_sym_4241
  obtain ⟨R, hR⟩ := X.aux_sym_5808.aux_lem_29120
  have value (x) : (X.form · x) = ex ((N : ℂ) ^ 2 * (aux_sym_822 x.1 ⬝ᵥ aux_sym_5201 X.Ω x)) • fun l => f l (aux_sym_5201 X.Ω x) :=
    funext fun l => by simpa using e l x
  have diff : Differentiable ℂ fun z l => f l z := differentiable_pi.2 hf
  choose C hC using fun b => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (X.aux_sym_2770 b)
  let B : (Fin m → ℂ) →L[ℂ] (aux_sym_6119 (Fin g) N → ℂ) := (of C).mulVecLin.toContinuousLinearMap
  have comp : aux_sym_7047 N X.Ω = B ∘ fun z l => f l z := funext fun z => by
    obtain ⟨x, rfl⟩ := hR ▸ R.surjective z
    refine smul_right_injective _ (aux_sym_6445.aux_ne_zero_lem_866 ((N : ℂ) ^ 2 * (aux_sym_822 x.1 ⬝ᵥ aux_sym_5201 X.Ω x))) ?_
    beta_reduce
    rw [← X.aux_sym_5808.aux_eq_lem_3278, Function.comp_apply, ← map_smul, ← value]
    funext b
    rw [AuxNs2092.K.aux_sym_317, ← aux_eq_lem_13289 X.aux_sym_5808, ← congrFun (hC b) x]
    simp [B, mulVec, dotProduct]
  refine ⟨fun z l => f l z, (X.exp.comp X.linear.mulVecLin.toAddMonoidHom).ker, ⟨diff, fun z o => ?_, fun z t c h => ?_,
    fun z w => ?_, R '' Metric.closedBall 0 k, (isCompact_closedBall _ _).image R.continuous, fun z => ?_⟩,
    fun _ => Iff.rfl, fun x => ⟨_, aux_sym_6445.aux_ne_zero_lem_866 _, value x⟩⟩
  · obtain ⟨x, rfl⟩ := hR ▸ R.surjective z
    exact X.aux_ne_zero_lem_216 x (by rw [value, o, smul_zero])
  · refine (aux_lem_1779 X.aux_sym_5808 hN N₀).complex_fld_17 z t c ?_
    rw [comp, fderiv_comp z B.differentiableAt (diff z), B.fderiv, ContinuousLinearMap.comp_apply, h, map_smul]
    rfl
  · obtain ⟨x, rfl⟩ := hR ▸ R.surjective z
    obtain ⟨y, rfl⟩ := hR ▸ R.surjective w
    rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
    refine Iff.trans ⟨fun ⟨c, h⟩ => ?_, fun ⟨c, h⟩ => ?_⟩ (X.complex_iff_lem_15 x y).symm
    · exact ⟨_, by rw [value, value y, h, smul_smul, smul_smul, div_mul_cancel₀ _ (aux_sym_6445.aux_ne_zero_lem_866 _)]⟩
    · rw [value, value y, smul_smul, ← eq_inv_smul_iff₀ (aux_sym_6445.aux_ne_zero_lem_866 _), smul_smul] at h
      exact ⟨_, h⟩
  · obtain ⟨a, rfl⟩ := R.surjective z
    have p : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero X.ne_zero)
    obtain ⟨a, rfl⟩ : ∃ a', (k : ℝ) • a' = a := ⟨_, smul_inv_smul₀ p.ne' a⟩
    refine ⟨R ((k : ℝ) • (fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i))), ⟨_, ?_, rfl⟩, ?_⟩
    · have hx : ∀ x : Fin g → ℝ, ‖fun i => Int.fract (x i)‖ ≤ 1 := fun x =>
        (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
          rw [Real.norm_of_nonneg (Int.fract_nonneg _)]
          exact (Int.fract_lt_one _).le
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg p.le]
      exact mul_le_of_le_one_right p.le (max_le (hx _) (hx _))
    · rw [← map_sub, hR, ← smul_sub]
      refine Eq.trans (congrArg (fun y => X.AuxNs334 ((k : ℝ) • y)) ?_) (X.aux_eq_zero_lem_1691 (fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋))
      ext i <;> simp [aux_sym_5846]

end AuxNs1145

end AuxNs4304
