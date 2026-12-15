module

public import Proofs.CoreArithmetic.CoreArithmeticNs74LimitsCoreArithmeticEq

@[expose] public section

open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticNs74
open CoreArithmeticNs3666 MatrixLinearNs370
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {Γ : Type} [Fintype Γ] {n : ℕ}

omit [Fintype Γ] in
theorem core_arithmetic_prop_of_zmod_lem_40 {Z : towerBound → Γ} {C : Finset (OnePoint (ZMod p))} {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ C, ConvexMeasureConeNs2 Z (y v)) (s) : ConvexMeasureConeNs2 Z (zmodDef_6 p C y s) := fun g hg => by
  rw [abs_mem_of_zmod_lem_2]
  exact ConvexMeasureNs524.convex_measure_eq_lem_7684 C (fun v core_arithmetic_eq_lem_15176 => hy v core_arithmetic_eq_lem_15176 g hg) s

def CombinatoricsGraphNs350 (x y : ConvexMeasureNs1340 W n) (s : OnePoint (ZMod p)) (E : towerBound → ZMod (p ^ n) × ZMod (p ^ n)) : W.M.F :=
  convexMeasureDef_462 x y (fun ω => (E ω).1) (fun ω => (E ω).2) s

theorem coprime_eq_lem (n : ℕ) (s : OnePoint (ZMod p)) :
    ∃ e : ZMod (p ^ n) × ZMod (p ^ n) ≃+ ZMod (p ^ n) × ZMod (p ^ n),
      ∀ x y : ConvexMeasureNs1340 W n, CombinatoricsGraphNs350 x y s = fun E => IsCoreArithmeticEqPred2 x y (e ∘ E) := by
  cases s with
  | infty => exact ⟨AddEquiv.prodComm, fun _ _ => rfl⟩
  | coe s =>
    refine ⟨{ Equiv.prodCongrLeft fun b => Equiv.addRight ((s.val : ZMod (p ^ n)) * b) with map_add' := ?_ },
      fun _ _ => rfl⟩
    intro a b
    refine Prod.ext ?_ rfl
    change a.1 + b.1 + s.val * (a.2 + b.2) = a.1 + s.val * a.2 + (b.1 + s.val * b.2)
    ring

variable {x y x' y' : ConvexMeasureNs1340 W n}
theorem core_arithmetic_eq_lem_13364 (hx : Eqv x) (hy : Eqv y) (s) : Eqv (CombinatoricsGraphNs350 x y s) := by
  obtain ⟨e, he⟩ := coprime_eq_lem (W := W) n s
  rw [he]
  exact (core_arithmetic_eq_lem_12078 hx hy).comp (convex_measure_eq_lem_4216 e.toEquiv)

variable [W.IsDense]
theorem core_arithmetic_eq_lem_1066 (hx : ConvexMeasureStruct116 x) (hy : ConvexMeasureStruct116 y) (s) {E} (hE : MatrixLinearNs1134 E) : ConvexMeasureConeNs14 (CombinatoricsGraphNs350 x y s E) := by
  obtain ⟨e, he⟩ := coprime_eq_lem (W := W) n s
  rw [he]
  exact (core_arithmetic_eq_lem_7752 hx hy).coreArithmeticDef_824 _ (hE.comp (convex_measure_eq_lem_4216 e.toEquiv))
theorem core_arithmetic_prop_lem_2324 (hx : ConvexMeasureStruct116 x) (hy : ConvexMeasureStruct116 y) (hx' : Eqv x') (hy' : Eqv y') (h₁ : Le x x') (h₂ : Le y y') (s) :
    Le (CombinatoricsGraphNs350 x y s) (CombinatoricsGraphNs350 x' y' s) := by
  obtain ⟨e, he⟩ := coprime_eq_lem (W := W) n s
  rw [he, he]
  exact core_arithmetic_eq_lem_6892 e (core_arithmetic_prop_lem_540 hx hy hx' hy' h₁ h₂)
theorem core_arithmetic_prop_lem_304 (hx : ConvexMeasureStruct116 x) (hy : ConvexMeasureStruct116 y) (hx' : Eqv x') (hy' : ConvexMeasureStruct116 y') {s}
    (h : Le (CombinatoricsGraphNs350 x y s) (CombinatoricsGraphNs350 x' y' s)) : Le x x' := by
  obtain ⟨e, he⟩ := coprime_eq_lem (W := W) n s
  rw [he, he] at h
  exact core_arithmetic_prop_lem_3542 hx hy hx' hy' (core_arithmetic_eq_lem_5446 e h)

theorem matrix_linear_eq_zero_lem_1060 [AddCommGroup Γ] {θ : ℝ≥0} {C : Finset (OnePoint (ZMod p))} {s}
    {X Y : OnePoint (ZMod p) → (towerBound → Γ) → W.M.F} (hX : ∀ v, Eqv (X v)) (hY : ∀ v, Eqv (Y v))
    (add : ∀ E E', MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E') →
      zmodDef_6 p C (fun v => X v E ⊞₂ Y v E') s = zmodDef_6 p C (fun v => X v E) s ⊞₂ zmodDef_6 p C (fun v => Y v E') s)
    {Φ Ψ : (towerBound → Γ) → W.M.F} (artinGaloisDef_908 : ∀ E, MatrixLinearNs1134 E → ConvexMeasureConeNs14 (Φ E)) (h_step_hyp_60562 : ∀ E, MatrixLinearNs1134 E → ConvexMeasureConeNs14 (Ψ E))
    (mvpoly_poly_coeff_le_lem_128 : ∀ E, MatrixLinearNs1134 E → ConvexMeasureConeNs14 (zmodDef_6 p C (fun v => X v E) s) ∧ core_arithmetic_prop_lem_2 W θ (zmodDef_6 p C (fun v => X v E) s) = Φ E)
    (abelianHeightsDef_244 : ∀ E, MatrixLinearNs1134 E → core_arithmetic_prop_lem_2 W θ (zmodDef_6 p C (fun v => Y v E) s) = Ψ E) (le : ∀ v, Le (X v) (Y v)) : Le Φ Ψ := by
  have split : ∀ E E', MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E') →
      core_arithmetic_prop_lem_2 W θ (zmodDef_6 p C (fun v => X v E ⊞₂ Y v E') s) = Φ E ⊞₂ Ψ E' := fun E E' hE => by
    obtain ⟨coreArithmeticDef_824, h_step_hyp_45052⟩ := mvpoly_poly_coeff_le_lem_128 E hE.computable_eq_lem_10
    have sum_ne_zero_of_abs_lem := convex_measure_le_lem_2700 hE.computable_eq_lem_10 hE.mvpoly_poly_val_le_lem (core_arithmetic_prop_of_zmod_lem_40 (fun v _ => (hX v).polynomial_rings_exists_lem hE.computable_eq_lem_10) s)
      (core_arithmetic_prop_of_zmod_lem_40 (C := C) (fun v _ => (hY v).polynomial_rings_exists_lem hE.snd) s) θ coreArithmeticDef_824 (h_step_hyp_45052 ▸ artinGaloisDef_908 E hE.computable_eq_lem_10)
    rw [h_step_hyp_45052, abelianHeightsDef_244 E' hE.snd, (convex_measure_iff_lem_368 _).1 (h_step_hyp_60562 E' hE.snd), convex_measure_iff_lem_362, mul_zero, ← add E E' hE] at sum_ne_zero_of_abs_lem
    exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm sum_ne_zero_of_abs_lem (sq_nonneg _)))
  intro E E' hE
  rw [← split E E' hE, ← split _ E' (hE.matrix_linear_eq_lem_2346 fun c => c)]
  exact congrArg (fun z => core_arithmetic_prop_lem_2 W θ (zmodDef_6 p C z s)) (funext fun v => le v E E' hE)

end PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticNs74
