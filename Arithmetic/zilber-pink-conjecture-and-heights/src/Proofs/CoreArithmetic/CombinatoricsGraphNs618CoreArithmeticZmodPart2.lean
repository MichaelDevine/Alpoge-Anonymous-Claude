module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs618LimitsCoreArithmeticEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticNs74
open _root_.PlacedTensorLiouville
open CoreArithmeticNs3666 MatrixLinearNs370
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {Γ : Type} [Fintype Γ] {n : ℕ}

omit [Fintype Γ] in
theorem core_arithmetic_prop_of_zmod_lem_40 {Z : towerBound → Γ} {C : Finset (OnePoint (ZMod p))} {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ C, ConvexMeasureConeNs2 Z (y v)) (s) : ConvexMeasureConeNs2 Z (zmodDef_6 p C y s) :=
  (card_abs_zmod_mem_lem Z).fib C y s hy

def CombinatoricsGraphNs350 (x y : ConvexMeasureNs1340 W n) (s : OnePoint (ZMod p)) (E : towerBound → ZMod (p ^ n) × ZMod (p ^ n)) : W.M.F :=
  convexMeasureDef_462 x y (fun ω => (E ω).1) (fun ω => (E ω).2) s

theorem coprime_eq_lem (n : ℕ) (s : OnePoint (ZMod p)) :
    ∃ e : ZMod (p ^ n) × ZMod (p ^ n) ≃+ ZMod (p ^ n) × ZMod (p ^ n),
      ∀ x y : ConvexMeasureNs1340 W n, CombinatoricsGraphNs350 x y s = fun E => IsCoreArithmeticEqPred2 x y (e ∘ E) := by
  cases s with
  | infty => exact ⟨AddEquiv.prodComm, fun _ _ => rfl⟩
  | coe t =>
    let c : ZMod (p ^ n) := t.val
    refine ⟨⟨⟨fun a => (a.1 + c * a.2, a.2), fun a => (a.1 - c * a.2, a.2), fun a => by simp,
      fun a => by simp⟩, fun a b => by ext <;> simp only [Prod.fst_add, Prod.snd_add]; ring⟩,
      fun _ _ => rfl⟩

variable {x y x' y' : ConvexMeasureNs1340 W n}
theorem core_arithmetic_eq_lem_13364 (hx : Eqv x) (hy : Eqv y) (s) : Eqv (CombinatoricsGraphNs350 x y s) := fun g E hE => by
  obtain ⟨e, he⟩ := coprime_eq_lem (W := W) n s
  rw [he]
  exact core_arithmetic_eq_lem_12078 hx hy g _ (hE.comp (convex_measure_eq_lem_4216 e.toEquiv))

variable [W.IsDense]
theorem core_arithmetic_eq_lem_1066 (hx : ConvexMeasureStruct116 x) (hy : ConvexMeasureStruct116 y) (s) {E} (hE : MatrixLinearNs1134 E) : ConvexMeasureConeNs14 (CombinatoricsGraphNs350 x y s E) := by
  obtain ⟨e, he⟩ := coprime_eq_lem (W := W) n s
  rw [he]
  exact (core_arithmetic_eq_lem_7752 hx hy).coreArithmeticDef_824 _ (hE.comp (convex_measure_eq_lem_4216 e.toEquiv))

theorem core_arithmetic_prop_lem_2324 (hx : ConvexMeasureStruct116 x) (hy : ConvexMeasureStruct116 y) (hx' : Eqv x') (hy' : Eqv y') (h₁ : Le x x')
    (h₂ : Le y y') (s) : Le (CombinatoricsGraphNs350 x y s) (CombinatoricsGraphNs350 x' y' s) := by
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
    (abelianHeightsDef_244 : ∀ E, MatrixLinearNs1134 E → core_arithmetic_prop_lem_2 W θ (zmodDef_6 p C (fun v => Y v E) s) = Ψ E) (le : ∀ v, Le (X v) (Y v)) :
    Le Φ Ψ := by
  have key : ∀ A B, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A B) →
      core_arithmetic_prop_lem_2 W θ (zmodDef_6 p C (fun v => X v A ⊞₂ Y v B) s) = Φ A ⊞₂ Ψ B := by
    intro A B h
    obtain ⟨n₁, c₁⟩ := mvpoly_poly_coeff_le_lem_128 A h.computable_eq_lem_10
    have sq := convex_measure_le_lem_2700 h.computable_eq_lem_10 h.mvpoly_poly_val_le_lem (core_arithmetic_prop_of_zmod_lem_40 (C := C) (fun v _ => (hX v).polynomial_rings_exists_lem h.computable_eq_lem_10) s)
      (core_arithmetic_prop_of_zmod_lem_40 (C := C) (fun v _ => (hY v).polynomial_rings_exists_lem h.snd) s) θ n₁ (c₁ ▸ artinGaloisDef_908 A h.computable_eq_lem_10)
    rw [abelianHeightsDef_244 B h.snd, (convex_measure_iff_lem_368 _).1 (h_step_hyp_60562 B h.snd), convex_measure_iff_lem_362, mul_zero] at sq
    rw [add A B h, ← c₁]
    exact dist_le_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm sq (sq_nonneg _))).le
  intro E E' hE
  rw [← key E E' hE, ← key (fun ω => E ω + E' ω) E' (hE.matrix_linear_eq_lem_2346 id)]
  exact congrArg (fun z => core_arithmetic_prop_lem_2 W θ (zmodDef_6 p C z s)) (funext fun v => le v E E' hE)

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticNs74
