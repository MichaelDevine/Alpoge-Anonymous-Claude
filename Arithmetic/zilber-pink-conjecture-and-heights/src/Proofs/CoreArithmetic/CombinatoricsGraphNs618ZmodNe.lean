module
public import Proofs.CoreArithmetic.FieldZmod370
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SplitZmodZmodLt

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] {σ : Type} [Fintype σ] [DecidableEq σ]
  {m : ℕ}

def IsZmodNePred [NeZero m] (f : O → ZMod m) (τ : ℝ) (E : σ → towerBound → ZMod m) (V : σ → towerBound → O) : Prop :=
  MatrixLinearNs1134 (fun o α => E α o) ∧ ∀ α, card_abs_prod_le_lem (fun o => E α o ≠ f (V α o)) ≤ τ

namespace CoreArithmeticNs2150

theorem core_arithmetic_prop_lem_2646 {Γ Δ : Type} {Y : towerBound → Δ} {Z : towerBound → Γ} (f : Γ → Δ) (h : ∀ ω, Y ω = f (Z ω)) :
    IsConvexMeasureEqPred184 Y Z :=
  fun ω ω' hz => by rw [h ω, h ω', hz]

abbrev CoreArithmeticNs706 (D : Type) (j₀ : D) (n : ℕ) : Type := {j // j ≠ j₀} → ZMod n

def split (j₀ : D) (n : ℕ) : convexMeasureDef_696 D n ≃ ZMod n × CoreArithmeticNs706 D j₀ n where
  toFun x := (x j₀, fun j => x j.1)
  invFun p j := if h : j = j₀ then p.1 else p.2 ⟨j, h⟩
  left_inv x := by
    funext j
    by_cases h : j = j₀
    · subst h
      simp
    · simp [h]
  right_inv p := by
    refine Prod.ext (by simp) (funext fun j => ?_)
    simp [j.2]

def IsCoreArithmeticPropPred52 {Γ Δ Λ : σ → Type} (e : ∀ α, Γ α × Δ α ≃ Λ α) :
    ((∀ α, Γ α) × (∀ α, Δ α)) ≃ (∀ α, Λ α) where
  toFun p α := e α (p.1 α, p.2 α)
  invFun y := (fun α => ((e α).symm (y α)).1, fun α => ((e α).symm (y α)).2)
  left_inv p := by
    refine Prod.ext (funext fun α => ?_) (funext fun α => ?_) <;> simp
  right_inv y := by
    funext α
    simp

def sumZmodZmodDef_16 (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) {n : ℕ} (r : CoreArithmeticNs706 D j₀ n) : ZMod m :=
  ρ (∑ j : {j // j ≠ j₀}, ((r j).val : ℤ) • b j.1)

def zmodDef_62 (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) (u : (ZMod m)ˣ) (n : ℕ)
    (p : ZMod m × (Fin (n / m) × CoreArithmeticNs706 D j₀ n)) : convexMeasureDef_696 D n :=
  (split j₀ n).symm ((((u⁻¹ * (p.1 - sumZmodZmodDef_16 b ρ j₀ p.2.2) : ZMod m).val + m * (p.2.1 : ℕ) : ℕ) : ZMod n), p.2.2)

theorem core_arithmetic_lt_of_zmod_lem_4 [NeZero m] {n : ℕ} (a : ZMod m) (k : Fin (n / m)) : a.val + m * (k : ℕ) < n := by
  have h1 : a.val < m := ZMod.val_lt a
  have h2 : (k : ℕ) + 1 ≤ n / m := k.2
  calc a.val + m * (k : ℕ) < m + m * (k : ℕ) := by omega
    _ = m * ((k : ℕ) + 1) := by ring
    _ ≤ m * (n / m) := Nat.mul_le_mul_left _ h2
    _ ≤ n := Nat.mul_div_le n m

theorem zmod_eq_lem_76 [NeZero m] (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) (u : (ZMod m)ˣ) (n : ℕ)
    (p : ZMod m × (Fin (n / m) × CoreArithmeticNs706 D j₀ n)) :
    (zmodDef_62 b ρ j₀ u n p j₀).val = (u⁻¹ * (p.1 - sumZmodZmodDef_16 b ρ j₀ p.2.2) : ZMod m).val + m * (p.2.1 : ℕ) := by
  simp only [zmodDef_62, split, Equiv.coe_fn_symm_mk, dite_true]
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (core_arithmetic_lt_of_zmod_lem_4 _ _)]

theorem core_arithmetic_eq_of_zmod_lem_134 (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) (u : (ZMod m)ˣ) (n : ℕ)
    (p : ZMod m × (Fin (n / m) × CoreArithmeticNs706 D j₀ n)) (j : {j // j ≠ j₀}) : zmodDef_62 b ρ j₀ u n p j.1 = p.2.2 j := by
  simp [zmodDef_62, split, j.2]

theorem inj_prop_of_zmod_lem_4 [NeZero m] (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) (u : (ZMod m)ˣ)
    (n : ℕ) : Function.Injective (zmodDef_62 b ρ j₀ u n) := by
  rintro ⟨e, k, r⟩ ⟨e', k', r'⟩ h
  have hr : r = r' := funext fun j => by
    have h1 := core_arithmetic_eq_of_zmod_lem_134 b ρ j₀ u n (e, k, r) j
    have h2 := core_arithmetic_eq_of_zmod_lem_134 b ρ j₀ u n (e', k', r') j
    rw [h] at h1
    exact h1.symm.trans h2
  subst hr
  have core_arithmetic_eq_lem_15176 := congrArg (fun x : convexMeasureDef_696 D n => (x j₀).val) h
  simp only [zmod_eq_lem_76] at core_arithmetic_eq_lem_15176
  set a := (u⁻¹ * (e - sumZmodZmodDef_16 b ρ j₀ r) : ZMod m)
  set a' := (u⁻¹ * (e' - sumZmodZmodDef_16 b ρ j₀ r) : ZMod m)
  have hm : 0 < m := NeZero.pos m
  have ha : a.val = a'.val := by
    have := congrArg (· % m) core_arithmetic_eq_lem_15176
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] at this
    exact this
  have hk : (k : ℕ) = k' := by
    have := congrArg (· / m) core_arithmetic_eq_lem_15176
    simp only [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt (ZMod.val_lt _), zero_add] at this
    exact this
  have ha' : a = a' := ZMod.val_injective m ha
  have he : e = e' := by
    have := congrArg (fun x => (u : ZMod m) * x) ha'
    simp only [a, a', ← mul_assoc, Units.mul_inv, one_mul] at this
    exact sub_left_injective this
  rw [he, Fin.ext hk]

theorem core_arithmetic_eq_of_zmod_lem_174 [NeZero m] (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) (u : (ZMod m)ˣ)
    (hu : ρ (b j₀) = u) (n : ℕ) (p : ZMod m × (Fin (n / m) × CoreArithmeticNs706 D j₀ n)) :
    ρ (core_arithmetic_iff_lem_206 b (zmodDef_62 b ρ j₀ u n p)) = p.1 := by
  have hs : ∑ j : {j // j ≠ j₀}, (((zmodDef_62 b ρ j₀ u n p) j.1).val : ℤ) • b j.1 =
      ∑ j : {j // j ≠ j₀}, ((p.2.2 j).val : ℤ) • b j.1 :=
    Finset.sum_congr rfl fun j _ => by rw [core_arithmetic_eq_of_zmod_lem_134]
  unfold core_arithmetic_iff_lem_206
  rw [Fintype.sum_eq_add_sum_subtype_ne _ j₀, hs, map_add, zmod_eq_lem_76, map_zsmul, hu, zsmul_eq_mul]
  change _ + sumZmodZmodDef_16 b ρ j₀ p.2.2 = _
  push_cast
  rw [ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val, mul_comm, ← mul_assoc, Units.mul_inv,
    one_mul, sub_add_cancel]

theorem zmod_eq_lem_562 [NeZero m] (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) (u : (ZMod m)ˣ) {n : ℕ}
    [NeZero n] (x : convexMeasureDef_696 D n) (a : ZMod m) (k : Fin (n / m))
    (h : ((x j₀).val : ℤ) = (a.val : ℤ) + (m : ℤ) * ((k : ℕ) : ℤ)) :
    x = zmodDef_62 b ρ j₀ u n ((u : ZMod m) * a + sumZmodZmodDef_16 b ρ j₀ (fun j => x j.1), k, fun j => x j.1) := by
  have h' : (x j₀).val = a.val + m * (k : ℕ) := by exact_mod_cast h
  apply (split j₀ n).injective
  refine Prod.ext ?_ (funext fun j => ?_)
  · simp only [zmodDef_62, Equiv.apply_symm_apply, add_sub_cancel_right, ← mul_assoc, Units.inv_mul, one_mul]
    change x j₀ = _
    rw [← h', ZMod.natCast_zmod_val]
  · simp only [zmodDef_62, Equiv.apply_symm_apply]
    rfl

def mvpolyPolyDef_60 (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) (u : (ZMod m)ˣ) (n : ℕ) :
    (ZMod m × Fin (n / m)) × CoreArithmeticNs706 D j₀ n ≃ ZMod m × (Fin (n / m) × CoreArithmeticNs706 D j₀ n) where
  toFun p := ((u : ZMod m) * p.1.1 + sumZmodZmodDef_16 b ρ j₀ p.2, (p.1.2, p.2))
  invFun y := (((u⁻¹ : (ZMod m)ˣ) * (y.1 - sumZmodZmodDef_16 b ρ j₀ y.2.2), y.2.1), y.2.2)
  left_inv p := by
    obtain ⟨⟨a, k⟩, r⟩ := p
    simp [← mul_assoc]
  right_inv y := by
    obtain ⟨e, k, r⟩ := y
    simp [← mul_assoc]

end CoreArithmeticNs2150

open CoreArithmeticNs2150 in
theorem ZmodZmodStruct2 [NeZero m] (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m)
    (hρ : ∃ j, IsUnit (ρ (b j))) {q : σ → ℕ} [∀ α, NeZero (q α)] {X : (α : σ) → towerBound → convexMeasureDef_696 D (q α)}
    (hX : MatrixLinearNs1134 fun o α => X α o) {Δ : Type} {Z : towerBound → Δ} (IsConvexMeasureExistsPred82 : Loc Z)
    (hXZ : Indep (fun o α => X α o) Z) (hm : ∀ α, m ≤ q α) :
    ∃ (Θ : σ → Type) (_ : ∀ α, Fintype (Θ α)) (_ : ∀ α, DecidableEq (Θ α)) (_ : ∀ α, Nonempty (Θ α))
      (E : σ → towerBound → ZMod m) (Q : (α : σ) → towerBound → Θ α) (dec : (α : σ) → ZMod m × Θ α → convexMeasureDef_696 D (q α)),
      (∀ α, Function.Injective (dec α)) ∧ (∀ α e θ, ρ (core_arithmetic_iff_lem_206 b (dec α (e, θ))) = e) ∧
        MatrixLinearNs1134 (fun o α => (E α o, Q α o)) ∧
        Indep (fun o => ((fun α => X α o), (fun α => E α o), (fun α => Q α o))) Z ∧
        ∀ α, card_abs_prod_le_lem (fun o => X α o ≠ dec α (E α o, Q α o)) ≤ (m : ℝ) / q α := by
  obtain ⟨j₀, prop_fld_236⟩ := hρ
  set u := prop_fld_236.unit
  have hu : ρ (b j₀) = (u : ZMod m) := prop_fld_236.unit_spec.symm
  let φ := (IsCoreArithmeticPropPred52 fun α => (split j₀ (q α)).symm).symm
  let SchemesCurvesNs536 : towerBound → ((α : σ) → convexMeasureDef_696 D (q α)) := fun o α => X α o
  let h_step_hyp_54702 : towerBound → ((α : σ) → ZMod (q α)) := fun o α => X α o j₀
  let PolynomialRingsNs1974 : towerBound → ((α : σ) → CoreArithmeticNs706 D j₀ (q α)) := fun o α j => X α o j.1
  have hφ : ∀ o, φ (SchemesCurvesNs536 o) = (h_step_hyp_54702 o, PolynomialRingsNs1974 o) := fun o => rfl
  have h_step_hyp_18170 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 h_step_hyp_54702 PolynomialRingsNs1974) := convex_measure_eq_lem_4042 hX φ
  obtain ⟨h_le_hyp_2596, h_ideal_hyp_70, h_le_hyp_8764⟩ := convex_measure_iff_lem_102.1 h_step_hyp_18170
  have h_step_hyp_43852 : Indep (mvpoly_poly_eq_lem_28 h_step_hyp_54702 PolynomialRingsNs1974) Z :=
    hXZ.mono (core_arithmetic_prop_lem_2646 (fun x => φ x) fun o => (hφ o).symm) (core_arithmetic_eq_lem_17244 Z)
  have h1 : Indep Z (mvpoly_poly_eq_lem_28 PolynomialRingsNs1974 h_step_hyp_54702) :=
    (h_step_hyp_43852.mono (core_arithmetic_prop_lem_2646 (fun p => (p.2, p.1)) fun _ => rfl) (core_arithmetic_eq_lem_17244 Z)).symm
  have h_step_hyp_50700 : Indep h_step_hyp_54702 (mvpoly_poly_eq_lem_28 Z PolynomialRingsNs1974) := (Indep.convex_measure_eq_lem_18 h1 h_le_hyp_8764.symm).1.symm
  have h_step_hyp_27358 : Loc (mvpoly_poly_eq_lem_28 Z PolynomialRingsNs1974) := convex_measure_eq_lem_6678 IsConvexMeasureExistsPred82 h_ideal_hyp_70.1 Prod.mk
  obtain ⟨E', Q', h_le_hyp_1350, hind, hpr⟩ := zmod_exists_lem_30 h_le_hyp_2596 h_step_hyp_27358 h_step_hyp_50700 hm
  let IsIdealSumIdealExistsPred2 : towerBound → ((α : σ) → ZMod m × Fin (q α / m)) := fun o α => (E' α o, Q' α o)
  let T : towerBound → ((α : σ) → ZMod (q α)) × ((α : σ) → ZMod m) × ((α : σ) → Fin (q α / m)) :=
    fun o => ((fun α => h_step_hyp_54702 o α), (fun α => E' α o), (fun α => Q' α o))
  have h_step_hyp_45594 : Indep IsIdealSumIdealExistsPred2 PolynomialRingsNs1974 :=
    hind.mono (core_arithmetic_prop_lem_2646 (fun t α => (t.2.1 α, t.2.2 α)) fun _ => rfl) (inj_eq_lem_156 Z PolynomialRingsNs1974)
  have h_step_hyp_15142 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 IsIdealSumIdealExistsPred2 PolynomialRingsNs1974) := convex_measure_iff_lem_102.2 ⟨h_le_hyp_1350, h_ideal_hyp_70, h_step_hyp_45594⟩
  have hTR : Indep (mvpoly_poly_eq_lem_28 T PolynomialRingsNs1974) Z := by
    have h2 : Indep T (mvpoly_poly_eq_lem_28 PolynomialRingsNs1974 Z) :=
      hind.mono (core_arithmetic_eq_lem_17244 T) (core_arithmetic_prop_lem_2646 (fun p => (p.2, p.1)) fun _ => rfl)
    have h3 : Indep PolynomialRingsNs1974 Z :=
      hXZ.mono (core_arithmetic_prop_lem_2646 (fun x α j => x α j.1) fun _ => rfl) (core_arithmetic_eq_lem_17244 Z)
    exact (Indep.convex_measure_eq_lem_18 h2 h3).1
  let ψ := IsCoreArithmeticPropPred52 fun α => mvpolyPolyDef_60 b ρ j₀ u (q α)
  refine ⟨fun α => Fin (q α / m) × CoreArithmeticNs706 D j₀ (q α), fun α => inferInstance, fun α => inferInstance,
    fun α => ⟨(⟨0, Nat.div_pos (hm α) (NeZero.pos m)⟩, 0)⟩,
    fun α o => (u : ZMod m) * E' α o + sumZmodZmodDef_16 b ρ j₀ (PolynomialRingsNs1974 o α), fun α o => (Q' α o, PolynomialRingsNs1974 o α),
    fun α => zmodDef_62 b ρ j₀ u (q α), fun α => inj_prop_of_zmod_lem_4 b ρ j₀ u (q α),
    fun α e θ => core_arithmetic_eq_of_zmod_lem_174 b ρ j₀ u hu (q α) (e, θ), ?_, ?_, fun α => ?_⟩
  · exact convex_measure_eq_lem_4042 h_step_hyp_15142 ψ
  · refine hTR.mono (core_arithmetic_prop_lem_2646 (fun p => (φ.symm (p.1.1, p.2),
      fun α => (u : ZMod m) * p.1.2.1 α + sumZmodZmodDef_16 b ρ j₀ (p.2 α), fun α => (p.1.2.2 α, p.2 α))) fun o => ?_)
      (core_arithmetic_eq_lem_17244 Z)
    refine Prod.ext ?_ rfl
    exact (φ.symm_apply_apply (SchemesCurvesNs536 o)).symm
  · refine le_trans (convex_measure_iff_lem_124 fun o coeff_ne_zero_of_val_lem => ?_) (hpr α)
    intro hB
    exact coeff_ne_zero_of_val_lem (zmod_eq_lem_562 b ρ j₀ u (X α o) (E' α o) (Q' α o) hB)

end AnalyticZeroFree.Field
