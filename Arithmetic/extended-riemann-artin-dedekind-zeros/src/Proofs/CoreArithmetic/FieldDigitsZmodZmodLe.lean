module
public import Proofs.CoreArithmetic.FieldZmod370
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.CoreArithmetic.FieldConvexMeasureBij

@[expose] public section

noncomputable section
open scoped BigOperators
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville MatrixLinearNs370

section Digits
variable {D : Type} [Fintype D]

def IsZmodZmodLePred (sumDef_204 : ℕ) {q : ℕ} (x : convexMeasureDef_696 D q) : convexMeasureDef_696 D sumDef_204 := fun j => (((x j).val : ℕ) : ZMod sumDef_204)

def zmodDef_248 (sumDef_204 v' : ℕ) {q : ℕ} (x : convexMeasureDef_696 D q) : D → ZMod v' := fun j => (((x j).val / sumDef_204 : ℕ) : ZMod v')

def zmodDef_256 (m0 M : ℕ) {q : ℕ} (x : convexMeasureDef_696 D q) : convexMeasureDef_696 D M :=
  fun j => ((((x j).val % (m0 * M)) / m0 : ℕ) : ZMod M)

def zmodDef_220 (m0 M v : ℕ) {q : ℕ} (x : convexMeasureDef_696 D q) : (D → ZMod v) × convexMeasureDef_696 D m0 :=
  (fun j => (((x j).val / (m0 * M) : ℕ) : ZMod v), fun j => (((x j).val : ℕ) : ZMod m0))

def zmodDef_24 (m0 M v₁ sumDef_204 : ℕ) {q : ℕ} (x : convexMeasureDef_696 D q) : (D → ZMod v₁) × convexMeasureDef_696 D m0 :=
  (fun j => ((((IsZmodZmodLePred sumDef_204 x) j).val / (m0 * M) : ℕ) : ZMod v₁), fun j => (((x j).val : ℕ) : ZMod m0))

end Digits

section Shift
variable {O : Type} [CommRing O] {D : Type} [Fintype D]

def suppSumDef_6 (b : Module.Basis D ℤ O) (m0 M : ℕ) {v : ℕ} (r : (D → ZMod v) × convexMeasureDef_696 D m0) : O :=
  ∑ j, ((((r.1 j).val * (m0 * M) + (r.2 j).val : ℕ) : ℤ) • b j)

def bijSumZmodDef (b : Module.Basis D ℤ O) (m0 M v₁ : ℕ) {v : ℕ} (r : (D → ZMod v) × convexMeasureDef_696 D m0) : O :=
  ∑ j, (((((r.1 j).val % v₁) * (m0 * M) + (r.2 j).val : ℕ) : ℤ) • b j)

end Shift

namespace CoreArithmeticDigitsNs2

theorem bij_eq_lem_44 (D : Type) [Fintype D] [DecidableEq D] {q : ℕ} (sumDef_204 v' : ℕ) [NeZero q] [NeZero sumDef_204] [NeZero v']
    (hq : q = sumDef_204 * v') : Function.Bijective (fun x : convexMeasureDef_696 D q => (IsZmodZmodLePred sumDef_204 x, zmodDef_248 sumDef_204 v' x)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  have h_mem_hyp_18 : 0 < sumDef_204 := Nat.pos_of_ne_zero (NeZero.ne sumDef_204)
  refine ⟨fun x y h => ?_, ?_⟩
  · funext j
    apply ZMod.val_injective
    have h1 : (((x j).val : ℕ) : ZMod sumDef_204) = (((y j).val : ℕ) : ZMod sumDef_204) := congrFun (congrArg Prod.fst h) j
    have h2 : (((x j).val / sumDef_204 : ℕ) : ZMod v') = (((y j).val / sumDef_204 : ℕ) : ZMod v') :=
      congrFun (congrArg Prod.snd h) j
    have e1 := core_arithmetic_eq_of_zmod_lem_238 h1
    have e2 := core_arithmetic_eq_of_zmod_lem_238 h2
    have hl : ∀ z : ZMod q, z.val < sumDef_204 * v' := fun z => hq ▸ ZMod.val_lt z
    rw [Nat.mod_eq_of_lt (core_arithmetic_lt_lem_2 h_mem_hyp_18 (hl (x j))),
      Nat.mod_eq_of_lt (core_arithmetic_lt_lem_2 h_mem_hyp_18 (hl (y j)))] at e2
    exact zmod_eq_lem_138 e1 e2
  · simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, mul_pow, hq]

theorem bij_eq_lem_54 (D : Type) [Fintype D] [DecidableEq D] {q : ℕ} (m0 M v : ℕ) [NeZero q] [NeZero m0] [NeZero M]
    [NeZero v] (hq : q = m0 * M * v) :
    Function.Bijective (fun x : convexMeasureDef_696 D q => (zmodDef_256 m0 M x, zmodDef_220 m0 M v x)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  have hm0 : 0 < m0 := Nat.pos_of_ne_zero (NeZero.ne m0)
  have h_step_hyp_61992 : 0 < m0 * M := Nat.mul_pos hm0 (Nat.pos_of_ne_zero (NeZero.ne M))
  have hb : ∀ a : ℕ, a % (m0 * M) / m0 < M := fun a => core_arithmetic_lt_lem_2 hm0 (Nat.mod_lt a h_step_hyp_61992)
  have hc : ∀ z : ZMod q, z.val / (m0 * M) < v := fun z => core_arithmetic_lt_lem_2 h_step_hyp_61992 (hq ▸ ZMod.val_lt z)
  refine ⟨fun x y h => ?_, ?_⟩
  · funext j
    apply ZMod.val_injective
    have h1 : (((x j).val % (m0 * M) / m0 : ℕ) : ZMod M) = (((y j).val % (m0 * M) / m0 : ℕ) : ZMod M) :=
      congrFun (congrArg Prod.fst h) j
    have h2 : (((x j).val / (m0 * M) : ℕ) : ZMod v) = (((y j).val / (m0 * M) : ℕ) : ZMod v) :=
      congrFun (congrArg (fun p => p.2.1) h) j
    have h3 : (((x j).val : ℕ) : ZMod m0) = (((y j).val : ℕ) : ZMod m0) :=
      congrFun (congrArg (fun p => p.2.2) h) j
    have e1 := core_arithmetic_eq_of_zmod_lem_238 h1
    have e2 := core_arithmetic_eq_of_zmod_lem_238 h2
    have matrix_linear_eq_lem_9940 := core_arithmetic_eq_of_zmod_lem_238 h3
    rw [Nat.mod_eq_of_lt (hb _), Nat.mod_eq_of_lt (hb _)] at e1
    rw [Nat.mod_eq_of_lt (hc _), Nat.mod_eq_of_lt (hc _)] at e2
    refine zmod_eq_lem_138 (k := m0 * M) (zmod_eq_lem_138 (k := m0) ?_ e1) e2
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right m0 M), Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right m0 M)]
    exact matrix_linear_eq_lem_9940
  · simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, mul_pow, hq]
    ring

theorem bij_eq_lem_34 (D : Type) [Fintype D] [DecidableEq D] {q sumDef_204 : ℕ} (m0 M v₁ v' : ℕ) [NeZero q] [NeZero sumDef_204]
    [NeZero m0] [NeZero M] [NeZero v₁] [NeZero v'] (hA : sumDef_204 = m0 * M * v₁) (hq : q = sumDef_204 * v') :
    Function.Bijective (fun x : convexMeasureDef_696 D q => (zmodDef_256 m0 M x, zmodDef_24 m0 M v₁ sumDef_204 x, zmodDef_248 sumDef_204 v' x)) := by
  subst hA hq
  rw [Fintype.bijective_iff_injective_and_card]
  have hm0 : 0 < m0 := Nat.pos_of_ne_zero (NeZero.ne m0)
  have h_step_hyp_61992 : 0 < m0 * M := Nat.mul_pos hm0 (Nat.pos_of_ne_zero (NeZero.ne M))
  have h_mem_hyp_18 : 0 < m0 * M * v₁ := Nat.mul_pos h_step_hyp_61992 (Nat.pos_of_ne_zero (NeZero.ne v₁))
  have hb : ∀ a : ℕ, a % (m0 * M) / m0 < M := fun a => core_arithmetic_lt_lem_2 hm0 (Nat.mod_lt a h_step_hyp_61992)
  have hc : ∀ a : ℕ, a % (m0 * M * v₁) / (m0 * M) < v₁ := fun a => core_arithmetic_lt_lem_2 h_step_hyp_61992 (Nat.mod_lt a h_mem_hyp_18)
  have ht : ∀ z : ZMod (m0 * M * v₁ * v'), z.val / (m0 * M * v₁) < v' := fun z =>
    core_arithmetic_lt_lem_2 h_mem_hyp_18 (ZMod.val_lt z)
  refine ⟨fun x y h => ?_, ?_⟩
  · funext j
    apply ZMod.val_injective
    have h1 : (((x j).val % (m0 * M) / m0 : ℕ) : ZMod M) = (((y j).val % (m0 * M) / m0 : ℕ) : ZMod M) :=
      congrFun (congrArg Prod.fst h) j
    have h2 : (((((x j).val : ℕ) : ZMod (m0 * M * v₁)).val / (m0 * M) : ℕ) : ZMod v₁) =
        (((((y j).val : ℕ) : ZMod (m0 * M * v₁)).val / (m0 * M) : ℕ) : ZMod v₁) :=
      congrFun (congrArg (fun p => p.2.1.1) h) j
    have h3 : (((x j).val : ℕ) : ZMod m0) = (((y j).val : ℕ) : ZMod m0) :=
      congrFun (congrArg (fun p => p.2.1.2) h) j
    have h4 : (((x j).val / (m0 * M * v₁) : ℕ) : ZMod v') = (((y j).val / (m0 * M * v₁) : ℕ) : ZMod v') :=
      congrFun (congrArg (fun p => p.2.2) h) j
    have e1 := core_arithmetic_eq_of_zmod_lem_238 h1
    have e2 := core_arithmetic_eq_of_zmod_lem_238 h2
    have matrix_linear_eq_lem_9940 := core_arithmetic_eq_of_zmod_lem_238 h3
    have matrix_linear_eq_lem_662 := core_arithmetic_eq_of_zmod_lem_238 h4
    rw [Nat.mod_eq_of_lt (hb _), Nat.mod_eq_of_lt (hb _)] at e1
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hc _), Nat.mod_eq_of_lt (hc _)] at e2
    rw [Nat.mod_eq_of_lt (ht _), Nat.mod_eq_of_lt (ht _)] at matrix_linear_eq_lem_662
    have core_arithmetic_eq_lem_3242 : m0 ∣ m0 * M := Nat.dvd_mul_right m0 M
    have has_deriv_eq_lem_62 : m0 * M ∣ m0 * M * v₁ := Nat.dvd_mul_right (m0 * M) v₁
    have matrix_linear_eq_lem_8308 : (x j).val % (m0 * M) = (y j).val % (m0 * M) := by
      refine zmod_eq_lem_138 (k := m0) ?_ e1
      rw [Nat.mod_mod_of_dvd _ core_arithmetic_eq_lem_3242, Nat.mod_mod_of_dvd _ core_arithmetic_eq_lem_3242]
      exact matrix_linear_eq_lem_9940
    have core_arithmetic_eq_lem_18972 : (x j).val % (m0 * M * v₁) = (y j).val % (m0 * M * v₁) := by
      refine zmod_eq_lem_138 (k := m0 * M) ?_ e2
      rw [Nat.mod_mod_of_dvd _ has_deriv_eq_lem_62, Nat.mod_mod_of_dvd _ has_deriv_eq_lem_62]
      exact matrix_linear_eq_lem_8308
    exact zmod_eq_lem_138 core_arithmetic_eq_lem_18972 matrix_linear_eq_lem_662
  · simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, mul_pow]
    ring

end CoreArithmeticDigitsNs2

section Laws
variable {D : Type} [Fintype D] [DecidableEq D] {m0 M v₁ v' sumDef_204 q : ℕ} [NeZero m0] [NeZero M] [NeZero v₁]
  [NeZero v'] [NeZero sumDef_204] [NeZero q]

theorem core_arithmetic_eq_lem_9128 (hA : sumDef_204 = m0 * M * v₁) (hq : q = sumDef_204 * v') :
    Setoid.ker (zmodDef_220 m0 M (v₁ * v') : convexMeasureDef_696 D q → _) =
      Setoid.ker (fun x : convexMeasureDef_696 D q => (zmodDef_24 m0 M v₁ sumDef_204 x, zmodDef_248 sumDef_204 v' x)) := by
  subst hA hq
  have hm0 : 0 < m0 := Nat.pos_of_ne_zero (NeZero.ne m0)
  have h_step_hyp_61992 : 0 < m0 * M := Nat.mul_pos hm0 (Nat.pos_of_ne_zero (NeZero.ne M))
  have h_mem_hyp_18 : 0 < m0 * M * v₁ := Nat.mul_pos h_step_hyp_61992 (Nat.pos_of_ne_zero (NeZero.ne v₁))
  have key : ∀ a b : ℕ, a < m0 * M * v₁ * v' → b < m0 * M * v₁ * v' →
      ((((a / (m0 * M) : ℕ) : ZMod (v₁ * v')) = ((b / (m0 * M) : ℕ) : ZMod (v₁ * v'))) ↔
      (((((a : ZMod (m0 * M * v₁)).val / (m0 * M) : ℕ) : ZMod v₁) =
          (((b : ZMod (m0 * M * v₁)).val / (m0 * M) : ℕ) : ZMod v₁)) ∧
        (((a / (m0 * M * v₁) : ℕ) : ZMod v') = ((b / (m0 * M * v₁) : ℕ) : ZMod v')))) := by
    intro a b ha hb
    have hu : ∀ c, c < m0 * M * v₁ * v' → c / (m0 * M) < v₁ * v' := fun c hc =>
      CoreArithmeticDigitsNs2.core_arithmetic_lt_lem_2 h_step_hyp_61992 (lt_of_lt_of_eq hc (by ring))
    have ht : ∀ c, c < m0 * M * v₁ * v' → c / (m0 * M) / v₁ < v' := fun c hc => by
      rw [Nat.div_div_eq_div_mul]
      exact CoreArithmeticDigitsNs2.core_arithmetic_lt_lem_2 h_mem_hyp_18 hc
    simp only [ZMod.natCast_eq_natCast_iff', ZMod.val_natCast]
    rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self, Nat.mod_mod, Nat.mod_mod,
      ← Nat.div_div_eq_div_mul a (m0 * M) v₁, ← Nat.div_div_eq_div_mul b (m0 * M) v₁,
      Nat.mod_eq_of_lt (hu a ha), Nat.mod_eq_of_lt (hu b hb), Nat.mod_eq_of_lt (ht a ha),
      Nat.mod_eq_of_lt (ht b hb)]
    exact ⟨fun h => by rw [h]; exact ⟨rfl, rfl⟩, fun h => CoreArithmeticDigitsNs2.zmod_eq_lem_138 h.1 h.2⟩
  have polynomial_rings_eq_lem_1228 : ∀ z : ZMod (m0 * M * v₁ * v'), z.val < m0 * M * v₁ * v' := fun z => ZMod.val_lt z
  refine Setoid.ext fun x y => ?_
  rw [Setoid.ker_def, Setoid.ker_def]
  constructor
  · intro h
    exact Prod.ext
      (Prod.ext (funext fun j => ((key _ _ (polynomial_rings_eq_lem_1228 (x j)) (polynomial_rings_eq_lem_1228 (y j))).1 (congrFun (congrArg Prod.fst h) j)).1)
        (funext fun j => congrFun (congrArg Prod.snd h) j))
      (funext fun j => ((key _ _ (polynomial_rings_eq_lem_1228 (x j)) (polynomial_rings_eq_lem_1228 (y j))).1 (congrFun (congrArg Prod.fst h) j)).2)
  · intro h
    exact Prod.ext (funext fun j => (key _ _ (polynomial_rings_eq_lem_1228 (x j)) (polynomial_rings_eq_lem_1228 (y j))).2
        ⟨congrFun (congrArg (fun p => p.1.1) h) j, congrFun (congrArg Prod.snd h) j⟩)
      (funext fun j => congrFun (congrArg (fun p => p.1.2) h) j)

theorem core_arithmetic_eq_lem_20604 (hA : sumDef_204 = m0 * M * v₁) (hq : q = sumDef_204 * v') {X : towerBound → convexMeasureDef_696 D q} (hX : MatrixLinearNs1134 X) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => IsZmodZmodLePred sumDef_204 (X ω)) (fun ω => zmodDef_248 sumDef_204 v' (X ω))) := by
  exact CoreArithmeticDigitsNs2.convex_measure_prop_of_bij_lem_12 hX (CoreArithmeticDigitsNs2.bij_eq_lem_44 D sumDef_204 v' hq)

theorem core_arithmetic_eq_lem_24992 (hA : sumDef_204 = m0 * M * v₁) (hq : q = sumDef_204 * v') {X : towerBound → convexMeasureDef_696 D q} (hX : MatrixLinearNs1134 X) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => zmodDef_256 m0 M (X ω)) (fun ω => zmodDef_220 m0 M (v₁ * v') (X ω))) := by
  exact CoreArithmeticDigitsNs2.convex_measure_prop_of_bij_lem_12 hX (CoreArithmeticDigitsNs2.bij_eq_lem_54 D m0 M (v₁ * v') (by rw [hq, hA]; ring))

theorem core_arithmetic_eq_lem_17726 (hA : sumDef_204 = m0 * M * v₁) (hq : q = sumDef_204 * v') {X : towerBound → convexMeasureDef_696 D q} (hX : MatrixLinearNs1134 X) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => zmodDef_256 m0 M (X ω)) (fun ω => zmodDef_24 m0 M v₁ sumDef_204 (X ω))) := by
  have h3 := CoreArithmeticDigitsNs2.convex_measure_prop_of_bij_lem_12 hX (CoreArithmeticDigitsNs2.bij_eq_lem_34 D m0 M v₁ v' hA hq)
  exact CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (CoreArithmeticDigitsNs2.convex_measure_prop_of_bij_lem_12 h3 (Equiv.prodAssoc _ _ _).symm.bijective)

theorem core_arithmetic_eq_lem_10206 (hA : sumDef_204 = m0 * M * v₁) (hq : q = sumDef_204 * v') {X : towerBound → convexMeasureDef_696 D q} (hX : MatrixLinearNs1134 X) :
    MatrixLinearNs1134 (fun ω => (zmodDef_256 m0 M (X ω), zmodDef_24 m0 M v₁ sumDef_204 (X ω), zmodDef_248 sumDef_204 v' (X ω))) := by
  exact CoreArithmeticDigitsNs2.convex_measure_prop_of_bij_lem_12 hX (CoreArithmeticDigitsNs2.bij_eq_lem_34 D m0 M v₁ v' hA hq)

variable {O : Type} [CommRing O]

theorem core_arithmetic_eq_lem_11230 (hA : sumDef_204 = m0 * M * v₁) (hq : q = sumDef_204 * v') (b : Module.Basis D ℤ O) (x : convexMeasureDef_696 D q) :
    core_arithmetic_iff_lem_206 b x = (m0 : O) * core_arithmetic_iff_lem_206 b (zmodDef_256 m0 M x) + suppSumDef_6 b m0 M (zmodDef_220 m0 M (v₁ * v') x) := by
  subst hA hq
  have hm0 : 0 < m0 := Nat.pos_of_ne_zero (NeZero.ne m0)
  have h_step_hyp_61992 : 0 < m0 * M := Nat.mul_pos hm0 (Nat.pos_of_ne_zero (NeZero.ne M))
  unfold core_arithmetic_iff_lem_206 suppSumDef_6
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : (x j).val = m0 * (zmodDef_256 m0 M x j).val +
      (((zmodDef_220 m0 M (v₁ * v') x).1 j).val * (m0 * M) + ((zmodDef_220 m0 M (v₁ * v') x).2 j).val) := by
    simp only [zmodDef_256, zmodDef_220, ZMod.val_natCast]
    rw [Nat.mod_eq_of_lt (CoreArithmeticDigitsNs2.core_arithmetic_lt_lem_2 hm0 (Nat.mod_lt _ h_step_hyp_61992)),
      Nat.mod_eq_of_lt (CoreArithmeticDigitsNs2.core_arithmetic_lt_lem_2 h_step_hyp_61992 (lt_of_lt_of_eq (ZMod.val_lt (x j)) (by ring)))]
    exact CoreArithmeticDigitsNs2.core_arithmetic_eq_lem_2498 m0 M _
  rw [e]
  simp only [zsmul_eq_mul]
  push_cast
  ring

theorem core_arithmetic_eq_lem_12360 (hA : sumDef_204 = m0 * M * v₁) (hq : q = sumDef_204 * v') (b : Module.Basis D ℤ O) (x : convexMeasureDef_696 D q) :
    core_arithmetic_iff_lem_206 b (IsZmodZmodLePred sumDef_204 x) = (m0 : O) * core_arithmetic_iff_lem_206 b (zmodDef_256 m0 M x) + bijSumZmodDef b m0 M v₁ (zmodDef_220 m0 M (v₁ * v') x) := by
  subst hA hq
  have hm0 : 0 < m0 := Nat.pos_of_ne_zero (NeZero.ne m0)
  have h_step_hyp_61992 : 0 < m0 * M := Nat.mul_pos hm0 (Nat.pos_of_ne_zero (NeZero.ne M))
  unfold core_arithmetic_iff_lem_206 bijSumZmodDef
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : (IsZmodZmodLePred (m0 * M * v₁) x j).val = m0 * (zmodDef_256 m0 M x j).val +
      (((zmodDef_220 m0 M (v₁ * v') x).1 j).val % v₁ * (m0 * M) + ((zmodDef_220 m0 M (v₁ * v') x).2 j).val) := by
    simp only [IsZmodZmodLePred, zmodDef_256, zmodDef_220, ZMod.val_natCast]
    rw [Nat.mod_eq_of_lt (CoreArithmeticDigitsNs2.core_arithmetic_lt_lem_2 hm0 (Nat.mod_lt _ h_step_hyp_61992)),
      Nat.mod_eq_of_lt (CoreArithmeticDigitsNs2.core_arithmetic_lt_lem_2 h_step_hyp_61992 (lt_of_lt_of_eq (ZMod.val_lt (x j)) (by ring)))]
    exact CoreArithmeticDigitsNs2.core_arithmetic_eq_lem_1900 m0 M v₁ _
  rw [e]
  simp only [zsmul_eq_mul]
  push_cast
  ring

theorem core_arithmetic_eq_lem_16224 (hA : sumDef_204 = m0 * M * v₁) (hq : q = sumDef_204 * v') (b : Module.Basis D ℤ O) (x : convexMeasureDef_696 D q) :
    core_arithmetic_iff_lem_206 b (IsZmodZmodLePred sumDef_204 x) = (m0 : O) * core_arithmetic_iff_lem_206 b (zmodDef_256 m0 M x) + suppSumDef_6 b m0 M (zmodDef_24 m0 M v₁ sumDef_204 x) := by
  subst hA hq
  have hm0 : 0 < m0 := Nat.pos_of_ne_zero (NeZero.ne m0)
  have h_step_hyp_61992 : 0 < m0 * M := Nat.mul_pos hm0 (Nat.pos_of_ne_zero (NeZero.ne M))
  have h_mem_hyp_18 : 0 < m0 * M * v₁ := Nat.mul_pos h_step_hyp_61992 (Nat.pos_of_ne_zero (NeZero.ne v₁))
  unfold core_arithmetic_iff_lem_206 suppSumDef_6
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : (IsZmodZmodLePred (m0 * M * v₁) x j).val = m0 * (zmodDef_256 m0 M x j).val +
      (((zmodDef_24 m0 M v₁ (m0 * M * v₁) x).1 j).val * (m0 * M) + ((zmodDef_24 m0 M v₁ (m0 * M * v₁) x).2 j).val) := by
    simp only [IsZmodZmodLePred, zmodDef_256, zmodDef_24, ZMod.val_natCast]
    rw [Nat.mod_eq_of_lt (CoreArithmeticDigitsNs2.core_arithmetic_lt_lem_2 hm0 (Nat.mod_lt _ h_step_hyp_61992)),
      Nat.mod_eq_of_lt (CoreArithmeticDigitsNs2.core_arithmetic_lt_lem_2 h_step_hyp_61992 (Nat.mod_lt _ h_mem_hyp_18))]
    have h := CoreArithmeticDigitsNs2.core_arithmetic_eq_lem_2498 m0 M ((x j).val % (m0 * M * v₁))
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right (m0 * M) v₁),
      Nat.mod_mod_of_dvd _ ((Nat.dvd_mul_right m0 M).mul_right v₁)] at h
    exact h
  rw [e]
  simp only [zsmul_eq_mul]
  push_cast
  ring

end Laws

section IsMvpolyPolyLogHeightExistsPred22
variable {D : Type} [Fintype D] [DecidableEq D] {ι : Type} [Fintype ι] [DecidableEq ι] {m0 v₁ q : ℕ}
  {M v' sumDef_204 : ι → ℕ} [NeZero m0] [∀ k, NeZero (M k)] [NeZero v₁] [∀ k, NeZero (v' k)] [∀ k, NeZero (sumDef_204 k)]
  [NeZero q]

theorem zmod_eq_lem_160 (hA : ∀ k, sumDef_204 k = m0 * M k * v₁) (hq : ∀ k, q = sumDef_204 k * v' k) {X : ι → towerBound → convexMeasureDef_696 D q}
    (hX : MatrixLinearNs1134 (fun ω k => X k ω)) :
    MatrixLinearNs1134 (fun ω (k : ι) => ((IsZmodZmodLePred (sumDef_204 k) (X k ω), zmodDef_248 (sumDef_204 k) (v' k) (X k ω)) :
      convexMeasureDef_696 D (sumDef_204 k) × (D → ZMod (v' k)))) := by
  exact CoreArithmeticDigitsNs2.convex_measure_prop_of_bij_lem_12 hX
    (Equiv.piCongrRight fun k => Equiv.ofBijective _ (CoreArithmeticDigitsNs2.bij_eq_lem_44 D (sumDef_204 k) (v' k) (hq k))).bijective

theorem zmod_eq_lem_1174 (hA : ∀ k, sumDef_204 k = m0 * M k * v₁) (hq : ∀ k, q = sumDef_204 k * v' k) {X : ι → towerBound → convexMeasureDef_696 D q}
    (hX : MatrixLinearNs1134 (fun ω k => X k ω)) :
    MatrixLinearNs1134 (fun ω (k : ι) => ((zmodDef_256 m0 (M k) (X k ω), zmodDef_220 m0 (M k) (v₁ * v' k) (X k ω)) :
      convexMeasureDef_696 D (M k) × ((D → ZMod (v₁ * v' k)) × convexMeasureDef_696 D m0))) := by
  exact CoreArithmeticDigitsNs2.convex_measure_prop_of_bij_lem_12 hX
    (Equiv.piCongrRight fun k => Equiv.ofBijective _ (CoreArithmeticDigitsNs2.bij_eq_lem_54 D m0 (M k) (v₁ * v' k) (by rw [hq k, hA k]; ring))).bijective

end IsMvpolyPolyLogHeightExistsPred22

end AnalyticZeroFree.Field
