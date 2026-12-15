module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisMemPart9
public import Proofs.ConvexMeasure.FieldZmod366

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ConvexMeasureNs2178
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332 AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs2280

variable {D : Type} [Fintype D] [DecidableEq D]

private theorem convex_measure_lt_lem_212 {s M : ℕ} [NeZero M] (hs : s ∣ M) : 0 < s :=
  Nat.pos_of_ne_zero fun h => NeZero.ne M (Nat.eq_zero_of_zero_dvd (h ▸ hs))

private theorem convex_measure_eq_lem_2796 {s N N₁ : ℕ} [NeZero N₁] [NeZero (N₁ / s)] (hs₁ : s ∣ N₁) (x : convexMeasureDef_696 D N)
    (r : convexMeasureDef_696 D (N₁ / s)) (j : D) : (zmodDef_366 s x r j).val = (x j).val % s + s * (r j).val := by
  have hs0 : 0 < s := convex_measure_lt_lem_212 hs₁
  have hr : (r j).val + 1 ≤ N₁ / s := (r j).val_lt
  have h1 : s * (r j).val + s ≤ N₁ := by
    calc s * (r j).val + s = s * ((r j).val + 1) := by ring
      _ ≤ s * (N₁ / s) := Nat.mul_le_mul_left _ hr
      _ = N₁ := Nat.mul_div_cancel' hs₁
  have h2 := Nat.mod_lt (x j).val hs0
  exact ZMod.val_natCast_of_lt (by omega)

private theorem convex_measure_eq_of_bij_lem_2 {s N N₁ : ℕ} [NeZero N] [NeZero N₁] [NeZero (N / s)]
    [NeZero (N₁ / s)] (hs : s ∣ N) (hs₁ : s ∣ N₁) :
    Function.Bijective fun p : convexMeasureDef_696 D N × convexMeasureDef_696 D (N₁ / s) => (zmodDef_366 s p.1 p.2, IsZmodLtPred10 s p.1 p.2) := by
  have hs0 : 0 < s := convex_measure_lt_lem_212 hs
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
  · rintro ⟨x, r⟩ ⟨x', r'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have em : ∀ j, (x j).val % s = (x' j).val % s := by
      intro j
      have e1 := congrArg (fun y => (y j).val % s) h1
      simpa only [convex_measure_eq_lem_2796 hs₁, Nat.add_mul_mod_self_left, Nat.mod_mod] using e1
    have hr : ∀ j, r j = r' j := by
      intro j
      have e1 := congrArg (fun y => (y j).val) h1
      simp only [convex_measure_eq_lem_2796 hs₁, em j] at e1
      exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left hs0 (Nat.add_left_cancel e1))
    have h_eq_hyp_2206 : r = r' := funext hr
    subst h_eq_hyp_2206
    have hx : ∀ j, x j = x' j := by
      intro j
      have e2 := congrFun h2 j
      simp only [IsZmodLtPred10, sub_left_inj] at e2
      have hb : ∀ y : convexMeasureDef_696 D N, (y j).val / s < N / s := fun y =>
        (Nat.div_lt_iff_lt_mul hs0).2 (by rw [Nat.div_mul_cancel hs]; exact (y j).val_lt)
      have core_arithmetic_exists_lem_920 := congrArg ZMod.val e2
      rw [ZMod.val_natCast_of_lt (hb x), ZMod.val_natCast_of_lt (hb x')] at core_arithmetic_exists_lem_920
      apply ZMod.val_injective
      rw [← Nat.mod_add_div (x j).val s, ← Nat.mod_add_div (x' j).val s, em j, core_arithmetic_exists_lem_920]
    exact Prod.ext (funext hx) rfl
  · have key : N * (N₁ / s) = N₁ * (N / s) := by
      rw [← Nat.mul_div_assoc _ hs₁, ← Nat.mul_div_assoc _ hs, mul_comm]
    simp only [convexMeasureDef_696, Fintype.card_prod, Fintype.card_fun, ZMod.card]
    rw [← mul_pow, ← mul_pow, key]

private theorem convex_measure_eq_of_bij_lem_16 {ι : Type} [Fintype ι] [DecidableEq ι] (s : ℕ) (N N₁ : ι → ℕ)
    [∀ i, NeZero (N i)] [∀ i, NeZero (N₁ i)] [∀ i, NeZero (N i / s)] [∀ i, NeZero (N₁ i / s)]
    (hs : ∀ i, s ∣ N i ∧ s ∣ N₁ i) :
    Function.Bijective fun p : (∀ i, convexMeasureDef_696 D (N i)) × (∀ i, convexMeasureDef_696 D (N₁ i / s)) =>
      ((fun i => (zmodDef_366 s (p.1 i) (p.2 i) : convexMeasureDef_696 D (N₁ i))),
        (fun i => (IsZmodLtPred10 s (p.1 i) (p.2 i) : convexMeasureDef_696 D (N i / s)))) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
  · rintro ⟨t, r⟩ ⟨t', r'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hi : ∀ i, (t i, r i) = (t' i, r' i) := fun i =>
      (convex_measure_eq_of_bij_lem_2 (D := D) (hs i).1 (hs i).2).1
        (Prod.ext (congrFun h1 i) (congrFun h2 i))
    exact Prod.ext (funext fun i => (Prod.mk.inj (hi i)).1) (funext fun i => (Prod.mk.inj (hi i)).2)
  · have hc : ∀ i, Fintype.card (convexMeasureDef_696 D (N i)) * Fintype.card (convexMeasureDef_696 D (N₁ i / s)) =
        Fintype.card (convexMeasureDef_696 D (N₁ i)) * Fintype.card (convexMeasureDef_696 D (N i / s)) := fun i => by
      rw [← Fintype.card_prod, ← Fintype.card_prod]
      exact Fintype.card_of_bijective (convex_measure_eq_of_bij_lem_2 (D := D) (hs i).1 (hs i).2)
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_pi, Fintype.card_pi, Fintype.card_pi,
      Fintype.card_pi, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => hc i

theorem convex_measure_eq_lem_7082 {ι : Type} [Fintype ι] [DecidableEq ι] (s : ℕ) (N N₁ : ι → ℕ) [∀ i, NeZero (N i)]
    [∀ i, NeZero (N₁ i)] [∀ i, NeZero (N i / s)] [∀ i, NeZero (N₁ i / s)] (hs : ∀ i, s ∣ N i ∧ s ∣ N₁ i)
    {T : ∀ i, towerBound → convexMeasureDef_696 D (N i)} {R : ∀ i, towerBound → convexMeasureDef_696 D (N₁ i / s)}
    (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o i => T i o) (fun o i => R i o))) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o i => (zmodDef_366 s (T i o) (R i o) : convexMeasureDef_696 D (N₁ i)))
      (fun o i => (IsZmodLtPred10 s (T i o) (R i o) : convexMeasureDef_696 D (N i / s)))) := by
  exact CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h (Equiv.ofBijective _ (convex_measure_eq_of_bij_lem_16 (D := D) s N N₁ hs))

theorem convex_measure_eq_lem_4122 {ι : Type} [Fintype ι] [DecidableEq ι] (s : ℕ) (N N₁ : ι → ℕ) [∀ i, NeZero (N i)]
    [∀ i, NeZero (N₁ i)] [∀ i, NeZero (N i / s)] [∀ i, NeZero (N₁ i / s)] (hs : ∀ i, s ∣ N i ∧ s ∣ N₁ i)
    {T : ∀ i, towerBound → convexMeasureDef_696 D (N i)} {R : ∀ i, towerBound → convexMeasureDef_696 D (N₁ i / s)} {Θ : Type} [Fintype Θ] (V : towerBound → Θ)
    (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 V (mvpoly_poly_eq_lem_28 (fun o i => T i o) (fun o i => R i o)))) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 V (mvpoly_poly_eq_lem_28 (fun o i => (zmodDef_366 s (T i o) (R i o) : convexMeasureDef_696 D (N₁ i)))
      (fun o i => (IsZmodLtPred10 s (T i o) (R i o) : convexMeasureDef_696 D (N i / s))))) := by
  exact CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h
    (Equiv.prodCongr (Equiv.refl Θ) (Equiv.ofBijective _ (convex_measure_eq_of_bij_lem_16 (D := D) s N N₁ hs)))

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ConvexMeasureNs2178
