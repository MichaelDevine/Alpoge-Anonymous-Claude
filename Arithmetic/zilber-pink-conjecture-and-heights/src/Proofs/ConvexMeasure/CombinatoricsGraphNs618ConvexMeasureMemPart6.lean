module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEq
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart10
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureShapes
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618FamilyAbsLe1040
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart50
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Mono
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem convex_measure_mem_lem_426 (n : ℕ) : ConvexMeasureNs1910 n 0 :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

private theorem prime_zmod_le_lem_10 {A B : towerBound → Prop} (h : ∀ o, A o → B o) : card_abs_prod_le_lem A ≤ card_abs_prod_le_lem B :=
  measureReal_mono fun o ho => h o ho

theorem artin_galois_eq_of_inj_lem_6 {τ : Type} [Fintype τ] [DecidableEq τ] {m : ℕ} [NeZero m] {i : τ → σ}
    (hi : Function.Injective i) {E : σ → towerBound → ZMod m} (hE : MatrixLinearNs1134 fun o α => E α o) :
    MatrixLinearNs1134 fun o β => E (i β) o := by
  let f : (σ → ZMod m) →+ (τ → ZMod m) :=
    { toFun := fun x β => x (i β), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun y =>
    ⟨Function.extend i y 0, funext fun β => hi.extend_apply y 0 β⟩
  exact hE.comp (convex_measure_prop_of_surj_lem_8 f hf)

theorem core_arithmetic_prop_lem_1104 {m : ℕ} [NeZero m] {E : σ → towerBound → ZMod m} (hE : MatrixLinearNs1134 fun o α => E α o) (α : σ) :
    MatrixLinearNs1134 (E α) :=
  (convex_measure_iff_lem_316.mp hE).1 α

theorem zmod_eq_lem_752 {P : Nat.Primes} {j n : ℕ} (hjn : j ≤ n) (x : ZMod ((P : ℕ) ^ n)) :
    zmodZmodDef (P : ℕ) j x = ZMod.castHom (pow_dvd_pow (P : ℕ) hjn) (ZMod ((P : ℕ) ^ j)) x := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]; rfl

theorem zmod_eq_of_prime_lem_82 {P : Nat.Primes} {j n : ℕ} (hjn : j ≤ n) (z : ℤ) :
    zmodZmodDef (P : ℕ) j ((z : ZMod ((P : ℕ) ^ n))) = (z : ZMod ((P : ℕ) ^ j)) := by
  rw [zmod_eq_lem_752 hjn, map_intCast]

theorem convex_measure_le_lem_882 {P : Nat.Primes} {j n : ℕ} (hjn : j ≤ n) {E : σ → towerBound → ZMod ((P : ℕ) ^ n)}
    (hE : MatrixLinearNs1134 fun o α => E α o) : MatrixLinearNs1134 fun o α => zmodZmodDef (P : ℕ) j (E α o) := by
  let g := ZMod.castHom (pow_dvd_pow (P : ℕ) hjn) (ZMod ((P : ℕ) ^ j))
  let f : (σ → ZMod ((P : ℕ) ^ n)) →+ (σ → ZMod ((P : ℕ) ^ j)) :=
    { toFun := fun x α => g (x α), map_zero' := by ext; simp, map_add' := fun _ _ => by ext; simp }
  have hf : Function.Surjective f := fun y =>
    ⟨fun α => (ZMod.ringHom_surjective g (y α)).choose,
      funext fun α => (ZMod.ringHom_surjective g (y α)).choose_spec⟩
  have := hE.comp (convex_measure_prop_of_surj_lem_8 f hf)
  have e : (fun o α => zmodZmodDef (P : ℕ) j (E α o)) = f ∘ fun o α => E α o := by
    funext o α; exact zmod_eq_lem_752 hjn _
  rw [e]; exact this

theorem CombinatoricsGraphNs150.zmodZmodDef {P : Nat.Primes} {j n : ℕ} (hjn : j ≤ n) {t : ℝ} {E : σ → towerBound → ZMod ((P : ℕ) ^ n)}
    {V : σ → towerBound → ℤ} (h : CombinatoricsGraphNs150 t E V) : CombinatoricsGraphNs150 t (fun α o => zmodZmodDef (P : ℕ) j (E α o)) V := by
  refine ⟨convex_measure_le_lem_882 hjn h.1, fun α => le_trans ?_ (h.2 α)⟩
  refine prime_zmod_le_lem_10 fun o hA hB => hA ?_
  simp only [matrixLinearDef_666] at hB ⊢
  rw [hB]; exact zmod_eq_of_prime_lem_82 hjn _

theorem CombinatoricsGraphNs232.convex_measure_eq_of_prime_zmod_lem_34 (w : CombinatoricsGraphNs232) (P : Nat.Primes) {j n : ℕ} (hjn : j ≤ n) {a : σ → ℕ → ℝ → ℝ≥0}
    (ha : ∀ α, ConvexMeasureNs1910 j (a α)) {E : σ → towerBound → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 fun o α => E α o) :
    w.ideal_mem_of_mvpoly_poly_lem P n a E = w.ideal_mem_of_mvpoly_poly_lem P j a (fun α o => zmodZmodDef (P : ℕ) j (E α o)) := by
  unfold CombinatoricsGraphNs232.ideal_mem_of_mvpoly_poly_lem
  congr 1
  funext α
  unfold CombinatoricsGraphNs232.cone_2
  split_ifs with h
  · exact congrArg _ (Cone.convex_measure_eq_lem_5850 (w.sys P h) (ha α) hjn (core_arithmetic_prop_lem_1104 hE α)).2
  · rfl

end AnalyticZeroFree
