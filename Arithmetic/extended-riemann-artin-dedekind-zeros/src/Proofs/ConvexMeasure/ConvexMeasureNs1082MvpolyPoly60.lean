module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGalois328
public import Proofs.CoreArithmetic.FieldRingArtinGaloisEq
public import Proofs.ConvexMeasure.FieldAbs132

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ConvexMeasureNs1082
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field

def mvpolyPolyDef_60 {ι D : Type} (q : ι → ℕ) (a b : ℕ) :
    ((∀ i : ι, convexMeasureDef_696 D (q i)) × ((ι → convexMeasureDef_696 D a) × (ι → convexMeasureDef_696 D b))) ≃
      ((∀ i : ι, convexMeasureDef_696 D (q i)) × ((ι → convexMeasureDef_696 D a) × (ι → convexMeasureDef_696 D b))) where
  toFun z := (fun i => z.1 i - fun j => (((z.2.1 i j).val : ℕ) : ZMod (q i)), z.2)
  invFun z := (fun i => z.1 i + fun j => (((z.2.1 i j).val : ℕ) : ZMod (q i)), z.2)
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp

theorem core_arithmetic_eq_lem_11714 {ι D : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D] {q : ι → ℕ}
    [∀ i, NeZero (q i)] {a b : ℕ} [NeZero a] [NeZero b] (X : ∀ i, towerBound → convexMeasureDef_696 D (q i)) (Dg : ∀ i, towerBound → convexMeasureDef_696 D a)
    (H : ∀ i, towerBound → convexMeasureDef_696 D b)
    (h : MatrixLinearNs1134 (fun ω => ((fun i : ι => X i ω), (fun i : ι => Dg i ω), (fun i : ι => H i ω)))) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω (i : ι) => X i ω - fun j => (((Dg i ω j).val : ℕ) : ZMod (q i)))
      (mvpoly_poly_eq_lem_28 (fun ω (i : ι) => Dg i ω) (fun ω (i : ι) => H i ω))) :=
  CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h (mvpolyPolyDef_60 q a b)

def zmodZmodDef_58 (a b N : ℕ) (z : ZMod a × ZMod b) : ZMod N := (((z.1.val + a * z.2.val : ℕ)) : ZMod N)

theorem bij_lt_lem_4 {a b N : ℕ} [NeZero a] [NeZero b] (hN : N = a * b) : Function.Bijective (zmodZmodDef_58 a b N) := by
  subst hN
  have ha : 0 < a := Nat.pos_of_ne_zero (NeZero.ne a)
  have hb : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have hlt : ∀ z : ZMod a × ZMod b, z.1.val + a * z.2.val < a * b := by
    intro z
    have h1 := ZMod.val_lt z.1
    have h2 := ZMod.val_lt z.2
    calc z.1.val + a * z.2.val < a + a * z.2.val := by omega
      _ = a * (z.2.val + 1) := by ring
      _ ≤ a * b := Nat.mul_le_mul_left _ (by omega)
  have : NeZero (a * b) := ⟨(Nat.mul_pos ha hb).ne'⟩
  have hinj : Function.Injective (zmodZmodDef_58 a b (a * b)) := by
    intro z z' h
    have h' : z.1.val + a * z.2.val = z'.1.val + a * z'.2.val := by
      have := congrArg ZMod.val h
      simp only [zmodZmodDef_58, ZMod.val_natCast] at this
      rwa [Nat.mod_eq_of_lt (hlt z), Nat.mod_eq_of_lt (hlt z')] at this
    have hm := congrArg (· % a) h'
    have hd := congrArg (· / a) h'
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] at hm
    simp only [Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt (ZMod.val_lt _), zero_add] at hd
    exact Prod.ext (ZMod.val_injective _ hm) (ZMod.val_injective _ hd)
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, ?_⟩
  simp [ZMod.card]

def IsBijZmodEqPred {a b N : ℕ} [NeZero a] [NeZero b] (hN : N = a * b) : ZMod a × ZMod b ≃ ZMod N :=
  Equiv.ofBijective _ (bij_lt_lem_4 hN)

def IsConvexMeasurePropPred36 {ι D : Type} (q : ι → ℕ) {a b N : ℕ} [NeZero a] [NeZero b] (hN : N = a * b) :
    ((∀ i : ι, convexMeasureDef_696 D (q i)) × ((ι → convexMeasureDef_696 D a) × (ι → convexMeasureDef_696 D b))) ≃
      ((ι → convexMeasureDef_696 D N) × (∀ i : ι, convexMeasureDef_696 D (q i))) where
  toFun z := (fun i j => IsBijZmodEqPred hN (z.2.1 i j, z.2.2 i j), z.1)
  invFun y := (y.2, (fun i j => ((IsBijZmodEqPred hN).symm (y.1 i j)).1, fun i j => ((IsBijZmodEqPred hN).symm (y.1 i j)).2))
  left_inv z := by ext <;> simp
  right_inv y := by ext <;> simp

def IsConvexMeasurePropPred {ι D : Type} (q : ι → ℕ) (N : ℕ) :
    ((ι → convexMeasureDef_696 D N) × (∀ i : ι, convexMeasureDef_696 D (q i))) ≃ ((∀ i : ι, convexMeasureDef_696 D (q i)) × (ι → convexMeasureDef_696 D N)) where
  toFun y := (y.2, fun i j => y.1 i j + (((y.2 i j).val : ℕ) : ZMod N))
  invFun z := (fun i j => z.2 i j - (((z.1 i j).val : ℕ) : ZMod N), z.1)
  left_inv y := by ext <;> simp
  right_inv z := by ext <;> simp

theorem convex_measure_eq_lem_624 {O D : Type} [CommRing O] [Fintype D] (b : Module.Basis D ℤ O) {q : ℕ} [NeZero q]
    (x : convexMeasureDef_696 D q) (j : D) : zmodDef_370 b q (core_arithmetic_iff_lem_206 b x) j = x j := by
  rw [AnalyticZeroFree.Field.zmod_eq_lem_198 b x]

theorem zmod_le_lem_8 {O D : Type} [CommRing O] [Fintype D] (b : Module.Basis D ℤ O) {n : ℕ} [NeZero n]
    (x : convexMeasureDef_696 D n) : coreArithmeticDef_548 b (core_arithmetic_iff_lem_206 b x) ≤ n := by
  unfold coreArithmeticDef_548
  refine Finset.sup_le fun j _ => ?_
  rw [AnalyticZeroFree.Field.artin_galois_eq_lem_6138, Int.natAbs_natCast]
  exact (ZMod.val_lt (x j)).le

theorem card_zmod_ne_lem {O D : Type} [CommRing O] [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ O)
    {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)] {N : σ → ℕ} [∀ α, NeZero (N α)]
    {Y : towerBound → (α : σ) → convexMeasureDef_696 D (N α)} {X' : towerBound → (α : σ) → convexMeasureDef_696 D (q α)} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Y X')) (α : σ) :
    card_abs_prod_le_lem (fun o => core_arithmetic_iff_lem_206 b (fun j => Y o α j + (((X' o α j).val : ℕ) : ZMod (N α))) ≠ core_arithmetic_iff_lem_206 b (Y o α) + core_arithmetic_iff_lem_206 b (X' o α)) ≤
      Fintype.card D * q α / N α := by
  obtain ⟨h_mem_hyp_2608, -, h_step_hyp_41430⟩ := convex_measure_iff_lem_102.1 h
  have h_step_hyp_52078 : MatrixLinearNs1134 fun o => Y o α := ((convex_measure_iff_lem_316 (E := fun α o => Y o α)).1 h_mem_hyp_2608).1 α
  have h_step_hyp_26658 : PlacedTensorLiouville.MatrixLinearNs370.Indep (fun o => Y o α) (fun o => core_arithmetic_iff_lem_206 b (X' o α)) :=
    h_step_hyp_41430.mono (fun o o' e => congrFun e α) fun o o' e => by rw [e]
  have hw := AnalyticZeroFree.Field.card_ne_lem_10 b h_step_hyp_52078 h_step_hyp_26658 (B := q α) fun o => zmod_le_lem_8 b (X' o α)
  have e : ∀ o, coreArithmeticDef_818 b (Y o α) (core_arithmetic_iff_lem_206 b (X' o α)) = fun j => Y o α j + (((X' o α j).val : ℕ) : ZMod (N α)) := by
    intro o
    funext j
    simp [coreArithmeticDef_818, zmodDef_370, AnalyticZeroFree.Field.artin_galois_eq_lem_6138]
  simp only [e] at hw
  exact_mod_cast hw

theorem artin_galois_le_lem_270 {A B : towerBound → Prop} (h : ∀ o, A o → B o) : card_abs_prod_le_lem A ≤ card_abs_prod_le_lem B :=
  measureReal_mono (fun o ho => h o ho)

theorem abs_le_lem_1824 {A B : towerBound → Prop} {a c : ℝ} (ha : card_abs_prod_le_lem A ≤ a) (hc : card_abs_prod_le_lem B ≤ c) :
    card_abs_prod_le_lem (fun o => A o ∨ B o) ≤ a + c := by
  have h : card_abs_prod_le_lem (fun o => A o ∨ B o) ≤ card_abs_prod_le_lem A + card_abs_prod_le_lem B := by
    simp only [card_abs_prod_le_lem, Set.setOf_or]
    exact measureReal_union_le _ _
  linarith

theorem zmod_eq_lem_328 {m N : ℕ} [NeZero N] (hm : m ∣ N) (n : ℕ) :
    ((((n : ZMod N).val : ℕ) : ℤ) : ZMod m) = (n : ZMod m) := by
  rw [Int.cast_natCast, ZMod.val_natCast, ZMod.natCast_eq_natCast_iff']
  exact Nat.mod_mod_of_dvd n hm

end ArtinDedekindLSeries.SchemesCurvesNs564.ConvexMeasureNs1082

end
