module

public import Proofs.ConvexMeasure.ConvexMeasureNs506CombinatoricsGraphNsPart5

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs506
open CoreArithmeticNs3666

section Defs
variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} {q P : ℕ} [NeZero q] [NeZero P] (l ρ : ℝ≥0)
  (yo : (towerBound → ZMod q) → W.M.F)

def sumDef_606 (X : towerBound → ZMod q) (E : towerBound → ZMod P) : W.M.F := ρ • yo (mvpolyPolyDef_12 X fun ω => -core_arithmetic_iff_lem_206 E ω) ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W X
open Classical in
def IsZmodZmodExistsPred8 (E : towerBound → ZMod P) : W.M.F :=
  if h : ∃ X : towerBound → ZMod q, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X E) then absDef_484 E (sumDef_606 l ρ yo h.choose E) else 0

private theorem convex_measure_eq_of_zmod_lem_214 {Δ : Type} {X : towerBound → ZMod q} {A : towerBound → Δ} (hX : MatrixLinearNs1134 X) (hi : Indep X A)
    (f : Δ → ℤ) : MatrixLinearNs1134 (mvpolyPolyDef_12 X fun ω => f (A ω)) ∧ Indep (mvpolyPolyDef_12 X fun ω => f (A ω)) A :=
  hi.wittSubspaceDef_454 hX fun c => Equiv.addRight (f c : ZMod q)

private theorem zmod_eq_lem_914 {m : ℕ} (E : towerBound → ZMod m) : IsConvexMeasureEqPred184 (fun ω => -core_arithmetic_iff_lem_206 E ω) E :=
  fun ω ω' e => by simp only [core_arithmetic_iff_lem_206]; rw [e]

omit [NeZero q] in
private theorem convex_measure_eq_lem_260 {Δ : Type} {X : towerBound → ZMod q} {Z : towerBound → Δ} {V : towerBound → ℤ} (hV : IsConvexMeasureEqPred184 V Z) :
    IsConvexMeasureEqPred184 (mvpolyPolyDef_12 X V) (mvpoly_poly_eq_lem_28 X Z) := fun ω ω' e => by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
  simp only [mvpolyPolyDef_12, h₁, hV ω ω' h₂]

private theorem convex_measure_eq_lem_222 {Δ Θ : Type} [AddCommGroup Θ] (Z : towerBound → Δ) (G : towerBound → Θ) (c : Δ → Θ) :
    IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 Z fun ω => G ω + c (Z ω)) (mvpoly_poly_eq_lem_28 Z G) ∧
      IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 Z G) (mvpoly_poly_eq_lem_28 Z fun ω => G ω + c (Z ω)) := by
  refine ⟨fun ω ω' e => ?_, fun ω ω' e => ?_⟩ <;> obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
  · simp only [mvpoly_poly_eq_lem_28, h₁, h₂]
  · simp only [h₁, add_left_inj] at h₂
    simp only [mvpoly_poly_eq_lem_28, h₁, h₂]

private theorem MvpolyPolyStruct26 {X : towerBound → ZMod q} {E E' S : towerBound → ZMod P} (hX : MatrixLinearNs1134 X)
    (hi : Indep X (mvpoly_poly_eq_lem_28 E E'))
    (hS : MatrixLinearNs1134 S ∧ Indep S E') (hf : IsConvexMeasureEqPred184 S (mvpoly_poly_eq_lem_28 E E')) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X S) ∧ Indep E' (mvpoly_poly_eq_lem_28 X S) :=
  ⟨convex_measure_iff_lem_102.2 ⟨hX, hS.1, hi.mono (core_arithmetic_eq_lem_17244 X) hf⟩,
    (Indep.convex_measure_eq_lem_18 (hi.mono (core_arithmetic_eq_lem_17244 X) (core_arithmetic_eq_lem_21136 (inj_eq_lem_156 E E') hf)) hS.2.symm).2⟩

variable {yo} (hy : Eqv yo) {X : towerBound → ZMod q} {E : towerBound → ZMod P}
theorem convex_measure_eq_lem_1114 (hu : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X E)) : MatrixLinearNs1134 (mvpolyPolyDef_12 X fun ω => -core_arithmetic_iff_lem_206 E ω) :=
  (convex_measure_eq_of_zmod_lem_214 (CombinatoricsGraphNs104.convex_measure_eq_lem_6298 hu) (convex_measure_iff_lem_102.1 hu).2.2 fun c => -(c.val : ℤ)).1

include hy
private theorem convex_measure_ne_of_supp_lem (hu : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X E)) :
    ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 X E) (ρ • yo (mvpolyPolyDef_12 X fun ω => -core_arithmetic_iff_lem_206 E ω)) ∧ ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 X E) (l • IsMvpolyPolyIdealEqZeroPred12 W X) :=
  ⟨convex_measure_prop_lem_1136 hy (convex_measure_eq_lem_1114 hu) (convex_measure_eq_lem_260 (zmod_eq_lem_914 E)) ρ,
    convex_measure_eq_lem_7566 ((convex_measure_eq_lem_6708 (CombinatoricsGraphNs104.convex_measure_eq_lem_6298 hu).1).mono (convex_measure_eq_lem_7102 X E)) l⟩

theorem convex_measure_eq_lem_4912 (hu : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X E)) (g : convexMeasureDef_312) :
    g • sumDef_606 l ρ yo X E = sumDef_606 l ρ yo (convex_measure_eq_lem_1760 g X) (convex_measure_eq_lem_1760 g E) := by
  rw [sumDef_606, sumDef_606, convex_measure_eq_lem_3814, smul_comm g ρ, hy g _ (convex_measure_eq_lem_1114 hu), smul_comm g l,
    convex_measure_eq_lem_5350 g (CombinatoricsGraphNs104.convex_measure_eq_lem_6298 hu).1]
  rfl

theorem convex_measure_eq_lem_4518 (hu : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X E)) : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 X E) (sumDef_606 l ρ yo X E) :=
  convex_measure_eq_lem_178 (convex_measure_ne_of_supp_lem l ρ hy hu).1 (convex_measure_ne_of_supp_lem l ρ hy hu).2

theorem zmod_exists_lem_28 (hu : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X E)) : IsZmodZmodExistsPred8 l ρ yo E = absDef_484 E (sumDef_606 l ρ yo X E) := by
  have ex : ∃ X' : towerBound → ZMod q, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X' E) := ⟨X, hu⟩
  rw [IsZmodZmodExistsPred8, dite_eq_left ex]
  obtain ⟨g, hg⟩ := conj' hu.1 ex.choose_spec.1 fun c => (hu.2 c).trans (ex.choose_spec.2 c).symm
  have hE : convex_measure_eq_lem_1760 g E = E := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  calc absDef_484 E (sumDef_606 l ρ yo ex.choose E) = absDef_484 E (g • sumDef_606 l ρ yo X E) := by
        rw [convex_measure_eq_lem_4912 l ρ hy hu g, hE,
          show convex_measure_eq_lem_1760 g X = ex.choose from funext fun ω => congrArg Prod.fst (congrFun hg ω)]
    _ = g • absDef_484 E (sumDef_606 l ρ yo X E) := by rw [convex_measure_eq_lem_4778, hE]
    _ = absDef_484 E (sumDef_606 l ρ yo X E) := convex_measure_le_lem_1530 E _ g hE

theorem zmod_eq_lem_716 : Eqv (IsZmodZmodExistsPred8 l ρ yo : (towerBound → ZMod P) → W.M.F) := fun g E hE => by
  obtain ⟨X, hX, hi⟩ := sum_eq_zero_of_submodule_card_lem (ZMod q) hE.1
  have hu : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X E) := convex_measure_iff_lem_102.2 ⟨hX, hE, hi⟩
  rw [zmod_exists_lem_28 l ρ hy hu, convex_measure_eq_lem_4778, convex_measure_eq_lem_4912 l ρ hy hu g]
  exact (zmod_exists_lem_28 l ρ hy (X := convex_measure_eq_lem_1760 g X) (E := convex_measure_eq_lem_1760 g E) (hu.convex_measure_eq_lem_1760 g)).symm

theorem convex_measure_eq_lem_7186 [W.IsDense] {Γ : Type} {Z : towerBound → Γ} (hu : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X E))
    (hi : Indep Z (mvpoly_poly_eq_lem_28 X E)) {a : W.M.F}
    (hN : ConvexMeasureConeNs14 a) (ha : ConvexMeasureConeNs2 Z a) : a ⊞₂ IsZmodZmodExistsPred8 l ρ yo E = absDef_484 (mvpoly_poly_eq_lem_28 Z E) (a ⊞₂ sumDef_606 l ρ yo X E) := by
  rw [zmod_exists_lem_28 l ρ hy hu, convex_measure_eq_lem_5218 hi (inj_eq_lem_156 X E) hN ha (convex_measure_eq_lem_4518 l ρ hy hu)]

end Defs

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {n : ℕ} {lam η : ℝ}
  {T : TowerConstants W n lam η}
  {j : ℕ} (hj : j < n) {q : ℕ} [NeZero q] {δ m : ℝ} {yo : (towerBound → ZMod q) → W.M.F} (hy : Eqv yo)
  (hP : ConvexMeasureNs742 T j δ m yo) (hm : 2 * (p : ℝ) ^ (n + 1) ≤ m) (l ρ : ℝ≥0)

omit [Fact p.Prime] in
private theorem abs_zmod_le_lem_2 (E : towerBound → ZMod (p ^ n)) (ω : towerBound) :
    (0 : ℝ) ≤ core_arithmetic_iff_lem_206 E ω ∧ (core_arithmetic_iff_lem_206 E ω : ℝ) < (p : ℝ) ^ n := by
  have := ZMod.val_lt (E ω)
  simp only [core_arithmetic_iff_lem_206, Int.cast_natCast]
  exact ⟨by positivity, by exact_mod_cast this⟩

omit [NeZero p] in
private theorem artin_galois_le_of_nat_deg_lem : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) :=
  pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) (by omega)

omit [Fact p.Prime] [NeZero p] in
private theorem convex_measure_eq_of_zmod_lem_500 (E E' : towerBound → ZMod (p ^ n)) (s : ℤ) : IsConvexMeasureEqPred184 (mvpolyPolyDef_42 E E' s) (mvpoly_poly_eq_lem_28 E E') :=
    fun ω ω' e => by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
  simp only [mvpolyPolyDef_42, h₁, h₂]

omit [Fact p.Prime] in
private theorem convex_measure_prop_of_zmod_lem_40 (s : ℤ) {E E' : towerBound → ZMod (p ^ n)} (hu : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) {X : towerBound → ZMod q}
    (hX : MatrixLinearNs1134 X) (hi : Indep X (mvpoly_poly_eq_lem_28 E E')) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X (mvpolyPolyDef_42 E E' s)) ∧ Indep E' (mvpoly_poly_eq_lem_28 X (mvpolyPolyDef_42 E E' s)) :=
  MvpolyPolyStruct26 (S := mvpolyPolyDef_42 E E' s) hX hi ((convex_measure_iff_lem_102.1 hu).2.2.wittSubspaceDef_454 (CombinatoricsGraphNs104.convex_measure_eq_lem_6298 hu)
    fun c => Equiv.addRight ((s : ZMod (p ^ n)) * c)) (convex_measure_eq_of_zmod_lem_500 E E' s)

include hy in
private theorem convex_measure_le_of_zmod_lem_132 (s : ℤ) {E E' : towerBound → ZMod (p ^ n)} {X X' : towerBound → ZMod q}
    (h₁ : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X (mvpolyPolyDef_42 E E' s)) ∧ Indep E' (mvpoly_poly_eq_lem_28 X (mvpolyPolyDef_42 E E' s)))
    (h₂ : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X' E) ∧ Indep E' (mvpoly_poly_eq_lem_28 X' E)) {a : W.M.F} (hN : ConvexMeasureConeNs14 a) (ha : ConvexMeasureConeNs2 E' a) :
    dist (a ⊞₂ IsZmodZmodExistsPred8 l ρ yo (mvpolyPolyDef_42 E E' s)) (a ⊞₂ IsZmodZmodExistsPred8 l ρ yo E) ≤
      dist (a ⊞₂ sumDef_606 l ρ yo X (mvpolyPolyDef_42 E E' s)) (a ⊞₂ sumDef_606 l ρ yo X' E) := by
  have h := convex_measure_eq_lem_222 E' E fun e => (s : ZMod (p ^ n)) * e
  rw [convex_measure_eq_lem_7186 l ρ hy h₁.1 h₁.2 hN ha, convex_measure_eq_lem_7186 l ρ hy h₂.1 h₂.2 hN ha,
    convex_measure_eq_lem_4194 (Z := mvpoly_poly_eq_lem_28 E' (mvpolyPolyDef_42 E E' s)) h.1 h.2]
  exact convex_measure_le_lem_992 _ _ _

include hj hP hm

omit [W.IsDense] in
theorem convex_measure_le_of_zmod_lem_178 {Δ : Type} {X : towerBound → ZMod q} {A : towerBound → Δ} {V : towerBound → ℤ} {E : towerBound → ZMod (p ^ n)}
    (hX : MatrixLinearNs1134 X) (hi : Indep X A) (hV : IsConvexMeasureEqPred184 V A) (hE : IsConvexMeasureEqPred184 E A)
    (res : ∀ ω, (V ω : ZMod (p ^ n)) = E ω)
    (size : ∀ ω, (0 : ℝ) ≤ V ω ∧ (V ω : ℝ) ≤ 2 * (p : ℝ) ^ (n + 1)) :
    dist (yo (mvpolyPolyDef_12 X fun ω => V ω - core_arithmetic_iff_lem_206 E ω)) (yo X) ≤ δ := by
  refine hP.one X _ hX (hi.mono (core_arithmetic_eq_lem_17244 X) fun ω ω' e => ?_) fun ω => ⟨?_, ?_⟩
  · show V ω - core_arithmetic_iff_lem_206 E ω = V ω' - core_arithmetic_iff_lem_206 E ω'
    rw [hV ω ω' e, core_arithmetic_iff_lem_206, core_arithmetic_iff_lem_206, hE ω ω' e]
  · have h : ((p ^ n : ℕ) : ℤ) ∣ V ω - core_arithmetic_iff_lem_206 E ω := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, res ω, core_arithmetic_iff_lem_206, Int.cast_natCast,
        ZMod.natCast_zmod_val, sub_self]
    exact (pow_dvd_pow (p : ℤ) hj).trans (by exact_mod_cast h)
  · have := abs_zmod_le_lem_2 E ω
    have := size ω
    have := artin_galois_le_of_nat_deg_lem (p := p) (n := n)
    rw [Int.cast_sub, abs_le]
    constructor <;> linarith

omit [W.IsDense] in
private theorem convex_measure_le_of_zmod_lem_24 {s : ℕ} (hs : s ≤ p) {E E' : towerBound → ZMod (p ^ n)} {Y : towerBound → ZMod q}
    (hY : MatrixLinearNs1134 Y) (hi : Indep Y (mvpoly_poly_eq_lem_28 E E')) :
    dist (yo (mvpolyPolyDef_12 Y fun ω => (core_arithmetic_iff_lem_206 E ω + s * core_arithmetic_iff_lem_206 E' ω) - core_arithmetic_iff_lem_206 (mvpolyPolyDef_42 E E' s) ω)) (yo Y) ≤ δ := by
  refine convex_measure_le_of_zmod_lem_178 hj hP hm hY hi (fun ω ω' e => ?_) (convex_measure_eq_of_zmod_lem_500 E E' s) (fun ω => by simp [core_arithmetic_iff_lem_206, mvpolyPolyDef_42])
    fun ω => ?_
  · obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
    simp only [core_arithmetic_iff_lem_206, h₁, h₂]
  · have := abs_zmod_le_lem_2 E ω
    have h' := abs_zmod_le_lem_2 E' ω
    have : (s : ℝ) * core_arithmetic_iff_lem_206 E' ω ≤ (p : ℝ) ^ (n + 1) := by
      rw [pow_succ']
      exact mul_le_mul (by exact_mod_cast hs) h'.2.le h'.1 (Nat.cast_nonneg p)
    have := artin_galois_le_of_nat_deg_lem (p := p) (n := n)
    have := (Nat.cast_nonneg s : (0 : ℝ) ≤ s)
    push_cast
    constructor <;> nlinarith

include hy
theorem zmod_eq_lem_84 : IsConvexMeasureLePred118 (ρ * δ) (IsZmodZmodExistsPred8 l ρ yo : (towerBound → ZMod (p ^ n)) → W.M.F) fun E => l • IsMvpolyPolyIdealEqZeroPred12 W E := by
  intro E E' hu
  obtain ⟨X, hX, h_step_hyp_38152⟩ := sum_eq_zero_of_submodule_card_lem (ZMod q) hu.1
  obtain ⟨-, h_exp_le_hyp_114, h_step_hyp_336⟩ := convex_measure_iff_lem_102.1 hu
  have h₂ : MatrixLinearNs1134 (mvpolyPolyDef_12 X fun ω => -core_arithmetic_iff_lem_206 E' ω) ∧ Indep (mvpolyPolyDef_12 X fun ω => -core_arithmetic_iff_lem_206 E' ω) (mvpoly_poly_eq_lem_28 E E') :=
    convex_measure_eq_of_zmod_lem_214 hX h_step_hyp_38152 fun c => -(c.2.val : ℤ)
  have hY : MatrixLinearNs1134 (mvpolyPolyDef_12 (mvpolyPolyDef_12 X fun ω => -core_arithmetic_iff_lem_206 E' ω) fun ω => -core_arithmetic_iff_lem_206 E ω) ∧
      Indep (mvpolyPolyDef_12 (mvpolyPolyDef_12 X fun ω => -core_arithmetic_iff_lem_206 E' ω) fun ω => -core_arithmetic_iff_lem_206 E ω) (mvpoly_poly_eq_lem_28 E E') :=
    convex_measure_eq_of_zmod_lem_214 h₂.1 h₂.2 fun c => -(c.1.val : ℤ)
  have p₁ := convex_measure_prop_of_zmod_lem_40 1 hu hX h_step_hyp_38152
  have p₂ := MvpolyPolyStruct26 h₂.1 h₂.2 ⟨CombinatoricsGraphNs104.convex_measure_eq_lem_6298 hu, h_step_hyp_336⟩ (convex_measure_eq_lem_7102 E E')
  have sum_le_lem_288 : ConvexMeasureConeNs14 (l • IsMvpolyPolyIdealEqZeroPred12 W E') := (convex_measure_eq_lem_3042 h_exp_le_hyp_114.1).smul l
  have fa : ConvexMeasureConeNs2 E' (l • IsMvpolyPolyIdealEqZeroPred12 W E') := convex_measure_eq_lem_7566 (convex_measure_eq_lem_6708 h_exp_le_hyp_114.1) l
  have h := convex_measure_eq_lem_222 E' X fun e : ZMod (p ^ n) => ((-(e.val : ℤ) : ℤ) : ZMod q)
  rw [show (fun ω => E ω + E' ω) = mvpolyPolyDef_42 E E' 1 from funext fun ω => by simp [mvpolyPolyDef_42],
    convex_measure_eq_lem_5090 _ (l • IsMvpolyPolyIdealEqZeroPred12 W E'), convex_measure_eq_lem_5090 _ (l • IsMvpolyPolyIdealEqZeroPred12 W E')]
  refine (convex_measure_le_of_zmod_lem_132 hy l ρ 1 p₁ p₂ sum_le_lem_288 fa).trans ?_
  have f₁ := convex_measure_ne_of_supp_lem l ρ hy p₁.1
  have f₂ := convex_measure_ne_of_supp_lem l ρ hy p₂.1
  rw [sumDef_606, sumDef_606, convex_measure_eq_lem_6716 p₁.2 sum_le_lem_288 fa f₁.1 f₁.2, convex_measure_eq_lem_6716 p₂.2 sum_le_lem_288 fa f₂.1 f₂.2, ← convex_measure_eq_lem_5054, ← convex_measure_eq_lem_5054,
    ← (convex_measure_eq_zero_lem_1022 (p₁.2.mono (core_arithmetic_eq_lem_17244 E') (convex_measure_eq_lem_7102 _ _))).1,
    ← (convex_measure_eq_zero_lem_1022 (p₂.2.mono (core_arithmetic_eq_lem_17244 E') (convex_measure_eq_lem_7102 _ _))).1, convex_measure_eq_lem_5488 h.2 h.1]
  refine (core_arithmetic_ne_zero_lem_660 _ _ _).trans ?_
  rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
  refine mul_le_mul_of_nonneg_left ?_ ρ.2
  convert convex_measure_le_of_zmod_lem_24 hj hP hm (Fact.out : p.Prime).one_lt.le hY.1 hY.2 using 3
  funext ω
  simp only [mvpolyPolyDef_12]
  push_cast
  ring

theorem convex_measure_le_of_zmod_lem_130 {E E' : towerBound → ZMod (p ^ n)} (hu : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) :
    dist (ρ • convexMeasureDef_912 η lam • T.G j E' ⊞₂ IsZmodZmodExistsPred8 l ρ yo (mvpolyPolyDef_42 E E' p))
      (ρ • convexMeasureDef_912 η lam • T.G j E' ⊞₂ IsZmodZmodExistsPred8 l ρ yo E) ≤ 2 * (ρ * δ) := by
  obtain ⟨X, hX, h_step_hyp_38152⟩ := sum_eq_zero_of_submodule_card_lem (ZMod q) hu.1
  obtain ⟨-, h_exp_le_hyp_114, h_step_hyp_336⟩ := convex_measure_iff_lem_102.1 hu
  have h₁ := convex_measure_eq_of_zmod_lem_214 hX h_step_hyp_38152 fun c => -(c.1.val : ℤ)
  have hY : MatrixLinearNs1134 (mvpolyPolyDef_12 (mvpolyPolyDef_12 X fun ω => -core_arithmetic_iff_lem_206 E ω) fun ω => -(p * core_arithmetic_iff_lem_206 E' ω)) ∧
      Indep (mvpolyPolyDef_12 (mvpolyPolyDef_12 X fun ω => -core_arithmetic_iff_lem_206 E ω) fun ω => -(p * core_arithmetic_iff_lem_206 E' ω)) (mvpoly_poly_eq_lem_28 E E') :=
    convex_measure_eq_of_zmod_lem_214 h₁.1 h₁.2 fun c => -(p * (c.2.val : ℤ))
  have p₁ := convex_measure_prop_of_zmod_lem_40 p hu hX h_step_hyp_38152
  have p₂ := MvpolyPolyStruct26 hX h_step_hyp_38152 ⟨CombinatoricsGraphNs104.convex_measure_eq_lem_6298 hu, h_step_hyp_336⟩ (convex_measure_eq_lem_7102 E E')
  have convex_measure_eq_lem_1910 := T.convex_measure_le_lem_3974 j hj.le
  have sum_le_lem_288 : ConvexMeasureConeNs14 (ρ • convexMeasureDef_912 η lam • T.G j E') := ((convex_measure_eq_lem_1910.coreArithmeticDef_824 E' h_exp_le_hyp_114).smul _).smul ρ
  have fa : ConvexMeasureConeNs2 E' (ρ • convexMeasureDef_912 η lam • T.G j E') := convex_measure_eq_lem_7566 (convex_measure_eq_lem_7566 (convex_measure_eq_lem_1910.eqv.polynomial_rings_exists_lem h_exp_le_hyp_114) _) ρ
  refine (convex_measure_le_of_zmod_lem_132 hy l ρ p p₁ p₂ sum_le_lem_288 fa).trans ?_
  have f₁ := convex_measure_ne_of_supp_lem l ρ hy p₁.1
  have f₂ := convex_measure_ne_of_supp_lem l ρ hy p₂.1
  rw [sumDef_606, sumDef_606, (convex_measure_eq_lem_3186 p₁.2 sum_le_lem_288 fa f₁.1 f₁.2).2, (convex_measure_eq_lem_3186 p₂.2 sum_le_lem_288 fa f₂.1 f₂.2).2,
    ← convex_measure_eq_lem_5054, ← convex_measure_eq_lem_5054,
    convex_measure_eq_lem_5090 (convexMeasureDef_912 η lam • T.G j E'), convex_measure_eq_lem_5090 (convexMeasureDef_912 η lam • T.G j E')]
  refine (core_arithmetic_ne_zero_lem_660 _ _ _).trans ?_
  rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, show 2 * ((ρ : ℝ) * δ) = ρ * (δ + δ) by ring]
  refine mul_le_mul_of_nonneg_left ((dist_triangle _ (yo (mvpolyPolyDef_12 (mvpolyPolyDef_12 X fun ω => -core_arithmetic_iff_lem_206 E ω)
    fun ω => -(p * core_arithmetic_iff_lem_206 E' ω)) ⊞₂ convexMeasureDef_912 η lam • T.G j E') _).trans
    (add_le_add ((core_arithmetic_ne_zero_lem_660 _ _ _).trans ?_)
      (hP.two _ E' (convex_measure_iff_lem_102.2 ⟨h₁.1, h_exp_le_hyp_114, h₁.2.mono (core_arithmetic_eq_lem_17244 _) (inj_eq_lem_156 E E')⟩)))) ρ.2
  convert convex_measure_le_of_zmod_lem_24 hj hP hm le_rfl hY.1 hY.2 using 3
  funext ω
  simp only [mvpolyPolyDef_12]
  push_cast
  ring

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs506
