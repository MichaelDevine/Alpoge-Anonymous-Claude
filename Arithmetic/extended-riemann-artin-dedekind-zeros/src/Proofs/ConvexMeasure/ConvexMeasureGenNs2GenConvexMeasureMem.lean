module

public import Proofs.ConvexMeasure.ConvexMeasureNs1846ZmodEqPred18
public import Proofs.ConvexMeasure.ConvexMeasureNs1346LogCardNe
public import Proofs.CoreArithmetic.CoreArithmeticNs1232CoreArithmeticLe
public import Proofs.MatrixLinear.ConvexMeasureNs188SumMem1672
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs250Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370OrderConvexMeasureLePart2
public import Proofs.ConvexMeasure.ConvexMeasureNs1308DerivNormLePart2
public import Proofs.MatrixLinear.MatrixLinearNs370ConjPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleAbelianHeightsMemPart2
public import Proofs.ConvexMeasure.AnalyticZeroFreeBoxConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1740LogCardSum
public import Proofs.CoreArithmetic.AnalyticZeroFreeZmodAbsZmod
public import Proofs.ConvexMeasure.AnalyticZeroFreeAdd

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureGenNs2

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs32 ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1846
open PlacedTensorLiouville.MatrixLinearNs1650 Matrix CoreArithmeticNs176

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

section Gen
variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} {ι : Type}

theorem convex_measure_mem_lem_206 (S : Set W.M.F) (h0 : (0 : W.M.F) ∈ S) (hb : ∀ x ∈ S, ∀ y ∈ S, x ⊞₂ y ∈ S)
    (s : Finset ι) (u : ι → W.M.F) (hu : ∀ i ∈ s, u i ∈ S) : core_arithmetic_prop_lem_1546 s u ∈ S := by
  unfold core_arithmetic_prop_lem_1546
  have : ∀ l : List ι, (∀ i ∈ l, u i ∈ S) → (l.map u).foldr (· ⊞₂ ·) 0 ∈ S := by
    intro l
    induction l with
    | nil => intro _; simpa using h0
    | cons a l ih =>
      intro hl
      simp only [List.map_cons, List.foldr_cons]
      exact hb _ (hl a (by simp)) _ (ih fun i hi => hl i (by simp [hi]))
  exact this _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem abs_sum_le_lem_170 (g : convexMeasureDef_312) (s : Finset ι) (u : ι → W.M.F) : g • core_arithmetic_prop_lem_1546 s u = core_arithmetic_prop_lem_1546 s fun i => g • u i := by
  unfold core_arithmetic_prop_lem_1546
  generalize s.toList = l
  induction l with
  | nil => simp [convex_measure_eq_zero_lem_972]
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, convex_measure_eq_lem_3814, ih]

theorem sum_le_lem_1180 (s : Finset ι) (u u' : ι → W.M.F) :
    dist (core_arithmetic_prop_lem_1546 s u) (core_arithmetic_prop_lem_1546 s u') ≤ ∑ i ∈ s, dist (u i) (u' i) := by
  unfold core_arithmetic_prop_lem_1546
  have : ∀ l : List ι, dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map u').foldr (· ⊞₂ ·) 0) ≤
      (l.map fun i => dist (u i) (u' i)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons, List.sum_cons]
      exact (convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add le_rfl ih)
  exact (this _).trans (le_of_eq (Finset.sum_map_toList s fun i => dist (u i) (u' i)))

end Gen


section Table
variable (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {r : ℕ}

theorem zmod_eq_lem_1144 {Z : towerBound → Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (u : ℤ) :
    MatrixLinearNs1134 fun o => sumDef_528 (u : ZMod ((P : ℕ) ^ n)) (Z o) := by
  refine IsConvexMeasureExistsPred82.comp (convex_measure_prop_of_surj_lem_8 (matrixDef_820 r (u : ZMod ((P : ℕ) ^ n))).mulVecLin.toAddMonoidHom fun y => ⟨matrixDef_820 r (-(u : ZMod ((P : ℕ) ^ n))) *ᵥ y, ?_⟩)
  show matrixDef_820 r (u : ZMod ((P : ℕ) ^ n)) *ᵥ (matrixDef_820 r (-(u : ZMod ((P : ℕ) ^ n))) *ᵥ y) = y
  rw [Matrix.mulVec_mulVec, matrix_eq_lem_2174, add_neg_cancel, matrix_ne_lem_16, Matrix.one_mulVec]

theorem zmod_eq_lem_322 {a : AbsAbsStruct r} (ha : IsConvexMeasureEqPred56 n a) (v : Node2) :
    Eqv fun Z : towerBound → Fin (r + 1) → ZMod ((P : ℕ) ^ n) => IsAbsZmodPropPred8 (w.sys P h7) n a Z v := by
  intro g Z IsConvexMeasureExistsPred82
  cases v with
  | none => exact (AnalyticZeroFree.Cone.convex_measure_eq_lem_2708 (w.sys P h7) fun i => ha (Fin.rev i)).eqv g Z IsConvexMeasureExistsPred82
  | some u => exact (AnalyticZeroFree.Cone.convex_measure_eq_lem_2708 (w.sys P h7) ha).eqv g _ (zmod_eq_lem_1144 P n IsConvexMeasureExistsPred82 u)

theorem convex_measure_le_of_zmod_lem_76 {a : AbsAbsStruct r} (ha : IsConvexMeasureEqPred56 n a) {ϱ : ℝ≥0} (h_lt_hyp_82 : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 (P : ℕ), a i 0 μ ≤ ϱ)
    (v : Node2) {Z₁ Z₂ : towerBound → Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (h₁ : MatrixLinearNs1134 Z₁) (h₂ : MatrixLinearNs1134 Z₂) :
    dist (IsAbsZmodPropPred8 (w.sys P h7) n a Z₁ v) (IsAbsZmodPropPred8 (w.sys P h7) n a Z₂ v) ≤ 4 * ϱ * √(H fun o => Z₁ o - Z₂ o) := by
  cases v with
  | none =>
    exact AnalyticZeroFree.Cone.convex_measure_le_of_zmod_lem_174 (w.sys P h7) (fun i => ha (Fin.rev i)) (fun i μ hμ => h_lt_hyp_82 (Fin.rev i) μ hμ) h₁ h₂
  | some u =>
    refine (AnalyticZeroFree.Cone.convex_measure_le_of_zmod_lem_174 (w.sys P h7) ha h_lt_hyp_82 (zmod_eq_lem_1144 P n h₁ u) (zmod_eq_lem_1144 P n h₂ u)).trans ?_
    gcongr
    refine log_card_sum_le_lem_82 ((h₁.1.mvpoly_poly_eq_lem_28 h₂.1).comp fun x => x.1 - x.2) fun o o' h => ?_
    simp only [sumDef_528, ← Matrix.mulVec_sub]
    exact congrArg _ h

end Table

section CoreArithmeticNs3194
variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} (P : Nat.Primes) (n : ℕ)

theorem convex_measure_eq_of_zmod_lem_72 {E : towerBound → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 E) (φ : Φ) :
    MatrixLinearNs1134 fun o (l : Fin (r + 1)) => E o (φ, l) := by
  classical
  refine hE.comp (convex_measure_prop_of_surj_lem_8 (AddMonoidHom.pi fun l : Fin (r + 1) =>
    Pi.evalAddMonoidHom (fun _ : Φ × Fin (r + 1) => ZMod ((P : ℕ) ^ n)) (φ, l)) fun y =>
      ⟨fun α => if α.1 = φ then y α.2 else 0, ?_⟩)
  funext l
  show (if (φ, l).1 = φ then y (φ, l).2 else 0) = y l
  simp

theorem convex_measure_prop_of_zmod_lem_288 (h7 : 7 ≤ (P : ℕ)) (a : Φ → AbsAbsStruct r) (ha : ∀ φ, IsConvexMeasureEqPred56 n (a φ)) (v : Node2)
    {E : towerBound → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 E) (g : convexMeasureDef_312) :
    g • primeZmodDef_22 (w := w) P n a E v = primeZmodDef_22 (w := w) P n a (convex_measure_eq_lem_1760 g E) v := by
  unfold primeZmodDef_22
  simp only [h7, ↓reduceDIte]
  rw [abs_sum_le_lem_170]
  refine convex_measure_eq_lem_5068 fun φ _ => ?_
  exact zmod_eq_lem_322 P h7 n (ha φ) v g _ (convex_measure_eq_of_zmod_lem_72 P n hE φ)

theorem convex_measure_prop_of_zmod_lem_158 (h7 : 7 ≤ (P : ℕ)) (a : Φ → AbsAbsStruct r) (ha : ∀ φ, IsConvexMeasureEqPred56 n (a φ)) {ϱ : ℝ≥0}
    (h_lt_hyp_82 : ∀ φ i, ∀ μ ∈ matrix_linear_eq_lem_80 (P : ℕ), a φ i 0 μ ≤ ϱ) (v : Node2)
    {E₁ E₂ : towerBound → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (h₁ : MatrixLinearNs1134 E₁) (h₂ : MatrixLinearNs1134 E₂) :
    dist (primeZmodDef_22 (w := w) P n a E₁ v) (primeZmodDef_22 (w := w) P n a E₂ v) ≤
      Fintype.card Φ * (4 * ϱ * √(H fun o => E₁ o - E₂ o)) := by
  unfold primeZmodDef_22
  simp only [h7, ↓reduceDIte]
  refine (sum_le_lem_1180 _ _ _).trans ?_
  have hsum : ∑ _φ : Φ, (4 * (ϱ : ℝ) * √(H fun o => E₁ o - E₂ o)) =
      Fintype.card Φ * (4 * ϱ * √(H fun o => E₁ o - E₂ o)) := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← hsum]
  refine Finset.sum_le_sum fun φ _ => ?_
  refine (convex_measure_le_of_zmod_lem_76 P h7 n (ha φ) (h_lt_hyp_82 φ) v (convex_measure_eq_of_zmod_lem_72 P n h₁ φ) (convex_measure_eq_of_zmod_lem_72 P n h₂ φ)).trans ?_
  gcongr
  refine log_card_sum_le_lem_82 ((h₁.1.mvpoly_poly_eq_lem_28 h₂.1).comp fun x => x.1 - x.2) fun o o' h => ?_
  funext l
  have := congrFun h (φ, l)
  simpa using this

end CoreArithmeticNs3194

section MatrixLinearExpansionNs
variable {K : Type} [Field K] {W : ConvexMeasureNs210 K}

theorem convex_measure_le_lem_3832 {Γ : Type} (Z : towerBound → Γ) {η : ℝ} {u : W.M.F}
    (h : ∀ g : convexMeasureDef_312, convex_measure_eq_lem_1760 g Z = Z → dist (g • u) u ≤ η) : ∃ q : W.M.F, ConvexMeasureConeNs2 Z q ∧ dist q u ≤ η := by
  let G : Subgroup convexMeasureDef_312 := artin_galois_exists_of_submodule_lem (Setoid.ker Z)
  have : IsIsometricSMul G W.M.F := ⟨fun c => isometry_smul W.M.F (c : convexMeasureDef_312)⟩
  have hK : ConvexMeasureNs650 (Set.univ : Set W.M.F) :=
    ⟨isClosed_univ, fun _ _ _ _ _ _ => Set.mem_univ _, Set.univ_nonempty⟩
  obtain ⟨q, -, hq, h_eq_hyp_3954⟩ := convex_measure_exists_lem_308 (G := G) hK u η (fun _ => Set.mem_univ _)
    (fun c => h c.1 (convex_measure_iff_lem_130.2 c.2))
  exact ⟨q, fun c hc => hq ⟨c, convex_measure_iff_lem_130.1 hc⟩, h_eq_hyp_3954⟩

end MatrixLinearExpansionNs


section h_step_hyp_27346

theorem convex_measure_eq_of_zmod_lem_4 {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    {A : towerBound → ∀ α, ZMod (q α)} (hA : MatrixLinearNs1134 A) : CombinatoricsGraphNs454 fun α o => A o α := by
  have hU : MatrixLinearNs1134 fun o α => (fun α o => A o α) α o := hA
  refine ⟨fun α => (convex_measure_prop_of_zmod_lem_206 hU α).1, fun c => ?_⟩
  have h1 : card_abs_prod_le_lem (fun ω => ∀ α, A ω α = c α) = 1 / Fintype.card (∀ α, ZMod (q α)) := by
    rw [← hA.2 c]
    congr 1
    funext ω
    exact propext funext_iff.symm
  have h2 : ∀ α, card_abs_prod_le_lem (fun ω => A ω α = c α) = 1 / (q α : ℝ) := by
    intro α
    rw [(convex_measure_prop_of_zmod_lem_206 hU α).2 (c α), ZMod.card]
  rw [h1, Finset.prod_congr rfl fun α _ => h2 α, Fintype.card_pi]
  simp [ZMod.card]

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (Q α)]

theorem convex_measure_eq_of_zmod_lem_66 {A : towerBound → ∀ α, ZMod (Q α)} (hA : MatrixLinearNs1134 A) (i : ℕ) :
    MatrixLinearNs1134 fun o => IsZmodZmodLePred6 i (A o) := by
  classical
  refine hA.comp (convex_measure_prop_of_surj_lem_8 (AddMonoidHom.pi fun p : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i} =>
    Pi.evalAddMonoidHom (fun α => ZMod (Q α)) (p.1, p.2.1)) fun y =>
      ⟨fun α => if h : (α.2 : ℕ) ≤ i then y (α.1, ⟨α.2, h⟩) else 0, ?_⟩)
  funext p
  show (if h : (p.2.1 : ℕ) ≤ i then y (p.1, ⟨p.2.1, h⟩) else 0) = y p
  simp only [p.2.2, ↓reduceDIte]

theorem convex_measure_prop_of_prime_zmod_lem_48 (P : Nat.Primes) (ρ₀ : ℝ≥0) {A : towerBound → ∀ α, ZMod (Q α)} (hA : MatrixLinearNs1134 A) :
    ConvexMeasureConeNs14 (primeZmodDef_56 (w := w) P ρ₀ A) ∧ ConvexMeasureConeNs2 A (primeZmodDef_56 (w := w) P ρ₀ A) := by
  classical
  set W := (w.core P).W'
  have hL : ∀ α, Loc fun o => A o α := fun α => hA.1.comp fun x => x α
  obtain ⟨𝒦, h_step_hyp_13302, hmem, hN⟩ := convex_measure_mem_lem_294 (W := W) (convex_measure_eq_of_zmod_lem_4 hA) (x := fun α => IsMvpolyPolyIdealEqZeroPred12 W fun o => A o α)
    fun α => ⟨convex_measure_eq_lem_3042 (hL α), convex_measure_eq_lem_6708 (hL α)⟩
  have artin_galois_le_lem_3434 : ∀ i, IsMvpolyPolyIdealEqZeroPred12 W (fun o => IsZmodZmodLePred6 i (A o)) ∈ 𝒦 := fun i => by
    have hU := convex_measure_eq_of_zmod_lem_66 hA i
    have h_eq_hyp_4546 : ∀ p : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i}, Loc fun o => IsZmodZmodLePred6 i (A o) p :=
      fun p => hU.1.comp fun x => x p
    have hm := AnalyticZeroFree.zmod_exists_lem_20 W (convex_measure_eq_of_zmod_lem_4 hU) h_eq_hyp_4546
    rw [show (IsMvpolyPolyIdealEqZeroPred12 W fun o => IsZmodZmodLePred6 i (A o)) = IsMvpolyPolyIdealEqZeroPred12 W (fun ω j => IsZmodZmodLePred6 i (A ω) j) from rfl, ← hm]
    exact convex_measure_mem_lem_206 𝒦 h_step_hyp_13302.zero h_step_hyp_13302.box _ _ fun p _ => h_step_hyp_13302.smul _ _ (hmem (p.1, p.2.1))
  have core_arithmetic_eq_lem_7230 : IsMvpolyPolyIdealEqZeroPred12 W A ∈ 𝒦 := by
    have hm := AnalyticZeroFree.zmod_exists_lem_20 W (convex_measure_eq_of_zmod_lem_4 hA) hL
    rw [show IsMvpolyPolyIdealEqZeroPred12 W A = IsMvpolyPolyIdealEqZeroPred12 W (fun ω j => A ω j) from rfl, ← hm]
    exact convex_measure_mem_lem_206 𝒦 h_step_hyp_13302.zero h_step_hyp_13302.box _ _ fun p _ => h_step_hyp_13302.smul _ _ (hmem p)
  have h_step_hyp_8946 : primeZmodDef_56 (w := w) P ρ₀ A ∈ 𝒦 :=
    h_step_hyp_13302.box _ (convex_measure_mem_lem_206 𝒦 h_step_hyp_13302.zero h_step_hyp_13302.box _ _ fun i _ => artin_galois_le_lem_3434 i) _ (h_step_hyp_13302.smul _ _ core_arithmetic_eq_lem_7230)
  refine ⟨hN _ h_step_hyp_8946, ?_⟩
  have hS0 : ConvexMeasureConeNs2 A (0 : W.M.F) := fun g _ => convex_measure_eq_zero_lem_972 g
  have h_nat_deg_hyp_62 : ∀ x : W.M.F, ConvexMeasureConeNs2 A x → ∀ y : W.M.F, ConvexMeasureConeNs2 A y → ConvexMeasureConeNs2 A (x ⊞₂ y) := fun x hx y hy g hg => by
    rw [convex_measure_eq_lem_3814, hx g hg, hy g hg]
  have h_mem_hyp_4196 : ∀ (c : ℝ≥0) (x : W.M.F), ConvexMeasureConeNs2 A x → ConvexMeasureConeNs2 A (c • x) := fun c x hx g hg => by
    rw [smul_comm, hx g hg]
  refine h_nat_deg_hyp_62 _ (convex_measure_mem_lem_206 {y | ConvexMeasureConeNs2 A y} hS0 h_nat_deg_hyp_62 _ _ fun i _ => ?_) _ (h_mem_hyp_4196 _ _ (convex_measure_eq_lem_6708 hA.1))
  exact (convex_measure_eq_lem_6708 (hA.1.comp fun x => IsZmodZmodLePred6 i x)).mono fun o o' h => by simp only [Function.comp, h]

end h_step_hyp_27346


section ConvexMeasureOrderNs2
variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q' : Φ × Fin (r + 1) → ℕ}

theorem convex_measure_le_of_prime_card_lem {sc : CoreArithmeticNs3364} (mvpoly_poly_supp_mem_lem_114 : ConvexMeasureNs1482.IsTendstoEqPred20 sc) (P : Nat.Primes) (h_step_hyp_36616 : P ∈ sc.ω.S)
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : towerBound → ∀ α, ZMod (Q' α)) (hX : Loc X)
    (E : towerBound → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n)) (hE : MatrixLinearNs1134 E)
    (h_step_hyp_42726 : ∀ α, card_abs_prod_le_lem (fun o => E o α ≠ matrixLinearDef_666 _ (fun o' => ((X o' α).val : ℤ)) o) ≤ sc.τ / sc.T)
    (g : convexMeasureDef_312) (hg : convex_measure_eq_lem_1760 g X = X) :
    √(H fun o => E o - convex_measure_eq_lem_1760 g E o) ≤ 2 * sc.e := by
  classical
  set N : ℕ := Fintype.card (Φ × Fin (r + 1)) with hN
  set R : towerBound → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n) := fun o α => (((X o α).val : ℤ) : ZMod ((P : ℕ) ^ sc.n))
    with hR
  have h_le_hyp_1140 : convex_measure_eq_lem_1760 g R = R := by
    show (fun o α => (((convex_measure_eq_lem_1760 g X o α).val : ℤ) : ZMod ((P : ℕ) ^ sc.n))) = R
    rw [hg]
  have hLE : Loc E := hE.1
  have h_le_hyp_10214 : Loc R := hX.comp fun x α => (((x α).val : ℤ) : ZMod ((P : ℕ) ^ sc.n))
  set π₁ := card_abs_prod_le_lem fun o => E o ≠ R o with hπ₁
  have h_le_hyp_11746 : π₁ ≤ N * (sc.τ / sc.T) := by
    calc π₁ ≤ card_abs_prod_le_lem (fun o => ∃ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), E o α ≠ R o α) :=
          AnalyticZeroFree.ConvexMeasureNs1740.log_card_sum_le_lem_26 fun o h => by
            by_contra hc
            simp only [not_exists, not_and, not_not] at hc
            exact h (funext fun α => hc α (Finset.mem_univ _))
      _ ≤ ∑ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), card_abs_prod_le_lem (fun o => E o α ≠ R o α) :=
          AnalyticZeroFree.sum_exists_lem_126 _ _
      _ ≤ ∑ _α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), sc.τ / sc.T := Finset.sum_le_sum fun α _ => h_step_hyp_42726 α
      _ = N * (sc.τ / sc.T) := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
  have hπ₂ : card_abs_prod_le_lem (fun o => convex_measure_eq_lem_1760 g E o ≠ R o) = π₁ := by
    have hloc : Loc fun o => E o ≠ R o := (hLE.mvpoly_poly_eq_lem_28 h_le_hyp_10214).comp fun x => x.1 ≠ x.2
    rw [hπ₁, ← convex_measure_eq_lem_3330 g hloc]
    congr 1
    funext o
    show (convex_measure_eq_lem_1760 g E o ≠ R o) = (convex_measure_eq_lem_1760 g E o ≠ convex_measure_eq_lem_1760 g R o)
    rw [h_le_hyp_1140]
  set D := fun o => E o - convex_measure_eq_lem_1760 g E o with hD
  have h_le_hyp_1704 : Loc D := (hLE.mvpoly_poly_eq_lem_28 (hE.convex_measure_eq_lem_1760 g).1).comp fun x => x.1 - x.2
  set π := card_abs_prod_le_lem fun o => D o ≠ 0 with hπ
  have h_step_hyp_33902 : π ≤ 2 * (N * (sc.τ / sc.T)) := by
    calc π ≤ card_abs_prod_le_lem (fun o => E o ≠ R o ∨ convex_measure_eq_lem_1760 g E o ≠ R o) :=
          AnalyticZeroFree.ConvexMeasureNs1740.log_card_sum_le_lem_26 fun o h => by
            by_contra hc
            simp only [not_or, not_not] at hc
            exact h (by simp only [hD, hc.1, hc.2, sub_self])
      _ ≤ π₁ + card_abs_prod_le_lem (fun o => convex_measure_eq_lem_1760 g E o ≠ R o) := AnalyticZeroFree.ConvexMeasureNs1740.abs_le_lem_1824 _ _
      _ ≤ 2 * (N * (sc.τ / sc.T)) := by rw [hπ₂]; linarith
  have hF := log_card_ne_lem_2 h_le_hyp_1704 0
  set L := Real.log (Fintype.card (Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n))) with hL
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_le_hyp_8702 := sc.core_arithmetic_lt_lem_244
  have hu := ArtinDedekindLSeries.ConvexMeasureNs1482.CoreArithmeticNs1232.core_arithmetic_le_lem_2454 mvpoly_poly_supp_mem_lem_114
  have hc3 := ArtinDedekindLSeries.ConvexMeasureNs1482.CoreArithmeticNs1232.core_arithmetic_le_lem_3842 (sc := sc)
  set u := sc.T ^ (1 / 1000 : ℝ) with h_step_hyp_27284
  have hu0 : 0 ≤ u := Real.rpow_nonneg (by linarith) _
  have hP1 : (1 : ℝ) ≤ (P : ℕ) := by exact_mod_cast P.2.one_lt.le
  have h_step_hyp_49020 : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.computable_exists_lem_38 P h_step_hyp_36616).2
  have h_log_le_hyp_12 : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg hP1
  have h_log_hyp_12 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by linarith) h_step_hyp_49020
  have h_le_hyp_15186 : (sc.n : ℝ) * Real.log sc.Y ≤ u := mvpoly_poly_supp_mem_lem_114.2.1
  have h_le_hyp_10786 : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ u :=
    le_trans (mul_le_mul_of_nonneg_left h_log_hyp_12 (Nat.cast_nonneg _)) h_le_hyp_15186
  have h_scheme_hyp_4 : L = N * (sc.n * Real.log ((P : ℕ) : ℝ)) := by
    rw [hL, Fintype.card_fun, ZMod.card, ← hN]
    push_cast
    rw [Real.log_pow, Real.log_pow]
  have h_le_hyp_4022 : 0 ≤ L := by rw [h_scheme_hyp_4]; positivity
  have h_step_hyp_10218 : L ≤ u * u := by
    rw [h_scheme_hyp_4]
    exact mul_le_mul hnm h_le_hyp_10786 (by positivity) hu0
  have nat_deg_lt_fld_2 : 0 ≤ π := CombinatoricsGraphNs104.convex_measure_le_lem_3616 _
  have h_lt_hyp_1728 : 0 < sc.T := by linarith
  have h_not_hyp_128 : π ≤ 2 * u * sc.τ / sc.T := by
    have : 2 * (N * (sc.τ / sc.T)) ≤ 2 * (u * (sc.τ / sc.T)) := by gcongr
    calc π ≤ 2 * (u * (sc.τ / sc.T)) := h_step_hyp_33902.trans this
      _ = 2 * u * sc.τ / sc.T := by ring
  have h_lt_hyp_2108 : sc.τ * sc.T ^ 3 ≤ sc.e ^ 4 := hc3
  have h_step_hyp_60502 : sc.τ ≤ sc.e ^ 4 := by
    have : sc.τ ≤ sc.τ * sc.T ^ 3 := le_mul_of_one_le_right h_le_hyp_8702.le (one_le_pow₀ (by linarith))
    linarith
  have h_step_hyp_4510 : u ≤ sc.T := by linarith
  have h_step_hyp_15080 : π ≤ sc.τ := by
    refine h_not_hyp_128.trans ?_
    rw [div_le_iff₀ h_lt_hyp_1728]
    nlinarith
  have h_mem_hyp_882 : π * L ≤ sc.e ^ 4 := by
    have h1 : π * L ≤ (2 * u * sc.τ / sc.T) * (u * u) := mul_le_mul h_not_hyp_128 h_step_hyp_10218 h_le_hyp_4022 (by positivity)
    have h2 : (2 * u * sc.τ / sc.T) * (u * u) ≤ sc.τ * sc.T ^ 3 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ h_lt_hyp_1728]
      have hu3 : u * u * u ≤ sc.T * sc.T * sc.T := by
        have := mul_le_mul h_step_hyp_4510 h_step_hyp_4510 hu0 (by linarith)
        exact mul_le_mul this h_step_hyp_4510 hu0 (by positivity)
      have val_fld_6406 : 2 * sc.T ^ 3 ≤ sc.T ^ 4 := by nlinarith [pow_pos h_lt_hyp_1728 3]
      nlinarith [mul_le_mul_of_nonneg_left hu3 h_le_hyp_8702.le]
    linarith
  have polynomial_rings_eq_of_mvpoly_poly_lem_1140 := ArtinDedekindLSeries.ConvexMeasureNs1482.CoreArithmeticNs1232.core_arithmetic_le_lem_2614 (sc := sc) nat_deg_lt_fld_2 (h_step_hyp_15080.trans h_step_hyp_60502) h_mem_hyp_882
  have hH : H D ≤ (2 * sc.e) ^ 2 := hF.trans polynomial_rings_eq_of_mvpoly_poly_lem_1140
  calc √(H D) ≤ √((2 * sc.e) ^ 2) := Real.sqrt_le_sqrt hH
    _ = 2 * sc.e := Real.sqrt_sq (by linarith [sc.polynomial_rings_lt_lem_40])

end ConvexMeasureOrderNs2


end ArtinDedekindLSeries.ConvexMeasureGenNs2
