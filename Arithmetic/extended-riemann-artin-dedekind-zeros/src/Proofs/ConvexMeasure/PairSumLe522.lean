module

public import Proofs.CoreArithmetic.PairAbsZmodZmod
public import Proofs.ConvexMeasure.ConvexMeasureGenNs2GenConvexMeasureMem
public import Proofs.CoreArithmetic.AnalyticZeroFreeLogSum12
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticAbs
public import Proofs.ConvexMeasure.ConeSubmoduleLe94
public import Proofs.ConvexMeasure.ConeConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs620ConvexMeasure402

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Pair

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs32 ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1846

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (Q α)]

private theorem sum_le_lem_522 (ρ₀ : ℝ≥0) :
    (∑ i ∈ Finset.range r, ∑ k : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i},
        (Pi.single ((k.1, k.2.1) : Φ × Fin (r + 1)) (1 : ℝ≥0) : Φ × Fin (r + 1) → ℝ≥0)) + ρ₀ • 1 =
      wt ρ₀ := by
  classical
  funext α
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, wt]
  congr 1
  have hk : ∀ i, (∑ k : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i},
      (Pi.single ((k.1, k.2.1) : Φ × Fin (r + 1)) (1 : ℝ≥0) : Φ × Fin (r + 1) → ℝ≥0) α) =
      if (α.2 : ℕ) ≤ i then 1 else 0 := by
    intro i
    split_ifs with h
    · rw [Finset.sum_eq_single (α.1, ⟨α.2, h⟩)]
      · simp
      · rintro ⟨a, b⟩ _ coeff_ne_zero_of_val_lem
        rw [Pi.single_apply, ite_eq_right_iff]
        rintro rfl
        exact absurd rfl coeff_ne_zero_of_val_lem
      · simp
    · refine Finset.sum_eq_zero fun k _ => ?_
      rw [Pi.single_apply, ite_eq_right_iff]
      rintro rfl
      exact absurd k.2.2 h
  simp only [hk]
  rw [Finset.sum_boole]
  have : (Finset.range r).filter (fun i => (α.2 : ℕ) ≤ i) = Finset.Ico (α.2 : ℕ) r := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [this, Nat.card_Ico]

theorem convex_measure_eq_of_zmod_lem_642 {K : Type} [Field K] (W : ConvexMeasureNs210 K) (hK : ∃ a : K, a ≠ 0 ∧ a ≠ 1) (ρ₀ : ℝ≥0)
    (A : towerBound → ∀ α, ZMod (Q α)) (hA : MatrixLinearNs1134 A) :
    core_arithmetic_prop_lem_1546 (Finset.range r) (fun i => IsMvpolyPolyIdealEqZeroPred12 W fun o => IsZmodZmodLePred6 i (A o)) ⊞₂ ρ₀ • IsMvpolyPolyIdealEqZeroPred12 W A =
      coreArithmeticDef_1216 W (fun α o => A o α) (wt ρ₀) := by
  classical
  have hI : CombinatoricsGraphNs454 (fun α o => A o α) := ArtinDedekindLSeries.ConvexMeasureGenNs2.convex_measure_eq_of_zmod_lem_4 hA
  have hL : ∀ α, Loc (fun o => A o α) := fun α => hA.1.comp fun x => x α
  have artin_galois_le_lem_3434 : (fun i => IsMvpolyPolyIdealEqZeroPred12 W fun o => IsZmodZmodLePred6 i (A o)) = fun i =>
      coreArithmeticDef_1216 W (fun α o => A o α) (∑ k : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i},
        Pi.single ((k.1, k.2.1) : Φ × Fin (r + 1)) 1) := by
    funext i
    exact sum_eq_of_inj_lem_16 W hK hI hL (fun k : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i} => (k.1, k.2.1))
      (by rintro ⟨a, b⟩ ⟨c, d⟩ h; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, h2⟩ := h; rw [Subtype.ext h2])
  have core_arithmetic_eq_lem_7230 : IsMvpolyPolyIdealEqZeroPred12 W A = coreArithmeticDef_1216 W (fun α o => A o α) 1 := (zmod_exists_lem_20 W hI hL).symm
  rw [artin_galois_le_lem_3434, sum_mem_lem_1466 W hK hI hL, core_arithmetic_eq_lem_7230, ← convex_measure_eq_lem_4372, ← core_arithmetic_eq_lem_20712 W hK hI hL, sum_le_lem_522]

private theorem combinatorics_graph_eq_lem_3096 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (c : ℝ≥0) : ConvexMeasureNs1910 n (c • a) := by
  obtain ⟨h1, ⟨B, hB⟩, h3, h4⟩ := ha
  refine ⟨fun m => (h1 m).const_smul c, ⟨c * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB m μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (h3 m μ) (by positivity)
  · rw [Pi.smul_apply, h4 m hm, _root_.smul_zero]

private theorem convex_measure_mem_lem_48 {K : Type} [Field K] {W : ConvexMeasureNs210 K} [W.IsDense] {m : ℕ} [NeZero m]
    {E : towerBound → Φ × Fin (r + 1) → ZMod m} {A : towerBound → ∀ α, ZMod (Q α)} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E A))
    (x y : Φ × Fin (r + 1) → W.M.F) (hx : ∀ α, ConvexMeasureConeNs14 (x α) ∧ ConvexMeasureConeNs2 (fun o => E o α) (x α))
    (hy : ∀ α, ConvexMeasureConeNs14 (y α) ∧ ConvexMeasureConeNs2 (fun o => A o α) (y α)) :
    ∃ 𝒦 : Set W.M.F, CoreArithmeticNs488 𝒦 ∧ (∀ α, x α ∈ 𝒦) ∧ ∀ α, y α ∈ 𝒦 := by
  classical
  let Γ : (Φ × Fin (r + 1)) ⊕ (Φ × Fin (r + 1)) → Type := Sum.elim (fun _ => ZMod m) fun α => ZMod (Q α)
  let _ : ∀ s, Fintype (Γ s) := fun s => Sum.rec (motive := fun s => Fintype (Γ s))
    (fun _ => (inferInstance : Fintype (ZMod m))) (fun α => (inferInstance : Fintype (ZMod (Q α)))) s
  let Z : ∀ s, towerBound → Γ s := fun s => Sum.rec (motive := fun s => towerBound → Γ s) (fun α o => E o α) (fun α o => A o α) s
  let e : (Φ × Fin (r + 1) → ZMod m) × (∀ α, ZMod (Q α)) ≃ ∀ s, Γ s := (Equiv.sumPiEquivProdPi Γ).symm
  have hU : MatrixLinearNs1134 fun o s => Z s o := by
    have h' := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h e
    convert h' using 1
    funext o s
    cases s <;> rfl
  have hI : CombinatoricsGraphNs454 Z := ((convex_measure_iff_lem_316 (E := Z)).1 hU).2
  obtain ⟨𝒦, h_step_hyp_13302, hmem, -⟩ := convex_measure_mem_lem_294 (W := W) hI
    (x := fun s => Sum.rec (motive := fun _ => W.M.F) x y s)
    (fun s => Sum.rec (motive := fun s => ConvexMeasureConeNs14 (Sum.rec (motive := fun _ => W.M.F) x y s) ∧
      ConvexMeasureConeNs2 (Z s) (Sum.rec (motive := fun _ => W.M.F) x y s)) hx hy s)
  exact ⟨𝒦, h_step_hyp_13302, fun α => hmem (Sum.inl α), fun α => hmem (Sum.inr α)⟩

theorem convex_measure_eq_of_prime_zmod_lem_36 (P : Nat.Primes) (h : 7 ≤ (P : ℕ)) (n : ℕ) (ρ₀ : ℝ≥0) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (hst : ∀ α, ConvexMeasureNs1910 n (g α)) (hg : ∀ α m μ, g α m μ ≤ 1)
    (F : towerBound → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) (A : towerBound → ∀ α, ZMod (Q α))
    (hI : CombinatoricsGraphNs454 (fun α => mvpoly_poly_eq_lem_28 (fun o => F o α) (fun o => A o α)))
    (hU : ∀ α, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => F o α) (fun o => A o α)))
    (κ : ∀ α, ZMod (Q α) → ZMod ((P : ℕ) ^ n)) :
    core_arithmetic_prop_lem_1546 Finset.univ (fun α => primeZmodDef_20 (w.sys P h) n (wt ρ₀ α • g α) fun o => F o α + κ α (A o α)) ⊞₂
        coreArithmeticDef_1216 (w.core P).W' (fun α o => A o α) (wt ρ₀) =
      core_arithmetic_prop_lem_1546 Finset.univ (fun α => primeZmodDef_20 (w.sys P h) n (wt ρ₀ α • g α) fun o => F o α) ⊞₂
        coreArithmeticDef_1216 (w.core P).W' (fun α o => A o α) (wt ρ₀) := by
  classical
  set S := w.sys P h
  set W := (w.core P).W'
  have hV : MatrixLinearNs1134 fun o α => (F o α, A o α) :=
    (convex_measure_iff_lem_316 (E := fun α => mvpoly_poly_eq_lem_28 (fun o => F o α) (fun o => A o α))).2 ⟨hU, hI⟩
  let combinatorics_graph_eq_lem_5482 : (∀ α, ZMod ((P : ℕ) ^ n) × ZMod (Q α)) ≃ (Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) × ∀ α, ZMod (Q α) :=
    { toFun := fun v => (fun α => (v α).1, fun α => (v α).2), invFun := fun q α => (q.1 α, q.2 α),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have h_mem_hyp_3406 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 F A) := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hV combinatorics_graph_eq_lem_5482
  let polynomial_rings_eq_lem_2330 : (Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) × (∀ α, ZMod (Q α)) ≃
      (Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) × ∀ α, ZMod (Q α) :=
    { toFun := fun q => (fun α => q.1 α + κ α (q.2 α), q.2),
      invFun := fun q => (fun α => q.1 α - κ α (q.2 α), q.2),
      left_inv := fun q => by ext <;> simp, right_inv := fun q => by ext <;> simp }
  have h_step_hyp_8266 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o α => F o α + κ α (A o α)) A) := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_mem_hyp_3406 polynomial_rings_eq_lem_2330
  have h_step_hyp_46074 : ∀ {E : towerBound → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)}, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E A) → ∀ α, MatrixLinearNs1134 fun o => E o α :=
    fun hE α => ((convex_measure_iff_lem_316 (E := fun α o => _)).1 (convex_measure_iff_lem_102.1 hE).1).1 α
  have hL : ∀ α, Loc fun o => A o α := fun α => (convex_measure_iff_lem_102.1 (hU α)).2.1.1
  have coreArithmeticDef_1500 : ∀ α, ConvexMeasureConeNs14 (IsMvpolyPolyIdealEqZeroPred12 W fun o => A o α) ∧ ConvexMeasureConeNs2 (fun o => A o α) (IsMvpolyPolyIdealEqZeroPred12 W fun o => A o α) :=
    fun α => ⟨convex_measure_eq_lem_3042 (hL α), convex_measure_eq_lem_6708 (hL α)⟩
  have matrix_linear_exists_lem_288 : ∀ {E : towerBound → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)}, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E A) → ∀ α,
      ConvexMeasureConeNs14 (primeZmodDef_20 S n (wt ρ₀ α • g α) fun o => E o α) ∧
        ConvexMeasureConeNs2 (fun o => E o α) (primeZmodDef_20 S n (wt ρ₀ α • g α) fun o => E o α) :=
    fun hE α => (S.abs_prop_lem_10 (h_step_hyp_46074 hE α)).2 _ (Cone.abs_mem_lem_258 S (combinatorics_graph_eq_lem_3096 (hst α) _))
  obtain ⟨K₁, hK₁, hu₁, hp₁⟩ := convex_measure_mem_lem_48 h_step_hyp_8266 _ _ (matrix_linear_exists_lem_288 h_step_hyp_8266) coreArithmeticDef_1500
  obtain ⟨K₂, hK₂, hu₂, hp₂⟩ := convex_measure_mem_lem_48 h_mem_hyp_3406 _ _ (matrix_linear_exists_lem_288 h_mem_hyp_3406) coreArithmeticDef_1500
  have h_abs_hyp_36 : ∀ α, (primeZmodDef_20 S n (wt ρ₀ α • g α) fun o => F o α + κ α (A o α)) ⊞₂ wt ρ₀ α • IsMvpolyPolyIdealEqZeroPred12 W (fun o => A o α) =
      (primeZmodDef_20 S n (wt ρ₀ α • g α) fun o => F o α) ⊞₂ wt ρ₀ α • IsMvpolyPolyIdealEqZeroPred12 W (fun o => A o α) := fun α =>
    Cone.convex_measure_eq_of_zmod_lem_312 S (κ α) (combinatorics_graph_eq_lem_3096 (hst α) _)
      (fun μ _ => by simpa [smul_eq_mul] using mul_le_mul_of_nonneg_left (hg α 0 μ) (by positivity))
      (convex_measure_iff_lem_102.1 (hU α)).1 (convex_measure_iff_lem_102.1 (hU α)).2.2
  unfold AnalyticZeroFree.coreArithmeticDef_1216
  rw [matrix_linear_eq_of_zmod_lem_40 hK₁ _ hu₁ fun α => hK₁.smul _ _ (hp₁ α), matrix_linear_eq_of_zmod_lem_40 hK₂ _ hu₂ fun α => hK₂.smul _ _ (hp₂ α)]
  exact congrArg _ (funext h_abs_hyp_36)

private theorem convex_measure_eq_lem_4748 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] {y y' : X}
    (h₁ : tensorLiouvilleDef_126 y y = tensorLiouvilleDef_126 y y') (h₂ : tensorLiouvilleDef_126 y' y = tensorLiouvilleDef_126 y' y') : y = y' := by
  have key : ∀ a b : X, tensorLiouvilleDef_126 a b = (norm_integral_eq_of_measurable_lem a ^ 2 + norm_integral_eq_of_measurable_lem b ^ 2 - dist a b ^ 2) / 2 := fun _ _ => rfl
  rw [key, key, dist_self] at h₁ h₂
  rw [dist_comm y' y] at h₂
  have hd : dist y y' ^ 2 = 0 := by nlinarith [sq_nonneg (dist y y')]
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hd)

private def coreArithmeticDef_638 (m : ℕ) (u : ℤ) : (Φ × Fin (r + 1) → ZMod m) →+ (Φ × Fin (r + 1) → ZMod m) where
  toFun := absZmodZmodDef_2 (some u)
  map_zero' := by
    funext p
    simp only [absZmodZmodDef_2, sumDef_528, Pi.zero_apply]
    exact congrFun (Matrix.mulVec_zero _) p.2
  map_add' x y := by
    funext p
    simp only [absZmodZmodDef_2, sumDef_528, Pi.add_apply]
    exact congrFun (Matrix.mulVec_add _ (fun l => x (p.1, l)) (fun l => y (p.1, l))) p.2

private theorem convex_measure_eq_of_zmod_lem_216 {m : ℕ} [NeZero m] (u : ℤ) {E₁ : towerBound → Φ × Fin (r + 1) → ZMod m} (h_step_hyp_23638 : MatrixLinearNs1134 E₁) :
    MatrixLinearNs1134 fun o => absZmodZmodDef_2 (some u) (E₁ o) := by
  refine h_step_hyp_23638.comp (convex_measure_prop_of_surj_lem_8 (coreArithmeticDef_638 m u) fun y => ⟨absZmodZmodDef_2 (some (-u)) y, ?_⟩)
  funext p
  show (Matrix.mulVec (matrixDef_820 r (u : ZMod m)) (Matrix.mulVec (matrixDef_820 r ((-u : ℤ) : ZMod m)) fun l => y (p.1, l))) p.2 = y p
  rw [Matrix.mulVec_mulVec, matrix_eq_lem_2174, Int.cast_neg, add_neg_cancel, matrix_ne_lem_16, Matrix.one_mulVec]

theorem convex_measure_prop_of_prime_zmod_lem_16 (P : Nat.Primes) (h : 7 ≤ (P : ℕ)) (n : ℕ) (v : Node2) (ρ₀ : ℝ≥0)
    {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0} (hst : ∀ α, ConvexMeasureNs1910 n (g α))
    (E₁ : towerBound → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) (h_step_hyp_23638 : MatrixLinearNs1134 E₁) (A : towerBound → ∀ α, ZMod (Q α))
    (hA : MatrixLinearNs1134 A) :
    primeZmodDef_22 (w := w) P n (IsZmodEqPred18 ρ₀ g) E₁ v ⊞₂ primeZmodDef_56 (w := w) P ρ₀ A =
      core_arithmetic_prop_lem_1546 Finset.univ (fun α => primeZmodDef_20 (w.sys P h) n (wt ρ₀ α • g α) fun o => absZmodZmodDef_2 v (E₁ o) α) ⊞₂
        coreArithmeticDef_1216 (w.core P).W' (fun α o => A o α) (wt ρ₀) := by
  classical
  set S := w.sys P h
  have hK : ∃ a : PrimeZmodPrimeStruct P, a ≠ 0 ∧ a ≠ 1 := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (PrimeZmodPrimeStruct P))
    exact ⟨a, fun e => ha (by simp [e]), fun e => ha (by simp [e])⟩
  unfold primeZmodDef_56
  rw [convex_measure_eq_of_zmod_lem_642 (w.core P).W' hK ρ₀ A hA]
  congr 1
  unfold primeZmodDef_22
  simp only [h, ↓reduceDIte]
  have h_step_hyp_45138 : ∀ α, ConvexMeasureNs1910 n (wt ρ₀ α • g α) := fun α => combinatorics_graph_eq_lem_3096 (hst α) _
  cases v with
  | none =>
    obtain ⟨ℒ, h_step_hyp_57356, hmem, -⟩ := S.convex_measure_eq_zero_of_zmod_lem_32 (E := fun α o => E₁ o α) h_step_hyp_23638
    have matrix_linear_exists_lem_288 : ∀ α (a : ℕ → ℝ → ℝ≥0), ConvexMeasureNs1910 n a → primeZmodDef_20 S n a (fun o => E₁ o α) ∈ ℒ :=
      fun α a ha => hmem α _ (Cone.abs_mem_lem_258 S ha)
    have core_arithmetic_prop_lem_2620 : ∀ φ, IsAbsZmodPropPred8 S n (IsZmodEqPred18 ρ₀ g φ) (fun o l => E₁ o (φ, l)) none ∈ ℒ := fun φ =>
      AnalyticZeroFree.core_arithmetic_mem_lem_430 h_step_hyp_57356 _ fun j => matrix_linear_exists_lem_288 (φ, j) _ (h_step_hyp_45138 (φ, Fin.rev j))
    have h_le_hyp_178 : ∀ α, (primeZmodDef_20 S n (wt ρ₀ α • g α) fun o => absZmodZmodDef_2 none (E₁ o) α) ∈ ℒ :=
      fun α => matrix_linear_exists_lem_288 (α.1, Fin.rev α.2) _ (h_step_hyp_45138 α)
    have hip : ∀ z ∈ ℒ, tensorLiouvilleDef_126 z (core_arithmetic_prop_lem_1546 Finset.univ fun φ => IsAbsZmodPropPred8 S n (IsZmodEqPred18 ρ₀ g φ) (fun o l => E₁ o (φ, l)) none) =
        tensorLiouvilleDef_126 z (core_arithmetic_prop_lem_1546 Finset.univ fun α => primeZmodDef_20 S n (wt ρ₀ α • g α) fun o => absZmodZmodDef_2 none (E₁ o) α) := by
      intro z hz
      rw [AnalyticZeroFree.sum_mem_lem_1902 h_step_hyp_57356 hz _ core_arithmetic_prop_lem_2620, AnalyticZeroFree.sum_mem_lem_1902 h_step_hyp_57356 hz _ h_le_hyp_178, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun φ _ => ?_
      rw [show IsAbsZmodPropPred8 S n (IsZmodEqPred18 ρ₀ g φ) (fun o l => E₁ o (φ, l)) none =
          core_arithmetic_prop_lem_1546 Finset.univ (fun j => primeZmodDef_20 S n (wt ρ₀ (φ, Fin.rev j) • g (φ, Fin.rev j)) fun o => E₁ o (φ, j)) from rfl,
        AnalyticZeroFree.sum_mem_lem_1902 h_step_hyp_57356 hz _ fun j => matrix_linear_exists_lem_288 (φ, j) _ (h_step_hyp_45138 (φ, Fin.rev j))]
      exact Fintype.sum_equiv Fin.revPerm _ _ fun j => by simp [absZmodZmodDef_2, wt]
    exact convex_measure_eq_lem_4748 (hip _ (AnalyticZeroFree.core_arithmetic_mem_lem_430 h_step_hyp_57356 _ core_arithmetic_prop_lem_2620)) (hip _ (AnalyticZeroFree.core_arithmetic_mem_lem_430 h_step_hyp_57356 _ h_le_hyp_178))
  | some u =>
    have hG := convex_measure_eq_of_zmod_lem_216 u h_step_hyp_23638
    obtain ⟨ℒ, h_step_hyp_57356, hmem, -⟩ := S.convex_measure_eq_zero_of_zmod_lem_32 (E := fun α o => absZmodZmodDef_2 (some u) (E₁ o) α) hG
    have matrix_linear_exists_lem_288 : ∀ α (a : ℕ → ℝ → ℝ≥0), ConvexMeasureNs1910 n a → primeZmodDef_20 S n a (fun o => absZmodZmodDef_2 (some u) (E₁ o) α) ∈ ℒ :=
      fun α a ha => hmem α _ (Cone.abs_mem_lem_258 S ha)
    have core_arithmetic_prop_lem_2620 : ∀ φ, IsAbsZmodPropPred8 S n (IsZmodEqPred18 ρ₀ g φ) (fun o l => E₁ o (φ, l)) (some u) ∈ ℒ := fun φ =>
      AnalyticZeroFree.core_arithmetic_mem_lem_430 h_step_hyp_57356 _ fun i => matrix_linear_exists_lem_288 (φ, i) _ (h_step_hyp_45138 (φ, i))
    have h_le_hyp_178 : ∀ α, (primeZmodDef_20 S n (wt ρ₀ α • g α) fun o => absZmodZmodDef_2 (some u) (E₁ o) α) ∈ ℒ :=
      fun α => matrix_linear_exists_lem_288 α _ (h_step_hyp_45138 α)
    have hip : ∀ z ∈ ℒ, tensorLiouvilleDef_126 z (core_arithmetic_prop_lem_1546 Finset.univ fun φ => IsAbsZmodPropPred8 S n (IsZmodEqPred18 ρ₀ g φ) (fun o l => E₁ o (φ, l)) (some u)) =
        tensorLiouvilleDef_126 z (core_arithmetic_prop_lem_1546 Finset.univ fun α => primeZmodDef_20 S n (wt ρ₀ α • g α) fun o => absZmodZmodDef_2 (some u) (E₁ o) α) := by
      intro z hz
      rw [AnalyticZeroFree.sum_mem_lem_1902 h_step_hyp_57356 hz _ core_arithmetic_prop_lem_2620, AnalyticZeroFree.sum_mem_lem_1902 h_step_hyp_57356 hz _ h_le_hyp_178, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun φ _ => ?_
      rw [show IsAbsZmodPropPred8 S n (IsZmodEqPred18 ρ₀ g φ) (fun o l => E₁ o (φ, l)) (some u) =
          core_arithmetic_prop_lem_1546 Finset.univ (fun i => primeZmodDef_20 S n (wt ρ₀ (φ, i) • g (φ, i)) fun o => absZmodZmodDef_2 (some u) (E₁ o) (φ, i)) from rfl]
      exact AnalyticZeroFree.sum_mem_lem_1902 h_step_hyp_57356 hz _ fun i => matrix_linear_exists_lem_288 (φ, i) _ (h_step_hyp_45138 (φ, i))
    exact convex_measure_eq_lem_4748 (hip _ (AnalyticZeroFree.core_arithmetic_mem_lem_430 h_step_hyp_57356 _ core_arithmetic_prop_lem_2620)) (hip _ (AnalyticZeroFree.core_arithmetic_mem_lem_430 h_step_hyp_57356 _ h_le_hyp_178))

end ArtinDedekindLSeries.Pair
