module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482ArtinGaloisMem
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.ConvexMeasure.MatrixLinearNs370OrderConvexMeasureLePart2
public import Proofs.ConvexMeasure.ConvexMeasureNs506ResConvexMeasureLePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticEqPart17
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegral
public import Proofs.ConvexMeasure.AnalyticZeroFreeFlatConvexMeasureEq
public import Proofs.CoreArithmetic.AnalyticZeroFreeAbs476

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1482

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ σ₁ σ₀ : Type} [Fintype σ] [DecidableEq σ] [Fintype σ₁]
  [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀] {q : σ → ℕ} [∀ α, NeZero (q α)]


private theorem convex_measure_eq_lem_7612 {Γ Δ Φ : Type} [Fintype Γ] [Fintype Δ] [Fintype Φ] (E : Γ ≃ Δ × Φ) :
    CoreArithmeticNs118 fun a => (E a).1 := by
  intro c
  have h1 : Nat.card {a // (E a).1 = c} = Nat.card {b : Δ × Φ // b.1 = c} :=
    Nat.card_congr (E.subtypeEquiv fun _ => Iff.rfl)
  have h2 : Nat.card {b : Δ × Φ // b.1 = c} = Fintype.card Φ := by
    rw [Nat.card_congr (⟨fun b => b.1.2, fun f => ⟨(c, f), rfl⟩, fun b => by
      obtain ⟨⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩, hb⟩ := b
      simp only at hb
      subst hb
      rfl, fun _ => rfl⟩ : {b : Δ × Φ // b.1 = c} ≃ Φ)]
    exact Nat.card_eq_fintype_card
  rw [h1, h2, Fintype.card_congr E, Fintype.card_prod, mul_comm]

private theorem convex_measure_eq_lem_5346 {Γ Δ Φ : Type} [Fintype Γ] [Fintype Δ] [Fintype Φ] (E : Γ ≃ Δ × Φ) :
    CoreArithmeticNs118 fun a => (E a).2 :=
  convex_measure_eq_lem_7612 (E.trans (Equiv.prodComm Δ Φ))

private theorem zmod_eq_of_bij_lem_2 {τ : Type} {Q q : τ → ℕ} (d : ∀ i, ZMod (q i)) :
    Function.Bijective fun a : (∀ i, ZMod (Q i)) => IsZmodZmodEqPred20 a d := by
  refine ⟨fun a b hab => funext fun i => ?_, fun b => ⟨fun i => b i - ((d i).val : ZMod (Q i)), ?_⟩⟩
  · have := congrFun hab i
    simpa [IsZmodZmodEqPred20] using this
  · funext i
    simp [IsZmodZmodEqPred20]

private theorem convex_measure_eq_lem_616 {σ σ₁ σ₀ : Type} [Fintype σ] [DecidableEq σ] [Fintype σ₁]
    [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀] (e : σ ≃ σ₁ ⊕ σ₀) {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    (A : towerBound → ∀ α, Γ α) (hA : MatrixLinearNs1134 A) (u : σ → w.A.M.F)
    (hu : ∀ α, ConvexMeasureConeNs2 (fun o => A o α) (u α) ∧ (u α).integrable_integral_eq_of_tendsto_lem = 0) :
    core_arithmetic_prop_lem_1546 Finset.univ u =
      core_arithmetic_prop_lem_1546 Finset.univ (fun i => u (e.symm (Sum.inl i))) ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ (fun j => u (e.symm (Sum.inr j))) := by
  obtain ⟨𝒦, h_step_hyp_13302, hmem, -⟩ := convex_measure_mem_lem_294 (W := w.A.toConvexMeasureNs210)
    ((convex_measure_iff_lem_316 (E := fun α o => A o α)).1 hA).2 (x := u) (fun α => ⟨convex_measure_eq_lem_3976 (hu α).2, (hu α).1⟩)
  rw [h_step_hyp_13302.core_arithmetic_eq_lem_23568 e.symm.toEmbedding hmem (fun a ha => absurd ⟨e a, by simp⟩ ha)]
  exact convex_measure_eq_lem_4132 h_step_hyp_13302 (u := u ∘ e.symm) (fun s => hmem _)

private theorem convex_measure_eq_of_zmod_lem_558 {τ : Type} [Fintype τ] [DecidableEq τ]
    {a : τ → ℕ → ℝ → ℝ≥0} {q₁ : τ → ℕ} [∀ i, NeZero (q₁ i)] {Q Q' : τ → ℕ} [∀ i, NeZero (Q i)] [∀ i, NeZero (Q' i)]
    (hQ : Q' = Q) (J' : ∀ i, w.ConvexMeasureNs1206 sc (Q' i) (a i)) (J : ∀ i, w.ConvexMeasureNs1206 sc (Q i) (a i))
    (matrix_eq_zero_lem_168 : ∀ i, HEq (J' i) (J i)) (y : ConvexMeasureNs1988 w (∀ i, ZMod (q₁ i))) {ε : ℝ}
    (h : Le IsZmodZmodEqPred20 (ConvexMeasureNs1988.coreArithmeticDef_34 fun i => (J' i).toArtinGaloisNs814.toConvexMeasureNs1988) y ε) :
    Le IsZmodZmodEqPred20 (ConvexMeasureNs1988.coreArithmeticDef_34 fun i => (J i).toArtinGaloisNs814.toConvexMeasureNs1988) y ε := by
  subst hQ
  have h_le_hyp_4674 : J' = J := funext fun i => eq_of_heq (matrix_eq_zero_lem_168 i)
  subst h_le_hyp_4674
  exact h

private theorem convex_measure_le_of_zmod_lem_146 {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.ConvexMeasureNs1206 sc q a)
    (ha : ∀ m μ, a m μ = 0) {X : towerBound → ZMod q} (hX : MatrixLinearNs1134 X) : norm_integral_eq_of_measurable_lem (J.Y X) ≤ sc.e := by
  obtain ⟨P, h_step_hyp_36616, hP⟩ := ConvexMeasureNs10.ConvexMeasureNs2124.exists sc.ω (J.names X hX) sc.abs_le_lem_196
  obtain ⟨E, hE⟩ := J.zmod_prop_of_prime_lem_20 w hX P h_step_hyp_36616
  have hd := hP E (ConvexMeasureNs634.mono hE (by linarith [sc.core_arithmetic_lt_lem_244]))
  have h7 := sc.ω.prop_fld_2172 P h_step_hyp_36616
  have hlo : sc.lo ≤ (P : ℝ) := (sc.computable_exists_lem_38 P h_step_hyp_36616).1
  have hc : norm_integral_eq_of_measurable_lem (w.cone_2 P sc.n a E) ^ 2 = sumIntegralDef sc.n a a := by
    rw [← convex_measure_eq_zero_lem_266, w.convex_measure_eq_of_prime_zmod_lem_30 P h7 J.convex_measure_eq_lem_2594 J.convex_measure_eq_lem_2594 (ConvexMeasureNs634.deriv_norm_eventually_lem hE), artin_galois_eq_of_prime_lem_82 w.matrix_linear_mem_lem_64 hlo J.supp J.supp]
  have h0 : sumIntegralDef sc.n a a = 0 := by
    have : a = fun _ _ => 0 := funext fun m => funext fun μ => ha m μ
    subst this
    simp [sumIntegralDef]
  have hc0 : norm_integral_eq_of_measurable_lem (w.cone_2 P sc.n a E) = 0 := by
    rw [h0] at hc
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hc
  have hxc : |norm_integral_eq_of_measurable_lem (J.Y X) - norm_integral_eq_of_measurable_lem (w.cone_2 P sc.n a E)| ≤ sc.e := by
    rw [← PlacedTensorLiouville.MatrixLinearNs110.convex_measure_eq_lem_3584 P (J.Y X)]
    exact (abs_dist_sub_le _ _ 0).trans hd
  rw [hc0, sub_zero] at hxc
  exact (le_abs_self _).trans hxc

private theorem sum_eq_lem_514 {τ : Type} [Fintype τ] [DecidableEq τ] {Γ : τ → Type} [∀ j, Fintype (Γ j)]
    (A : towerBound → ∀ j, Γ j) (hA : MatrixLinearNs1134 A) (u : τ → w.A.M.F)
    (hu : ∀ j, ConvexMeasureConeNs2 (fun o => A o j) (u j) ∧ (u j).integrable_integral_eq_of_tendsto_lem = 0) :
    dist (core_arithmetic_prop_lem_1546 Finset.univ u) 0 = √(∑ j, norm_integral_eq_of_measurable_lem (u j) ^ 2) := by
  have hI := ((convex_measure_iff_lem_316 (E := fun j o => A o j)).1 hA).2
  have h0 : ∀ j, (0 : w.A.M.F) ∈ absDef_476 w.A (fun o => A o j) := fun j => (core_arithmetic_mem_lem_642 w.A _).1
  have hd := (sum_eq_lem_1954 w.A hI (x := u) (x' := fun _ => 0) (fun j => ⟨(hu j).1, (hu j).2⟩) h0).1
  rw [convex_measure_eq_zero_lem_840 (fun _ _ => rfl)] at hd
  have hn : ∀ k, dist (u k) 0 = norm_integral_eq_of_measurable_lem (u k) := fun k => rfl
  simp only [hn] at hd
  rw [← hd, Real.sqrt_sq dist_nonneg]

def IsZmodPropPred4 (e : σ ≃ σ₁ ⊕ σ₀) (q : σ → ℕ) :
    (∀ α, ZMod (q α)) ≃ (∀ i, ZMod (q (e.symm (Sum.inl i)))) × (∀ j, ZMod (q (e.symm (Sum.inr j)))) :=
  (Equiv.piCongrLeft (fun α => ZMod (q α)) e.symm).symm.trans
    (Equiv.sumPiEquivProdPi fun s => ZMod (q (e.symm s)))

theorem zmod_eq_lem_900 (e : σ ≃ σ₁ ⊕ σ₀) :
    CoreArithmeticNs118 fun X : (∀ α, ZMod (q α)) => (IsZmodPropPred4 e q X).1 :=
  convex_measure_eq_lem_7612 (IsZmodPropPred4 e q)

omit [Fintype σ] [DecidableEq σ] [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀] in
private theorem convex_measure_eq_of_zmod_lem_542 (e : σ ≃ σ₁ ⊕ σ₀) (q : σ → ℕ) (X : ∀ α, ZMod (q α)) (i : σ₁) :
    (IsZmodPropPred4 e q X).1 i = X (e.symm (Sum.inl i)) := rfl

omit [Fintype σ] [DecidableEq σ] [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀] in
private theorem convex_measure_eq_of_zmod_lem_172 (e : σ ≃ σ₁ ⊕ σ₀) (q : σ → ℕ) (X : ∀ α, ZMod (q α)) (j : σ₀) :
    (IsZmodPropPred4 e q X).2 j = X (e.symm (Sum.inr j)) := rfl

def IsZmodZmodEqPred (e : σ ≃ σ₁ ⊕ σ₀) (y : ConvexMeasureNs1988 w (∀ i, ZMod (q (e.symm (Sum.inl i))))) : ConvexMeasureNs1988 w (∀ α, ZMod (q α)) :=
  tensorLiouvilleDef_10 (fun X => (IsZmodPropPred4 e q X).1) (zmod_eq_lem_900 e) y

def IsZmodZmodPropPred42 (e : σ ≃ σ₁ ⊕ σ₀) (y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))) :
    ConvexMeasureNs1988 w (∀ i, ZMod (q (e.symm (Sum.inl i)))) :=
  push (tensorLiouvilleDef_10 (IsZmodPropPred4 e q).symm (MatrixLinearNs370.convex_measure_eq_lem_4216 _) y)

variable {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ}

theorem convex_measure_prop_of_zmod_lem_254 (e : σ ≃ σ₁ ⊕ σ₀) (y : ConvexMeasureNs1988 w (∀ i, ZMod (q (e.symm (Sum.inl i)))))
    (hp0 : ∀ j m μ, p (e.symm (Sum.inr j)) m μ = 0)
    (hδ : 0 ≤ δ) (h : ArtinGaloisMemNs2 sc (fun i => p (e.symm (Sum.inl i))) y lo U δ) :
    ArtinGaloisMemNs2 sc p (IsZmodZmodEqPred e y) lo U (δ + 300 * sc.e) := by
  intro Q _ hQ hQl J
  have h1 := h (fun i => Q (e.symm (Sum.inl i))) (fun i => hQ _) (fun i => hQl _)
    (fun i => J (e.symm (Sum.inl i)))
  refine ⟨fun d => zmod_eq_of_bij_lem_2 d, fun A X h_log_hyp_334 => ?_⟩
  let E : (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) ≃ (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) :=
    { toFun := fun pr => (IsZmodZmodEqPred20 pr.1 pr.2, pr.2)
      invFun := fun pr => (fun α => pr.1 α - ((pr.2 α).val : ZMod (Q α)), pr.2)
      left_inv := fun pr => by ext <;> simp [IsZmodZmodEqPred20]
      right_inv := fun pr => by ext <;> simp [IsZmodZmodEqPred20] }
  let A' : towerBound → ∀ α, ZMod (Q α) := fun o => IsZmodZmodEqPred20 (A o) (X o)
  have hA : MatrixLinearNs1134 A := MatrixLinearNs1134.comp h_log_hyp_334 (convex_measure_eq_lem_7612 (Equiv.refl _))
  have hA' : MatrixLinearNs1134 A' := MatrixLinearNs1134.comp h_log_hyp_334 (convex_measure_eq_lem_7612 E)
  have val_fld_4958 : MatrixLinearNs1134 fun o => ((IsZmodPropPred4 e Q (A o)).1, (IsZmodPropPred4 e q (X o)).1) :=
    MatrixLinearNs1134.comp h_log_hyp_334 (convex_measure_eq_lem_7612
      (((IsZmodPropPred4 e Q).prodCongr (IsZmodPropPred4 e q)).trans (Equiv.prodProdProdComm _ _ _ _)))
  have core_arithmetic_eq_lem_3242 := h1.2 (fun o => (IsZmodPropPred4 e Q (A o)).1) (fun o => (IsZmodPropPred4 e q (X o)).1) val_fld_4958
  have h_step_hyp_34548 := ((convex_measure_iff_lem_316 (E := fun α o => A o α)).1 hA).1
  have h_card_le_hyp_50 := ((convex_measure_iff_lem_316 (E := fun α o => A' o α)).1 hA').1
  have hsA := convex_measure_eq_lem_616 e A hA (fun α => (J α).Y (fun o => A o α))
    (fun α => ⟨(J α).fix _ (h_step_hyp_34548 α), (J α).mean _ (h_step_hyp_34548 α)⟩)
  have h_step_hyp_57362 := convex_measure_eq_lem_616 e A' hA' (fun α => (J α).Y (fun o => A' o α))
    (fun α => ⟨(J α).fix _ (h_card_le_hyp_50 α), (J α).mean _ (h_card_le_hyp_50 α)⟩)
  have witt_subspace_eq_zero_lem_174 : ∀ B : towerBound → ∀ α, ZMod (Q α), MatrixLinearNs1134 B →
      dist (core_arithmetic_prop_lem_1546 Finset.univ fun j => (J (e.symm (Sum.inr j))).Y (fun o => B o (e.symm (Sum.inr j)))) 0 ≤
        sc.e * √(Fintype.card σ₀) := by
    intro B hB
    have hB0 : MatrixLinearNs1134 fun o => (IsZmodPropPred4 e Q (B o)).2 := MatrixLinearNs1134.comp hB (convex_measure_eq_lem_5346 (IsZmodPropPred4 e Q))
    have h_eq_hyp_8042 := ((convex_measure_iff_lem_316 (E := fun j o => (IsZmodPropPred4 e Q (B o)).2 j)).1 hB0).1
    rw [sum_eq_lem_514 (fun o => (IsZmodPropPred4 e Q (B o)).2) hB0
      (fun j => (J (e.symm (Sum.inr j))).Y (fun o => B o (e.symm (Sum.inr j))))
      (fun j => ⟨(J _).fix _ (h_eq_hyp_8042 j), (J _).mean _ (h_eq_hyp_8042 j)⟩)]
    have hle : ∑ j, norm_integral_eq_of_measurable_lem ((J (e.symm (Sum.inr j))).Y (fun o => B o (e.symm (Sum.inr j)))) ^ 2 ≤
        (sc.e * √(Fintype.card σ₀)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      calc ∑ j, norm_integral_eq_of_measurable_lem ((J (e.symm (Sum.inr j))).Y (fun o => B o (e.symm (Sum.inr j)))) ^ 2
          ≤ ∑ _j : σ₀, sc.e ^ 2 := Finset.sum_le_sum fun j _ =>
            pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_le_of_zmod_lem_146 (J _) (hp0 j) (h_eq_hyp_8042 j)) 2
        _ = sc.e ^ 2 * Fintype.card σ₀ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    exact (Real.sqrt_le_sqrt hle).trans (Real.sqrt_sq (mul_nonneg sc.polynomial_rings_lt_lem_40.le (Real.sqrt_nonneg _))).le
  have hz := witt_subspace_eq_zero_lem_174 A hA
  have hz' := witt_subspace_eq_zero_lem_174 A' hA'
  show dist (core_arithmetic_prop_lem_1546 Finset.univ (fun α => (J α).Y (fun o => A o α)) ⊞₂ y.Y _)
    (core_arithmetic_prop_lem_1546 Finset.univ (fun α => (J α).Y (fun o => A' o α)) ⊞₂ y.Y _) ≤ _
  rw [hsA, h_step_hyp_57362]
  set Y := y.Y fun o => (IsZmodPropPred4 e q (X o)).1
  set P₁ := core_arithmetic_prop_lem_1546 Finset.univ fun i => (J (e.symm (Sum.inl i))).Y (fun o => A o (e.symm (Sum.inl i)))
  set P₁' := core_arithmetic_prop_lem_1546 Finset.univ fun i => (J (e.symm (Sum.inl i))).Y (fun o => A' o (e.symm (Sum.inl i)))
  set P₀ := core_arithmetic_prop_lem_1546 Finset.univ fun j => (J (e.symm (Sum.inr j))).Y (fun o => A o (e.symm (Sum.inr j)))
  set h_eq_hyp_2252 := core_arithmetic_prop_lem_1546 Finset.univ fun j => (J (e.symm (Sum.inr j))).Y (fun o => A' o (e.symm (Sum.inr j)))
  have h_le_hyp_13298 : dist (P₁ ⊞₂ Y) (P₁' ⊞₂ Y) ≤ δ * √(Fintype.card σ₁) := core_arithmetic_eq_lem_3242
  have core_arithmetic_exists_lem_630 : ∀ a b : w.A.M.F, dist ((a ⊞₂ b) ⊞₂ Y) (a ⊞₂ Y) ≤ dist b 0 := fun a b => by
    refine (ConvexMeasureNs1908.convex_measure_le_lem_2110 _ _ _).trans ?_
    calc dist (a ⊞₂ b) a = dist (a ⊞₂ b) (a ⊞₂ 0) := by rw [convex_measure_eq_lem_2852]
      _ ≤ dist b 0 := ConvexMeasureNs506.convex_measure_le_lem_2110 _ _ _
  have h_eq_hyp_6180 : dist ((P₁ ⊞₂ P₀) ⊞₂ Y) ((P₁' ⊞₂ h_eq_hyp_2252) ⊞₂ Y) ≤
      sc.e * √(Fintype.card σ₀) + δ * √(Fintype.card σ₁) + sc.e * √(Fintype.card σ₀) := by
    calc _ ≤ dist ((P₁ ⊞₂ P₀) ⊞₂ Y) (P₁ ⊞₂ Y) + dist (P₁ ⊞₂ Y) (P₁' ⊞₂ Y) + dist (P₁' ⊞₂ Y) ((P₁' ⊞₂ h_eq_hyp_2252) ⊞₂ Y) :=
          dist_triangle4 _ _ _ _
      _ ≤ _ := by
        gcongr
        · exact (core_arithmetic_exists_lem_630 _ _).trans hz
        · rw [dist_comm]; exact (core_arithmetic_exists_lem_630 _ _).trans hz'
  refine h_eq_hyp_6180.trans ?_
  have hcard : Fintype.card σ = Fintype.card σ₁ + Fintype.card σ₀ := by
    rw [Fintype.card_congr e, Fintype.card_sum]
  have h0 : √(Fintype.card σ₀ : ℝ) ≤ √(Fintype.card σ) :=
    Real.sqrt_le_sqrt (by rw [hcard]; push_cast; linarith [(Nat.cast_nonneg (Fintype.card σ₁) : (0 : ℝ) ≤ _)])
  have h_eq_hyp_8490 : √(Fintype.card σ₁ : ℝ) ≤ √(Fintype.card σ) :=
    Real.sqrt_le_sqrt (by rw [hcard]; push_cast; linarith [(Nat.cast_nonneg (Fintype.card σ₀) : (0 : ℝ) ≤ _)])
  have he := sc.polynomial_rings_lt_lem_40
  have hsq : 0 ≤ √(Fintype.card σ : ℝ) := Real.sqrt_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left h_eq_hyp_8490 hδ, mul_le_mul_of_nonneg_left h0 he.le]

theorem card_eq_of_log_zmod_lem (e : σ ≃ σ₁ ⊕ σ₀) (y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))) {Q₀ : σ₀ → ℕ} [∀ j, NeZero (Q₀ j)]
    (h_step_hyp_43780 : ∀ j, (q (e.symm (Sum.inr j)) : ℝ) * sc.T ^ 10 ≤ Q₀ j)
    (h_log_le_hyp_734 : ∀ j, lo ≤ Real.log (Q₀ j) ∧ Real.log (Q₀ j) ≤ U)
    (h_step_hyp_50386 : ∀ j, w.ConvexMeasureNs1206 sc (Q₀ j) (p (e.symm (Sum.inr j)))) (h : ArtinGaloisMemNs2 sc p y lo U δ) :
    ArtinGaloisMemNs2 sc (fun i => p (e.symm (Sum.inl i))) (IsZmodZmodPropPred42 e y) lo U
      (δ * √((Fintype.card σ : ℝ) / Fintype.card σ₁)) := by
  intro Q₁ _ hQ₁ h_step_hyp_52498 J₁
  by_cases hc : Fintype.card σ₁ = 0
  · have : IsEmpty σ₁ := Fintype.card_eq_zero_iff.1 hc
    refine ⟨fun d => zmod_eq_of_bij_lem_2 d, fun A X _ => ?_⟩
    have h_log_hyp_334 : (fun o => IsZmodZmodEqPred20 (A o) (X o)) = A := funext fun o => funext fun i => isEmptyElim i
    rw [h_log_hyp_334, dist_self, hc]
    simp
  have hc0 : (0 : ℝ) < Fintype.card σ₁ := by exact_mod_cast Nat.pos_of_ne_zero hc
  have hS : ∀ s, NeZero (Sum.elim Q₁ Q₀ s) := fun s => by cases s <;> dsimp only [Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  let Q : σ → ℕ := fun α => Sum.elim Q₁ Q₀ (e α)
  have h_step_hyp_5334 : ∀ α, NeZero (Q α) := fun α => hS (e α)
  let K : ∀ s, w.ConvexMeasureNs1206 sc (Sum.elim Q₁ Q₀ s) (p (e.symm s)) := fun s =>
    Sum.rec (motive := fun s => w.ConvexMeasureNs1206 sc (Sum.elim Q₁ Q₀ s) (p (e.symm s))) (fun i => J₁ i) (fun j => h_step_hyp_50386 j) s
  let J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (p α) := fun α =>
    cast (congrArg (fun b => w.ConvexMeasureNs1206 sc (Q α) b) (congrArg p (e.symm_apply_apply α))) (K (e α))
  have hJK : ∀ α, HEq (J α) (K (e α)) := fun α => cast_heq _ _
  have h_le_hyp_532 : ∀ s, (q (e.symm s) : ℝ) * sc.T ^ 10 ≤ ((Sum.elim Q₁ Q₀ s : ℕ) : ℝ) := by
    intro s; cases s with
    | inl i => exact hQ₁ i
    | inr j => exact h_step_hyp_43780 j
  have hsL : ∀ s, lo ≤ Real.log ((Sum.elim Q₁ Q₀ s : ℕ) : ℝ) ∧ Real.log ((Sum.elim Q₁ Q₀ s : ℕ) : ℝ) ≤ U := by
    intro s; cases s with
    | inl i => exact h_step_hyp_52498 i
    | inr j => exact h_log_le_hyp_734 j
  have hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α := fun α => by
    have := h_le_hyp_532 (e α); rwa [e.symm_apply_apply] at this
  have hQl : ∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U := fun α => hsL (e α)
  have h_step_hyp_41426 := h Q hQ hQl J
  have h2 := convex_measure_eq_lem_6596 h_step_hyp_41426 (MatrixLinearNs370.convex_measure_eq_lem_4216 (IsZmodPropPred4 e q).symm)
  have h3 := convex_measure_eq_lem_4032 h2 (IsZmodPropPred4 e Q).symm
  have hfst : ∀ (pr : (∀ i, ZMod (Q (e.symm (Sum.inl i)))) × (∀ j, ZMod (Q (e.symm (Sum.inr j)))))
      (d : (∀ i, ZMod (q (e.symm (Sum.inl i)))) × (∀ j, ZMod (q (e.symm (Sum.inr j))))),
      ((IsZmodPropPred4 e Q).symm.symm (IsZmodZmodEqPred20 ((IsZmodPropPred4 e Q).symm pr) ((IsZmodPropPred4 e q).symm d))).1 =
        IsZmodZmodEqPred20 pr.1 d.1 := by
    intro pr d
    funext i
    have h1 : (IsZmodPropPred4 e Q).symm pr (e.symm (Sum.inl i)) = pr.1 i :=
      congrArg (fun z => z.1 i) ((IsZmodPropPred4 e Q).apply_symm_apply pr)
    have h2 : (IsZmodPropPred4 e q).symm d (e.symm (Sum.inl i)) = d.1 i :=
      congrArg (fun z => z.1 i) ((IsZmodPropPred4 e q).apply_symm_apply d)
    show (IsZmodPropPred4 e Q).symm pr (e.symm (Sum.inl i)) +
      (((IsZmodPropPred4 e q).symm d (e.symm (Sum.inl i))).val : ZMod (Q (e.symm (Sum.inl i)))) = _
    rw [h1, h2]
    rfl
  have h4 := convex_measure_prop_of_bij_lem_10 (h_step_hyp_41042 := fun (a : ∀ i, ZMod (Q (e.symm (Sum.inl i))))
    (d : (∀ i, ZMod (q (e.symm (Sum.inl i)))) × (∀ j, ZMod (q (e.symm (Sum.inr j))))) => IsZmodZmodEqPred20 a d.1)
    (fun d => zmod_eq_of_bij_lem_2 d.1) hfst h3
  have h5 := convex_measure_prop_lem_1648 (h_step_hyp_41042 := IsZmodZmodEqPred20) (fun _ _ => rfl) h4
  have hn : MatrixLinearExpansionNs (push (tensorLiouvilleDef_10 (IsZmodPropPred4 e Q).symm (PolynomialRingsNs52.convex_measure_eq_lem_4216 (IsZmodPropPred4 e Q).symm)
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)))
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun i => (J (e.symm (Sum.inl i))).toArtinGaloisNs814.toConvexMeasureNs1988) 0 := by
    intro X₁ hX₁
    obtain ⟨V, hV, h_witt_ne_hyp⟩ := sum_eq_zero_of_submodule_card_lem (∀ j, ZMod (Q (e.symm (Sum.inr j)))) hX₁.1
    have hp : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X₁ V) :=
      MatrixLinearNs1134.comp (convex_measure_iff_lem_102.2 ⟨hV, hX₁, h_witt_ne_hyp⟩) (MatrixLinearNs370.convex_measure_eq_lem_4216 (Equiv.prodComm _ _))
    rw [matrix_linear_eq_lem_12342 _ X₁ V hp]
    let A : towerBound → ∀ α, ZMod (Q α) := fun o => (IsZmodPropPred4 e Q).symm (X₁ o, V o)
    have hA : MatrixLinearNs1134 A := MatrixLinearNs1134.comp hp (MatrixLinearNs370.convex_measure_eq_lem_4216 (IsZmodPropPred4 e Q).symm)
    have h_step_hyp_34548 := ((convex_measure_iff_lem_316 (E := fun α o => A o α)).1 hA).1
    have hsplit := convex_measure_eq_lem_616 e A hA (fun α => (J α).Y (fun o => A o α))
      (fun α => ⟨(J α).fix _ (h_step_hyp_34548 α), (J α).mean _ (h_step_hyp_34548 α)⟩)
    have hA1 : ∀ i, (fun o => A o (e.symm (Sum.inl i))) = fun o => X₁ o i := fun i => funext fun o =>
      congrArg (fun z => z.1 i) ((IsZmodPropPred4 e Q).apply_symm_apply (X₁ o, V o))
    have h_ne_zero_hyp_1368 : ∀ j, (fun o => A o (e.symm (Sum.inr j))) = fun o => V o j := fun j => funext fun o =>
      congrArg (fun z => z.2 j) ((IsZmodPropPred4 e Q).apply_symm_apply (X₁ o, V o))
    simp only [hA1, h_ne_zero_hyp_1368] at hsplit
    have hY : (tensorLiouvilleDef_10 (IsZmodPropPred4 e Q).symm (PolynomialRingsNs52.convex_measure_eq_lem_4216 (IsZmodPropPred4 e Q).symm)
        (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)).Y (mvpoly_poly_eq_lem_28 X₁ V) =
        core_arithmetic_prop_lem_1546 Finset.univ (fun α => (J α).Y (fun o => A o α)) := rfl
    rw [hY, hsplit]
    set P₁ := core_arithmetic_prop_lem_1546 Finset.univ fun i => (J (e.symm (Sum.inl i))).Y fun o => X₁ o i with hP₁
    set P₀ := core_arithmetic_prop_lem_1546 Finset.univ fun j => (J (e.symm (Sum.inr j))).Y fun o => V o j with hP₀
    have h_step_hyp_19546 : P₁ = (ConvexMeasureNs1988.coreArithmeticDef_34 fun i => (J (e.symm (Sum.inl i))).toArtinGaloisNs814.toConvexMeasureNs1988).Y X₁ := rfl
    have h_step_hyp_15626 : P₀ = (ConvexMeasureNs1988.coreArithmeticDef_34 fun j => (J (e.symm (Sum.inr j))).toArtinGaloisNs814.toConvexMeasureNs1988).Y V := rfl
    have h_step_hyp_26996 : ConvexMeasureConeNs2 X₁ P₁ := h_step_hyp_19546 ▸ (ConvexMeasureNs1988.coreArithmeticDef_34 fun i => (J (e.symm (Sum.inl i))).toArtinGaloisNs814.toConvexMeasureNs1988).fix X₁ hX₁
    have h_step_hyp_27854 : ConvexMeasureConeNs2 V P₀ := h_step_hyp_15626 ▸ (ConvexMeasureNs1988.coreArithmeticDef_34 fun j => (J (e.symm (Sum.inr j))).toArtinGaloisNs814.toConvexMeasureNs1988).fix V hV
    have h_step_hyp_28456 : P₀.integrable_integral_eq_of_tendsto_lem = 0 := h_step_hyp_15626 ▸ (ConvexMeasureNs1988.coreArithmeticDef_34 fun j => (J (e.symm (Sum.inr j))).toArtinGaloisNs814.toConvexMeasureNs1988).mean V hV
    rw [convex_measure_eq_lem_5090, convex_measure_eq_lem_982 h_witt_ne_hyp (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 X₁) (convex_measure_eq_lem_3976 h_step_hyp_28456) h_step_hyp_27854 h_step_hyp_26996,
      ConvexMeasureNs506.convex_measure_le_lem_3762 h_step_hyp_26996, ← h_step_hyp_19546, dist_self]
  have core_arithmetic_eq_lem_23628 := polynomial_rings_prop_lem_1776 (convex_measure_prop_lem_472 h5 hn) (le_of_eq (by ring : δ * √(Fintype.card σ) + 2 * 0 = δ * √(Fintype.card σ)))
  have hfin : δ * √(Fintype.card σ) = δ * √((Fintype.card σ : ℝ) / Fintype.card σ₁) * √(Fintype.card σ₁) := by
    rw [mul_assoc, ← Real.sqrt_mul (div_nonneg (Nat.cast_nonneg _) hc0.le), div_mul_cancel₀ _ hc0.ne']
  rw [← hfin]
  have hQe : (fun i => Q (e.symm (Sum.inl i))) = Q₁ := funext fun i => by
    show Sum.elim Q₁ Q₀ (e (e.symm (Sum.inl i))) = Q₁ i
    rw [e.apply_symm_apply]; rfl
  refine convex_measure_eq_of_zmod_lem_558 (q₁ := fun i => q (e.symm (Sum.inl i))) hQe (fun i => J (e.symm (Sum.inl i))) J₁
    (fun i => ?_) (IsZmodZmodPropPred42 e y) core_arithmetic_eq_lem_23628
  refine (hJK _).trans ?_
  exact congr_arg_heq K (e.apply_symm_apply (Sum.inl i))

end ArtinDedekindLSeries.ConvexMeasureNs1482
