module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmetic2066

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 ConvexMeasureNs2026

variable {A : MatrixLinearNs110} (P : Nat.Primes)

section WittSubspaceWeightsNs4
open Polynomial
variable {K : Type} [Field K]

theorem core_arithmetic_eq_lem_16334 {q n e : ℕ} (h : q ≤ n ∨ e ≤ n) : trunc K q n * trunc K n e = trunc K q e := by
  ext i j
  simp only [Matrix.mul_apply, trunc]
  by_cases hij : (i : ℕ) = j
  · have hn : (i : ℕ) < n := by omega
    rw [Finset.sum_eq_single ⟨i, hn⟩]
    · simp [hij]
    · intro k _ hk
      have : (i : ℕ) ≠ k := fun h' => hk (Fin.ext h'.symm)
      simp [this]
    · simp
  · rw [if_neg hij]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : (i : ℕ) = k
    · have : (k : ℕ) ≠ j := fun h' => hij (hk.trans h')
      simp [this]
    · simp [hk]

theorem det_ne_zero_lem_110 (a : K) : matrixDef_26 (a : OnePoint K) = !![1, -a; 0, 1] := rfl

theorem coeff_eq_lem_812 (a : K) (e : ℕ) (i j : Fin e) :
    matrixDef_736 (matrixDef_26 (a : OnePoint K)) e i j = ((X - C a) ^ (j : ℕ)).coeff i := by
  rw [det_ne_zero_lem_110]
  simp [matrixDef_736, matrixMatrixDef_274, sub_eq_add_neg]

theorem convex_measure_eq_lem_6088 (a : K) (e : ℕ) :
    matrixDef_736 (matrixDef_26 (a : OnePoint K)) (e + 1) * trunc K (e + 1) e =
      trunc K (e + 1) e * matrixDef_736 (matrixDef_26 (a : OnePoint K)) e := by
  ext i j
  simp only [Matrix.mul_apply, trunc]
  rw [Finset.sum_eq_single (Fin.castSucc j)]
  · rw [coeff_eq_lem_812]
    by_cases hi : (i : ℕ) < e
    · rw [Finset.sum_eq_single ⟨i, hi⟩]
      · simp [coeff_eq_lem_812]
      · intro k _ hk
        have : (i : ℕ) ≠ k := fun h' => hk (Fin.ext h'.symm)
        simp [this]
      · simp
    · rw [Finset.sum_eq_zero]
      · simp only [Fin.coe_castSucc, if_true, mul_one]
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        calc ((X - C a) ^ (j : ℕ)).natDegree ≤ (j : ℕ) := by
              simpa using Polynomial.natDegree_pow_le_of_le (j : ℕ) (Polynomial.natDegree_X_sub_C_le a)
          _ < i := by omega
      · intro k _
        have : (i : ℕ) ≠ k := by omega
        simp [this]
  · intro k _ hk
    have : (k : ℕ) ≠ j := fun h' => hk (Fin.ext h')
    simp [this]
  · simp

theorem det_eq_lem_30 (s : OnePoint K) (e : ℕ) : IsUnit (matrixDef_736 (matrixDef_26 s) e).det :=
  isUnit_iff_ne_zero.2 (det_ne_zero_of_matrix_lem_50 (by rw [det_ne_zero_lem_108]; exact one_ne_zero) e)

theorem convex_measure_eq_lem_2216 (a : K) (q e : ℕ) :
    matrixMatrixDef_86 (matrixDef_26 (a : OnePoint K)) q (e + 1) * trunc K (e + 1) e = matrixMatrixDef_86 (matrixDef_26 (a : OnePoint K)) q e := by
  have h1 := det_eq_lem_30 (a : OnePoint K) (e + 1)
  have h0 := det_eq_lem_30 (a : OnePoint K) e
  have key : (matrixDef_736 (matrixDef_26 (a : OnePoint K)) (e + 1))⁻¹ * trunc K (e + 1) e =
      trunc K (e + 1) e * (matrixDef_736 (matrixDef_26 (a : OnePoint K)) e)⁻¹ := by
    calc (matrixDef_736 (matrixDef_26 (a : OnePoint K)) (e + 1))⁻¹ * trunc K (e + 1) e
        = (matrixDef_736 (matrixDef_26 (a : OnePoint K)) (e + 1))⁻¹ * trunc K (e + 1) e *
            (matrixDef_736 (matrixDef_26 (a : OnePoint K)) e * (matrixDef_736 (matrixDef_26 (a : OnePoint K)) e)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ h0, Matrix.mul_one]
      _ = (matrixDef_736 (matrixDef_26 (a : OnePoint K)) (e + 1))⁻¹ *
            (matrixDef_736 (matrixDef_26 (a : OnePoint K)) (e + 1) * trunc K (e + 1) e) *
            (matrixDef_736 (matrixDef_26 (a : OnePoint K)) e)⁻¹ := by
          rw [convex_measure_eq_lem_6088]; simp only [Matrix.mul_assoc]
      _ = trunc K (e + 1) e * (matrixDef_736 (matrixDef_26 (a : OnePoint K)) e)⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h1, Matrix.one_mul]
  unfold matrixMatrixDef_86
  rw [Matrix.mul_assoc, key, ← Matrix.mul_assoc, core_arithmetic_eq_lem_16334 (Or.inr (Nat.le_succ e))]

end WittSubspaceWeightsNs4

def convexMeasureDef_372 (v : ZMod P) : PrimeZmodPrimeStruct P := ((v.val : ℕ) : PrimeZmodPrimeStruct P)

def zmodZmodDef_76 (v : ZMod P) : OnePoint (PrimeZmodPrimeStruct P) := (convexMeasureDef_372 P v : OnePoint (PrimeZmodPrimeStruct P))

def zmodZmodDef_112 (𝔟 : MatrixLinearNs1896 A.M) (v : ZMod P) (q : ℕ) : (A.res P).M.Sub (Fin q) :=
  ⨆ e, (coreArithmeticDef_2066 P 𝔟 e).map (matrixMatrixDef_86 (matrixDef_26 (zmodZmodDef_76 P v)) q e)

def nat_deg_exists_lem (𝔟 : MatrixLinearNs1896 A.M) (v : ZMod P) (q : ℕ) : ℝ := q * 𝔟.artinGaloisDef_56 - ConvexMeasureNs826.matrixLinearDef_900 (zmodZmodDef_112 P 𝔟 v q)

theorem mono_zmod_eq_lem {K : Type} [Field K] (e : ℕ) : matrixDef_328 (0 : K) 1 e = trunc K (e + 1) e := by
  ext i j
  simp [matrixDef_328, trunc]

theorem mono_eq_of_zmod_lem (𝔟 : MatrixLinearNs1896 A.M) (v : ZMod P) (q : ℕ) :
    Monotone fun e => (coreArithmeticDef_2066 P 𝔟 e).map (matrixMatrixDef_86 (matrixDef_26 (zmodZmodDef_76 P v)) q e) := by
  refine monotone_nat_of_le_succ fun e => ?_
  have hmul := core_arithmetic_le_lem_3256 P 𝔟 0 1 e
  rw [mono_zmod_eq_lem] at hmul
  calc (coreArithmeticDef_2066 P 𝔟 e).map (matrixMatrixDef_86 (matrixDef_26 (zmodZmodDef_76 P v)) q e)
      = ((coreArithmeticDef_2066 P 𝔟 e).map (trunc (PrimeZmodPrimeStruct P) (e + 1) e)).map (matrixMatrixDef_86 (matrixDef_26 (zmodZmodDef_76 P v)) q (e + 1)) := by
        rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, zmodZmodDef_76, convex_measure_eq_lem_2216]
    _ ≤ (coreArithmeticDef_2066 P 𝔟 (e + 1)).map (matrixMatrixDef_86 (matrixDef_26 (zmodZmodDef_76 P v)) q (e + 1)) := CoreArithmeticNs170.Sub.matrix_le_lem_6 _ hmul

theorem convex_measure_eq_lem_1180 {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} (s : OnePoint K) (q e : ℕ) (S : M.Sub (Fin e)) :
    S.map (matrixMatrixDef_86 (matrixDef_26 s) q e) = (S.tensorLiouvilleDef_10 (matrixDef_736 (matrixDef_26 s) e)).map (trunc K q e) := by
  have hu := det_eq_lem_30 s e
  unfold matrixMatrixDef_86
  rw [← CoreArithmeticNs170.Sub.matrix_eq_lem_46, CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1352 (Matrix.nonsing_inv_mul _ hu) (Matrix.mul_nonsing_inv _ hu)]

theorem convex_measure_le_of_zmod_lem_164 {𝔟 : MatrixLinearNs1896 A.M} (h : 𝔟.ConvexMeasureNs128) (v : ZMod P) (q : ℕ) :
    zmodZmodDef_112 P 𝔟 v q ≤ (coreArithmeticDef_2102 P 𝔟).mvpoly_poly_ideal_eq_zero_lem_10 (matrixDef_26 (zmodZmodDef_76 P v)) q := by
  refine iSup_le fun e => ?_
  rw [convex_measure_eq_lem_1180]
  unfold MatrixLinearNs1896.mvpoly_poly_ideal_eq_zero_lem_10
  exact le_iSup_of_le e (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (CoreArithmeticNs170.Sub.matrix_le_lem_8 _ ((core_arithmetic_le_lem_3686 P h).2.2.2 e)))

theorem convex_measure_le_lem_3854 {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {ι : Type} [Fintype ι] {S T : M.Sub ι} (h : S ≤ T) :
    ConvexMeasureNs826.matrixLinearDef_900 S ≤ ConvexMeasureNs826.matrixLinearDef_900 T :=
  ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone h

theorem tendsto_eq_of_zmod_lem_4 (𝔟 : MatrixLinearNs1896 A.M) (v : ZMod P) (q : ℕ) :
    Filter.Tendsto (fun e => ConvexMeasureNs826.matrixLinearDef_900 (M := (A.res P).M) ((coreArithmeticDef_2066 P 𝔟 e).map (matrixMatrixDef_86 (matrixDef_26 (zmodZmodDef_76 P v)) q e)))
      Filter.atTop (nhds (ConvexMeasureNs826.matrixLinearDef_900 (zmodZmodDef_112 P 𝔟 v q))) := by
  have hmono := mono_eq_of_zmod_lem P 𝔟 v q
  have hle : ∀ e, (coreArithmeticDef_2066 P 𝔟 e).map (matrixMatrixDef_86 (matrixDef_26 (zmodZmodDef_76 P v)) q e) ≤ zmodZmodDef_112 P 𝔟 v q :=
    fun e => le_iSup (fun e => (coreArithmeticDef_2066 P 𝔟 e).map (matrixMatrixDef_86 (matrixDef_26 (zmodZmodDef_76 P v)) q e)) e
  obtain ⟨b, hb, ht⟩ := ConvexMeasureNs826.tendsto_exists_of_mono_lem_10 _ hmono ⟨ConvexMeasureNs826.matrixLinearDef_900 (zmodZmodDef_112 P 𝔟 v q), by
    rintro _ ⟨e, rfl⟩; exact convex_measure_le_lem_3854 (hle e)⟩
  have h1 : ConvexMeasureNs826.matrixLinearDef_900 (zmodZmodDef_112 P 𝔟 v q) ≤ ConvexMeasureNs826.matrixLinearDef_900 b := convex_measure_le_lem_3854 (iSup_le hb)
  have h2 : ConvexMeasureNs826.matrixLinearDef_900 b ≤ ConvexMeasureNs826.matrixLinearDef_900 (zmodZmodDef_112 P 𝔟 v q) :=
    le_of_tendsto' ht fun e => convex_measure_le_lem_3854 (hle e)
  rwa [le_antisymm h2 h1] at ht

theorem val_eq_zero_lem_16 {𝔟 : MatrixLinearNs1896 A.M} (h : 𝔟.ConvexMeasureNs128) (v : ZMod P) (q : ℕ) : 0 ≤ nat_deg_exists_lem P 𝔟 v q := by
  have hg : (matrixDef_26 (zmodZmodDef_76 P v)).det ≠ 0 := by rw [det_ne_zero_lem_108]; exact one_ne_zero
  have h1 := convex_measure_le_lem_3854 (convex_measure_le_of_zmod_lem_164 P h v q)
  rw [(coreArithmeticDef_2102 P 𝔟).convex_measure_eq_lem_3672 hg q, (core_arithmetic_le_lem_3686 P h).2.1] at h1
  unfold nat_deg_exists_lem
  linarith

theorem convex_measure_eq_of_zmod_lem_630 (𝔟 : MatrixLinearNs1896 A.M) (v : ZMod P) (q : ℕ) :
    (zmodZmodDef_112 P 𝔟 v (q + 1)).map (trunc (PrimeZmodPrimeStruct P) q (q + 1)) = zmodZmodDef_112 P 𝔟 v q := by
  unfold zmodZmodDef_112
  rw [ConvexMeasureNs826.matrix_linear_eq_of_matrix_lem_12]
  refine iSup_congr fun e => ?_
  rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46]
  unfold matrixMatrixDef_86
  rw [← Matrix.mul_assoc, core_arithmetic_eq_lem_16334 (Or.inl (Nat.le_succ q))]

theorem det_mono_ne_zero_lem {𝔟 : MatrixLinearNs1896 A.M} (h : 𝔟.ConvexMeasureNs128) (v : ZMod P) : Monotone fun q => nat_deg_exists_lem P 𝔟 v q := by
  have hg : (matrixDef_26 (zmodZmodDef_76 P v)).det ≠ 0 := by rw [det_ne_zero_lem_108]; exact one_ne_zero
  refine monotone_nat_of_le_succ fun q => ?_
  have hsplit := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (trunc (PrimeZmodPrimeStruct P) q (q + 1)) (zmodZmodDef_112 P 𝔟 v (q + 1))
  rw [convex_measure_eq_of_zmod_lem_630] at hsplit
  have matrix_eq_zero_lem_168 := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (trunc (PrimeZmodPrimeStruct P) q (q + 1)) ((coreArithmeticDef_2102 P 𝔟).mvpoly_poly_ideal_eq_zero_lem_10 (matrixDef_26 (zmodZmodDef_76 P v)) (q + 1))
  rw [(coreArithmeticDef_2102 P 𝔟).convex_measure_eq_lem_1282 hg (Nat.le_succ q), (coreArithmeticDef_2102 P 𝔟).convex_measure_eq_lem_3672 hg, (coreArithmeticDef_2102 P 𝔟).convex_measure_eq_lem_3672 hg,
    (core_arithmetic_le_lem_3686 P h).2.1] at matrix_eq_zero_lem_168
  have hk := convex_measure_le_lem_3854 (inf_le_inf_right (CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (trunc (PrimeZmodPrimeStruct P) q (q + 1)) ⊥) (convex_measure_le_of_zmod_lem_164 P h v (q + 1)))
  push_cast at matrix_eq_zero_lem_168
  show nat_deg_exists_lem P 𝔟 v q ≤ nat_deg_exists_lem P 𝔟 v (q + 1)
  unfold nat_deg_exists_lem
  push_cast
  linarith

theorem artin_galois_eq_lem_9078 : (A.res P).M.mass_2 = 1 := by
  have h1 : A.M.mass_2 = 1 := by rw [← ConvexMeasureNs826.sum_mem_lem_2074]; exact MatrixLinearNs370.convex_measure_eq_lem_2252 A
  show ConvexMeasureNs826.matrixLinearDef_900 (⊤ : (A.res P).M.Sub Unit) = 1
  rw [← A.witt_subspace_eq_of_prime_lem_12 P, A.convex_measure_eq_lem_6836 P]
  exact h1

theorem witt_subspace_eq_lem_2762 (e : ℕ) : A.red P (⊤ : A.M.Sub (Fin e)) = ⊤ := by
  have h1 : A.M.mass_2 = 1 := by rw [← ConvexMeasureNs826.sum_mem_lem_2074]; exact MatrixLinearNs370.convex_measure_eq_lem_2252 A
  refine eq_of_le_of_not_lt le_top fun hlt => ?_
  have h := ConvexMeasureNs826.tendsto_mono_exists_lem_2 hlt
  rw [A.convex_measure_eq_lem_6836 P, ConvexMeasureNs826.card_eq_lem_38, ConvexMeasureNs826.card_eq_lem_38, artin_galois_eq_lem_9078 P, h1] at h
  exact lt_irrefl _ h

theorem matrix_le_lem_152 (e : ℕ) : A.red P (⊥ : A.M.Sub (Fin e)) = ⊥ := by
  refine (eq_of_le_of_not_lt bot_le fun hlt => ?_).symm
  have h := ConvexMeasureNs826.tendsto_mono_exists_lem_2 hlt
  rw [A.convex_measure_eq_lem_6836 P, ConvexMeasureNs826.convex_measure_eq_zero_lem_754, ConvexMeasureNs826.convex_measure_eq_zero_lem_754] at h
  exact lt_irrefl _ h

theorem matrix_zmod_eq_zero_lem_6 {K : Type} [Field K] (q : ℕ) : trunc K q q = 1 := by
  ext i j
  simp [trunc, Matrix.one_apply, Fin.ext_iff]

theorem core_arithmetic_eq_zero_lem_884 (v : ZMod P) (q : ℕ) : nat_deg_exists_lem P (MatrixLinearNs1896.const (⊤ : A.M.Sub Unit)) v q = 0 := by
  have h1 : A.M.mass_2 = 1 := by rw [← ConvexMeasureNs826.sum_mem_lem_2074]; exact MatrixLinearNs370.convex_measure_eq_lem_2252 A
  have hF : coreArithmeticDef_2066 P (MatrixLinearNs1896.const (⊤ : A.M.Sub Unit)) q = ⊤ := by
    simp only [coreArithmeticDef_2066, MatrixLinearNs1896.convex_measure_eq_lem_7372, witt_subspace_eq_lem_2762]
  have matrix_eq_zero_lem_168 : zmodZmodDef_112 P (MatrixLinearNs1896.const (⊤ : A.M.Sub Unit)) v q = ⊤ := by
    refine top_unique (le_iSup_of_le q ?_)
    rw [hF, convex_measure_eq_lem_1180, CoreArithmeticNs170.Sub.matrix_mem_lem, matrix_zmod_eq_zero_lem_6, CoreArithmeticNs170.Sub.matrix_eq_lem]
  unfold nat_deg_exists_lem
  rw [matrix_eq_zero_lem_168, ConvexMeasureNs826.card_eq_lem_38, artin_galois_eq_lem_9078 P, MatrixLinearNs1896.convex_measure_eq_zero_lem_842, ConvexMeasureNs826.card_eq_lem_38, h1]
  simp

theorem core_arithmetic_eq_zero_lem_308 (v : ZMod P) (q : ℕ) : nat_deg_exists_lem P (MatrixLinearNs1896.const (⊥ : A.M.Sub Unit)) v q = 0 := by
  have matrix_eq_zero_lem_168 : zmodZmodDef_112 P (MatrixLinearNs1896.const (⊥ : A.M.Sub Unit)) v q = ⊥ :=
    iSup_eq_bot.2 fun e => by simp only [coreArithmeticDef_2066, MatrixLinearNs1896.convex_measure_eq_lem_694, matrix_le_lem_152, CoreArithmeticNs170.Sub.matrix_eq_lem_58]
  unfold nat_deg_exists_lem
  rw [matrix_eq_zero_lem_168, MatrixLinearNs1896.convex_measure_eq_zero_lem_842]
  simp [ConvexMeasureNs826.convex_measure_eq_zero_lem_754]

theorem integrable_eq_lem_6 (c : CoreArithmeticNs2430 A.M) (f : MatrixLinearNs1896 A.M → ℝ) (htop : f (MatrixLinearNs1896.const ⊤) = 0)
    (hbot : f (MatrixLinearNs1896.const ⊥) = 0) : MeasureTheory.Integrable fun a => f (c.step a) := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  have h_step_hyp_38428 : ∀ 𝔟 : MatrixLinearNs1896 A.M, 𝔟 ≤ MatrixLinearNs1896.const ⊤ := fun 𝔟 =>
    MatrixLinearNs1896.convex_measure_iff_lem.2 fun e => by rw [MatrixLinearNs1896.convex_measure_eq_lem_7372]; exact le_top
  have h_step_hyp_53572 : ∀ 𝔟 : MatrixLinearNs1896 A.M, MatrixLinearNs1896.const ⊥ ≤ 𝔟 := fun 𝔟 =>
    MatrixLinearNs1896.convex_measure_iff_lem.2 fun e => by rw [MatrixLinearNs1896.convex_measure_eq_lem_694]; exact bot_le
  have witt_subspace_eq_zero_lem_174 : ∀ a, a ∉ Set.Icc lo hi → f (c.step a) = 0 := by
    intro a ha
    rcases not_and_or.1 ha with h | h
    · have : c.step a = MatrixLinearNs1896.const ⊤ :=
        le_antisymm (h_step_hyp_38428 _) (hlo ▸ c.anti (le_of_lt (not_le.1 h)))
      rw [this, htop]
    · have : c.step a = MatrixLinearNs1896.const ⊥ :=
        le_antisymm (hhi ▸ c.anti (le_of_lt (not_le.1 h))) (h_step_hyp_53572 _)
      rw [this, hbot]
  have hmeas : Measurable fun a => f (c.step a) := by
    intro s _
    have hpre : (fun a => f (c.step a)) ⁻¹' s =
        ⋃ 𝔟 ∈ Set.range c.step ∩ f ⁻¹' s, c.step ⁻¹' {𝔟} := by
      ext a
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_range, Set.mem_singleton_iff,
        exists_prop]
      exact ⟨fun h => ⟨c.step a, ⟨⟨a, rfl⟩, h⟩, rfl⟩, fun ⟨_, ⟨_, h⟩, rfl⟩ => h⟩
    rw [hpre]
    refine Set.Finite.measurableSet_biUnion (c.fin.subset Set.inter_subset_left) fun 𝔟 _ => ?_
    refine Set.OrdConnected.measurableSet ⟨fun x hx y hy z hz => ?_⟩
    exact le_antisymm (hx ▸ c.anti hz.1) (hy ▸ c.anti hz.2)
  obtain ⟨C, hC⟩ := ((c.fin.image fun 𝔟 => |f 𝔟|).bddAbove)
  have hbound : ∀ a, |f (c.step a)| ≤ C := fun a => hC ⟨c.step a, ⟨a, rfl⟩, rfl⟩
  have hg : MeasureTheory.Integrable ((Set.Icc lo hi).indicator fun _ => C) :=
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  refine hg.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun a => ?_)
  by_cases ha : a ∈ Set.Icc lo hi
  · rw [Set.indicator_of_mem ha, Real.norm_eq_abs]
    exact hbound a
  · rw [Set.indicator_of_notMem ha, witt_subspace_eq_zero_lem_174 a ha, norm_zero]

def CoreArithmeticNs28 (c : CoreArithmeticNs2430 A.M) (v : ZMod P) (q : ℕ) : ℝ := ∫ a, nat_deg_exists_lem P (c.step a) v q

theorem integrable_eq_of_zmod_lem (c : CoreArithmeticNs2430 A.M) (v : ZMod P) (q : ℕ) :
    MeasureTheory.Integrable fun a => nat_deg_exists_lem P (c.step a) v q :=
  integrable_eq_lem_6 c (fun 𝔟 => nat_deg_exists_lem P 𝔟 v q) (core_arithmetic_eq_zero_lem_884 P v q) (core_arithmetic_eq_zero_lem_308 P v q)

theorem mono_zmod_le_lem (c : CoreArithmeticNs2430 A.M) (v : ZMod P) (q : ℕ) : 0 ≤ CoreArithmeticNs28 P c v q :=
  MeasureTheory.integral_nonneg fun a => val_eq_zero_lem_16 P (c.deg a) v q

theorem mono_eq_of_zmod_lem_2 (c : CoreArithmeticNs2430 A.M) (v : ZMod P) : Monotone fun q => CoreArithmeticNs28 P c v q := fun _ _ h_card_le_hyp_322 =>
  MeasureTheory.integral_mono (integrable_eq_of_zmod_lem P c v _) (integrable_eq_of_zmod_lem P c v _)
    fun a => det_mono_ne_zero_lem P (c.deg a) v h_card_le_hyp_322

end AnalyticZeroFree
