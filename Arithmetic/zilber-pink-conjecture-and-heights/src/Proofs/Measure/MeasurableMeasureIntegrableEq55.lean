module

public import Proofs.Matrix.MatrixNnreal3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 aux_sym_10033

variable {A : aux_sym_279} (P : Nat.Primes)

section AuxNs5246
open Polynomial
variable {K : Type} [Field K]

theorem aux_eq_lem_10539 {q n e : ℕ} (h : q ≤ n ∨ e ≤ n) : trunc K q n * trunc K n e = trunc K q e := by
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

theorem aux_eq_lem_9460 (a : K) : aux_sym_439 (a : OnePoint K) = !![1, -a; 0, 1] := rfl

theorem coeff_eq_lem_156 (a : K) (e : ℕ) (i j : Fin e) :
    matrixDef_277 (aux_sym_439 (a : OnePoint K)) e i j = ((X - C a) ^ (j : ℕ)).coeff i := by
  rw [aux_eq_lem_9460]
  simp [matrixDef_277, polyMatrixDef_9, sub_eq_add_neg]

theorem aux_lem_26671 (a : K) (e : ℕ) :
    matrixDef_277 (aux_sym_439 (a : OnePoint K)) (e + 1) * trunc K (e + 1) e =
      trunc K (e + 1) e * matrixDef_277 (aux_sym_439 (a : OnePoint K)) e := by
  ext i j
  simp only [Matrix.mul_apply, trunc]
  rw [Finset.sum_eq_single (Fin.castSucc j)]
  · rw [coeff_eq_lem_156]
    by_cases hi : (i : ℕ) < e
    · rw [Finset.sum_eq_single ⟨i, hi⟩]
      · simp [coeff_eq_lem_156]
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

theorem det_lem_8 (s : OnePoint K) (e : ℕ) : IsUnit (matrixDef_277 (aux_sym_439 s) e).det :=
  isUnit_iff_ne_zero.2 (det_ne_zero_of_matrix_lem_22 (by rw [det_eq_lem_43]; exact one_ne_zero) e)

theorem aux_eq_lem_4861 (a : K) (q e : ℕ) :
    matrixDef_76 (aux_sym_439 (a : OnePoint K)) q (e + 1) * trunc K (e + 1) e = matrixDef_76 (aux_sym_439 (a : OnePoint K)) q e := by
  have h1 := det_lem_8 (a : OnePoint K) (e + 1)
  have h0 := det_lem_8 (a : OnePoint K) e
  have key : (matrixDef_277 (aux_sym_439 (a : OnePoint K)) (e + 1))⁻¹ * trunc K (e + 1) e =
      trunc K (e + 1) e * (matrixDef_277 (aux_sym_439 (a : OnePoint K)) e)⁻¹ := by
    calc (matrixDef_277 (aux_sym_439 (a : OnePoint K)) (e + 1))⁻¹ * trunc K (e + 1) e
        = (matrixDef_277 (aux_sym_439 (a : OnePoint K)) (e + 1))⁻¹ * trunc K (e + 1) e *
            (matrixDef_277 (aux_sym_439 (a : OnePoint K)) e * (matrixDef_277 (aux_sym_439 (a : OnePoint K)) e)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ h0, Matrix.mul_one]
      _ = (matrixDef_277 (aux_sym_439 (a : OnePoint K)) (e + 1))⁻¹ *
            (matrixDef_277 (aux_sym_439 (a : OnePoint K)) (e + 1) * trunc K (e + 1) e) *
            (matrixDef_277 (aux_sym_439 (a : OnePoint K)) e)⁻¹ := by
          rw [aux_lem_26671]; simp only [Matrix.mul_assoc]
      _ = trunc K (e + 1) e * (matrixDef_277 (aux_sym_439 (a : OnePoint K)) e)⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h1, Matrix.one_mul]
  unfold matrixDef_76
  rw [Matrix.mul_assoc, key, ← Matrix.mul_assoc, aux_eq_lem_10539 (Or.inr (Nat.le_succ e))]

end AuxNs5246

def aux_sym_4640 (v : ZMod P) : aux_sym_7243 P := ((v.val : ℕ) : aux_sym_7243 P)

def aux_sym_2053 (v : ZMod P) : OnePoint (aux_sym_7243 P) := (aux_sym_4640 P v : OnePoint (aux_sym_7243 P))

def aux_sym_3935 (𝔟 : AuxNs4727 A.M) (v : ZMod P) (q : ℕ) : (A.res P).M.Sub (Fin q) :=
  ⨆ e, (auxDef_9907 P 𝔟 e).map (matrixDef_76 (aux_sym_439 (aux_sym_2053 P v)) q e)

def aux_sym_61 (𝔟 : AuxNs4727 A.M) (v : ZMod P) (q : ℕ) : ℝ := q * 𝔟.aux_sym_332 - aux_sym_3844.aux_sym_6360 (aux_sym_3935 P 𝔟 v q)

theorem aux_eq_lem_6302 {K : Type} [Field K] (e : ℕ) : auxDef_4167 (0 : K) 1 e = trunc K (e + 1) e := by
  ext i j
  simp [auxDef_4167, trunc]

theorem aux_mono_lem_11 (𝔟 : AuxNs4727 A.M) (v : ZMod P) (q : ℕ) :
    Monotone fun e => (auxDef_9907 P 𝔟 e).map (matrixDef_76 (aux_sym_439 (aux_sym_2053 P v)) q e) := by
  refine monotone_nat_of_le_succ fun e => ?_
  have hmul := aux_lem_15767 P 𝔟 0 1 e
  rw [aux_eq_lem_6302] at hmul
  calc (auxDef_9907 P 𝔟 e).map (matrixDef_76 (aux_sym_439 (aux_sym_2053 P v)) q e)
      = ((auxDef_9907 P 𝔟 e).map (trunc (aux_sym_7243 P) (e + 1) e)).map (matrixDef_76 (aux_sym_439 (aux_sym_2053 P v)) q (e + 1)) := by
        rw [AuxStruct26.Sub.aux_eq_lem_195, aux_sym_2053, aux_eq_lem_4861]
    _ ≤ (auxDef_9907 P 𝔟 (e + 1)).map (matrixDef_76 (aux_sym_439 (aux_sym_2053 P v)) q (e + 1)) := AuxStruct26.Sub.aux_lem_91 _ hmul

theorem aux_eq_lem_2562 {K : Type} [Field K] {M : aux_sym_3844.{0} K} (s : OnePoint K) (q e : ℕ) (S : M.Sub (Fin e)) :
    S.map (matrixDef_76 (aux_sym_439 s) q e) = (S.aux_sym_254 (matrixDef_277 (aux_sym_439 s) e)).map (trunc K q e) := by
  have hu := det_lem_8 s e
  unfold matrixDef_76
  rw [← AuxStruct26.Sub.aux_eq_lem_195, AuxStruct26.Sub.eq_of_matrix_lem_882 (Matrix.nonsing_inv_mul _ hu) (Matrix.mul_nonsing_inv _ hu)]

theorem aux_le_lem_9788 {𝔟 : AuxNs4727 A.M} (h : 𝔟.AuxNs586) (v : ZMod P) (q : ℕ) :
    aux_sym_3935 P 𝔟 v q ≤ (auxDef_10034 P 𝔟).aux_sym_3864 (aux_sym_439 (aux_sym_2053 P v)) q := by
  refine iSup_le fun e => ?_
  rw [aux_eq_lem_2562]
  unfold AuxNs4727.aux_sym_3864
  exact le_iSup_of_le e (AuxStruct26.Sub.aux_lem_91 _ (AuxStruct26.Sub.aux_lem_427 _ ((aux_le_lem_5633 P h).2.2.2 e)))

theorem aux_sym_9721 {K : Type} [Field K] {M : aux_sym_3844.{0} K} {ι : Type} [Fintype ι] {S T : M.Sub ι} (h : S ≤ T) :
    aux_sym_3844.aux_sym_6360 S ≤ aux_sym_3844.aux_sym_6360 T :=
  aux_sym_3844.aux_sym_4351.monotone h

theorem tendsto_nhds_lem_156 (𝔟 : AuxNs4727 A.M) (v : ZMod P) (q : ℕ) :
    Filter.Tendsto (fun e => aux_sym_3844.aux_sym_6360 (M := (A.res P).M) ((auxDef_9907 P 𝔟 e).map (matrixDef_76 (aux_sym_439 (aux_sym_2053 P v)) q e)))
      Filter.atTop (nhds (aux_sym_3844.aux_sym_6360 (aux_sym_3935 P 𝔟 v q))) := by
  have hmono := aux_mono_lem_11 P 𝔟 v q
  have hle : ∀ e, (auxDef_9907 P 𝔟 e).map (matrixDef_76 (aux_sym_439 (aux_sym_2053 P v)) q e) ≤ aux_sym_3935 P 𝔟 v q :=
    fun e => le_iSup (fun e => (auxDef_9907 P 𝔟 e).map (matrixDef_76 (aux_sym_439 (aux_sym_2053 P v)) q e)) e
  obtain ⟨b, hb, ht⟩ := aux_sym_3844.tendsto_nhds_le_lem_26 _ hmono ⟨aux_sym_3844.aux_sym_6360 (aux_sym_3935 P 𝔟 v q), by
    rintro _ ⟨e, rfl⟩; exact aux_sym_9721 (hle e)⟩
  have h1 : aux_sym_3844.aux_sym_6360 (aux_sym_3935 P 𝔟 v q) ≤ aux_sym_3844.aux_sym_6360 b := aux_sym_9721 (iSup_le hb)
  have h2 : aux_sym_3844.aux_sym_6360 b ≤ aux_sym_3844.aux_sym_6360 (aux_sym_3935 P 𝔟 v q) :=
    le_of_tendsto' ht fun e => aux_sym_9721 (hle e)
  rwa [le_antisymm h2 h1] at ht

theorem aux_lem_29087 {𝔟 : AuxNs4727 A.M} (h : 𝔟.AuxNs586) (v : ZMod P) (q : ℕ) : 0 ≤ aux_sym_61 P 𝔟 v q := by
  have hg : (aux_sym_439 (aux_sym_2053 P v)).det ≠ 0 := by rw [det_eq_lem_43]; exact one_ne_zero
  have h1 := aux_sym_9721 (aux_le_lem_9788 P h v q)
  rw [(auxDef_10034 P 𝔟).aux_eq_lem_8157 hg q, (aux_le_lem_5633 P h).2.1] at h1
  unfold aux_sym_61
  linarith

theorem eq_of_zmod_lem_372 (𝔟 : AuxNs4727 A.M) (v : ZMod P) (q : ℕ) :
    (aux_sym_3935 P 𝔟 v (q + 1)).map (trunc (aux_sym_7243 P) q (q + 1)) = aux_sym_3935 P 𝔟 v q := by
  unfold aux_sym_3935
  rw [aux_sym_3844.i_sup_eq_of_matrix_lem]
  refine iSup_congr fun e => ?_
  rw [AuxStruct26.Sub.aux_eq_lem_195]
  unfold matrixDef_76
  rw [← Matrix.mul_assoc, aux_eq_lem_10539 (Or.inl (Nat.le_succ q))]

theorem aux_mono_lem_2 {𝔟 : AuxNs4727 A.M} (h : 𝔟.AuxNs586) (v : ZMod P) : Monotone fun q => aux_sym_61 P 𝔟 v q := by
  have hg : (aux_sym_439 (aux_sym_2053 P v)).det ≠ 0 := by rw [det_eq_lem_43]; exact one_ne_zero
  refine monotone_nat_of_le_succ fun q => ?_
  have hsplit := aux_sym_3844.eq_of_matrix_lem_354 (trunc (aux_sym_7243 P) q (q + 1)) (aux_sym_3935 P 𝔟 v (q + 1))
  rw [eq_of_zmod_lem_372] at hsplit
  have aux_sym_5952 := aux_sym_3844.eq_of_matrix_lem_354 (trunc (aux_sym_7243 P) q (q + 1)) ((auxDef_10034 P 𝔟).aux_sym_3864 (aux_sym_439 (aux_sym_2053 P v)) (q + 1))
  rw [(auxDef_10034 P 𝔟).aux_eq_lem_2829 hg (Nat.le_succ q), (auxDef_10034 P 𝔟).aux_eq_lem_8157 hg, (auxDef_10034 P 𝔟).aux_eq_lem_8157 hg,
    (aux_le_lem_5633 P h).2.1] at aux_sym_5952
  have hk := aux_sym_9721 (inf_le_inf_right (AuxStruct26.Sub.aux_sym_254 (trunc (aux_sym_7243 P) q (q + 1)) ⊥) (aux_le_lem_9788 P h v (q + 1)))
  push_cast at aux_sym_5952
  show aux_sym_61 P 𝔟 v q ≤ aux_sym_61 P 𝔟 v (q + 1)
  unfold aux_sym_61
  push_cast
  linarith

theorem aux_eq_lem_14301 : (A.res P).M.aux_sym_127 = 1 := by
  have h1 : A.M.aux_sym_127 = 1 := by rw [← aux_sym_3844.aux_sym_10508]; exact aux_sym_1256.aux_eq_lem_4943 A
  show aux_sym_3844.aux_sym_6360 (⊤ : (A.res P).M.Sub Unit) = 1
  rw [← A.aux_eq_lem_1295 P, A.aux_sym_9838 P]
  exact h1

theorem aux_sym_8649 (e : ℕ) : A.red P (⊤ : A.M.Sub (Fin e)) = ⊤ := by
  have h1 : A.M.aux_sym_127 = 1 := by rw [← aux_sym_3844.aux_sym_10508]; exact aux_sym_1256.aux_eq_lem_4943 A
  refine eq_of_le_of_not_lt le_top fun hlt => ?_
  have h := aux_sym_3844.aux_sym_4351 hlt
  rw [A.aux_sym_9838 P, aux_sym_3844.aux_eq_lem_930, aux_sym_3844.aux_eq_lem_930, aux_eq_lem_14301 P, h1] at h
  exact lt_irrefl _ h

theorem aux_eq_lem_8812 (e : ℕ) : A.red P (⊥ : A.M.Sub (Fin e)) = ⊥ := by
  refine (eq_of_le_of_not_lt bot_le fun hlt => ?_).symm
  have h := aux_sym_3844.aux_sym_4351 hlt
  rw [A.aux_sym_9838 P, aux_sym_3844.aux_eq_zero_lem_1398, aux_sym_3844.aux_eq_zero_lem_1398] at h
  exact lt_irrefl _ h

theorem aux_eq_lem_12337 {K : Type} [Field K] (q : ℕ) : trunc K q q = 1 := by
  ext i j
  simp [trunc, Matrix.one_apply, Fin.ext_iff]

theorem aux_eq_zero_lem_1809 (v : ZMod P) (q : ℕ) : aux_sym_61 P (AuxNs4727.const (⊤ : A.M.Sub Unit)) v q = 0 := by
  have h1 : A.M.aux_sym_127 = 1 := by rw [← aux_sym_3844.aux_sym_10508]; exact aux_sym_1256.aux_eq_lem_4943 A
  have hF : auxDef_9907 P (AuxNs4727.const (⊤ : A.M.Sub Unit)) q = ⊤ := by
    simp only [auxDef_9907, AuxNs4727.aux_eq_lem_15885, aux_sym_8649]
  have aux_sym_5952 : aux_sym_3935 P (AuxNs4727.const (⊤ : A.M.Sub Unit)) v q = ⊤ := by
    refine top_unique (le_iSup_of_le q ?_)
    rw [hF, aux_eq_lem_2562, AuxStruct26.Sub.eq_of_matrix_lem_10, aux_eq_lem_12337, AuxStruct26.Sub.aux_lem_78]
  unfold aux_sym_61
  rw [aux_sym_5952, aux_sym_3844.aux_eq_lem_930, aux_eq_lem_14301 P, AuxNs4727.aux_eq_lem_12304, aux_sym_3844.aux_eq_lem_930, h1]
  simp

theorem aux_eq_zero_lem_620 (v : ZMod P) (q : ℕ) : aux_sym_61 P (AuxNs4727.const (⊥ : A.M.Sub Unit)) v q = 0 := by
  have aux_sym_5952 : aux_sym_3935 P (AuxNs4727.const (⊥ : A.M.Sub Unit)) v q = ⊥ :=
    iSup_eq_bot.2 fun e => by simp only [auxDef_9907, AuxNs4727.aux_eq_lem_1469, aux_eq_lem_8812, AuxStruct26.Sub.eq_of_matrix_lem_14]
  unfold aux_sym_61
  rw [aux_sym_5952, AuxNs4727.aux_eq_lem_12304]
  simp [aux_sym_3844.aux_eq_zero_lem_1398]

theorem measure_integrable_lem (c : AuxStruct209 A.M) (f : AuxNs4727 A.M → ℝ) (htop : f (AuxNs4727.const ⊤) = 0)
    (hbot : f (AuxNs4727.const ⊥) = 0) : MeasureTheory.Integrable fun a => f (c.step a) := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  have h_step_33931 : ∀ 𝔟 : AuxNs4727 A.M, 𝔟 ≤ AuxNs4727.const ⊤ := fun 𝔟 =>
    AuxNs4727.aux_iff_lem_16.2 fun e => by rw [AuxNs4727.aux_eq_lem_15885]; exact le_top
  have h_step_47418 : ∀ 𝔟 : AuxNs4727 A.M, AuxNs4727.const ⊥ ≤ 𝔟 := fun 𝔟 =>
    AuxNs4727.aux_iff_lem_16.2 fun e => by rw [AuxNs4727.aux_eq_lem_1469]; exact bot_le
  have aux_sym_6647 : ∀ a, a ∉ Set.Icc lo hi → f (c.step a) = 0 := by
    intro a ha
    rcases not_and_or.1 ha with h | h
    · have : c.step a = AuxNs4727.const ⊤ :=
        le_antisymm (h_step_33931 _) (hlo ▸ c.anti (le_of_lt (not_le.1 h)))
      rw [this, htop]
    · have : c.step a = AuxNs4727.const ⊥ :=
        le_antisymm (hhi ▸ c.anti (le_of_lt (not_le.1 h))) (h_step_47418 _)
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
  · rw [Set.indicator_of_notMem ha, aux_sym_6647 a ha, norm_zero]

def aux_sym_83 (c : AuxStruct209 A.M) (v : ZMod P) (q : ℕ) : ℝ := ∫ a, aux_sym_61 P (c.step a) v q

theorem measure_integrable_lem_4 (c : AuxStruct209 A.M) (v : ZMod P) (q : ℕ) :
    MeasureTheory.Integrable fun a => aux_sym_61 P (c.step a) v q :=
  measure_integrable_lem c (fun 𝔟 => aux_sym_61 P 𝔟 v q) (aux_eq_zero_lem_1809 P v q) (aux_eq_zero_lem_620 P v q)

theorem aux_le_lem_9833 (c : AuxStruct209 A.M) (v : ZMod P) (q : ℕ) : 0 ≤ aux_sym_83 P c v q :=
  MeasureTheory.integral_nonneg fun a => aux_lem_29087 P (c.deg a) v q

theorem aux_mono_lem_40 (c : AuxStruct209 A.M) (v : ZMod P) : Monotone fun q => aux_sym_83 P c v q := fun _ _ h_step_40849 =>
  MeasureTheory.integral_mono (measure_integrable_lem_4 P c v _) (measure_integrable_lem_4 P c v _)
    fun a => aux_mono_lem_2 P (c.deg a) v h_step_40849

end aux_sym_9833
