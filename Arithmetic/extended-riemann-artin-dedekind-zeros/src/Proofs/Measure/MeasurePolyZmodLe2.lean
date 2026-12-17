module
public import Proofs.Polynomial.PolyZmodPrimeLe3
public import Proofs.Measure.MeasureZmodPrimeDefs22
public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.Measure.MeasurableMeasureZmod25
public import Proofs.Topology.FilterContinuousDistEqZero2

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs1905
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033 aux_sym_10207.AuxNs829

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} {r n : ℕ}
variable (S : aux_sym_10109 D) {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)} {σ : aux_decl_584 r}

theorem sum_le_of_zmod_finset_lem_9 (hW : aux_sym_9833.auxDef_5356) (hn : 1 ≤ n) (aux_sym_5944 : AuxNs2909 Z) (hσ : auxDef_3059 n σ)
    (h_step_5365 : auxDef_13596 p σ) (f g : (ZMod p)[X]) (hfg : IsCoprime f g) (hδ : 1 ≤ aux_sym_6382 f g)
    (N : Finset (OnePoint (ZMod p))) (e : OnePoint (ZMod p) → ℕ)
    (he : ∀ v ∈ N, e v ≠ 0 → aux_decl_216 f g (aux_sym_138 p v) = aux_sym_138 p v ∧ e v ≤ zmodDef_205 f g (aux_sym_138 p v))
    (y y₀ : OnePoint (ZMod p) → aux_decl_584 r) (hy : ∀ v, auxDef_3059 n (y v)) (hy0 : ∀ v, e v = 0 → y v = 0)
    (hy₀ : ∀ v, auxDef_3059 n (y₀ v)) (h_step_29134 : ∀ v, AuxNs3837 p (y₀ v))
    (aux_sym_3898 : ∀ v (i : Fin r) (l : ℕ), ∀ μ ∈ aux_decl_165 p, (∃ i' l', σ i' l' μ ≠ 0) →
      y v i.castSucc l μ ≤ y v i.succ l μ + ((e v : ℝ) * μ).toNNReal)
    (ℓ h_step_2559 : OnePoint (ZMod p) → AuxNs269) (hℓ : ∀ v, (ℓ v).aux_sym_205 p = v) (h_step_41150 : ∀ v, (h_step_2559 v).aux_sym_205 p = v)
    (h_step_36581 : ∀ v, ℓ v = none → AuxNs3837 p (y v)) (u : OnePoint (ZMod p) → W.M.F) (hu : ∀ v, AuxNs3134 (u v))
    (s t : AuxNs269) (ht : aux_sym_138 (K := aux_sym_7932 p) p (t.aux_sym_205 p) = aux_decl_216 f g (aux_sym_138 p (s.aux_sym_205 p))) :
    ∑ v ∈ N, (primeSumDef p n (y v) σ + primeDef_70 p n (y₀ v) σ) - aux_sym_6382 f g * primeFinsetSumDef_8 p n σ ≤
      aux_sym_6129 (aux_sym_312 p N (fun v => zmodDef_159 S n (y v) Z (ℓ v) ⊞₂ zmodDef_159 S n (y₀ v) Z (h_step_2559 v) ⊞₂ u v) (s.aux_sym_205 p))
        (zmodDef_159 S n σ Z t) := by
  classical
  set z : OnePoint (ZMod p) → W.M.F :=
    fun v => zmodDef_159 S n (y v) Z (ℓ v) ⊞₂ zmodDef_159 S n (y₀ v) Z (h_step_2559 v) ⊞₂ u v with hz
  set L : ℝ := ∑ v ∈ N, (primeSumDef p n (y v) σ + primeDef_70 p n (y₀ v) σ) - (aux_sym_6382 f g : ℝ) * primeFinsetSumDef_8 p n σ with hL
  set hh : W.M.F := aux_sym_312 p N z (s.aux_sym_205 p) with h_step_28323
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set E : ℝ := ∑ v ∈ N, ((e v : ℝ) + 1) with hE
  have h_step_4308 : 0 ≤ E := Finset.sum_nonneg fun v _ => by positivity
  have h_step_17229 : (0 : ℝ) ≤ (aux_sym_6382 f g : ℝ) := by positivity
  have hK : 0 < E + (aux_sym_6382 f g : ℝ) + aux_sym_2804 hh + 1 := by
    have := aux_sym_6881 hh; linarith
  set δ : ℝ := ε / (E + (aux_sym_6382 f g : ℝ) + aux_sym_2804 hh + 1) with h_step_52427
  have aux_sym_5513 : 0 < δ := div_pos hε hK
  have h_step_42362 : (E + (aux_sym_6382 f g : ℝ) + aux_sym_2804 hh + 1) * δ = ε := by
    rw [h_step_52427]; field_simp
  set y' : OnePoint (ZMod p) → aux_decl_584 r := fun v => ((e v : ℝ≥0)⁻¹) • y v with hy'
  have h_step_15369 : ∀ v, auxDef_3059 n (y' v) := fun v i => aux_sym_9833.MeasurableMeasureNs101.of_nnreal_lem_244 (hy v i) _
  have hyy' : ∀ v, (e v : ℝ≥0) • y' v = y v := by
    intro v
    show (e v : ℝ≥0) • ((e v : ℝ≥0)⁻¹ • y v) = y v
    by_cases h0 : e v = 0
    · rw [hy0 v h0, h0]; simp
    · rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast h0), one_smul]
  have h_step_24109 : ∀ v (i : Fin r) (l : ℕ), ∀ μ ∈ aux_decl_165 p, (∃ i' l', σ i' l' μ ≠ 0) →
      y' v i.castSucc l μ ≤ y' v i.succ l μ + μ.toNNReal := by
    intro v i l μ hμ aux_sym_8036
    simp only [hy', Pi.smul_apply, smul_eq_mul]
    by_cases h0 : e v = 0
    · simp [h0]
    · have h := aux_sym_3898 v i l μ hμ aux_sym_8036
      have hm : ((e v : ℝ) * μ).toNNReal = (e v : ℝ≥0) * μ.toNNReal := by
        rw [Real.toNNReal_mul (Nat.cast_nonneg _)]; simp
      rw [hm] at h
      calc (e v : ℝ≥0)⁻¹ * y v i.castSucc l μ
          ≤ (e v : ℝ≥0)⁻¹ * (y v i.succ l μ + (e v : ℝ≥0) * μ.toNNReal) := by gcongr
        _ = (e v : ℝ≥0)⁻¹ * y v i.succ l μ + μ.toNNReal := by
          rw [mul_add, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast h0), one_mul]
  have h_step_19911 : ∀ v, ℓ v = none → AuxNs3837 p (y' v) := by
    intro v aux_sym_6589 i j μ hμ
    simp only [hy', Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (h_step_36581 v aux_sym_6589 i j μ hμ) zero_le
  have hgr : ∀ v, primeSumDef p n (y v) σ = (e v : ℝ) * primeSumDef p n (y' v) σ := by
    intro v
    rw [← aux_eq_lem_2989 S (hy v) hσ aux_sym_5944 (some 0), ← hyy' v, eq_of_nnreal_lem_439 S (h_step_15369 v) _ aux_sym_5944, aux_sym_1725,
      aux_eq_lem_2989 S (h_step_15369 v) hσ aux_sym_5944]
    simp
  let aux_sym_6666 : OnePoint (ZMod p) ⊕ OnePoint (ZMod p) → aux_decl_584 r := Sum.elim y' y₀
  have h_step_17688 : ∀ j, auxDef_3059 n (aux_sym_6666 j) := by
    rintro (v | v)
    · exact h_step_15369 v
    · exact hy₀ v
  obtain ⟨c⟩ := aux_nonempty_lem_101 S hW hn aux_sym_5944 hσ h_step_5365 aux_sym_6666 h_step_17688 aux_sym_5513
  obtain ⟨η, h_step_56099, h_step_51632, h_step_14290, h_step_27706, h_step_24657, -⟩ := aux_lem_6805 f g hfg hδ c.aux_sym_4288
  have hinj : Function.Injective (aux_sym_138 (K := aux_sym_7932 p) p) := (aux_sym_138 (K := aux_sym_7932 p) p).injective
  have hcon : ∀ v ∈ N, primeSumDef p n (y v) σ - (e v : ℝ) * δ ≤
      AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p v) (zmodDef_159 S n (y v) Z (ℓ v)) η := by
    intro v aux_sym_6589
    by_cases h0 : e v = 0
    · have aux_sym_6647 : zmodDef_159 S n (y v) Z (ℓ v) = 0 := by
        rw [← hyy' v, eq_of_nnreal_lem_439 S (h_step_15369 v) _ aux_sym_5944, h0, Nat.cast_zero, aux_sym_10020.nnreal_eq_zero_lem_2]
      rw [aux_sym_6647, AuxNs4528.aux_eq_zero_lem_1836, hgr v, h0]; simp
    · obtain ⟨hfix, hle⟩ := he v aux_sym_6589 h0
      have h_step_12408 : 0 < zmodDef_205 f g (aux_sym_138 (K := aux_sym_7932 p) p v) := lt_of_lt_of_le (Nat.pos_of_ne_zero h0) hle
      have h1 := c.con (Sum.inl v) (h_step_24109 v) (ℓ v) (h_step_19911 v)
      simp only [aux_sym_6666, Sum.elim_inl] at h1
      rw [hℓ v] at h1
      have aux_sym_10106 := h_step_27706 (aux_sym_138 (K := aux_sym_7932 p) p v) (zmodDef_159 S n (y' v) Z (ℓ v))
      rw [hfix] at aux_sym_10106
      set R : ℕ := zmodDef_205 f g (aux_sym_138 (K := aux_sym_7932 p) p v) with h_step_40938
      set a : ℝ≥0 := (e v : ℝ≥0) / (R : ℝ≥0) with ha
      have h_step_52994 : (R : ℝ≥0) ≠ 0 := by exact_mod_cast h_step_12408.ne'
      have aux_sym_4153 : a ≤ 1 := by
        rw [ha]; exact div_le_one_of_le₀ (by exact_mod_cast hle) zero_le
      have h_step_19706 : a * (R : ℝ≥0) = (e v : ℝ≥0) := by rw [ha, div_mul_cancel₀ _ h_step_52994]
      have h_step_3002 : (a : ℝ) * (R : ℝ) = (e v : ℝ) := by exact_mod_cast h_step_19706
      have h_step_48339 := AuxNs4528.aux_lem_17396 (ξ := η) (s := aux_sym_138 (K := aux_sym_7932 p) p v) 0
        ((R : ℝ≥0) • zmodDef_159 S n (y' v) Z (ℓ v)) (a : ℝ) ⟨a.2, by exact_mod_cast aux_sym_4153⟩
      beta_reduce at h_step_48339
      rw [AuxNs3948.eq_of_nnreal_lem_538 _ aux_sym_4153, smul_smul, h_step_19706, AuxNs4528.aux_eq_zero_lem_1836,
        ← eq_of_nnreal_lem_439 S (h_step_15369 v) (e v : ℝ≥0) aux_sym_5944, hyy' v] at h_step_48339
      have h7 : (a : ℝ) * ((R : ℝ) * (primeSumDef p n (y' v) σ - δ)) ≤
          (a : ℝ) * AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p v) ((R : ℝ≥0) • zmodDef_159 S n (y' v) Z (ℓ v)) η :=
        mul_le_mul_of_nonneg_left
          (le_trans (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) aux_sym_10106) a.2
      have h_step_21241 : (a : ℝ) * ((R : ℝ) * (primeSumDef p n (y' v) σ - δ)) =
          (e v : ℝ) * primeSumDef p n (y' v) σ - (e v : ℝ) * δ := by
        rw [← mul_assoc, h_step_3002]; ring
      rw [hgr v]
      linarith
  have aux_sym_10268 : ∀ v ∈ N, primeSumDef p n (y v) σ + primeDef_70 p n (y₀ v) σ - ((e v : ℝ) + 1) * δ ≤
      AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p v) (z v) η := by
    intro v aux_sym_6589
    have h1 := hcon v aux_sym_6589
    have h2 := c.gen (Sum.inr v) (h_step_29134 v) (h_step_2559 v)
    have h3 := c.pos (u v) (hu v)
    simp only [aux_sym_6666, Sum.elim_inr] at h2
    rw [← h_step_24657] at h2 h3
    have h4 := AuxNs4528.aux_le_lem_10053 (ξ := η) (s := aux_sym_138 (K := aux_sym_7932 p) p v) (z := zmodDef_159 S n (y v) Z (ℓ v))
      (z' := zmodDef_159 S n (y₀ v) Z (h_step_2559 v))
    have h5 := AuxNs4528.aux_le_lem_10053 (ξ := η) (s := aux_sym_138 (K := aux_sym_7932 p) p v)
      (z := zmodDef_159 S n (y v) Z (ℓ v) ⊞₂ zmodDef_159 S n (y₀ v) Z (h_step_2559 v)) (z' := u v)
    simp only [hz]
    linarith
  set N' : Finset (OnePoint (aux_sym_7932 p)) := N.map (aux_sym_138 (K := aux_sym_7932 p) p) with hN'
  set z' : OnePoint (aux_sym_7932 p) → W.M.F := fun w => z (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) w) with hz'
  have h_step_45611 : ∀ v, z' (aux_sym_138 (K := aux_sym_7932 p) p v) = z v := fun v => by
    simp only [hz']
    rw [Function.leftInverse_invFun hinj v]
  have h_step_28045 : L - E * δ - (aux_sym_6382 f g : ℝ) * δ ≤ AuxNs4528.AuxNs6552 N' z' η := by
    have hsum : ∑ v ∈ N, (primeSumDef p n (y v) σ + primeDef_70 p n (y₀ v) σ - ((e v : ℝ) + 1) * δ) ≤
        ∑ v ∈ N, AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p v) (z v) η := Finset.sum_le_sum aux_sym_10268
    have h_step_41706 : AuxNs4528.AuxNs6552 N' z' η = ∑ v ∈ N, AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p v) (z v) η - η.aux_sym_92 := by
      simp only [AuxNs4528.AuxNs6552, hN', Finset.sum_map, h_step_45611]
    have h_step_2048 : ∑ v ∈ N, ((e v : ℝ) + 1) * δ = E * δ := by rw [hE, Finset.sum_mul]
    rw [Finset.sum_sub_distrib, h_step_2048] at hsum
    have aux_sym_4448 : η.aux_sym_92 ≤ (aux_sym_6382 f g : ℝ) * (primeFinsetSumDef_8 p n σ + δ) :=
      le_trans h_step_14290 (mul_le_mul_of_nonneg_left c.aux_sym_4155 h_step_17229)
    rw [mul_add] at aux_sym_4448
    rw [h_step_41706, hL]
    linarith
  have hle := (aux_lem_17755 p N' z').le η h_step_56099
  have h_step_23817 := AuxNs4528.aux_le_lem_412 (ξ := η) (η := aux_sym_48 p N' z') (s := aux_sym_138 (K := aux_sym_7932 p) p (s.aux_sym_205 p))
  have hCf : (aux_sym_48 p N' z').aux_sym_347 (aux_sym_138 (K := aux_sym_7932 p) p (s.aux_sym_205 p)) = hh := by
    rw [aux_eq_lem_14502]; rfl
  have h_step_50033 : η.aux_sym_347 (aux_sym_138 (K := aux_sym_7932 p) p (s.aux_sym_205 p)) = c.η.aux_sym_347 (aux_sym_138 (K := aux_sym_7932 p) p (t.aux_sym_205 p)) := by
    rw [h_step_51632, ← ht]
  rw [hCf, h_step_50033] at h_step_23817
  have h_step_42453 := c.dist_fld_5 t
  have hlip := aux_le_lem_3977 hh (c.η.aux_sym_347 (aux_sym_138 (K := aux_sym_7932 p) p (t.aux_sym_205 p))) (zmodDef_159 S n σ Z t)
  rw [aux_sym_876 hh, aux_sym_876 hh] at hlip
  have h_step_42919 := (abs_le.1 hlip).2
  have hm : aux_sym_2804 hh * dist (c.η.aux_sym_347 (aux_sym_138 (K := aux_sym_7932 p) p (t.aux_sym_205 p))) (zmodDef_159 S n σ Z t) ≤ aux_sym_2804 hh * δ :=
    mul_le_mul_of_nonneg_left h_step_42453 (aux_sym_6881 _)
  rw [aux_sym_876]
  nlinarith [h_step_42362]

end aux_sym_10207.AuxNs1905
