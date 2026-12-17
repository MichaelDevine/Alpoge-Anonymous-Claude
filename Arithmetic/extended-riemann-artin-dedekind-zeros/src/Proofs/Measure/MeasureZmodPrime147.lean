module

public import Proofs.Measure.MeasurableMeasureZmodDefs
public import Proofs.Measure.MeasureFilterDist28
import Proofs.Measure.MeasureZmodPrimeDefs22
import Proofs.Measure.MeasurableMeasureIntegralEqZero5
import Proofs.Measure.MeasurableMeasureIntegral104
import Proofs.Measure.MeasureMatrixDet30
import Proofs.ZMod.ZmodPrimeNnrealMem
import Proofs.Measure.MeasureZmodPrimeEq51
import Proofs.Measure.MeasureFilterContinuousEq3
import Proofs.Measure.MeasurableMeasureIntegrableMem6

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_305.MeasureZmodNs133
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10207.AuxNs829 aux_sym_10207.aux_sym_305 aux_sym_10207.AuxNs4266

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}

variable {r m k : ℕ} {ϖ : ℝ≥0} {f : ℝ → ℕ}

private def nnrealDef_155 (m k : ℕ) (f : ℝ → ℕ) : aux_decl_584 m :=
  fun i j μ => if j < f μ then μ.toNNReal * ((m - (i : ℕ) + k : ℕ) : ℝ≥0) else 0

private def auxDef_13642 (m k : ℕ) (ϖ : ℝ≥0) (f : ℝ → ℕ) : aux_decl_584 m :=
  fun i j μ => if j < f μ then (4 * (ϖ : ℝ) - μ).toNNReal * ((m - (i : ℕ) + k : ℕ) : ℝ≥0) else 0

private def auxDef_7830 (m : ℕ) (ϖ : ℝ≥0) (f : ℝ → ℕ) : aux_decl_584 m :=
  fun i j μ => if j < f μ then ϖ * ((3 * (m - (i : ℕ)) : ℕ) : ℝ≥0) else 0

private theorem aux_eq_lem_6683 : (ϖ • auxDef_9918 (fun i : Fin (m + 1) => 3 * (m - (i : ℕ))) f) = auxDef_7830 m ϖ f := by
  funext i j μ
  simp only [auxDef_7830, auxDef_9918, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
  unfold aux_sym_10207.aux_sym_305.aux_sym_294
  by_cases h : j < f μ <;> simp [h]

private theorem aux_lem_5021 (hf : AuxNs3906 p n ϖ f) : auxDef_3059 n (nnrealDef_155 m k f) :=
  lt_of_measurable_nnreal_lem_3 hf _ (fun _ => measurable_id.real_toNNReal.mul_const _) ((4 * ϖ) * ((m + k : ℕ) : ℝ≥0))
    fun i μ h => by
      have hμ := aux_mem_lem_993 hf h
      gcongr
      · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by have := hμ.1; have := ϖ.2; linarith)]
        push_cast; exact hμ.2
      · exact_mod_cast (by omega)

private theorem aux_lem_8619 (hf : AuxNs3906 p n ϖ f) : auxDef_3059 n (auxDef_13642 m k ϖ f) :=
  lt_of_measurable_nnreal_lem_3 hf _ (fun _ => (measurable_const.sub measurable_id).real_toNNReal.mul_const _)
    ((4 * ϖ) * ((m + k : ℕ) : ℝ≥0))
    fun i μ h => by
      have hμ := aux_mem_lem_993 hf h
      gcongr
      · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith [hμ.2])]
        push_cast; have := hμ.1; linarith [ϖ.2]
      · exact_mod_cast (by omega)

private theorem aux_lem_6530 (hf : AuxNs3906 p n ϖ f) : auxDef_3059 n (auxDef_7830 m ϖ f) :=
  lt_of_measurable_nnreal_lem_3 hf _ (fun _ => measurable_const) (ϖ * ((3 * m : ℕ) : ℝ≥0))
    fun i μ _ => by gcongr; exact_mod_cast (by omega)

private theorem aux_lem_4334 : AuxNs3837 p (nnrealDef_155 m k f) := by
  intro i j μ _
  simp only [nnrealDef_155, Fin.val_succ, Fin.val_castSucc]
  split_ifs
  · gcongr; omega
  · exact le_rfl

private theorem aux_lem_16957 : AuxNs3837 p (auxDef_13642 m k ϖ f) := by
  intro i j μ _
  simp only [auxDef_13642, Fin.val_succ, Fin.val_castSucc]
  split_ifs
  · gcongr; omega
  · exact le_rfl

private theorem aux_le_lem_7913 (i : Fin m) (l : ℕ) (μ : ℝ) :
    nnrealDef_155 m k f i.castSucc l μ ≤ nnrealDef_155 m k f i.succ l μ + μ.toNNReal := by
  simp only [nnrealDef_155, Fin.val_succ, Fin.val_castSucc]
  split_ifs
  · have e : m - (i : ℕ) + k = (m - ((i : ℕ) + 1) + k) + 1 := by omega
    rw [e, Nat.cast_succ, mul_add, mul_one]
  · simp

private theorem aux_le_lem_6263 (hf : AuxNs3906 p n ϖ f) (i : Fin m) (l : ℕ) (μ : ℝ) :
    auxDef_7830 m ϖ f i.castSucc l μ ≤ auxDef_7830 m ϖ f i.succ l μ + μ.toNNReal := by
  simp only [auxDef_7830, Fin.val_succ, Fin.val_castSucc]
  split_ifs with h
  · have hμ := aux_mem_lem_993 hf (by omega : 0 < f μ)
    have e : 3 * (m - (i : ℕ)) = 3 * (m - ((i : ℕ) + 1)) + 3 := by omega
    have h3 : 3 * ϖ ≤ μ.toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by have := hμ.1; have := ϖ.2; linarith)]
      push_cast; exact hμ.1
    rw [e, Nat.cast_add, mul_add]
    gcongr
    calc ϖ * ((3 : ℕ) : ℝ≥0) = 3 * ϖ := by push_cast; ring
      _ ≤ μ.toNNReal := h3
  · simp

open Classical in
private def auxDef_2285 (m k : ℕ) (ϖ : ℝ≥0) (f : ℝ → ℕ) (v : OnePoint (ZMod p)) : aux_decl_584 m :=
  if v = OnePoint.infty then nnrealDef_155 m k f else auxDef_7830 m ϖ f

open Classical in
private def zmodNnrealDef_19 (m k : ℕ) (ϖ : ℝ≥0) (f : ℝ → ℕ) (v : OnePoint (ZMod p)) : aux_decl_584 m :=
  if v = OnePoint.infty then auxDef_13642 m k ϖ f else 0

private def lift (p : ℕ) (v : OnePoint (ZMod p)) : AuxNs269 :=
  Option.elim v none fun a => some (if a = -1 then -1 else if a = -2 then -2 else ((ZMod.val a : ℕ) : ℤ))

private theorem eq_of_zmod_lem_50 (v : OnePoint (ZMod p)) : (lift p v).aux_sym_205 p = v := by
  rcases v with _ | a
  · rfl
  · simp only [lift, Option.elim, AuxNs269.aux_sym_205]
    split_ifs with h1 h2
    · subst h1; push_cast; rfl
    · subst h2; push_cast; rfl
    · simp only [Int.cast_natCast, ZMod.natCast_zmod_val]; rfl

private theorem zmod_ne_lem_3 : ((-1 : ℤ) : ZMod p) ≠ ((-2 : ℤ) : ZMod p) := by
  intro h
  have h1 := (ZMod.intCast_eq_intCast_iff_dvd_sub (-1) (-2) p).1 h
  have h2 : (p : ℤ) ∣ 1 := by have := h1.neg_right; simpa using this
  have h3 := Int.eq_one_of_dvd_one (by positivity) h2
  have := (Fact.out : p.Prime).one_lt
  omega

private theorem aux_lem_15344 : AuxNs3134 (0 : W.M.F) := ⟨∅, aux_sym_4249.aux_sym_1256.AuxNs423.aux_sym_10174 _⟩

private theorem of_zmod_lem_28 {Z : aux_sym_1797 → Fin (m + 1) → ZMod (p ^ n)} (aux_sym_5944 : AuxNs2909 Z) (v : ℤ) :
    zmodDef_34 S n (0 : aux_decl_584 m) Z v = 0 := by
  unfold zmodDef_34
  have h0 : (0 : aux_decl_584 m) = (0 : ℝ≥0) • (0 : aux_decl_584 m) := (_root_.zero_smul ℝ≥0 (0 : aux_decl_584 m)).symm
  rw [h0, aux_sym_9833.Cone.eq_of_nnreal_lem_142 S (fun _ => aux_lem_29351 _) 0 (aux_sym_10207.AuxNs829.AuxNs1417.of_zmod_lem_269 aux_sym_5944 _), aux_sym_10020.nnreal_eq_zero_lem_2]

private theorem aux_eq_lem_16144 (hf : AuxNs3906 p n ϖ f) :
    (ϖ • auxDef_9918 (fun i : Fin (m + 1) => 4 * (m - (i : ℕ) + k)) f) = nnrealDef_155 m k f + auxDef_13642 m k ϖ f := by
  funext i j μ
  simp only [auxDef_9918, Pi.smul_apply, Pi.add_apply, nnrealDef_155, auxDef_13642]
  simp only [aux_sym_10207.aux_sym_305.aux_sym_294, smul_eq_mul, nsmul_eq_mul]
  by_cases h : j < f μ
  · simp only [h, if_true, mul_one]
    have hμ := aux_mem_lem_993 hf (by omega : 0 < f μ)
    rw [← NNReal.coe_inj]
    push_cast
    rw [Real.coe_toNNReal _ (by have := hμ.1; have := ϖ.2; linarith),
      Real.coe_toNNReal _ (by linarith [hμ.2])]
    ring
  · simp [h]

private theorem zmod_ne_lem_10 : (-2 : ZMod p) ≠ -1 := fun h =>
  zmod_ne_lem_3 (by push_cast; exact h.symm)

private theorem eq_of_zmod_lem_360 (hf : AuxNs3906 p n ϖ f) {Z : aux_sym_1797 → Fin (m + 1) → ZMod (p ^ n)} (aux_sym_5944 : AuxNs2909 Z) :
    ∀ v ∈ auxDef_8627 p, (zmodDef_159 S n (auxDef_2285 m k ϖ f v) Z (lift p v) ⊞₂ zmodDef_159 S n (zmodNnrealDef_19 m k ϖ f v) Z (lift p v) ⊞₂
      (0 : W.M.F)) = aux_sym_8347 S n (ϖ • auxDef_9918 (fun i : Fin (m + 1) => 3 * (m - (i : ℕ))) f)
        (ϖ • auxDef_9918 (fun i : Fin (m + 1) => 3 * (m - (i : ℕ))) f)
        (ϖ • auxDef_9918 (fun i : Fin (m + 1) => 4 * (m - (i : ℕ) + k)) f) Z v := by
  intro v aux_sym_6589
  rw [aux_eq_lem_6683]
  simp only [auxDef_8627, Finset.mem_insert, Finset.mem_singleton] at aux_sym_6589
  rcases aux_sym_6589 with rfl | rfl | rfl
  · have hne1 : AuxNs269.aux_sym_205 p (some (-1)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
    have h_step_10462 : AuxNs269.aux_sym_205 p (some (-1)) ≠ AuxNs269.aux_sym_205 p none := hne1
    have hne2 : AuxNs269.aux_sym_205 p (some (-1)) ≠ AuxNs269.aux_sym_205 p (some (-2)) := fun h =>
      zmod_ne_lem_3 (Option.some_injective _ h)
    have hl : lift p (AuxNs269.aux_sym_205 p (some (-1))) = some (-1) := by
      simp only [lift, Option.elim, AuxNs269.aux_sym_205]
      push_cast
      rw [if_pos rfl]
    rw [show auxDef_2285 m k ϖ f (AuxNs269.aux_sym_205 p (some (-1))) = auxDef_7830 m ϖ f from if_neg hne1,
      show zmodNnrealDef_19 m k ϖ f (AuxNs269.aux_sym_205 p (some (-1))) = 0 from if_neg hne1, hl]
    simp only [aux_sym_8347, if_neg h_step_10462, if_neg hne2, zmodDef_159, of_zmod_lem_28 S aux_sym_5944, aux_sym_10020.aux_sym_4274]
  · have hne1 : AuxNs269.aux_sym_205 p (some (-2)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
    have h_step_10462 : AuxNs269.aux_sym_205 p (some (-2)) ≠ AuxNs269.aux_sym_205 p none := hne1
    have hl : lift p (AuxNs269.aux_sym_205 p (some (-2))) = some (-2) := by
      simp only [lift, Option.elim, AuxNs269.aux_sym_205]
      push_cast
      rw [if_neg zmod_ne_lem_10, if_pos rfl]
    rw [show auxDef_2285 m k ϖ f (AuxNs269.aux_sym_205 p (some (-2))) = auxDef_7830 m ϖ f from if_neg hne1,
      show zmodNnrealDef_19 m k ϖ f (AuxNs269.aux_sym_205 p (some (-2))) = 0 from if_neg hne1, hl]
    simp only [aux_sym_8347, if_neg h_step_10462, zmodDef_159, of_zmod_lem_28 S aux_sym_5944, aux_sym_10020.aux_sym_4274, ite_true]
  · rw [show auxDef_2285 m k ϖ f (AuxNs269.aux_sym_205 p none) = nnrealDef_155 m k f from if_pos rfl,
      show zmodNnrealDef_19 m k ϖ f (AuxNs269.aux_sym_205 p none) = auxDef_13642 m k ϖ f from if_pos rfl,
      show lift p (AuxNs269.aux_sym_205 p none) = none from rfl]
    simp only [aux_sym_8347, zmodDef_159, aux_sym_10020.aux_sym_4274]
    rw [aux_eq_lem_16144 hf]
    unfold zmodDef_173
    exact (aux_sym_9833.Cone.aux_eq_lem_7198 S (fun α => aux_lem_5021 hf _) (fun α => aux_lem_8619 hf _) aux_sym_5944).symm

private theorem sum_lem_9 (hf : AuxNs3906 p n ϖ f) (aux_sym_1068 : m + k = r) (μ : ℝ) :
    (∑ i, ∑ j ∈ Finset.range n, (aux_sym_9833.aux_sym_23 p (auxDef_7830 m ϖ f i j) μ : ℝ) * (aux_sym_9833.aux_sym_23 p (aux_sym_3755 r m k f i j) μ : ℝ))
    + (∑ i, ∑ j ∈ Finset.range n, (aux_sym_9833.aux_sym_23 p (auxDef_7830 m ϖ f i j) μ : ℝ) * (aux_sym_9833.aux_sym_23 p (aux_sym_3755 r m k f i j) μ : ℝ))
    + (∑ i, ∑ j ∈ Finset.range n, (aux_sym_9833.aux_sym_23 p (nnrealDef_155 m k f i j) μ : ℝ) * (aux_sym_9833.aux_sym_23 p (aux_sym_3755 r m k f i j) μ : ℝ))
    + (∑ i, ∑ j ∈ Finset.range n,
        (aux_sym_9833.aux_sym_23 p ((auxDef_13642 m k ϖ f ∘ Fin.rev) i j) μ : ℝ) * (aux_sym_9833.aux_sym_23 p (aux_sym_3755 r m k f i j) μ : ℝ))
    - 2 * ∑ i, aux_sym_10207.AuxNs829.aux_sym_7793 m i * ∑ j ∈ Finset.range n,
        (aux_sym_9833.aux_sym_23 p (aux_sym_3755 r m k f i j) μ : ℝ) * (aux_sym_9833.aux_sym_23 p (fun μ : ℝ => μ.toNNReal) μ : ℝ)
    - (ϖ : ℝ) * (∑ i, ∑ j ∈ Finset.range n,
        (aux_sym_9833.aux_sym_23 p (aux_sym_3755 r m k f i j) μ : ℝ) * (aux_sym_9833.aux_sym_23 p (aux_sym_3755 r m k f i j) μ : ℝ)) = 0 := by
  by_cases hμ : μ ∈ aux_decl_165 p
  · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_).trans
      (finset_sum_eq_zero_lem_7 m n (f μ) (hf.le μ) (fun ν => (ϖ : ℝ) * ((5 * r - k + (m - ν) : ℕ) : ℝ)))
    simp only [auxDef_7830, nnrealDef_155, auxDef_13642, aux_sym_3755, Function.comp_apply, Fin.val_rev, aux_sym_10207.AuxNs829.aux_sym_7793]
    by_cases h : (i : ℕ) + j < f μ
    · have hj : j < f μ := by omega
      have hI := aux_mem_lem_993       hf (by omega : 0 < f μ)
      have hi : (i : ℕ) ≤ m := by omega
      have ht : m - ((i : ℕ) + j) ≤ m := Nat.sub_le _ _
      have h0 : 0 ≤ μ := by have := hI.1; have := ϖ.2; linarith
      have h4 : 0 ≤ 4 * (ϖ : ℝ) - μ := by linarith [hI.2]
      simp only [h, hj, if_true,
        show m - (m + 1 - ((i : ℕ) + 1)) + k = (i : ℕ) + k by omega,
        show 5 * r - k + (m - (i : ℕ) - j) = 5 * m + 4 * k + (m - ((i : ℕ) + j)) by omega,
        show 5 * r - k + (m - ((i : ℕ) + j)) = 5 * m + 4 * k + (m - ((i : ℕ) + j)) by omega]
      have hA : ((m - (i : ℕ) : ℕ) : ℝ) = (m : ℝ) - ((i : ℕ) : ℝ) := Nat.cast_sub hi
      have hB : ((m - (m - ((i : ℕ) + j)) : ℕ) : ℝ) = (m : ℝ) - ((m - ((i : ℕ) + j) : ℕ) : ℝ) :=
        Nat.cast_sub ht
      generalize m - ((i : ℕ) + j) = t at hB ⊢
      generalize m - (i : ℕ) = a at hA ⊢
      generalize m - t = b at hB ⊢
      push_cast
      rw [hA, hB, Real.coe_toNNReal _ h0, Real.coe_toNNReal _ h4]
      ring
    · simp [h]
  · simp [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ]

private theorem aux_sym_216 (hW : aux_sym_9833.auxDef_5356) (hf : AuxNs3906 p n ϖ f) (aux_sym_1068 : m + k = r) :
    primeSumDef p n (auxDef_7830 m ϖ f) (aux_sym_3755 r m k f) + primeSumDef p n (auxDef_7830 m ϖ f) (aux_sym_3755 r m k f) +
      primeSumDef p n (nnrealDef_155 m k f) (aux_sym_3755 r m k f) + primeDef_70 p n (auxDef_13642 m k ϖ f) (aux_sym_3755 r m k f) - primeFinsetSumDef_8 p n (aux_sym_3755 r m k f) =
      ϖ * primeSumDef p n (aux_sym_3755 r m k f) (aux_sym_3755 r m k f) := by
  have hP : auxDef_3059 n (aux_sym_3755 r m k f) := aux_lem_17467 hf
  have h_step_28710 : auxDef_3059 n (auxDef_13642 m k ϖ f ∘ Fin.rev) := fun i => aux_lem_8619 hf _
  rw [aux_eq_lem_10314, integral_finset_mem_lem_5 (aux_lem_6530 hf) hP, integral_finset_mem_lem_5 (aux_lem_5021 hf) hP, integral_finset_mem_lem_5 h_step_28710 hP,
    integral_finset_eq_lem_5 hW hP, integral_finset_mem_lem_5 hP hP]
  exact integral_eq_of_integrable_lem (integrable_finset_mem_lem (aux_lem_6530 hf) hP) (integrable_finset_mem_lem (aux_lem_5021 hf) hP) (integrable_finset_mem_lem h_step_28710 hP)
    (integrable_finset_mem_lem_2 hW hP) (integrable_finset_mem_lem hP hP) _ (sum_lem_9 hf aux_sym_1068)

theorem le_of_zmod_lem_41 (hW : aux_sym_9833.auxDef_5356) (hp : 7 ≤ p) (hn : 1 ≤ n) (hϖ : 0 < ϖ) (hf : AuxNs3906 p n ϖ f)
    (aux_sym_1068 : m + k = r) {Z : aux_sym_1797 → Fin (m + 1) → ZMod (p ^ n)} (aux_sym_5944 : AuxNs2909 Z) :
    primeSumDef p n (aux_sym_3755 r m k f) (aux_sym_3755 r m k f) ≤ aux_sym_6129 (aux_decl_212 S n ϖ m k f Z) (zmodDef_34 S n (aux_sym_3755 r m k f) Z 0) := by
  classical
  have h_step_44540 : auxDef_3059 n (aux_sym_3755 r m k f) := aux_lem_17467 hf
  have hy : ∀ v : OnePoint (ZMod p), auxDef_3059 n (auxDef_2285 m k ϖ f v) := by
    intro v
    by_cases aux_sym_6589 : v = OnePoint.infty
    · rw [auxDef_2285, if_pos aux_sym_6589]; exact aux_lem_5021 hf
    · rw [auxDef_2285, if_neg aux_sym_6589]; exact aux_lem_6530 hf
  have hy₀ : ∀ v : OnePoint (ZMod p), auxDef_3059 n (zmodNnrealDef_19 m k ϖ f v) := by
    intro v
    by_cases aux_sym_6589 : v = OnePoint.infty
    · rw [zmodNnrealDef_19, if_pos aux_sym_6589]; exact aux_lem_8619 hf
    · rw [zmodNnrealDef_19, if_neg aux_sym_6589]; exact aux_lem_29351
  have h_step_29134 : ∀ v : OnePoint (ZMod p), AuxNs3837 p (zmodNnrealDef_19 m k ϖ f v) := by
    intro v
    by_cases aux_sym_6589 : v = OnePoint.infty
    · rw [zmodNnrealDef_19, if_pos aux_sym_6589]; exact aux_lem_16957
    · rw [zmodNnrealDef_19, if_neg aux_sym_6589]; exact fun _ _ _ _ => le_rfl
  have aux_sym_3898 : ∀ (v : OnePoint (ZMod p)) (i : Fin m) (l : ℕ), ∀ μ ∈ aux_decl_165 p, (∃ i' l', aux_sym_3755 r m k f i' l' μ ≠ 0) →
      auxDef_2285 m k ϖ f v i.castSucc l μ ≤ auxDef_2285 m k ϖ f v i.succ l μ + μ.toNNReal := by
    intro v i l μ _ _
    by_cases aux_sym_6589 : v = OnePoint.infty
    · rw [auxDef_2285, if_pos aux_sym_6589]; exact aux_le_lem_7913 i l μ
    · rw [auxDef_2285, if_neg aux_sym_6589]; exact aux_le_lem_6263 hf i l μ
  have h_step_36581 : ∀ v : OnePoint (ZMod p), lift p v = none → AuxNs3837 p (auxDef_2285 m k ϖ f v) := fun v aux_sym_6589 => by
    have : v = OnePoint.infty := by rw [← eq_of_zmod_lem_50 v, aux_sym_6589]; rfl
    subst this
    rw [auxDef_2285, if_pos rfl]
    exact aux_lem_4334
  have key := sum_le_of_zmod_finset_lem_11 S hW hn aux_sym_5944 h_step_44540 aux_lem_18417 (auxDef_8627 p) (auxDef_2285 m k ϖ f) (zmodNnrealDef_19 m k ϖ f) hy hy₀
    h_step_29134 aux_sym_3898 (lift p) (lift p) eq_of_zmod_lem_50 eq_of_zmod_lem_50 h_step_36581 (fun _ => (0 : W.M.F)) (fun _ => aux_lem_15344) (some 0)
  have aux_sym_9320 := aux_sym_4249.aux_sym_1256.aux_eq_lem_16612 (C := auxDef_8627 p) (eq_of_zmod_lem_360 S (k := k) hf aux_sym_5944) (AuxNs269.aux_sym_205 p (some 0))
  have hsum : ∑ v ∈ auxDef_8627 p, (primeSumDef p n (auxDef_2285 m k ϖ f v) (aux_sym_3755 r m k f) + primeDef_70 p n (zmodNnrealDef_19 m k ϖ f v) (aux_sym_3755 r m k f))
      - primeFinsetSumDef_8 p n (aux_sym_3755 r m k f) = ϖ * primeSumDef p n (aux_sym_3755 r m k f) (aux_sym_3755 r m k f) := by
    have hne1 : AuxNs269.aux_sym_205 p (some (-1)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
    have hne2 : AuxNs269.aux_sym_205 p (some (-2)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
    have h_step_53657 : AuxNs269.aux_sym_205 p (some (-1)) ≠ AuxNs269.aux_sym_205 p (some (-2)) := fun h =>
      zmod_ne_lem_3 (Option.some_injective _ h)
    have hN : auxDef_8627 p = {AuxNs269.aux_sym_205 p (some (-1)), AuxNs269.aux_sym_205 p (some (-2)), AuxNs269.aux_sym_205 p none} := by
      ext x; simp [auxDef_8627]
    have h1 : AuxNs269.aux_sym_205 p (some (-1)) ∉ ({AuxNs269.aux_sym_205 p (some (-2)), AuxNs269.aux_sym_205 p none} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h_step_53657, hne1⟩
    have h2 : AuxNs269.aux_sym_205 p (some (-2)) ∉ ({AuxNs269.aux_sym_205 p none} : Finset (OnePoint (ZMod p))) := by
      simp only [Finset.mem_singleton]
      exact hne2
    rw [hN, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton,
      show auxDef_2285 m k ϖ f (AuxNs269.aux_sym_205 p (some (-1))) = auxDef_7830 m ϖ f from if_neg hne1,
      show zmodNnrealDef_19 m k ϖ f (AuxNs269.aux_sym_205 p (some (-1))) = 0 from if_neg hne1,
      show auxDef_2285 m k ϖ f (AuxNs269.aux_sym_205 p (some (-2))) = auxDef_7830 m ϖ f from if_neg hne2,
      show zmodNnrealDef_19 m k ϖ f (AuxNs269.aux_sym_205 p (some (-2))) = 0 from if_neg hne2,
      show auxDef_2285 m k ϖ f (AuxNs269.aux_sym_205 p none) = nnrealDef_155 m k f from if_pos rfl,
      show zmodNnrealDef_19 m k ϖ f (AuxNs269.aux_sym_205 p none) = auxDef_13642 m k ϖ f from if_pos rfl, aux_eq_zero_lem_1805]
    have := aux_sym_216 hW hf aux_sym_1068
    linarith
  rw [hsum] at key
  have h_step_615 : (0 : ℝ) < (ϖ : ℝ) := by exact_mod_cast hϖ
  unfold aux_decl_212
  rw [aux_sym_10020.aux_sym_1725, ← aux_sym_9320, NNReal.coe_inv, ← div_eq_inv_mul, le_div_iff₀ h_step_615]
  calc primeSumDef p n (aux_sym_3755 r m k f) (aux_sym_3755 r m k f) * ϖ = ϖ * primeSumDef p n (aux_sym_3755 r m k f) (aux_sym_3755 r m k f) := mul_comm _ _
    _ ≤ _ := key

end aux_sym_10207.aux_sym_305.MeasureZmodNs133
