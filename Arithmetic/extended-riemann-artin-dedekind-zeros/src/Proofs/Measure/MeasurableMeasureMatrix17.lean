module

public import Proofs.Measure.MeasurableMeasureZmodDefs
public import Proofs.Measure.MeasureFilterDist28
import Proofs.Measure.MeasureZmodPrimeDefs22
import Proofs.Measure.MeasurableMeasureIntegralEqZero5
import Proofs.Measure.MeasurableMeasureIntegral104
import Proofs.Measure.MeasureMatrixDet30
import Proofs.Metric.DistNnrealFinsetEq12

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10207.AuxNs829

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}

variable {r m k : ℕ}

theorem aux_lem_17044 {R : Type*} [CommRing R] (aux_sym_1068 : m + k = r) (Z : Fin (r + 1) → R) (s : R) (i : Fin (m + 1)) :
    (((k + (i : ℕ)).choose k : ℕ) : R) * aux_sym_8814 s Z ⟨k + (i : ℕ), by have := i.isLt; omega⟩ =
      aux_sym_8814 s (aux_sym_60 r k m Z) i := by
  subst aux_sym_1068
  classical
  set complexDef_413 : ℕ → R := fun l => if h : l < m + k + 1 then Z ⟨l, h⟩ else 0 with h_step_5775
  have aux_sym_6793 : ∀ (j : ℕ) (hj : j < m + k + 1), aux_sym_8814 s Z ⟨j, hj⟩ =
      ∑ l ∈ Finset.range (m + k + 1), ((l.choose j : ℕ) : R) * s ^ (l - j) * complexDef_413 l := by
    intro j hj
    simp only [aux_sym_8814, Matrix.mulVec, dotProduct, matrixDef_314]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [h_step_5775, dif_pos l.isLt, Fin.eta]
  have aux_sym_4295 : aux_sym_8814 s (aux_sym_60 (m + k) k m Z) i =
      ∑ x ∈ Finset.range (m + 1), ((x.choose (i : ℕ) : ℕ) : R) * s ^ (x - i) *
        ((((x + k).choose k : ℕ) : R) * complexDef_413 (x + k)) := by
    simp only [aux_sym_8814, Matrix.mulVec, dotProduct, matrixDef_314]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h1 : (l : ℕ) + k ≤ m + k := by omega
    have h2 : (l : ℕ) + k < m + k + 1 := by omega
    simp only [aux_sym_60, h_step_5775, dif_pos h1, dif_pos h2]
  have hc : ∀ x : ℕ, (k + (i : ℕ)).choose k * (k + x).choose (k + (i : ℕ)) = x.choose i * (k + x).choose k := by
    intro x
    by_cases hix : (i : ℕ) ≤ x
    · have h := Nat.choose_mul (n := k + x) (k := k + (i : ℕ)) (s := k) (by omega)
      rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at h
      rw [mul_comm, h, mul_comm]
    · rw [Nat.choose_eq_zero_of_lt (by omega : k + x < k + (i : ℕ)), Nat.choose_eq_zero_of_lt (by omega : x < (i : ℕ))]
      simp
  rw [aux_sym_6793 (k + (i : ℕ)) (by omega), aux_sym_4295, show m + k + 1 = k + (m + 1) by ring, Finset.sum_range_add,
    Finset.sum_eq_zero (fun l hl => by
      rw [Finset.mem_range] at hl
      rw [Nat.choose_eq_zero_of_lt (by omega : l < k + (i : ℕ))]
      simp), zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Nat.add_sub_add_left, show x + k = k + x from add_comm x k]
  have hcR : (((k + (i : ℕ)).choose k : ℕ) : R) * (((k + x).choose (k + (i : ℕ)) : ℕ) : R) =
      ((x.choose (i : ℕ) : ℕ) : R) * (((k + x).choose k : ℕ) : R) := by rw [← Nat.cast_mul, ← Nat.cast_mul, hc x]
  linear_combination (s ^ (x - (i : ℕ)) * complexDef_413 (k + x)) * hcR

theorem eq_of_zmod_lem_374 (hpr : r < p) (aux_sym_1068 : m + k = r) {a : aux_decl_584 m} (ha : auxDef_3059 n a)
    {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)} (aux_sym_5944 : AuxNs2909 Z) (v : ℤ) :
    zmodDef_34 S n (aux_decl_837 r k a) Z v = zmodDef_34 S n a (fun ω => aux_sym_60 r k m (Z ω)) v := by
  subst aux_sym_1068
  classical
  have h_step_33499 : AuxNs2909 fun ω => aux_sym_8814 (v : ZMod (p ^ n)) (Z ω) := AuxNs829.AuxNs1417.of_zmod_lem_269 aux_sym_5944 _
  obtain ⟨ℒ, h_step_50765, hmem, -, -⟩ := S.eq_zero_of_zmod_lem_25 (E := fun α ω => aux_sym_8814 (v : ZMod (p ^ n)) (Z ω) α) h_step_33499
  let i : Fin (m + 1) ↪ Fin (m + k + 1) :=
    ⟨fun l => ⟨k + (l : ℕ), by omega⟩, fun a b h => by simpa [Fin.ext_iff] using h⟩
  have hi : ∀ l, ((i l : Fin (m + k + 1)) : ℕ) = k + l := fun l => rfl
  have aux_sym_8976 : ∀ α : Fin (m + k + 1), (α : ℕ) < k → aux_decl_837 (m + k) k a α = 0 := by
    intro α hα
    funext j μ
    simp only [aux_decl_837]
    rw [dif_neg (fun h => absurd h.1 (by omega))]
    rfl
  have h_step_30432 : ∀ α : Fin (m + k + 1), (hα : k ≤ (α : ℕ)) →
      aux_decl_837 (m + k) k a α = a ⟨(α : ℕ) - k, by omega⟩ := by
    intro α hα
    funext j μ
    simp only [aux_decl_837]
    rw [dif_pos ⟨hα, by omega⟩]
  have hu : ∀ α, aux_sym_9833.zmodPrimeNnrealDef_6 S n (aux_decl_837 (m + k) k a α) (fun ω => aux_sym_8814 (v : ZMod (p ^ n)) (Z ω) α) ∈ ℒ := by
    intro α
    by_cases hα : k ≤ (α : ℕ)
    · rw [h_step_30432 α hα]; exact hmem α _ (aux_sym_9833.Cone.aux_sym_6999 S (ha _))
    · rw [aux_sym_8976 α (by omega), aux_sym_9833.Cone.aux_eq_zero_lem_1251 S (AuxNs829.AuxNs1417.aux_lem_25377 h_step_33499 α)]; exact h_step_50765.zero
  simp only [zmodDef_34, aux_sym_9833.Cone.aux_decl_413]
  rw [h_step_50765.finset_eq_lem_158 i hu ?_]
  · refine aux_eq_lem_11186 fun l _ => ?_
    have aux_sym_7039 : aux_decl_837 (m + k) k a (i l) = a l := by
      rw [h_step_30432 (i l) (by rw [hi]; omega)]
      exact congrArg a (Fin.ext (by simp only [hi]; omega))
    have hcop : Nat.Coprime ((k + (l : ℕ)).choose k) (p ^ n) := by
      apply Nat.Coprime.pow_right
      rw [Nat.coprime_comm, (Fact.out : p.Prime).coprime_iff_not_dvd]
      intro hd
      have h1 : p ∣ (k + (l : ℕ)).factorial := by
        rw [← Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k l)]
        exact Dvd.dvd.mul_right (Dvd.dvd.mul_right hd _) _
      have := ((Fact.out : p.Prime).dvd_factorial).1 h1
      have := l.isLt
      omega
    have aux_sym_1270 : (fun ω => aux_sym_8814 (v : ZMod (p ^ n)) (aux_sym_60 (m + k) k m (Z ω)) l) =
        fun ω => (ZMod.unitOfCoprime _ hcop : ZMod (p ^ n)) * aux_sym_8814 (v : ZMod (p ^ n)) (Z ω) (i l) := by
      funext ω
      rw [ZMod.coe_unitOfCoprime, ← aux_lem_17044 rfl (Z ω) _ l]
      rfl
    simp only [Function.comp_apply]
    rw [aux_sym_7039, aux_sym_1270, aux_sym_9833.Cone.eq_of_zmod_lem_334 S (ha l) _ (AuxNs829.AuxNs1417.aux_lem_25377 h_step_33499 (i l))]
  · intro α hα
    have := α.isLt
    have hlt : (α : ℕ) < k := by
      by_contra aux_sym_1561
      exact hα ⟨⟨(α : ℕ) - k, by omega⟩, Fin.ext (by rw [hi]; show k + ((α : ℕ) - k) = α; omega)⟩
    show aux_sym_9833.zmodPrimeNnrealDef_6 S n (aux_decl_837 (m + k) k a α) (fun ω => aux_sym_8814 (v : ZMod (p ^ n)) (Z ω) α) = 0
    rw [aux_sym_8976 α hlt]
    exact aux_sym_9833.Cone.aux_eq_zero_lem_1251 S (AuxNs829.AuxNs1417.aux_lem_25377 h_step_33499 α)

private theorem of_nnreal_lem_60 {ϖ : ℝ≥0} {f : ℝ → ℕ} (hf : AuxNs3906 p n ϖ f) (c : ℕ) :
    aux_sym_9833.AuxNs5949 n (ϖ • (c • aux_sym_294 f)) := by
  refine ⟨fun j => ?_, ⟨ϖ * c, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · show Measurable fun μ => ϖ • (c • (if j < f μ then (1 : ℝ≥0) else 0))
    exact (measurable_from_nat (f := fun q => ϖ • (c • (if j < q then (1 : ℝ≥0) else 0)))).comp hf.measurable
  · show ϖ • (c • (if j < f μ then (1 : ℝ≥0) else 0)) ≤ ϖ * c
    split_ifs <;> simp
  · show ϖ • (c • (if j + 1 < f μ then (1 : ℝ≥0) else 0)) ≤ ϖ • (c • (if j < f μ then (1 : ℝ≥0) else 0))
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (by omega : j < f μ) h2
    · simp
    · exact le_rfl
  · funext μ
    show ϖ • (c • (if j < f μ then (1 : ℝ≥0) else 0)) = 0
    rw [if_neg (by have := hf.le μ; omega), _root_.smul_zero, _root_.smul_zero]

theorem le_of_zmod_nnreal_lem_17 (hW : aux_sym_9833.auxDef_5356) (hpr : r < p) (hn : 1 ≤ n) {ϖ : ℝ≥0} {f : ℝ → ℕ}
    (hf : AuxNs3906 p n ϖ f) (aux_sym_1068 : m + k = r) {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)} (aux_sym_5944 : AuxNs2909 Z) :
    aux_decl_212 S n ϖ m k f (fun ω => aux_sym_60 r k m (Z ω)) =
      ϖ⁻¹ • aux_sym_312 p (auxDef_8627 p)
        (aux_sym_8347 S n (aux_decl_837 r k (ϖ • auxDef_9918 (m := m) (fun i => 3 * (m - i)) f))
          (aux_decl_837 r k (ϖ • auxDef_9918 (m := m) (fun i => 3 * (m - i)) f))
          (ϖ • auxDef_9918 (m := r) (fun i => if (i : ℕ) ≤ m then 4 * (r - i) else 0) f) Z) (AuxNs269.aux_sym_205 p (some 0)) := by
  subst aux_sym_1068
  classical
  have hrows : auxDef_3059 n (ϖ • auxDef_9918 (m := m) (fun i => 3 * (m - i)) f) := fun i => of_nnreal_lem_60 hf _
  have hinf : zmodDef_173 S n (ϖ • auxDef_9918 (m := m) (fun i => 4 * (m - i + k)) f) (fun ω => aux_sym_60 (m + k) k m (Z ω)) =
      zmodDef_173 S n (ϖ • auxDef_9918 (m := m + k) (fun i => if (i : ℕ) ≤ m then 4 * (m + k - i) else 0) f) Z := by
    obtain ⟨ℒ, h_step_50765, hmem, -, -⟩ := S.eq_zero_of_zmod_lem_25 (E := fun α ω => Z ω α) aux_sym_5944
    let i : Fin (m + 1) ↪ Fin (m + k + 1) :=
      ⟨fun l => ⟨k + (l : ℕ), by omega⟩, fun a b h => by simpa [Fin.ext_iff] using h⟩
    have hi : ∀ l, ((i l : Fin (m + k + 1)) : ℕ) = k + l := fun l => rfl
    have hu : ∀ α, aux_sym_9833.zmodPrimeNnrealDef_6 S n ((ϖ • auxDef_9918 (m := m + k)
        (fun i => if (i : ℕ) ≤ m then 4 * (m + k - i) else 0) f) (Fin.rev α)) (fun ω => Z ω α) ∈ ℒ :=
      fun α => hmem α _ (aux_sym_9833.Cone.aux_sym_6999 S (of_nnreal_lem_60 hf _))
    simp only [zmodDef_173, aux_sym_9833.Cone.aux_decl_413, Function.comp_apply]
    rw [h_step_50765.finset_eq_lem_158 i hu ?_]
    · refine aux_eq_lem_11186 fun l _ => ?_
      simp only [Function.comp_apply]
      have hl := l.isLt
      have h_step_28251 : ((Fin.rev (i l) : Fin (m + k + 1)) : ℕ) = m - l := by rw [Fin.val_rev, hi]; omega
      have h_step_938 : ((Fin.rev l : Fin (m + 1)) : ℕ) = m - l := by rw [Fin.val_rev]; omega
      have aux_sym_10077 : (ϖ • auxDef_9918 (m := m + k) (fun i => if (i : ℕ) ≤ m then 4 * (m + k - i) else 0) f)
          (Fin.rev (i l)) = (ϖ • auxDef_9918 (m := m) (fun i => 4 * (m - i + k)) f) (Fin.rev l) := by
        show ϖ • ((if ((Fin.rev (i l) : Fin (m + k + 1)) : ℕ) ≤ m then 4 * (m + k - (Fin.rev (i l) : ℕ)) else 0) •
          aux_sym_294 f) = ϖ • ((4 * (m - (Fin.rev l : ℕ) + k)) • aux_sym_294 f)
        have e : 4 * (m + k - (m - (l : ℕ))) = 4 * (m - (m - (l : ℕ)) + k) := by omega
        rw [h_step_28251, h_step_938, if_pos (Nat.sub_le m l), e]
      have hcop : Nat.Coprime ((k + (l : ℕ)).choose k) (p ^ n) := by
        apply Nat.Coprime.pow_right
        rw [Nat.coprime_comm, (Fact.out : p.Prime).coprime_iff_not_dvd]
        intro hd
        have h1 : p ∣ (k + (l : ℕ)).factorial := by
          rw [← Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k l)]
          exact Dvd.dvd.mul_right (Dvd.dvd.mul_right hd _) _
        have := ((Fact.out : p.Prime).dvd_factorial).1 h1
        omega
      have aux_sym_1270 : (fun ω => aux_sym_60 (m + k) k m (Z ω) l) =
          fun ω => (ZMod.unitOfCoprime _ hcop : ZMod (p ^ n)) * Z ω (i l) := by
        funext ω
        rw [ZMod.coe_unitOfCoprime]
        simp only [aux_sym_60]
        rw [dif_pos (by omega)]
        exact congrArg₂ (· * ·) (by rw [Nat.add_comm (l : ℕ) k])
          (congrArg (Z ω) (Fin.ext (by rw [hi]; show (l : ℕ) + k = k + l; omega)))
      rw [aux_sym_10077, aux_sym_1270]
      exact aux_sym_9833.Cone.eq_of_zmod_lem_334 S (of_nnreal_lem_60 hf _ :
        aux_sym_9833.AuxNs5949 n ((ϖ • auxDef_9918 (m := m) (fun i => 4 * (m - i + k)) f) (Fin.rev l))) _
        (AuxNs829.AuxNs1417.aux_lem_25377 aux_sym_5944 (i l))
    · intro α hα
      have := α.isLt
      have hlt : (α : ℕ) < k := by
        by_contra aux_sym_1561
        exact hα ⟨⟨(α : ℕ) - k, by omega⟩, Fin.ext (by rw [hi]; show k + ((α : ℕ) - k) = α; omega)⟩
      have hz : (ϖ • auxDef_9918 (m := m + k) (fun i => if (i : ℕ) ≤ m then 4 * (m + k - i) else 0) f)
          (Fin.rev α) = 0 := by
        show ϖ • ((if ((Fin.rev α : Fin (m + k + 1)) : ℕ) ≤ m then 4 * (m + k - (Fin.rev α : ℕ)) else 0) •
          aux_sym_294 f) = 0
        rw [if_neg (by rw [Fin.val_rev]; omega), zero_smul, _root_.smul_zero]
      show aux_sym_9833.zmodPrimeNnrealDef_6 S n _ (fun ω => Z ω α) = 0
      rw [hz]
      exact aux_sym_9833.Cone.aux_eq_zero_lem_1251 S (AuxNs829.AuxNs1417.aux_lem_25377 aux_sym_5944 α)
  have aux_sym_9320 : aux_sym_8347 S n (ϖ • auxDef_9918 (m := m) (fun i => 3 * (m - i)) f) (ϖ • auxDef_9918 (m := m) (fun i => 3 * (m - i)) f)
      (ϖ • auxDef_9918 (m := m) (fun i => 4 * (m - i + k)) f) (fun ω => aux_sym_60 (m + k) k m (Z ω)) =
      aux_sym_8347 S n (aux_decl_837 (m + k) k (ϖ • auxDef_9918 (m := m) (fun i => 3 * (m - i)) f))
        (aux_decl_837 (m + k) k (ϖ • auxDef_9918 (m := m) (fun i => 3 * (m - i)) f))
        (ϖ • auxDef_9918 (m := m + k) (fun i => if (i : ℕ) ≤ m then 4 * (m + k - i) else 0) f) Z := by
    funext w
    unfold aux_sym_8347
    split_ifs
    · exact hinf
    · exact (eq_of_zmod_lem_374 S hpr rfl hrows aux_sym_5944 (-2)).symm
    · exact (eq_of_zmod_lem_374 S hpr rfl hrows aux_sym_5944 (-1)).symm
  unfold aux_decl_212
  rw [aux_sym_9320]

end aux_sym_10207.aux_sym_305
