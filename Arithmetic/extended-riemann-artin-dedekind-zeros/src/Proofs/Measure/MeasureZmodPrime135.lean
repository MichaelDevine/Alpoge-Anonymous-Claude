module
public import Proofs.Measure.MeasureMatrixZmod11
public import Proofs.Submodule.SubmodulePrimeFilterDefs2
public import Proofs.Measure.MeasureMatrixZmod17
public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.Measure.MeasurableMeasureZmod28

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {r n : ℕ}
  {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)}

open Classical in
def zmodDef_126 (U : Set ℝ) (a : aux_decl_584 r) (Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)) (v₁ v₂ : OnePoint (ZMod p))
    (ℓ : OnePoint (ZMod p) → AuxNs269) (v : OnePoint (ZMod p)) : W.M.F :=
  if v = v₁ ∨ v = v₂ then zmodDef_159 S n (auxDef_280 r n (aux_sym_9676 U)) Z (ℓ v) else zmodDef_159 S n a Z (ℓ v)

open Classical in
theorem nnreal_card_of_zmod_lem_2 (hW : aux_sym_9833.auxDef_5356) (hn : 1 ≤ n) (aux_sym_5944 : AuxNs2909 Z) {U : Set ℝ} (hUo : IsOpen U)
    (hUI : U ⊆ aux_decl_165 p) {lam : ℝ≥0} (h_step_11736 : AuxNs149 p (aux_sym_9676 U) lam) {a : aux_decl_584 r} (ha : auxDef_3059 n a)
    (haI : auxDef_13596 p a) (h_step_30175 : nnrealDef_23 p (fun μ => μ.toNNReal) a) (haU : ∀ i j, ∀ μ ∉ U, a i j μ = 0)
    {v₁ v₂ : OnePoint (ZMod p)} (h₁₂ : v₁ ≠ v₂) {K : Finset (OnePoint (ZMod p))} (h₁ : v₁ ∉ K)
    (h₂ : v₂ ∉ K) (ℓ : OnePoint (ZMod p) → AuxNs269) (hℓ : ∀ v, (ℓ v).aux_sym_205 p = v) (s : OnePoint (ZMod p)) :
    aux_sym_312 p (insert v₁ (insert v₂ K)) (zmodDef_126 S U a Z v₁ v₂ ℓ) s =
      (K.card : ℝ≥0) • zmodDef_159 S n a Z (ℓ s) ⊞₂ zmodDef_34 S n (aux_sym_10817 r n (aux_sym_9676 U)) Z 0 := by
  set A := zmodDef_159 S n a Z (ℓ s) with hA
  set V := zmodDef_34 S n (aux_sym_10817 r n (aux_sym_9676 U)) Z 0 with hV
  set κ : ℝ≥0 := (K.card : ℝ≥0) with hκ
  have h_step_27920 : (κ : ℝ) = K.card := by simp [hκ]
  have h_step_14260 : ∀ u : AuxNs269, aux_sym_2804 (zmodDef_159 S n a Z u) = aux_sym_2804 A := by
    intro u
    have h1 := aux_eq_lem_2989 S ha ha aux_sym_5944 u
    have h2 := aux_eq_lem_2989 S ha ha aux_sym_5944 (ℓ s)
    rw [aux_sym_2604] at h1 h2
    exact (pow_left_inj₀ (aux_sym_6881 _) (aux_sym_6881 _) two_ne_zero).mp (h1.trans h2.symm)
  have hm₁ : v₁ ∉ insert v₂ K := by simp [h₁₂, h₁]
  have hd : dist (aux_sym_312 p (insert v₁ (insert v₂ K)) (zmodDef_126 S U a Z v₁ v₂ ℓ) s) V ≤ (κ : ℝ) * aux_sym_2804 A := by
    have hP := AuxNs668.eq_of_zmod_nnreal_lem_43 S hW hn aux_sym_5944 hUo hUI h_step_11736 h₁₂ h₁ h₂ ℓ hℓ s
    rw [← hV] at hP
    rw [← hP]
    refine (aux_sym_4249.aux_sym_1256.AuxNs5099.dist_sum_le_lem_34 _ _).trans ?_
    rw [Finset.sum_insert hm₁, Finset.sum_insert h₂]
    have e1 : dist (zmodDef_126 S U a Z v₁ v₂ ℓ v₁) (AuxNs668.zmodDef_117 S U Z v₁ v₂ ℓ v₁) = 0 := by
      simp [zmodDef_126, AuxNs668.zmodDef_117]
    have e2 : dist (zmodDef_126 S U a Z v₁ v₂ ℓ v₂) (AuxNs668.zmodDef_117 S U Z v₁ v₂ ℓ v₂) = 0 := by
      simp [zmodDef_126, AuxNs668.zmodDef_117]
    have aux_sym_7858 : ∑ v ∈ K, dist (zmodDef_126 S U a Z v₁ v₂ ℓ v) (AuxNs668.zmodDef_117 S U Z v₁ v₂ ℓ v) =
        ∑ _v ∈ K, aux_sym_2804 A := by
      refine Finset.sum_congr rfl fun v aux_sym_6589 => ?_
      have hv1 : v ≠ v₁ := fun e => h₁ (e ▸ aux_sym_6589)
      have aux_sym_3543 : v ≠ v₂ := fun e => h₂ (e ▸ aux_sym_6589)
      simp only [zmodDef_126, AuxNs668.zmodDef_117, hv1, aux_sym_3543, or_self, if_false]
      exact h_step_14260 (ℓ v)
    rw [e1, e2, aux_sym_7858, Finset.sum_const, nsmul_eq_mul, h_step_27920]
    simp
  have aux_sym_8976 : (K.card : ℝ) * aux_sym_2804 A ^ 2 + aux_sym_6129 V A ≤
      aux_sym_6129 (aux_sym_312 p (insert v₁ (insert v₂ K)) (zmodDef_126 S U a Z v₁ v₂ ℓ) s) A :=
    AuxNs668.card_le_of_zmod_nnreal_lem_11 S hW hn aux_sym_5944 hUo hUI h_step_11736 ha haI h_step_30175 haU h₁₂ h₁ h₂ ℓ hℓ s
  set h := aux_sym_312 p (insert v₁ (insert v₂ K)) (zmodDef_126 S U a Z v₁ v₂ ℓ) s with hh
  have h_step_44927 : (κ : ℝ) * aux_sym_6129 h A + aux_sym_6129 h V ≤ aux_sym_6129 h (κ • A ⊞₂ V) := by
    have h1 := aux_sym_10020.aux_lem_27896 h (κ • A) V
    have e : aux_sym_6129 h (κ • A) = κ * aux_sym_6129 h A := by
      have h2 := aux_sym_10020.aux_sym_3973 1 κ h A
      rwa [one_smul, NNReal.coe_one, one_mul] at h2
    linarith
  have h_step_1720 : aux_sym_6129 (κ • A) V = κ * aux_sym_6129 A V := by
    have h2 := aux_sym_10020.aux_sym_3973 κ 1 A V
    rwa [one_smul, NNReal.coe_one, mul_one] at h2
  have h_step_47773 : dist h V ^ 2 ≤ ((κ : ℝ) * aux_sym_2804 A) ^ 2 := pow_le_pow_left₀ dist_nonneg hd 2
  rw [aux_sym_10020.dist_lem] at h_step_47773
  have hc := aux_sym_10020.aux_sym_876 V A
  have h_step_18868 : (0 : ℝ) ≤ κ := κ.2
  have hmul := mul_le_mul_of_nonneg_left aux_sym_8976 h_step_18868
  have hsq : dist h (κ • A ⊞₂ V) ^ 2 ≤ 0 := by
    rw [aux_sym_10020.dist_lem, aux_sym_10020.aux_eq_lem_15214, aux_sym_10020.aux_eq_lem_14871, h_step_1720]
    rw [h_step_27920] at h_step_44927 h_step_47773 hmul ⊢
    nlinarith
  have hle : dist h (κ • A ⊞₂ V) ≤ 0 := by nlinarith [dist_nonneg (x := h) (y := κ • A ⊞₂ V)]
  exact dist_le_zero.mp hle

end aux_sym_10207.AuxNs829
