module
public import Proofs.Measure.MeasureIntegrableIntegralLe80
public import Proofs.Matrix.MatrixDetIdealLe2
public import Proofs.Measure.MeasureIntegrableIntegral68
import Proofs.Ideal.IdealRingHomDistEq
import Proofs.Ideal.IdealRingHomNnrealEq

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 aux_sym_10033

namespace aux_sym_5890
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : aux_sym_3844.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : AuxNs281 𝔽 O M P 𝔓} {ι : O →+* aux_sym_7243 P} {R : aux_sym_3844.{0} (aux_sym_7243 P)}
  (Z : aux_sym_5890 B ι R)


theorem sum_le_of_dist_nnreal_lem_2 {k : ℕ} (D : aux_sym_10033.AuxStruct29 M k) {lo hi : ℝ≥0} (hlo : 0 < lo) {V : Type} [Fintype V]
    (u : V → O) (hu : Function.Injective fun v => ι (u v)) {T₀ h_step_15948 F₁ : M.F} (F₂ : V → M.F)
    (hT : Z.auxDef_6224 T₀ ⊞₂ Z.auxDef_6224 h_step_15948 = 0) (hF : ∀ v, Z.auxDef_6224 F₁ ⊞₂ Z.auxDef_6224 (F₂ v) = Z.auxDef_6224 T₀) {n q : ℕ}
    (hq : 2 * n ≤ q) {y : M.F} (x : V → M.F) (hy : AuxNs2652 y n) (hx : ∀ v, AuxNs2652 (x v) n) {δ : ℝ}
    (h_step_33282 : dist y (hi • F₁) ≤ δ) (hxd : ∀ v, dist (x v) (lo • F₂ v) ≤ δ) {α₁ α₂ b r : ℝ}
    (h₁ : α₁ ≤ D.aux_sym_228.matrixDef_241 (aux_sym_439 OnePoint.infty) y n - D.aux_sym_228.aux_sym_92)
    (h₂ : ∀ v, α₂ ≤ D.aux_sym_228.matrixDef_241 (toF !![(1 : O), -u v; 0, 1]) (x v) n) (hb : -b ≤ ∑ w, aux_sym_6129 (D.z w) h_step_15948)
    (hr : aux_sym_2804 (D.aux_sym_228.aux_sym_347 (0, 1)) ≤ r) (v' : V) :
    ∑ v, Z.aux_sym_83 D.aux_sym_228 (ι (u v) : OnePoint (aux_sym_7243 P)) q ≤
      (hi / lo : ℝ) * Z.aux_sym_83 D.aux_sym_228 (ι (u v') : OnePoint (aux_sym_7243 P)) q +
        ((hi : ℝ) * b - α₁ - (hi / lo : ℝ) * α₂ + (1 + (hi / lo : ℝ)) * δ * r) := by
  classical
  set κ : ℝ := (hi / lo : ℝ) with h_step_34691
  have h_step_50089 : (0 : ℝ) < lo := by exact_mod_cast hlo
  have h_step_18868 : 0 ≤ κ := div_nonneg (NNReal.coe_nonneg hi) h_step_50089.le
  have h_step_11201 : κ * lo = hi := by rw [h_step_34691]; field_simp
  have hr0 : 0 ≤ r := le_trans (aux_sym_10020.aux_sym_6881 _) hr
  set aux_sym_1878 : OnePoint (aux_sym_7243 P) := (ι (u v') : OnePoint (aux_sym_7243 P)) with hxv
  set p : aux_sym_7243 P × aux_sym_7243 P := aux_sym_1536 (aux_sym_439 aux_sym_1878) with h_step_493
  have hp : p ≠ 0 := by
    intro h0
    have h2 : p.2 = 1 := rfl
    rw [h0] at h2
    exact zero_ne_one h2
  set H := Z.aux_sym_6016 D.aux_sym_228 p with hH
  have hp' : ((0 : 𝔽), (1 : 𝔽)) ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.snd h0)
  have h_step_38948 : aux_sym_2804 H ≤ r := by
    have h_step_25479 := Z.aux_eq_lem_7280 D.aux_sym_228 hp hp'
    have h1 : aux_sym_2804 H ^ 2 = aux_sym_2804 (D.aux_sym_228.aux_sym_347 (0, 1)) ^ 2 := by
      rw [aux_sym_6440.integral_eq_lem_94, aux_sym_6440.integral_eq_lem_94, hH, h_step_25479]
    have ha := aux_sym_10020.aux_sym_6881 H
    have hb' := aux_sym_10020.aux_sym_6881 (D.aux_sym_228.aux_sym_347 (0, 1))
    nlinarith
  have hV : OnePoint.infty ∉ Finset.univ.image fun v => (ι (u v) : OnePoint (aux_sym_7243 P)) := by
    simp [Finset.mem_image]
  have hI := Z.sum_le_of_finset_lem_60 D.aux_sym_228 hy (Finset.univ.image fun v => (ι (u v) : OnePoint (aux_sym_7243 P))) hV q hp
  rw [Finset.sum_image (fun a _ b _ hab => hu (OnePoint.coe_injective hab)), aux_sym_10020.aux_sym_876] at hI
  have hg : (!![(1 : O), -u v'; 0, 1]).det = 1 := by simp [Matrix.det_fin_two]
  have hgx : (!![(1 : O), -u v'; 0, 1]).map ι = aux_sym_439 aux_sym_1878 := by
    rw [show aux_sym_439 aux_sym_1878 = !![1, -ι (u v'); 0, 1] from rfl]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have h_step_41930 := Z.le_of_matrix_det_lem_46 D.aux_sym_228 hg hgx (hx v') hq
  rw [aux_sym_10020.aux_sym_876, ← h_step_493, ← hH] at h_step_41930
  have hpos := Z.sum_le_lem_154 D hp h_step_15948
  rw [← hH] at hI hpos
  have h_step_12530 := aux_sym_10020.aux_lem_27896 H (Z.auxDef_6224 T₀) (Z.auxDef_6224 h_step_15948)
  rw [hT, aux_sym_10020.aux_eq_zero_lem_235] at h_step_12530
  have h_step_30878 := aux_sym_10020.aux_lem_27896 H (Z.auxDef_6224 F₁) (Z.auxDef_6224 (F₂ v'))
  rw [hF v'] at h_step_30878
  have hy1 : |aux_sym_6129 H (Z.auxDef_6224 y) - aux_sym_6129 H (Z.auxDef_6224 (hi • F₁))| ≤ aux_sym_2804 H * dist (Z.auxDef_6224 y) (Z.auxDef_6224 (hi • F₁)) :=
    aux_sym_10020.aux_le_lem_3977 _ _ _
  have hx1 : |aux_sym_6129 H (Z.auxDef_6224 (x v')) - aux_sym_6129 H (Z.auxDef_6224 (lo • F₂ v'))| ≤
      aux_sym_2804 H * dist (Z.auxDef_6224 (x v')) (Z.auxDef_6224 (lo • F₂ v')) := aux_sym_10020.aux_le_lem_3977 _ _ _
  have hdy : dist (Z.auxDef_6224 y) (Z.auxDef_6224 (hi • F₁)) ≤ δ := le_trans (Z.dist_le_lem_162 _ _) h_step_33282
  have hdx : dist (Z.auxDef_6224 (x v')) (Z.auxDef_6224 (lo • F₂ v')) ≤ δ := le_trans (Z.dist_le_lem_162 _ _) (hxd v')
  rw [Z.eq_of_nnreal_lem_449, aux_sym_10020.eq_of_nnreal_lem_359] at hy1
  rw [Z.eq_of_nnreal_lem_449] at hdy
  rw [Z.eq_of_nnreal_lem_449, aux_sym_10020.eq_of_nnreal_lem_359] at hx1
  rw [Z.eq_of_nnreal_lem_449] at hdx
  have hny : aux_sym_2804 H * dist (Z.auxDef_6224 y) (hi • Z.auxDef_6224 F₁) ≤ r * δ :=
    mul_le_mul h_step_38948 hdy dist_nonneg hr0
  have hnx : aux_sym_2804 H * dist (Z.auxDef_6224 (x v')) (lo • Z.auxDef_6224 (F₂ v')) ≤ r * δ :=
    mul_le_mul h_step_38948 hdx dist_nonneg hr0
  have hy2 := (abs_le.1 hy1).2
  have hx2 := (abs_le.1 hx1).2
  have hc : (lo : ℝ) * aux_sym_6129 H (Z.auxDef_6224 (F₂ v')) ≥ α₂ - Z.aux_sym_83 D.aux_sym_228 aux_sym_1878 q - r * δ := by
    have := h₂ v'; linarith
  have hc' : (hi : ℝ) * aux_sym_6129 H (Z.auxDef_6224 (F₂ v')) ≥ κ * (α₂ - Z.aux_sym_83 D.aux_sym_228 aux_sym_1878 q - r * δ) := by
    have := mul_le_mul_of_nonneg_left hc h_step_18868
    rw [← h_step_11201]; nlinarith [this]
  have hbt : aux_sym_6129 H (Z.auxDef_6224 T₀) ≤ b := by linarith
  have ha : (hi : ℝ) * aux_sym_6129 H (Z.auxDef_6224 F₁) ≤ (hi : ℝ) * (b - aux_sym_6129 H (Z.auxDef_6224 (F₂ v'))) :=
    mul_le_mul_of_nonneg_left (by linarith) (NNReal.coe_nonneg hi)
  nlinarith [h₁, hI, h_step_41930, hy2, hny, hc', ha]

theorem sum_le_of_card_lem_12 {V : Type} [Fintype V] [Nonempty V] (f : V → ℝ) (hf : ∀ v, 0 ≤ f v)
    {κ o θ : ℝ} (hθ : 0 < θ) (h_step_37396 : θ ≤ 1) (hκ : κ ≤ (Fintype.card V : ℝ) * (1 - θ))
    (h_step_2030 : ∀ v', ∑ v, f v ≤ κ * f v' + o) : ∑ v, f v ≤ (1 / θ) * max o 0 := by
  classical
  obtain ⟨aux_sym_4233, -, aux_sym_2099⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  set m := f aux_sym_4233 with hm
  have hm0 : 0 ≤ m := hf aux_sym_4233
  have hsum : (Fintype.card V : ℝ) * m ≤ ∑ w, f w := by
    have := Finset.sum_le_sum fun w (hw : w ∈ Finset.univ) => aux_sym_2099 w hw
    rwa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  have hk := h_step_2030 aux_sym_4233
  have h_step_24126 : κ * m ≤ (Fintype.card V : ℝ) * (1 - θ) * m := mul_le_mul_of_nonneg_right hκ hm0
  set M := max o 0 with hM
  have h_step_40889 : o ≤ M := le_max_left _ _
  have aux_sym_7333 : 0 ≤ M := le_max_right _ _
  have h_step_1672 : (Fintype.card V : ℝ) * m * θ ≤ M := by nlinarith
  have h_step_1237 : (Fintype.card V : ℝ) * m ≤ M / θ := by rw [le_div_iff₀ hθ]; linarith
  have h1 : (1 / θ) * M = M / θ := by ring
  rw [h1]
  have h4 : (Fintype.card V : ℝ) * m * (1 - θ) ≤ M / θ * (1 - θ) :=
    mul_le_mul_of_nonneg_right h_step_1237 (by linarith)
  have h5 : M / θ * (1 - θ) + M = M / θ := by field_simp; ring
  have aux_sym_10106 : (Fintype.card V : ℝ) * (1 - θ) * m = (Fintype.card V : ℝ) * m * (1 - θ) := by ring
  rw [← hm] at hk
  linarith

theorem aux_lem_9884 {k : ℕ} (D : aux_sym_10033.AuxStruct29 M k) {lo hi : ℝ≥0} (hlo : 0 < lo) (hlh : lo ≤ hi) {θ : ℝ} (hθ : 0 < θ)
    (h_step_37396 : θ ≤ 1) {V : Type} [Fintype V] [Nonempty V] (u : V → O) (hu : Function.Injective fun v => ι (u v))
    (h_step_28292 : (hi / lo : ℝ) ≤ (Fintype.card V : ℝ) * (1 - θ)) {T₀ h_step_15948 F₁ : M.F} (F₂ : V → M.F)
    (hT : Z.auxDef_6224 T₀ ⊞₂ Z.auxDef_6224 h_step_15948 = 0) (hF : ∀ v, Z.auxDef_6224 F₁ ⊞₂ Z.auxDef_6224 (F₂ v) = Z.auxDef_6224 T₀) {n q : ℕ}
    (hq : 2 * n ≤ q) {y : M.F} (x : V → M.F) (hy : AuxNs2652 y n) (hx : ∀ v, AuxNs2652 (x v) n) {δ : ℝ}
    (h_step_33282 : dist y (hi • F₁) ≤ δ) (hxd : ∀ v, dist (x v) (lo • F₂ v) ≤ δ) {α₁ α₂ b r : ℝ}
    (h₁ : α₁ ≤ D.aux_sym_228.matrixDef_241 (aux_sym_439 OnePoint.infty) y n - D.aux_sym_228.aux_sym_92)
    (h₂ : ∀ v, α₂ ≤ D.aux_sym_228.matrixDef_241 (toF !![(1 : O), -u v; 0, 1]) (x v) n) (hb : -b ≤ ∑ w, aux_sym_6129 (D.z w) h_step_15948)
    (hr : aux_sym_2804 (D.aux_sym_228.aux_sym_347 (0, 1)) ≤ r) (v : V) :
    Z.aux_sym_83 D.aux_sym_228 (ι (u v) : OnePoint (aux_sym_7243 P)) q ≤
      (1 + 1 / θ) * max ((hi : ℝ) * b - α₁ - (hi / lo : ℝ) * α₂ + (1 + (hi / lo : ℝ)) * δ * r) 0 := by
  classical
  have hS := sum_le_of_card_lem_12 (fun w => Z.aux_sym_83 D.aux_sym_228 (ι (u w) : OnePoint (aux_sym_7243 P)) q)
    (fun w => Z.aux_le_lem_9833 D.aux_sym_228 _ q) hθ h_step_37396 h_step_28292
    (Z.sum_le_of_dist_nnreal_lem_2 D hlo u hu F₂ hT hF hq x hy hx h_step_33282 hxd h₁ h₂ hb hr)
  have aux_sym_6589 : Z.aux_sym_83 D.aux_sym_228 (ι (u v) : OnePoint (aux_sym_7243 P)) q ≤ ∑ w, Z.aux_sym_83 D.aux_sym_228 (ι (u w) : OnePoint (aux_sym_7243 P)) q :=
    Finset.single_le_sum (f := fun w => Z.aux_sym_83 D.aux_sym_228 (ι (u w) : OnePoint (aux_sym_7243 P)) q)
      (fun w _ => Z.aux_le_lem_9833 D.aux_sym_228 _ q) (Finset.mem_univ v)
  have aux_sym_7333 := le_max_right ((hi : ℝ) * b - α₁ - (hi / lo : ℝ) * α₂ + (1 + (hi / lo : ℝ)) * δ * r) 0
  nlinarith

theorem sum_le_of_dist_nnreal_lem {k : ℕ} (D : aux_sym_10033.AuxStruct29 M k) {lo hi : ℝ≥0} (hlo : 0 < lo) (hlh : lo ≤ hi) {θ : ℝ}
    (hθ : 0 < θ) (h_step_37396 : θ ≤ 1) {V : Type} [Fintype V] [Nonempty V] (u : V → O)
    (hu : Function.Injective fun v => ι (u v)) (h_step_28292 : (hi / lo : ℝ) ≤ (Fintype.card V : ℝ) * (1 - θ))
    {T₀ h_step_15948 F₁ : M.F} (F₂ : V → M.F) (hT : Z.auxDef_6224 T₀ ⊞₂ Z.auxDef_6224 h_step_15948 = 0)
    (hF : ∀ v, Z.auxDef_6224 F₁ ⊞₂ Z.auxDef_6224 (F₂ v) = Z.auxDef_6224 T₀) {n q : ℕ} (hq : 2 * n ≤ q) {y : M.F} (x : V → M.F)
    (hy : AuxNs2652 y n) (hx : ∀ v, AuxNs2652 (x v) n) {δ : ℝ} (h_step_33282 : dist y (hi • F₁) ≤ δ)
    (hxd : ∀ v, dist (x v) (lo • F₂ v) ≤ δ) {α₁ α₂ b r : ℝ}
    (h₁ : α₁ ≤ D.aux_sym_228.matrixDef_241 (aux_sym_439 OnePoint.infty) y n - D.aux_sym_228.aux_sym_92)
    (h₂ : ∀ v, α₂ ≤ D.aux_sym_228.matrixDef_241 (toF !![(1 : O), -u v; 0, 1]) (x v) n) (hb : -b ≤ ∑ w, aux_sym_6129 (D.z w) h_step_15948)
    (hr : aux_sym_2804 (D.aux_sym_228.aux_sym_347 (0, 1)) ≤ r) :
    ∑ v, Z.aux_sym_83 D.aux_sym_228 (ι (u v) : OnePoint (aux_sym_7243 P)) q ≤
      (1 / θ) * max ((hi : ℝ) * b - α₁ - (hi / lo : ℝ) * α₂ + (1 + (hi / lo : ℝ)) * δ * r) 0 := by
  exact sum_le_of_card_lem_12 (fun w => Z.aux_sym_83 D.aux_sym_228 (ι (u w) : OnePoint (aux_sym_7243 P)) q)
    (fun w => Z.aux_le_lem_9833 D.aux_sym_228 _ q) hθ h_step_37396 h_step_28292
    (Z.sum_le_of_dist_nnreal_lem_2 D hlo u hu F₂ hT hF hq x hy hx h_step_33282 hxd h₁ h₂ hb hr)

end aux_sym_5890

end aux_sym_9833.Field
