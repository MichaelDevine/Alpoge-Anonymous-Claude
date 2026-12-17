import Proofs.Padic.PadicMatrixFinrank
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly157

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open aux_sym_4729.X
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_6671.aux_sym_6929
open Matrix
section h_step_15552
variable {K : Type} [Field K] {v : Val K} {ι κ : Type}
end h_step_15552
section h_step_9373
variable {n : ℕ} {K : Type} [Field K] {v : Val K}
end h_step_9373
section h_step_23544
variable {n : ℕ} {L : MatrixSumStruct n} {K : Type} [Field K] [CharZero K] {x : aux_sym_3583 n K} {π : ℤ → aux_sym_5046 n K}
end h_step_23544
section h_step_50392
variable {l : ℕ} [Fact l.Prime]
end h_step_50392
section h_step_1121
variable {n l : ℕ} [Fact l.Prime] {L : MatrixSumStruct n} {x : aux_sym_3583 n ℚ_[l]} {π : ℤ → aux_sym_5046 n ℚ_[l]}
end h_step_1121
section h_step_33347
variable {n : ℕ} {L : MatrixSumStruct n} {K : Type} [Field K] [CharZero K]
end h_step_33347
section h_step_16466
variable {n l : ℕ} [Fact l.Prime] {L : MatrixSumStruct n} {x : aux_sym_3583 n ℚ_[l]} {π : ℤ → aux_sym_5046 n ℚ_[l]}
end h_step_16466
section h_step_30531
variable {n : ℕ} {L : MatrixSumStruct n} {K : Type} [Field K] [CharZero K]
end h_step_30531
section h_step_4957
variable {n l : ℕ} [Fact l.Prime] {L : MatrixSumStruct n} {x : aux_sym_3583 n ℚ_[l]} {π : ℤ → aux_sym_5046 n ℚ_[l]}
end h_step_4957
section h_step_28249
variable {n : ℕ} {L : MatrixSumStruct n} {K : Type} [Field K]
variable [CharZero K]
end h_step_28249
instance [aux_sym_4729.T.Sc] {S : aux_sym_4729.T.AuxStruct232} {i : ℕ} (aux_sym_10302 aux_sym_7765 : ℕ) [aux_sym_4729.T.aux_sym_5701 S (aux_sym_4729.T.aux_sym_10453 ((aux_sym_10302 + 1) * aux_sym_7765 + ((aux_sym_10302 + 1) * aux_sym_7765 + (aux_sym_10302 + 1)))) i] :
    aux_sym_4729.T.aux_sym_5701 S (aux_sym_4729.T.aux_sym_10453 (auxDef_399 aux_sym_10302 aux_sym_7765)) i := aux_lem_24381 (b := (aux_sym_10302 + 1) * aux_sym_7765 + ((aux_sym_10302 + 1) * aux_sym_7765 + (aux_sym_10302 + 1))) le_rfl
instance [aux_sym_4729.T.Sc] {S : aux_sym_4729.T.AuxStruct232} {i : ℕ} (aux_sym_7491 aux_sym_10302 aux_sym_7765 : ℕ) [aux_sym_4729.T.aux_sym_5701 S (aux_sym_4729.T.aux_sym_10453 ((aux_sym_7491 + (aux_sym_10302 + 1)) * aux_sym_7765 + (aux_sym_7491 + (aux_sym_10302 + 1)))) i] :
    aux_sym_4729.T.aux_sym_5701 S (aux_sym_4729.T.aux_sym_10453 (auxDef_10066 aux_sym_7491 aux_sym_10302 aux_sym_7765)) i := aux_lem_24381 (b := (aux_sym_7491 + (aux_sym_10302 + 1)) * aux_sym_7765 + (aux_sym_7491 + (aux_sym_10302 + 1))) le_rfl
instance [aux_sym_4729.T.Sc] {S : aux_sym_4729.T.AuxStruct232} {i : ℕ} (aux_sym_7491 aux_sym_10302 aux_sym_7765 : ℕ) [aux_sym_4729.T.aux_sym_5701 S (aux_sym_4729.T.aux_sym_10453 (auxDef_399 aux_sym_10302 aux_sym_7765 + (auxDef_10066 aux_sym_7491 aux_sym_10302 aux_sym_7765 + 1))) i] :
    aux_sym_4729.T.aux_sym_5701 S (aux_sym_4729.T.aux_sym_10453 (auxDef_1593 aux_sym_7491 aux_sym_10302 aux_sym_7765)) i := aux_lem_24381 (b := auxDef_399 aux_sym_10302 aux_sym_7765 + (auxDef_10066 aux_sym_7491 aux_sym_10302 aux_sym_7765 + 1)) le_rfl
instance [aux_sym_4729.T.Sc] {S : aux_sym_4729.T.AuxStruct232} {i : ℕ} (aux_sym_7491 aux_sym_10302 aux_sym_7765 : ℕ) [aux_sym_4729.T.aux_sym_5701 S (aux_sym_4729.T.aux_sym_10453 (auxDef_1593 aux_sym_7491 aux_sym_10302 aux_sym_7765 * aux_sym_7765 + auxDef_1593 aux_sym_7491 aux_sym_10302 aux_sym_7765)) i] :
    aux_sym_4729.T.aux_sym_5701 S (aux_sym_4729.T.aux_sym_10453 (auxDef_12537 aux_sym_7491 aux_sym_10302 aux_sym_7765)) i := aux_lem_24381 (b := auxDef_1593 aux_sym_7491 aux_sym_10302 aux_sym_7765 * aux_sym_7765 + auxDef_1593 aux_sym_7491 aux_sym_10302 aux_sym_7765) le_rfl
instance [aux_sym_4729.T.Sc] {S : aux_sym_4729.T.AuxStruct232} {i : ℕ} (aux_sym_7491 aux_sym_10302 aux_sym_7765 : ℕ) [aux_sym_4729.T.aux_sym_5701 S (aux_sym_4729.T.aux_sym_10453 (auxDef_12537 aux_sym_7491 aux_sym_10302 aux_sym_7765 * aux_sym_7765 + auxDef_12537 aux_sym_7491 aux_sym_10302 aux_sym_7765)) i] :
    aux_sym_4729.T.aux_sym_5701 S (aux_sym_4729.T.aux_sym_10453 (auxDef_4569 aux_sym_7491 aux_sym_10302 aux_sym_7765)) i := aux_lem_24381 (b := auxDef_12537 aux_sym_7491 aux_sym_10302 aux_sym_7765 * aux_sym_7765 + auxDef_12537 aux_sym_7491 aux_sym_10302 aux_sym_7765) le_rfl
instance [aux_sym_4729.T.Sc] {S : aux_sym_4729.T.AuxStruct232} {i : ℕ} (aux_sym_7491 aux_sym_10302 aux_sym_7765 : ℕ) [aux_sym_4729.T.aux_sym_5701 S (aux_sym_4729.T.aux_sym_10453 (auxDef_4569 aux_sym_7491 aux_sym_10302 aux_sym_7765 + auxDef_10066 aux_sym_7491 aux_sym_10302 aux_sym_7765 + auxDef_399 aux_sym_10302 aux_sym_7765)) i] :
    aux_sym_4729.T.aux_sym_5701 S (aux_sym_4729.T.aux_sym_10453 (auxDef_11131 aux_sym_7491 aux_sym_10302 aux_sym_7765)) i := aux_lem_24381 (b := auxDef_4569 aux_sym_7491 aux_sym_10302 aux_sym_7765 + auxDef_10066 aux_sym_7491 aux_sym_10302 aux_sym_7765 + auxDef_399 aux_sym_10302 aux_sym_7765) le_rfl
theorem aux_lem_17771 [aux_sym_4729.T.Sc] (aux_sym_5325 : T.auxDef_9884) (fb : aux_sym_6671.aux_sym_6929.T.aux_sym_10213) (aux_sym_7514 : aux_sym_6671.aux_sym_6929.T.auxDef_14023) (aux_sym_2719 : aux_sym_6671.aux_sym_6929.T.auxDef_9297) : aux_sym_6671.aux_sym_6929.T.auxDef_12242 := by
  intro c
  obtain ⟨aux_sym_7491, h_step_48981⟩ := aux_sym_5325 c
  obtain ⟨aux_sym_10302, hCF⟩ := fb c
  obtain ⟨aux_sym_7765, h_step_43362⟩ := aux_sym_7514 c
  obtain ⟨aux_sym_1549, hCE⟩ := aux_sym_2719 c
  refine ⟨0, fun C _ => ⟨4 * (aux_sym_10302 + 2 * aux_sym_7491) + 2 * aux_sym_7491 + auxDef_11131 aux_sym_7491 aux_sym_10302 aux_sym_7765, ?_⟩⟩
  intro n L l _inst a β B δ w t d hB k hk g hg aux_sym_1561 hκ
  obtain ⟨T, h_step_23456⟩ : ∃ T, d.t₀ = T := ⟨_, rfl⟩
  rw [d.tt.2.1 hB, h_step_23456] at hκ ⊢
  have hT : ∀ i, ∀ y ∈ wt L d.x i, T.1 *ᵥ y = (l : ℚ_[l]) ^ ((a : ℤ) * i) • y := by
    rw [← h_step_23456]; exact d.tt.2.2
  have h_step_25335 : T ∈ G L ℚ_[l] := by rw [← h_step_23456, ← d.tt.2.1 hB]; exact d.tt.1.1
  obtain ⟨b, aux_sym_7917⟩ : ∃ b : ℝ, (l : ℝ) ^ β = b := ⟨_, rfl⟩
  have h_step_6258 : AuxNs149 L (aux_sym_10744 l) c b := by rw [← aux_sym_7917]; exact d.ok.1
  have hb1 : 1 ≤ b := aux_le_lem_8817 L (aux_sym_10744 l) h_step_6258
  have aux_sym_989 : 0 ≤ b := zero_le_one.trans hb1
  have aux_sym_2961 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have ty := d.ty.1
  have he := ty.aux_sym_3817.1
  obtain ⟨hex, -, -, -, -⟩ := ty.two hB
  obtain ⟨-, hZ2, -, -, -⟩ := ty.aux_sym_1289
  have aux_sym_514 : 2 ≤ c := by have := h_step_6258.1; omega
  have hZc : aux_sym_9732 L c d.x := aux_lem_6702 hZ2 aux_sym_514
  have hxb : AuxNs34 (aux_sym_10744 l) b d.x := by rw [← aux_sym_7917]; exact d.aux_sym_2926.1 d.x (by simp)
  have h_step_18437 : ∀ j : ℤ, ∃ π : aux_sym_5046 n ℚ_[l], aux_sym_8736 (aux_sym_10744 l) (b ^ aux_sym_7491) π ∧
      ∀ i (y : aux_sym_3583 n ℚ_[l]), y ∈ wt L d.x i → π *ᵥ y = if i = j then y else 0 := fun j => by
    obtain ⟨π, -, h_step_8219, hπ⟩ := h_step_48981 n L ℚ_[l] (aux_sym_10744 l) b h_step_6258 d.x hZc hxb {j}
    refine ⟨π, h_step_8219, fun i y hy => ?_⟩
    split_ifs with hij
    · exact (hπ i y hy).1 (by simp [hij])
    · exact (hπ i y hy).2 (by simpa using hij)
  choose π h_step_24217 hπ using h_step_18437
  have hB0 : 0 ≤ b ^ aux_sym_7491 := pow_nonneg aux_sym_989 aux_sym_7491
  have hx0 : d.x ∈ wt L d.x 0 := by rw [aux_iff_lem_459, aux_sym_6671.L.aux_sym_6513]; simp
  have h_step_17829 : T.1 *ᵥ d.x = d.x := by rw [hT 0 d.x hx0]; simp
  have h_step_18119 : (T⁻¹).1 *ᵥ d.x = d.x := by
    conv_lhs => rw [← h_step_17829]
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  have h_step_48420 : ad L ℚ_[l] d.x * d.e = d.e * ad L ℚ_[l] d.x := (ty.aux_sym_3817.2.2 d.x hex).1
  have h_step_39840 : d.e * T.1 = T.1 * d.e := aux_eq_lem_8650 hZ2 fun i _ y hy => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hT i y hy, mulVec_smul, hT i _ (aux_mem_lem_815 h_step_48420 hy)]
  have h_step_6038 : d.e * (T⁻¹).1 = (T⁻¹).1 * d.e := (Commute.units_inv_right h_step_39840).eq
  have h_step_17204 : k ∈ aux_sym_10459 L (aux_sym_10744 l) ((l : ℝ) ^ (C * β))⁻¹ := hk.1.1.1.1
  have h_step_515 : k ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 h_step_17204).1
  obtain ⟨⟨aux_sym_6640, h_step_20869⟩, ⟨h_step_12079, -⟩⟩ := (Submonoid.mem_units_iff _ _).1 (Subgroup.mem_inf.1 h_step_17204).2
  have h_step_48542 : (k : aux_sym_5046 n ℚ_[l]) ∈ Submonoid.centralizer {d.e, w.1} := hk.1.1.1.2.1
  have aux_sym_8524 : d.e * k.1 = k.1 * d.e := Submonoid.mem_centralizer_iff.1 h_step_48542 _ (by simp)
  have h_step_53919 : d.e * (k⁻¹).1 = (k⁻¹).1 * d.e := (Commute.units_inv_right aux_sym_8524).eq
  have h_step_6777 : aux_sym_6671.L.aux_sym_10576 L k.1 := h_step_515.1.1
  have h_step_34244 : aux_sym_6671.L.aux_sym_10576 L (k⁻¹).1 := h_step_515.1.2
  have h_step_608 : |((l : ℝ) ^ (C * β))⁻¹| ≤ 1 := by
    rw [abs_of_pos (by positivity)]; exact inv_le_one_of_one_le₀ (one_le_pow₀ aux_le_lem_7348)
  have hgV : ∀ y, d.e *ᵥ y = y → g.1 *ᵥ y = y := fun y hy => by rw [← hy, mulVec_mulVec, aux_sym_1561]
  have h_step_11883 : ∀ z, d.e *ᵥ z = z → (T⁻¹ * g * k * T).1 *ᵥ z = (T⁻¹ * k * T).1 *ᵥ z := fun z hz => by
    simp only [Units.val_mul, ← mulVec_mulVec]
    rw [hgV _ (aux_eq_lem_11513 aux_sym_8524 (aux_eq_lem_11513 h_step_39840 hz))]
  have hκ' : T⁻¹ * g * k * T ∈ aux_sym_10459 L (aux_sym_10744 l) ‖(3 : ℚ_[l])‖ := hκ
  obtain ⟨⟨h_step_9480, -⟩, ⟨h_step_8571, -⟩⟩ := (Submonoid.mem_units_iff _ _).1 (Subgroup.mem_inf.1 hκ').2
  obtain ⟨V, h_step_9243⟩ : ∃ V, LinearMap.range d.e.mulVecLin = V := ⟨_, rfl⟩
  have h_step_6005 : ∀ z, z ∈ V ↔ d.e *ᵥ z = z := fun z => by rw [← h_step_9243]; exact linear_map_iff_lem_10 he
  have hVs : Lie.Sub L V := by rw [← h_step_9243]; exact linear_map_lem_6 he fun a ha => (ty.aux_sym_3817.2.2 a ha).1
  have hVc : ∀ a ∈ V, (∀ y ∈ V, ad L ℚ_[l] a *ᵥ y = 0) → a = 0 := by
    rw [← h_step_9243]; exact linear_map_eq_zero_lem he fun a ha => (ty.aux_sym_3817.2.2 a ha).2
  have hxV : d.x ∈ V := (h_step_6005 _).2 hex
  by_cases aux_sym_4595 : a ≤ (aux_sym_10302 + 2 * aux_sym_7491) * β
  · have hs := aux_lem_17627 hZ2 hπ hB0 h_step_24217 hT aux_sym_6640 h_step_12079
    have hz : (l : ℝ) ^ (2 * (a : ℤ)) = (l : ℝ) ^ (2 * a) := by
      rw [← _root_.zpow_natCast]; norm_cast
    have hle : (l : ℝ) ^ (2 * (a : ℤ)) * b ^ aux_sym_7491 * 1 * ((l : ℝ) ^ (2 * (a : ℤ)) * b ^ aux_sym_7491) ≤
        (l : ℝ) ^ ((4 * (aux_sym_10302 + 2 * aux_sym_7491) + 2 * aux_sym_7491 + auxDef_11131 aux_sym_7491 aux_sym_10302 aux_sym_7765) * β) := by
      rw [hz, ← aux_sym_7917, ← pow_mul, mul_one, ← pow_add, ← pow_add]
      exact pow_le_pow_right₀ aux_le_lem_7348 (by nlinarith [aux_sym_4595, Nat.zero_le (auxDef_11131 aux_sym_7491 aux_sym_10302 aux_sym_7765 * β)])
    exact ⟨of_matrix_lem_52 hs.1 hle, of_matrix_lem_52 hs.2 hle⟩
  have hlg : (aux_sym_10302 + 2 * aux_sym_7491) * β < a := not_le.1 aux_sym_4595
  obtain ⟨r, hrd⟩ : ∃ r : ℝ, r = (l : ℝ) ^ (-(a : ℤ)) * (b ^ aux_sym_7491 * b ^ aux_sym_7491) := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hrd]; exact mul_nonneg (_root_.zpow_nonneg (by positivity) _) (mul_nonneg hB0 hB0)
  have h_step_51704 : b ^ aux_sym_10302 * (b ^ aux_sym_7491 * b ^ aux_sym_7491) = (l : ℝ) ^ ((aux_sym_10302 + 2 * aux_sym_7491) * β) := by
    rw [← aux_sym_7917, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
  have hρ : b ^ aux_sym_10302 * r < 1 := by
    have e1 : b ^ aux_sym_10302 * r = (l : ℝ) ^ ((aux_sym_10302 + 2 * aux_sym_7491) * β) / (l : ℝ) ^ a := by
      rw [hrd, ← h_step_51704, _root_.zpow_neg, _root_.zpow_natCast, div_eq_mul_inv]; ring
    rw [e1, div_lt_one (by positivity)]
    exact pow_lt_pow_right₀ aux_sym_2961 hlg
  have hr1 : r ≤ 1 := le_trans (le_mul_of_one_le_left hr0 (one_le_pow₀ hb1)) hρ.le
  have h_step_10339 : k.1 *ᵥ d.x ∈ V := (h_step_6005 _).2 (aux_eq_lem_11513 aux_sym_8524 hex)
  have h_step_45489 : aux_sym_9732 L c (k.1 *ᵥ d.x) := aux_lem_22497 h_step_6777 hZc
  have h_step_33875 : AuxNs34 (aux_sym_10744 l) b (k.1 *ᵥ d.x - d.x) := by
    have h1 := h_step_20869.aux_sym_317 hxb (abs_nonneg _) aux_sym_989
    rw [sub_mulVec, one_mulVec] at h1
    exact aux_lem_5811 h1 (mul_le_of_le_one_left aux_sym_989 h_step_608)
  have h_step_3248 : ∀ z ∈ V, k.1 *ᵥ z = T.1 *ᵥ (T⁻¹ * g * k * T).1 *ᵥ (T⁻¹).1 *ᵥ z := fun z hz => by
    rw [h_step_11883 _ (aux_eq_lem_11513 h_step_6038 ((h_step_6005 z).1 hz))]
    have e1 : k = T * (T⁻¹ * k * T) * T⁻¹ := by group
    conv_lhs => rw [e1]
    simp only [Units.val_mul, mulVec_mulVec, mul_assoc]
  have h_step_43665 : ∀ z ∈ V, (k⁻¹).1 *ᵥ z ∈ V := fun z hz => (h_step_6005 _).2 (aux_eq_lem_11513 h_step_53919 ((h_step_6005 z).1 hz))
  have h_step_333 : (k⁻¹).1 *ᵥ (k.1 *ᵥ d.x) = d.x := by rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  have hlo : ∀ i, ∀ z ∈ lo L (k.1 *ᵥ d.x) i, (k⁻¹).1 *ᵥ z ∈ lo L d.x i := fun i z hz => by
    have := aux_mem_lem_1847 h_step_34244 hz; rwa [h_step_333] at this
  have h_step_42453 : ∀ i, aux_sym_7087 (aux_sym_10744 l) r (V ⊓ lo L (k.1 *ᵥ d.x) i) (lo L d.x i) ∧
      Module.finrank ℚ_[l] ↥(V ⊓ lo L d.x i) ≤ Module.finrank ℚ_[l] ↥(V ⊓ lo L (k.1 *ᵥ d.x) i) := fun i => by
    refine ⟨?_, finrank_le_of_submodule_lem_4 (g := k) fun y hy => Submodule.mem_inf.2
      ⟨(h_step_6005 _).2 (aux_eq_lem_11513 aux_sym_8524 ((h_step_6005 y).1 (Submodule.mem_inf.1 hy).1)), aux_mem_lem_1847 h_step_6777 (Submodule.mem_inf.1 hy).2⟩⟩
    have hn := of_submodule_lem_48 hZ2 hπ hB0 h_step_24217 hT h_step_9480 h_step_3248 h_step_12079 h_step_43665 hlo (by rw [← hrd]; exact hr1) i
    rwa [← hrd] at hn
  obtain ⟨u, u', hu, hu', hkx⟩ := (hCF n L ℚ_[l] (aux_sym_10744 l) b h_step_6258 V d.x (k.1 *ᵥ d.x) r b hZc hxb hVs hxV hr0
    (hr1.trans hb1) le_rfl).1 hVc h_step_45489 h_step_10339 h_step_33875 hρ h_step_42453
  have h_step_27555 : b ≤ b ^ (aux_sym_10302 + 1) := le_self_pow₀ hb1 (by omega)
  have h_step_22640 : 0 ≤ b ^ aux_sym_10302 * r := mul_nonneg (pow_nonneg aux_sym_989 _) hr0
  have h_step_46986 : b ^ aux_sym_10302 * r ≤ b ^ (aux_sym_10302 + 1) := hρ.le.trans (one_le_pow₀ hb1)
  have h_step_5775 : aux_sym_9732 L c (-d.x) := aux_lem_1714 hZc
  have h_step_31872 : AuxNs34 (aux_sym_10744 l) b (-d.x) := aux_lem_26647 hxb
  have h_step_52530 : -d.x ∈ V := V.neg_mem hxV
  have aux_sym_8118 := (h_step_43362 n L ℚ_[l] (aux_sym_10744 l) (b ^ (aux_sym_10302 + 1)) (aux_lem_28486 h_step_6258 h_step_27555) V d.x (b ^ aux_sym_10302 * r) hZc
    (aux_lem_5811 hxb h_step_27555) hVs hxV h_step_22640 h_step_46986).2
  obtain ⟨h_step_52544, aux_sym_1520, h_step_25764, huV, h_step_51160, -⟩ := aux_sym_8118 u hu
  obtain ⟨-, h_step_6804, -, -, -, -⟩ := aux_sym_8118 u⁻¹ h_step_25764
  rw [← pow_succ] at hu'
  have h_step_29657 := (h_step_43362 n L ℚ_[l] (aux_sym_10744 l) (b ^ (aux_sym_10302 + 1)) (aux_lem_28486 h_step_6258 h_step_27555) V (-d.x) (b ^ (aux_sym_10302 + 1)) h_step_5775
    (aux_lem_5811 h_step_31872 h_step_27555) hVs h_step_52530 (pow_nonneg aux_sym_989 _) le_rfl).2
  obtain ⟨h_step_15735, h_step_33870, h_step_810, h_step_27382, -, -⟩ := h_step_29657 u' hu'
  obtain ⟨-, h_step_12685, -, -, -, -⟩ := h_step_29657 u'⁻¹ h_step_810
  have hu1 : aux_sym_8736 (aux_sym_10744 l) (b ^ ((aux_sym_10302 + 1) * aux_sym_7765)) u.1 := aux_lem_13304 (of_matrix_lem_52 aux_sym_1520 (by
    rw [pow_mul]; exact mul_le_of_le_one_right (pow_nonneg (pow_nonneg aux_sym_989 _) _) hρ.le)) (one_le_pow₀ hb1)
  have h_step_46587 : aux_sym_8736 (aux_sym_10744 l) (b ^ ((aux_sym_10302 + 1) * aux_sym_7765)) (u⁻¹).1 := aux_lem_13304 (of_matrix_lem_52 h_step_6804 (by
    rw [pow_mul]; exact mul_le_of_le_one_right (pow_nonneg (pow_nonneg aux_sym_989 _) _) hρ.le)) (one_le_pow₀ hb1)
  have h_step_14437 : aux_sym_8736 (aux_sym_10744 l) (b ^ ((aux_sym_10302 + 1) * aux_sym_7765 + (aux_sym_10302 + 1))) u'.1 :=
    aux_lem_13304 (by rw [← aux_eq_lem_16481 b (aux_sym_10302 + 1) aux_sym_7765]; exact h_step_33870) (one_le_pow₀ hb1)
  have h_step_37175 : aux_sym_8736 (aux_sym_10744 l) (b ^ ((aux_sym_10302 + 1) * aux_sym_7765 + (aux_sym_10302 + 1))) (u'⁻¹).1 :=
    aux_lem_13304 (by rw [← aux_eq_lem_16481 b (aux_sym_10302 + 1) aux_sym_7765]; exact h_step_12685) (one_le_pow₀ hb1)
  have aux_sym_6142 : aux_sym_8736 (aux_sym_10744 l) (b ^ 0) k.1 := by rw [pow_zero]; exact aux_sym_6640
  have h_step_2061 : aux_sym_8736 (aux_sym_10744 l) (b ^ 0) (k⁻¹).1 := by rw [pow_zero]; exact h_step_12079
  obtain ⟨m, h_step_23904⟩ : ∃ m, m = (u * u')⁻¹ * k := ⟨_, rfl⟩
  have h_step_38913 := (hCE n L ℚ_[l] (aux_sym_10744 l) b h_step_6258).1
  have h_step_43070 : m ∈ G L ℚ_[l] := by rw [h_step_23904]; exact mul_mem (inv_mem (mul_mem (h_step_38913 h_step_52544) (h_step_38913 h_step_15735))) h_step_515
  have h_step_39551 : aux_sym_6671.L.aux_sym_10576 L m.1 := h_step_43070.1.1
  have h_step_54988 : m.1 *ᵥ d.x = d.x := by
    rw [h_step_23904, Units.val_mul, ← mulVec_mulVec, hkx, mulVec_mulVec, Units.inv_mul, one_mulVec]
  have hTm : T * m = m * T := Units.ext (aux_eq_lem_8650 hZ2 fun i _ y hy => by
    have h_step_28654 : m.1 *ᵥ y ∈ wt L d.x i := by have := aux_mem_lem_526 h_step_39551 hy; rwa [h_step_54988] at this
    rw [Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec, hT i y hy, hT i _ h_step_28654, mulVec_smul])
  have hk' : k = u * u' * m := by rw [h_step_23904, mul_inv_cancel_left]
  have heq : T⁻¹ * k * T = (T⁻¹ * u * T) * (T⁻¹ * u' * T) * m := by
    calc T⁻¹ * k * T = T⁻¹ * u * u' * (m * T) := by rw [hk']; group
      _ = T⁻¹ * u * u' * (T * m) := by rw [hTm]
      _ = (T⁻¹ * u * T) * (T⁻¹ * u' * T) * m := by group
  have hmid : m⁻¹ = k⁻¹ * (u * u') := by rw [h_step_23904]; group
  have hm1 : aux_sym_8736 (aux_sym_10744 l) (b ^ auxDef_399 aux_sym_10302 aux_sym_7765) m.1 := by
    rw [h_step_23904, _root_.mul_inv_rev, Units.val_mul, Units.val_mul]
    exact aux_lem_16782 hb1 (le_of_eq (by unfold auxDef_399; ring))
      (aux_lem_28536 aux_sym_989 (aux_lem_28536 aux_sym_989 h_step_37175 h_step_46587) aux_sym_6142)
  have h_step_44693 : aux_sym_8736 (aux_sym_10744 l) (b ^ auxDef_399 aux_sym_10302 aux_sym_7765) (m⁻¹).1 := by
    rw [hmid, Units.val_mul, Units.val_mul]
    exact aux_lem_16782 hb1 (le_of_eq (by unfold auxDef_399; ring))
      (aux_lem_28536 aux_sym_989 h_step_2061 (aux_lem_28536 aux_sym_989 hu1 h_step_14437))
  have h_step_38116 : ∀ y ∈ V, (m⁻¹).1 *ᵥ y ∈ V := fun y hy => by
    rw [hmid, Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec]
    exact h_step_43665 _ (mem_of_submodule_lem_13 huV (mem_of_submodule_lem_13 h_step_27382 hy))
  have h_step_36500 := (hCE n L ℚ_[l] (aux_sym_10744 l) b h_step_6258).2.1
  have h_step_41232 : aux_sym_6671.L.aux_sym_10576 L (T⁻¹).1 := h_step_25335.1.2
  have h_step_56143 : ∀ (h : aux_sym_3583 n ℚ_[l]) (i : ℤ), (T⁻¹).1 *ᵥ h = h → ∀ y ∈ V ⊓ lo L h i, (T⁻¹).1 *ᵥ y ∈ V ⊓ lo L h i :=
    fun h i hh y hy => Submodule.mem_inf.2 ⟨(h_step_6005 _).2 (aux_eq_lem_11513 h_step_6038 ((h_step_6005 y).1 (Submodule.mem_inf.1 hy).1)),
      by have := aux_mem_lem_1847 h_step_41232 (Submodule.mem_inf.1 hy).2; rwa [hh] at this⟩
  have h_step_3215 : (T⁻¹).1 *ᵥ (-d.x) = -d.x := by rw [mulVec_neg, h_step_18119]
  have hU' : aux_sym_3254 L (aux_sym_10744 l) c V (-d.x) (b ^ (aux_sym_7491 + (aux_sym_10302 + 1))) (T⁻¹ * u' * T) := by
    have := of_submodule_lem_46 (P := T⁻¹) (r' := b ^ (aux_sym_7491 + (aux_sym_10302 + 1))) h_step_36500 h_step_41232 (by rw [neg_neg]; exact h_step_56143 d.x (-1) h_step_18119)
      (fun y hy hyr => by
        rw [neg_neg] at hy
        rw [pow_add]
        exact aux_lem_3606 hZ2 hπ hB0 h_step_24217 hT
          (aux_le_lem_8250 L d.x (by norm_num) (Submodule.mem_inf.1 hy).2) (pow_nonneg aux_sym_989 _) hyr) hu'
    rwa [_root_.inv_inv] at this
  have aux_sym_8993 := aux_lem_25763 hZ2 hπ hB0 h_step_24217 hT
  have hU : aux_sym_3254 L (aux_sym_10744 l) c V d.x ((l : ℝ) ^ (2 * (a : ℤ)) * b ^ aux_sym_7491 * (b ^ aux_sym_10302 * r)) (T⁻¹ * u * T) := by
    have := of_submodule_lem_46 (P := T⁻¹) (r' := (l : ℝ) ^ (2 * (a : ℤ)) * b ^ aux_sym_7491 * (b ^ aux_sym_10302 * r)) h_step_36500 h_step_41232 (h_step_56143 (-d.x) (-1) h_step_3215)
      (fun y _ hyr => aux_sym_8993.2.aux_sym_317 hyr (mul_nonneg (_root_.zpow_nonneg (by positivity) _) hB0) h_step_22640) hu
    rwa [_root_.inv_inv] at this
  have hb2 : b ≤ b ^ (aux_sym_7491 + (aux_sym_10302 + 1)) := le_self_pow₀ hb1 (by omega)
  have aux_sym_3777 := (h_step_43362 n L ℚ_[l] (aux_sym_10744 l) (b ^ (aux_sym_7491 + (aux_sym_10302 + 1))) (aux_lem_28486 h_step_6258 hb2) V (-d.x) (b ^ (aux_sym_7491 + (aux_sym_10302 + 1))) h_step_5775
    (aux_lem_5811 h_step_31872 hb2) hVs h_step_52530 (pow_nonneg aux_sym_989 _) le_rfl).2
  obtain ⟨-, h_step_34983, h_step_46252, -, -, -⟩ := aux_sym_3777 _ hU'
  obtain ⟨-, h_step_35137, -, h_step_49195, -, -⟩ := aux_sym_3777 _ h_step_46252
  have hV1 : aux_sym_8736 (aux_sym_10744 l) (b ^ auxDef_10066 aux_sym_7491 aux_sym_10302 aux_sym_7765) (T⁻¹ * u' * T).1 :=
    aux_lem_13304 (by rw [auxDef_10066, ← aux_eq_lem_16481]; exact h_step_34983) (one_le_pow₀ hb1)
  have hV1' : aux_sym_8736 (aux_sym_10744 l) (b ^ auxDef_10066 aux_sym_7491 aux_sym_10302 aux_sym_7765) (T⁻¹ * u' * T)⁻¹.1 :=
    aux_lem_13304 (by rw [auxDef_10066, ← aux_eq_lem_16481]; exact h_step_35137) (one_le_pow₀ hb1)
  obtain ⟨aux_sym_5312, h_step_40688⟩ : ∃ aux_sym_5312, aux_sym_5312 = (m⁻¹).1 *ᵥ ((T⁻¹ * u' * T)⁻¹.1 *ᵥ d.x) := ⟨_, rfl⟩
  have hwb : AuxNs34 (aux_sym_10744 l) (b ^ auxDef_1593 aux_sym_7491 aux_sym_10302 aux_sym_7765) aux_sym_5312 := by
    rw [h_step_40688]; exact aux_lem_13494 aux_sym_989 h_step_44693 (aux_lem_13494 aux_sym_989 hV1' (by rw [pow_one]; exact hxb))
  have hwV : d.e *ᵥ aux_sym_5312 = aux_sym_5312 := (h_step_6005 _).1 (by rw [h_step_40688]; exact h_step_38116 _ (mem_of_submodule_lem_13 h_step_49195 hxV))
  have h_step_27866 : T⁻¹ * u * T = (T⁻¹ * k * T) * m⁻¹ * (T⁻¹ * u' * T)⁻¹ := by rw [heq]; group
  have hUx : (T⁻¹ * u * T).1 *ᵥ d.x = (T⁻¹ * g * k * T).1 *ᵥ aux_sym_5312 := by
    rw [h_step_11883 aux_sym_5312 hwV, h_step_40688]
    conv_lhs => rw [h_step_27866]
    simp only [Units.val_mul, mulVec_mulVec, mul_assoc]
  have h_step_25814 : b ≤ b ^ auxDef_1593 aux_sym_7491 aux_sym_10302 aux_sym_7765 := le_self_pow₀ hb1 (by unfold auxDef_1593; positivity)
  have h_step_1532 : AuxNs34 (aux_sym_10744 l) (b ^ auxDef_1593 aux_sym_7491 aux_sym_10302 aux_sym_7765) ((T⁻¹ * u * T).1 *ᵥ d.x) := by
    rw [hUx]; have := h_step_9480.aux_sym_317 hwb zero_le_one (pow_nonneg aux_sym_989 _); rwa [one_mul] at this
  have h_step_47903 : AuxNs34 (aux_sym_10744 l) (b ^ auxDef_1593 aux_sym_7491 aux_sym_10302 aux_sym_7765) ((T⁻¹ * u * T).1 *ᵥ d.x - d.x) :=
    aux_lem_9354 h_step_1532 (aux_lem_5811 hxb h_step_25814)
  have h_step_1355 : d.x ∈ lo L (-d.x) 0 := aux_le_lem_291 le_rfl (by simpa using aux_mem_lem_340 hx0)
  have h_step_15114 : (T⁻¹ * u * T).1 *ᵥ d.x - d.x = (T⁻¹).1 *ᵥ (u.1 *ᵥ d.x - d.x) := by
    rw [mulVec_sub, h_step_18119]; simp only [Units.val_mul, ← mulVec_mulVec, h_step_17829]
  have h_step_22826 : (T⁻¹ * u * T).1 *ᵥ d.x - d.x ∈ V ⊓ lo L (-d.x) (-1) := by
    rw [h_step_15114]
    refine h_step_56143 (-d.x) (-1) h_step_3215 _ (Submodule.mem_inf.2 ⟨V.sub_mem (mem_of_submodule_lem_13 huV hxV) hxV, ?_⟩)
    have := h_step_51160 0 d.x h_step_1355; rwa [zero_sub] at this
  have h_step_832 := h_step_43362 n L ℚ_[l] (aux_sym_10744 l) (b ^ auxDef_1593 aux_sym_7491 aux_sym_10302 aux_sym_7765) (aux_lem_28486 h_step_6258 h_step_25814) V d.x (b ^ auxDef_1593 aux_sym_7491 aux_sym_10302 aux_sym_7765) hZc
    (aux_lem_5811 hxb h_step_25814) hVs hxV (pow_nonneg aux_sym_989 _) le_rfl
  obtain ⟨ũ, h_step_16547, h_step_7248⟩ := h_step_832.1 _ h_step_22826 h_step_47903
  rw [aux_eq_lem_16481] at h_step_16547
  have h_step_34045 : b ≤ b ^ auxDef_12537 aux_sym_7491 aux_sym_10302 aux_sym_7765 :=
    h_step_25814.trans (pow_le_pow_right₀ hb1 (by unfold auxDef_12537; exact Nat.le_add_left _ _))
  have h_step_29993 := (h_step_43362 n L ℚ_[l] (aux_sym_10744 l) (b ^ auxDef_12537 aux_sym_7491 aux_sym_10302 aux_sym_7765) (aux_lem_28486 h_step_6258 h_step_34045) V d.x (b ^ auxDef_12537 aux_sym_7491 aux_sym_10302 aux_sym_7765) hZc
    (aux_lem_5811 hxb h_step_34045) hVs hxV (pow_nonneg aux_sym_989 _) le_rfl).2
  obtain ⟨-, h_step_16737, h_step_27181, -, -, h_step_54842⟩ := h_step_29993 ũ h_step_16547
  obtain ⟨-, h_step_14205, -, -, -, -⟩ := h_step_29993 ũ⁻¹ h_step_27181
  have h_step_33249 : ũ = T⁻¹ * u * T := h_step_54842 _ _ hU (by rw [h_step_7248, add_sub_cancel])
  have h_step_27764 : aux_sym_8736 (aux_sym_10744 l) (b ^ auxDef_4569 aux_sym_7491 aux_sym_10302 aux_sym_7765) (T⁻¹ * u * T).1 :=
    aux_lem_13304 (by rw [← h_step_33249, auxDef_4569, ← aux_eq_lem_16481]; exact h_step_16737) (one_le_pow₀ hb1)
  have hUU' : aux_sym_8736 (aux_sym_10744 l) (b ^ auxDef_4569 aux_sym_7491 aux_sym_10302 aux_sym_7765) (T⁻¹ * u * T)⁻¹.1 :=
    aux_lem_13304 (by rw [← h_step_33249, auxDef_4569, ← aux_eq_lem_16481]; exact h_step_14205) (one_le_pow₀ hb1)
  have hfin : b ^ auxDef_11131 aux_sym_7491 aux_sym_10302 aux_sym_7765 ≤ (l : ℝ) ^ ((4 * (aux_sym_10302 + 2 * aux_sym_7491) + 2 * aux_sym_7491 + auxDef_11131 aux_sym_7491 aux_sym_10302 aux_sym_7765) * β) := by
    rw [← aux_sym_7917, ← pow_mul]
    exact pow_le_pow_right₀ aux_le_lem_7348 (by nlinarith [Nat.zero_le ((4 * (aux_sym_10302 + 2 * aux_sym_7491) + 2 * aux_sym_7491) * β)])
  rw [heq]
  refine ⟨of_matrix_lem_52 ?_ hfin, of_matrix_lem_52 ?_ hfin⟩
  · rw [Units.val_mul, Units.val_mul]
    exact aux_lem_28536 aux_sym_989 (aux_lem_28536 aux_sym_989 h_step_27764 hV1) hm1
  · have hinv : ((T⁻¹ * u * T) * (T⁻¹ * u' * T) * m)⁻¹ = m⁻¹ * (T⁻¹ * u' * T)⁻¹ * (T⁻¹ * u * T)⁻¹ := by group
    rw [hinv, Units.val_mul, Units.val_mul]
    exact aux_lem_16782 hb1 (le_of_eq (by unfold auxDef_11131; ring)) (aux_lem_28536 aux_sym_989 (aux_lem_28536 aux_sym_989 h_step_44693 hV1') hUU')
end aux_sym_6671.aux_sym_6929
