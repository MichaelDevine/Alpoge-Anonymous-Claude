import Proofs.Matrix.MatrixSubgroupComplex14
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.Measure.MeasureMatrixSubmodule15
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278
open Matrix Complex Filter Topology
open W hiding AuxNs363 auxDef_5371 auxDef_1415 complexLogFinsetDef_2 auxDef_2554 auxDef_650 aux_sym_10258 auxDef_12462 complexDef_426 linIndepComplexDef_14 auxDef_14276 auxDef_4593 auxDef_5508 complexDef_477 galoisDerivationFinrankDef complexInnerProdNormDef_4 complexNormSumDef_8 aux_sym_672
open aux_sym_10665 (aux_sym_5701 aux_sym_364 aux_sym_4497 aux_decl_156 aux_sym_6806 auxDef_10560)
open aux_sym_10665.P (aux_sym_10662 aux_sym_9938 aux_sym_8275 aux_sym_1428 mem_of_complex_lem_2 aux_sym_4150 aux_sym_95 aux_sym_324)
open Z.aux_sym_9554 (aux_decl_416)
section h_step_244
variable {D : AuxStruct54} {x y z : aux_sym_3583 D.n ℝ} {c k : ℕ} {γ : aux_sym_5527 D.n} {ι : Type}
theorem aux_lem_27727 (h : AuxNs6884) : auxDef_13748 (h_step_10426 := (aux_sym_4729.aux_sym_10314.aux_sym_326 17)) (Sₜ := aux_sym_4729.aux_sym_10314.AuxStruct232.top) finsetSumDef_92 := fun n => (h n).aux_lem_508 fun c a => ⟨a.1, fun D l ι q δ R k s x hx d0 d1 aux_sym_6612 aux_sym_5653 sep aux_sym_3399 => by
  classical
  rw [← Finset.sum_image (f := fun y => √(aux_sym_7793 D x y ^ k)) fun i _ j _ e => by_contra fun n =>
    d0.not_ge (((sep i).2 j n).trans_eq (by rw [e, aux_eq_zero_lem_551]))]
  refine a.2 D l δ R k _ x hx d0 d1 aux_sym_6612 aux_sym_5653 fun y m => ?_
  obtain ⟨i, aux_sym_3, rfl⟩ := Finset.mem_image.1 m
  exact ⟨(sep i).1, aux_sym_3399 i aux_sym_3, fun y' m' n => let ⟨j, _, e⟩ := Finset.mem_image.1 m'
    e ▸ (sep i).2 j fun z => n (z ▸ e)⟩⟩
attribute [local irreducible] aux_sym_7793 aux_decl_452 aux_sym_10665.aux_decl_156 AuxStruct54.aux_sym_9256
variable (cn : auxDef_10560) (aux_sym_2468 : aux_sym_8323)
include cn
include aux_sym_2468
end h_step_244
set_option maxHeartbeats 1000000 in
theorem aux_lem_17351 (cn : auxDef_10560) (aux_sym_1771 : aux_sym_298.auxDef_11976) : auxDef_7791 := fun aux_sym_2468 nu ta aux_sym_4711 n => by
  classical
  obtain ⟨c₀, p0, nu⟩ := nu n
  obtain ⟨c₂, p2, ta⟩ := aux_lem_27727 ta n
  obtain ⟨aux_sym_10316, aux_sym_4711⟩ := aux_sym_4711 n
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 2 * (1 + c₀) * c₂ * 2 ^ c₂ := ⟨_, rfl⟩
  try have h_step_33965 := aux_sym_4729.aux_sym_10314.aux_sym_6738.eq hK
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = 16 * 32 ^ 3 * K * (2 ^ (c₀ + 2) * c₂) ^ 4 := ⟨_, rfl⟩
  try have h_step_33965 := aux_sym_4729.aux_sym_10314.aux_sym_6738.eq hA
  refine ⟨4 * aux_sym_10316 + A + K, fun D X hn hs hX Z k y b ℓ aux_sym_5344 hk hb hl => ?_⟩
  have hy : y ∈ D.X := aux_sym_5344.1
  have N : AuxNs5942 c₀ D := fun x a y b => let ⟨u1, aux_sym_8753, aux_sym_10939, u4, _⟩ := nu D hn x a y b
    ⟨u1, aux_sym_8753, aux_sym_10939, ((aux_sym_2468 D y b).2.2.1 x a).2.2.1, u4⟩
  obtain ⟨_, _, g, -⟩ := (cn D).2.2.2.2
  obtain ⟨W, hW⟩ : ∃ W, W = X + Z + 2 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = W ^ aux_sym_10316 := ⟨_, rfl⟩
  rw [← hW] at hk
  have aux_sym_10278 : 2 ≤ W := by omega
  have T1 : 1 ≤ T := hT ▸ Nat.one_le_pow _ _ (by omega)
  have K1 : 1 ≤ K := hK ▸ Nat.one_le_iff_ne_zero.2 (by positivity)
  have aux_sym_2312 : c₀ * c₂ * 2 ≤ K ∧ c₂ ≤ K ∧ c₀ ≤ K := by
    have e : 1 ≤ 2 ^ c₂ := Nat.one_le_two_pow
    refine ⟨?_, ?_, ?_⟩ <;> rw [hK]
    · calc c₀ * c₂ * 2 ≤ 2 * (1 + c₀) * c₂ * 1 := by nlinarith
        _ ≤ _ := Nat.mul_le_mul_left _ e
    · calc c₂ ≤ 2 * (1 + c₀) * c₂ * 1 := by nlinarith
        _ ≤ _ := Nat.mul_le_mul_left _ e
    · calc c₀ ≤ 2 * (1 + c₀) * 1 * 1 := by omega
        _ ≤ 2 * (1 + c₀) * c₂ * 1 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ p2)
        _ ≤ _ := Nat.mul_le_mul_left _ e
  have aux_sym_8795 : K ≤ A := hA ▸ le_trans (Nat.le_mul_of_pos_left K (by norm_num : 0 < 16 * 32 ^ 3))
    (Nat.le_mul_of_pos_right _ (pow_pos (Nat.mul_pos (by positivity) p2) 4))
  have aux_sym_5822 : A * T ^ 4 ≤ k := calc
    A * T ^ 4 ≤ W ^ A * W ^ (4 * aux_sym_10316) := Nat.mul_le_mul ((Nat.lt_two_pow_self (n := A)).le.trans (Nat.pow_le_pow_left aux_sym_10278 A))
        (by rw [hT, ← pow_mul, mul_comm])
    _ ≤ W ^ A * W ^ (4 * aux_sym_10316) * W ^ K := Nat.le_mul_of_pos_right _ (by positivity)
    _ = W ^ (4 * aux_sym_10316 + A + K) := by rw [pow_add, pow_add]; ring
    _ ≤ k := hk
  have h_step_25320 : A ≤ A * T ^ 4 := Nat.le_mul_of_pos_right _ (by positivity)
  have h_step_36013 : c₂ ≤ k := by omega
  have h_step_13474 : c₀ * c₂ * 2 ≤ k := by omega
  have h_step_49976 : c₀ ≤ k := by omega
  have aux_sym_5336 : 1 ≤ k := by omega
  have aux_sym_1691 : 4 * T ≤ k := by
    have : 4 * T ≤ A * T ^ 4 := by
      have : T ≤ T ^ 4 := Nat.le_self_pow (by norm_num) T
      have : 4 ≤ A := by
        have : 4 ≤ 16 * 32 ^ 3 * K := by nlinarith
        exact this.trans (hA ▸ Nat.le_mul_of_pos_right _ (pow_pos (Nat.mul_pos (by positivity) p2) 4))
      nlinarith
    omega
  obtain ⟨aux_sym_1065, h_step_19766⟩ : ∃ aux_sym_1065 : ℝ, aux_sym_1065 = ((X : ℝ) + Z + 2) ^ aux_sym_10316 := ⟨_, rfl⟩
  have h_step_31555 : (T : ℝ) = aux_sym_1065 := by rw [h_step_19766, hT, hW]; push_cast; ring
  have aux_sym_4952 : 0 < aux_sym_1065 := h_step_31555 ▸ (by exact_mod_cast T1 : (0 : ℝ) < T)
  have h_step_29211 : 1 ≤ aux_sym_1065 := h_step_31555 ▸ (by exact_mod_cast T1 : (1 : ℝ) ≤ T)
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = aux_sym_1065⁻¹ := ⟨_, rfl⟩
  have d0 : 0 < δ := hδ ▸ inv_pos.2 aux_sym_4952
  have d1 : δ ≤ 1 := hδ ▸ inv_le_one_of_one_le₀ h_step_29211
  have aux_sym_4474 : (1 : ℝ) ≤ k := by exact_mod_cast aux_sym_5336
  have aux_sym_5284 : 1 ≤ (k : ℝ) * δ := by
    have : aux_sym_1065 ≤ k := h_step_31555 ▸ (by exact_mod_cast (show T ≤ k by omega) : (T : ℝ) ≤ k)
    rw [hδ, ← div_eq_mul_inv, le_div_iff₀ aux_sym_4952, one_mul]; exact this
  have fac : (1 + 1 / (k * δ)) ^ c₂ ≤ (2 : ℝ) ^ c₂ :=
    pow_le_pow_left₀ (by positivity) (by linarith [div_le_one_of_le₀ aux_sym_5284 (by positivity)]) _
  have aux_sym_10937 : ∀ γ : aux_sym_5527 D.n, γ ∈ D.aux_sym_5807 3 → γ ≠ 1 → δ ≤ aux_decl_452 D y (aux_sym_47 γ y) := fun γ m ne => by
    have := ((aux_sym_4711 D X hn hs hX 3 Z y aux_sym_5344).2 γ m ne (dvd_refl 3)).1
    rw [← h_step_19766] at this
    refine le_of_mul_le_mul_left ?_ aux_sym_4952
    rw [hδ, mul_inv_cancel₀ aux_sym_4952.ne']
    exact this
  have aux_sym_8831 : ∀ γ γ' : D.aux_sym_5807 3, γ ≠ γ' → δ ≤ aux_decl_452 D (aux_sym_47 γ.1⁻¹ y) (aux_sym_47 γ'.1⁻¹ y) := fun γ γ' ne => by
    rw [← aux_eq_lem_7766 cn (aux_decl_416 γ.2), ← aux_sym_10662, ← aux_sym_10662, mul_inv_cancel, aux_sym_324]
    exact aux_sym_10937 _ (mul_mem γ.2 (inv_mem γ'.2)) fun e => ne (Subtype.ext (mul_inv_eq_one.1 e))
  have aux_sym_4230 : ∀ (R : ℝ) (k' : ℕ) (s : Finset (D.aux_sym_5807 3)) (x : aux_sym_3583 D.n ℝ), x ∈ D.X → 0 ≤ R → c₂ ≤ k' →
      (∀ γ ∈ s, R ≤ aux_decl_452 D x (aux_sym_47 γ.1⁻¹ y)) →
      ∑ γ ∈ s, √(aux_sym_7793 D x (aux_sym_47 γ.1⁻¹ y) ^ k') ≤ c₂ * (1 + 1 / (k' * δ)) ^ c₂ / (1 + R / c₂) ^ (k' / 4) :=
    fun R k' s x hx aux_sym_6612 aux_sym_5653 aux_sym_3399 => ta D hn (D.aux_sym_5807 3) (fun γ => aux_sym_47 γ.1⁻¹ y) δ R k' s x hx d0 d1 aux_sym_6612 aux_sym_5653
      (fun γ => ⟨aux_sym_9938 (aux_decl_416 (inv_mem γ.2)) hy, fun γ' ne => aux_sym_8831 γ γ' ne⟩) aux_sym_3399
  have c1 : (1 : ℝ) ≤ c₀ := Nat.one_le_cast.2 p0
  have lb : ∀ x ∈ D.X, ‖ℓ (D.co y x)‖ ≤ c₀ := fun x hx => by
    obtain ⟨-, -, -, -, -, aux_sym_10106, -⟩ := nu D hn x hx y hy
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ((hl _).trans (aux_sym_10106.trans ?_))
    calc (c₀ : ℝ) * min 1 (aux_decl_452 D y x) ≤ c₀ * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ ≤ (c₀ : ℝ) ^ 2 := by nlinarith
  let ψ : aux_sym_3583 D.n ℝ → ℂ := fun x => b + ℓ (D.co y x)
  have h_step_15697 : ∀ x ∈ D.X, ‖ψ x‖ ≤ 1 + c₀ := fun x hx => (norm_add_le _ _).trans (add_le_add hb (lb x hx))
  have hψ : ψ ∈ D.aux_sym_4913 := ⟨((aux_sym_2468 D y hy).1 ψ).2 ⟨fun v => b + ℓ v,
    (differentiableOn_const b).add ℓ.differentiable.differentiableOn, fun x _ => rfl⟩,
    1 + c₀, 0, fun x hx => by rw [pow_zero, mul_one]; exact h_step_15697 x hx⟩
  have aux_sym_10448 : Summable fun γ : D.aux_sym_5807 3 => √(aux_sym_7793 D D.y₀ (aux_sym_47 γ.1⁻¹ y) ^ (c₂ * 2)) :=
    summable_of_sum_le (fun _ => Real.sqrt_nonneg _) fun s =>
      aux_sym_4230 0 (c₂ * 2) s _ aux_sym_4150 le_rfl (by omega) fun _ _ => aux_le_lem_1818 aux_sym_4150
  have aux_sym_5889 : ∀ x ∈ D.X, 0 < √(aux_decl_156 D x ^ k) := fun x hx => Real.sqrt_pos.2 (pow_pos (g x hx).1 _)
  have aux_sym_5630 : ∀ x ∈ D.X, ∀ γ : D.aux_sym_5807 3, ‖ψ (aux_sym_47 γ.1 x) * complexDef_516 k y γ.1 x‖ * √(aux_decl_156 D x ^ k) ≤
      (1 + c₀) * √(aux_sym_7793 D x (aux_sym_47 γ.1⁻¹ y) ^ k) := fun x hx γ => by
    rw [norm_mul, mul_assoc, (norm_ne_zero_lem cn aux_sym_2468 γ.2 hx hy).2]
    exact mul_le_mul_of_nonneg_right (h_step_15697 _ (aux_sym_9938 (aux_decl_416 γ.2) hx)) (Real.sqrt_nonneg _)
  have aux_sym_10903 : ∀ x ∈ D.X, Summable fun γ : D.aux_sym_5807 3 => ψ (aux_sym_47 γ.1 x) * complexDef_516 k y γ.1 x := fun x hx =>
    Summable.of_norm_bounded (((summable_of_sum_le (fun _ => Real.sqrt_nonneg _) fun s =>
      aux_sym_4230 0 k s x hx le_rfl h_step_36013 fun _ _ => aux_le_lem_1818 hx).mul_left (1 + (c₀ : ℝ))).div_const (√(aux_decl_156 D x ^ k)))
      fun γ => (le_div_iff₀ (aux_sym_5889 x hx)).2 (aux_sym_5630 x hx γ)
  refine ⟨fun x => ∑' γ : D.aux_sym_5807 3, ψ (aux_sym_47 γ.1 x) * complexDef_516 k y γ.1 x,
    sum_of_subgroup_complex_lem cn aux_sym_2468 aux_sym_1771 N p0 le_rfl hy (e := c₂) h_step_13474 aux_sym_10448 hψ h_step_15697, fun x hx => ?_, fun x hc => ?_⟩
  · have hs := (aux_sym_10903 x hx).hasSum.mul_right (√(aux_decl_156 D x ^ k) : ℂ)
    have := norm_le_of_complex_finset_lem_5 hs fun s => (Finset.sum_le_sum fun γ _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact aux_sym_5630 x hx γ).trans
      ((Finset.mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left
        (aux_sym_4230 0 k s x hx le_rfl h_step_36013 fun _ _ => aux_le_lem_1818 hx) (by positivity)))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at this
    refine this.trans ?_
    rw [zero_div, add_zero, one_pow, div_one]
    have : ((1 + c₀) * c₂ * 2 ^ c₂ : ℝ) ≤ (4 * aux_sym_10316 + A + K : ℕ) := by
      have : (1 + c₀) * c₂ * 2 ^ c₂ ≤ 4 * aux_sym_10316 + A + K := by rw [hK]; nlinarith [Nat.one_le_two_pow (n := c₂)]
      exact_mod_cast this
    calc (1 + c₀) * (c₂ * (1 + 1 / (k * δ)) ^ c₂) ≤ (1 + c₀) * (c₂ * 2 ^ c₂ : ℝ) := by gcongr
      _ ≤ _ := by linarith
  · obtain ⟨hx, hd⟩ := hc
    have h_step_46504 : aux_decl_452 D y x ≤ 1 / k ^ 2 := aux_eq_lem_3174.trans_le (hd.trans_eq (by rw [div_pow, one_pow]))
    have aux_sym_2730 : (1 : ℝ) / k ^ 2 ≤ δ / 4 := by
      have aux_sym_9236 : 4 * aux_sym_1065 ≤ (k : ℝ) := by rw [← h_step_31555]; exact_mod_cast aux_sym_1691
      rw [hδ, show aux_sym_1065⁻¹ / 4 = 1 / (4 * aux_sym_1065) by field_simp]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have h_step_50284 : aux_decl_452 D y x ≤ 1 := h_step_46504.trans (aux_sym_2730.trans (by linarith))
    obtain ⟨R, hR⟩ : ∃ R : ℝ, R = δ / 2 ^ (c₀ + 2) := ⟨_, rfl⟩
    have aux_sym_7579 : 0 ≤ R := hR ▸ by positivity
    have aux_sym_3399 : ∀ γ : D.aux_sym_5807 3, γ ≠ 1 → R ≤ aux_decl_452 D x (aux_sym_47 γ.1⁻¹ y) := fun γ ne => by
      have a := aux_sym_10937 _ (inv_mem γ.2) fun e => ne (Subtype.ext (inv_eq_one.1 e))
      have t : aux_decl_452 D y (aux_sym_47 γ.1⁻¹ y) ≤ 2 * aux_decl_452 D y x + 2 * (2 ^ c₀ * aux_decl_452 D x (aux_sym_47 γ.1⁻¹ y)) := N.aux_sym_7890 hy hx h_step_50284
      have p : (2 : ℝ) ^ (c₀ + 2) = 2 ^ c₀ * 4 := by rw [pow_add]; norm_num
      rw [hR, p, div_le_iff₀ (by positivity)]
      linarith
    obtain ⟨G, hG⟩ : ∃ G : ℂ, G = D.aux_sym_9256 (aux_sym_6806 D y) x ^ k / (√(aux_decl_156 D y ^ k) : ℂ) := ⟨_, rfl⟩
    have aux_sym_9461 := ((aux_sym_2468 D y hy).2.2.1 x hx).2.1
    have s0 : (√(aux_decl_156 D y ^ k) : ℂ) ≠ 0 := ofReal_ne_zero.2 (aux_sym_5889 y hy).ne'
    have h1 : complexDef_516 k y 1 x * G = 1 := by
      rw [hG, complexDef_516, show aux_sym_364 D 1 = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one, mul_one]
      field_simp
    have aux_sym_10007 : ‖G‖ * √(aux_sym_7793 D x y ^ k) = √(aux_decl_156 D x ^ k) := by
      have t1 := (norm_ne_zero_lem (k := k) cn aux_sym_2468 (one_mem (D.aux_sym_5807 3)) hx hy).2
      rw [inv_one, aux_sym_10665.P.aux_sym_324] at t1
      rw [← t1, ← mul_assoc, mul_comm ‖G‖, ← norm_mul, h1, norm_one, one_mul]
    have rk : 1 / 3 ≤ aux_sym_7793 D x y ^ k := by
      have e := (N x hx y hy).2.2.1
      have aux_sym_1323 : 0 ≤ aux_decl_452 D y x := aux_le_lem_1818 hy
      have aux_sym_1492 : (1 + aux_decl_452 D y x) ^ (c₀ * k) ≤ (1 + 1 / (k : ℝ) ^ 2) ^ (c₀ * k) :=
        pow_le_pow_left₀ (by linarith) (by linarith) _
      have aux_sym_4257 : ((c₀ * k : ℕ) : ℝ) * (1 / (k : ℝ) ^ 2) ≤ 1 := by
        rw [Nat.cast_mul, mul_one_div, div_le_one (by positivity), sq]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_49976) (by positivity)
      have e1 : (1 + aux_decl_452 D y x) ^ (c₀ * k) ≤ 3 := aux_sym_1492.trans (aux_le_lem_8354 (by positivity) aux_sym_4257)
      have aux_sym_6612 : 0 ≤ aux_sym_7793 D x y ^ k := pow_nonneg (N x hx y hy).1.le k
      have e2 : (1 : ℝ) ≤ aux_sym_7793 D x y ^ k * (1 + aux_decl_452 D y x) ^ (c₀ * k) := by
        have := one_le_pow₀ (n := k) e
        rwa [mul_pow, ← pow_mul] at this
      have aux_sym_7858 : aux_sym_7793 D x y ^ k * (1 + aux_decl_452 D y x) ^ (c₀ * k) ≤ aux_sym_7793 D x y ^ k * 3 := mul_le_mul_of_nonneg_left e1 aux_sym_6612
      linarith
    have sr : 1 / 2 ≤ √(aux_sym_7793 D x y ^ k) := Real.le_sqrt_of_sq_le (by linarith)
    have tγ : ∀ γ : D.aux_sym_5807 3, ‖ψ (aux_sym_47 γ.1 x) * complexDef_516 k y γ.1 x * G‖ ≤ 2 * (1 + c₀) * √(aux_sym_7793 D x (aux_sym_47 γ.1⁻¹ y) ^ k) :=
      fun γ => by
      rw [norm_mul]
      exact aux_le_lem_4600 (norm_nonneg _) (norm_nonneg _) sr (by rw [aux_sym_10007]; exact aux_sym_5630 x hx γ)
    have h := (aux_sym_10903 x hx).hasSum.mul_right G
    have t1 : ψ (aux_sym_47 (1 : D.aux_sym_5807 3).1 x) * complexDef_516 k y (1 : D.aux_sym_5807 3).1 x * G = ψ x := by
      rw [OneMemClass.coe_one, aux_sym_324, mul_assoc, h1, mul_one]
    have key := norm_le_of_complex_finset_lem_5 (B := 2 * (1 + c₀) * (c₂ * 2 ^ c₂ / (1 + R / c₂) ^ (k / 4))) (hasSum_ite_sub_hasSum h 1) fun s => by
      rw [← Finset.sum_erase (a := (1 : D.aux_sym_5807 3)) _ (by simp),
        Finset.sum_congr rfl fun q m => congrArg norm (if_neg (Finset.ne_of_mem_erase m))]
      refine (Finset.sum_le_sum fun γ _ => tγ γ).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ((aux_sym_4230 R k (s.erase 1) x hx aux_sym_7579 h_step_36013 fun γ m => aux_sym_3399 γ (Finset.ne_of_mem_erase m)).trans ?_)
        (by positivity)
      gcongr
    rw [t1] at key
    rw [sub_sub, mul_div_assoc, ← hG]
    refine key.trans ?_
    obtain ⟨V, hV⟩ : ∃ V : ℕ, V = T * 2 ^ (c₀ + 2) * c₂ := ⟨_, rfl⟩
    have aux_sym_9435 : 1 ≤ V := hV ▸ Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by positivity) p2.ne')
    have ar := aux_le_lem_3283 K V k K1 aux_sym_9435 (le_of_eq_of_le (by rw [hA, hV]; ring) aux_sym_5822)
    have h_step_41705 : R / c₂ = 1 / (V : ℝ) := by rw [hR, hδ, hV]; exact aux_eq_lem_8342 aux_sym_1065 T c₀ c₂ h_step_31555 aux_sym_4952 p2
    have aux_sym_10459 : (K : ℝ) = 2 * (1 + c₀) * c₂ * 2 ^ c₂ := by rw [hK]; push_cast; ring
    exact aux_le_lem_2715 K V k c₀ c₂ R h_step_41705 aux_sym_10459 ar aux_sym_5336
end aux_sym_6671.aux_sym_10278
