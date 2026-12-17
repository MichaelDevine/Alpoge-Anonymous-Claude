import Proofs.Matrix.MatrixDetTraceEq30
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.Matrix.MatrixSubmoduleLinIndep17
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
local instance (priority := 500) aux_sym_4729.aux_sym_10314.h_step_32507 {Sₜ h_step_18191} {h_step_6157 : Type} {h_step_54760 : h_step_6157 → ℝ} {n : h_step_6157 → ℕ} [h_step_38883 : aux_sym_4729.aux_sym_10314.aux_sym_5701 Sₜ (aux_sym_4729.aux_sym_10314.aux_sym_4373 h_step_54760 fun h_step_10517 => delta% aux_sym_6671.aux_sym_10278.U.e2 (n h_step_10517)) h_step_18191] : aux_sym_4729.aux_sym_10314.aux_sym_5701 Sₜ (aux_sym_4729.aux_sym_10314.aux_sym_4373 h_step_54760 fun h_step_10517 => aux_sym_6671.aux_sym_10278.U.e2 (n h_step_10517)) h_step_18191 := h_step_38883
local instance (priority := 500) aux_sym_4729.aux_sym_10314.h_step_5818 {Sₜ h_step_18191} {h_step_6157 : Type} {h_step_54760 : h_step_6157 → ℝ} {n : h_step_6157 → ℕ} [h_step_38883 : aux_sym_4729.aux_sym_10314.aux_sym_5701 Sₜ (aux_sym_4729.aux_sym_10314.aux_sym_4373 h_step_54760 fun h_step_10517 => delta% aux_sym_6671.aux_sym_10278.U.aux_sym_7858 (n h_step_10517)) h_step_18191] : aux_sym_4729.aux_sym_10314.aux_sym_5701 Sₜ (aux_sym_4729.aux_sym_10314.aux_sym_4373 h_step_54760 fun h_step_10517 => aux_sym_6671.aux_sym_10278.U.aux_sym_7858 (n h_step_10517)) h_step_18191 := h_step_38883
local instance (priority := 500) aux_sym_4729.aux_sym_10314.h_step_50087 {Sₜ h_step_18191} {h_step_6157 : Type} {h_step_54760 : h_step_6157 → ℝ} {n : h_step_6157 → ℕ} [h_step_38883 : aux_sym_4729.aux_sym_10314.aux_sym_5701 Sₜ (aux_sym_4729.aux_sym_10314.aux_sym_4373 h_step_54760 fun h_step_10517 => delta% aux_sym_6671.aux_sym_10278.U.aux_sym_2758 (n h_step_10517)) h_step_18191] : aux_sym_4729.aux_sym_10314.aux_sym_5701 Sₜ (aux_sym_4729.aux_sym_10314.aux_sym_4373 h_step_54760 fun h_step_10517 => aux_sym_6671.aux_sym_10278.U.aux_sym_2758 (n h_step_10517)) h_step_18191 := h_step_38883
local instance aux_sym_4729.aux_sym_10314.h_step_13125 {Sₜ h_step_18191} {n : ℕ} [h_step_38883 : aux_sym_4729.aux_sym_10314.aux_sym_5701 Sₜ (aux_sym_4729.aux_sym_10314.aux_sym_10453 (delta% aux_sym_6671.aux_sym_10278.U.e2 n)) h_step_18191] : aux_sym_4729.aux_sym_10314.aux_sym_5701 Sₜ (aux_sym_4729.aux_sym_10314.aux_sym_10453 (aux_sym_6671.aux_sym_10278.U.e2 n)) h_step_18191 := h_step_38883
local instance aux_sym_4729.aux_sym_10314.h_step_587 {Sₜ h_step_18191} {n : ℕ} [h_step_38883 : aux_sym_4729.aux_sym_10314.aux_sym_5701 Sₜ (aux_sym_4729.aux_sym_10314.aux_sym_10453 (delta% aux_sym_6671.aux_sym_10278.U.aux_sym_7858 n)) h_step_18191] : aux_sym_4729.aux_sym_10314.aux_sym_5701 Sₜ (aux_sym_4729.aux_sym_10314.aux_sym_10453 (aux_sym_6671.aux_sym_10278.U.aux_sym_7858 n)) h_step_18191 := h_step_38883
local instance aux_sym_4729.aux_sym_10314.h_step_36418 {Sₜ h_step_18191} {n : ℕ} [h_step_38883 : aux_sym_4729.aux_sym_10314.aux_sym_5701 Sₜ (aux_sym_4729.aux_sym_10314.aux_sym_10453 (delta% aux_sym_6671.aux_sym_10278.U.aux_sym_2758 n)) h_step_18191] : aux_sym_4729.aux_sym_10314.aux_sym_5701 Sₜ (aux_sym_4729.aux_sym_10314.aux_sym_10453 (aux_sym_6671.aux_sym_10278.U.aux_sym_2758 n)) h_step_18191 := h_step_38883
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.U
open Matrix aux_sym_6671.L
open W (aux_sym_1372 aux_sym_816 matrixDef_334 AuxNs5263 aux_sym_4831 aux_sym_995 aux_sym_5458 auxDef_194)
open N.A (aux_sym_6353 AuxStruct67 aux_sym_6424 Dual aux_sym_1473 aux_sym_1601 aux_sym_8744 aux_iff_lem_1007 le_of_submodule_lem_3 aux_lem_4307 aux_mem_lem_2727 aux_eq_lem_14344)
open N.aux_sym_10325 (aux_sym_4428 aux_decl_176 aux_sym_8863 aux_sym_3334 aux_sym_1750 aux_decl_511)
open scoped N.aux_sym_10325
open N.A (submoduleISupDef_2 AuxNs1221 ev aux_lem_16614 AuxNs195 AuxNs2322 AuxNs3073 aux_sym_3464)
open Module (finrank)
variable {n : ℕ} {D : AuxStruct54} {x u E w h : aux_sym_3583 D.n ℝ} {P : aux_sym_5527 D.n} {T : ℝ} {S : Submodule ℝ (aux_sym_3583 D.n ℝ)}
theorem aux_lem_774 : AuxNs4740 := fun n => by
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 2 + (n + n + aux_sym_7858 n) + 1 + 1 := ⟨_, rfl⟩
  try have h_step_33965 := aux_sym_4729.aux_sym_10314.aux_sym_6738.eq hδ
  refine ⟨2 * δ + 3 * n + 14, by omega, fun D l T C y x h s τ κ C0 g aux_sym_4243 => ?_⟩
  obtain ⟨P, a, ψ, Z, B, rfl⟩ := log_eq_lem_75 g
  have M := (aux_lem_18148 D).aux_sym_7325 x B.1
  have C := Z.C
  have t := B.2.1
  have aux_sym_6713 := mul_pos (Nat.cast_pos.2 C0) (Real.log_pos (show (1 : ℝ) < T by linarith))
  obtain ⟨φ, r⟩ := N.aux_sym_10325.aux_sym_638 (D := D)
  obtain ⟨_, e, b, -, O, F, -, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := (aux_lem_18148 D).aux_sym_288 r Z.F Z.D
    (fun b => eq_of_option_lem_73 (P := P) a b ▸ fun φ _ m => aux_sym_7515 (aux_lem_33201.1 m φ)) B.1
  obtain ⟨st, aux_sym_1009⟩ := aux_sym_5404 Finset.univ (by simp)
  have R := O.aux_sym_9805 M F Finset.univ
  have aux_sym_5892 := F.aux_sym_5892 Finset.univ
  have e1 : ∑ i, e i ∈ aux_sym_1473 (aux_sym_490 P) a 1 := sum_mem fun i _ => aux_lem_4307 (aux_sym_8407 i).1 (aux_sym_8407 i).2.2.1
  replace aux_sym_6691 := aux_sym_6691.1
  rw [Finset.sum_add_distrib, ← map_sum] at aux_sym_6691
  generalize ∑ i, e i = E, N.A.aux_sym_2504.aux_sym_179 e (aux_decl_176 D x ∘ e) Finset.univ = w at R aux_sym_5892 st aux_sym_1009 e1 aux_sym_6691
  have aux_sym_5270 : ∀ j, aux_decl_176 D x (κ j) = -κ j := fun j => aux_iff_lem_679.1 (aux_sym_4243.pos j).2.2.1
  obtain ⟨ε, f1, f2⟩ := N.A.aux_sym_7649 M (τ := τ) aux_sym_5270 (fun j => by
    have := (aux_sym_4243.pos j).2.2.2
    rwa [pow_three, ← mulVec_mulVec, ← mulVec_mulVec] at this) aux_sym_4243.aux_sym_4253
  rw [← aux_sym_4243.sum] at f1 f2
  have key : ∀ g, N.AuxNs120 D g → g *ᵥ x = x → g *ᵥ h = h → g *ᵥ ∑ j, ε j = E := fun g u p q => by
    refine N.A.aux_lem_361 C Z.F Z.D ?_ e1 (Z.aux_sym_1389 aux_sym_6713 ?_) aux_sym_6691
    · rw [mulVec_sum]
      exact sum_mem fun j _ => (Z.aux_sym_233 (by rw [← mulVec_smul, ← (f1 j).1, aux_eq_lem_10829 u, q]) (aux_sym_4243.pos j).1).1
    · have := congrArg (g *ᵥ ·) f2
      simpa only [aux_eq_lem_10829 u, q, mulVec_zero, mulVec_sub, mulVec_add, ← aux_eq_lem_13346 u, p] using this
  have e0 := key 1 ⟨by simp, fun _ => by simp⟩ (one_mulVec _) (one_mulVec _)
  rw [one_mulVec] at e0
  rw [e0] at key
  have sq : ∀ v, aux_decl_176 D x v = -v → ⁅⁅v, x⁆, x⁆ = -v := fun v p => by
    rw [← lie_skew, ← lie_skew v, lie_neg, neg_neg]
    exact aux_iff_lem_1984.1 p
  have aux_sym_4428 : aux_decl_176 D x (∑ j, κ j) = -∑ j, κ j := by simp only [map_sum, aux_sym_5270, Finset.sum_neg_distrib]
  have e2 : E - aux_decl_176 D x E = ⁅∑ j, κ j, x⁆ := by
    rw [← e0, map_sum, ← Finset.sum_sub_distrib, sum_lie]
    exact Finset.sum_congr rfl fun j _ => (f1 j).2
  obtain rfl : w = (2 : ℝ) • ∑ j, κ j := by
    have aux_sym_7933 := (R.aux_sym_7933 M (aux_lem_16614.2 R.top)).2
    have l1 := congrArg (aux_decl_176 D x) aux_sym_7933
    have aux_sym_1247 := sq _ aux_sym_4428
    rw [C.lie, C.lie, M.fix, C.sq, ← lie_skew _ E] at l1
    rw [← e2, sub_lie, aux_sym_7933, l1] at aux_sym_1247
    rw [R.eq]
    linear_combination (norm := module) (-2 : ℝ) • aux_sym_1247
  have G := gen Z B l R aux_sym_5892 st aux_sym_1009
  have aux_sym_5862 : ∀ v, v ∈ ev ((2 : ℝ) • ∑ j, κ j) 2 ↔ ⁅∑ j, κ j, v⁆ = v := fun v => by
    rw [aux_lem_16614, smul_lie, smul_right_inj (two_ne_zero' ℝ)]
  have p : (0 : ℝ) < T ^ (2 + (δ + n) + 1) := by positivity
  obtain ⟨m, ν, li, sp, aux_sym_10648⟩ := aux_sym_5040 B.1 l t ((N.A.aux_le_lem_985 M R aux_sym_5892).2.2 ▸ G 2)
    (Submodule.smul_mem _ (-2 * (T : ℝ) ^ (2 + (δ + n) + 1)) (aux_lem_16614.2 R.top))
  rw [← hδ] at aux_sym_10648
  have aux_sym_4166 := (aux_le_lem_5906 (aux_sym_10142 B.1)).trans (aux_le_lem_5953 l t)
  have t2 := pow_le_pow_left₀ zero_le_two t 2
  have nm : ∀ j, aux_sym_3459 (ν j) ∈ ev _ 2 := fun j => sp.ge (Submodule.subset_span ⟨j, rfl⟩)
  have cn := fun j => (aux_lem_2302 t t2 (aux_lem_2302 t (aux_sym_10648 j) aux_sym_4166 (C.aux_sym_4426 _)) (mul_nonneg (C.aux_sym_4426 _) (C.aux_sym_4426 _))).trans_lt
    ((pow_lt_pow_right₀ (by linarith) (by omega)).trans_eq (pow_mul (T : ℝ) (2 + (δ + n) + 1) 2))
  have aux_sym_521 : ∀ j, 𝐐[D, x] (aux_sym_3459 (ν j)) (aux_sym_3459 (ν j)) ≤ T ^ (2 * δ + 3 * n + 8 + 1 + 1) := fun j => by
    have d := aux_lem_18243 t (i := 2 * δ + 3 * n + 8) ((aux_sym_10648 j).trans (aux_sym_5684 t (by omega))) ((aux_lem_2302 t (aux_lem_2302 t t2 (aux_le_lem_10494 t p.le le_rfl) (sq_nonneg _))
      ((R.aux_sym_8398 M).trans aux_sym_4166) (C.aux_sym_4426 _)).trans (aux_sym_5684 t (by omega)))
    have := C.aux_lem_21772 (aux_sym_3459 (ν j) - (-2 * (T : ℝ) ^ (2 + (δ + n) + 1)) • E) ((-2 * (T : ℝ) ^ (2 + (δ + n) + 1)) • E)
    rw [sub_add_cancel, aux_eq_lem_14344, mul_pow, neg_sq] at this
    linarith [aux_lem_18243 t d d]
  refine ⟨fun j => (Z.aux_sym_233 (f1 j).1 (aux_sym_4243.pos j).1).2 fun z => (aux_sym_4243.pos j).2.1 (neg_eq_zero.1 ?_), fun μ => ?_,
    ⟨aux_sym_554 B.1 R Z.F Z.D st li fun j => (N.A.aux_ne_zero_lem_58 M R p (nm j) (by linarith [cn j])).1, ⟨⟨B.1, (aux_iff_lem_1958 (aux_sym_10142 B.1)).2 aux_sym_4428⟩, ?_,
      by simpa only [Pi.one_apply, one_smul] using aux_sym_4243.aux_sym_7837 1, fun v => (aux_sym_5862 v).symm.trans (SetLike.ext_iff.1 sp v)⟩,
        fun j => (aux_eq_lem_9594 _ _).trans_le ((aux_sym_521 j).trans (aux_sym_5684 t (by omega)))⟩, fun α s0 u aux_sym_8753 ⟨q, q0, aux_sym_1323, d⟩ aux_sym_10939 u4 => ?_⟩
  · rw [← sq _ (aux_sym_5270 j), ← (f1 j).2, z, map_zero, sub_zero, zero_lie]
  · obtain ⟨S, s1, s2⟩ := G ⌈2 * μ⌉
    refine ⟨aux_sym_3459 ⁻¹' S, fun v m => (aux_eq_lem_9594 _ _).trans_le ((s1 _ m).2.trans (aux_sym_5684 t (by omega))), (N.A.i_sup_eq_lem_63 aux_sym_5892 μ).trans ?_⟩
    rw [s2, Set.image_preimage_eq_of_subset (f := aux_sym_3459) fun v m => (s1 v m).1]
  · have aux_sym_5336 := (aux_sym_5862 E).1 (aux_lem_16614.2 R.top)
    have aux_sym_5555 := C.aux_eq_lem_9289 aux_sym_4428 (aux_sym_5336.trans (one_smul ℝ E).symm)
    rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec]
    show ⁅∑ j, κ j, ⁅∑ j, κ j, ⁅∑ j, κ j, x⁆⁆⁆ = ⁅∑ j, κ j, x⁆
    simp only [← e2, lie_sub, aux_sym_5336, aux_sym_5555, neg_one_smul, lie_neg, neg_neg]
  replace aux_sym_10939 : aux_sym_1372 α *ᵥ x = x := aux_sym_10939
  have a1 := key _ u.1 aux_sym_10939 u4
  have a2 : ∀ v, 𝐐[D, x] (v + aux_sym_1372 α *ᵥ v) (v + aux_sym_1372 α *ᵥ v) ≤ 4 * 𝐐[D, x] v v := fun v => by
    have := aux_eq_lem_3448 u.1 x v v
    rw [aux_sym_10939] at this
    linarith [C.aux_lem_21772 v (aux_sym_1372 α *ᵥ v)]
  have a3 : aux_sym_1372 α *ᵥ (2 : ℝ) • ∑ j, κ j = (2 : ℝ) • ∑ j, κ j := by rw [R.eq, mulVec_smul, aux_eq_lem_10829 u.1, ← aux_eq_lem_13346 u.1, aux_sym_10939, a1]
  have aux_sym_5432 : E ≠ 0 := fun z => (aux_sym_4243.pos ⟨0, s0⟩).2.1 (neg_eq_zero.1 (by
    have aux_sym_5336 := (aux_sym_4243.pos ⟨0, s0⟩).2.2.2
    have aux_sym_5555 := congrArg (⁅κ ⟨0, s0⟩, ·⁆) e2
    simp only [z, map_zero, sub_zero, lie_zero, sum_lie, lie_sum] at aux_sym_5555
    replace aux_sym_5555 := aux_sym_5555.trans (Finset.sum_eq_single ⟨0, s0⟩ (fun j _ v => (aux_sym_4243.aux_sym_4253 ⟨0, s0⟩ j v.symm).2) (by simp))
    rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec] at aux_sym_5336
    rw [← sq _ (aux_sym_5270 _), ← show ⁅κ ⟨0, s0⟩, ⁅κ ⟨0, s0⟩, ⁅κ ⟨0, s0⟩, x⁆⁆⁆ = ⁅κ ⟨0, s0⟩, x⁆ from aux_sym_5336, ← aux_sym_5555, lie_zero, zero_lie]))
  obtain ⟨j⟩ : Nonempty (Fin m) := not_isEmpty_iff.1 fun _ => aux_sym_5432 (by
    simpa only [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] using sp.le (aux_lem_16614.2 R.top))
  obtain ⟨V, hV⟩ := add_mem (aux_mem_lem_1897 (c := q) ⟨q, rfl⟩ (aux_mem_lem_517 (ν j))) (aux_mem_lem_1768 d (aux_mem_lem_517 (ν j)))
  replace hV : aux_sym_3459 V = (q : ℝ) • (aux_sym_3459 (ν j) + aux_sym_1372 α *ᵥ aux_sym_3459 (ν j)) := hV.trans (smul_add _ _ _).symm
  have q' : (0 : ℝ) < q := Nat.cast_pos.2 q0
  have v1 : aux_sym_3459 V ∈ ev ((2 : ℝ) • ∑ j, κ j) 2 := hV ▸ Submodule.smul_mem _ _ (add_mem (nm j) (aux_lem_16614.2 (by
    rw [← mulVec_smul, ← aux_lem_16614.1 (nm j), aux_eq_lem_10829 u.1, a3])))
  obtain ⟨v2, v3⟩ := N.A.aux_ne_zero_lem_58 M R (s := 2 * q * T ^ (2 + (δ + n) + 1)) (by positivity) v1 (by
    obtain ⟨z, hz⟩ : ∃ z, z = aux_sym_3459 (ν j) - (-2 * (T : ℝ) ^ (2 + (δ + n) + 1)) • E := ⟨_, rfl⟩
    have := cn j
    rw [← hz] at this
    rw [show aux_sym_3459 V - _ = (q : ℝ) • (z + aux_sym_1372 α *ᵥ z) by rw [hV, hz, mulVec_sub, mulVec_smul, a1]; module, aux_eq_lem_14344]
    nlinarith [mul_lt_mul_of_pos_left this (pow_pos q' 2),
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (a2 z) (C.aux_sym_4426 x)) (sq_nonneg (q : ℝ))])
  refine ⟨aux_sym_554 B.1 R Z.F Z.D st (ν := fun _ : Fin 1 => V) (linearIndependent_unique_iff.2 fun z => v3 aux_sym_5432
    ((congrArg aux_sym_3459 z).trans (map_zero (aux_sym_1027 _)))) fun _ => v2, (0 : Fin 1), ?_, ?_⟩
  · show aux_sym_1372 α *ᵥ aux_sym_3459 V = aux_sym_3459 V
    rw [hV, mulVec_smul, mulVec_add, mulVec_mulVec, ← aux_eq_lem_1740, aux_sym_8753, show aux_sym_1372 1 = 1 from aux_eq_lem_4667, one_mulVec, add_comm]
  have aux_sym_5719 : aux_sym_3459 V ∈ aux_sym_1473 (aux_sym_490 P) a (- -1) := (Z.D _ _).2 fun z k => (C.symm _ _).trans (((N.A.aux_lem_33207 M R aux_sym_5892).2 0 z).1
    ((N.A.aux_iff_lem_1232 M R aux_sym_5892).2 (st z k)) _ (N.A.aux_mem_lem_2267 (by norm_num) (aux_lem_16614.1 v1)))
  have aux_sym_3314 := aux_sym_9054 Z aux_sym_5719 fun i k => (Z.aux_sym_10411 i none (by have := Z.z.1; omega)).trans_eq (by rw [Z.z.1, Z.z.2.1, sub_zero])
  have v6 : 𝐐[D, x] (aux_sym_3459 V) (aux_sym_3459 V) ≤ T ^ (2 * δ + 3 * n + 14) := by
    rw [hV, aux_eq_lem_14344]
    exact (aux_lem_2302 t (pow_le_pow_left₀ q'.le (Nat.cast_le.2 aux_sym_1323) 2) ((a2 _).trans (aux_lem_2302 t (i := 2) (by linarith) (aux_sym_521 j) (C.aux_sym_4426 _)))
      (C.aux_sym_4426 _)).trans (aux_sym_5684 t (by omega))
  rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity), inv_pow, le_inv_mul_iff₀ (by positivity)] at aux_sym_3314
  refine le_trans ?_ (aux_sym_3314.trans v6)
  rw [aux_eq_lem_9594]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (one_le_pow₀ (by linarith)) two_ne_zero) ((aux_sym_1771 ((aux_lem_18148 D).mem _ _ B.1)).aux_sym_4426 _)
end aux_sym_6671.aux_sym_10278.U
