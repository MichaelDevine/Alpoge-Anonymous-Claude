import Proofs.Padic.PadicMatrixDetEqZero

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929.AuxNs1546
open Matrix Finset aux_sym_6671.L aux_sym_4990 AuxNs5756
section
variable {n : ℕ} {L : MatrixSumStruct n} {K : Type} [Field K] {h y z : aux_sym_3583 n K} {g : GL (Fin n) K} {i j : ℤ}
theorem aux_le_lem_6769 (o : i ≤ j) : lo L h i ≤ lo L h j := iSup₂_le fun _ p _ => aux_mem_lem_1498 (p.trans o)
theorem aux_mem_lem_2635 (p : y ∈ lo L h i) (q : z ∈ lo L h j) : ad L K y *ᵥ z ∈ lo L h (i + j) :=
  of_i_sup_lem (ad L K · *ᵥ z ∈ _) (by simp [aux_eq_zero_lem_1359]) (fun x y p q => by rw [aux_sym_5935, add_mulVec]; exact add_mem p q) (fun _ a y p =>
    of_i_sup_lem (ad L K y *ᵥ · ∈ _) (by simp) (fun x z p q => mulVec_add (ad L K y) x z ▸ add_mem p q)
      (fun _ b _ q => aux_mem_lem_1498 (add_le_add a b) (aux_mem_lem_1383 p q)) q) p
theorem aux_lem_1198 [CharZero K] (e : aux_sym_2678 L y g) (p : y ∈ lo L h j) (o : j ≤ 0) (q : z ∈ lo L h i) : g.1 *ᵥ z - z ∈ lo L h (j + i) := by
  have k : ∀ w ∈ lo L h (j + i), ad L K y *ᵥ w ∈ lo L h (j + i) := fun w m => aux_le_lem_6769 (by omega) (aux_mem_lem_2635 p m)
  simpa [sub_add] using add_mem (mem_of_submodule_lem_32 e _ k (k _ (aux_mem_lem_2635 p q))) (aux_mem_lem_2635 p q)
end
theorem exists_of_prime_lem_4 {n l : ℕ} [Fact l.Prime] (g : aux_sym_9710 n l) : ∃ i : ℕ, aux_sym_5701 (aux_sym_10744 l) (l ^ i) g := by
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt ‖fun i j => (g.1 i j, g⁻¹.1 i j)‖ (Nat.one_lt_cast.2 (Fact.out : l.Prime).one_lt : (1 : ℝ) < l)
  have k := fun i j => ((norm_le_pi_norm _ j).trans (norm_le_pi_norm (fun i j => (g.1 i j, g⁻¹.1 i j)) i)).trans hi.le
  exact ⟨i, fun i j => (norm_fst_le _).trans (k i j), fun i j => (norm_snd_le _).trans (k i j)⟩

set_option maxHeartbeats 800000 in
theorem aux_sym_5353 (aux_sym_2719 : auxDef_9297) (aux_sym_5325 : auxDef_9884) (aux_sym_4293 : auxDef_8984) : auxDef_4493 := by
  intro c
  obtain ⟨aux_sym_9224, aux_sym_8822⟩ := aux_sym_6667 aux_sym_2719 c
  obtain ⟨_, aux_sym_6955⟩ := aux_sym_6955 aux_sym_5325 c
  obtain ⟨aux_sym_2711, aux_sym_5325⟩ := aux_sym_5325 c
  refine ⟨0, fun C _ => ⟨aux_sym_9224 + 3 + 2 * aux_sym_2711, fun n L l _ a β B δ w t d hB u ⟨sl, _, hu, hs⟩ => ?_⟩⟩
  obtain ⟨aux_sym_4629, aux_sym_8822⟩ := aux_sym_8822 d.ok.1
  obtain ⟨π, p1, p2⟩ := aux_sym_6955 d
  obtain ⟨-, -, aux_sym_4354, aux_sym_4970, m, hm⟩ := d.ty.1.two hB
  have aux_sym_1530 : ∀ {i y}, y ∈ wt L d.x i → t⁻¹.1 *ᵥ y = _ := fun m => (congrArg (·⁻¹.1 *ᵥ _) (d.tt.2.1 hB)).trans (aux_eq_lem_12033 d m)
  have aux_sym_1990 := aux_mem_lem_1672 d d.tt.1.1 d.tt.1.2
  have l1 : (1 : ℝ) ≤ l := pow_one (l : ℝ) ▸ aux_sym_17 1
  have aux_sym_8738 : ∀ y y', d.e *ᵥ y = y → d.e *ᵥ y' = y' → d.e *ᵥ ad L _ y *ᵥ y' = ad L _ y *ᵥ y' := fun y y' p p' => by
    rw [mulVec_mulVec, ← (d.ty.1.aux_sym_3817.2.2 y p).1, ← mulVec_mulVec, p']
  have aux_sym_2578 : ∀ y ∈ lo L d.h (-1), d.e *ᵥ y = y → y ∈ wt L d.h (-m) ∧ (m = 0 → y = 0) := fun y p q => q ▸
    of_i_sup_lem (fun y => d.e *ᵥ y ∈ wt L d.h (-m) ∧ (m = 0 → d.e *ᵥ y = 0)) (by simp) (fun x y p q => mulVec_add d.e x y ▸
      ⟨add_mem p.1 q.1, fun o => by rw [p.2 o, q.2 o, add_zero]⟩) (fun j o y p => by
        by_cases z : d.e *ᵥ y = 0
        · exact ⟨z ▸ zero_mem _, fun _ => z⟩
        have k := mem_of_matrix_lem_18 (d.ty.1.aux_sym_3817.2.2 _ d.ty.1.mem.1).1.symm p
        obtain rfl := (hm _ j (by rw [mulVec_mulVec, d.ty.1.aux_sym_3817.1]) k z).resolve_left (by omega)
        rw [abs_of_neg (by omega), neg_neg]
        exact ⟨k, by omega⟩) p
  have aux_sym_1303 : ∀ y ∈ lo L d.h (-1), ∀ y' ∈ lo L d.h (-1), d.e *ᵥ y = y → d.e *ᵥ y' = y' → ad L _ y *ᵥ y' = 0 := fun y p y' p' q q' =>
    by_contra fun z => z (by
      rw [(aux_sym_2578 y' p' q').2 ((hm _ _ (aux_sym_8738 y y' q q') (aux_mem_lem_1383 (aux_sym_2578 y p q).1 (aux_sym_2578 y' p' q').1) z).elim (by omega) fun o => by
        rcases abs_cases (-m + -m) with k | k <;> omega), mulVec_zero])
  obtain ⟨y, aux_sym_2778, y2, h_step_28263, aux_sym_9215⟩ : ∃ y ∈ lo L d.h (-1), d.e *ᵥ y = y ∧ AuxNs34 (aux_sym_10744 l) 1 y ∧ aux_sym_2678 L y u := hu ▸
    List.prod_induction (fun u => ∃ y ∈ lo L d.h (-1), d.e *ᵥ y = y ∧ AuxNs34 (aux_sym_10744 l) 1 y ∧ aux_sym_2678 L y u)
      (fun _ _ ⟨y, a1, a2, a3, aux_sym_6438⟩ ⟨y', aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ => ⟨_, add_mem a1 aux_sym_8407, by rw [mulVec_add, a2, aux_sym_6691], a3.add aux_sym_5404,
        aux_lem_32162 aux_sym_6438 aux_sym_9087 (aux_sym_1303 y a1 y' aux_sym_8407 a2 aux_sym_6691)⟩) ⟨0, zero_mem _, mulVec_zero _, fun _ => by simp, aux_lem_30449⟩ fun g q => by
      obtain ⟨_, ⟨⟨y, rfl⟩, aux_sym_2778⟩, y2, h_step_28263⟩ := hs g q
      exact ⟨_, neg_neg d.h ▸ aux_sym_2778, (mulVec_mulVec y d.e d.e).trans (congrArg (· *ᵥ y) d.ty.1.aux_sym_3817.1),
        aux_lem_24951 y2 (inv_le_one_of_one_le₀ (aux_sym_17 _)), h_step_28263⟩
  have st : ∀ s, s ∈ MulAction.stabilizer (aux_sym_9710 n l) (↑(u * t) : aux_sym_9710 n l ⧸ d.K') ↔ (u * t)⁻¹ * (s * (u * t)) ∈ d.K' := fun s =>
    eq_comm.trans QuotientGroup.eq
  intro S
  have aux_sym_2926 : ∀ s ∈ S, aux_sym_5701 (aux_sym_10744 l) (l ^ (2 * aux_sym_2711 * β)) (t⁻¹ * s * t) := by
    choose ρ _ r2 aux_sym_1252 using fun k => aux_sym_5325 _ L _ _ _ d.ok.1 d.h d.ty.1.aux_sym_1289.1 (d.aux_sym_2926.1 _ (by simp)) {k}
    have û := aux_sym_4629 y u t d.tt.1.1 aux_sym_9215
    have ŷ := mem_of_matrix_lem_24 (aux_eq_lem_2579 (inv_mem d.tt.1.1) (inv_mem aux_sym_1990.1)) aux_sym_2778
    obtain ⟨X, hX⟩ := aux_sym_187 û.1
    have h_step_14615 := (hX (0 - 1)).1
    rw [← (hX 0).2, aux_eq_lem_10596 (hX 0).1 (g' := 1) (by rw [zero_smul]; exact aux_lem_30449), aux_eq_lem_10596 (hX 1).1 (g' := t⁻¹ * u * t) (by rwa [one_smul]), mul_one] at h_step_14615
    have : ∀ s ∈ S, aux_sym_8736 (aux_sym_10744 l) (l ^ (2 * aux_sym_2711 * β)) (t⁻¹ * s * t).1 := fun s k i j => by
      have f := aux_eq_lem_2579 (mul_mem (mul_mem (inv_mem d.tt.1.1) k.1.1) d.tt.1.1)
        (mul_mem (mul_mem (inv_mem aux_sym_1990.1) (aux_mem_lem_1672 d k.1.1 k.1.2).1) aux_sym_1990.1)
      rw [show (t⁻¹ * s * t).1 = ∑ i ∈ Icc (-c : ℤ) c, ρ i * ((u * t)⁻¹ * (s * (u * t))).1 * ρ i from aux_decl_456 d.ty.1.aux_sym_1289.1 fun i o v p => by
        have q := mem_of_matrix_lem_24 f (aux_lem_1198 û ŷ (by omega) (aux_mem_lem_1498 le_rfl p))
        have q' := add_mem (aux_lem_1198 h_step_14615 (Submodule.smul_mem _ _ ŷ) (by omega) (add_mem (aux_le_lem_6769 (by omega) q)
          (aux_mem_lem_1498 le_rfl (mem_of_matrix_lem_18 f p)))) q
        rw [mulVec_sub, sub_add_cancel, sub_add_sub_cancel] at q'
        have := of_i_sup_lem (ρ i *ᵥ · = 0) (mulVec_zero _) (fun x y p q => by rw [mulVec_add, p, q, add_zero])
          (fun j o y p => (aux_sym_1252 i j y p).2 (by rintro rfl; omega)) q'
        rw [mulVec_sub, (aux_sym_1252 i i _ (mem_of_matrix_lem_18 f p)).1 rfl, sub_eq_zero] at this
        rw [sum_mulVec, sum_eq_single i (fun k _ o => by rw [← mulVec_mulVec, (aux_sym_1252 k i v p).2 o.symm, mulVec_zero])
          fun k => (k (mem_Icc.2 o)).elim, ← mulVec_mulVec, (aux_sym_1252 i i v p).1 rfl, ← this, ← mulVec_mulVec, mulVec_mulVec v,
          mulVec_mulVec v, ← Units.val_mul, ← Units.val_mul]
        congr 3
        group, Matrix.sum_apply]
      exact aux_le_lem_93 _ (by positivity) fun q _ => (((r2 q).mul ((st s).1 k.2).1.2.1.1 (by positivity) one_pos.le).mul (r2 q)
        (by positivity) (by positivity) i j).trans_eq (by ring)
    exact fun s k => ⟨this s k, by simpa only [_root_.mul_inv_rev, inv_inv, mul_assoc] using this _ (inv_mem k)⟩
  refine ⟨?_, fun s k => AuxNs5426.aux_lem_804 (aux_sym_2926 s k) (aux_sym_6169 (Nat.mul_le_mul_right _ (by omega)))⟩
  obtain ⟨s, j₀, e1, e2⟩ := aux_eq_lem_10268 (aux_sym_10744 l) (y := d.F) fun z => d.ty.1.mem.2.2.2.2.2 (by
    have := aux_iff_lem_1775.1 (d.ty.1.two hB).2.1
    rw [← aux_sym_4970, z, mulVec_zero, aux_eq_zero_lem_1359, zero_mulVec] at this
    exact (smul_eq_zero.1 this.symm).resolve_left (by norm_num))
  have h_step_11980 : d.e *ᵥ s • d.F = s • d.F := by rw [mulVec_smul, d.ty.1.mem.2.2.1]
  have h_step_34927 := (wt L d.h 0).smul_mem s d.ty.1.aux_sym_1289.2.2.2.2
  replace aux_sym_4354 := (wt L d.x (-2)).smul_mem s aux_sym_4354
  generalize s • d.F = F at e1 e2 h_step_11980 h_step_34927 aux_sym_4354
  obtain ⟨X, hX⟩ := aux_sym_187 (aux_lem_31247 d.ty.1.aux_sym_1289.2.1 aux_sym_4354 (by omega))
  have aux_sym_8003 : ad L _ F *ᵥ y ∈ wt L d.x (-1) := by
    rw [← one_mulVec y, ← p1, sum_mulVec, mulVec_sum]
    refine sum_mem fun k _ => ?_
    by_cases z : ad L _ F *ᵥ π k *ᵥ y = 0
    · exact z ▸ zero_mem _
    obtain ⟨r1, r2, aux_sym_1252⟩ := (p2 k).2 y
    have m0 : -m ≠ 0 := fun o => z (by rw [(aux_sym_2578 y aux_sym_2778 y2).2 (by omega), mulVec_zero, mulVec_zero])
    have q := abs_le.1 (d.ty.1.aux_sym_7837 _ _ _ (r2 y2) (aux_sym_1252 _ (aux_sym_2578 y aux_sym_2778 y2).1) r1 (fun o => z (by rw [o, mulVec_zero])) m0).1
    have q' := abs_le.1 (d.ty.1.aux_sym_7837 _ _ _ (aux_sym_8738 _ _ h_step_11980 (r2 y2)) (aux_mem_lem_1383 h_step_34927 (aux_sym_1252 _ (aux_sym_2578 y aux_sym_2778 y2).1)) (aux_mem_lem_1383 aux_sym_4354 r1) z (by omega)).1
    exact (show -2 + k = -1 by omega) ▸ aux_mem_lem_1383 aux_sym_4354 r1
  obtain ⟨Y, hY⟩ := aux_sym_187 (aux_lem_31247 d.ty.1.aux_sym_1289.2.1 aux_sym_8003 (by omega))
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = (l : ℚ_[l]) ^ ((aux_sym_9224 * β + β : ℕ) - a : ℤ) := ⟨_, rfl⟩
  have aux_sym_7933 : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  have aux_sym_1123 : ∀ (j : ℕ) (k : ℤ) z g, k ≤ -1 → z ∈ wt L d.x k → d.e *ᵥ z = z → AuxNs34 (aux_sym_10744 l) 1 z → aux_sym_2678 L ((j * σ) • z) g →
      t⁻¹ * g * t ∈ d.K' := fun j k z g o p q r e => by
    have := aux_sym_3657 d le_rfl (aux_sym_8822 _ _ β (aux_sym_4629 _ g t d.tt.1.1 e) (by
      rw [mulVec_smul, aux_sym_1530 p, smul_smul, hσ, mul_assoc, ← zpow_add₀ aux_sym_7933, ← mul_one (_⁻¹ : ℝ)]
      refine aux_lem_13227 ?_ r
      rw [map_mul, aux_sym_1545, ← zpow_natCast, ← _root_.zpow_neg]
      exact (mul_le_of_le_one_left (by positivity) (aux_le_lem_10243 _ j)).trans (zpow_le_zpow_right₀ l1 (by nlinarith))))
    exact ⟨this, aux_mem_lem_804 (norm_nonneg _) this (mul_mem (mul_mem (inv_mem aux_sym_1990.2) (aux_sym_8402 d e (by rw [mulVec_smul, q])).2.2.1) aux_sym_1990.2)⟩
  have aux_sym_6671 : ∀ j : ℕ, X (j * σ) ∈ S := fun j => by
    have e := (hX (j * σ)).1
    have k := aux_sym_4629 y u _ (inv_mem (aux_mem_lem_443 e)) aux_sym_9215
    rw [inv_inv, aux_eq_lem_5636 e (by
      rw [aux_sym_8511, smul_mulVec, smul_mulVec, mulVec_smul, aux_sym_10379 d.ty.1.aux_sym_1289.2.1 (aux_mem_lem_1383 aux_sym_4354 aux_sym_8003) (by norm_num), smul_zero, smul_zero]),
      aux_sym_8511, smul_mulVec] at k
    have := aux_eq_lem_10596 k (aux_lem_32162 aux_sym_9215 (hY (j * σ)).1 (by
      rw [mulVec_smul, aux_sym_1303 y aux_sym_2778 _ (zero_add (-1 : ℤ) ▸ aux_mem_lem_2635 (aux_mem_lem_1498 le_rfl h_step_34927) aux_sym_2778) y2 (aux_sym_8738 _ _ h_step_11980 y2), smul_zero]))
    refine ⟨⟨aux_mem_lem_443 e, ((aux_sym_8402 d e (by rw [mulVec_smul, h_step_11980])).2.2.2 (Submodule.smul_mem _ _ h_step_34927)).2⟩, (st _).2 ?_⟩
    rw [← mul_assoc (X _), mul_inv_eq_iff_eq_mul.1 this]
    simpa [mul_assoc] using mul_mem (aux_sym_1123 j _ _ _ le_rfl aux_sym_8003 (aux_sym_8738 _ _ h_step_11980 y2) (one_mul (1 : ℝ) ▸ (aux_lem_9299 _ L one_pos.le e2).aux_sym_317 h_step_28263
      one_pos.le one_pos.le) (hY _).1) (aux_sym_1123 j _ _ _ (by omega) aux_sym_4354 h_step_11980 e2 e)
  obtain ⟨i, hi⟩ := exists_of_prime_lem_4 t
  obtain ⟨T, -, hT⟩ := aux_sym_4293 _ L l (i + 2 * aux_sym_2711 * β + i) β
  have : Finite (S ⧸ (aux_sym_5953 L l).subgroupOf S) := (Subgroup.index_ne_zero_iff_finite).1 (aux_sym_204 S.subtype (aux_sym_5953 L l) T fun s => (hT s s.2.1.1 (by
    have := aux_lem_9406 (aux_lem_9406 hi (aux_sym_2926 s s.2) (by positivity) (by positivity)) ⟨hi.2, hi.1⟩ (by positivity) (by positivity)
    rwa [← pow_add, ← pow_add, show t * (t⁻¹ * s * t) * t⁻¹ = s by group] at this)).imp fun _ k => ⟨k.1, aux_sym_3657 d le_rfl k.2⟩).1
  refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective (fun j : Fin (l ^ (a - (aux_sym_9224 + 3 + 2 * aux_sym_2711) * β)) =>
    ((⟨_, aux_sym_6671 j⟩ : S) : S ⧸ (aux_sym_5953 L l).subgroupOf S)) fun j' j e => Fin.ext (aux_lem_7144 j.2 j'.2 (p := (aux_sym_9224 + 3) * β)
      (Nat.mul_le_mul_right _ (by omega)) ?_).symm))
  · rw [Nat.card_eq_fintype_card, Fintype.card_fin, ← pow_add]
    exact Nat.pow_le_pow_right (Fact.out : l.Prime).pos (by omega)
  have k : (X ((j' : ℕ) * σ))⁻¹ * X ((j : ℕ) * σ) ∈ aux_sym_5953 L l :=
    Subgroup.mem_subgroupOf.1 ((QuotientGroup.eq (s := (aux_sym_5953 L l).subgroupOf S) (a := ⟨_, aux_sym_6671 j'⟩) (b := ⟨_, aux_sym_6671 j⟩)).1 e)
  have aux_sym_7898 := d.aux_sym_2926.1 d.x (by simp)
  have aux_sym_4831 : ∀ r : ℚ_[l], ad L _ (r • F) *ᵥ d.x = (r * (2 : ℕ)) • F := fun r => by
    rw [aux_sym_8511, smul_mulVec, aux_eq_lem_10312, aux_iff_lem_1775.1 aux_sym_4354, ← neg_smul, smul_smul]; norm_num
  rw [(hX _).2] at k
  have := (aux_lem_26867 aux_sym_7898).add (one_mul ((l : ℝ) ^ β) ▸ ((aux_iff_lem_1094 (norm_nonneg _)).1 k).2.1.1.aux_sym_317 aux_sym_7898 one_pos.le (by positivity)) j₀
  rw [aux_eq_lem_5636 (hX _).1 (by rw [aux_sym_4831, aux_sym_8511, smul_mulVec, mulVec_smul, aux_sym_6513, smul_zero, smul_zero]), neg_add_cancel_left, aux_sym_4831,
    Pi.smul_apply, e1, smul_eq_mul, mul_one, ← sub_mul, map_mul, map_mul, hσ, aux_sym_1545, neg_sub, zpow_sub₀ (one_pos.trans_le l1).ne',
    zpow_natCast, zpow_natCast] at this
  have p : ∀ k, (0 : ℝ) < l ^ k := fun k => one_pos.trans_le (aux_sym_17 k)
  have := (mul_le_mul_of_nonneg_left (aux_sym_1186 d (k := 2) (by omega) 2 ⟨1, rfl⟩) (mul_nonneg ((aux_sym_10744 l).ν.nonneg _)
    (div_pos (p _) (p _)).le)).trans this
  rw [mul_inv_le_iff₀ (p _), ← mul_div_assoc, div_le_iff₀ (p _), ← pow_add, ← pow_add] at this
  exact this.trans (aux_sym_6169 (by linarith))

end aux_sym_6671.aux_sym_6929.AuxNs1546
