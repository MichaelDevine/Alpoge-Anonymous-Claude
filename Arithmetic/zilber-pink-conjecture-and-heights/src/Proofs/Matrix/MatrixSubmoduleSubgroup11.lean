import Proofs.Matrix.MatrixSubmoduleSubgroup8
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly157
import Proofs.Matrix.MatrixPrimeFinsetEq2

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open aux_sym_4729.X
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929.AuxNs1546
open Matrix Finset aux_sym_6671.L aux_sym_4990 AuxNs5756
theorem aux_lem_30209 [aux_sym_4729.T.Sc] (de : aux_sym_6671.aux_sym_6929.T.auxDef_650) (aux_sym_2719 : aux_sym_6671.aux_sym_6929.T.auxDef_9297) (aux_sym_5325 : aux_sym_6671.aux_sym_6929.T.auxDef_9884) : aux_sym_6671.aux_sym_6929.T.auxDef_2849 := by
  intro c
  obtain ⟨C₀, de⟩ := de c
  obtain ⟨aux_sym_9224, aux_sym_8822⟩ := prime_mem_lem_4 aux_sym_2719 c
  obtain ⟨aux_sym_2711, aux_sym_6955⟩ := prime_sum_eq_lem aux_sym_5325 c
  refine ⟨C₀ + 2 * (aux_sym_9224 + aux_sym_2711 + 2), fun C hC => ?_⟩
  obtain ⟨_, de⟩ := de C (by omega)
  refine ⟨aux_sym_9224 + C + 4 + aux_sym_2711, fun n L l _ a β B δ w t d hB => ?_⟩
  replace de := de n L l a β B δ w t d
  obtain ⟨aux_sym_4629, aux_sym_8822⟩ := aux_sym_8822 d.ok.1
  obtain ⟨π, p1, p2⟩ := aux_sym_6955 d
  obtain ⟨s, j₀, e1, e2⟩ := aux_eq_lem_10268 (aux_sym_10744 l) d.ty.1.mem.2.2.2.2.2
  have aux_sym_3363 : d.e *ᵥ s • d.E = s • d.E := by rw [mulVec_smul, d.ty.1.mem.2.1]
  have h_step_41180 := (wt L d.h 0).smul_mem s d.ty.1.aux_sym_1289.2.2.2.1
  have aux_sym_10280 := (wt L d.x 1).smul_mem s (d.ty.1.one hB)
  generalize s • d.E = E at e1 e2 aux_sym_3363 h_step_41180 aux_sym_10280
  obtain ⟨X, hX⟩ := aux_sym_187 (aux_lem_31247 d.ty.1.aux_sym_1289.2.1 aux_sym_10280 one_ne_zero)
  have l1 : (1 : ℝ) ≤ l := pow_one (l : ℝ) ▸ aux_sym_17 1
  have aux_sym_3389 : (0 : ℝ) ≤ l ^ β := by positivity
  obtain ⟨hb, be, -, aux_sym_7745⟩ := d.aux_sym_2926
  have K' : ∀ g ∈ aux_sym_5953 L l, g ∈ aux_decl_371 d.h' → g ∈ d.K' := fun g m f => ⟨m, aux_mem_lem_804 (norm_nonneg _) m f⟩
  have aux_sym_8566 : ∀ j : ℕ, X (j * l ^ (aux_sym_9224 * β + C * β)) ∈ d.P C := fun j => by
    obtain ⟨v1, v2, v3, aux_sym_5719⟩ := aux_sym_8402 d (hX (j * l ^ (aux_sym_9224 * β + C * β))).1 (by rw [mulVec_smul, aux_sym_3363])
    have := aux_sym_8822 _ _ (C * β) (hX (j * l ^ (aux_sym_9224 * β + C * β))).1 (mul_one ((l : ℝ) ^ (aux_sym_9224 * β + C * β))⁻¹ ▸ aux_lem_13227 (by
      rw [map_mul, ← zpow_natCast, aux_sym_1545, _root_.zpow_neg, zpow_natCast]
      exact mul_le_of_le_one_left (by positivity) (aux_le_lem_10243 _ j)) e2)
    exact ⟨⟨⟨⟨this, v1⟩, v2⟩, aux_mem_lem_804 (by positivity) this (aux_sym_5719 (Submodule.smul_mem _ _ h_step_41180)).1⟩, aux_mem_lem_804 (by positivity) this v3⟩
  have z := d.ty.1.mem.2.2.2.1
  have aux_sym_2758 : d.e *ᵥ d.e *ᵥ d.x = d.e *ᵥ d.x := by rw [mulVec_mulVec, d.ty.1.aux_sym_3817.1]
  have x0 : d.e *ᵥ d.x ∈ wt L d.x 0 := aux_iff_lem_1775.2 (by
    rw [mulVec_mulVec, ← aux_sym_4502, ← mulVec_mulVec, aux_sym_6513, mulVec_zero, Int.cast_zero, zero_smul])
  have h_step_50714 : ∀ s, (X s).1 *ᵥ d.e *ᵥ d.x = d.e *ᵥ d.x - s • E := fun s => by
    have : ad L _ (s • E) *ᵥ d.e *ᵥ d.x = -(s • E) := by
      rw [aux_sym_8511, smul_mulVec, mulVec_mulVec, (d.ty.1.aux_sym_3817.2.2 E aux_sym_3363).1, ← mulVec_mulVec, aux_eq_lem_10312, aux_iff_lem_1775.1 aux_sym_10280, Int.cast_one, one_smul,
        mulVec_neg, aux_sym_3363, smul_neg]
    rw [aux_eq_lem_5636 (hX s).1 (by rw [this, mulVec_neg, aux_sym_6513, neg_zero]), this, sub_eq_add_neg]
  have sep : ∀ j ∈ range (l ^ (a - (aux_sym_9224 + C + 4 + aux_sym_2711) * β)), ∀ j' ∈ range (l ^ (a - (aux_sym_9224 + C + 4 + aux_sym_2711) * β)), ∀ g : aux_sym_9710 n l,
      g.1 * d.e = d.e → (X (j' * l ^ (aux_sym_9224 * β + C * β)) * t)⁻¹ * g * (X (j * l ^ (aux_sym_9224 * β + C * β)) * t) ∈ aux_sym_5953 L l → j = j' :=
    fun j m j' m' g ge k => by
    have := (aux_lem_9406 (aux_lem_9406 aux_sym_7745 ((aux_iff_lem_1094 (norm_nonneg _)).1 k).2.1 aux_sym_3389 one_pos.le) ⟨aux_sym_7745.2, aux_sym_7745.1⟩ (by positivity) aux_sym_3389).1.aux_sym_317
      (be.aux_sym_317 (hb d.x (by simp)) aux_sym_3389 aux_sym_3389) (by positivity) (by positivity)
    rw [show ∀ t₀ A A' : aux_sym_9710 n l, t₀⁻¹ * t * ((A' * t)⁻¹ * g * (A * t)) * (t₀⁻¹ * t)⁻¹ = t₀⁻¹ * (A'⁻¹ * (g * (A * t₀))) from
      fun _ _ _ => by group] at this
    simp only [Units.val_mul, ← mulVec_mulVec, d.tt.2.2 0 _ x0, mul_zero, zpow_zero, one_smul] at this
    rw [show g.1 *ᵥ (X _).1 *ᵥ d.e *ᵥ d.x = (X _).1 *ᵥ d.e *ᵥ d.x by
      rw [h_step_50714, ← aux_sym_3363, ← mulVec_smul, ← mulVec_sub, mulVec_mulVec, ge], mulVec_mulVec _ (X _)⁻¹.1, ← Units.val_mul, (hX _).2, h_step_50714,
      mulVec_sub, mulVec_smul, aux_eq_lem_12033 d x0, aux_eq_lem_12033 d aux_sym_10280, mul_zero, neg_zero, zpow_zero, one_smul, smul_smul] at this
    have := (aux_lem_24951 (be.aux_sym_317 (hb d.x (by simp)) aux_sym_3389 aux_sym_3389) (le_mul_of_one_le_left (by positivity) (by
      rw [mul_one, ← pow_add]; exact aux_sym_17 _))).add (aux_lem_26867 this) j₀
    rw [← sub_eq_add_neg, sub_sub_cancel, Pi.smul_apply, e1, smul_eq_mul, mul_one, mul_one, ← sub_mul, map_mul, map_mul,
      ← zpow_natCast (l : ℚ_[l]), aux_sym_1545, aux_sym_1545, neg_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast, mul_right_comm,
      mul_inv_le_iff₀ (by positivity)] at this
    exact aux_lem_7144 (mem_range.1 m) (mem_range.1 m') (p := (aux_sym_9224 + C + 4) * β) (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
      (this.trans_eq (by ring))
  have tb : ∀ (M : aux_sym_5046 n ℚ_[l]) (f : ℤ → ℤ), (∀ k ∈ Icc (-2 : ℤ) 2, -f k ≤ (2 * a : ℕ)) → (∀ i, ∀ y ∈ wt L d.x i, M *ᵥ y =
      (l : ℚ_[l]) ^ f i • y) → aux_sym_8736 (aux_sym_10744 l) (l ^ (2 * a) * l ^ (aux_sym_2711 * β)) M := fun M f h k i j => by
    rw [← mul_one M, ← p1, mul_sum, Matrix.sum_apply]
    refine aux_le_lem_93 _ (by positivity) fun q m => ?_
    rw [show M * π q = (l : ℚ_[l]) ^ f q • π q from aux_eq_lem_4159 fun y => by rw [← mulVec_mulVec, k q _ ((p2 q).2 y).1, smul_mulVec]]
    exact aux_lem_13227 (x := π q i) (by rw [aux_sym_1545, ← zpow_natCast]; exact zpow_le_zpow_right₀ l1 (h q m)) ((p2 q).1 i) j
  have aux_sym_1990 := aux_mem_lem_1672 d d.tt.1.1 d.tt.1.2
  classical
  refine ⟨l ^ (a - (aux_sym_9224 + C + 4 + aux_sym_2711) * β), ⟨⟨inf_le_left, fun g m => aux_sym_3657 d (Nat.le_mul_of_pos_left _ (by omega)) m.1.1.1.1,
    fun g m => ⟨aux_sym_3657 d (le_add_left (Nat.le_mul_of_pos_left _ (by omega))) m, aux_mem_lem_537 (by positivity)
      (aux_le_lem_5754 (by positivity) (aux_le_lem_2281 (by omega)) m)⟩, d.tt.1.1, ?_⟩, ⟨{↑(1 : aux_sym_9710 n l)}, (card_singleton _).le, fun k m o ho =>
      mem_singleton.2 ((congrArg (k • ·) (mem_singleton.1 ho)).trans (QuotientGroup.eq.2 (by
        simpa using K' k m.1 (aux_mem_lem_1672 d m.1.1 m.2).2))), fun k m => ?_⟩, (range _).image fun j : ℕ => X (j * l ^ (aux_sym_9224 * β + C * β)),
    (card_image_of_injOn fun j m j' m' e => sep j m j' m' 1 (one_mul _) (by
      rw [show X _ = X _ from e, mul_one, inv_mul_cancel]; exact one_mem _)).trans (card_range _), forall_mem_image.2 fun j m =>
    ⟨aux_sym_8566 j, ⟨_, inv_mem (Subgroup.subset_closure ⟨_, (hX _).1⟩), by
      rw [inv_mul_cancel_right, inv_mul_cancel]; exact one_mem _⟩, forall_mem_image.2 fun j' m' g _ ge k => by
        rw [sep j m j' m' g ge k]⟩⟩, by rw [← pow_add]; exact Nat.pow_le_pow_right (Fact.out : l.Prime).pos (by omega)⟩
  · have := aux_lem_9406 (g := d.t₀) ⟨tb _ _ (fun k m => by push_cast; nlinarith [mem_Icc.1 m]) d.tt.2.2,
      tb _ _ (fun k m => by push_cast; nlinarith [mem_Icc.1 m]) fun _ _ => aux_eq_lem_12033 d⟩ aux_sym_7745 (by positivity) aux_sym_3389
    rw [mul_inv_cancel_left, ← pow_add, ← pow_add] at this
    exact AuxNs5426.aux_lem_804 this (aux_sym_6169 (by nlinarith only [Nat.zero_le ((aux_sym_9224 + C + 3) * β)]))
  obtain ⟨m, hm, u, ⟨sl, -, rfl, hs⟩, aux_sym_5336⟩ := de k m
  have : t⁻¹ * sl.prod * t ∈ d.K' := by
    refine (fun h : sl.prod ∈ d.K'.comap (MulAut.conj t⁻¹).toMonoidHom => by simpa using h) (list_prod_mem fun g q => ?_)
    obtain ⟨y, ⟨⟨y, rfl⟩, aux_sym_2778⟩, y2, h_step_28263⟩ := hs g q
    rw [neg_neg] at aux_sym_2778
    change d.e *ᵥ y ∈ _ at aux_sym_2778
    have aux_sym_5223 : ∀ y, d.e *ᵥ d.e *ᵥ y = d.e *ᵥ y := fun y => by rw [mulVec_mulVec, d.ty.1.aux_sym_3817.1]
    have : t⁻¹ * g * t ∈ d.K' := K' _ (aux_sym_3657 d le_rfl (aux_sym_8822 _ _ β (aux_sym_4629 _ g t d.tt.1.1 h_step_28263) (by
      have : AuxNs34 (aux_sym_10744 l) (1 * (l ^ (aux_sym_2711 * β) * ((l : ℝ) ^ (C / 2 * β))⁻¹)) (d.t₀⁻¹.1 *ᵥ d.e *ᵥ y) := fun i => by
        rw [← one_mulVec (d.e *ᵥ y), ← p1, sum_mulVec, mulVec_sum, Finset.sum_apply]
        refine aux_le_lem_93 _ (by positivity) fun q _ => ?_
        rw [aux_eq_lem_12033 d ((p2 q).2 _).1]
        rcases le_or_gt q 0 with o | o
        · exact aux_lem_13227 (by rw [aux_sym_1545]; exact zpow_le_one_of_nonpos₀ l1 (by nlinarith)) ((p2 q).1.aux_sym_317 y2 (by positivity) (by positivity)) i
        · rw [← aux_sym_5223, of_i_sup_lem (fun y => π q *ᵥ d.e *ᵥ y = 0) (by simp) (fun x y p p' => by rw [mulVec_add, mulVec_add, p, p', add_zero])
            (fun j o' y m => by_contra fun z => by
              obtain ⟨r1, r2, aux_sym_1252⟩ := (p2 q).2 (d.e *ᵥ y)
              have := (d.ty.1.aux_sym_7837 _ j q (r2 (aux_sym_5223 y)) (aux_sym_1252 j (mem_of_matrix_lem_18 (d.ty.1.aux_sym_3817.2.2 _ d.ty.1.mem.1).1.symm m)) r1 z (by omega)).2 hB
              nlinarith) aux_sym_2778]
          simp; positivity
      have := aux_sym_7745.2.aux_sym_317 this aux_sym_3389 (by positivity)
      rw [mulVec_mulVec, ← Units.val_mul, _root_.mul_inv_rev, inv_inv, mul_inv_cancel_right] at this
      refine aux_lem_24951 this ?_
      rw [one_mul, ← mul_assoc, ← pow_add, mul_inv_le_iff₀ (by positivity), le_inv_mul_iff₀ (by positivity), ← pow_add]
      exact aux_sym_6169 (by nlinarith only [Nat.mul_le_mul_right β (by omega : aux_sym_9224 + aux_sym_2711 + 2 ≤ C / 2)]))))
      (mul_mem (mul_mem (inv_mem aux_sym_1990.2) (aux_sym_8402 d h_step_28263 (aux_sym_5223 y)).2.2.1) aux_sym_1990.2)
    simpa using this
  have := mul_mem this aux_sym_5336
  rw [show t⁻¹ * sl.prod * t * ((m * sl.prod * t)⁻¹ * (k * t)) = (m * t)⁻¹ * k * t by group] at this
  exact ⟨m * t, mul_mem ⟨hm.1.1, hm.2⟩ d.tt.1, mem_singleton.2 (QuotientGroup.eq.2 (by rw [mul_one]; exact inv_mem this)), 1,
    one_mem _, by rw [mul_one]; exact this.1⟩
end aux_sym_6671.aux_sym_6929.AuxNs1546
