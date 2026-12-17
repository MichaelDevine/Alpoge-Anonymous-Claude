import Proofs.Matrix.MatrixDetFinrankIff2
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq26

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4804
open Matrix aux_sym_6671.L
variable {n : ℕ}

theorem aux_lem_14144 {Q : aux_sym_5046 n ℝ} (hQ : Q.PosDef) (A : aux_sym_5046 n ℤ) {β : aux_sym_5046 n ℝ} (e : β = 1 + (3 : ℝ) • A.map (Int.cast : ℤ → ℝ))
    (W : Submodule ℝ (aux_sym_3583 n ℝ)) (hW : ∀ v ∈ W, β *ᵥ v ∈ W) (iso : ∀ u ∈ W, ∀ v ∈ W, (β *ᵥ u) ⬝ᵥ Q *ᵥ β *ᵥ v = u ⬝ᵥ Q *ᵥ v)
    (z : aux_sym_3583 n ℤ) (hz : (fun i => (z i : ℝ)) ∈ W) : β *ᵥ (fun i => (z i : ℝ)) = fun i => (z i : ℝ) := by
  obtain ⟨B, hB⟩ : ∃ B, B = A.map (Int.cast : ℤ → ℝ) := ⟨_, rfl⟩
  rw [← hB] at e
  have e1 : ∀ v, β *ᵥ v = v + (3 : ℝ) • B *ᵥ v := fun v => by rw [e, add_mulVec, one_mulVec, smul_mulVec]
  have m1 : ∀ v ∈ W, B *ᵥ v ∈ W := fun v h => (W.smul_mem_iff three_ne_zero).1 ((W.add_mem_iff_right h).1 (e1 v ▸ hW v h))
  have mk : ∀ k, ∀ v ∈ W, B ^ k *ᵥ v ∈ W := fun k v h => by
    induction k with
    | zero => rwa [pow_zero, one_mulVec]
    | succ k ih => rw [pow_succ', ← mulVec_mulVec]; exact m1 _ ih
  have pos : ∀ v, 0 ≤ v ⬝ᵥ Q *ᵥ v := fun v => hQ.posSemidef.dotProduct_mulVec_nonneg v
  have aux_sym_10488 : ∀ v, v ⬝ᵥ Q *ᵥ v = 0 → v = 0 := fun v h => by_contra fun ne => (hQ.dotProduct_mulVec_pos ne).ne' h
  have aux_sym_8482 : ∀ v ∈ W, (B *ᵥ v) ⬝ᵥ Q *ᵥ B *ᵥ v ≤ 2⁻¹ * (v ⬝ᵥ Q *ᵥ v) := fun v h => by
    have a := iso v h v h
    have b := pos ((2 : ℝ) • v + (3 : ℝ) • B *ᵥ v)
    have c := pos v
    rw [e1] at a
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul] at a b
    linarith
  have nil : ∀ v ∈ W, B *ᵥ B *ᵥ v = 0 → B *ᵥ v = 0 := fun v h k => aux_sym_10488 _ (by
    have a := iso v h _ (m1 v h)
    rw [e1, e1, k, smul_zero, add_zero, add_dotProduct, smul_dotProduct, smul_eq_mul] at a
    linarith)
  have nil' : ∀ k, ∀ v ∈ W, B ^ k *ᵥ v = 0 → B *ᵥ v = 0 := fun k => by
    induction k with
    | zero => intro v _ h; rw [pow_zero, one_mulVec] at h; rw [h, mulVec_zero]
    | succ k ih => intro v h a; rw [pow_succ, ← mulVec_mulVec] at a; exact nil v h (ih _ (m1 v h) a)
  obtain ⟨c, c0, hc⟩ : ∃ c : ℝ, 0 < c ∧ ∀ v : aux_sym_3583 n ℝ, 1 ≤ ‖v‖ → c ≤ v ⬝ᵥ Q *ᵥ v := by
    obtain ⟨c, c0, hc⟩ := (isCompact_sphere (0 : aux_sym_3583 n ℝ) 1).exists_forall_le' (f := fun v => v ⬝ᵥ Q *ᵥ v)
      (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)).continuousOn (a := 0)
      fun v aux_sym_6589 => hQ.dotProduct_mulVec_pos (ne_zero_of_mem_sphere one_ne_zero ⟨v, aux_sym_6589⟩)
    refine ⟨c, c0, fun v aux_sym_6589 => ?_⟩
    have p := one_pos.trans_le aux_sym_6589
    have := hc (‖v‖⁻¹ • v) (by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ p.ne'])
    simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at this
    have aux_sym_7635 := inv_le_one_of_one_le₀ aux_sym_6589
    have i0 := (inv_pos.2 p).le
    exact this.trans ((mul_le_of_le_one_left (mul_nonneg i0 (pos v)) aux_sym_7635).trans (mul_le_of_le_one_left (pos v) aux_sym_7635))
  generalize hw : (fun i => (z i : ℝ)) = w at hz
  have aux_sym_3431 : ∀ k, (B ^ k *ᵥ w) ⬝ᵥ Q *ᵥ B ^ k *ᵥ w ≤ 2⁻¹ ^ k * (w ⬝ᵥ Q *ᵥ w + 1) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← mulVec_mulVec, pow_succ', mul_assoc]
      exact (aux_sym_8482 _ (mk k w hz)).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  have p1 : 0 < w ⬝ᵥ Q *ᵥ w + 1 := add_pos_of_nonneg_of_pos (pos w) one_pos
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos c0 p1) (show (2⁻¹ : ℝ) < 1 by norm_num)
  have lt := not_le.1 fun h => ((aux_sym_3431 k).trans_lt ((lt_div_iff₀ p1).1 hk)).not_ge (hc _ h)
  have aux_sym_3994 : ∀ i, (B ^ k *ᵥ w) i = ((A ^ k *ᵥ z) i : ℤ) := fun i => by
    rw [hB, ← hw, show A.map (Int.cast : ℤ → ℝ) ^ k = (A ^ k).map (Int.castRingHom ℝ) from
      (map_pow (Int.castRingHom ℝ).mapMatrix A k).symm]
    exact ((Int.castRingHom ℝ).map_mulVec (A ^ k) z i).symm
  rw [e1, nil' k w hz (funext fun i => ?_), smul_zero, add_zero]
  have := (norm_le_pi_norm _ i).trans_lt lt
  rw [aux_sym_3994, Real.norm_eq_abs, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at this
  rw [aux_sym_3994, this, Int.cast_zero, Pi.zero_apply]

theorem aux_lem_18049 (lv : F.aux_sym_3085) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5655 : F.AuxNs5713) (aux_sym_6849 : F.aux_sym_11004) : F.aux_sym_2246 := by
  intro D U y β hβ t e
  obtain ⟨a, cg⟩ := ((lv D 3).1 β).1 hβ
  obtain ⟨n1, aux_sym_3055, -, -, t1⟩ := aux_sym_6849 D D _ U y ((lv D 3).2 β a) t.1
  rw [aux_sym_122.aux_eq_lem_9447, e] at aux_sym_3055
  have aux_sym_1384 : U.map (aux_sym_5088 β).mulVecLin = U :=
    le_antisymm (((aux_sym_5655 D _ _).2 (t1 t)).2.2 U y t.1 aux_sym_3055.ge) (((aux_sym_5655 D U y).2 t).2.2 _ _ n1 aux_sym_3055.le)
  refine ⟨aux_sym_1384, fun z hz => ?_⟩
  have hm : aux_sym_10576 D.L (aux_sym_7426 ℝ β) := aux_eq_lem_13218 a
  have gi := aux_eq_lem_10532 (R := ℝ) β
  have aux_sym_4863 : ∀ v, aux_sym_47 β v = aux_sym_7426 ℝ β *ᵥ v := fun _ => rfl
  have hW : ∀ v ∈ aux_sym_4713 (D.aux_sym_5619 U), aux_sym_7426 ℝ β *ᵥ v ∈ aux_sym_4713 (D.aux_sym_5619 U) := fun v aux_sym_6589 => aux_iff_lem_1689.2 fun x hx => by
    rw [← aux_sym_1384, aux_lem_7492] at hx
    obtain ⟨x', h', rfl⟩ := hx
    rw [mulVecLin_apply, aux_sym_122.aux_eq_lem_9447, aux_sym_4863, ← hm.aux_sym_1028, aux_iff_lem_1689.1 aux_sym_6589 x' h', mulVec_zero]
  have aux_sym_6833 := (aux_sym_10256 D U y t.1).2.2.2.1
  have d : aux_sym_7426 ℝ β *ᵥ y - y ∈ aux_sym_4713 U := (e.le ⟨y, aux_sym_122.aux_mem_lem_1481 t.1.1, rfl⟩).2
  have aux_sym_10896 : ∀ v ∈ aux_sym_4713 (D.aux_sym_5619 U), ad D.L ℝ (aux_sym_7426 ℝ β *ᵥ y) *ᵥ v = ad D.L ℝ y *ᵥ v := fun v aux_sym_6589 => by
    rw [← sub_eq_zero, ← sub_mulVec, ← aux_sym_6328, aux_iff_lem_1689.1 aux_sym_6589 _ d]
  have aux_sym_4369 : ∀ v ∈ aux_sym_4713 (D.aux_sym_5619 U), aux_sym_2332 D.L y *ᵥ aux_sym_7426 ℝ β *ᵥ v = aux_sym_7426 ℝ β *ᵥ aux_sym_2332 D.L y *ᵥ v := fun v aux_sym_6589 => by
    simp only [aux_sym_2332, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, mulVec_add, mulVec_smul]
    rw [hm.aux_sym_1028, hm.aux_sym_1028, aux_sym_10896 _ (hW v aux_sym_6589), aux_sym_10896 _ (aux_sym_122.aux_mem_lem_2277 aux_sym_6833 (hW v aux_sym_6589))]
  choose A hA using cg
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) z
  choose x hx using hb
  have ex : (fun i => (x i : ℝ)) = ((b : ℤ) : ℝ) • aux_sym_8218 z := funext fun i => by
    have : ((x i : ℤ) : ℚ) = ((b : ℤ) : ℚ) * z i := (hx i).trans (zsmul_eq_mul _ _)
    show ((x i : ℤ) : ℝ) = ((b : ℤ) : ℝ) * (z i : ℝ)
    exact_mod_cast this
  have k := aux_lem_14144 (aux_sym_122.aux_lem_24295 t.1.1) (Matrix.of A) (β := aux_sym_7426 ℝ β) (Matrix.ext fun i j => by
      have := congrArg (Int.cast : ℤ → ℝ) (sub_eq_iff_eq_add'.1 (hA i j))
      simpa [Matrix.one_apply, apply_ite (Int.cast : ℤ → ℝ)] using this) _ hW (fun u _ v aux_sym_6589 => by
      rw [aux_sym_122.aux_lem_31129, aux_sym_122.aux_lem_31129, aux_sym_4369 v aux_sym_6589, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, aux_eq_lem_15457 a])
    x (ex ▸ Submodule.smul_mem _ _ (aux_sym_7515 hz))
  rw [ex, mulVec_smul, smul_right_inj (Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero b)), ← aux_sym_4863, ← aux_sym_122.aux_eq_lem_9447, eq_of_matrix_lem_481] at k
  exact funext fun i => Rat.cast_injective (α := ℝ) (congrFun k i)

end aux_sym_6671.aux_sym_4804
