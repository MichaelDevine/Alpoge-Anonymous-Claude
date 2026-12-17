import Proofs.Polynomial.PolyMatrixDet77
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.General.Det8
import Proofs.Matrix.MatrixEq10
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.AuxNs2140
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_2962.AuxNs4467 aux_sym_6671.aux_sym_10278 aux_sym_6671.aux_sym_10278.A aux_sym_6671.aux_sym_6529.aux_sym_7990
open W (auxDef_2239 aux_sym_1372 aux_sym_816 auxDef_194 aux_sym_8415 matrixDef_334)
variable {D D' : AuxStruct54} {p : Matrix (Fin D.n) (Fin D'.n) ℚ} {N X M : ℕ} {e : aux_sym_5046 D.n ℝ}
theorem aux_lem_4174 : AuxNs3950 := fun n => ⟨5, fun D D' p N _ s s' b k' => by
  obtain ⟨q, q0, aux_sym_1323, hq⟩ := aux_iff_lem_1642.1 b.1
  choose P aux_sym_2418 using fun i j => Subring.mem_bot.1 (hq i j)
  have d0 : ∀ D : AuxStruct54, (aux_sym_9261 D.L ℤ).det ≠ 0 := fun D z => det_ne_zero_lem_7 (R := ℚ) D.mem (((Int.castRingHom ℚ).map_det (aux_sym_9261 D.L ℤ)).symm.trans (by rw [z, map_zero]))
  obtain ⟨d, aux_sym_7311⟩ : ∃ d, d = (aux_sym_9261 D.L ℤ).det * (aux_sym_9261 D'.L ℤ).det * q ^ 2 := ⟨_, rfl⟩
  try have h_step_33965 := aux_sym_4729.aux_sym_10314.aux_sym_6738.eq aux_sym_7311
  refine ⟨3 * d.natAbs, mul_pos three_pos (Int.natAbs_pos.2 (aux_sym_7311 ▸ mul_ne_zero (mul_ne_zero (d0 D) (d0 D')) (by positivity))), ?_, fun M => ?_⟩
  · have a : ∀ x : ℤ, |x| ≤ N → x.natAbs ≤ N + 2 := fun x h => by rw [Int.abs_eq_natAbs] at h; omega
    rw [aux_sym_7311, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, show (N + 2) ^ 5 = (N + 2) * ((N + 2) * (N + 2) * (N + 2) ^ 2) by ring]
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.mul_le_mul (a _ b.2.2.2.2.1) (a _ k')) (Nat.pow_le_pow_left (by omega) 2))
  have aux_sym_3042 : ∀ {n} (A B : aux_sym_5046 n ℤ), aux_sym_2902.aux_sym_3395 (A * B) = aux_sym_2902.aux_sym_3395 A * aux_sym_2902.aux_sym_3395 B := fun A B => Matrix.map_mul (f := Int.castRingHom ℚ)
  have aux_sym_1323 : ∀ {n}, aux_sym_2902.aux_sym_3395 (1 : aux_sym_5046 n ℤ) = 1 := map_one (Int.castRingHom ℚ).mapMatrix
  have az : ∀ {n} (t : ℤ) (A : aux_sym_5046 n ℤ), aux_sym_2902.aux_sym_3395 (1 + t • A) = 1 + t • aux_sym_2902.aux_sym_3395 A := fun t A =>
    (map_add (Int.castRingHom ℚ).mapMatrix _ _).trans (by rw [map_one, map_zsmul]; rfl)
  have A : ∀ γ' ∈ D'.aux_sym_5807 (M * (3 * d.natAbs)), ∃ G, aux_sym_2711 (3 * M) G 1 ∧ aux_sym_2902.aux_sym_3395 G * p = p * aux_sym_3395 γ' ∧ ∀ ω ∈ auxDef_2239 D, ω * aux_sym_2902.aux_sym_3395 G = aux_sym_2902.aux_sym_3395 G * ω := fun γ' h => by
    choose Z z using (((aux_lem_8125 D' _).1 γ').1 h).2
    have e : aux_sym_3395 γ' = 1 + ((M * (3 * d.natAbs) : ℕ) : ℤ) • aux_sym_2902.aux_sym_3395 (of Z) :=
      (congrArg aux_sym_2902.aux_sym_3395 (eq_add_of_sub_eq' (Matrix.ext z))).trans (az _ _)
    by_cases M0 : M * (3 * d.natAbs) = 0
    · exact ⟨1, aux_sym_2902.aux_sym_6933, by simp [e, M0], by simp⟩
    obtain ⟨_, c⟩ := aux_eq_lem_2581 s' (s := aux_sym_2902.aux_sym_3395 (of Z)) fun ω w => (aux_sym_2902.aux_decl_336 (Nat.pos_of_ne_zero M0)).1 (by
      have := aux_eq_lem_8355 ((dvd_mul_right 3 _).mul_left M) h ω w
      rwa [e, mul_add, add_mul, mul_one, one_mul, add_right_inj, mul_smul_comm, smul_mul_assoc, natCast_zsmul, natCast_zsmul,
        ← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ] at this)
    obtain ⟨T, t1, t2, -⟩ := c D p N N b
    obtain ⟨B, eB⟩ := den s s' b (P := of P) (q := q) (Matrix.ext fun i j => by
      simpa [aux_sym_4062] using congrArg (Rat.cast : ℚ → ℝ) (aux_sym_2418 i j)) t1 t2
    have g : aux_sym_2902.aux_sym_3395 (1 + (3 * M * d.sign : ℤ) • B) = 1 + ((M * (3 * d.natAbs) : ℕ) : ℤ) • T := by
      rw [az, eB, ← aux_sym_7311, smul_smul, mul_assoc, Int.sign_mul_self_eq_natAbs, mul_comm 3, mul_assoc, Nat.cast_mul, Nat.cast_mul]
      rfl
    exact ⟨1 + (3 * M * d.sign : ℤ) • B, fun i j => ⟨d.sign * B i j, by simp [mul_assoc, -zsmul_eq_mul]⟩, by
      rw [g, e, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, t1, Matrix.one_mul, Matrix.mul_one],
      fun ω w => by rw [g, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, t2 ω w]⟩
  intro γ' h
  obtain ⟨G, g1, g2, aux_sym_8244⟩ := A γ' h
  obtain ⟨G', -, f2, aux_sym_2616⟩ := A _ (inv_mem h)
  have aux_sym_1524 := (((aux_lem_8125 D' _).1 γ').1 h).1
  have aux_sym_2279 := Matrix.map_injective (m := Fin D.n) (n := Fin D.n) (f := (Int.cast : ℤ → ℚ)) Int.cast_injective
  have i : G * G' = 1 := aux_sym_2279 ((aux_sym_3042 ..).trans ((aux_lem_361 b (fun ω w => by rw [← mul_assoc, aux_sym_8244 ω w, mul_assoc, aux_sym_2616 ω w, mul_assoc]) (by simp) (by
    rw [Matrix.mul_assoc, f2, ← Matrix.mul_assoc, g2, Matrix.mul_assoc, show aux_sym_3395 γ' * aux_sym_3395 γ'⁻¹ = 1 from (aux_eq_lem_10532 γ').1, Matrix.mul_one,
      Matrix.one_mul])).trans aux_sym_1323.symm))
  let γ : aux_sym_5527 D.n := ⟨G, G', i, mul_eq_one_comm.1 i⟩
  have hm : L.aux_sym_10576 D.L (aux_sym_2902.aux_sym_3395 G) := gen b (P := LinearMap.eqLocus (LinearMap.mulLeft ℚ (aux_sym_2902.aux_sym_3395 G) ∘ₗ aux_sym_5248 D.L ℚ)
      (LinearMap.mulRight ℚ (aux_sym_2902.aux_sym_3395 G) ∘ₗ aux_sym_5248 D.L ℚ ∘ₗ (aux_sym_2902.aux_sym_3395 G).mulVecLin)) fun ω w x => by
    change aux_sym_2902.aux_sym_3395 G * ad D.L ℚ _ = ad D.L ℚ (aux_sym_2902.aux_sym_3395 G *ᵥ _) * aux_sym_2902.aux_sym_3395 G
    rw [mulVec_mulVec _ _ ω, ← aux_sym_8244 ω w, ← mulVec_mulVec, (aux_sym_119 w).ad, (aux_sym_119 w).ad, ← mul_assoc, ← aux_sym_8244 ω w, mul_assoc, mul_assoc, mulVec_mulVec, g2, ← mulVec_mulVec]
    refine congrArg _ (aux_lem_361 b (fun ω w => by rw [← mul_assoc, aux_sym_8244 ω w, mul_assoc, w, mul_assoc])
      (fun ω w => by rw [← mul_assoc, w, mul_assoc, aux_sym_8244 ω w, mul_assoc]) ?_)
    rw [Matrix.mul_assoc, ← b.2.2.1, ← Matrix.mul_assoc, g2, Matrix.mul_assoc, show aux_sym_3395 γ' * _ = _ from aux_eq_lem_13218 aux_sym_1524 x, Matrix.mul_assoc, g2,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, b.2.2.1]
    rfl
  have hz : L.aux_sym_10576 D.L G := fun x => aux_sym_2279 ((aux_sym_3042 ..).trans (Eq.trans (by
    rw [show aux_sym_2902.aux_sym_3395 (ad D.L ℤ x) = ad D.L ℚ (aux_sym_7755 x) from aux_sym_2902.eq_of_ring_hom_lem_405 D.L (Int.castRingHom ℚ) x, hm, ← aux_sym_2902.aux_eq_lem_11509]
    exact congrArg (· * _) (aux_sym_2902.eq_of_ring_hom_lem_405 D.L (Int.castRingHom ℚ) _).symm) (aux_sym_3042 ..).symm))
  have aux_sym_3129 : D'.y₀ ∈ D'.X := mem_connectedComponentIn D'.mem
  have mv : ∀ (g : aux_sym_5527 D.n) (g' : aux_sym_5527 D'.n), L.aux_sym_10576 D.L g.1 → aux_sym_3395 g * p = p * aux_sym_3395 g' → g' ∈ D'.aux_sym_5807 (M * (3 * d.natAbs)) → aux_sym_47 g '' D.X ⊆ D.X := fun g g' a e m => by
    have r : ∀ {n} (g : aux_sym_5527 n), aux_sym_4062 (aux_sym_3395 g) = aux_sym_7426 ℝ g := fun g => Matrix.ext fun _ _ => Rat.cast_intCast _
    have u : aux_sym_47 g (aux_sym_816 p D'.y₀) = aux_sym_816 p (aux_sym_47 g' D'.y₀) := (mulVec_mulVec ..).trans (Eq.trans (congrArg (· *ᵥ _) (show aux_sym_7426 ℝ g * aux_sym_4062 p = aux_sym_4062 p * aux_sym_7426 ℝ g' by
      simpa only [aux_eq_lem_15563, r] using congrArg aux_sym_4062 e)) (mulVec_mulVec ..).symm)
    refine ((isPreconnected_connectedComponentIn.image (aux_sym_7426 ℝ g *ᵥ ·) (by fun_prop)).subset_connectedComponentIn
      ⟨_, b.2.2.2.1 _ aux_sym_3129, u⟩ (Set.forall_mem_image.2 fun _ c => L.aux_sym_10576.aux_sym_8060 (fun x => ?_) (aux_eq_lem_10532 g).1 (aux_sym_10142 c))).trans_eq
        (connectedComponentIn_eq (b.2.2.2.1 _ ((((aux_lem_8125 D' _).1 g').1 m).1.2.le ⟨_, aux_sym_3129, rfl⟩))).symm
    rw [aux_eq_lem_15803, aux_eq_lem_15803, pi_eq_sum_univ' x]
    simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
    have := congrArg aux_sym_2902.AuxNs4837.aux_sym_3459 (a (Pi.single i 1))
    rw [map_mul, map_mul, aux_sym_2902.AuxNs4837.aux_eq_lem_3001, aux_sym_2902.AuxNs4837.aux_eq_lem_3001, aux_sym_2902.AuxNs4837.aux_eq_lem_7136, show aux_sym_8218 (aux_sym_7755 (Pi.single i 1)) = Pi.single i 1 from
      funext fun k => by simp [aux_sym_8218, aux_sym_7755, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)]] at this
    exact this
  exact ⟨γ, Subgroup.subset_closure ⟨⟨hz, (mv γ γ' hz g2 h).antisymm (by
    conv_lhs => rw [← aux_sym_324 D.X, ← mul_inv_cancel γ, aux_sym_10662]
    exact Set.image_mono (mv γ⁻¹ _ (hz.aux_decl_130 i) f2 (inv_mem h)))⟩, g1⟩, g2⟩⟩
end aux_sym_6671.aux_sym_6529.AuxNs2140
