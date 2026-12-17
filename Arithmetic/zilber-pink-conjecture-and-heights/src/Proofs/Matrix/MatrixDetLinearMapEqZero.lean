import Proofs.Matrix.MatrixDetLinearMap30
import Proofs.General.AuxModule159
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.Matrix.MatrixSubmoduleLinearMapLe10
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
local instance (priority := 500) aux_sym_4729.aux_sym_10314.h_step_48440 {Sₜ h_step_18191} {h_step_6157 : Type} {h_step_54760 : h_step_6157 → ℝ} {n : h_step_6157 → ℕ} [h_step_38883 : aux_sym_4729.aux_sym_10314.aux_sym_5701 Sₜ (aux_sym_4729.aux_sym_10314.aux_sym_4373 h_step_54760 fun h_step_10517 => delta% aux_sym_6671.aux_sym_10278.U.aux_sym_2758 (n h_step_10517)) h_step_18191] : aux_sym_4729.aux_sym_10314.aux_sym_5701 Sₜ (aux_sym_4729.aux_sym_10314.aux_sym_4373 h_step_54760 fun h_step_10517 => aux_sym_6671.aux_sym_10278.U.aux_sym_2758 (n h_step_10517)) h_step_18191 := h_step_38883
local instance aux_sym_4729.aux_sym_10314.h_step_2805 {Sₜ h_step_18191} {n : ℕ} [h_step_38883 : aux_sym_4729.aux_sym_10314.aux_sym_5701 Sₜ (aux_sym_4729.aux_sym_10314.aux_sym_10453 (delta% aux_sym_6671.aux_sym_10278.U.aux_sym_2758 n)) h_step_18191] : aux_sym_4729.aux_sym_10314.aux_sym_5701 Sₜ (aux_sym_4729.aux_sym_10314.aux_sym_10453 (aux_sym_6671.aux_sym_10278.U.aux_sym_2758 n)) h_step_18191 := h_step_38883
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10665.G.I
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_10278 aux_sym_6671.aux_sym_10278.U Filter Topology
open W (aux_sym_11009 aux_sym_2804 auxDef_194)
open NormedSpace (exp)
open N.aux_sym_10325 (aux_sym_4428 aux_decl_176 aux_sym_8863)
open scoped N.aux_sym_10325
open Complex hiding exp
open P (aux_sym_4150 aux_eq_lem_10405)
open B (AuxNs5826 aux_sym_6119 aux_lem_1546 aux_sym_5278)
variable {D : AuxStruct54} {T : ℝ} {x : aux_sym_3583 D.n ℝ} {P : aux_sym_5527 D.n} {F F' : aux_sym_5046 D.n ℝ}
theorem matrix_complex_eq_zero_lem_15 (z : AuxNs600) (n ν j : ℕ) : aux_sym_4729.aux_sym_10314.aux_sym_2678 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 n).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 ν).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 j))) (aux_sym_4729.aux_sym_10314.aux_sym_326 10) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun (c : ℕ) => ∀ (D : AuxStruct54) (T N m : ℕ) x P (u : Fin m → aux_sym_3583 D.n ℤ), D.n ≤ n → N ≤ n →
    Fintype.card (Fin N → Fin D.n) ≤ ν → aux_sym_7659 D x P T → (∀ i, aux_sym_8639 D x (aux_sym_3459 (u i)) ≤ T ^ j) →
    ∃ (d : ℕ) (W : Matrix (Fin d) (Fin N → Fin D.n) ℤ), d ≤ ν ∧ aux_sym_8252 (W.map (Int.castRingHom ℝ) * aux_sym_7793 (Fin N) (aux_sym_7426 ℝ P)) (T ^ c) ∧
      (∀ e : Fin m × aux_sym_3583 D.n ℤ, W * aux_sym_3475 D.L (Fin N) ℤ (u e.1) e.2 = 0) ∧ Function.Injective (W.map (Int.castRingHom ℂ)).vecMul ∧
      ∀ w, (∀ e : Fin m × aux_sym_3583 D.n ℤ, w ᵥ* (aux_sym_3475 D.L (Fin N) ℤ (u e.1) e.2).map (Int.castRingHom ℂ) = 0) →
        ∃ t, w = t ᵥ* W.map (Int.castRingHom ℂ) := by
  obtain ⟨c, z⟩ := matrix_complex_eq_zero_lem_6 z ν
  refine ⟨(n + (j + 1 + 1 + aux_sym_2758 n) + 1 + 1 + 1) * c, fun D T N m x P u l l' l'' s q => ?_⟩
  have t := s.2.1
  have C := aux_sym_1771 s.1
  obtain ⟨d, W, aux_sym_3055, aux_sym_2416, aux_sym_9490, aux_sym_4648, h_step_39768⟩ := z _ _ (fun e : Fin m × Fin D.n => aux_sym_7793 (Fin N) P⁻¹.1 *
      (aux_sym_3475 D.L (Fin N) ℤ (u e.1) (P.1ᵀ e.2) * aux_sym_7793 (Fin N) P.1)) (T ^ (n + (j + 1 + 1 + aux_sym_2758 n) + 1 + 1)) l'' fun e I J => by
    have k := aux_lem_2302 t (aux_eq_lem_9594 x _ ▸ q e.1) (s.aux_sym_62 e.2) (C.aux_sym_4426 _)
    have aux_sym_5336 := card_of_matrix_lem_3 (κ := Fin N) (X := aux_sym_7426 ℝ P⁻¹ * (ad D.L ℝ ⁅aux_sym_3459 (u e.1), aux_sym_490 P e.2⁆ * aux_sym_7426 ℝ P)) (fun a b => aux_sym_1303 t (by
      rw [aux_sym_6188, ← mulVec_mulVec, ← aux_lem_5812]
      exact s.aux_sym_1184 l ((C.aux_decl_381 _ _).trans (aux_lem_2302 t ((C.aux_decl_381 _ _).trans k) (s.aux_sym_62 b) (C.aux_sym_4426 _))) a) le_rfl) I J
    replace aux_sym_5336 := aux_sym_5336.trans (aux_lem_2302 t (aux_le_lem_5953 ((Fintype.card_fin N).trans_le l') t) le_rfl (by positivity))
    have aux_sym_5555 := (mul_le_of_le_one_right (abs_nonneg _) (matrix_lem_111 I J)).trans (aux_sym_1303 t (j := n + (j + 1 + 1 + aux_sym_2758 n) + 1) ((C.aux_sym_5119 _ _).trans k)
      (by omega))
    have r : ∀ v : aux_sym_3583 D.n ℤ, Int.castRingHom ℝ ∘ v = aux_sym_3459 v := fun v => funext fun i => (aux_eq_lem_11203 v i).symm
    rw [← Int.cast_le (R := ℝ), Int.cast_abs, Int.cast_natCast, Nat.cast_pow]
    change |(Matrix.map _ (Int.castRingHom ℝ)) I J| ≤ _
    rw [Matrix.map_mul, Matrix.map_mul, aux_lem_14912, aux_lem_14912, aux_eq_lem_8367, r, r, ← aux_eq_lem_478, aux_sym_3475, LinearMap.mk₂_apply, add_mul, smul_mul_assoc,
      smul_mul_assoc, one_mul, ← eq_of_matrix_lem_244 (g := P.1.map (Int.castRingHom ℝ)) (x' := ad D.L ℝ (_ *ᵥ _)) ((mul_assoc _ _ _).symm.trans
        ((congrArg (· * _) (aux_eq_lem_10532 P).1).trans (one_mul _))), mul_add, mul_smul_comm, mul_smul_comm, ← mul_assoc,
      mul_eq_one_comm.1 (aux_eq_lem_9693 ℝ N P), one_mul, two_smul]
    exact (abs_add_le _ _).trans (aux_lem_18243 t ((abs_add_le _ _).trans (aux_lem_18243 t aux_sym_5336 aux_sym_5336)) ((abs_mul _ _).trans_le aux_sym_5555))
  have aux_sym_7635 : aux_sym_7793 (Fin N) P.1 * aux_sym_7793 (Fin N) P⁻¹.1 = 1 := by rw [← eq_of_matrix_lem_526, P.mul_inv, aux_eq_lem_9635]
  refine ⟨d, W * aux_sym_7793 (Fin N) P⁻¹.1, aux_sym_3055, fun a b => ?_, fun e => ?_, of_matrix_lem_155 aux_sym_4648 _, fun w k => ?_⟩
  · rw [Matrix.map_mul, aux_lem_14912, Matrix.mul_assoc, show _ * aux_sym_7793 (Fin N) (aux_sym_7426 ℝ P) = 1 from aux_eq_lem_9693 ℝ N P⁻¹, Matrix.mul_one, pow_mul]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (aux_lem_18243 t le_rfl (t.trans (le_self_pow₀ (by linarith) (by omega)))) c)
    rw [map_apply, eq_intCast]
    exact_mod_cast aux_sym_2416 a b
  · rw [← one_mulVec e.2, ← P.mul_inv, ← mulVec_mulVec, ← vecMul_transpose, vecMul_eq_sum, map_sum, Matrix.mul_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have := congrArg (· * aux_sym_7793 (Fin N) P⁻¹.1) (aux_sym_9490 (e.1, i))
    simp only [Matrix.mul_assoc, aux_sym_7635, mul_one, Matrix.zero_mul] at this
    rw [map_smul, Matrix.mul_smul, Matrix.mul_assoc, this, smul_zero]
  obtain ⟨v, aux_sym_6589⟩ := h_step_39768 (w ᵥ* aux_sym_7793 (Fin N) (P.1.map (Int.castRingHom ℂ))) fun e => by
    rw [Matrix.map_mul, Matrix.map_mul, aux_lem_14912, vecMul_vecMul, ← mul_assoc, aux_eq_lem_9693, one_mul, ← vecMul_vecMul, k (e.1, _), zero_vecMul]
  exact ⟨v, by rw [Matrix.map_mul, aux_lem_14912, ← vecMul_vecMul, ← aux_sym_6589, vecMul_vecMul, aux_eq_lem_9693, vecMul_one]⟩
theorem matrix_det_ne_zero_lem_19 (nu : AuxNs3008) (n ν c : ℕ) : aux_sym_4729.aux_sym_10314.aux_sym_2678 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 n).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 ν).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 c))) (aux_sym_4729.aux_sym_10314.aux_sym_326 9) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun (a : ℕ) => aux_sym_4729.aux_sym_10314.aux_sym_2678 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 n).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 ν).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 c))) (aux_sym_4729.aux_sym_10314.aux_sym_326 9) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun (e : ℕ) => ∀ (D : AuxStruct54) (T : ℝ) x P (N d : ℕ) (W : Matrix (Fin d) (Fin N → Fin D.n) ℝ),
    D.n ≤ n → N ≤ n → Fintype.card (Fin N → Fin D.n) ≤ ν → d ≤ ν → d ≠ 0 → aux_sym_7659 D x P T → aux_sym_8252 (W * aux_sym_7793 (Fin N) (aux_sym_7426 ℝ P)) (T ^ c) →
    ∀ (Z : Matrix (Fin d) (Fin N → Fin D.n) ℤ) (F p k : aux_sym_5046 D.n ℝ) (L : Matrix (Fin N → Fin D.n) (Fin N → Fin D.n) ℝ) (R : aux_sym_5046 d ℂ) (ℓ σ j G : ℝ), ∀ y ∈ D.X,
      (∀ j, 𝐐[D, y] (F *ᵥ Pi.single j 1) (F *ᵥ Pi.single j 1) = 1) → aux_sym_8252 L ℓ → 0 ≤ ℓ → 0 < G → 0 < σ → aux_sym_4497 D p → aux_sym_4497 D k → k *ᵥ y = x →
      R.det ^ 2 = 1 → Function.Injective (Z.map (Int.castRingHom ℂ)).vecMul →
      Z.map (Int.castRingHom ℝ) = σ • (W * aux_sym_7793 (Fin N) p * aux_sym_7793 (Fin N) F * L) →
      Z.map (Int.castRingHom ℂ) = (σ : ℂ) • (R * Matrix.map (W * aux_sym_7793 (Fin N) k * aux_sym_7793 (Fin N) F * L) ofRealHom) →
      j ^ 2 * aux_sym_10278.aux_sym_7793 D (p *ᵥ y) x = σ ^ 2 * G →
        T ≤ T ^ a * ℓ ^ 2 / G * j ^ 2 ∧ aux_sym_8252 (Z.map (Int.castRingHom ℝ)) ((T ^ a * ℓ ^ 2 / G * j ^ 2) ^ (e + 1)) := by
  obtain ⟨c₀, c0, nu⟩ := nu n
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℕ, b = fun i => ν + (ν + c + i * n) := ⟨_, rfl⟩
  have h_step_33965 : ∀ i, aux_sym_4729.aux_sym_10314.aux_sym_6738 (aux_sym_4729.aux_sym_10314.aux_sym_10453 (ν + (ν + c + i * n))) (aux_sym_4729.aux_sym_10314.aux_sym_10453 (b i)) 0 := fun i => aux_sym_4729.aux_sym_10314.aux_sym_6738.eq (congrFun hb i)
  refine ⟨ν + b (aux_sym_2758 n) + b (aux_sym_2758 n) + ν.factorial + 1, b ((c₀ + 1 + 1) * c₀ + aux_sym_2758 n),
    fun D T x P N d W l l1 aux_sym_1247 aux_sym_2187 d0 s w Z F p k L R ℓ σ j G y m hF hL aux_sym_7933 aux_sym_4746 h_step_6593 aux_sym_5381 rk aux_sym_6527 hR aux_sym_2279 e1 e2 aux_sym_7858 => ?_⟩
  have t := s.2.1
  have aux_sym_4440 : ∀ g (u : ℝ) i, aux_sym_4497 D g → T ≤ u → (∀ j, 𝐐[D, g *ᵥ y] (aux_sym_9322 P j) (aux_sym_9322 P j) ≤ u ^ i) →
      aux_sym_8252 (W * aux_sym_7793 (Fin N) g * aux_sym_7793 (Fin N) F * L) (u ^ b i * ℓ) := fun g u i r v q => by
    have aux_sym_8753 := t.trans v
    have := aux_sym_1517 aux_sym_8753 aux_sym_1247 (fun a b => (w a b).trans (pow_le_pow_left₀ (by linarith) v c)) (of_matrix_lem_39 aux_sym_8753 l1 (A := aux_sym_7426 ℝ P⁻¹ * (g * F))
      fun a b => aux_sym_1303 aux_sym_8753 (by
        rw [aux_sym_6188, ← mulVec_mulVec]
        exact (aux_sym_1184 (r.2 y m) _ a).trans (by rw [aux_eq_lem_3448 r.1, hF, one_mul]; exact q a)) le_rfl) (by positivity)
    rw [← pow_add, Matrix.mul_assoc, ← eq_of_matrix_lem_526, ← mul_assoc, (aux_eq_lem_10532 P).1, one_mul, eq_of_matrix_lem_526, ← Matrix.mul_assoc] at this
    exact hb ▸ aux_sym_1517 aux_sym_8753 aux_sym_1247 this hL aux_sym_7933
  have aux_sym_5336 := card_le_of_matrix_det_lem_4 d0 Z aux_sym_2279 hR (aux_sym_4440 k T _ rk le_rfl (aux_sym_6527 ▸ (s.aux_decl_343 l).2)) e2
  have aux_sym_5555 := mul_le_mul_of_nonneg_left (aux_lem_2302 t (aux_lem_2302 t (aux_lem_2302 t (aux_le_lem_5953 aux_sym_1247 t) (le_refl (T ^ b (aux_sym_2758 n))) (by positivity))
    (le_refl (T ^ b (aux_sym_2758 n))) (by positivity)) (aux_le_lem_5953 (Nat.factorial_le aux_sym_2187) t) (by positivity)) (sq_nonneg (σ * ℓ))
  replace aux_sym_5555 := (aux_sym_5336.trans_eq (by ring)).trans aux_sym_5555
  obtain ⟨aux_sym_6612, r1, -, r2, -⟩ := nu D l _ (aux_sym_5381.2 y m) x s.1
  have q0 : 0 ≤ aux_decl_452 D x (p *ᵥ y) := (aux_eq_lem_9594 _ _).ge.trans' ((aux_sym_1771 s.1).aux_sym_4426 _)
  have a1 : 1 ≤ T ^ (ν + b (aux_sym_2758 n) + b (aux_sym_2758 n) + ν.factorial) := one_le_pow₀ (by linarith)
  rw [pow_succ T]
  generalize T ^ (ν + b (aux_sym_2758 n) + b (aux_sym_2758 n) + ν.factorial) = A, aux_sym_10278.aux_sym_7793 D (p *ᵥ y) x = ρ, aux_decl_452 D x (p *ᵥ y) = δ at *
  obtain ⟨u, hu⟩ : ∃ u, u = A * T * ℓ ^ 2 / G * j ^ 2 := ⟨_, rfl⟩
  try have h_step_33965 := aux_sym_4729.aux_sym_10314.aux_sym_6738.eq hu
  have aux_sym_3657 : u * ρ = T * ((σ * ℓ) ^ 2 * A) := by rw [hu, mul_assoc, aux_sym_7858]; field_simp
  have aux_sym_9236 : u * ρ ≤ u := mul_le_of_le_one_right (by rw [hu]; positivity) ((le_mul_of_one_le_right aux_sym_6612.le
    (le_add_of_nonneg_right (by positivity))).trans r1)
  have aux_sym_4183 : T ≤ u * ρ := aux_sym_3657 ▸ le_mul_of_one_le_right (by linarith) aux_sym_5555
  have v := aux_sym_4183.trans aux_sym_9236
  have aux_sym_8753 := t.trans v
  have aux_sym_7150 : (σ * ℓ) ^ 2 ≤ u ^ 1 := by nlinarith [le_mul_of_one_le_right (sq_nonneg (σ * ℓ)) a1]
  have aux_sym_9378 : δ / c₀ ≤ u ^ 1 := le_of_mul_le_mul_left (by linarith) aux_sym_6612
  rw [div_le_iff₀' (Nat.cast_pos.2 c0)] at aux_sym_9378
  have aux_sym_7587 := aux_lem_18243 aux_sym_8753 (one_le_pow₀ (by linarith)) ((le_abs_self _).trans (aux_sym_1303 aux_sym_8753 ((Real.sq_sqrt q0).trans_le (aux_sym_9378.trans
    (aux_lem_2302 aux_sym_8753 (aux_le_lem_5953 le_rfl aux_sym_8753) le_rfl (by positivity)))) le_rfl))
  rw [← hu, e1]
  refine ⟨v, fun a i => ?_⟩
  rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos h_step_6593]
  refine (mul_le_mul_of_nonneg_left (aux_sym_4440 p u _ aux_sym_5381 v (fun j => (aux_eq_lem_9594 _ _).ge.trans ((r2 _).trans (aux_lem_2302 aux_sym_8753 ((pow_le_pow_left₀
    (by positivity) aux_sym_7587 _).trans_eq (pow_mul _ _ _).symm) ((aux_eq_lem_9594 _ _).trans_le (((s.aux_decl_343 l).2 j).trans (pow_le_pow_left₀ (by linarith) v _)))
      ((aux_eq_lem_9594 _ _).ge.trans' ((aux_sym_1771 s.1).aux_sym_4426 _))))) a i) h_step_6593.le).trans ((mul_left_comm _ _ _).trans_le ?_)
  exact aux_lem_2302 aux_sym_8753 le_rfl ((le_abs_self _).trans (aux_sym_1303 aux_sym_8753 aux_sym_7150 le_rfl)) (by positivity)
end aux_sym_6671.aux_sym_10665.G.I
