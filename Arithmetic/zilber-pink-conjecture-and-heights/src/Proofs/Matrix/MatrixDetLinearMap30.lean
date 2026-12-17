import Proofs.Matrix.MatrixSubmoduleLinearMap112
import Proofs.Polynomial.PolyMatrixSubmodule26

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
theorem aux_sym_1517 (t : 2 ≤ T) {p q r : Type} [Fintype q] {A : Matrix p q ℝ} {B : Matrix q r ℝ} {ν i : ℕ} {β : ℝ} (l : Fintype.card q ≤ ν)
    (a : aux_sym_8252 A (T ^ i)) (b : aux_sym_8252 B β) (z : 0 ≤ β) : aux_sym_8252 (A * B) (T ^ (ν + i) * β) := fun j k =>
  (a.mul b j k).trans (mul_le_mul_of_nonneg_right (aux_lem_2302 t (aux_le_lem_5953 l t) le_rfl (by positivity)) z)
theorem of_matrix_lem_39 (t : 2 ≤ T) {p q : Type} {A : Matrix p q ℝ} {N n i : ℕ} (l : N ≤ n) (a : aux_sym_8252 A (T ^ i)) :
    aux_sym_8252 (aux_sym_7793 (Fin N) A) (T ^ (i * n)) := fun j k => (a.aux_sym_7793 j k).trans (by
  rw [← pow_mul, Fintype.card_fin]
  exact aux_sym_5684 t (Nat.mul_le_mul_left _ l))
theorem aux_sym_6188 (A : aux_sym_5046 D.n ℝ) (i j : Fin D.n) : (aux_sym_7426 ℝ P⁻¹ * A) i j = (aux_sym_490 P).repr (A *ᵥ Pi.single j 1) i := by
  rw [aux_eq_lem_498, mulVec_mulVec, mulVec_single_one]
  rfl
theorem aux_sym_9137 (e : D.aux_sym_6532 x = F'ᵀ * F') (v : aux_sym_3583 D.n ℝ) : 𝐐[D, x] v v = (F' *ᵥ v) ⬝ᵥ F' *ᵥ v := by
  rw [N.aux_sym_10325.aux_sym_1750, e, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
theorem aux_sym_9669 (u : F * F' = 1) (e : D.aux_sym_6532 x = F'ᵀ * F') (j : Fin D.n) : 𝐐[D, x] (F *ᵥ Pi.single j 1) (F *ᵥ Pi.single j 1) = 1 := by
  rw [aux_sym_9137 e, mulVec_mulVec, mul_eq_one_comm.1 u, one_mulVec, single_dotProduct, one_mul, Pi.single_eq_same]
theorem aux_sym_7637 (s : aux_sym_7659 D x P T) (e : D.aux_sym_6532 x = F'ᵀ * F') : aux_sym_8252 (F' * aux_sym_7426 ℝ P) (T ^ 1) := fun i j => aux_sym_1303 s.2.1 (le_trans (by
  rw [aux_sym_9137 e, aux_lem_5812, mulVec_mulVec, mulVec_single_one, sq]
  exact Finset.single_le_sum (f := fun i => (F' * aux_sym_7426 ℝ P) i j * (F' * aux_sym_7426 ℝ P) i j) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i))
    (s.aux_sym_62 j)) le_rfl
theorem aux_eq_lem_9693 (R : Type) [CommRing R] (N : ℕ) (γ : aux_sym_5527 D.n) : aux_sym_7793 (Fin N) (γ.1.map (Int.castRingHom R)) *
    aux_sym_7793 (Fin N) (γ⁻¹.1.map (Int.castRingHom R)) = 1 := (eq_of_matrix_lem_526 _ _).symm.trans ((congrArg _ (aux_eq_lem_10532 γ).1).trans aux_eq_lem_9635)
theorem of_matrix_lem_155 {d N : ℕ} {W : Matrix (Fin d) (Fin N → Fin D.n) ℤ} (h : Function.Injective (W.map (Int.castRingHom ℂ)).vecMul)
    (γ : aux_sym_5527 D.n) : Function.Injective ((W * aux_sym_7793 (Fin N) γ.1).map (Int.castRingHom ℂ)).vecMul := fun u v e => h (by
  simpa only [Matrix.map_mul, aux_lem_14912, vecMul_vecMul, Matrix.mul_assoc, aux_eq_lem_9693, Matrix.mul_one] using
    congrArg (· ᵥ* aux_sym_7793 (Fin N) (γ⁻¹.1.map (Int.castRingHom ℂ))) e)
theorem aux_sym_7573 (D : AuxStruct54) : ∃ C : ℝ, 1 ≤ C ∧ ∀ u ∈ D.X, aux_sym_7659 D u 1 (C * (1 + ‖u‖) ^ 2) ∧ 1 + aux_decl_452 D D.y₀ u ≤ C * (1 + ‖u‖) ^ 2 := by
  have C := aux_sym_1771 (aux_sym_4150 (D := D))
  obtain ⟨A, aux_sym_2105, hA⟩ : ∃ A, 0 ≤ A ∧ ∀ i, 𝐐[D, D.y₀] (aux_sym_490 1 i) (aux_sym_490 1 i) ≤ A := ⟨_, Finset.sum_nonneg fun _ _ => C.aux_sym_4426 _, fun i =>
    Finset.single_le_sum (f := fun i => 𝐐[D, D.y₀] (aux_sym_490 1 i) (aux_sym_490 1 i)) (fun _ _ => C.aux_sym_4426 _) (Finset.mem_univ i)⟩
  obtain ⟨α, a1, a2, a3, aux_sym_6438⟩ : ∃ α : ℝ, 1 ≤ α ∧ A ≤ α ∧ D.n ≤ α ∧ D.n ^ 2 * A ≤ α :=
    ⟨max (max 1 A) (max D.n (D.n ^ 2 * A)), by simp, by simp, by simp, by simp⟩
  refine ⟨5 * α ^ 2, by nlinarith, fun u m => ?_⟩
  obtain ⟨s, hs⟩ : ∃ s, s = (1 + ‖u‖) ^ 2 := ⟨_, rfl⟩
  have s1 : 1 ≤ s := hs ▸ one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
  have k := aux_sym_2672 (P := 1) (v := u) (A := s * A) aux_sym_4150 fun i => mul_le_mul (by
    rw [aux_eq_lem_498, inv_one, show aux_sym_7426 ℝ (1 : aux_sym_5527 D.n) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec, hs, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm u i).trans (le_add_of_nonneg_left zero_le_one)) 2) (hA i) (C.aux_sym_4426 _)
      (by linarith)
  replace k := k.trans ((mul_left_comm _ _ _).trans_le (mul_le_mul_of_nonneg_left aux_sym_6438 (by linarith)))
  have aux_sym_5336 : α ≤ s * α := le_mul_of_one_le_left (by linarith) s1
  have aux_sym_5555 : s * α ≤ s * α * α := le_mul_of_one_le_right (by linarith) a1
  rw [← hs, aux_decl_452, aux_eq_lem_9594]
  exact ⟨⟨m, by linarith, fun i => (aux_sym_158 C u _).trans ((mul_le_mul (show _ ≤ 1 + 2 * (s * α) by linarith) ((hA i).trans a2)
    (C.aux_sym_4426 _) (by linarith)).trans (by linarith))⟩, by linarith [C.aux_lem_975 u D.y₀, aux_le_lem_5906 D.mem]⟩

theorem matrix_complex_eq_zero_lem_13 (z : auxDef_961) (n ν j : ℕ) : ∃ c : ℕ, ∀ (D : AuxStruct54) (T N m : ℕ) x P (u : Fin m → aux_sym_3583 D.n ℤ), D.n ≤ n → N ≤ n →
    Fintype.card (Fin N → Fin D.n) ≤ ν → aux_sym_7659 D x P T → (∀ i, aux_sym_8639 D x (aux_sym_3459 (u i)) ≤ T ^ j) →
    ∃ (d : ℕ) (W : Matrix (Fin d) (Fin N → Fin D.n) ℤ), d ≤ ν ∧ aux_sym_8252 (W.map (Int.castRingHom ℝ) * aux_sym_7793 (Fin N) (aux_sym_7426 ℝ P)) (T ^ c) ∧
      (∀ e : Fin m × aux_sym_3583 D.n ℤ, W * aux_sym_3475 D.L (Fin N) ℤ (u e.1) e.2 = 0) ∧ Function.Injective (W.map (Int.castRingHom ℂ)).vecMul ∧
      ∀ w, (∀ e : Fin m × aux_sym_3583 D.n ℤ, w ᵥ* (aux_sym_3475 D.L (Fin N) ℤ (u e.1) e.2).map (Int.castRingHom ℂ) = 0) →
        ∃ t, w = t ᵥ* W.map (Int.castRingHom ℂ) := by
  obtain ⟨c, z⟩ := aux_sym_9183 z ν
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

theorem aux_sym_216 (nu : AuxNs1720) (n ν c : ℕ) : ∃ a e : ℕ, ∀ (D : AuxStruct54) (T : ℝ) x P (N d : ℕ) (W : Matrix (Fin d) (Fin N → Fin D.n) ℝ),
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

theorem aux_sym_5695 (cn : auxDef_10560) (aux_sym_10448 : complexDef_162) (M : ℕ) {g : aux_sym_5046 D.n ℂ} {C : ℝ} {c k : ℕ} (h : AuxNs5826 g C c) (hk : 2 * c + 2 ≤ k) :
    ∃ (ι : Type) (γ : ι → aux_sym_5527 D.n) (i₁ : ι), (∀ i, γ i ∈ D.aux_sym_5807 M) ∧ (∀ i j, D.aux_sym_9256 (g * aux_sym_364 D (γ i)) = D.aux_sym_9256 (g * aux_sym_364 D (γ j)) → i = j) ∧
      D.AuxStruct153 M k (fun y => ∑' i, 1 / D.aux_sym_9256 (g * aux_sym_364 D (γ i)) y ^ k) ∧ ∀ y ∈ D.X, D.aux_sym_9256 (g * aux_sym_364 D (γ i₁)) y = D.aux_sym_9256 g y ∧
        Summable fun i => ‖1 / D.aux_sym_9256 (g * aux_sym_364 D (γ i)) y ^ k‖ := by
  choose γ hγ eγ using fun φ : aux_sym_6119 M g => φ.2
  have ia := fun δ (h : δ ∈ D.aux_sym_5807 M) => (((aux_lem_8125 D M).1 δ).1 h).1
  have ev : ∀ i y (hy : y ∈ D.X), D.aux_sym_9256 (g * aux_sym_364 D (γ i)) y = i.1 ⟨y, hy⟩ := fun i y hy => (congrFun (eγ i) ⟨y, hy⟩).symm
  have co := fun δ h y hy => (cn D).1 _ (aux_eq_lem_10405 (ia δ h)).1 y hy _ ((aux_eq_lem_10405 (ia δ h)).2.2 y hy)
  have am := fun δ h y hy => ((aux_eq_lem_10405 (ia δ h)).2.2 y hy).1
  obtain ⟨s1, s2⟩ := aux_sym_10448 D _ (fun i => g * aux_sym_364 D (γ i)) (fun _ _ => 1) (max C 1) c
    (fun _ => ⟨fun _ => 1, differentiableOn_const _, fun _ _ => rfl⟩) (fun y hy => ⟨fun i =>
      ⟨((h y hy).1 _ (ia _ (hγ i))).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (by positivity)) (norm_nonneg _)), norm_one.le.trans (one_le_mul_of_one_le_of_one_le (le_max_right _ _)
          (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (norm_nonneg _))
            (le_add_of_nonneg_right (norm_nonneg _)))))⟩, fun T hT s hs => by
      have := (h y hy).2 T hT (s.map (Function.Embedding.subtype _)) fun φ hφ => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hφ
        exact ⟨_, ia _ (hγ i), eγ i, hs i hi⟩
      rw [Finset.card_map] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩) k hk
  refine ⟨_, γ, ⟨_, 1, one_mem _, rfl⟩, hγ, fun i j e => Subtype.ext (funext fun x => by rw [← ev _ x.1 x.2, ← ev _ x.1 x.2, e]),
    ⟨s1, fun δ hδ y hy => ?_⟩, fun y hy => ⟨(ev _ y hy).trans (congrArg (D.aux_sym_9256 · y) (by rw [aux_sym_5278, mul_one])),
      (s2 {y} (Set.singleton_subset_iff.2 hy) isCompact_singleton 1 one_pos).elim fun _ h => (h y rfl).1⟩⟩
  obtain ⟨r, aux_sym_9299⟩ : ∃ r : ∀ δ ∈ D.aux_sym_5807 M, aux_sym_6119 M g → aux_sym_6119 M g, ∀ δ h i, ∀ x ∈ D.X,
      D.aux_sym_9256 (g * aux_sym_364 D (γ (r δ h i))) x = D.aux_sym_9256 (g * aux_sym_364 D (γ i * δ)) x :=
    ⟨fun δ h i => ⟨_, γ i * δ, mul_mem (hγ i) h, rfl⟩, fun δ h i x hx => ev _ x hx⟩
  have rr : ∀ δ δ' h h', δ * δ' = 1 → ∀ i, r δ' h' (r δ h i) = i := fun δ δ' h h' e i => Subtype.ext (funext fun x => by
    rw [← ev _ x.1 x.2, ← ev _ x.1 x.2, aux_sym_9299 _ _ _ _ x.2, aux_lem_1546, ← mul_assoc, (co δ' h' _ x.2).2.1, aux_sym_9299 _ _ _ _ (am δ' h' _ x.2),
      ← (co δ' h' _ x.2).2.1, mul_assoc, ← aux_lem_1546, mul_assoc, e, mul_one])
  show ∑' i, 1 / D.aux_sym_9256 (g * aux_sym_364 D (γ i)) (aux_sym_47 δ y) ^ k = D.aux_sym_9256 (aux_sym_364 D δ) y ^ k * ∑' i, 1 / D.aux_sym_9256 (g * aux_sym_364 D (γ i)) y ^ k
  rw [← (Equiv.mk (r δ hδ) (r δ⁻¹ (inv_mem hδ)) (rr _ _ _ _ (mul_inv_cancel _)) (rr _ _ _ _ (inv_mul_cancel _))).tsum_eq
    fun i => 1 / D.aux_sym_9256 (g * aux_sym_364 D (γ i)) y ^ k, ← tsum_mul_left]
  refine tsum_congr fun i => ?_
  rw [Equiv.coe_fn_mk, aux_sym_9299 _ _ _ _ hy, aux_lem_1546, ← mul_assoc, (co δ hδ y hy).2.1, mul_pow, one_div, one_div, mul_inv,
    mul_left_comm, mul_inv_cancel₀ (pow_ne_zero _ (co δ hδ y hy).1), mul_one]

end aux_sym_6671.aux_sym_10665.G.I
