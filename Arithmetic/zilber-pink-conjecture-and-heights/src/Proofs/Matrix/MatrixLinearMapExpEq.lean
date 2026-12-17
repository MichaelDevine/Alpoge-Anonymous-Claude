import Proofs.Matrix.MatrixDetSubmoduleEq36

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.U
open Matrix aux_sym_6671.L
open W (aux_sym_1372 aux_sym_816 matrixDef_334 AuxNs5263 aux_sym_4831 aux_sym_995 aux_sym_5458 auxDef_194)
open N.A (aux_sym_6353 AuxStruct67 aux_sym_6424 Dual aux_sym_1473 aux_sym_1601 aux_sym_8744 aux_iff_lem_1007 le_of_submodule_lem_3 aux_lem_4307 aux_mem_lem_2727 aux_eq_lem_14344)
open N.aux_sym_10325 (aux_sym_4428 aux_decl_176 aux_sym_8863 aux_sym_3334 aux_sym_1750 aux_decl_511)
open scoped N.aux_sym_10325
variable {D : AuxStruct54} {T C : ℕ} {x y h : aux_sym_3583 D.n ℝ} {t : aux_sym_5046 D.n ℚ}

theorem aux_eq_lem_15580 (c : 3 ≤ C) (s : aux_sym_4990 D T C y x h) (a : N.AuxNs120 D (aux_sym_1372 t)) (d : matrixDef_334 T t) (e : aux_sym_1372 t *ᵥ y = y) : aux_sym_1372 t *ᵥ h = h := by
  obtain ⟨q, q0, aux_sym_1323, d⟩ := d
  obtain ⟨P, b, ψ, S, B, rfl⟩ := log_eq_lem_75 s
  have S' := aux_sym_192 S B.1 (lie_self h)
  refine S'.aux_sym_35 (t := (aux_sym_1372 t).mulVecLin) (aux_eq_lem_11121 a) (aux_eq_lem_10829 a) (fun v => (aux_eq_lem_13346 a _ v).symm.trans (congrArg (aux_decl_176 D · _) e))
    fun i j l => by_contra fun z => ?_
  have aux_sym_5336 := (aux_sym_10582 (aux_eq_lem_14256 (aux_mem_lem_1109 (P := P) j) (aux_mem_lem_1768 d (aux_mem_lem_1109 (P := P) i))) (by
    rw [map_smul]
    exact mul_ne_zero (Nat.cast_ne_zero.2 q0.ne') z)).trans (S'.C.aux_sym_5119 _ _)
  have aux_sym_5555 := aux_eq_lem_3448 a (aux_sym_8863 D h x) (aux_sym_490 P i) (aux_sym_490 P i)
  have aux_sym_3657 := fun i => (aux_sym_5037 S (some i) (aux_mem_lem_2727 i)).trans (mul_le_mul_of_nonneg_left (B.2.2 i) (sq_nonneg _))
  obtain ⟨k, e1, e2⟩ := S.aux_decl_120 (some i)
  have aux_sym_9236 := S.aux_sym_10411 (some j) k (by omega)
  have t2 := B.2.1
  have c' : (3 : ℝ) ≤ C := by exact_mod_cast c
  have q' : (q : ℝ) ≤ T := by exact_mod_cast aux_sym_1323
  have aux_sym_4183 : Real.exp (-ψ (b (some j))) * Real.exp (-ψ (b (some i))) * T ^ 3 ≤ 1 := by
    rw [← Real.exp_add, ← Real.exp_log (show (0 : ℝ) < T ^ 3 by positivity), ← Real.exp_add, Real.exp_le_one_iff, Real.log_pow]
    push_cast
    nlinarith [Real.log_natCast_nonneg T]
  rw [e] at aux_sym_5555
  rw [aux_eq_lem_14344, aux_sym_5555] at aux_sym_5336
  replace aux_sym_5336 := aux_sym_5336.trans (mul_le_mul (aux_sym_3657 j) (mul_le_mul (pow_le_pow_left₀ q.cast_nonneg q' 2) (aux_sym_3657 i) (S'.C.aux_sym_4426 _)
    (sq_nonneg _)) (mul_nonneg (sq_nonneg _) (S'.C.aux_sym_4426 _)) (by positivity))
  have aux_sym_7150 := ((mul_le_mul_of_nonneg_right aux_sym_5336 (sq_nonneg (T : ℝ))).trans_eq (by ring)).trans
    (pow_le_pow_left₀ (by positivity) aux_sym_4183 2)
  nlinarith

theorem aux_lem_19943 : auxDef_11918 := fun _ => ⟨3, by norm_num, fun _ _ _ _ _ _ _ _ c s a => aux_eq_lem_15580 c s a.1⟩

theorem aux_decl_16 (h x : aux_sym_3583 D.n ℝ) : aux_sym_8863 D (-h) (aux_sym_8863 D h x) = x := by simpa only [neg_neg] using (aux_lem_18148 D).inv (-h) x

theorem aux_eq_lem_1221 {g : aux_sym_5046 D.n ℝ} (a : N.AuxNs120 D g) (e : g *ᵥ h = h) (k : g *ᵥ y = y) : g *ᵥ aux_sym_8863 D h y = aux_sym_8863 D h y :=
  (aux_lem_18148 D).aux_sym_5353 h (LinearMap.eqLocus g.mulVecLin LinearMap.id)
    (fun v (m : g *ᵥ v = v) => show g *ᵥ ⁅h, v⁆ = ⁅h, v⁆ by rw [aux_eq_lem_10829 a, e, m]) y k

theorem aux_lem_14130 (s : aux_sym_4990 D T C y x h) {Z : ℕ} (k : AuxNs5263 D Z y) (v : aux_sym_3583 D.n ℝ) : 𝐐[D, x] v v ≤ (Z + 1) * T * 𝐐[D, y] v v := by
  obtain ⟨P, b, ψ, S, B, rfl⟩ := log_eq_lem_75 s
  have t2 := B.2.1
  have z : (0 : ℝ) ≤ Z := Z.cast_nonneg
  refine aux_sym_2263 S B.1 (fun i => ?_) v
  rcases i with _ | i
  · rw [S.z.1, S.z.2.1, Real.exp_zero]
    nlinarith
  have aux_sym_5336 := (aux_sym_2458 k (aux_mem_lem_1109 i) ((aux_sym_490 P).ne_zero i)).trans (mul_le_mul_of_nonneg_left
    ((aux_sym_5037 S (some i) (aux_mem_lem_2727 i)).trans (mul_le_mul_of_nonneg_left (B.2.2 i) (sq_nonneg _))) z)
  rw [Real.exp_neg, inv_pow, mul_left_comm, one_le_inv_mul₀ (by positivity)] at aux_sym_5336
  linarith

theorem aux_sym_4473 (u : finsetCardDef_81) : auxDef_5048 := fun n => by
  obtain ⟨c₀, u⟩ := u n
  obtain ⟨c, u⟩ := u 3 n
  refine ⟨1 + c + n + 1 + 1, fun D X l s d B t y a ⟨q, q0, aux_sym_1323, aux_sym_9054⟩ m => ?_⟩
  obtain ⟨𝒯, -, u⟩ := u D (X + B) l s (d.trans (by exact_mod_cast Nat.le_add_right X B)) l
  obtain ⟨T, -, t1, t2, x, h, S⟩ := u y m.1
  have r := (aux_lem_29334 a).1
  have e := aux_eq_lem_15580 le_rfl S r ⟨q, q0, by omega, aux_sym_9054⟩ m.2
  obtain ⟨P, b, ψ, -, K, aux_sym_5223⟩ := log_eq_lem_75 S
  refine ⟨x, ⟨K.1, ?_⟩, K.aux_sym_8070 (by exact_mod_cast t2.trans (Nat.pow_le_pow_right (by omega) (by omega))), fun Z k => ?_⟩
  · have := aux_eq_lem_1221 (h := -h) r (by rw [mulVec_neg, e]) m.2
    rwa [aux_sym_5223, aux_decl_16] at this
  have p : (0 : ℝ) ≤ X + B := by positivity
  have z : (0 : ℝ) ≤ Z := Z.cast_nonneg
  have Y : (2 : ℝ) ≤ X + B + Z + 2 := by linarith
  have aux_sym_9222 : (T : ℝ) ≤ (X + B + Z + 2) ^ c := by exact_mod_cast t2.trans (Nat.pow_le_pow_left (by omega) c)
  have aux_sym_5336 := (aux_lem_14130 S k y).trans (aux_lem_2302 Y (aux_lem_2302 Y (i := 1) (by rw [pow_one]; linarith) aux_sym_9222 T.cast_nonneg)
    ((aux_le_lem_5906 (aux_sym_10142 m.1)).trans (aux_le_lem_5953 l Y)) ((aux_sym_1771 m.1).aux_sym_4426 _))
  have aux_sym_5555 := aux_lem_18243 Y aux_sym_5336 (((aux_le_lem_5906 (aux_sym_10142 K.1)).trans (aux_le_lem_5953 l Y)).trans (aux_sym_5684 Y (by omega)))
  rw [aux_decl_452, aux_eq_lem_9594]
  linarith [aux_lem_18243 Y aux_sym_5555 aux_sym_5555, (aux_sym_1771 K.1).aux_lem_975 y x]

theorem aux_lem_12295 : auxDef_11784 := fun _ u _ => aux_sym_4473 u

end aux_sym_6671.aux_sym_10278.U
