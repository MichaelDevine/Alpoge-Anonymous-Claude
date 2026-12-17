import Proofs.Matrix.MatrixLinearMapExpEq

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.U
open Matrix aux_sym_6671.L
open W (aux_sym_1372 aux_sym_816 matrixDef_334 AuxNs5263 aux_sym_4831 aux_sym_995 aux_sym_5458 auxDef_194)
open N.A (aux_sym_6353 AuxStruct67 aux_sym_6424 Dual aux_sym_1473 aux_sym_1601 aux_sym_8744 aux_iff_lem_1007 le_of_submodule_lem_3 aux_lem_4307 aux_mem_lem_2727 aux_eq_lem_14344)
open N.aux_sym_10325 (aux_sym_4428 aux_decl_176 aux_sym_8863 aux_sym_3334 aux_sym_1750 aux_decl_511)
open scoped N.aux_sym_10325
open NormedSpace (exp)
variable {n : ℕ} {D : AuxStruct54} {x x' y u v : aux_sym_3583 D.n ℝ} {P P' γ : aux_sym_5527 D.n} {T : ℝ}

theorem aux_sym_3679 (hy : y ∈ D.X) (hu : u ∈ aux_sym_8060 D.L) (d : 𝐐[D, y] (u - y) (u - y) < 2 / 3) : u ∈ D.X := by
  have p := aux_sym_10142 hy
  have C := aux_sym_1771 hy
  obtain ⟨Y, a, z, b, t, e⟩ := aux_sym_1814 p hu
  suffices k : z = y by
    rw [e, k]
    exact exp_mem_lem_9 Y hy
  obtain ⟨-, e1, e2, -⟩ := a.ex p
  have aux_sym_3795 : aux_sym_2332 D.L y *ᵥ z = z := t ▸ aux_eq_lem_13542
  have aux_sym_8463 : exp (-ad D.L ℝ Y) *ᵥ z = aux_decl_176 D y u := by
    show _ = aux_sym_2332 D.L y *ᵥ u
    rw [e, ← aux_sym_3795, mulVec_mulVec z (exp (ad D.L ℝ Y)), e1, ← mulVec_mulVec, aux_decl_268 p, aux_sym_3795]
  have bu : exp (-ad D.L ℝ Y) *ᵥ u = z := by rw [e, mulVec_mulVec, mul_eq_one_comm.1 (exp_eq_lem_88 _), one_mulVec]
  have aux_sym_6886 := e2.posSemidef.dotProduct_mulVec_nonneg (u - z)
  rw [← mulVec_mulVec, mulVec_sub, bu, aux_sym_8463] at aux_sym_6886
  replace aux_sym_6886 := aux_sym_6886.trans_eq (aux_sym_1750 y (u - z) (z - aux_decl_176 D y u)).symm
  replace aux_sym_3795 : aux_decl_176 D y z = z := aux_sym_3795
  have aux_sym_5336 : 𝐐[D, y] u (aux_decl_176 D y u) = 𝐐[D, y] z z := by
    rw [AuxStruct67.aux_sym_1750, AuxStruct67.aux_sym_1750, C.sq, aux_sym_3795, e]
    exact congrArg _ ((aux_lem_18148 D).iso Y z z)
  have aux_sym_5555 := C.aux_eq_lem_4092 z u
  have aux_sym_3657 := C.aux_lem_975 (u - y) (aux_decl_176 D y (u - y))
  have aux_sym_9236 := C.aux_lem_975 (u - z) (u - y)
  rw [aux_sym_3795] at aux_sym_5555
  rw [C.aux_eq_lem_4092, map_sub (aux_decl_176 D y), show aux_decl_176 D y y = y from aux_eq_lem_13542, sub_sub_sub_cancel_right] at aux_sym_3657
  rw [sub_sub_sub_cancel_left] at aux_sym_9236
  generalize 𝐐[D, y] (u - y) (u - y) = δ at d aux_sym_3657 aux_sym_9236
  have aux_sym_4183 : 𝐐[D, y] (y - z) (y - z) < 4 := by
    generalize 𝐐[D, y] (y - z) (y - z) = ε at aux_sym_9236 ⊢
    simp only [map_sub, LinearMap.sub_apply, C.aux_eq_lem_4092, C.aux_eq_lem_11920 (aux_decl_176 D y u) u, C.aux_eq_lem_11920 u z] at aux_sym_6886 aux_sym_3657 aux_sym_9236
    linarith
  refine aux_sym_1626 p b t fun k => ?_
  obtain ⟨v, v0, k⟩ := exists_mulVec_eq_zero_iff.2 k
  rw [← aux_sym_6328, add_mulVec, ofNat_mulVec, pow_two, ← mulVec_mulVec, add_comm, add_eq_zero_iff_eq_neg, ← neg_smul] at k
  have aux_sym_7150 := C.aux_decl_381 (y - z) ⁅y - z, v⁆
  rw [show ⁅y - z, ⁅y - z, v⁆⁆ = _ from k, aux_eq_lem_14344] at aux_sym_7150
  have aux_sym_9378 := mul_le_mul_of_nonneg_left (C.aux_decl_381 (y - z) v) (C.aux_sym_4426 (y - z))
  nlinarith [mul_lt_mul_of_pos_right (mul_self_lt_mul_self (C.aux_sym_4426 _) aux_sym_4183) (C.aux_lt_lem_13 v0)]

theorem aux_lem_1673 {g : aux_sym_5046 D.n ℝ} (H : ∀ u v : aux_sym_3583 D.n ℝ, g *ᵥ ⁅u, v⁆ = ⁅g *ᵥ u, g *ᵥ v⁆) : aux_sym_10576 D.L g := fun u =>
  mulVec_injective (funext fun v => (mulVec_mulVec v _ _).symm.trans ((H u v).trans (mulVec_mulVec v _ _)))

theorem aux_lem_24660 (H : aux_sym_10576 D.L (aux_sym_7426 ℝ γ)) (m : x ∈ D.X) (m' : aux_sym_7426 ℝ γ *ᵥ x ∈ D.X) {M : ℕ} (c : aux_sym_2711 M γ.1 1) : γ ∈ D.aux_sym_5807 M :=
  Subgroup.subset_closure ⟨⟨fun a => mulVec_injective (funext fun b => aux_injective_lem_97 (by
      rw [← mulVec_mulVec, ← mulVec_mulVec, aux_eq_lem_7753, ← aux_eq_lem_2287, ← aux_eq_lem_2287, aux_eq_lem_7753, aux_eq_lem_7753]
      exact H.aux_sym_1028 _ _)),
    Set.Subset.antisymm (Set.image_subset_iff.2 fun _ k => R.aux_mem_lem_1171 H (aux_eq_lem_10532 γ).1 (aux_sym_10142 m) m' ((aux_eq_lem_12938 m).ge k)) fun v k =>
      ⟨_, (aux_eq_lem_12938 m).le (R.aux_mem_lem_1555 H (aux_eq_lem_10532 γ).1 (aux_sym_10142 m) m' k), by rw [aux_sym_47, mulVec_mulVec, (aux_eq_lem_10532 γ).1, one_mulVec]⟩⟩, c⟩

theorem aux_eq_lem_5197 (i : Fin D.n) : aux_sym_7426 ℝ (P' * P⁻¹) *ᵥ aux_sym_490 P i = aux_sym_490 P' i := by rw [← aux_lem_13602, inv_mul_cancel_right]
theorem aux_eq_lem_15972 (v : aux_sym_3583 D.n ℝ) (i : Fin D.n) : (aux_sym_490 P').repr (aux_sym_7426 ℝ (P' * P⁻¹) *ᵥ v) i = (aux_sym_490 P).repr v i := by
  rw [aux_eq_lem_498, aux_eq_lem_498, mulVec_mulVec, ← aux_eq_lem_4990, inv_mul_cancel_left]

theorem aux_decl_719 (m : x ∈ D.X) (m' : x' ∈ D.X) (h1 : ∀ i j k, (aux_sym_490 P').repr ⁅aux_sym_490 P' i, aux_sym_490 P' j⁆ k = (aux_sym_490 P).repr ⁅aux_sym_490 P i, aux_sym_490 P j⁆ k)
    (h2 : ∀ i j, P'.1 i j % 3 = P.1 i j % 3)
    (h3 : 𝐐[D, x'] (aux_sym_7426 ℝ (P' * P⁻¹) *ᵥ x - x') (aux_sym_7426 ℝ (P' * P⁻¹) *ᵥ x - x') < 2 / 3) : P' * P⁻¹ ∈ D.aux_sym_5807 3 := by
  have k : ∀ i j, aux_sym_7426 ℝ (P' * P⁻¹) *ᵥ ⁅aux_sym_490 P i, aux_sym_490 P j⁆ = ⁅aux_sym_490 P' i, aux_sym_490 P' j⁆ := fun i j =>
    (aux_sym_490 P').ext_elem fun k => (aux_eq_lem_15972 _ k).trans (h1 i j k).symm
  have H : aux_sym_10576 D.L (aux_sym_7426 ℝ (P' * P⁻¹)) := aux_lem_1673 fun u v => by
    rw [← (aux_sym_490 P).sum_repr u, ← (aux_sym_490 P).sum_repr v]
    simp only [sum_lie, lie_sum, smul_lie, lie_smul, mulVec_sum, mulVec_smul, k, aux_eq_lem_5197]
  refine aux_lem_24660 H m (aux_sym_3679 m' (H.aux_sym_8060 (aux_eq_lem_10532 _).1 (aux_sym_10142 m)) h3) fun p q => ?_
  rw [Units.val_mul, ← P.mul_inv, ← sub_mul, mul_apply]
  exact Finset.dvd_sum fun k _ => Dvd.dvd.mul_right (Int.ModEq.dvd (h2 p k).symm) _

theorem aux_lem_184 {A ι : Type} [Fintype ι] (f : A → ι → ℝ) {N : ι → ℝ} (aux_sym_3759 : ∀ i, 0 ≤ N i) (h : ∀ a i, |f a i| ≤ N i) :
    ∃ s : Finset A, (s.card : ℝ) ≤ ∏ i, (2 * N i + 3) ∧ ∀ a, ∃ a' ∈ s, ∀ i, |f a' i - f a i| < 1 := by
  classical
  rcases isEmpty_or_nonempty A with _ | _
  · exact ⟨∅, Nat.cast_zero.trans_le (Finset.prod_nonneg fun i _ => by linarith [aux_sym_3759 i]), fun a => isEmptyElim a⟩
  refine ⟨(Fintype.piFinset fun i => Finset.Icc (-(⌈N i⌉₊ : ℤ)) ⌈N i⌉₊).image (Function.invFun fun a i => ⌊f a i⌋),
    (Nat.cast_le.2 Finset.card_image_le).trans ?_, fun a => ⟨_, Finset.mem_image_of_mem _ (Fintype.mem_piFinset.2 fun i => ?_),
      fun i => Int.abs_sub_lt_one_of_floor_eq_floor (congrFun (Function.invFun_eq (f := fun a i => ⌊f a i⌋) ⟨a, rfl⟩) i)⟩⟩
  · rw [Fintype.card_piFinset, Nat.cast_prod]
    gcongr with i
    rw [Int.card_Icc, show ((⌈N i⌉₊ : ℤ) + 1 - -⌈N i⌉₊).toNat = 2 * ⌈N i⌉₊ + 1 by omega]
    push_cast
    linarith [Nat.ceil_lt_add_one (aux_sym_3759 i)]
  · have := abs_le.1 ((h a i).trans (Nat.le_ceil _))
    exact Finset.mem_Icc.2 ⟨Int.le_floor.2 (by exact_mod_cast this.1), by exact_mod_cast (Int.floor_le _).trans this.2⟩

theorem aux_eq_lem_14693 {a b : ℝ} (p : ∃ m : ℤ, a = m) (q : ∃ m : ℤ, b = m) (h : |a - b| < 1) : a = b := by
  obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro p q
  have : |a - b| < 1 := by exact_mod_cast h
  rw [sub_eq_zero.1 (Int.abs_lt_one_iff.1 this)]
theorem aux_sym_1303 (t : 2 ≤ T) {r : ℝ} {i j : ℕ} (h : r ^ 2 ≤ T ^ i) (l : i ≤ j) : |r| ≤ T ^ j :=
  abs_le.2 (abs_le_of_sq_le_sq' (h.trans ((aux_sym_5684 t (by omega)).trans_eq (pow_mul T j 2))) (by positivity))
theorem aux_le_lem_10494 (t : 2 ≤ T) {r : ℝ} {i : ℕ} (z : 0 ≤ r) (h : r ≤ T ^ i) : r ^ 2 ≤ T ^ (i + i) := (pow_two r).trans_le (aux_lem_2302 t h h z)
theorem aux_le_lem_6680 (t : 2 ≤ T) (i : ℕ) {k l : ℕ} (h : k ≤ l) : (2 * T ^ i + 3) ^ k ≤ T ^ ((i + 3) * l) := by
  have a : 1 ≤ T ^ i := one_le_pow₀ (by linarith)
  have b : 2 ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ zero_le_two t 3
  refine (pow_le_pow_left₀ (by positivity) (show _ ≤ T ^ (i + 3) by rw [pow_add]; nlinarith) k).trans ?_
  rw [← pow_mul]
  exact aux_sym_5684 t (Nat.mul_le_mul_left _ h)

theorem aux_lem_26977 (m : x ∈ D.X) {A : ℝ} (aux_sym_2105 : 0 ≤ A) {R : Fin D.n → ℝ} (h : ∀ i, |R i * (aux_sym_490 P).repr u i - R i * (aux_sym_490 P).repr v i| < 1)
    (k : ∀ i, D.n ^ 2 * 𝐐[D, x] (aux_sym_490 P i) (aux_sym_490 P i) ≤ A * R i ^ 2) : 𝐐[D, x] (u - v) (u - v) ≤ A ∧ 𝐐[D, x] (v - u) (v - u) ≤ A := by
  refine (and_iff_left_of_imp fun a => ?_).2 ((aux_sym_2672 m (P := P) (A := A / D.n ^ 2) fun i => ?_).trans ?_)
  · rwa [← neg_sub, ← neg_one_smul ℝ, aux_eq_lem_14344, neg_one_sq, one_mul]
  · have := (sq_lt_one_iff_abs_lt_one _).2 (h i)
    rw [le_div_iff₀ (pow_pos (Nat.cast_pos.2 i.pos) 2), map_sub, Finsupp.sub_apply]
    nlinarith [mul_le_mul_of_nonneg_left (k i) (sq_nonneg ((aux_sym_490 P).repr u i - (aux_sym_490 P).repr v i)),
      mul_le_mul_of_nonneg_left this.le aux_sym_2105]
  · by_cases z : (D.n : ℝ) ^ 2 = 0
    · rwa [z, zero_mul]
    · exact (mul_div_cancel₀ _ z).le

theorem aux_sym_7659.aux_sym_1184 (s : aux_sym_7659 D x P T) (l : D.n ≤ n) {j : ℕ} (h : 𝐐[D, x] v v ≤ T ^ j) (i : Fin D.n) :
    (aux_sym_490 P).repr v i ^ 2 ≤ T ^ (j + aux_sym_2758 n) := (U.aux_sym_1184 s.1 v i).trans (aux_lem_2302 s.2.1 h ((s.aux_decl_343 l).2 i) ((aux_sym_1771 s.1).aux_sym_4426 _))
theorem aux_sym_7659.aux_sym_62 (s : aux_sym_7659 D x P T) (i : Fin D.n) : 𝐐[D, x] (aux_sym_490 P i) (aux_sym_490 P i) ≤ T ^ 1 := (s.2.2 i).trans_eq (pow_one T).symm
theorem aux_sym_7659.aux_sym_283 (s : aux_sym_7659 D x P T) (l : D.n ≤ n) (j : ℕ) (i : Fin D.n) : (T ^ j * (aux_sym_490 P).repr x i) ^ 2 ≤ T ^ (j + j + (n + aux_sym_2758 n)) :=
  (mul_pow _ _ 2).trans_le (aux_lem_2302 s.2.1 (aux_le_lem_10494 s.2.1 (pow_nonneg (by linarith [s.2.1]) j) le_rfl)
    (s.aux_sym_1184 l ((aux_le_lem_5906 (aux_sym_10142 s.1)).trans (aux_le_lem_5953 l s.2.1)) i) (sq_nonneg _))
theorem aux_sym_5 (l : D.n ≤ n) (t : 2 ≤ T) {q : ℝ} (z : 0 ≤ q) (h : q ≤ T ^ 1) : D.n ^ 2 * q ≤ T ^ (n + n + 1) :=
  aux_lem_2302 t (aux_le_lem_10494 t (Nat.cast_nonneg _) (aux_le_lem_5953 l t)) h z

def e2 (n : ℕ) : ℕ := (aux_sym_2758 n + 3 * n + 2 + 3) * (3 * (n * (n * n)))
theorem aux_sym_205 (l : D.n ≤ n) (t : 2 ≤ T) {A ι : Type} [Fintype ι] (x : A → aux_sym_3583 D.n ℝ) (P : A → aux_sym_5527 D.n) (s : ∀ a, aux_sym_7659 D (x a) (P a) T)
    (f : A → ι → ℝ) {N : ι → ℝ} (aux_sym_3759 : ∀ i, 0 ≤ N i) (h : ∀ a i, |f a i| ≤ N i) : ∃ S : Finset A,
      (S.card : ℝ) ≤ T ^ e2 n * ∏ i, (2 * N i + 3) ∧ ∀ a, ∃ a' ∈ S, P a' * (P a)⁻¹ ∈ D.aux_sym_5807 3 ∧ ∀ i, |f a' i - f a i| < 1 := by
  refine (aux_lem_184 (ι := (Fin 3 × Fin D.n × Fin D.n × Fin D.n) ⊕ ι) (fun a => Sum.elim (fun p =>
    ![(aux_sym_490 (P a)).repr ⁅aux_sym_490 (P a) p.2.1, aux_sym_490 (P a) p.2.2.1⁆ p.2.2.2, ((P a).1 p.2.1 p.2.2.1 % 3 : ℤ),
      T ^ (n + 1) * (aux_sym_490 (P a)).repr (x a) p.2.1] p.1) (f a)) (N := Sum.elim (fun _ => T ^ (aux_sym_2758 n + 3 * n + 2)) N)
    (Sum.forall.2 ⟨fun _ => pow_nonneg (by linarith) _, aux_sym_3759⟩) fun a => Sum.forall.2 ⟨fun ⟨c, i, j, k⟩ => ?_, h a⟩).imp fun S =>
      And.imp (le_trans' ?_) (forall_imp fun a => Exists.imp fun a' => And.imp_right fun k => ⟨?_, fun i => k (.inr i)⟩)
  · have C := aux_sym_1771 (s a).1
    fin_cases c
    · exact aux_sym_1303 t ((s a).aux_sym_1184 l ((C.aux_decl_381 _ _).trans (aux_lem_2302 t ((s a).aux_sym_62 i) ((s a).aux_sym_62 j) (C.aux_sym_4426 _))) k) (by omega)
    · have : |(P a).1 i j % 3| ≤ 2 := abs_le.2 (by omega)
      exact le_trans (b := 2) (show |(((P a).1 i j % 3 : ℤ) : ℝ)| ≤ 2 by exact_mod_cast this)
        (t.trans (le_self_pow₀ (by linarith) (by omega)))
    · exact aux_sym_1303 t ((s a).aux_sym_283 l _ i) (by omega)
  · rw [Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (aux_le_lem_6680 t _ (by gcongr)) (Finset.prod_nonneg fun i _ => by linarith [aux_sym_3759 i])
  · refine aux_decl_719 (s a).1 (s a').1 (fun i j r => aux_eq_lem_14693 (aux_eq_lem_3465 (aux_mem_lem_810 (aux_mem_lem_1109 i) (aux_mem_lem_1109 j)) r) (aux_eq_lem_3465 (aux_mem_lem_810 (aux_mem_lem_1109 i) (aux_mem_lem_1109 j)) r)
      (k (.inl (0, i, j, r)))) (fun i j => Int.cast_injective (aux_eq_lem_14693 ⟨_, rfl⟩ ⟨_, rfl⟩ (k (.inl (1, i, j, j)))))
      ((aux_lem_26977 (s a').1 (P := P a') (A := 1 / 2) (by norm_num) (R := fun _ => T ^ (n + 1)) (fun i => ?_) fun i => ?_).2.trans_lt
        (by norm_num))
    · rw [aux_eq_lem_15972]
      exact k (.inl (2, i, i, i))
    · have := aux_sym_5 l t ((aux_sym_1771 (s a').1).aux_sym_4426 _) ((s a').aux_sym_62 i)
      linarith [aux_lem_18243 t this this, show (T ^ (n + 1)) ^ 2 = T ^ (n + n + 1 + 1) by ring]

end aux_sym_6671.aux_sym_10278.U
