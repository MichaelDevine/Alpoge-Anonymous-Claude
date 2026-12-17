import Proofs.MvPolynomial.MvpolyPolyMatrix144

namespace aux_sym_5167.V.aux_sym_7037.aux_sym_8606

variable {G G' : ℕ → ℕ}

theorem aux_le_lem_2123 (h : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans (h.2 b)

theorem aux_sym_117 (h : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G) (b : ℕ) : b < G b := by
  have := h.aux_le_lem_2123 b
  omega

theorem aux_le_lem_22 (h : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G) (b : ℕ) : b ≤ G b := (h.aux_sym_117 b).le

theorem aux_le_lem_9459 (h : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G) (i b : ℕ) : b + i ≤ G^[i] b := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have := h.aux_sym_117 (G^[i] b)
    omega

theorem aux_sym_582 (h : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G) (i b : ℕ) : b ≤ G^[i] b :=
  (Nat.le_add_right b i).trans (h.aux_le_lem_9459 i b)

theorem aux_sym_3857 (h : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact h.1.iterate i (hb.trans (h.aux_sym_582 k b'))

theorem up (h : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans (h.aux_sym_3857 hij le_rfl)

theorem aux_le_lem_7996 (h : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G) {i b x y : ℕ} (hx : x ≤ G^[i] b + 2)
    (hy : y ≤ G^[i] b + 2) : x ^ y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  calc x ^ y ≤ (G^[i] b + 2) ^ (G^[i] b + 2) :=
        (Nat.pow_le_pow_left hx y).trans (Nat.pow_le_pow_right (by omega) hy)
    _ ≤ G (G^[i] b) := h.2 _

theorem aux_sym_32 (h : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x ^ y ≤ G^[i + 1] b :=
  h.aux_le_lem_7996 (by omega) (by omega)

theorem aux_sym_1341 (h : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    2 ^ x ≤ G^[i + 1] b :=
  h.aux_le_lem_7996 (by omega) (by omega)

theorem aux_sym_351 (h : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x * y ≤ G^[i + 1] b :=
  calc x * y ≤ (G^[i] b + 2) ^ 2 := by nlinarith [Nat.mul_le_mul hx hy]
    _ ≤ G^[i + 1] b := h.aux_le_lem_7996        le_rfl (by omega)

theorem aux_sym_266 (h : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b :=
  calc x + y ≤ (G^[i] b + 2) ^ 2 := by nlinarith
    _ ≤ G^[i + 1] b := h.aux_le_lem_7996        le_rfl (by omega)

theorem aux_le_lem_55 (h : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    x.factorial ≤ G^[i + 1] b :=
  x.factorial_le_pow.trans (h.aux_sym_32 hx hx)

theorem aux_le_lem_6 (h : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G) {i b x : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact h.1 hx

theorem aux_le_lem_9759 (h : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G) (k : ℕ) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    G^[k] x ≤ G^[k + i] b := by
  rw [Function.iterate_add_apply]
  exact h.aux_sym_3857 le_rfl hx

theorem aux_le_lem_4309 (h : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G) (b : ℕ) : 1000 ≤ G^[2] b := by
  have h₁ : 4 ≤ G^[1] b := h.aux_le_lem_7996 (i := 0) (x := 2) (y := 2) (by omega) (by omega)
  exact le_trans (by norm_num) (h.aux_le_lem_7996 (x := 6) (y := 6) (by omega) (by omega))

theorem aux_le_lem_152 (h : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G) (b : ℕ) : 10 ^ 9 ≤ G^[3] b :=
  h.aux_sym_32 ((show 10 ≤ 1000 by norm_num).trans (h.aux_le_lem_4309 b))
    ((show 9 ≤ 1000 by norm_num).trans (h.aux_le_lem_4309 b))

theorem iterate (h : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G) {i : ℕ} (hi : 0 < i) : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G^[i] :=
  ⟨h.1.iterate i, fun b ↦ (h.2 b).trans (h.aux_sym_3857 (i := 1) hi le_rfl)⟩

theorem aux_le_lem_5661 (h : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G) {n b : ℕ} (hn : n ≤ G^[99] b) :
    G^[n] b ≤ aux_sym_5167.V.aux_sym_7037.aux_sym_1727 G b :=
  h.aux_sym_3857 hn le_rfl

theorem aux_sym_1554 (h : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G) {i : ℕ} (hi : i ≤ 99) (b : ℕ) :
    G^[99 ^ i] b ≤ aux_sym_5167.V.aux_sym_7037.aux_sym_1727 G b :=
  h.aux_le_lem_5661 <| h.up (h.aux_sym_32 ((show 99 ≤ 1000 by norm_num).trans (h.aux_le_lem_4309 b))
    ((hi.trans (by norm_num)).trans (h.aux_le_lem_4309 b))) (by norm_num)

theorem aux_sym_5424 (h : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G) (b : ℕ) : G b ≤ aux_sym_5167.V.aux_sym_7037.aux_sym_1727 G b :=
  h.aux_sym_1554 (i := 0) (by norm_num) b

protected theorem aux_sym_1727 (h : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G) : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 (aux_sym_5167.V.aux_sym_7037.aux_sym_1727 G) :=
  ⟨fun _ _ hb ↦ h.aux_sym_3857 (h.aux_sym_3857 le_rfl hb) hb, fun b ↦ (h.2 b).trans (h.aux_sym_5424 b)⟩

theorem aux_sym_9103 (h : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G) (i : ℕ) : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[i] G) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact ih.aux_sym_1727

theorem aux_sym_4452 (h : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G) (i j b : ℕ) :
    aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[i] G b ≤ aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[i + j] G b := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact ih.trans ((h.aux_sym_9103 _).aux_sym_5424 b)

theorem aux_le_lem_6515 (h : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G) (k : ℕ) {i b n : ℕ} {x : ℕ → ℕ} (h₀ : x 0 ≤ G^[i] b)
    (hx : ∀ j < n, x (j + 1) ≤ G^[k] (x j)) : x n ≤ G^[k * n + i] b := by
  induction n with
  | zero => simpa using h₀
  | succ n ih =>
    refine h.up ((hx n n.lt_add_one).trans
      (h.aux_le_lem_9759 k (ih fun j hj ↦ hx j (by omega)))) ?_
    rw [Nat.mul_succ]
    omega

theorem aux_sym_2861 (h : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G) {b n : ℕ} {x : ℕ → ℕ} (hn : n ≤ G^[97] b)
    (h₀ : x 0 ≤ G^[99] b) (hx : ∀ j < n, x (j + 1) ≤ G^[99] (x j)) :
    G^[99] (x n) ≤ aux_sym_5167.V.aux_sym_7037.aux_sym_1727 G b := by
  refine (h.aux_le_lem_9759 99 (h.aux_le_lem_6515 99 h₀ hx)).trans (h.aux_le_lem_5661 ?_)
  have h_step_18612 (j : ℕ) (hj : 2 ≤ j) : 99 ≤ G^[j] b :=
    h.up ((show 99 ≤ 1000 by norm_num).trans (h.aux_le_lem_4309 b)) hj
  have h₁ : n + 2 ≤ G^[98] b := h.aux_sym_266 hn ((by norm_num : 2 ≤ 99).trans (h_step_18612 97 (by norm_num)))
  have h₂ : 99 * (n + 2) ≤ G^[99] b := h.aux_sym_351 (h_step_18612 98 (by norm_num)) h₁
  omega

theorem aux_sym_1034 (h : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G) (i : ℕ) (hG : ∀ b, G^[99 ^ (i + 1)] b ≤ G' b) :
    aux_sym_5167.V.aux_sym_7037.Lift G^[99 ^ i] G' :=
  ⟨h.iterate (by positivity), fun b ↦ by rw [← Function.iterate_mul, ← pow_succ]; exact hG b⟩

theorem aux_sym_10940 (h : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[99 ^ i] b ≤ G^[99 ^ j] b :=
  h.aux_sym_3857 (Nat.pow_le_pow_right (by norm_num) hij) le_rfl

theorem aux_lem_28837 {P : (ℕ → ℕ) → Prop} (h : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G) (i : ℕ)
    (hP : ∀ G', aux_sym_5167.V.aux_sym_7037.Lift G^[99 ^ i] G' → P G') : aux_sym_5167.V.aux_sym_7037.AuxNs5983 G^[99 ^ (i + 1)] P :=
  fun _ h' ↦ hP _ (h.aux_sym_1034 i h')

theorem aux_lem_2203 {P : (ℕ → ℕ) → Prop} (h : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G)
    (hP : ∀ G', aux_sym_5167.V.aux_sym_7037.AuxNs156 1 G^[99 ^ 0] G' → P G') :
    aux_sym_5167.V.aux_sym_7037.AuxNs5983 (aux_sym_5167.V.aux_sym_7037.aux_sym_1727 G)^[99 ^ 0] P :=
  fun _ h' ↦ hP _ ⟨h, h'⟩

end aux_sym_5167.V.aux_sym_7037.aux_sym_8606

namespace aux_sym_5167.V.aux_sym_7037.AuxNs5983

variable {G : ℕ → ℕ} {P : (ℕ → ℕ) → Prop}

theorem «at» {i : ℕ} (h : aux_sym_5167.V.aux_sym_7037.AuxNs5983 G^[99 ^ i] P) (hG : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G) (j : ℕ)
    (hij : i ≤ j := by norm_num) : P G^[99 ^ j] :=
  h _ (hG.aux_sym_10940 hij)

theorem next {i : ℕ} (h : aux_sym_5167.V.aux_sym_7037.AuxNs5983 G^[99 ^ i] P) (hG : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G)
    (hi : i ≤ 99 := by norm_num) : aux_sym_5167.V.aux_sym_7037.AuxNs5983 (aux_sym_5167.V.aux_sym_7037.aux_sym_1727 G)^[99 ^ 0] P :=
  fun _ h' ↦ h _ fun b ↦ (hG.aux_sym_1554 hi b).trans (by simpa using h' b)

end aux_sym_5167.V.aux_sym_7037.AuxNs5983

namespace aux_sym_5167.V.aux_sym_7037.Lift

variable {G G' : ℕ → ℕ}

theorem le (h : aux_sym_5167.V.aux_sym_7037.Lift G G') {i b x : ℕ} (hx : x ≤ G^[i] b) (hi : i ≤ 99) : x ≤ G' b :=
  (h.1.up hx hi).trans (h.2 b)

theorem aux_le_lem_6 (h : aux_sym_5167.V.aux_sym_7037.Lift G G') (b : ℕ) : G b ≤ G' b :=
  h.le (i := 1) le_rfl (by norm_num)

end aux_sym_5167.V.aux_sym_7037.Lift

namespace aux_sym_5167.V.aux_sym_7037.AuxNs156

variable {G G' : ℕ → ℕ}

theorem aux_sym_101 {i : ℕ} (h : aux_sym_5167.V.aux_sym_7037.AuxNs156 (i + 1) G G') : aux_sym_5167.V.aux_sym_7037.Lift G G' :=
  ⟨h.1, fun b ↦ (h.1.aux_sym_1554 (i := 1) (by norm_num) b).trans
    ((h.1.aux_sym_4452 1 i b).trans (by rw [Nat.add_comm]; exact h.2 b))⟩

end aux_sym_5167.V.aux_sym_7037.AuxNs156

namespace aux_sym_4781.AuxNs508

theorem aux_lem_8640 : aux_sym_5167.V.aux_sym_7037.auxDef_9374 := fun _ h ↦
  ⟨h.aux_sym_117, fun i ↦ h.iterate i.succ_pos, h.aux_sym_1727, fun _ _ _ _ ↦ h.aux_sym_3857,
    fun _ _ _ _ hx hy ↦ ⟨h.aux_sym_266 hx hy, h.aux_sym_351 hx hy, h.aux_sym_32 hx hy, h.aux_sym_1341 hx,
      h.aux_le_lem_55 hx, h.aux_le_lem_6 hx⟩,
    h.aux_le_lem_152, fun _ _ _ ↦ h.aux_sym_2861, fun i _ hij ↦ h.aux_sym_1034 i (h.aux_sym_10940 hij),
    fun _ hi ↦ h.aux_sym_1554 hi, fun i j ↦ ⟨h, h.aux_sym_4452 i j⟩,
    fun _ _ hj ↦ ⟨hj.aux_sym_101, h.aux_sym_1727, hj.2⟩⟩

private theorem computable_lem_639 {G f g : ℕ → ℕ} (hG : Computable G) (hf : Computable f)
    (hg : Computable g) : Computable fun b ↦ G^[f b] (g b) :=
  (Computable.nat_rec hf hg (hG.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun b ↦ by
    induction f b <;> simp [*, -Function.iterate_succ, Function.iterate_succ']

theorem aux_sym_1529 : aux_sym_5167.V.aux_sym_7037.computableDef_3 := fun _ hG ↦
  computable_lem_639 hG (computable_lem_639 hG (Computable.const 99) Computable.id) Computable.id

end aux_sym_4781.AuxNs508
