import Proofs.Matrix.MatrixTraceLinearMap

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.AuxNs1214
open Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

structure aux_sym_7730 (H : Submodule ℝ (Matrix n n ℝ)) (N : ℝ) (e : Matrix (n × n) (n × n) ℝ) : Prop where
  mem : ∀ x, AuxNs283 e x ∈ H
  id : ∀ x ∈ H, AuxNs283 e x = N • x
  sym : ∀ x y, (AuxNs283 e x * y).trace = (x * AuxNs283 e y).trace

theorem aux_le_lem_2730 {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h : a ^ 2 ≤ c * a) : a ≤ c := by
  rcases ha.lt_or_eq with h0 | h0
  · exact le_of_mul_le_mul_right (by rwa [← sq]) h0
  · rwa [← h0]

variable {st : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ} {b : n × n → Matrix n n ℝ}

theorem AuxNs262.proj (I : AuxNs262 st b) {H : Submodule ℝ (Matrix n n ℝ)} {N : ℝ} {e : Matrix (n × n) (n × n) ℝ}
    (he : aux_sym_7730 H N e) (hst : ∀ x ∈ H, st x ∈ H) (x : Matrix n n ℝ) :
    (AuxNs283 e x * st (AuxNs283 e x)).trace ≤ N ^ 2 * (x * st x).trace := by
  refine aux_le_lem_2730 (I.nn _) (mul_nonneg (sq_nonneg _) (I.nn _)) ?_
  have h1 : (AuxNs283 e x * st (AuxNs283 e x)).trace = N * (x * st (AuxNs283 e x)).trace := by
    rw [he.sym, he.id _ (hst _ (he.mem x)), Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  conv_lhs => rw [h1]
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (I.cs _ _) (sq_nonneg _)

theorem AuxNs262.aux_sym_1028 (I : AuxNs262 st b) (a x : Matrix n n ℝ) :
    ((a * x - x * a) * st (a * x - x * a)).trace ≤ 4 * (a * st a).trace * (x * st x).trace := by
  have h1 := I.sub a x
  have h2 := I.sub x a
  have h3 := I.nn (a * x + x * a)
  generalize a * x = u at *
  generalize x * a = w at *
  simp only [map_sub, map_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.trace_sub,
    Matrix.trace_add] at *
  linarith

theorem AuxNs262.aux_sym_187 (a c : ℝ) (x y : Matrix n n ℝ) :
    ((a • x - c • y) * st (a • x - c • y)).trace + ((c • x + a • y) * st (c • x + a • y)).trace =
      (a ^ 2 + c ^ 2) * ((x * st x).trace + (y * st y).trace) := by
  simp only [map_sub, map_add, map_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
    Matrix.trace_sub, Matrix.trace_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

theorem AuxNs262.trace_card_le_of_matrix_lem_5 (I : AuxNs262 st b) {M : Submodule ℝ (Matrix n n ℝ)} {p : Matrix (n × n) (n × n) ℝ}
    (hp : aux_sym_7730 M 1 p) (hst : ∀ x ∈ M, st x ∈ M) (x y : Matrix n n ℝ) :
    (ad x * ad y * p).trace ^ 2 ≤
      (4 * Fintype.card (n × n)) ^ 2 * ((x * st x).trace * (y * st y).trace) := by
  rw [I.tr]
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  have h : ∀ q : n × n, (AuxNs283 (ad x * ad y * p) (b q) * st (b q)).trace ^ 2 ≤
      16 * ((x * st x).trace * (y * st y).trace) := by
    intro q
    refine (I.cs _ _).trans ?_
    rw [I.one, mul_one, aux_sym_4819, aux_sym_4819, eq_of_matrix_lem_717, eq_of_matrix_lem_717]
    have h1 := I.proj hp hst (b q)
    rw [I.one] at h1
    have h2 := I.aux_sym_1028 y (AuxNs283 p (b q))
    have h3 := I.nn x
    have h4 := I.nn y
    refine (I.aux_sym_1028 _ _).trans ?_
    have h5 : ((y * AuxNs283 p (b q) - AuxNs283 p (b q) * y) * st (y * AuxNs283 p (b q) - AuxNs283 p (b q) * y)).trace ≤
      4 * (y * st y).trace := h2.trans (by nlinarith)
    nlinarith
  have h' := Finset.sum_le_card_nsmul Finset.univ _ _ fun q _ => h q
  rw [nsmul_eq_mul, Finset.card_univ] at h'
  rw [Finset.card_univ]
  refine (mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg _)).trans (le_of_eq ?_)
  ring

theorem AuxNs262.eq_zero_of_matrix_trace_lem_5 (I : AuxNs262 st b) {M : Submodule ℝ (Matrix n n ℝ)} {p : Matrix (n × n) (n × n) ℝ}
    (hp : aux_sym_7730 M 1 p) (hst : ∀ x ∈ M, st x ∈ M) (h_step_42392 : ∀ a ∈ M, ∀ z ∈ M, a * z - z * a ∈ M)
    (h_step_31583 : ∀ y : Matrix n n ℝ, (∀ z ∈ M, ∀ z' ∈ M, (y * (z * z' - z' * z)).trace = 0) →
      ∀ w ∈ M, (y * w).trace = 0)
    (x : Matrix n n ℝ) (hx : x ∈ M) (h : (ad x * ad (st x) * p).trace = 0) : x = 0 := by
  have h1 : ∀ y, (AuxNs283 (ad x * ad (st x) * p) y * st y).trace =
      (AuxNs283 (ad (st x) * p) y * st (AuxNs283 (ad (st x) * p) y)).trace := by
    intro y
    rw [aux_sym_4819, aux_sym_4819, aux_sym_4819, eq_of_matrix_lem_717, eq_of_matrix_lem_717]
    have hz := hp.mem y
    have hw := h_step_42392 x hx _ (h_step_42392 _ (hst x hx) _ hz)
    have e1 : ∀ w ∈ M, (w * st y).trace = (w * st (AuxNs283 p y)).trace := by
      intro w hw
      rw [I.sym w y, I.sym w (AuxNs283 p y), hp.sym, hp.id _ (hst w hw), one_smul]
    rw [e1 _ hw]
    generalize AuxNs283 p y = z
    rw [map_sub, I.mul, I.mul, I.inv]
    generalize st x * z - z * st x = u
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm x (u * st z), Matrix.mul_assoc]
  rw [I.tr] at h
  simp only [h1] at h
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => I.nn _] at h
  have h2 : ad (st x) * p = 0 := I.span _ fun q => I.aux_sym_11028 _ (h q (Finset.mem_univ _))
  refine I.aux_sym_11028 x ?_
  rw [Matrix.trace_mul_comm]
  refine h_step_31583 _ (fun z hz z' _ => ?_) x hx
  have h3 : st x * z - z * st x = 0 := by
    have := aux_lem_28423 z
    rwa [← h2, aux_sym_4819, hp.id z hz, one_smul, eq_of_matrix_lem_717] at this
  rw [← aux_sym_10059, h3, Matrix.zero_mul, Matrix.trace_zero]

theorem AuxNs262.aux_sym_216 (I : AuxNs262 st b) {H M : Submodule ℝ (Matrix n n ℝ)} {N : ℝ} (hN : N ≠ 0)
    {e p T : Matrix (n × n) (n × n) ℝ} (he : aux_sym_7730 H N e) (hp : aux_sym_7730 M 1 p)
    (hH : ∀ x ∈ H, st x ∈ H) (hM : ∀ x ∈ M, st x ∈ M) (hle : M ≤ H)
    (h_step_42392 : ∀ a ∈ H, ∀ z ∈ M, a * z - z * a ∈ M)
    (h_step_31583 : ∀ y : Matrix n n ℝ, (∀ z ∈ M, ∀ z' ∈ M, (y * (z * z' - z' * z)).trace = 0) →
      ∀ w ∈ M, (y * w).trace = 0)
    (hT : ∀ r q, T r q = (ad (AuxNs283 e (single q.1 q.2 1)) * ad (AuxNs283 e (single r.2 r.1 1)) * p).trace) :
    (∀ x, AuxNs283 T x ∈ M) ∧ (∀ x, AuxNs283 T (x - AuxNs283 p x) = 0) ∧ (∀ x ∈ M, AuxNs283 T x = 0 → x = 0) ∧
      ∀ x, (AuxNs283 T x * st (AuxNs283 T x)).trace ≤ (4 * Fintype.card (n × n) * N ^ 2) ^ 2 * (x * st x).trace := by
  have hK : ∀ x y, (AuxNs283 T x * y).trace = (ad (AuxNs283 e x) * ad (AuxNs283 e y) * p).trace :=
    trace_eq_of_matrix_linear_map_lem (LinearMap.mk₂ ℝ (fun x y => (ad (AuxNs283 e x) * ad (AuxNs283 e y) * p).trace)
      (fun _ _ _ => by simp only [map_add, aux_sym_5935, Matrix.add_mul, Matrix.trace_add])
      (fun _ _ _ => by simp only [map_smul, aux_sym_8511, Matrix.smul_mul, Matrix.trace_smul])
      (fun _ _ _ => by simp only [map_add, aux_sym_5935, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add])
      (fun _ _ _ => by simp only [map_smul, aux_sym_8511, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul]))
      T hT
  have hc : ∀ x, ∀ z ∈ M, AuxNs283 e (x - AuxNs283 p x) * z - z * AuxNs283 e (x - AuxNs283 p x) = 0 := by
    intro x z hz
    refine I.aux_sym_11028 _ ?_
    have h1 := h_step_42392 _ (hle hz) _ (hM _ (h_step_42392 _ (he.mem (x - AuxNs283 p x)) z hz))
    rw [aux_sym_10059, he.sym, he.id _ (hle h1), Matrix.mul_smul, Matrix.trace_smul, Matrix.sub_mul x,
      Matrix.trace_sub, hp.sym, hp.id _ h1, one_smul, sub_self, smul_zero]
  have h1 : ∀ x, AuxNs283 T x ∈ M := by
    intro x
    have h2 : AuxNs283 T x - AuxNs283 p (AuxNs283 T x) = 0 := by
      refine I.aux_sym_11028 _ ?_
      generalize st (AuxNs283 T x - AuxNs283 p (AuxNs283 T x)) = y
      have h3 : ad (AuxNs283 e (y - AuxNs283 p y)) * p = 0 := eq_of_matrix_lem_788 fun Y => by
        rw [aux_sym_4819, eq_of_matrix_lem_717, aux_lem_28423, hc _ _ (hp.mem Y)]
      rw [Matrix.sub_mul, Matrix.trace_sub, hp.sym, ← Matrix.trace_sub, ← Matrix.mul_sub, hK, Matrix.mul_assoc,
        h3, Matrix.mul_zero, Matrix.trace_zero]
    rw [sub_eq_zero.1 h2]
    exact hp.mem _
  refine ⟨h1, fun x => ?_, fun x hx h => ?_, fun x => ?_⟩
  · refine I.aux_sym_11028 _ ?_
    generalize st (AuxNs283 T (x - AuxNs283 p x)) = y
    have h3 : ad (AuxNs283 e (x - AuxNs283 p x)) * ad (AuxNs283 e y) * p = 0 := eq_of_matrix_lem_788 fun Y => by
      rw [aux_sym_4819, aux_sym_4819, eq_of_matrix_lem_717, eq_of_matrix_lem_717, aux_lem_28423, hc _ _ (h_step_42392 _ (he.mem y) _ (hp.mem Y))]
    rw [hK, h3, Matrix.trace_zero]
  · refine I.eq_zero_of_matrix_trace_lem_5 hp hM (fun a ha => h_step_42392 a (hle ha)) h_step_31583 x hx ?_
    have h2 := hK x (st x)
    rw [h, Matrix.zero_mul, Matrix.trace_zero, he.id x (hle hx), he.id _ (hle (hM x hx)), aux_sym_8511, aux_sym_8511,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul] at h2
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h2.symm).resolve_left hN)).resolve_left hN
  · refine aux_le_lem_2730 (I.nn _) (mul_nonneg (sq_nonneg _) (I.nn _)) ?_
    conv_lhs => rw [hK]
    refine (I.trace_card_le_of_matrix_lem_5 hp hM _ _).trans ?_
    have h2 := I.proj he hH x
    have h3 := I.proj he hH (st (AuxNs283 T x))
    rw [I.inv, Matrix.trace_mul_comm (st (AuxNs283 T x))] at h3
    have h4 := mul_le_mul h2 h3 (I.nn _) (mul_nonneg (sq_nonneg _) (I.nn _))
    refine (mul_le_mul_of_nonneg_left h4 (sq_nonneg _)).trans (le_of_eq ?_)
    ring

theorem AuxNs262.den (I : AuxNs262 st b) {H M : Submodule ℝ (Matrix n n ℝ)} {N N₀ : ℕ} (hN : 0 < N)
    {v v₀ : Matrix (n × n) (n × n) ℤ} (he : aux_sym_7730 H N (v.map (Int.castRingHom ℝ)))
    (hp : aux_sym_7730 M 1 ((N₀ : ℝ)⁻¹ • v₀.map (Int.castRingHom ℝ)))
    (hH : ∀ x ∈ H, st x ∈ H) (hM : ∀ x ∈ M, st x ∈ M) (hle : M ≤ H)
    (h_step_42392 : ∀ a ∈ H, ∀ z ∈ M, a * z - z * a ∈ M)
    (h_step_31583 : ∀ y : Matrix n n ℝ, (∀ z ∈ M, ∀ z' ∈ M, (y * (z * z' - z' * z)).trace = 0) →
      ∀ w ∈ M, (y * w).trace = 0) :
    ∃ D : ℕ, 0 < D ∧ D ≤ (2 * ((4 * Fintype.card (n × n) + 1) * N ^ 2)) ^ Fintype.card (n × n) ∧
      ∀ A : Matrix n n ℤ, ∃ B : Matrix n n ℤ, B.map (Int.castRingHom ℝ) ∈ M ∧ ∀ z ∈ M,
        (((D : ℝ) • A.map (Int.castRingHom ℝ) - B.map (Int.castRingHom ℝ)) * z).trace = 0 := by
  set f := Int.castRingHom ℝ with hf
  set p := (N₀ : ℝ)⁻¹ • v₀.map f with hpd
  set e := v.map f with hed
  have hs : ∀ i j : n, (single i j (1 : ℤ)).map f = single i j (1 : ℝ) := fun i j => by
    rw [Matrix.map_single, map_one]
  have hint : ∀ r q : n × n, ∃ y : ℤ,
      (y : ℝ) = (ad (AuxNs283 e (single q.1 q.2 1)) * ad (AuxNs283 e (single r.2 r.1 1)) * p).trace := by
    intro r q
    have hS : (ad (AuxNs283 v (single q.1 q.2 1)) * ad (AuxNs283 v (single r.2 r.1 1))).map f =
        ad (AuxNs283 e (single q.1 q.2 1)) * ad (AuxNs283 e (single r.2 r.1 1)) := by
      rw [Matrix.map_mul, aux_eq_lem_10227, aux_eq_lem_10227, aux_eq_lem_10686, aux_eq_lem_10686, hs, hs]
    rw [← hS]
    refine trace_lem_8 _ p (((ad (AuxNs283 v (single q.1 q.2 1)) * ad (AuxNs283 v (single r.2 r.1 1)) * v₀).trace : ℤ) / N₀)
      ?_ ?_
    · change p * (Matrix.map _ f * p) = Matrix.map _ f * p
      rw [hS]
      refine eq_of_matrix_lem_788 fun Y => ?_
      rw [aux_sym_4819, hp.id, one_smul]
      rw [aux_sym_4819, aux_sym_4819, eq_of_matrix_lem_717, eq_of_matrix_lem_717]
      exact h_step_42392 _ (he.mem _) _ (h_step_42392 _ (he.mem _) _ (hp.mem Y))
    · change (Matrix.map _ f * p).trace = _
      rw [hpd, Matrix.mul_smul, ← Matrix.map_mul, Matrix.trace_smul, ← AddMonoidHom.map_trace f]
      simp [hf, div_eq_inv_mul]
  choose T hT using hint
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨t1, t2, aux_sym_9222, aux_sym_8421⟩ := I.aux_sym_216 (T := (Matrix.of T).map f) (by linarith) he hp hH hM hle h_step_42392 h_step_31583 hT
  set T' := (Matrix.of T).map f with hT'
  have hm : (0 : ℝ) ≤ Fintype.card (n × n) := Nat.cast_nonneg _
  have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN'
  obtain ⟨D, k, U, hD, h_step_19628, hc, hk⟩ := aux_decl_591 (Matrix.of T) ((4 * Fintype.card (n × n) + 1) * (N : ℝ) ^ 2)
    (by nlinarith) fun z hz => by
      refine le_trans (norm_le_of_matrix_complex_lem_9 T' (fun x => (aux_decl_215 x * st (aux_decl_215 x)).trace) (4 * Fintype.card (n × n) * (N : ℝ) ^ 2)
        (by positivity) (fun x => I.nn _) (fun x hx => ?_) (fun a c x y => AuxNs262.aux_sym_187 a c (aux_decl_215 x) (aux_decl_215 y))
        (fun x => aux_sym_8421 (aux_decl_215 x)) z hz) (by nlinarith)
      ext q
      exact congrFun (congrFun (I.aux_sym_11028 _ hx) q.1) q.2
  refine ⟨D, hD, by exact_mod_cast h_step_19628, fun A => ⟨AuxNs283 (Matrix.of T * U) A, ?_, fun z hz => ?_⟩⟩
  · rw [aux_eq_lem_10686, Matrix.map_mul, aux_sym_4819]
    exact t1 _
  · have hinj : ∀ j : ℕ, ∀ x ∈ M, AuxNs283 (T' ^ j) x = 0 → x = 0 := by
      intro j
      induction j with
      | zero => intro x _ h; rwa [pow_zero, aux_sym_4130] at h
      | succ j ih => intro x hx h; rw [pow_succ, aux_sym_4819] at h; exact aux_sym_9222 x hx (ih _ (t1 x) h)
    have hc' : T' * U.map f = U.map f * T' := by rw [hT', ← Matrix.map_mul, hc, Matrix.map_mul]
    have hk' : T' ^ k * ((D : ℝ) • (1 : Matrix (n × n) (n × n) ℝ) - T' * U.map f) = 0 := by
      have := congrArg f.mapMatrix hk
      rw [map_mul, map_pow, map_sub, map_mul, map_zsmul, map_one, map_zero, natCast_zsmul,
        ← Nat.cast_smul_eq_nsmul ℝ] at this
      exact this
    rw [aux_eq_lem_10686, Matrix.map_mul]
    generalize A.map f = x
    have h1 : AuxNs283 ((D : ℝ) • (1 : Matrix (n × n) (n × n) ℝ) - T' * U.map f) (AuxNs283 p x) = 0 := by
      refine hinj k _ ?_ (by rw [← aux_sym_4819, hk', aux_lem_28423])
      rw [eq_of_matrix_lem_892, aux_eq_lem_1749, aux_sym_4130, aux_sym_4819]
      exact M.sub_mem (M.smul_mem _ (hp.mem x)) (t1 _)
    rw [eq_of_matrix_lem_892, aux_eq_lem_1749, aux_sym_4130, sub_eq_zero] at h1
    have h2 : AuxNs283 (T' * U.map f) (x - AuxNs283 p x) = 0 := by rw [hc', aux_sym_4819, t2, map_zero]
    rw [map_sub, sub_eq_zero, ← h1] at h2
    rw [h2, ← smul_sub, Matrix.smul_mul, Matrix.trace_smul, Matrix.sub_mul, Matrix.trace_sub, hp.sym,
      hp.id z hz, one_smul, sub_self, smul_zero]

end aux_sym_9078.AuxNs1214
