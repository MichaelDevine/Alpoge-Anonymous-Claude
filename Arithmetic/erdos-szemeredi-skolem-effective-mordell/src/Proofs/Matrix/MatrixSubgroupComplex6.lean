import Proofs.Matrix.MatrixSubmoduleSubgroup

namespace AuxNs4304

open AuxNs2092.K aux_sym_1701 Matrix

variable {g k q q' n N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {L : AddSubgroup (aux_sym_9092 (Fin g))} {F F' F'' G G' : V (Fin g) → ℂ}
  {Γ : Subgroup (RingAut ℂ)} {X : AuxNs3983 g k Γ} {σ τ : Γ} {a a' t t' : aux_sym_9092 (Fin g)}

def AuxNs5006 (Ω : Matrix (Fin g) (Fin g) ℂ) (L : AddSubgroup (aux_sym_9092 (Fin g))) (q : ℕ) (F : V (Fin g) → ℂ) : Prop :=
  aux_sym_8435 Ω q F ∧ ∃ N : ℕ, N ≠ 0 ∧ ∀ l ∈ L, aux_sym_79 q (aux_sym_152 (N • l)) F = F

theorem AuxNs3529.aux_lem_17356 (h : AuxNs3529 Ω L q F) : AuxNs5006 Ω L q F :=
  ⟨h.1, 1, one_ne_zero, by simpa only [one_smul] using h.2⟩

theorem AuxNs5006.smul (h : AuxNs5006 Ω L q F) (c : ℂ) : AuxNs5006 Ω L q (c • F) :=
  ⟨h.1.smul c, h.2.imp fun _ h => ⟨h.1, fun l hl => funext fun x => by
    rw [Pi.smul_apply, ← congrFun (h.2 l hl) x]
    simp only [aux_sym_79, Pi.smul_apply, smul_eq_mul, mul_left_comm]⟩⟩

theorem AuxNs5006.add (h : AuxNs5006 Ω L q F) (h' : AuxNs5006 Ω L q G) : AuxNs5006 Ω L q (F + G) := by
  obtain ⟨N, N₀, e⟩ := h.2
  obtain ⟨M, M₀, e'⟩ := h'.2
  refine ⟨h.1.add h'.1, N * M, mul_ne_zero N₀ M₀, fun l hl => funext fun x => ?_⟩
  rw [Pi.add_apply, ← congrFun (e _ (nsmul_mem hl M)) x, ← congrFun (e' _ (nsmul_mem hl N)) x]
  simp only [aux_sym_79, Pi.add_apply, mul_add, smul_smul, mul_comm M]

theorem AuxNs5006.aux_sym_226 (h : AuxNs5006 Ω L q F) (c : ℕ) {d : ℕ} (d₀ : d ≠ 0)
    (hq : (q' : ℝ) = (c / d) ^ 2 * q) : AuxNs5006 Ω L q' fun x => F ((c / d : ℝ) • x) := by
  obtain ⟨N, N₀, e⟩ := h.2
  refine ⟨hq ▸ aux_lem_1884 h.1 _, d * N, mul_ne_zero d₀ N₀, fun l hl => ?_⟩
  rw [hq, eq_of_complex_lem_800, mul_smul, aux_eq_lem_14763, smul_smul, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 d₀), ← aux_eq_lem_14763, smul_comm,
    e _ (nsmul_mem hl c)]

section
variable {s : RingAut ℂ} {u : AddMonoid.End (aux_sym_9092 (Fin g) ⧸ L)}

theorem AuxNs2310.both (c : AuxNs2310 s u F F') (c' : AuxNs2310 s u G G') (a : aux_sym_9092 (Fin g)) :
    ∃ n ≠ 0, ∀ a', AuxNs3684 u n a a' → s (F (aux_sym_152 a)) = F' (aux_sym_152 a') ∧ s (G (aux_sym_152 a)) = G' (aux_sym_152 a') := by
  obtain ⟨n, n₀, e⟩ := c a
  obtain ⟨m, m₀, e'⟩ := c' a
  exact ⟨n * m, mul_ne_zero n₀ m₀, fun a' h => ⟨e a' (h.mono (mul_ne_zero n₀ m₀) (dvd_mul_right _ _)),
    e' a' (h.mono (mul_ne_zero n₀ m₀) (dvd_mul_left _ _))⟩⟩

theorem AuxNs2310.add (c : AuxNs2310 s u F F') (c' : AuxNs2310 s u G G') :
    AuxNs2310 s u (F + G) (F' + G') := fun a => (c.both c' a).imp fun _ h => ⟨h.1, fun a' e => by
  rw [Pi.add_apply, map_add, (h.2 a' e).1, (h.2 a' e).2, Pi.add_apply]⟩

theorem AuxNs2310.smul (c : AuxNs2310 s u F F') (z : ℂ) : AuxNs2310 s u (z • F) (s z • F') :=
  fun a => (c a).imp fun _ h => ⟨h.1, fun a' e => by
    rw [Pi.smul_apply, smul_eq_mul, map_mul, h.2 a' e, Pi.smul_apply, smul_eq_mul]⟩

theorem AuxNs2310.aux_sym_226 (h : AuxNs2310 s u F F') (c : ℕ) {d : ℕ} (d₀ : d ≠ 0) :
    AuxNs2310 s u (fun x => F ((c / d : ℝ) • x)) fun x => F' ((c / d : ℝ) • x) := fun a => by
  obtain ⟨n, n₀, e⟩ := h (c • (d : ℚ)⁻¹ • a)
  refine ⟨n * d, mul_ne_zero n₀ d₀, fun a' h' => ?_⟩
  simpa only [aux_eq_lem_14763, aux_eq_lem_10400, Rat.cast_inv, Rat.cast_natCast, div_eq_mul_inv, mul_smul]
    using e _ (h'.aux_lem_203.aux_lem_143 c)

end

namespace AuxNs3983

theorem aux_lem_18120 (c : AuxNs2310 σ.1 (X.action σ) F F') (c' : AuxNs2310 σ.1 (X.action σ) G G') :
    AuxNs2310 σ.1 (X.action σ) (F * G) (F' * G') := fun a => (c.both c' a).imp fun _ h => ⟨h.1, fun a' e => by
  rw [Pi.mul_apply, map_mul, (h.2 a' e).1, (h.2 a' e).2, Pi.mul_apply]⟩

theorem aux_eq_lem_15636 (hN : ∀ l ∈ X.lattice, aux_sym_79 q (aux_sym_152 (N • l)) F = F) (ht : n • t ∈ X.lattice) {l}
    (hl : l ∈ X.lattice) : aux_sym_79 q (aux_sym_152 (t + (2 * n * N) • l)) F = aux_sym_79 q (aux_sym_152 t) F ∧
      ex ((q : ℝ) * sym (aux_sym_152 t) (aux_sym_152 ((2 * n * N) • l))) = 1 := by
  obtain ⟨z, hz⟩ := aux_eq_lem_5783 ht hl
  have e : sym (aux_sym_152 t) (aux_sym_152 ((2 * n * N) • l)) = 2 * N * z := by
    rw [aux_eq_lem_9292] at hz
    rw [aux_sym_6777, aux_eq_lem_7463]
    norm_cast
    push_cast
    linear_combination 2 * N * hz
  refine ⟨?_, (aux_sym_6445.eq_of_complex_lem_13 (q * N * z) (by rw [e]; push_cast; ring)).trans aux_sym_6445.aux_eq_lem_5043⟩
  conv_rhs => rw [← hN _ (nsmul_mem hl (2 * n)), eq_of_complex_lem_1000, smul_smul, mul_comm N, aux_sym_6445.aux_eq_lem_2536, e]
  rw [aux_sym_6445.eq_of_complex_lem_13 (t := 0) (-(q * N * z)) (by push_cast; ring), aux_sym_6445.aux_eq_lem_5043, one_smul, aux_eq_lem_8864]

theorem aux_lem_11241 (h : AuxNs5006 X.Ω X.lattice q F) (t : aux_sym_9092 (Fin g)) :
    AuxNs5006 X.Ω X.lattice q (aux_sym_79 q (aux_sym_152 t) F) := by
  obtain ⟨N, N₀, e⟩ := h.2
  obtain ⟨n, n₀, ht⟩ := X.aux_ne_zero_lem_470 t
  refine ⟨h.1.aux_sym_79 X.aux_sym_5808 _, 2 * n * N, by positivity, fun l hl => ?_⟩
  rw [eq_of_complex_lem_1000, (aux_eq_lem_15636 e ht hl).2, one_smul, add_comm, ← aux_eq_lem_8864, (aux_eq_lem_15636 e ht hl).1]

theorem aux_eq_lem_6246 (N₀ : N ≠ 0) (hN : ∀ l ∈ X.lattice, aux_sym_79 q (aux_sym_152 (N • l)) F' = F')
    (c : AuxNs2310 σ.1 (X.action σ) F F') (n₀ : n ≠ 0) (ha : n • a ∈ X.lattice)
    (h : AuxNs3684 (X.action σ) (2 * n * N) a a') : σ.1 (F (aux_sym_152 a)) = F' (aux_sym_152 a') := by
  obtain ⟨m, m₀, e⟩ := c a
  have n₁ : 2 * n * N ≠ 0 := by positivity
  obtain ⟨x, hx⟩ := aux_lem_10226 (X := X) σ (mul_ne_zero n₁ m₀) a
  rw [e x (hx.mono (mul_ne_zero n₁ m₀) (dvd_mul_left _ _))]
  obtain ⟨l, hl, rfl⟩ := h.aux_lem_190 (hx.mono (mul_ne_zero n₁ m₀) (dvd_mul_right _ _)) n₁
  simpa [aux_sym_79, sym, aux_sym_6445.aux_eq_lem_5043] using congrFun (aux_eq_lem_15636 hN (h.aux_mem_lem_30 n₁ ha) hl).1 0

theorem aux_eq_lem_2603 (h' : AuxNs3529 X.Ω X.lattice q F') (c : AuxNs2310 σ.1 (X.action σ) F F') (n₀ : n ≠ 0)
    (ha : n • a ∈ X.lattice) (h : AuxNs3684 (X.action σ) (2 * n) a a') : σ.1 (F (aux_sym_152 a)) = F' (aux_sym_152 a') :=
  aux_eq_lem_6246 one_ne_zero (by simpa only [one_smul] using h'.2) c n₀ ha (by rwa [mul_one])

theorem aux_lem_21398 (N₀ : N ≠ 0) (hN : ∀ l ∈ X.lattice, aux_sym_79 q (aux_sym_152 (N • l)) F' = F')
    (c : AuxNs2310 σ.1 (X.action σ) F F') (n₀ : n ≠ 0) (ht : n • t ∈ X.lattice)
    (h : AuxNs3684 (X.action σ) (2 * n * N) t t') : AuxNs2310 σ.1 (X.action σ) (aux_sym_79 q (aux_sym_152 t) F) (aux_sym_79 q (aux_sym_152 t') F') := by
  intro a
  obtain ⟨m, m₀, ha⟩ := X.aux_ne_zero_lem_470 a
  have n₁ : 2 * n * N ≠ 0 := by positivity
  have M₀ : 2 * (n * m) * N ≠ 0 := by positivity
  obtain ⟨x, hx⟩ := aux_lem_10226 (X := X) σ M₀ t
  obtain ⟨l, hl, e⟩ := h.aux_lem_190 (hx.mono M₀ ⟨m, by ring⟩) n₁
  refine ⟨_, M₀, fun a' h' => ?_⟩
  have ha' := aux_mem_lem_2785 ha (dvd_mul_left m n)
  have ht' := aux_mem_lem_2785 ht (dvd_mul_right n m)
  have p := aux_eq_lem_10131 (mul_ne_zero n₀ m₀) (by rw [smul_comm]; exact nsmul_mem ht' q) ha'
    ((hx.mono M₀ (dvd_mul_right _ _)).aux_lem_143 q) (h'.mono M₀ (dvd_mul_right _ _))
  rw [← (aux_eq_lem_15636 hN (h.aux_mem_lem_30 n₁ ht) hl).1, ← e, aux_sym_79, aux_sym_79, map_mul, ← aux_eq_lem_8864, ← aux_eq_lem_8864,
    aux_eq_lem_6246 N₀ hN c (mul_ne_zero n₀ m₀) (by rw [smul_add]; exact add_mem ha' ht') (h'.add hx)]
  simpa [aux_sym_6777, aux_eq_lem_9292, -nsmul_eq_mul] using Or.inl p

theorem aux_lem_28954 (h' : AuxNs3529 X.Ω X.lattice q F') (c : AuxNs2310 σ.1 (X.action σ) F F')
    (n₀ : n ≠ 0) (ht : n • t ∈ X.lattice) (h : AuxNs3684 (X.action σ) (2 * n) t t') :
    AuxNs2310 σ.1 (X.action σ) (aux_sym_79 q (aux_sym_152 t) F) (aux_sym_79 q (aux_sym_152 t') F') :=
  aux_lem_21398 one_ne_zero (by simpa only [one_smul] using h'.2) c n₀ ht (by rwa [mul_one])

theorem aux_eq_lem_12720 (h' : AuxNs5006 X.Ω X.lattice q F') (h'' : AuxNs5006 X.Ω X.lattice q F'')
    (c : AuxNs2310 σ.1 (X.action σ) F F') (c' : AuxNs2310 σ.1 (X.action σ) F F'') : F' = F'' := by
  obtain ⟨N, N₀, e⟩ := h'.2
  obtain ⟨M, M₀, e'⟩ := h''.2
  rw [← sub_eq_zero, sub_eq_add_neg, ← neg_one_smul ℂ]
  refine aux_eq_zero_lem_960 X.aux_sym_5808 (h'.1.add (h''.1.smul _)) fun a' => ?_
  obtain ⟨n, n₀, ha⟩ := X.aux_ne_zero_lem_470 a'
  have n₁ : 2 * n * N * M ≠ 0 := by positivity
  obtain ⟨a, h, d⟩ := aux_mem_lem_1015 (X := X) σ n₁ a'
  simp [← aux_eq_lem_6246 N₀ e c n₀ (d n ha) (h.mono n₁ (dvd_mul_right _ _)),
    ← aux_eq_lem_6246 M₀ e' c' n₀ (d n ha) (h.mono n₁ ⟨N, by ring⟩)]

theorem aux_eq_lem_12338 (h' : AuxNs3529 X.Ω X.lattice q F') (h'' : AuxNs3529 X.Ω X.lattice q F'')
    (c : AuxNs2310 σ.1 (X.action σ) F F') (c' : AuxNs2310 σ.1 (X.action σ) F F'') : F' = F'' :=
  aux_eq_lem_12720 h'.aux_lem_17356 h''.aux_lem_17356 c c'

theorem aux_lem_26433 (h : AuxNs3529 X.Ω X.lattice q F) (h' : AuxNs5006 X.Ω X.lattice q F')
    (c : AuxNs2310 σ.1 (X.action σ) F F') : AuxNs3529 X.Ω X.lattice q F' := by
  obtain ⟨N, N₀, e⟩ := h'.2
  refine ⟨h'.1, fun l' hl => ?_⟩
  obtain ⟨l, m, d⟩ := aux_mem_lem_1015 (X := X) σ (n := 2 * 1 * N) (by positivity) l'
  have hl' := d 1 (by rwa [one_smul])
  have c' := aux_lem_21398 N₀ e c one_ne_zero hl' m
  rw [h.2 l (by rwa [one_smul] at hl')] at c'
  exact aux_eq_lem_12720 (aux_lem_11241 h' l') h' c' c

theorem aux_lem_13455 (h : AuxNs3529 X.Ω X.lattice q F) : AuxNs2310 (1 : Γ).1 (X.action 1) F F := fun a => by
  obtain ⟨n, n₀, ha⟩ := X.aux_ne_zero_lem_470 a
  refine ⟨2 * n * 1, by positivity, fun a' h' => ?_⟩
  obtain ⟨l, hl, rfl⟩ := AuxNs3684.aux_lem_190 (a' := a) (by rw [map_one]; rfl) h' (by positivity)
  simpa [aux_sym_79, sym, aux_sym_6445.aux_eq_lem_5043] using congrFun (aux_eq_lem_15636 (N := 1) (by simpa only [one_smul] using h.2) ha hl).1.symm 0

theorem aux_lem_10261 (h' : AuxNs3529 X.Ω X.lattice q F') (h'' : AuxNs3529 X.Ω X.lattice q F'')
    (c : AuxNs2310 σ.1 (X.action σ) F F') (c' : AuxNs2310 τ.1 (X.action τ) F' F'') :
    AuxNs2310 (τ * σ).1 (X.action (τ * σ)) F F'' := fun a => by
  obtain ⟨n, n₀, ha⟩ := X.aux_ne_zero_lem_470 a
  have n₁ : 2 * n ≠ 0 := by positivity
  obtain ⟨a', h⟩ := aux_lem_10226 (X := X) σ n₁ a
  refine ⟨_, n₁, fun a'' e => ?_⟩
  rw [map_mul] at e
  rw [← aux_eq_lem_2603 h'' c' n₀ (h.aux_mem_lem_30 n₁ ha) (e.aux_lem_43 h), ← aux_eq_lem_2603 h' c n₀ ha h]
  rfl

end AuxNs3983

end AuxNs4304
