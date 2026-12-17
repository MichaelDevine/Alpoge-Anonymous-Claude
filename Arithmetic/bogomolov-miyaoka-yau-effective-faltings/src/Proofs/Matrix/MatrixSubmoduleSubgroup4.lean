import Proofs.Matrix.MatrixSubmoduleSubgroupEq4

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix

variable {g k q q' n N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {L : AddSubgroup (auxDef_12653 (Fin g))}
    {F F' F'' G G' : auxDef_5114 (Fin g) → ℂ}
  {Γ : Subgroup (RingAut ℂ)} {X : AuxNs3983 g k Γ} {σ τ : Γ} {a a' t t' : auxDef_12653 (Fin g)}

def AuxNs5006 (Ω : Matrix (Fin g) (Fin g) ℂ) (L : AddSubgroup (auxDef_12653 (Fin g))) (q : ℕ)
    (F : auxDef_5114 (Fin g) → ℂ) : Prop :=
  AuxNs4011 Ω q F ∧ ∃ N : ℕ, N ≠ 0 ∧ ∀ l ∈ L,
    aux_decl_655 q (aux_sym_10426 (N • l)) F = F

theorem AuxNs3529.aux_lem_17356 (h : AuxNs3529 Ω L q F) : AuxNs5006 Ω L q F :=
  ⟨h.1, 1, one_ne_zero, by simpa only [one_smul] using h.2⟩

theorem AuxNs5006.smul (h : AuxNs5006 Ω L q F) (c : ℂ) : AuxNs5006 Ω L q (c • F) :=
  ⟨h.1.smul c, h.2.imp fun _ h => ⟨h.1, fun l hl => funext fun x => by
    rw [Pi.smul_apply, ← congrFun (h.2 l hl) x]
    simp only [aux_decl_655, Pi.smul_apply, smul_eq_mul, mul_left_comm]⟩⟩

theorem AuxNs5006.add (h : AuxNs5006 Ω L q F) (h' : AuxNs5006 Ω L q G) :
    AuxNs5006 Ω L q (F + G) := by
  obtain ⟨N, N₀, e⟩ := h.2
  obtain ⟨M, M₀, e'⟩ := h'.2
  refine ⟨h.1.add h'.1, N * M, mul_ne_zero N₀ M₀, fun l hl => funext fun x => ?_⟩
  rw [Pi.add_apply, ← congrFun (e _ (nsmul_mem hl M)) x, ← congrFun (e' _ (nsmul_mem hl N)) x]
  simp only [aux_decl_655, Pi.add_apply, mul_add, smul_smul, mul_comm M]

theorem AuxNs5006.aux_sym_226 (h : AuxNs5006 Ω L q F) (c : ℕ) {d : ℕ} (d₀ : d ≠ 0)
    (hq : (q' : ℝ) = (c / d) ^ 2 * q) : AuxNs5006 Ω L q' fun x => F ((c / d : ℝ) • x) := by
  obtain ⟨N, N₀, e⟩ := h.2
  refine ⟨hq ▸ aux_lem_1884 h.1 _, d * N, mul_ne_zero d₀ N₀, fun l hl => ?_⟩
  rw [hq, eq_of_complex_lem_1029, mul_smul, aux_eq_lem_14763, smul_smul,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.2 d₀), ← aux_eq_lem_14763, smul_comm,
    e _ (nsmul_mem hl c)]

section
variable {s : RingAut ℂ} {u : AddMonoid.End (auxDef_12653 (Fin g) ⧸ L)}

theorem AuxNs2310.both (c : AuxNs2310 s u F F') (c' : AuxNs2310 s u G G')
    (a : auxDef_12653 (Fin g)) :
    ∃ n ≠ 0, ∀ a', AuxNs3684 u n a a' → s (F (aux_sym_10426 a)) = F' (aux_sym_10426 a') ∧
      s (G (aux_sym_10426 a)) = G' (aux_sym_10426 a') := by
  obtain ⟨n, n₀, e⟩ := c a
  obtain ⟨m, m₀, e'⟩ := c' a
  exact ⟨n * m, mul_ne_zero n₀ m₀, fun a' h =>
    ⟨e a' (h.mono (mul_ne_zero n₀ m₀) (dvd_mul_right _ _)),
    e' a' (h.mono (mul_ne_zero n₀ m₀) (dvd_mul_left _ _))⟩⟩

theorem AuxNs2310.add (c : AuxNs2310 s u F F') (c' : AuxNs2310 s u G G') :
    AuxNs2310 s u (F + G) (F' + G') :=
      fun a => (c.both c' a).imp fun _ h => ⟨h.1, fun a' e => by
  rw [Pi.add_apply, map_add, (h.2 a' e).1, (h.2 a' e).2, Pi.add_apply]⟩

theorem AuxNs2310.smul (c : AuxNs2310 s u F F') (z : ℂ) :
    AuxNs2310 s u (z • F) (s z • F') :=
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

theorem aux_lem_18120 (c : AuxNs2310 σ.1 (X.action σ) F F') (c' : AuxNs2310 σ.1
    (X.action σ) G G') :
    AuxNs2310 σ.1 (X.action σ) (F * G) (F' * G') :=
      fun a => (c.both c' a).imp fun _ h => ⟨h.1, fun a' e => by
  rw [Pi.mul_apply, map_mul, (h.2 a' e).1, (h.2 a' e).2, Pi.mul_apply]⟩

theorem aux_eq_lem_12385 (hN : ∀ l ∈ X.lattice,
    aux_decl_655 q (aux_sym_10426 (N • l)) F = F) (ht : n • t ∈ X.lattice) {l}
    (hl : l ∈ X.lattice) :
      aux_decl_655 q (aux_sym_10426 (t + (2 * n * N) • l)) F = aux_decl_655 q
      (aux_sym_10426 t) F ∧
      complexExpDef_7 ((q : ℝ) * auxDef_850 (aux_sym_10426 t) (aux_sym_10426 ((2 * n * N) • l))) = 1 := by
  obtain ⟨z, hz⟩ := aux_eq_lem_5783 ht hl
  have e : auxDef_850 (aux_sym_10426 t) (aux_sym_10426 ((2 * n * N) • l)) = 2 * N * z := by
    rw [aux_eq_lem_9292] at hz
    rw [aux_eq_lem_6804, aux_eq_lem_7463]
    norm_cast
    push_cast
    linear_combination 2 * N * hz
  refine ⟨?_, (eq_of_complex_lem_233 (q * N * z) (by rw [e]; push_cast; ring)).trans aux_eq_lem_15405⟩
  conv_rhs => rw [← hN _ (nsmul_mem hl (2 * n)), eq_of_complex_lem_118, smul_smul,
    mul_comm N, aux_eq_lem_15463, e]
  rw [eq_of_complex_lem_233 (t := 0) (-(q * N * z)) (by push_cast; ring), aux_eq_lem_15405, one_smul, aux_eq_lem_8864]

theorem aux_lem_11241 (h : AuxNs5006 X.Ω X.lattice q F) (t : auxDef_12653 (Fin g)) :
    AuxNs5006 X.Ω X.lattice q (aux_decl_655 q (aux_sym_10426 t) F) := by
  obtain ⟨N, N₀, e⟩ := h.2
  obtain ⟨n, n₀, ht⟩ := X.aux_ne_zero_lem_470 t
  refine ⟨h.1.aux_decl_655 X.aux_sym_5808 _, 2 * n * N, by positivity, fun l hl => ?_⟩
  rw [eq_of_complex_lem_118, (AuxNs3983.aux_eq_lem_12385 e ht hl).2, one_smul,
    add_comm, ← aux_eq_lem_8864, (AuxNs3983.aux_eq_lem_12385 e ht hl).1]

private theorem aux_eq_lem_6246 (N₀ : N ≠ 0) (hN : ∀ l ∈ X.lattice,
    aux_decl_655 q (aux_sym_10426 (N • l)) F' = F')
    (c : AuxNs2310 σ.1 (X.action σ) F F') (n₀ : n ≠ 0) (ha : n • a ∈ X.lattice)
    (h : AuxNs3684 (X.action σ) (2 * n * N) a a') :
      σ.1 (F (aux_sym_10426 a)) = F' (aux_sym_10426 a') := by
  obtain ⟨m, m₀, e⟩ := c a
  have n₁ : 2 * n * N ≠ 0 := by positivity
  obtain ⟨x, hx⟩ := aux_lem_10226 (X := X) σ (mul_ne_zero n₁ m₀) a
  rw [e x (hx.mono (mul_ne_zero n₁ m₀) (dvd_mul_left _ _))]
  obtain ⟨l, hl, rfl⟩ := h.aux_lem_190 (hx.mono (mul_ne_zero n₁ m₀) (dvd_mul_right _ _)) n₁
  simpa [aux_decl_655, auxDef_850, aux_eq_lem_15405] using congrFun
    (AuxNs3983.aux_eq_lem_12385 hN (h.aux_mem_lem_30 n₁ ha) hl).1 0

theorem aux_eq_lem_2603 (h' : AuxNs3529 X.Ω X.lattice q F') (c : AuxNs2310 σ.1
    (X.action σ) F F') (n₀ : n ≠ 0)
    (ha : n • a ∈ X.lattice) (h : AuxNs3684 (X.action σ) (2 * n) a a') :
      σ.1 (F (aux_sym_10426 a)) = F' (aux_sym_10426 a') :=
  aux_eq_lem_6246 one_ne_zero (by simpa only [one_smul] using h'.2) c n₀ ha (by rwa [mul_one])

theorem aux_lem_21398 (N₀ : N ≠ 0) (hN : ∀ l ∈ X.lattice,
    aux_decl_655 q (aux_sym_10426 (N • l)) F' = F')
    (c : AuxNs2310 σ.1 (X.action σ) F F') (n₀ : n ≠ 0) (ht : n • t ∈ X.lattice)
    (h : AuxNs3684 (X.action σ) (2 * n * N) t t') :
      AuxNs2310 σ.1 (X.action σ) (aux_decl_655 q (aux_sym_10426 t) F)
      (aux_decl_655 q (aux_sym_10426 t') F') := by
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
  rw [← (AuxNs3983.aux_eq_lem_12385 hN (h.aux_mem_lem_30 n₁ ht) hl).1, ← e, aux_decl_655,
    aux_decl_655, map_mul, ← aux_eq_lem_8864, ← aux_eq_lem_8864,
    aux_eq_lem_6246 N₀ hN c (mul_ne_zero n₀ m₀) (by
      rw [smul_add]; exact add_mem ha' ht') (h'.add hx)]
  simpa [aux_eq_lem_6804, aux_eq_lem_9292, -nsmul_eq_mul] using Or.inl p

theorem aux_lem_28954 (h' : AuxNs3529 X.Ω X.lattice q F') (c : AuxNs2310 σ.1
    (X.action σ) F F')
    (n₀ : n ≠ 0) (ht : n • t ∈ X.lattice) (h : AuxNs3684 (X.action σ) (2 * n) t t') :
    AuxNs2310 σ.1 (X.action σ) (aux_decl_655 q (aux_sym_10426 t) F)
      (aux_decl_655 q (aux_sym_10426 t') F') :=
  aux_lem_21398 one_ne_zero (by simpa only [one_smul] using h'.2) c n₀ ht (by rwa [mul_one])

theorem aux_eq_lem_12720 (h' : AuxNs5006 X.Ω X.lattice q F')
    (h'' : AuxNs5006 X.Ω X.lattice q F'')
    (c : AuxNs2310 σ.1 (X.action σ) F F') (c' : AuxNs2310 σ.1 (X.action σ) F F'') :
      F' = F'' := by
  obtain ⟨N, N₀, e⟩ := h'.2
  obtain ⟨M, M₀, e'⟩ := h''.2
  rw [← sub_eq_zero, sub_eq_add_neg, ← neg_one_smul ℂ]
  refine aux_eq_zero_lem_960 X.aux_sym_5808 (h'.1.add (h''.1.smul _)) fun a' => ?_
  obtain ⟨n, n₀, ha⟩ := X.aux_ne_zero_lem_470 a'
  have n₁ : 2 * n * N * M ≠ 0 := by positivity
  obtain ⟨a, h, d⟩ := aux_mem_lem_1015 (X := X) σ n₁ a'
  simp [← aux_eq_lem_6246 N₀ e c n₀ (d n ha) (h.mono n₁ (dvd_mul_right _ _)),
    ← aux_eq_lem_6246 M₀ e' c' n₀ (d n ha) (h.mono n₁ ⟨N, by ring⟩)]

theorem aux_eq_lem_12338 (h' : AuxNs3529 X.Ω X.lattice q F')
    (h'' : AuxNs3529 X.Ω X.lattice q F'')
    (c : AuxNs2310 σ.1 (X.action σ) F F') (c' : AuxNs2310 σ.1 (X.action σ) F F'') :
      F' = F'' :=
  aux_eq_lem_12720 h'.aux_lem_17356 h''.aux_lem_17356 c c'

theorem aux_lem_26433 (h : AuxNs3529 X.Ω X.lattice q F)
    (h' : AuxNs5006 X.Ω X.lattice q F')
    (c : AuxNs2310 σ.1 (X.action σ) F F') : AuxNs3529 X.Ω X.lattice q F' := by
  obtain ⟨N, N₀, e⟩ := h'.2
  refine ⟨h'.1, fun l' hl => ?_⟩
  obtain ⟨l, m, d⟩ := aux_mem_lem_1015 (X := X) σ (n := 2 * 1 * N) (by positivity) l'
  have hl' := d 1 (by rwa [one_smul])
  have c' := aux_lem_21398 N₀ e c one_ne_zero hl' m
  rw [h.2 l (by rwa [one_smul] at hl')] at c'
  exact aux_eq_lem_12720 (aux_lem_11241 h' l') h' c' c

theorem aux_lem_13455 (h : AuxNs3529 X.Ω X.lattice q F) :
    AuxNs2310 (1 : Γ).1 (X.action 1) F F := fun a => by
  obtain ⟨n, n₀, ha⟩ := X.aux_ne_zero_lem_470 a
  refine ⟨2 * n * 1, by positivity, fun a' h' => ?_⟩
  obtain ⟨l, hl, rfl⟩ := AuxNs3684.aux_lem_190 (a' := a) (by rw [map_one]; rfl) h' (by positivity)
  simpa [aux_decl_655, auxDef_850, aux_eq_lem_15405] using congrFun
    (AuxNs3983.aux_eq_lem_12385 (N := 1) (by
      simpa only [one_smul] using h.2) ha hl).1.symm 0

theorem aux_lem_10261 (h' : AuxNs3529 X.Ω X.lattice q F')
    (h'' : AuxNs3529 X.Ω X.lattice q F'')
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

end

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix

variable {g k q r : ℕ} {F : auxDef_5114 (Fin g) → ℂ} {Γ : Subgroup (RingAut ℂ)}
    {X : AuxNs3983 g k Γ} {σ : Γ}

namespace AuxNs3983

variable (X σ q) in
def submoduleComplexDef_21 : Submodule ℂ (auxDef_5114 (Fin g) → ℂ) where
  carrier := {F | ∃ F', AuxNs5006 X.Ω X.lattice q F' ∧ AuxNs2310 σ.1 (X.action σ) F F'}
  add_mem' := fun ⟨_, h, c⟩ ⟨_, h', c'⟩ => ⟨_, h.add h', c.add c'⟩
  zero_mem' := ⟨0, AuxNs3529.aux_lem_17356 (matrixSubmoduleComplexDef_3 _ _ _).zero_mem, fun _ =>
    ⟨1, one_ne_zero, fun _ _ => map_zero _⟩⟩
  smul_mem' := fun z _ ⟨_, h, c⟩ => ⟨_, h.smul _, c.smul z⟩

theorem aux_mem_lem_301 (h : F ∈ X.submoduleComplexDef_21 q σ) (t : auxDef_12653 (Fin g)) :
    aux_decl_655 q (aux_sym_10426 t) F ∈ X.submoduleComplexDef_21 q σ := by
  obtain ⟨F', h, c⟩ := h
  obtain ⟨N, N₀, e⟩ := h.2
  obtain ⟨n, n₀, ht⟩ := X.aux_ne_zero_lem_470 t
  obtain ⟨t', m⟩ := aux_lem_10226 (X := X) σ (n := 2 * n * N) (by positivity) t
  exact ⟨_, aux_lem_11241 h t', aux_lem_21398 N₀ e c n₀ ht m⟩

private theorem aux_mem_lem_451 {s : ℕ} (h : F ∈ X.submoduleComplexDef_21 (s ^ 2) σ) (s₀ : s ≠ 0) (r : ℕ) :
    (fun x => F ((r / s : ℝ) • x)) ∈ X.submoduleComplexDef_21 (r ^ 2) σ := by
  obtain ⟨F', h, c⟩ := h
  exact ⟨_, h.aux_sym_226 r s₀ (by push_cast; field_simp), c.aux_sym_226 r s₀⟩

theorem aux_mem_lem_787 (σ : Γ) (r : ℕ) (t : auxDef_12653 (Fin g)) :
    aux_sym_167 X.Ω r t ∈ X.submoduleComplexDef_21 (r ^ 2) σ := by
  obtain ⟨s, s₀, F, F₀, F', h, h', c⟩ := X.conjugate σ
  have s₁ : 2 * s ≠ 0 := by positivity
  have m := aux_mem_lem_451 ⟨F', h'.aux_lem_17356, c⟩ s₀ (2 * s)
  rw [Nat.cast_mul, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 s₀)] at m
  have e : (((2 * s) ^ 2 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) ^ 2 * (s ^ 2 : ℕ) := by push_cast; ring
  obtain ⟨z, -, sum, part⟩ :=
    sum_lem_116 (X := X) (F := fun x => F (((2 : ℕ) : ℝ) • x)) s₁ (even_two_mul s)
    ⟨e ▸ aux_lem_1884 h.1 _, fun l hl => by
      rw [e, eq_of_complex_lem_1029, ← aux_eq_lem_14763, h.2 _ (nsmul_mem hl 2)]⟩
  obtain ⟨b, hb⟩ : ∃ b, z b ≠ 0 := by
    by_contra! o
    refine F₀ (funext fun x => ?_)
    simpa [o] using congrFun sum ((2 : ℝ)⁻¹ • x)
  obtain ⟨u, hu⟩ := part b
  have k₀ := X.ne_zero
  have m₁ : aux_sym_167 X.Ω (2 * s) (auxDef_8180 b) ∈ X.submoduleComplexDef_21 ((2 * s) ^ 2) σ := by
    rw [← Submodule.smul_mem_iff _ hb, ← Submodule.smul_mem_iff _
      (Nat.cast_ne_zero.2 (by positivity) : (((2 * s * k) ^ (2 * g) : ℕ) : ℂ) ≠ 0),
        Nat.cast_smul_eq_nsmul, hu]
    exact Submodule.sum_mem _ fun l _ =>
      Submodule.smul_mem _ _ (AuxNs3983.aux_mem_lem_301 m _)
  have m₂ := AuxNs3983.aux_mem_lem_301 m₁
    (((2 * s : ℕ) : ℚ)⁻¹ • (t - auxDef_8180 b))
  rw [aux_lem_17398, Submodule.smul_mem_iff _ (ne_zero_of_complex_lem_14 _), aux_eq_lem_4417 s₁,
    sub_add_cancel] at m₂
  convert aux_mem_lem_451 m₂ s₁ r using 2 with x
  rw [aux_sym_167, aux_sym_167, smul_smul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 s₁)]

theorem aux_lem_28993 (σ : Γ) (r₀ : r ≠ 0) (hr : Even r) (h : AuxNs3529 X.Ω X.lattice
    (r ^ 2) F) :
    ∃ F', AuxNs3529 X.Ω X.lattice (r ^ 2) F' ∧ AuxNs2310 σ.1 (X.action σ) F F' := by
  obtain ⟨z, -, sum, -⟩ := sum_lem_116 r₀ hr h
  obtain ⟨F', h', c⟩ : F ∈ X.submoduleComplexDef_21 (r ^ 2) σ :=
    sum ▸ Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (aux_mem_lem_787 σ r _)
  exact ⟨F', aux_lem_26433 h h' c, c⟩

variable (X) in
theorem complex_eq_lem_703 (r₀ : r ≠ 0) (hr : Even r) :
    ∃ ρ : Γ →* AddMonoid.End (matrixSubmoduleComplexDef_3 X.Ω X.lattice (r ^ 2)),
      (∀ σ F, AuxNs2310 σ.1 (X.action σ) F.1 (ρ σ F).1) ∧ ∀ σ (c : ℂ) F,
        ρ σ (c • F) = σ.1 c • ρ σ F := by
  have key (σ : Γ) (F : matrixSubmoduleComplexDef_3 X.Ω X.lattice (r ^ 2)) : ∃ F' : matrixSubmoduleComplexDef_3 X.Ω X.lattice (r ^ 2),
      AuxNs2310 σ.1 (X.action σ) F.1 F'.1 :=
        (aux_lem_28993 σ r₀ hr F.2).elim fun F' h => ⟨⟨F', h.1⟩, h.2⟩
  choose f hf using key
  have unique (σ) (F F' : matrixSubmoduleComplexDef_3 X.Ω X.lattice (r ^ 2)) (c : AuxNs2310 σ.1
    (X.action σ) F.1 F'.1) :
      f σ F = F' := Subtype.ext (aux_eq_lem_12338 (f σ F).2 F'.2 (hf σ F) c)
  exact ⟨⟨⟨fun σ => AddMonoidHom.mk' (f σ) fun F G => unique σ _ _ ((hf σ F).add (hf σ G)),
    AddMonoidHom.ext fun F => unique 1 F F (aux_lem_13455 F.2)⟩, fun τ σ =>
      AddMonoidHom.ext fun F =>
      unique (τ * σ) F (f τ (f σ F)) (aux_lem_10261 (f σ F).2 (f τ _).2 (hf σ F) (hf τ _))⟩, hf,
    fun σ c F => unique σ _ _ ((hf σ F).smul c)⟩

theorem complex_ne_zero_lem_31 (r₀ : r ≠ 0) (hr : Even r)
    (fix : ∀ y, (2 * (r ^ 2 * k ^ 2) ^ 2) • y = 0 → X.action σ y = y) :
      ∃ d : ℂ, d ≠ 0 ∧ ∀ t, auxDef_12758 X.lattice r t →
      AuxNs2310 σ.1 (X.action σ) (aux_sym_167 X.Ω r t) (d • aux_sym_167 X.Ω r t) := by
  have k₀ := X.ne_zero
  have n₀ : r ^ 2 * k ^ 2 ≠ 0 := by positivity
  obtain ⟨F, h, c⟩ := aux_lem_28993 σ r₀ hr
    (aux_lem_9695 (X := X) (t := 0) hr fun _ _ => ⟨0, by simp [auxDef_2073]⟩)
  have move (a) (ha : (r ^ 2 * k ^ 2) • a ∈ X.lattice) := aux_lem_28954 (t' :=
    a) h c n₀ ha (fix _ (by
    rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, sq, mul_left_comm, mul_smul,
      aux_eq_lem_4417 (mul_ne_zero two_ne_zero n₀)]))
  obtain ⟨d, rfl⟩ := complex_eq_lem_74 X.aux_sym_5808 r₀ h.1 fun a ha => by
    have c' := move a (aux_mem_lem_2785 (m := k * r) (by
      rw [mul_smul]; exact X.exponent _ ha) ⟨k * r, by ring⟩)
    obtain ⟨l, hl⟩ := aux_iff_lem_994.1 ha
    have e : (((r • a).1 ⬝ᵥ (r • a).2 : ℚ) : ℂ) = (l.1 ⬝ᵥ l.2 : ℤ) := by
      simp [hl, auxDef_9362, dotProduct]
    rw [aux_lem_25981 X.aux_sym_5808 ha, show auxDef_2073 0 (r • a) = 0 by
      simp [auxDef_2073], mul_zero, add_zero, e, aux_eq_lem_11303] at c'
    rw [e, aux_eq_lem_11303]
    exact aux_eq_lem_12720 (aux_lem_11241 h.aux_lem_17356 a)
      (h.aux_lem_17356.smul _) c'
      (by simpa only [map_zpow₀, map_neg, map_one] using c.smul ((-1) ^ (l.1 ⬝ᵥ l.2)))
  refine ⟨d, fun o => aux_ne_zero_lem_674 X.aux_sym_5808 r₀ 0 (aux_eq_zero_lem_960 X.aux_sym_5808
    (aux_lem_9695 (X := X) (t := 0) hr fun _ _ => ⟨0, by simp [auxDef_2073]⟩).1 fun a =>
      ?_), fun t ht => ?_⟩
  · obtain ⟨n, n₁, e⟩ := c a
    obtain ⟨a', m⟩ := aux_lem_10226 (X := X) σ n₁ a
    simpa [o] using e a' m
  · have mem : (r * k) • t ∈ auxDef_6338 _ :=
      aux_mem_lem_899 fun l hl => (ht _ (X.exponent l hl)).elim fun z hz =>
      ⟨-z, by rw [aux_eq_lem_15781, aux_eq_lem_9292, Int.cast_neg, ← hz, aux_eq_lem_7463, Nat.cast_mul,
        mul_assoc]⟩
    have c' := move ((r : ℚ)⁻¹ • t) (by
      rw [show r ^ 2 * k ^ 2 = k * (r * k) * r by ring, mul_smul, aux_eq_lem_4417 r₀, mul_smul]
      exact X.exponent _ mem)
    have e : aux_decl_655 (r ^ 2 : ℕ) (aux_sym_10426 ((r : ℚ)⁻¹ • t))
      (aux_sym_167 X.Ω r 0) = aux_sym_167 X.Ω r t := by
      rw [aux_lem_17398, aux_eq_lem_4417 r₀, add_zero, show auxDef_2073 0 t = 0 by
        simp [auxDef_2073], Rat.cast_zero, aux_eq_lem_15405,
        one_smul]
    rw [← e]
    convert c' using 1
    funext x
    simp only [aux_decl_655, Pi.smul_apply, smul_eq_mul, mul_left_comm]

end AuxNs3983

end AuxNs4304

end
