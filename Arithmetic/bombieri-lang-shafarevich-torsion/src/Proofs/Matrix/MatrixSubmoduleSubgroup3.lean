import Proofs.Matrix.MatrixSubgroupComplex6

namespace AuxNs4304

open AuxNs2092.K aux_sym_1701 Matrix

variable {g k q r : ℕ} {F : V (Fin g) → ℂ} {Γ : Subgroup (RingAut ℂ)} {X : AuxNs3983 g k Γ} {σ : Γ}

namespace AuxNs3983

variable (X σ q) in
def submoduleComplexDef_21 : Submodule ℂ (V (Fin g) → ℂ) where
  carrier := {F | ∃ F', AuxNs5006 X.Ω X.lattice q F' ∧ AuxNs2310 σ.1 (X.action σ) F F'}
  add_mem' := fun ⟨_, h, c⟩ ⟨_, h', c'⟩ => ⟨_, h.add h', c.add c'⟩
  zero_mem' := ⟨0, AuxNs3529.aux_lem_17356 (matrixSubmoduleComplexDef_3 _ _ _).zero_mem, fun _ => ⟨1, one_ne_zero, fun _ _ => map_zero _⟩⟩
  smul_mem' := fun z _ ⟨_, h, c⟩ => ⟨_, h.smul _, c.smul z⟩

theorem aux_mem_lem_370 (h : F ∈ X.submoduleComplexDef_21 q σ) (t : aux_sym_9092 (Fin g)) : aux_sym_79 q (aux_sym_152 t) F ∈ X.submoduleComplexDef_21 q σ := by
  obtain ⟨F', h, c⟩ := h
  obtain ⟨N, N₀, e⟩ := h.2
  obtain ⟨n, n₀, ht⟩ := X.aux_ne_zero_lem_470 t
  obtain ⟨t', m⟩ := aux_lem_10226 (X := X) σ (n := 2 * n * N) (by positivity) t
  exact ⟨_, aux_lem_11241 h t', aux_lem_21398 N₀ e c n₀ ht m⟩

theorem aux_mem_lem_451 {s : ℕ} (h : F ∈ X.submoduleComplexDef_21 (s ^ 2) σ) (s₀ : s ≠ 0) (r : ℕ) :
    (fun x => F ((r / s : ℝ) • x)) ∈ X.submoduleComplexDef_21 (r ^ 2) σ := by
  obtain ⟨F', h, c⟩ := h
  exact ⟨_, h.aux_sym_226 r s₀ (by push_cast; field_simp), c.aux_sym_226 r s₀⟩

theorem aux_mem_lem_787 (σ : Γ) (r : ℕ) (t : aux_sym_9092 (Fin g)) : aux_sym_167 X.Ω r t ∈ X.submoduleComplexDef_21 (r ^ 2) σ := by
  obtain ⟨s, s₀, F, F₀, F', h, h', c⟩ := X.conjugate σ
  have s₁ : 2 * s ≠ 0 := by positivity
  have m := aux_mem_lem_451 ⟨F', h'.aux_lem_17356, c⟩ s₀ (2 * s)
  rw [Nat.cast_mul, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 s₀)] at m
  have e : (((2 * s) ^ 2 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) ^ 2 * (s ^ 2 : ℕ) := by push_cast; ring
  obtain ⟨z, -, sum, part⟩ := sum_lem_116 (X := X) (F := fun x => F (((2 : ℕ) : ℝ) • x)) s₁ (even_two_mul s)
    ⟨e ▸ aux_lem_1884 h.1 _, fun l hl => by rw [e, eq_of_complex_lem_800, ← aux_eq_lem_14763, h.2 _ (nsmul_mem hl 2)]⟩
  obtain ⟨b, hb⟩ : ∃ b, z b ≠ 0 := by
    by_contra! o
    refine F₀ (funext fun x => ?_)
    simpa [o] using congrFun sum ((2 : ℝ)⁻¹ • x)
  obtain ⟨u, hu⟩ := part b
  have k₀ := X.ne_zero
  have m₁ : aux_sym_167 X.Ω (2 * s) (aux_sym_9366 b) ∈ X.submoduleComplexDef_21 ((2 * s) ^ 2) σ := by
    rw [← Submodule.smul_mem_iff _ hb, ← Submodule.smul_mem_iff _
      (Nat.cast_ne_zero.2 (by positivity) : (((2 * s * k) ^ (2 * g) : ℕ) : ℂ) ≠ 0), Nat.cast_smul_eq_nsmul, hu]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (aux_mem_lem_370 m _)
  have m₂ := aux_mem_lem_370 m₁ (((2 * s : ℕ) : ℚ)⁻¹ • (t - aux_sym_9366 b))
  rw [aux_lem_8204, Submodule.smul_mem_iff _ (aux_sym_6445.aux_ne_zero_lem_866 _), aux_eq_lem_4417 s₁, sub_add_cancel] at m₂
  convert aux_mem_lem_451 m₂ s₁ r using 2 with x
  rw [aux_sym_167, aux_sym_167, smul_smul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 s₁)]

theorem aux_lem_28993 (σ : Γ) (r₀ : r ≠ 0) (hr : Even r) (h : AuxNs3529 X.Ω X.lattice (r ^ 2) F) :
    ∃ F', AuxNs3529 X.Ω X.lattice (r ^ 2) F' ∧ AuxNs2310 σ.1 (X.action σ) F F' := by
  obtain ⟨z, -, sum, -⟩ := sum_lem_116 r₀ hr h
  obtain ⟨F', h', c⟩ : F ∈ X.submoduleComplexDef_21 (r ^ 2) σ :=
    sum ▸ Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (aux_mem_lem_787 σ r _)
  exact ⟨F', aux_lem_26433 h h' c, c⟩

variable (X) in
theorem complex_eq_lem_703 (r₀ : r ≠ 0) (hr : Even r) :
    ∃ ρ : Γ →* AddMonoid.End (matrixSubmoduleComplexDef_3 X.Ω X.lattice (r ^ 2)),
      (∀ σ F, AuxNs2310 σ.1 (X.action σ) F.1 (ρ σ F).1) ∧ ∀ σ (c : ℂ) F, ρ σ (c • F) = σ.1 c • ρ σ F := by
  have key (σ : Γ) (F : matrixSubmoduleComplexDef_3 X.Ω X.lattice (r ^ 2)) : ∃ F' : matrixSubmoduleComplexDef_3 X.Ω X.lattice (r ^ 2),
      AuxNs2310 σ.1 (X.action σ) F.1 F'.1 := (aux_lem_28993 σ r₀ hr F.2).elim fun F' h => ⟨⟨F', h.1⟩, h.2⟩
  choose f hf using key
  have unique (σ) (F F' : matrixSubmoduleComplexDef_3 X.Ω X.lattice (r ^ 2)) (c : AuxNs2310 σ.1 (X.action σ) F.1 F'.1) :
      f σ F = F' := Subtype.ext (aux_eq_lem_12338 (f σ F).2 F'.2 (hf σ F) c)
  exact ⟨⟨⟨fun σ => AddMonoidHom.mk' (f σ) fun F G => unique σ _ _ ((hf σ F).add (hf σ G)),
    AddMonoidHom.ext fun F => unique 1 F F (aux_lem_13455 F.2)⟩, fun τ σ => AddMonoidHom.ext fun F =>
      unique (τ * σ) F (f τ (f σ F)) (aux_lem_10261 (f σ F).2 (f τ _).2 (hf σ F) (hf τ _))⟩, hf,
    fun σ c F => unique σ _ _ ((hf σ F).smul c)⟩

theorem complex_ne_zero_lem_31 (r₀ : r ≠ 0) (hr : Even r)
    (fix : ∀ y, (2 * (r ^ 2 * k ^ 2) ^ 2) • y = 0 → X.action σ y = y) : ∃ d : ℂ, d ≠ 0 ∧ ∀ t, auxDef_12758 X.lattice r t →
      AuxNs2310 σ.1 (X.action σ) (aux_sym_167 X.Ω r t) (d • aux_sym_167 X.Ω r t) := by
  have k₀ := X.ne_zero
  have n₀ : r ^ 2 * k ^ 2 ≠ 0 := by positivity
  obtain ⟨F, h, c⟩ := aux_lem_28993 σ r₀ hr
    (aux_lem_9695 (X := X) (t := 0) hr fun _ _ => ⟨0, by simp [aux_sym_4960]⟩)
  have move (a) (ha : (r ^ 2 * k ^ 2) • a ∈ X.lattice) := aux_lem_28954 (t' := a) h c n₀ ha (fix _ (by
    rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, sq, mul_left_comm, mul_smul,
      aux_eq_lem_4417 (mul_ne_zero two_ne_zero n₀)]))
  obtain ⟨d, rfl⟩ := complex_eq_lem_74 X.aux_sym_5808 r₀ h.1 fun a ha => by
    have c' := move a (aux_mem_lem_2785 (m := k * r) (by rw [mul_smul]; exact X.exponent _ ha) ⟨k * r, by ring⟩)
    obtain ⟨l, hl⟩ := aux_iff_lem_994.1 ha
    have e : (((r • a).1 ⬝ᵥ (r • a).2 : ℚ) : ℂ) = (l.1 ⬝ᵥ l.2 : ℤ) := by simp [hl, auxDef_9362, dotProduct]
    rw [aux_lem_2483 X.aux_sym_5808 ha, show aux_sym_4960 0 (r • a) = 0 by simp [aux_sym_4960], mul_zero, add_zero, e, aux_sym_6445.aux_lem_5761] at c'
    rw [e, aux_sym_6445.aux_lem_5761]
    exact aux_eq_lem_12720 (aux_lem_11241 h.aux_lem_17356 a) (h.aux_lem_17356.smul _) c'
      (by simpa only [map_zpow₀, map_neg, map_one] using c.smul ((-1) ^ (l.1 ⬝ᵥ l.2)))
  refine ⟨d, fun o => aux_ne_zero_lem_674 X.aux_sym_5808 r₀ 0 (aux_eq_zero_lem_960 X.aux_sym_5808
    (aux_lem_9695 (X := X) (t := 0) hr fun _ _ => ⟨0, by simp [aux_sym_4960]⟩).1 fun a => ?_), fun t ht => ?_⟩
  · obtain ⟨n, n₁, e⟩ := c a
    obtain ⟨a', m⟩ := aux_lem_10226 (X := X) σ n₁ a
    simpa [o] using e a' m
  · have mem : (r * k) • t ∈ AuxStruct291 _ := aux_mem_lem_899 fun l hl => (ht _ (X.exponent l hl)).elim fun z hz =>
      ⟨-z, by rw [aux_eq_lem_15781, aux_eq_lem_9292, Int.cast_neg, ← hz, aux_eq_lem_7463, Nat.cast_mul, mul_assoc]⟩
    have c' := move ((r : ℚ)⁻¹ • t) (by
      rw [show r ^ 2 * k ^ 2 = k * (r * k) * r by ring, mul_smul, aux_eq_lem_4417 r₀, mul_smul]
      exact X.exponent _ mem)
    have e : aux_sym_79 (r ^ 2 : ℕ) (aux_sym_152 ((r : ℚ)⁻¹ • t)) (aux_sym_167 X.Ω r 0) = aux_sym_167 X.Ω r t := by
      rw [aux_lem_8204, aux_eq_lem_4417 r₀, add_zero, show aux_sym_4960 0 t = 0 by simp [aux_sym_4960], Rat.cast_zero, aux_sym_6445.aux_eq_lem_5043,
        one_smul]
    rw [← e]
    convert c' using 1
    funext x
    simp only [aux_sym_79, Pi.smul_apply, smul_eq_mul, mul_left_comm]

end AuxNs3983

end AuxNs4304
