import Proofs.Matrix.MatrixLinearMapRingHomIff2
import Proofs.Matrix.MatrixLinearMapRingHom
import Proofs.Matrix.MatrixLinearMapComplex10

namespace aux_sym_9917.J

open Matrix AuxNs1944 aux_sym_2950 aux_sym_2950.T aux_sym_1701 AuxNs2092.K Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ} {M : AuxStruct297}
  {e : aux_sym_4014 →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (V (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × V (Fin g))}
variable {Ω' : Matrix (Fin g) (Fin g) ℂ} {F : V (Fin g) → ℂ}

theorem aux_ne_zero_lem_986 {a : V (Fin g)} (h : IsRat a) : ∃ m : ℕ, m ≠ 0 ∧ m • a ∈ aux_sym_5109 g :=
  let ⟨m, l, a, b⟩ := h
  ⟨m, a, MatrixLinearMapNs2.aux_sym_9014.2 ⟨l, by rw [← b, Nat.cast_smul_eq_nsmul]⟩⟩

theorem complex_ne_zero_lem_24 (s : aux_sym_4990 Ω) (σ : RingAut ℂ) : ∃ (Ω' : _) (F : V (Fin g) → ℂ), aux_sym_4990 Ω' ∧
    aux_sym_8435 Ω' 1 F ∧ (∀ l ∈ aux_sym_5109 g, ∀ x, F (x + 4 • l) = ex (4 * sym x l) * F x) ∧
    (∃ x, IsRat x ∧ F x ≠ 0) ∧ ∀ n, n ≠ 0 → ∃ U, matrixLinearMapComplexDef_3 Ω σ F n U := by
  obtain ⟨Ω', F, Γ, s', h, p, z, k⟩ := complex_ne_zero_lem_33 s σ
  obtain ⟨a, a1, a2⟩ := aux_lem_20540.exists_mem_open (isOpen_ne_fun s.aux_sym_5811.continuous_lem_6
    (continuous_const (y := 0))) (Function.ne_iff.1 s.aux_ne_zero_lem_255)
  obtain ⟨m, m0, hm⟩ := aux_ne_zero_lem_986 a1
  have aux_sym_1403 : ∀ {n : ℕ} (k : ℕ) {a}, n • a ∈ aux_sym_5109 g → (k * n) • a ∈ aux_sym_5109 g := fun k a e => by
    rw [mul_smul]
    exact nsmul_mem e k
  obtain ⟨U₀, d₀, ⟨u1, -, aux_sym_8753⟩, aux_sym_10939⟩ := k (m * (4 * m)) (by positivity)
  have e0 := (aux_sym_8753 a (by rw [mul_comm]; exact aux_sym_1403 _ hm)).1
  have ne : (d₀ • F) (U₀ a) ≠ 0 := e0 ▸ (map_ne_zero σ).2 a2
  refine ⟨Ω', d₀ • F, s', h.smul _, fun l hl x => by simp only [Pi.smul_apply, p l hl, smul_eq_mul]; ring,
    ⟨_, (MatrixLinearMapNs2.aux_sym_9014.1 (u1 _ hm)).elim fun l e => ⟨m, l, m0, by
      rw [e, map_nsmul, Nat.cast_smul_eq_nsmul]⟩, ne⟩, fun n n0 => ?_⟩
  obtain ⟨U, d, ⟨v1, v2, v3⟩, aux_sym_5719⟩ := k (n * (m * (4 * m))) (by positivity)
  obtain ⟨c, rfl⟩ : ∃ c, a = (4 * m) • c := ⟨_, (aux_eq_lem_15454 (by omega) a).symm⟩
  rw [← mul_smul] at hm
  have l1 := z (U c - U₀ c) (by simpa using sub_mem (aux_sym_5719 c (aux_sym_1403 n hm)) (aux_sym_10939 c hm))
  have e1 := (v3 ((4 * m) • c) (aux_sym_1403 n (by
    rw [smul_comm]; exact nsmul_mem hm _))).1
  obtain ⟨i, hi⟩ := aux_eq_lem_10124 (u1 _ hm) l1
  rw [show U ((4 * m) • c) = U₀ ((4 * m) • c) + 4 • m • (U c - U₀ c) by
    rw [map_nsmul, map_nsmul, ← mul_smul, smul_sub, add_sub_cancel], e0, Pi.smul_apply,
    Pi.smul_apply, p _ (nsmul_mem l1 m), aux_sym_6445.eq_of_complex_lem_13 (t := 0) (2 * i) (by
      rw [mul_smul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, aux_sym_6445.aux_eq_lem_6377] at hi
      rw [← Nat.cast_smul_eq_nsmul ℝ m, aux_sym_6445.aux_eq_lem_9227, hi]
      push_cast
      ring), aux_sym_6445.aux_eq_lem_5043, one_mul] at e1
  obtain rfl : d₀ = d := mul_right_cancel₀ (right_ne_zero_of_mul ne) e1
  have aux_sym_6072 : ∀ {a}, n • a ∈ aux_sym_5109 g → (n * (m * (4 * m))) • a ∈ aux_sym_5109 g := fun e => by
    rw [mul_comm]
    exact aux_sym_1403 _ e
  refine ⟨U, v1, fun x hx => ?_, fun a ha => ⟨(v3 a (aux_sym_6072 ha)).1, fun b hb =>
    (v3 a (aux_sym_6072 ha)).2 b (aux_sym_6072 hb)⟩⟩
  obtain ⟨l, aux_sym_8407, y, aux_sym_6691, e⟩ := v2 x hx
  exact ⟨l, aux_sym_8407, _, nsmul_mem aux_sym_6691 (m * (4 * m)), by rw [e, smul_smul, mul_assoc 4 n]⟩

theorem complex_eq_lem_294 (s : aux_sym_4990 Ω) (p : ∀ l ∈ aux_sym_5109 g, ∀ x, F (x + 4 • l) = ex (4 * sym x l) * F x)
    {n : ℕ} (hn : n ≠ 0) {U} (h : matrixLinearMapComplexDef_3 Ω σ F n U) {b} (hb : b ∈ aux_sym_5109 g) :
    ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ x, n • x ∈ aux_sym_5109 g → aux_sym_79 1 b F x = ε * F x := by
  obtain ⟨u1, aux_sym_8753, aux_sym_10939⟩ := h
  obtain ⟨l, a1, l₂, a2, rfl⟩ := aux_sym_8753 b hb
  obtain ⟨k, rfl⟩ := MatrixLinearMapNs2.aux_sym_9014.1 a1
  refine ⟨(-1) ^ (k.1 ⬝ᵥ k.2), by rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul]; simp,
    fun x hx => ?_⟩
  obtain ⟨a, a3, l₁, aux_sym_6438, e⟩ := aux_sym_8753 _ hx
  obtain ⟨a, rfl⟩ : ∃ c, a = n • c := ⟨_, (aux_eq_lem_15454 hn a).symm⟩
  obtain rfl : x = U a + 4 • l₁ := nsmul_right_injective hn (by
    simp only [e, smul_add, map_nsmul, smul_smul, mul_comm])
  have c1 := congrArg σ (congrFun (s.complex_eq_lem_402 k) a)
  rw [aux_sym_79, Pi.smul_apply, smul_eq_mul, map_mul, map_mul, Complex.ofReal_one, one_mul, (aux_sym_10939 a a3).1,
    (aux_sym_10939 _ (nsmul_mem a1 n)).2 a a3, (aux_sym_10939 _ (by
      rw [smul_add]; exact add_mem a3 (nsmul_mem a1 n))).1, map_add, map_zpow₀, map_neg,
    map_one] at c1
  have m := u1 _ a1
  have aux_sym_1112 := nsmul_mem a2 n
  rw [mul_smul]
  generalize U (aux_sym_5846 k) = β, U a = y, n • l₂ = l₃ at c1 m aux_sym_1112 ⊢
  obtain ⟨i, hi⟩ := aux_eq_lem_10124 m aux_sym_6438
  obtain ⟨j, hj⟩ := aux_eq_lem_10124 m aux_sym_1112
  obtain ⟨o, ho⟩ := aux_eq_lem_10124 aux_sym_1112 aux_sym_6438
  rw [aux_sym_79, add_add_add_comm, ← smul_add, p _ (add_mem aux_sym_6438 aux_sym_1112), p _ aux_sym_6438, mul_left_comm ((-1) ^ _), ← c1,
    ← mul_assoc, ← mul_assoc, ← aux_sym_6445.aux_lem_32162, ← aux_sym_6445.aux_lem_32162]
  congr 1
  refine aux_sym_6445.eq_of_complex_lem_13 (4 * i + 2 * j + 8 * o) ?_
  simp only [← Nat.cast_smul_eq_nsmul ℝ, aux_sym_6445.aux_eq_lem_12285, aux_sym_6445.aux_eq_lem_11325, aux_sym_6445.aux_eq_lem_6377,
    aux_sym_6445.aux_eq_lem_9227, hi, hj, ho, aux_sym_6445.aux_eq_lem_2536 (a := l₃) (b := y)]
  push_cast
  ring

theorem linear_map_ne_zero_of_complex_lem_3 (h : aux_sym_4990 Ω) (σ : RingAut ℂ) : ∃ Ω' F, aux_sym_4990 Ω' ∧ aux_sym_4509 Ω' (AuxStruct291 _) F ∧ ∀ N : ℕ, N ≠ 0 →
    ∃ U : aux_sym_9092 (Fin g) →ₗ[ℚ] aux_sym_9092 (Fin g), (∀ l ∈ AuxStruct291 _, U l ∈ AuxStruct291 _) ∧ ∀ a, N • a ∈ AuxStruct291 _ →
      σ (aux_sym_4578 Ω (aux_sym_152 a)) = F (aux_sym_152 (U a)) ∧
        ∀ b, N • b ∈ AuxStruct291 _ → σ (ex (aux_sym_4960 a b : ℚ)) = ex (aux_sym_4960 (U a) (U b) : ℚ) := by
  obtain ⟨Ω', F, s, h1, p, ⟨x, x1, aux_sym_9368⟩, k⟩ := complex_ne_zero_lem_24 h σ
  refine ⟨Ω', F, s, ⟨h1, fun b hb => ?_⟩, fun N hN => ?_⟩
  · obtain ⟨m, m0, hm⟩ := aux_ne_zero_lem_986 x1
    refine ⟨aux_sym_79 1 (aux_sym_152 b) F x / F x, ?_, ?_⟩
    · obtain ⟨U, hU⟩ := k m m0
      obtain ⟨ε, e1, e2⟩ := complex_eq_lem_294 h p m0 hU (aux_iff_lem_2033.2 hb)
      rwa [e2 x hm, mul_div_cancel_right₀ _ aux_sym_9368]
    · refine Continuous.ext_on aux_lem_20540 (h1.aux_sym_79 s _).continuous_lem_6 (h1.smul _).continuous_lem_6
        fun y hy => ?_
      obtain ⟨n, n0, hn⟩ := aux_ne_zero_lem_986 hy
      obtain ⟨U, hU⟩ := k (m * n) (by positivity)
      obtain ⟨ε, -, e2⟩ := complex_eq_lem_294 h p (by positivity) hU (aux_iff_lem_2033.2 hb)
      rw [e2 x (by rw [mul_comm, mul_smul]; exact nsmul_mem hm _), mul_div_cancel_right₀ _ aux_sym_9368]
      exact e2 y (by rw [mul_smul]; exact nsmul_mem hn _)
  · obtain ⟨U, u1, -, aux_sym_8753⟩ := k N hN
    obtain ⟨U', v1, v2⟩ := linear_map_eq_lem_45 u1
    have e : ∀ a b : aux_sym_9092 (Fin g), ((aux_sym_4960 a b : ℚ) : ℂ) = (sym (aux_sym_152 a) (aux_sym_152 b) : ℝ) := fun a b => by
      simp [sym, aux_sym_4960, aux_sym_152, dotProduct]
    exact ⟨U', v2, fun a ha => ⟨v1 a ▸ (aux_sym_8753 _ (aux_iff_lem_1845.2 ha)).1, fun b hb => by
      rw [e, e, v1, v1, (aux_sym_8753 _ (aux_iff_lem_1845.2 ha)).2 _ (aux_iff_lem_1845.2 hb)]⟩⟩

theorem aux_lem_10240 {c E θ} {Φ : AuxNs181 M →* AddMonoid.End (aux_sym_9092 (Fin g) ⧸ AuxStruct291 (Fin g))} (h : aux_sym_6412 e Ω c E θ)
    (hc : c ≠ 0) (k : aux_sym_9593 E θ Φ)
    (u : ∃ m, ∀ g : AuxNs181 M, ringHomPrimeDef_5 m g.1 → ∀ (j : ℕ) y, 2 ^ j • y = 0 → Φ g y = y) :
    aux_sym_3574 E θ Φ := by
  refine ⟨fun r hr => AuxNs5024.aux_lem_51 e.injective (RingHom.id _) hc (by
    simpa only [h.ex, ← h.aux_sym_5344] using aux_lem_20576 h.sg (r := r) (by omega)), k.law, k.cont, u,
    fun e' => ?_⟩
  have : Countable aux_sym_4014 := Cardinal.mk_le_aleph0_iff.1 (by
    have : Algebra.IsAlgebraic ℚ aux_sym_4014 := AlgebraicClosure.isAlgebraic ℚ
    exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ aux_sym_4014).trans (by simp))
  obtain ⟨σ, hσ⟩ := aux_eq_lem_4319 e e'
  obtain ⟨Ω', F, s, ⟨f1, f2⟩, aux_sym_2616⟩ := linear_map_ne_zero_of_complex_lem_3 h.sg σ
  refine ⟨Ω', (σ c)⁻¹ • F, s, ⟨f1.smul _, fun b hb => (f2 b hb).imp fun ε q => ⟨q.1, funext fun a => by
    have := congrFun q.2 a
    simp only [aux_sym_79, Pi.smul_apply, smul_eq_mul] at this ⊢
    linear_combination (σ c)⁻¹ * this⟩⟩, fun N hN => (aux_sym_2616 N hN).imp fun U q => ⟨q.1, fun a ha =>
      ⟨?_, fun b hb => by rw [← hσ, h.ex, (q.2 a ha).2 b hb]⟩⟩⟩
  rw [Pi.smul_apply, ← (q.2 a ha).1, h.aux_sym_5344, map_mul, hσ, smul_eq_mul,
    inv_mul_cancel_left₀ ((map_ne_zero σ).2 hc)]

end aux_sym_9917.J
