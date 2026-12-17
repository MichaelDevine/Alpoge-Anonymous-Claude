import Proofs.MvPolynomial.MvpolyPolyMatrix7
import Proofs.Polynomial.PolyMatrixDet9

set_option autoImplicit false
noncomputable section
namespace aux_sym_3620.aux_sym_7322
open Matrix Finset aux_sym_2859.N MvPolynomial

theorem aux_sym_196 (q C : ℤ) {k : ℕ} (hk : k ≠ 0) :
    ∃ r : ℤ, r ∣ q ∧ q ∣ C * r ^ k ∧ ∀ t, q ∣ C * t ^ k → r ∣ t := by
  let I : Ideal ℤ :=
    { carrier := {t | q ∣ C * t ^ k}
      add_mem' := fun {a b} ha hb => by
        obtain ⟨g, a', b', hab, rfl, rfl⟩ : ∃ g a' b' : ℤ, IsCoprime a' b' ∧ a = g * a' ∧ b = g * b' := by
          obtain ⟨a', b', h1, h2, h3⟩ := extract_gcd a b
          exact ⟨_, a', b', (gcd_isUnit_iff _ _).1 h3, h1, h2⟩
        obtain ⟨x, y, e⟩ := hab.pow (m := k) (n := k)
        have : q ∣ C * g ^ k := by
          convert dvd_add (Dvd.dvd.mul_left ha x) (Dvd.dvd.mul_left hb y) using 1
          rw [mul_pow, mul_pow]; linear_combination -C * g ^ k * e
        show q ∣ _
        rw [← mul_add, mul_pow, ← mul_assoc]; exact this.mul_right _
      zero_mem' := by simp [hk]
      smul_mem' := fun c a ha => by
        show q ∣ _
        rw [smul_eq_mul, mul_pow, mul_left_comm]; exact Dvd.dvd.mul_left ha _ }
  refine ⟨Submodule.IsPrincipal.generator I, (Submodule.IsPrincipal.mem_iff_generator_dvd I).1 ?_,
    Submodule.IsPrincipal.generator_mem I, fun t ht => (Submodule.IsPrincipal.mem_iff_generator_dvd I).1 ht⟩
  exact (dvd_pow_self q hk).mul_left C

section Size
variable {σ : Type} {N : ℕ}

def aux_sym_3795 (N k : ℕ) (p : MvPolynomial σ ℤ) : Prop := aux_sym_1601 k ((N + 4) ^ k) p

theorem aux_sym_3795.mono {a b : ℕ} {p : MvPolynomial σ ℤ} (h : aux_sym_3795 N a p) (hab : a ≤ b) : aux_sym_3795 N b p :=
  aux_sym_1601.mono h hab (Nat.pow_le_pow_right (by omega) hab)
theorem aux_sym_3795.X (i : σ) : aux_sym_3795 N 1 (X i) := (aux_sym_1601.X i).mono le_rfl (by rw [pow_one]; omega)
theorem aux_sym_3795.aux_sym_62 : aux_sym_3795 N 0 (1 : MvPolynomial σ ℤ) := aux_sym_1601.aux_sym_62
theorem aux_sym_3795.mul {a b : ℕ} {p q : MvPolynomial σ ℤ} (hp : aux_sym_3795 N a p) (hq : aux_sym_3795 N b q) : aux_sym_3795 N (a + b) (p * q) :=
  (aux_sym_1601.mul hp hq).mono le_rfl (pow_add _ _ _).ge
theorem aux_sym_3795.aux_sym_60 {a : ℕ} {p q : MvPolynomial σ ℤ} (hp : aux_sym_3795 N a p) (hq : aux_sym_3795 N a q) : aux_sym_3795 N (a + 1) (p - q) :=
  (aux_sym_1601.aux_sym_60 hp hq).mono (by omega) (by rw [pow_succ]; nlinarith [Nat.zero_le ((N + 4) ^ a)])
theorem aux_sym_3795.aux_sym_39 {ι : Type} [Fintype ι] {a j : ℕ} {p : ι → MvPolynomial σ ℤ} (hj : Fintype.card ι ≤ N ^ j)
    (h : ∀ i, aux_sym_3795 N a (p i)) : aux_sym_3795 N (a + j) (∑ i, p i) :=
  (aux_sym_1601.aux_sym_39 univ fun i _ => h i).mono (by omega) (by
    rw [sum_const, smul_eq_mul, pow_add, mul_comm]
    exact Nat.mul_le_mul_left _ (hj.trans (Nat.pow_le_pow_left (by omega) _)))
theorem aux_sym_3795.small {k : ℕ} {p : MvPolynomial σ ℤ} (h : aux_sym_3795 N k p) (hk : k ≤ 2 * N + 9) :
    aux_sym_1601 ((N + 4) * (2 * N + 9)) (2 ^ ((N + 4) * (2 * N + 9))) p :=
  aux_sym_1601.mono (h.mono hk) (Nat.le_mul_of_pos_left _ (by omega))
    (by rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)

variable {n : Type} [Fintype n] [DecidableEq n] {a b : ℕ} {P Q : Matrix n n (MvPolynomial σ ℤ)}

def aux_sym_7292 (k : ℕ) (P : Matrix n n (MvPolynomial σ ℤ)) : Prop := ∀ i j, aux_sym_3795 (Fintype.card n) k (P i j)

omit [DecidableEq n] in
theorem aux_sym_7292.mul (hP : aux_sym_7292 a P) (hQ : aux_sym_7292 b Q) : aux_sym_7292 (a + b + 1) (P * Q) := fun i j =>
  aux_sym_3795.aux_sym_39 (pow_one _).ge fun k => (hP i k).mul (hQ k j)
omit [DecidableEq n] in
theorem aux_sym_7292.aux_sym_60 (hP : aux_sym_7292 a P) (hQ : aux_sym_7292 a Q) : aux_sym_7292 (a + 1) (P - Q) := fun i j => (hP i j).aux_sym_60 (hQ i j)
omit [DecidableEq n] in
theorem aux_sym_7292.trace (hP : aux_sym_7292 a P) : aux_sym_3795 (Fintype.card n) (a + 1) P.trace := aux_sym_3795.aux_sym_39 (pow_one _).ge fun k => hP k k
theorem aux_sym_7292.aux_sym_35 {e : n × n → Matrix n n (MvPolynomial σ ℤ)} (he : ∀ p, aux_sym_7292 1 (e p)) (hP : aux_sym_7292 a P) :
    aux_sym_7292 (a + 4) (P - aux_decl_151 e P) := fun i j => by
  refine ((hP i j).mono (by omega : a ≤ a + 1 + 2)).aux_sym_60 ?_
  rw [aux_decl_151, Matrix.sum_apply]
  exact aux_sym_3795.aux_sym_39 (by simp [sq]) fun p => (hP p.1 p.2).mul (he p i j)
theorem aux_sym_7292.pow (hP : aux_sym_7292 1 P) (k : ℕ) : aux_sym_7292 (2 * k) (P ^ k) := by
  induction k with
  | zero =>
    intro i j
    rw [pow_zero, Matrix.one_apply]
    split_ifs
    exacts [aux_sym_3795.aux_sym_62, aux_sym_1601.aux_sym_256 _ _]
  | succ k ih => rw [pow_succ]; exact ih.mul hP
theorem aux_sym_7292.det (hP : aux_sym_7292 1 P) : aux_sym_3795 (Fintype.card n) (2 * Fintype.card n) P.det :=
  (aux_sym_1601.det hP).mono (by omega) (by
    rw [pow_one, two_mul, pow_add]
    exact Nat.mul_le_mul_right _ ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (by omega) _)))

end Size

variable {n : Type} [Fintype n] [DecidableEq n]

def aux_sym_2730 (N : ℕ) : ℕ := aux_sym_2926 ((N * N + (N * N + 3)) * (N * N) + 1) ((N + 4) * (2 * N + 9))

theorem spec {e b : n × n → Matrix n n ℤ} {u x a : Matrix n n ℤ} {q : ℤ} (hu : IsCoprime u.det q)
    (hl : ∀ p p', e p * e p' - e p' * e p = aux_decl_151 e (e p * e p' - e p' * e p)) (hb : ∀ p, b p = aux_decl_151 e (b p))
    (hn : ∀ p i j, q ∣ (u * e p - b p * u) i j) (hx : x = aux_decl_151 e x) (ha : a = aux_decl_151 e a) :
    ((∀ p, q ∣ (e p * x).trace) →
      q ∣ (2 ^ aux_sym_2730 (Fintype.card n)).factorial * (u * (a * x - x * a)).trace ^ aux_sym_2730 (Fintype.card n)) ∧
    ((∀ p i j, q ∣ (e p * x - x * e p) i j) → (∀ i j, q ∣ (x ^ Fintype.card n) i j) →
      q ∣ (2 ^ aux_sym_2730 (Fintype.card n)).factorial * (u * x).trace ^ aux_sym_2730 (Fintype.card n)) := by
  obtain ⟨v, v', aux_sym_6589⟩ := hu
  let μ := (n × n) ⊕ (n × n) ⊕ Fin 3
  let σ := Option (μ × n × n)
  let D : μ → Matrix n n ℤ := Sum.elim e (Sum.elim b ![u, x, a])
  let V : μ → Matrix n n (MvPolynomial σ ℤ) := fun k => of fun i j => X (some (k, i, j))
  have hV : ∀ k, aux_sym_7292 1 (V k) := fun k i j => aux_sym_3795.X _
  let pt : σ → ℤ := fun o => o.elim v fun p => D p.1 p.2.1 p.2.2
  let φ : MvPolynomial σ ℤ →+* ℤ := (aeval pt).toRingHom
  have hφ : ∀ k, φ.mapMatrix (V k) = D k := fun k => Matrix.ext fun i j => aeval_X pt _
  have tr : ∀ {A : Type} [CommRing A] (ψ : MvPolynomial σ ℤ →+* A) (P : Matrix n n (MvPolynomial σ ℤ)),
      ψ P.trace = (ψ.mapMatrix P).trace := fun ψ P => by simp [Matrix.trace]
  have main : ∀ f k, aux_sym_3795 (Fintype.card n) k f → k ≤ 2 * Fintype.card n + 9 →
      (∀ (ψ : MvPolynomial σ ℤ →+* ℂ) (N : Submodule ℂ (Matrix n n ℂ)),
        (∀ E k, aux_sym_3795 (Fintype.card n) k E → k ≤ 2 * Fintype.card n + 9 → q ∣ φ E → ψ E = 0) →
        (∀ P k, aux_sym_7292 k P → k ≤ 2 * Fintype.card n + 9 → (∀ i j, q ∣ φ.mapMatrix P i j) → ψ.mapMatrix P = 0) →
        (∀ w ∈ N, w ∈ Submodule.span ℂ (Set.range fun p => ψ.mapMatrix (V (.inl p)))) →
        (∀ a ∈ N, ∀ b ∈ N, a * b - b * a ∈ N) → IsUnit (ψ.mapMatrix (V (.inr (.inr 0)))).det →
        (∀ a ∈ N, ∃ b ∈ N, ψ.mapMatrix (V (.inr (.inr 0))) * a = b * ψ.mapMatrix (V (.inr (.inr 0)))) →
        ψ.mapMatrix (V (.inr (.inr 1))) ∈ N → ψ.mapMatrix (V (.inr (.inr 2))) ∈ N → ψ f = 0) →
      q ∣ (2 ^ aux_sym_2730 (Fintype.card n)).factorial * φ f ^ aux_sym_2730 (Fintype.card n) := fun f k hf hk H => by
    obtain ⟨c, c0, c1, c2⟩ := aux_sym_6307 _ {E | aux_sym_1601 _ _ E ∧ q ∣ φ E} f (fun E hE => hE.1) (hf.small hk) fun z hz => by
      let ψ : MvPolynomial σ ℤ →+* ℂ := (aeval z).toRingHom
      have t1 : ∀ E k, aux_sym_3795 (Fintype.card n) k E → k ≤ 2 * Fintype.card n + 9 → q ∣ φ E → ψ E = 0 :=
        fun E k h1 h2 h3 => hz E ⟨h1.small h2, h3⟩
      have t2 : ∀ P k, aux_sym_7292 k P → k ≤ 2 * Fintype.card n + 9 → (∀ i j, q ∣ φ.mapMatrix P i j) → ψ.mapMatrix P = 0 :=
        fun P k h1 h2 h3 => Matrix.ext fun i j => t1 _ k (h1 i j) h2 (h3 i j)
      have aux_sym_9222 : ∀ P k, aux_sym_7292 k P → k ≤ 4 → φ.mapMatrix P = aux_decl_151 e (φ.mapMatrix P) →
          ψ.mapMatrix P ∈ aux_sym_34 fun p => ψ.mapMatrix (V (.inl p)) := fun P k h1 h2 h3 => by
        have := t2 _ _ (aux_sym_7292.aux_sym_35 (fun p => hV (.inl p)) h1) (by omega) fun i j => by
          rw [map_sub, aux_eq_lem_8690, show (fun p => φ.mapMatrix (V (.inl p))) = e from funext fun p => hφ _, ← h3, sub_self]
          exact dvd_zero q
        rwa [map_sub, aux_eq_lem_8690, sub_eq_zero] at this
      refine H ψ _ t1 t2 (fun w => aux_mem_lem_466) (fun a ha b hb => mem_of_matrix_submodule_lem_10 ?_ (aux_mem_lem_466 ha) (aux_mem_lem_466 hb)) ?_
        (fun a ha => eq_of_matrix_submodule_lem_5 _ ?_ (aux_mem_lem_466 ha)) (aux_sym_9222 _ 1 (hV _) (by omega) (by rw [hφ]; exact hx))
        (aux_sym_9222 _ 1 (hV _) (by omega) (by rw [hφ]; exact ha))
      · rintro _ ⟨p, rfl⟩ _ ⟨p', rfl⟩
        simpa only [map_sub, map_mul] using aux_sym_9222 _ _ (((hV (.inl p)).mul (hV (.inl p'))).aux_sym_60 ((hV (.inl p')).mul
          (hV (.inl p)))) le_rfl (by simp only [map_sub, map_mul, hφ]; exact hl p p')
      · have := t1 _ _ (((aux_sym_3795.X none).mul (hV (.inr (.inr 0))).det).aux_sym_60 (aux_sym_3795.aux_sym_62.mono (Nat.zero_le _))) (by omega)
          ⟨-v', by
            rw [map_sub, map_mul, map_one, RingHom.map_det, hφ, show φ (X none) = v from aeval_X pt _]
            change v * u.det - 1 = _
            linear_combination aux_sym_6589⟩
        rw [map_sub, map_mul, map_one, RingHom.map_det, sub_eq_zero] at this
        exact IsUnit.of_mul_eq_one_right _ this
      · rintro _ ⟨p, rfl⟩
        refine ⟨_, aux_sym_9222 _ 1 (hV (.inr (.inl p))) (by omega) (by rw [hφ]; exact hb p), ?_⟩
        have := t2 _ _ (((hV (.inr (.inr 0))).mul (hV (.inl p))).aux_sym_60 ((hV (.inr (.inl p))).mul
          (hV (.inr (.inr 0))))) (by omega) (by simp only [map_sub, map_mul, hφ]; exact hn p)
        rwa [map_sub, map_mul, map_mul, sub_eq_zero] at this
    have hc : aux_sym_2926 (Fintype.card σ) ((Fintype.card n + 4) * (2 * Fintype.card n + 9)) = aux_sym_2730 (Fintype.card n) := by
      simp [aux_sym_2730, σ, μ]
    rw [hc] at c1 c2
    exact (c2 pt q fun E hE => hE.2).trans (mul_dvd_mul_right
      (Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 c0) c1))) _)
  constructor
  · intro h
    have := main _ _ ((hV (.inr (.inr 0))).mul (((hV (.inr (.inr 2))).mul (hV (.inr (.inr 1)))).aux_sym_60
      ((hV (.inr (.inr 1))).mul (hV (.inr (.inr 2)))))).trace (by omega) fun ψ N t1 _ sp lie u0 u1 hx' ha' => by
        simp only [tr, map_sub, map_mul]
        refine aux_decl_347 lie u0 u1 ha' hx' fun w hw => trace_eq_zero_of_matrix_submodule_lem_2 ?_ (sp w hw)
        rintro _ ⟨p, rfl⟩
        simpa only [tr, map_mul] using t1 _ _ ((hV (.inl p)).mul (hV (.inr (.inr 1)))).trace (by omega)
          (by simp only [tr, map_mul, hφ]; exact h p)
    simp only [tr, map_sub, map_mul, hφ] at this
    exact this
  · intro h h'
    have := main _ _ ((hV (.inr (.inr 0))).mul (hV (.inr (.inr 1)))).trace (by omega)
      fun ψ N _ t2 sp _ u0 u1 hx' _ => by
        simp only [tr, map_mul]
        refine aux_sym_3081 u0 u1 hx' (fun w hw => sub_eq_zero.1 (mem_of_matrix_submodule_lem_10 (W := ⊥) ?_ (sp w hw)
          (Submodule.mem_span_singleton_self _))) ⟨Fintype.card n, ?_⟩
        · rintro _ ⟨p, rfl⟩ _ rfl
          simpa only [map_sub, map_mul, Submodule.mem_bot] using t2 _ _ (((hV (.inl p)).mul (hV (.inr (.inr 1)))).aux_sym_60
            ((hV (.inr (.inr 1))).mul (hV (.inl p)))) (by omega) (by simp only [map_sub, map_mul, hφ]; exact h p)
        · rw [← map_pow]
          exact t2 _ _ ((hV (.inr (.inr 1))).pow _) (by omega) (by simp only [map_pow, hφ]; exact h')
    simp only [tr, map_mul, hφ] at this
    exact this

def aux_decl_57 (N : ℕ) : ℕ := 2 ^ aux_sym_2730 N + N + (aux_sym_2730 N + 2) ^ 2

theorem aux_sym_188 {W : Submodule ℚ (Matrix n n ℚ)} {U δ q} (h : AuxNs327 W U δ q) (q0 : q ≠ 0) {x} (hx : aux_sym_8218 x ∈ W)
    (ht : ∀ w, aux_sym_8218 w ∈ W → q ∣ (w * x).trace) : ∃ r, r ∣ q ∧ (∀ i j, r ∣ x i j) ∧
      (IsUnit r → q ∣ ((aux_decl_57 (Fintype.card n)).factorial * δ) ^ aux_decl_57 (Fintype.card n)) := by
  obtain ⟨e, e1, e2, aux_sym_7858⟩ := aux_sym_288 W
  have aux_sym_1028 : ∀ a b, aux_sym_8218 a ∈ W → aux_sym_8218 b ∈ W → aux_sym_8218 (a * b - b * a) ∈ W := fun a b ha hb => by
    rw [map_sub, map_mul, map_mul]; exact h.lie _ ha _ hb
  choose b aux_sym_8407 aux_sym_6691 using fun u hu p => h.aux_sym_9307 u hu _ (e1 p)
  have sp := fun r (hr : r ∣ q) u (hu : u ∈ U) a (ha : aux_sym_8218 a ∈ W) =>
    spec (e := e) (x := x) (a := a) ((h.unit u hu).of_isCoprime_of_dvd_right hr)
      (fun p p' => e2 _ (aux_sym_1028 _ _ (e1 p) (e1 p'))) (fun p => e2 _ (aux_sym_8407 u hu p)) (fun p i j => hr.trans (aux_sym_6691 u hu p i j))
      (e2 x hx) (e2 a ha)
  clear aux_sym_8407 aux_sym_6691
  have hK : aux_sym_2730 (Fintype.card n) ≠ 0 := Nat.succ_ne_zero _
  have c1 : 2 ^ aux_sym_2730 (Fintype.card n) ≤ aux_decl_57 (Fintype.card n) := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have c2 : Fintype.card n ≤ aux_decl_57 (Fintype.card n) := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have aux_sym_10146 : (aux_sym_2730 (Fintype.card n) + 2) ^ 2 ≤ aux_decl_57 (Fintype.card n) := Nat.le_add_left _ _
  have d1 := Int.natCast_dvd_natCast.2 (Nat.factorial_dvd_factorial c1)
  have d2 := Int.natCast_dvd_natCast.2 (Nat.factorial_dvd_factorial c2)
  generalize aux_sym_2730 (Fintype.card n) = K at *
  generalize aux_decl_57 (Fintype.card n) = c at *
  obtain ⟨aux_sym_1323, a1, a2, a3⟩ := aux_sym_196 q (2 ^ K).factorial hK
  obtain ⟨aux_sym_1492, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := aux_sym_196 aux_sym_1323 δ one_ne_zero
  obtain ⟨aux_sym_4257, f1, f2, aux_sym_2616⟩ := aux_sym_196 aux_sym_1492 (Fintype.card n).factorial one_ne_zero
  obtain ⟨aux_sym_9620, g1, g2, aux_sym_8244⟩ := aux_sym_196 aux_sym_4257 (2 ^ K).factorial hK
  obtain ⟨aux_sym_4065, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := aux_sym_196 aux_sym_9620 δ one_ne_zero
  simp only [pow_one] at aux_sym_6691 aux_sym_5404 f2 aux_sym_2616 aux_sym_5555 aux_sym_3657
  have s1 : ∀ p i j, aux_sym_1492 ∣ (e p * x - x * e p) i j := fun p i j => aux_sym_5404 _ (h.sep aux_sym_1323 a1 _ (aux_sym_1028 _ _ (e1 p) hx)
    (fun u hu => a3 _ ((sp q dvd_rfl u hu _ (e1 p)).1 fun p => ht _ (e1 p))) i j)
  obtain ⟨m, cc, m0, hm⟩ := h.aux_sym_1028 aux_sym_7858 hx
  have h3 : aux_sym_4257 ∣ q := f1.trans (aux_sym_8407.trans a1)
  have s2 : ∀ i j, aux_sym_4257 ∣ (x ^ Fintype.card n) i j := fun i j => aux_sym_2616 _ (card_of_matrix_sum_lem (fun p => e2 _ (e1 p))
    (ne_zero_of_dvd_ne_zero q0 (aux_sym_8407.trans a1)) (fun p => e2 _ (aux_sym_1028 _ _ hx (e1 p))) s1 m0 hm i j)
  refine ⟨aux_sym_4065, aux_sym_5336.trans (g1.trans h3), fun i j => aux_sym_3657 _ (h.sep aux_sym_9620 (g1.trans h3) x hx (fun u hu => aux_sym_8244 _
    ((sp aux_sym_4257 h3 u hu x hx).2 (fun p i j => f1.trans (s1 p i j)) s2)) i j), fun hu => ?_⟩
  have aux_sym_8421 : aux_sym_9620 ∣ δ := (hu.dvd_mul_right).1 aux_sym_5555
  have aux_sym_9222 : aux_sym_4257 ∣ c.factorial * δ ^ K := g2.trans (mul_dvd_mul d1 (pow_dvd_pow_of_dvd aux_sym_8421 _))
  have t1 : aux_sym_1323 ∣ δ * (c.factorial * (c.factorial * δ ^ K)) := aux_sym_6691.trans (mul_dvd_mul_left _ (f2.trans (mul_dvd_mul d2 aux_sym_9222)))
  refine (a2.trans (mul_dvd_mul d1 (pow_dvd_pow_of_dvd t1 _))).trans ?_
  rw [show (c.factorial : ℤ) * (δ * (c.factorial * (c.factorial * δ ^ K))) ^ K =
    (c.factorial : ℤ) ^ (2 * K + 1) * δ ^ (K * K + K) by ring, mul_pow]
  exact mul_dvd_mul (pow_dvd_pow _ (by nlinarith)) (pow_dvd_pow _ (by nlinarith))

theorem aux_decl_21 (W : Submodule ℚ (Matrix n n ℚ)) (δ : ℤ) (k : ℕ) : ∀ U q x, q.natAbs = k → AuxNs327 W U δ q → q ≠ 0 →
    aux_sym_8218 x ∈ W → (∀ w, aux_sym_8218 w ∈ W → q ∣ (w * x).trace) →
    ∀ i j, q ∣ ((aux_decl_57 (Fintype.card n)).factorial * δ) ^ aux_decl_57 (Fintype.card n) * x i j := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro U q x hk h q0 hx ht i j
    obtain ⟨r, ⟨q', rfl⟩, r2, aux_sym_1252⟩ := aux_sym_188 h q0 hx ht
    by_cases hr : IsUnit r
    · exact (aux_sym_1252 hr).mul_right _
    choose y hy using r2
    obtain rfl : x = r • of y := Matrix.ext hy
    have aux_sym_6612 : r ≠ 0 := left_ne_zero_of_mul q0
    have h_step_29482 : q' ≠ 0 := right_ne_zero_of_mul q0
    have lt : q'.natAbs < k := by
      rw [← hk, Int.natAbs_mul]
      have := mt Int.isUnit_iff_natAbs_eq.2 hr
      have := Int.natAbs_pos.2 aux_sym_6612
      have := Int.natAbs_pos.2 h_step_29482
      nlinarith [show 2 ≤ r.natAbs by omega]
    have := ih _ lt _ q' (of y) rfl (h.mono (dvd_mul_left q' r)) h_step_29482
      (by rwa [aux_eq_lem_3820, Submodule.smul_mem_iff _ (Int.cast_ne_zero.2 aux_sym_6612)] at hx)
      (fun w hw => by
        have := ht w hw
        rwa [mul_smul_comm, trace_smul, smul_eq_mul, mul_dvd_mul_iff_left aux_sym_6612] at this) i j
    rw [Matrix.smul_apply, smul_eq_mul, mul_left_comm]
    exact mul_dvd_mul_left r this

end aux_sym_3620.aux_sym_7322
