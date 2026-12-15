import Proofs.CombinatoricsGraph.CombinatoricsGraphNs734ResCombinatoricsGraphLe
import Proofs.LinearRecurrence.CombinatoricsGraphNs734CoreArithmetic34

set_option autoImplicit false
noncomputable section
namespace CoreArithmeticNs1418.CombinatoricsGraphNs734
open Matrix Finset MatrixLinearNs790.N MvPolynomial

theorem matrix_linear_exists_of_poly_lem (q C : ℤ) {k : ℕ} (hk : k ≠ 0) :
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

def MatrixLinearSizeNs (N k : ℕ) (p : MvPolynomial σ ℤ) : Prop := MatrixLinearNs466 k ((N + 4) ^ k) p

theorem MatrixLinearSizeNs.mono {a b : ℕ} {p : MvPolynomial σ ℤ} (h : MatrixLinearSizeNs N a p) (hab : a ≤ b) : MatrixLinearSizeNs N b p :=
  MatrixLinearNs466.mono h hab (Nat.pow_le_pow_right (by omega) hab)
theorem MatrixLinearSizeNs.X (i : σ) : MatrixLinearSizeNs N 1 (X i) := (MatrixLinearNs466.X i).mono le_rfl (by rw [pow_one]; omega)
theorem MatrixLinearSizeNs.mvpoly_poly_eq_lem : MatrixLinearSizeNs N 0 (1 : MvPolynomial σ ℤ) := MatrixLinearNs466.mvpoly_poly_eq_lem
theorem MatrixLinearSizeNs.mul {a b : ℕ} {p q : MvPolynomial σ ℤ} (hp : MatrixLinearSizeNs N a p) (hq : MatrixLinearSizeNs N b q) : MatrixLinearSizeNs N (a + b) (p * q) :=
  (MatrixLinearNs466.mul hp hq).mono le_rfl (pow_add _ _ _).ge
theorem MatrixLinearSizeNs.core_arithmetic_prop_lem_12 {a : ℕ} {p q : MvPolynomial σ ℤ} (hp : MatrixLinearSizeNs N a p) (hq : MatrixLinearSizeNs N a q) : MatrixLinearSizeNs N (a + 1) (p - q) :=
  (MatrixLinearNs466.core_arithmetic_prop_lem_12 hp hq).mono (by omega) (by rw [pow_succ]; nlinarith [Nat.zero_le ((N + 4) ^ a)])
theorem MatrixLinearSizeNs.core_arithmetic_prop_lem_8 {ι : Type} [Fintype ι] {a j : ℕ} {p : ι → MvPolynomial σ ℤ} (hj : Fintype.card ι ≤ N ^ j)
    (h : ∀ i, MatrixLinearSizeNs N a (p i)) : MatrixLinearSizeNs N (a + j) (∑ i, p i) :=
  (MatrixLinearNs466.core_arithmetic_prop_lem_8 univ fun i _ => h i).mono (by omega) (by
    rw [sum_const, smul_eq_mul, pow_add, mul_comm]
    exact Nat.mul_le_mul_left _ (hj.trans (Nat.pow_le_pow_left (by omega) _)))
theorem MatrixLinearSizeNs.small {k : ℕ} {p : MvPolynomial σ ℤ} (h : MatrixLinearSizeNs N k p) (hk : k ≤ 2 * N + 9) :
    MatrixLinearNs466 ((N + 4) * (2 * N + 9)) (2 ^ ((N + 4) * (2 * N + 9))) p :=
  MatrixLinearNs466.mono (h.mono hk) (Nat.le_mul_of_pos_left _ (by omega))
    (by rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)

variable {n : Type} [Fintype n] [DecidableEq n] {a b : ℕ} {P Q : Matrix n n (MvPolynomial σ ℤ)}

def MatrixLinearSizeNs2 (k : ℕ) (P : Matrix n n (MvPolynomial σ ℤ)) : Prop := ∀ i j, MatrixLinearSizeNs (Fintype.card n) k (P i j)

omit [DecidableEq n] in
theorem MatrixLinearSizeNs2.mul (hP : MatrixLinearSizeNs2 a P) (hQ : MatrixLinearSizeNs2 b Q) : MatrixLinearSizeNs2 (a + b + 1) (P * Q) := fun i j =>
  MatrixLinearSizeNs.core_arithmetic_prop_lem_8 (pow_one _).ge fun k => (hP i k).mul (hQ k j)
omit [DecidableEq n] in
theorem MatrixLinearSizeNs2.core_arithmetic_prop_lem_12 (hP : MatrixLinearSizeNs2 a P) (hQ : MatrixLinearSizeNs2 a Q) : MatrixLinearSizeNs2 (a + 1) (P - Q) := fun i j => (hP i j).core_arithmetic_prop_lem_12 (hQ i j)
omit [DecidableEq n] in
theorem MatrixLinearSizeNs2.trace (hP : MatrixLinearSizeNs2 a P) : MatrixLinearSizeNs (Fintype.card n) (a + 1) P.trace := MatrixLinearSizeNs.core_arithmetic_prop_lem_8 (pow_one _).ge fun k => hP k k
theorem MatrixLinearSizeNs2.polynomial_rings_exists_lem {e : n × n → Matrix n n (MvPolynomial σ ℤ)} (he : ∀ p, MatrixLinearSizeNs2 1 (e p)) (hP : MatrixLinearSizeNs2 a P) :
    MatrixLinearSizeNs2 (a + 4) (P - coreArithmeticDef_34 e P) := fun i j => by
  refine ((hP i j).mono (by omega : a ≤ a + 1 + 2)).core_arithmetic_prop_lem_12 ?_
  rw [coreArithmeticDef_34, Matrix.sum_apply]
  exact MatrixLinearSizeNs.core_arithmetic_prop_lem_8 (by simp [sq]) fun p => (hP p.1 p.2).mul (he p i j)
theorem MatrixLinearSizeNs2.pow (hP : MatrixLinearSizeNs2 1 P) (k : ℕ) : MatrixLinearSizeNs2 (2 * k) (P ^ k) := by
  induction k with
  | zero =>
    intro i j
    rw [pow_zero, Matrix.one_apply]
    split_ifs
    exacts [MatrixLinearSizeNs.mvpoly_poly_eq_lem, MatrixLinearNs466.mvpoly_poly_eq_lem_20 _ _]
  | succ k ih => rw [pow_succ]; exact ih.mul hP
theorem MatrixLinearSizeNs2.det (hP : MatrixLinearSizeNs2 1 P) : MatrixLinearSizeNs (Fintype.card n) (2 * Fintype.card n) P.det :=
  (MatrixLinearNs466.det hP).mono (by omega) (by
    rw [pow_one, two_mul, pow_add]
    exact Nat.mul_le_mul_right _ ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (by omega) _)))

end Size

variable {n : Type} [Fintype n] [DecidableEq n]

def IsCoreArithmeticLePred110 (N : ℕ) : ℕ := IsMvpolyPolyCardExistsPred10 ((N * N + (N * N + 3)) * (N * N) + 1) ((N + 4) * (2 * N + 9))

theorem spec {e b : n × n → Matrix n n ℤ} {u x a : Matrix n n ℤ} {q : ℤ} (hu : IsCoprime u.det q)
    (hl : ∀ p p', e p * e p' - e p' * e p = coreArithmeticDef_34 e (e p * e p' - e p' * e p)) (hb : ∀ p, b p = coreArithmeticDef_34 e (b p))
    (hn : ∀ p i j, q ∣ (u * e p - b p * u) i j) (hx : x = coreArithmeticDef_34 e x) (ha : a = coreArithmeticDef_34 e a) :
    ((∀ p, q ∣ (e p * x).trace) →
      q ∣ (2 ^ IsCoreArithmeticLePred110 (Fintype.card n)).factorial * (u * (a * x - x * a)).trace ^ IsCoreArithmeticLePred110 (Fintype.card n)) ∧
    ((∀ p i j, q ∣ (e p * x - x * e p) i j) → (∀ i j, q ∣ (x ^ Fintype.card n) i j) →
      q ∣ (2 ^ IsCoreArithmeticLePred110 (Fintype.card n)).factorial * (u * x).trace ^ IsCoreArithmeticLePred110 (Fintype.card n)) := by
  obtain ⟨v, v', core_arithmetic_eq_lem_15176⟩ := hu
  let μ := (n × n) ⊕ (n × n) ⊕ Fin 3
  let σ := Option (μ × n × n)
  let D : μ → Matrix n n ℤ := Sum.elim e (Sum.elim b ![u, x, a])
  let V : μ → Matrix n n (MvPolynomial σ ℤ) := fun k => of fun i j => X (some (k, i, j))
  have hV : ∀ k, MatrixLinearSizeNs2 1 (V k) := fun k i j => MatrixLinearSizeNs.X _
  let pt : σ → ℤ := fun o => o.elim v fun p => D p.1 p.2.1 p.2.2
  let φ : MvPolynomial σ ℤ →+* ℤ := (aeval pt).toRingHom
  have hφ : ∀ k, φ.mapMatrix (V k) = D k := fun k => Matrix.ext fun i j => aeval_X pt _
  have tr : ∀ {A : Type} [CommRing A] (ψ : MvPolynomial σ ℤ →+* A) (P : Matrix n n (MvPolynomial σ ℤ)),
      ψ P.trace = (ψ.mapMatrix P).trace := fun ψ P => by simp [Matrix.trace]
  have main : ∀ f k, MatrixLinearSizeNs (Fintype.card n) k f → k ≤ 2 * Fintype.card n + 9 →
      (∀ (ψ : MvPolynomial σ ℤ →+* ℂ) (N : Submodule ℂ (Matrix n n ℂ)),
        (∀ E k, MatrixLinearSizeNs (Fintype.card n) k E → k ≤ 2 * Fintype.card n + 9 → q ∣ φ E → ψ E = 0) →
        (∀ P k, MatrixLinearSizeNs2 k P → k ≤ 2 * Fintype.card n + 9 → (∀ i j, q ∣ φ.mapMatrix P i j) → ψ.mapMatrix P = 0) →
        (∀ w ∈ N, w ∈ Submodule.span ℂ (Set.range fun p => ψ.mapMatrix (V (.inl p)))) →
        (∀ a ∈ N, ∀ b ∈ N, a * b - b * a ∈ N) → IsUnit (ψ.mapMatrix (V (.inr (.inr 0)))).det →
        (∀ a ∈ N, ∃ b ∈ N, ψ.mapMatrix (V (.inr (.inr 0))) * a = b * ψ.mapMatrix (V (.inr (.inr 0)))) →
        ψ.mapMatrix (V (.inr (.inr 1))) ∈ N → ψ.mapMatrix (V (.inr (.inr 2))) ∈ N → ψ f = 0) →
      q ∣ (2 ^ IsCoreArithmeticLePred110 (Fintype.card n)).factorial * φ f ^ IsCoreArithmeticLePred110 (Fintype.card n) := fun f k hf hk H => by
    obtain ⟨c, c0, c1, c2⟩ := card_ne_zero_of_mvpoly_poly_lem _ {E | MatrixLinearNs466 _ _ E ∧ q ∣ φ E} f (fun E hE => hE.1) (hf.small hk) fun z hz => by
      let ψ : MvPolynomial σ ℤ →+* ℂ := (aeval z).toRingHom
      have t1 : ∀ E k, MatrixLinearSizeNs (Fintype.card n) k E → k ≤ 2 * Fintype.card n + 9 → q ∣ φ E → ψ E = 0 :=
        fun E k h1 h2 h3 => hz E ⟨h1.small h2, h3⟩
      have t2 : ∀ P k, MatrixLinearSizeNs2 k P → k ≤ 2 * Fintype.card n + 9 → (∀ i j, q ∣ φ.mapMatrix P i j) → ψ.mapMatrix P = 0 :=
        fun P k h1 h2 h3 => Matrix.ext fun i j => t1 _ k (h1 i j) h2 (h3 i j)
      have matrix_linear_le_lem_2088 : ∀ P k, MatrixLinearSizeNs2 k P → k ≤ 4 → φ.mapMatrix P = coreArithmeticDef_34 e (φ.mapMatrix P) →
          ψ.mapMatrix P ∈ ConvexMeasureConeNs2 fun p => ψ.mapMatrix (V (.inl p)) := fun P k h1 h2 h3 => by
        have := t2 _ _ (MatrixLinearSizeNs2.polynomial_rings_exists_lem (fun p => hV (.inl p)) h1) (by omega) fun i j => by
          rw [map_sub, matrix_eq_lem_1616, show (fun p => φ.mapMatrix (V (.inl p))) = e from funext fun p => hφ _, ← h3, sub_self]
          exact dvd_zero q
        rwa [map_sub, matrix_eq_lem_1616, sub_eq_zero] at this
      refine H ψ _ t1 t2 (fun w => submodule_matrix_exists_lem_4) (fun a ha b hb => linear_recurrence_mem_of_submodule_matrix_lem ?_ (submodule_matrix_exists_lem_4 ha) (submodule_matrix_exists_lem_4 hb)) ?_
        (fun a ha => linear_recurrence_exists_of_submodule_matrix_lem _ ?_ (submodule_matrix_exists_lem_4 ha)) (matrix_linear_le_lem_2088 _ 1 (hV _) (by omega) (by rw [hφ]; exact hx))
        (matrix_linear_le_lem_2088 _ 1 (hV _) (by omega) (by rw [hφ]; exact ha))
      · rintro _ ⟨p, rfl⟩ _ ⟨p', rfl⟩
        simpa only [map_sub, map_mul] using matrix_linear_le_lem_2088 _ _ (((hV (.inl p)).mul (hV (.inl p'))).core_arithmetic_prop_lem_12 ((hV (.inl p')).mul
          (hV (.inl p)))) le_rfl (by simp only [map_sub, map_mul, hφ]; exact hl p p')
      · have := t1 _ _ (((MatrixLinearSizeNs.X none).mul (hV (.inr (.inr 0))).det).core_arithmetic_prop_lem_12 (MatrixLinearSizeNs.mvpoly_poly_eq_lem.mono (Nat.zero_le _))) (by omega)
          ⟨-v', by
            rw [map_sub, map_mul, map_one, RingHom.map_det, hφ, show φ (X none) = v from aeval_X pt _]
            change v * u.det - 1 = _
            linear_combination core_arithmetic_eq_lem_15176⟩
        rw [map_sub, map_mul, map_one, RingHom.map_det, sub_eq_zero] at this
        exact IsUnit.of_mul_eq_one_right _ this
      · rintro _ ⟨p, rfl⟩
        refine ⟨_, matrix_linear_le_lem_2088 _ 1 (hV (.inr (.inl p))) (by omega) (by rw [hφ]; exact hb p), ?_⟩
        have := t2 _ _ (((hV (.inr (.inr 0))).mul (hV (.inl p))).core_arithmetic_prop_lem_12 ((hV (.inr (.inl p))).mul
          (hV (.inr (.inr 0))))) (by omega) (by simp only [map_sub, map_mul, hφ]; exact hn p)
        rwa [map_sub, map_mul, map_mul, sub_eq_zero] at this
    have hc : IsMvpolyPolyCardExistsPred10 (Fintype.card σ) ((Fintype.card n + 4) * (2 * Fintype.card n + 9)) = IsCoreArithmeticLePred110 (Fintype.card n) := by
      simp [IsCoreArithmeticLePred110, σ, μ]
    rw [hc] at c1 c2
    exact (c2 pt q fun E hE => hE.2).trans (mul_dvd_mul_right
      (Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 c0) c1))) _)
  constructor
  · intro h
    have := main _ _ ((hV (.inr (.inr 0))).mul (((hV (.inr (.inr 2))).mul (hV (.inr (.inr 1)))).core_arithmetic_prop_lem_12
      ((hV (.inr (.inr 1))).mul (hV (.inr (.inr 2)))))).trace (by omega) fun ψ N t1 _ sp lie u0 u1 hx' ha' => by
        simp only [tr, map_sub, map_mul]
        refine linear_recurrence_eq_zero_of_submodule_matrix_lem_2 lie u0 u1 ha' hx' fun w hw => matrix_linear_eq_zero_of_submodule_matrix_lem_6 ?_ (sp w hw)
        rintro _ ⟨p, rfl⟩
        simpa only [tr, map_mul] using t1 _ _ ((hV (.inl p)).mul (hV (.inr (.inr 1)))).trace (by omega)
          (by simp only [tr, map_mul, hφ]; exact h p)
    simp only [tr, map_sub, map_mul, hφ] at this
    exact this
  · intro h h'
    have := main _ _ ((hV (.inr (.inr 0))).mul (hV (.inr (.inr 1)))).trace (by omega)
      fun ψ N _ t2 sp _ u0 u1 hx' _ => by
        simp only [tr, map_mul]
        refine linear_recurrence_eq_zero_of_submodule_matrix_lem_4 u0 u1 hx' (fun w hw => sub_eq_zero.1 (linear_recurrence_mem_of_submodule_matrix_lem (W := ⊥) ?_ (sp w hw)
          (Submodule.mem_span_singleton_self _))) ⟨Fintype.card n, ?_⟩
        · rintro _ ⟨p, rfl⟩ _ rfl
          simpa only [map_sub, map_mul, Submodule.mem_bot] using t2 _ _ (((hV (.inl p)).mul (hV (.inr (.inr 1)))).core_arithmetic_prop_lem_12
            ((hV (.inr (.inr 1))).mul (hV (.inl p)))) (by omega) (by simp only [map_sub, map_mul, hφ]; exact h p)
        · rw [← map_pow]
          exact t2 _ _ ((hV (.inr (.inr 1))).pow _) (by omega) (by simp only [map_pow, hφ]; exact h')
    simp only [tr, map_mul, hφ] at this
    exact this

def IsSubmoduleMatrixCardExistsPred (N : ℕ) : ℕ := 2 ^ IsCoreArithmeticLePred110 N + N + (IsCoreArithmeticLePred110 N + 2) ^ 2

theorem core_arithmetic_prop_lem_28 {W : Submodule ℚ (Matrix n n ℚ)} {U δ q} (h : MatrixLinearNs104 W U δ q) (q0 : q ≠ 0) {x} (hx : matrix_linear_prop_of_prime_lem_26 x ∈ W)
    (ht : ∀ w, matrix_linear_prop_of_prime_lem_26 w ∈ W → q ∣ (w * x).trace) : ∃ r, r ∣ q ∧ (∀ i j, r ∣ x i j) ∧
      (IsUnit r → q ∣ ((IsSubmoduleMatrixCardExistsPred (Fintype.card n)).factorial * δ) ^ IsSubmoduleMatrixCardExistsPred (Fintype.card n)) := by
  obtain ⟨e, e1, e2, matrix_linear_eq_lem_9940⟩ := matrixDef_10 W
  have matrix_linear_le_of_matrix_lem_2 : ∀ a b, matrix_linear_prop_of_prime_lem_26 a ∈ W → matrix_linear_prop_of_prime_lem_26 b ∈ W → matrix_linear_prop_of_prime_lem_26 (a * b - b * a) ∈ W := fun a b ha hb => by
    rw [map_sub, map_mul, map_mul]; exact h.lie _ ha _ hb
  choose b mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 using fun u hu p => h.matrix_linear_prop_lem_2132 u hu _ (e1 p)
  have sp := fun r (hr : r ∣ q) u (hu : u ∈ U) a (ha : matrix_linear_prop_of_prime_lem_26 a ∈ W) =>
    spec (e := e) (x := x) (a := a) ((h.unit u hu).of_isCoprime_of_dvd_right hr)
      (fun p p' => e2 _ (matrix_linear_le_of_matrix_lem_2 _ _ (e1 p) (e1 p'))) (fun p => e2 _ (mvpoly_poly_eq_lem_1986 u hu p)) (fun p i j => hr.trans (polynomial_rings_eq_lem_4406 u hu p i j))
      (e2 x hx) (e2 a ha)
  clear mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
  have hK : IsCoreArithmeticLePred110 (Fintype.card n) ≠ 0 := Nat.succ_ne_zero _
  have c1 : 2 ^ IsCoreArithmeticLePred110 (Fintype.card n) ≤ IsSubmoduleMatrixCardExistsPred (Fintype.card n) := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have c2 : Fintype.card n ≤ IsSubmoduleMatrixCardExistsPred (Fintype.card n) := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have matrix_linear_eq_lem_12938 : (IsCoreArithmeticLePred110 (Fintype.card n) + 2) ^ 2 ≤ IsSubmoduleMatrixCardExistsPred (Fintype.card n) := Nat.le_add_left _ _
  have d1 := Int.natCast_dvd_natCast.2 (Nat.factorial_dvd_factorial c1)
  have d2 := Int.natCast_dvd_natCast.2 (Nat.factorial_dvd_factorial c2)
  generalize IsCoreArithmeticLePred110 (Fintype.card n) = K at *
  generalize IsSubmoduleMatrixCardExistsPred (Fintype.card n) = c at *
  obtain ⟨witt_subspace_eq_lem_336, a1, a2, a3⟩ := matrix_linear_exists_of_poly_lem q (2 ^ K).factorial hK
  obtain ⟨core_arithmetic_exists_lem_182, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := matrix_linear_exists_of_poly_lem witt_subspace_eq_lem_336 δ one_ne_zero
  obtain ⟨matrix_linear_ne_zero_lem_334, f1, f2, linear_recurrence_eq_lem_228⟩ := matrix_linear_exists_of_poly_lem core_arithmetic_exists_lem_182 (Fintype.card n).factorial one_ne_zero
  obtain ⟨core_arithmetic_exists_lem_1208, g1, g2, coreArithmeticDef_2204⟩ := matrix_linear_exists_of_poly_lem matrix_linear_ne_zero_lem_334 (2 ^ K).factorial hK
  obtain ⟨polynomial_rings_eq_lem_2634, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := matrix_linear_exists_of_poly_lem core_arithmetic_exists_lem_1208 δ one_ne_zero
  simp only [pow_one] at polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 f2 linear_recurrence_eq_lem_228 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320
  have s1 : ∀ p i j, core_arithmetic_exists_lem_182 ∣ (e p * x - x * e p) i j := fun p i j => polynomial_rings_eq_lem_3516 _ (h.sep witt_subspace_eq_lem_336 a1 _ (matrix_linear_le_of_matrix_lem_2 _ _ (e1 p) hx)
    (fun u hu => a3 _ ((sp q dvd_rfl u hu _ (e1 p)).1 fun p => ht _ (e1 p))) i j)
  obtain ⟨m, cc, m0, hm⟩ := h.matrix_linear_le_of_matrix_lem_2 matrix_linear_eq_lem_9940 hx
  have h3 : matrix_linear_ne_zero_lem_334 ∣ q := f1.trans (mvpoly_poly_eq_lem_1986.trans a1)
  have s2 : ∀ i j, matrix_linear_ne_zero_lem_334 ∣ (x ^ Fintype.card n) i j := fun i j => linear_recurrence_eq_lem_228 _ (card_dvd_of_matrix_sum_lem (fun p => e2 _ (e1 p))
    (ne_zero_of_dvd_ne_zero q0 (mvpoly_poly_eq_lem_1986.trans a1)) (fun p => e2 _ (matrix_linear_le_of_matrix_lem_2 _ _ hx (e1 p))) s1 m0 hm i j)
  refine ⟨polynomial_rings_eq_lem_2634, linear_recurrence_eq_lem_486.trans (g1.trans h3), fun i j => linear_recurrence_eq_lem_320 _ (h.sep core_arithmetic_exists_lem_1208 (g1.trans h3) x hx (fun u hu => coreArithmeticDef_2204 _
    ((sp matrix_linear_ne_zero_lem_334 h3 u hu x hx).2 (fun p i j => f1.trans (s1 p i j)) s2)) i j), fun hu => ?_⟩
  have matrix_linear_lt_lem_352 : core_arithmetic_exists_lem_1208 ∣ δ := (hu.dvd_mul_right).1 linear_recurrence_eq_lem_500
  have matrix_linear_le_lem_2088 : matrix_linear_ne_zero_lem_334 ∣ c.factorial * δ ^ K := g2.trans (mul_dvd_mul d1 (pow_dvd_pow_of_dvd matrix_linear_lt_lem_352 _))
  have t1 : witt_subspace_eq_lem_336 ∣ δ * (c.factorial * (c.factorial * δ ^ K)) := polynomial_rings_eq_lem_4406.trans (mul_dvd_mul_left _ (f2.trans (mul_dvd_mul d2 matrix_linear_le_lem_2088)))
  refine (a2.trans (mul_dvd_mul d1 (pow_dvd_pow_of_dvd t1 _))).trans ?_
  rw [show (c.factorial : ℤ) * (δ * (c.factorial * (c.factorial * δ ^ K))) ^ K =
    (c.factorial : ℤ) ^ (2 * K + 1) * δ ^ (K * K + K) by ring, mul_pow]
  exact mul_dvd_mul (pow_dvd_pow _ (by nlinarith)) (pow_dvd_pow _ (by nlinarith))

theorem ideal_exists_of_prime_lem (W : Submodule ℚ (Matrix n n ℚ)) (δ : ℤ) (k : ℕ) : ∀ U q x, q.natAbs = k → MatrixLinearNs104 W U δ q → q ≠ 0 →
    matrix_linear_prop_of_prime_lem_26 x ∈ W → (∀ w, matrix_linear_prop_of_prime_lem_26 w ∈ W → q ∣ (w * x).trace) →
    ∀ i j, q ∣ ((IsSubmoduleMatrixCardExistsPred (Fintype.card n)).factorial * δ) ^ IsSubmoduleMatrixCardExistsPred (Fintype.card n) * x i j := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro U q x hk h q0 hx ht i j
    obtain ⟨r, ⟨q', rfl⟩, r2, matrix_linear_le_lem_238⟩ := core_arithmetic_prop_lem_28 h q0 hx ht
    by_cases hr : IsUnit r
    · exact (matrix_linear_le_lem_238 hr).mul_right _
    choose y hy using r2
    obtain rfl : x = r • of y := Matrix.ext hy
    have abelianHeightsDef_526 : r ≠ 0 := left_ne_zero_of_mul q0
    have h_ne_zero_hyp_1076 : q' ≠ 0 := right_ne_zero_of_mul q0
    have lt : q'.natAbs < k := by
      rw [← hk, Int.natAbs_mul]
      have := mt Int.isUnit_iff_natAbs_eq.2 hr
      have := Int.natAbs_pos.2 abelianHeightsDef_526
      have := Int.natAbs_pos.2 h_ne_zero_hyp_1076
      nlinarith [show 2 ≤ r.natAbs by omega]
    have := ih _ lt _ q' (of y) rfl (h.mono (dvd_mul_left q' r)) h_ne_zero_hyp_1076
      (by rwa [matrix_linear_exists_of_matrix_lem_18, Submodule.smul_mem_iff _ (Int.cast_ne_zero.2 abelianHeightsDef_526)] at hx)
      (fun w hw => by
        have := ht w hw
        rwa [mul_smul_comm, trace_smul, smul_eq_mul, mul_dvd_mul_iff_left abelianHeightsDef_526] at this) i j
    rw [Matrix.smul_apply, smul_eq_mul, mul_left_comm]
    exact mul_dvd_mul_left r this

end CoreArithmeticNs1418.CombinatoricsGraphNs734
