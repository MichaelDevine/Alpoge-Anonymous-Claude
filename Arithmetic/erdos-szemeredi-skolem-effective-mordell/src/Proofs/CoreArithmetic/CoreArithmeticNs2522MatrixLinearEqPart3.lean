import Proofs.CoreArithmetic.CoreArithmeticNs2522MatrixLinearNs1424
import Proofs.TorusFourier.CoreArithmeticNs2522TorusFourierNs6

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K PolynomialRingsNs410 Matrix

variable {g k m n : ℕ} {L : AddSubgroup (PolynomialRingsStruct384 (Fin g))} {a a' a'' b b' l t : PolynomialRingsStruct384 (Fin g)}

theorem matrix_linear_eq_zero_lem_906 (a b : PolynomialRingsStruct384 (Fin g)) : linear_recurrence_eq_of_computable_lem (a + b) = linear_recurrence_eq_of_computable_lem a + linear_recurrence_eq_of_computable_lem b := by ext <;> simp [linear_recurrence_eq_of_computable_lem]

theorem matrix_linear_eq_zero_lem_852 : linear_recurrence_eq_of_computable_lem (0 : PolynomialRingsStruct384 (Fin g)) = 0 := by ext <;> simp [linear_recurrence_eq_of_computable_lem]

theorem core_arithmetic_lt_lem_550 (c : ℚ) (a : PolynomialRingsStruct384 (Fin g)) : linear_recurrence_eq_of_computable_lem (c • a) = (c : ℝ) • linear_recurrence_eq_of_computable_lem a := by ext <;> simp [linear_recurrence_eq_of_computable_lem]

theorem core_arithmetic_lt_lem_812 (c : ℕ) (a : PolynomialRingsStruct384 (Fin g)) : linear_recurrence_eq_of_computable_lem (c • a) = (c : ℝ) • linear_recurrence_eq_of_computable_lem a := by ext <;> simp [linear_recurrence_eq_of_computable_lem]

theorem core_arithmetic_lt_lem_436 (b : MatrixLinearNs1568 (Fin g) m) : linear_recurrence_eq_of_computable_lem (polynomialRingsDef_1072 b) = IsConvexMeasureExistsPred2 b := by ext <;> simp [linear_recurrence_eq_of_computable_lem, polynomialRingsDef_1072, IsConvexMeasureExistsPred2]

theorem core_arithmetic_eq_lem_15624 (a b : PolynomialRingsStruct384 (Fin g)) : sym (linear_recurrence_eq_of_computable_lem a) (linear_recurrence_eq_of_computable_lem b) = IsMatrixSumEqPred2 a b := by simp [sym, IsMatrixSumEqPred2, linear_recurrence_eq_of_computable_lem, dotProduct]

theorem core_arithmetic_eq_lem_9374 (a a' b : PolynomialRingsStruct384 (Fin g)) : IsMatrixSumEqPred2 (a + a') b = IsMatrixSumEqPred2 a b + IsMatrixSumEqPred2 a' b := by simp [IsMatrixSumEqPred2]; ring

theorem core_arithmetic_eq_lem_18646 (a b b' : PolynomialRingsStruct384 (Fin g)) : IsMatrixSumEqPred2 a (b + b') = IsMatrixSumEqPred2 a b + IsMatrixSumEqPred2 a b' := by simp [IsMatrixSumEqPred2]; ring

theorem core_arithmetic_eq_lem_12608 (c : ℚ) (a b : PolynomialRingsStruct384 (Fin g)) : IsMatrixSumEqPred2 (c • a) b = c * IsMatrixSumEqPred2 a b := by simp [IsMatrixSumEqPred2]; ring

theorem core_arithmetic_eq_lem_8026 (c : ℚ) (a b : PolynomialRingsStruct384 (Fin g)) : IsMatrixSumEqPred2 a (c • b) = c * IsMatrixSumEqPred2 a b := by simp [IsMatrixSumEqPred2]; ring

theorem core_arithmetic_eq_lem_14402 (c : ℕ) (a b : PolynomialRingsStruct384 (Fin g)) : IsMatrixSumEqPred2 (c • a) b = c * IsMatrixSumEqPred2 a b := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, core_arithmetic_eq_lem_12608]

theorem core_arithmetic_eq_lem_11608 (c : ℕ) (a b : PolynomialRingsStruct384 (Fin g)) : IsMatrixSumEqPred2 a (c • b) = c * IsMatrixSumEqPred2 a b := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, core_arithmetic_eq_lem_8026]

theorem core_arithmetic_ne_zero_lem_744 (a b : PolynomialRingsStruct384 (Fin g)) : IsMatrixSumEqPred2 a b = -IsMatrixSumEqPred2 b a := by simp [IsMatrixSumEqPred2, dotProduct_comm]

theorem core_arithmetic_eq_lem_6752 (n₀ : n ≠ 0) (a : PolynomialRingsStruct384 (Fin g)) : n • (n : ℚ)⁻¹ • a = a := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀)]

def coreArithmeticDef_1954 (l : (Fin g → ℤ) × (Fin g → ℤ)) : PolynomialRingsStruct384 (Fin g) := (fun i => l.1 i, fun i => l.2 i)

theorem core_arithmetic_iff_lem_200 (l : (Fin g → ℤ) × (Fin g → ℤ)) : linear_recurrence_eq_of_computable_lem (coreArithmeticDef_1954 l) = polynomial_rings_ne_zero_of_matrix_abs_lem l := by
  ext <;> simp [linear_recurrence_eq_of_computable_lem, polynomial_rings_ne_zero_of_matrix_abs_lem, coreArithmeticDef_1954]

theorem core_arithmetic_iff_lem_522 : a ∈ MatrixLinearNs2444 (Fin g) ↔ ∃ l, a = coreArithmeticDef_1954 l := by
  constructor
  · rintro ⟨h₁, h₂⟩
    choose x hx using fun i => AddSubgroup.mem_zmultiples_iff.1 (h₁ i trivial)
    choose y hy using fun i => AddSubgroup.mem_zmultiples_iff.1 (h₂ i trivial)
    exact ⟨(x, y), by ext <;> simp [coreArithmeticDef_1954, ← hx, ← hy]⟩
  · rintro ⟨l, rfl⟩
    exact ⟨fun i _ => ⟨l.1 i, by simp [coreArithmeticDef_1954]⟩, fun i _ => ⟨l.2 i, by simp [coreArithmeticDef_1954]⟩⟩

theorem inj_mem_lem_12 (l : (Fin g → ℤ) × (Fin g → ℤ)) : coreArithmeticDef_1954 l ∈ MatrixLinearNs2444 (Fin g) :=
  core_arithmetic_iff_lem_522.2 ⟨l, rfl⟩

theorem inj_eq_lem_148 : Function.Injective (linear_recurrence_eq_of_computable_lem : PolynomialRingsStruct384 (Fin g) → V (Fin g)) := fun a b h => by
  ext i
  exacts [Rat.cast_injective (α := ℝ) (congrFun (congrArg Prod.fst h) i),
    Rat.cast_injective (α := ℝ) (congrFun (congrArg Prod.snd h) i)]

theorem core_arithmetic_eq_lem_9014 (ha : a ∈ MatrixLinearNs2444 (Fin g)) (hb : b ∈ MatrixLinearNs2444 (Fin g)) : ∃ z : ℤ, IsMatrixSumEqPred2 a b = z := by
  obtain ⟨l, rfl⟩ := core_arithmetic_iff_lem_522.1 ha
  obtain ⟨l', rfl⟩ := core_arithmetic_iff_lem_522.1 hb
  exact ⟨l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1, by simp [IsMatrixSumEqPred2, coreArithmeticDef_1954, dotProduct]⟩

theorem core_arithmetic_mem_lem_446 (h : ∀ l ∈ MatrixLinearNs2444 (Fin g), ∃ z : ℤ, IsMatrixSumEqPred2 l a = z) : a ∈ MatrixLinearNs2444 (Fin g) := by
  obtain ⟨l, e⟩ := torus_fourier_exists_lem_2 (x := linear_recurrence_eq_of_computable_lem a) fun l => (h _ (inj_mem_lem_12 l)).imp fun z hz => by
    rw [← core_arithmetic_iff_lem_200, core_arithmetic_eq_lem_15624, hz, Rat.cast_intCast]
  exact core_arithmetic_iff_lem_522.2 ⟨l, inj_eq_lem_148 (by rw [e, core_arithmetic_iff_lem_200])⟩

theorem matrix_linear_exists_lem_1302 {x : V (Fin g)} (h : IsRat x) : ∃ a, linear_recurrence_eq_of_computable_lem a = x := by
  obtain ⟨m, l, m₀, h⟩ := h
  exact ⟨(m : ℚ)⁻¹ • coreArithmeticDef_1954 l, by
    rw [core_arithmetic_lt_lem_550, core_arithmetic_iff_lem_200, ← h, Rat.cast_inv, Rat.cast_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 m₀)]⟩

theorem core_arithmetic_exists_lem_90 (a : PolynomialRingsStruct384 (Fin g)) : ∃ n ≠ 0, n • a ∈ MatrixLinearNs2444 (Fin g) := by
  have key (x : ℚ) (m : ℕ) (h : x.den ∣ m) : m • x ∈ AddSubgroup.zmultiples (1 : ℚ) := by
    obtain ⟨c, rfl⟩ := h
    exact ⟨c * x.num, by simp [mul_comm x.den, mul_assoc]⟩
  refine ⟨(∏ i, (a.1 i).den) * ∏ i, (a.2 i).den, by positivity, fun i _ => key _ _ ?_, fun i _ => key _ _ ?_⟩
  · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_right _
  · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _

theorem core_arithmetic_mem_lem_1314 (h : m • a ∈ L) (hm : m ∣ n) : n • a ∈ L := by
  obtain ⟨c, rfl⟩ := hm
  rw [mul_comm, mul_smul]
  exact nsmul_mem h c

namespace ConvexMeasureNs1152
variable {u v : AddMonoid.End (PolynomialRingsStruct384 (Fin g) ⧸ L)}

theorem add (h : ConvexMeasureNs1152 u n a a') (h' : ConvexMeasureNs1152 u n b b') : ConvexMeasureNs1152 u n (a + b) (a' + b') := by
  rw [ConvexMeasureNs1152, smul_add, smul_add, QuotientAddGroup.mk_add, QuotientAddGroup.mk_add, map_add, h, h']

theorem polynomial_rings_eq_zero_lem_4 (h : ConvexMeasureNs1152 u n a a') (c : ℕ) : ConvexMeasureNs1152 u n (c • a) (c • a') := by
  rw [ConvexMeasureNs1152, smul_comm, smul_comm _ c, QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_nsmul, map_nsmul, h]

theorem core_arithmetic_ne_zero_lem_4 (h : ConvexMeasureNs1152 u (n * m) a a') : ConvexMeasureNs1152 u n ((m : ℚ)⁻¹ • a) ((m : ℚ)⁻¹ • a') := by
  rwa [ConvexMeasureNs1152, smul_smul, smul_smul, ← mul_inv, ← Nat.cast_mul]

theorem mono (h : ConvexMeasureNs1152 u n a a') (n₀ : n ≠ 0) (hm : m ∣ n) : ConvexMeasureNs1152 u m a a' := by
  obtain ⟨c, rfl⟩ := hm
  simpa only [core_arithmetic_eq_lem_6752 (right_ne_zero_of_mul n₀)] using h.core_arithmetic_ne_zero_lem_4.polynomial_rings_eq_zero_lem_4 c

theorem core_arithmetic_mem_of_norm_lem (h : ConvexMeasureNs1152 u n a a') (h' : ConvexMeasureNs1152 u n a a'') (n₀ : n ≠ 0) : ∃ l ∈ L, a'' = a' + n • l :=
  ⟨_, QuotientAddGroup.eq.1 (h.symm.trans h'), by
    rw [smul_add, smul_neg, core_arithmetic_eq_lem_6752 n₀, core_arithmetic_eq_lem_6752 n₀, add_neg_cancel_left]⟩

theorem core_arithmetic_mem_lem_36 (h : ConvexMeasureNs1152 u n a a') (n₀ : n ≠ 0) (ha : m • a ∈ L) : m • a' ∈ L := by
  have e := (h.mono n₀ (one_dvd n)).polynomial_rings_eq_zero_lem_4 m
  rw [ConvexMeasureNs1152, Nat.cast_one, inv_one, one_smul, one_smul, (QuotientAddGroup.eq_zero_iff _).2 ha, map_zero] at e
  exact (QuotientAddGroup.eq_zero_iff _).1 e.symm

theorem polynomial_rings_eq_lem_18 (h : ConvexMeasureNs1152 (v * u) n a a'') (h' : ConvexMeasureNs1152 u n a a') : ConvexMeasureNs1152 v n a' a'' := by
  rw [ConvexMeasureNs1152, ← h', ← h]
  rfl

end ConvexMeasureNs1152

namespace PolynomialRingsNs1366
variable {Γ : Subgroup (RingAut ℂ)} {X : PolynomialRingsNs1366 g k Γ} {σ : Γ}

variable (X) in
theorem abs_ne_zero_of_finrank_lem (a : PolynomialRingsStruct384 (Fin g)) : ∃ n ≠ 0, n • a ∈ X.lattice := by
  obtain ⟨n, n₀, h⟩ := core_arithmetic_exists_lem_90 a
  exact ⟨k * n, mul_ne_zero X.ne_zero n₀, by rw [mul_smul]; exact X.exponent _ h⟩

theorem core_arithmetic_eq_lem_9014 (ha : a ∈ X.lattice) (hb : b ∈ X.lattice) : ∃ z : ℤ, IsMatrixSumEqPred2 a b = z :=
  CoreArithmeticNs2522.core_arithmetic_eq_lem_9014 (X.le ha) (X.le hb)

theorem polynomial_rings_exists_lem_268 (σ : Γ) (n₀ : n ≠ 0) (a : PolynomialRingsStruct384 (Fin g)) : ∃ a', ConvexMeasureNs1152 (X.action σ) n a a' := by
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (X.action σ ((n : ℚ)⁻¹ • a : PolynomialRingsStruct384 (Fin g)))
  exact ⟨n • y, by rw [ConvexMeasureNs1152, smul_comm, core_arithmetic_eq_lem_6752 n₀, hy]⟩

theorem ConvexMeasureNs1152.polynomial_rings_eq_lem_88 {m : ℕ} (n₀ : n ≠ 0) (hm : m ∣ n) (h : ConvexMeasureNs1152 (X.action σ) n a a') : ConvexMeasureNs1152 (X.action σ) m a a' :=
  h.mono n₀ hm

theorem core_arithmetic_exists_lem_176 (h : ConvexMeasureNs1152 (X.action σ) n a a') : ConvexMeasureNs1152 (X.action σ⁻¹) n a' a :=
  ConvexMeasureNs1152.polynomial_rings_eq_lem_18 (by rw [← map_mul, inv_mul_cancel, map_one]; rfl) h

theorem core_arithmetic_mem_lem_496 (σ : Γ) (n₀ : n ≠ 0) (a' : PolynomialRingsStruct384 (Fin g)) :
    ∃ a, ConvexMeasureNs1152 (X.action σ) n a a' ∧ ∀ m : ℕ, m • a' ∈ X.lattice → m • a ∈ X.lattice :=
  (polynomial_rings_exists_lem_268 σ⁻¹ n₀ a').imp fun _ h => ⟨by simpa only [inv_inv] using core_arithmetic_exists_lem_176 h, fun _ => h.core_arithmetic_mem_lem_36 n₀⟩

theorem core_arithmetic_eq_lem_15688 {b b' : PolynomialRingsStruct384 (Fin g)} (n₀ : n ≠ 0) (ha : n • a ∈ X.lattice) (hb : n • b ∈ X.lattice)
    (h : ConvexMeasureNs1152 (X.action σ) (2 * n) a a') (h' : ConvexMeasureNs1152 (X.action σ) (2 * n) b b') :
    σ.1 (ex (IsMatrixSumEqPred2 a b : ℚ)) = ex (IsMatrixSumEqPred2 a' b' : ℚ) := by
  obtain ⟨m, m₀, e⟩ := X.pairing σ a b
  have n₁ : 2 * n ≠ 0 := by positivity
  have N₀ : 2 * n * m ≠ 0 := by positivity
  obtain ⟨x, hx⟩ := polynomial_rings_exists_lem_268 (X := X) σ N₀ a
  obtain ⟨y, hy⟩ := polynomial_rings_exists_lem_268 (X := X) σ N₀ b
  rw [e x y (hx.mono N₀ (dvd_mul_left _ _)) (hy.mono N₀ (dvd_mul_left _ _))]
  obtain ⟨l, hl, rfl⟩ := h.core_arithmetic_mem_of_norm_lem (hx.mono N₀ (dvd_mul_right _ _)) n₁
  obtain ⟨l', hl', rfl⟩ := h'.core_arithmetic_mem_of_norm_lem (hy.mono N₀ (dvd_mul_right _ _)) n₁
  obtain ⟨z₁, h₁⟩ := core_arithmetic_eq_lem_9014 (h.core_arithmetic_mem_lem_36 n₁ ha) hl'
  obtain ⟨z₂, h₂⟩ := core_arithmetic_eq_lem_9014 hl (h'.core_arithmetic_mem_lem_36 n₁ hb)
  obtain ⟨z₃, h₃⟩ := core_arithmetic_eq_lem_9014 hl hl'
  refine PolynomialRingsNs1402.complex_analytic_exists_lem_2 (z₁ + z₂ + 2 * n * n * z₃) ?_
  rw [core_arithmetic_eq_lem_14402] at h₁
  rw [core_arithmetic_eq_lem_11608] at h₂
  simp only [core_arithmetic_eq_lem_9374, core_arithmetic_eq_lem_18646, core_arithmetic_eq_lem_14402, core_arithmetic_eq_lem_11608, h₃]
  norm_cast
  push_cast
  linear_combination 2 * h₁ + 2 * h₂

end PolynomialRingsNs1366

end CoreArithmeticNs2522
