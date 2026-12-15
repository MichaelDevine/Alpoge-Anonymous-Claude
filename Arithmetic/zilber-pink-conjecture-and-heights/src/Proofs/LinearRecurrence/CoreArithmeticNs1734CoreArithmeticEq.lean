import Proofs.CoreArithmetic.CoreArithmeticNs1734Prime186

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734
open Matrix PolynomialRingsNs280
open PolynomialRingsNs1684 (ArtinGaloisNs2550 ConvexMeasureSitesNs Eqv matrixMatrixDef_106 CoreArithmeticNs3878)
variable {D : PolynomialRingsNs280} {p n : ℕ}
theorem core_arithmetic_eq_lem_9512 (α β : CoreArithmeticNs1920 D.n ℚ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 (α * β) y = CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 α (CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 β y) := by
  unfold CoreArithmeticNs3762.mvpoly_poly_eq_lem_4
  rw [mulVec_mulVec]
  exact congrArg (· *ᵥ y) (Matrix.map_mul (f := Rat.castHom ℝ))
theorem matrix_linear_ne_zero_lem_240 (y : IsPolynomialRingsEqPred490 D.n ℝ) : CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 (1 : CoreArithmeticNs1920 D.n ℚ) y = y := by
  unfold CoreArithmeticNs3762.mvpoly_poly_eq_lem_4
  rw [Matrix.map_one _ Rat.cast_zero Rat.cast_one, one_mulVec]
theorem coeff_eq_zero_lem_218 : D.Hom D 1 := ⟨fun x => by simp, fun y h => show CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 1 y ∈ D.X by rwa [matrix_linear_ne_zero_lem_240]⟩
theorem sum_mem_lem_286 {α β : CoreArithmeticNs1920 D.n ℚ} (a : D.Hom D α) (b : D.Hom D β) : D.Hom D (α * β) :=
  ⟨fun x => by rw [Matrix.mul_assoc, b.1, ← Matrix.mul_assoc, a.1, mulVec_mulVec, Matrix.mul_assoc],
    fun y h => show CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 (α * β) y ∈ D.X by rw [core_arithmetic_eq_lem_9512]; exact a.2 _ (b.2 y h)⟩
theorem complex_analytic_ne_zero_lem_18 : CoreArithmeticNs3762.ArtinGaloisNs3002 D D 1 1 := ⟨one_pos, coeff_eq_zero_lem_218, 1, coeff_eq_zero_lem_218, mul_one _, mul_one _, fun i j => by
  constructor <;> simp only [Matrix.one_apply] <;> split_ifs <;> simp⟩
theorem linear_recurrence_mem_lem_16 {α : CoreArithmeticNs1920 D.n ℚ} (a : D.Hom D α) (x z : IsPolynomialRingsEqPred490 D.n ℚ) : ad D.L ℚ (α *ᵥ x) *ᵥ α *ᵥ z = α *ᵥ ad D.L ℚ x *ᵥ z := by
  rw [mulVec_mulVec, mulVec_mulVec, a.1]
theorem submodule_mem_lem_98 (β : CoreArithmeticNs1920 D.n ℚ) {U : MatrixLinearNs1520 D.n} {y : IsPolynomialRingsEqPred490 D.n ℝ} (h : y ∈ matrixLinearDef_666 U) : CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 β y ∈ matrixLinearDef_666 (U.map β.mulVecLin) := by
  refine (Submodule.span_le (p := (matrixLinearDef_666 (U.map β.mulVecLin)).comap (β.map (Rat.cast : ℚ → ℝ)).mulVecLin)).2 ?_ h
  rintro _ ⟨x, hx, rfl⟩
  exact Submodule.subset_span ⟨_, ⟨x, hx, rfl⟩, funext fun i => RingHom.map_mulVec (Rat.castHom ℝ) β x i⟩
variable {α β δ δ' : CoreArithmeticNs1920 D.n ℚ} {𝔱 : MatrixLinearNs1520 D.n} {x : IsPolynomialRingsEqPred490 D.n ℝ}
theorem LinearRecurrenceNs158.map (h : LinearRecurrenceNs158 D 𝔱 x) (b : D.Hom D β) (e : β * α = 1) (e' : α * β = 1) :
    LinearRecurrenceNs158 D (𝔱.map β.mulVecLin) (CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 β x) := by
  refine ⟨⟨b.2 x h.1.1, ?_, submodule_mem_lem_98 β h.1.2.2⟩, fun z => ⟨?_, fun k => ⟨α *ᵥ z, (h.2 _).2 fun a ha => ?_, ?_⟩⟩⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩
    exact ⟨_, h.1.2.1 a ha a' ha', (linear_recurrence_mem_lem_16 b a a').symm⟩
  · rintro ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩
    exact (linear_recurrence_mem_lem_16 b a' a).trans (by rw [(h.2 a).1 ha a' ha', mulVec_zero])
  · have := linear_recurrence_mem_lem_16 b a (α *ᵥ z)
    rw [mulVec_mulVec z β α, e, one_mulVec, show ad D.L ℚ (β *ᵥ a) *ᵥ z = 0 from k _ ⟨a, ha, rfl⟩] at this
    rw [← one_mulVec (ad D.L ℚ a *ᵥ _), ← e', ← mulVec_mulVec, ← this, mulVec_zero]
  · show β *ᵥ α *ᵥ z = z
    rw [mulVec_mulVec, e, one_mulVec]
theorem LinearRecurrenceNs20.map (h : LinearRecurrenceNs20 D 𝔱 δ) (a : D.Hom D α) (b : D.Hom D β) (e : β * α = 1) (e' : α * β = 1) :
    LinearRecurrenceNs20 D (𝔱.map β.mulVecLin) (β * δ * α) := by
  refine ⟨sum_mem_lem_286 (sum_mem_lem_286 b h.1) a, ?_, ?_⟩
  · rw [det_mul, det_mul, mul_right_comm, ← det_mul, e, det_one, one_mul]
    exact h.2.1
  · rintro _ ⟨z, hz, rfl⟩
    show _ *ᵥ β *ᵥ z = β *ᵥ z
    rw [mulVec_mulVec, Matrix.mul_assoc, e', Matrix.mul_one, ← mulVec_mulVec, h.2.2 z hz]
theorem LinearRecurrenceNs20.mul (h : LinearRecurrenceNs20 D 𝔱 δ) (h' : LinearRecurrenceNs20 D 𝔱 δ') : LinearRecurrenceNs20 D 𝔱 (δ * δ') := ⟨sum_mem_lem_286 h.1 h'.1,
  det_mul δ δ' ▸ mul_ne_zero h.2.1 h'.2.1, fun a ha => by rw [← mulVec_mulVec, h'.2.2 a ha, h.2.2 a ha]⟩
theorem LinearRecurrenceNs20.pow (h : LinearRecurrenceNs20 D 𝔱 δ) (k : ℕ) : LinearRecurrenceNs20 D 𝔱 (δ ^ k) := by
  induction k with
  | zero => exact pow_zero δ ▸ ⟨coeff_eq_zero_lem_218, by simp, fun a _ => one_mulVec a⟩
  | succ k ih => exact pow_succ δ k ▸ ih.mul h
def val_lt_lem_128 {R : Type} [Ring R] {a b : R} (e : b * a = 1) (e' : a * b = 1) : R →+* R where
  toFun z := b * z * a
  map_one' := by rw [mul_one, e]
  map_mul' z z' := by simp only [mul_assoc]; rw [← mul_assoc a b, e', one_mul]
  map_zero' := by simp
  map_add' z z' := by rw [mul_add, add_mul]
theorem linear_recurrence_eq_lem_724 {R : Type} [Ring R] {z : R} {k : ℕ} (hk : 0 < k) (h : IsIntegral ℤ (z ^ k)) : IsIntegral ℤ z :=
  let ⟨f, m, e⟩ := h
  ⟨Polynomial.expand ℤ k f, m.expand hk, by rw [← Polynomial.aeval_def, Polynomial.expand_aeval]; exact e⟩
theorem CoreArithmeticNs3878.mul {N : ℕ} {γ : CoreArithmeticNs1920 n ℚ} (h : CoreArithmeticNs3878 N γ) {k : ℕ} (hk : 0 < k) : CoreArithmeticNs3878 (k * N) γ := by
  obtain ⟨h0, h1, A, B, a, b⟩ := h
  have : ∀ A : CoreArithmeticNs1920 n ℤ, matrixMatrixDef_106 ((k : ℤ) • A) = (k : ℚ) • matrixMatrixDef_106 A := fun A => Matrix.ext fun i j => by
    simp only [matrixMatrixDef_106, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
  exact ⟨Nat.mul_pos hk h0, h1, (k : ℤ) • A, (k : ℤ) • B, by rw [this, a, smul_smul, Nat.cast_mul],
    by rw [this, b, smul_smul, Nat.cast_mul]⟩
theorem core_arithmetic_exists_of_coprime_lem (hp : p.Prime) {N E : ℕ} {γ : CoreArithmeticNs1920 n ℚ} {A : CoreArithmeticNs1920 n ℤ} (h0 : 0 < N) (a : matrixMatrixDef_106 A = (N : ℚ) • γ) (hE : N ≤ p ^ E)
    (h : ∀ q : primeDef_186 p, CoreArithmeticNs816 q 1 (matrix_linear_prop_lem_860 p γ)) : ∃ B, matrixMatrixDef_106 B = ((p ^ E : ℕ) : ℚ) • γ := by
  have : ∀ i j, ∃ k, p ^ E = (γ i j).den * k := fun i j => by
    have h1 := Nat.eq_prime_pow_of_unique_prime_dvd (p := p) (γ i j).den_ne_zero fun {l} hl e => by_contra fun e' =>
      norm_lt_lem_68 (h ⟨⟨l, hl⟩, e'⟩ i j) e
    have h2 : γ i j = Rat.divInt (A i j) N := by
      rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast h0.ne'), mul_comm]
      exact (congrFun (congrFun a i) j).symm
    have h3 : (γ i j).den ≤ N := Nat.le_of_dvd h0 (Int.natCast_dvd_natCast.1 (h2 ▸ Rat.den_dvd _ _))
    rw [h1] at h3 ⊢
    exact pow_dvd_pow p ((Nat.pow_le_pow_iff_right hp.one_lt).1 (h3.trans hE))
  choose k hk using this
  refine ⟨.of fun i j => (γ i j).num * k i j, Matrix.ext fun i j => ?_⟩
  simp only [matrixMatrixDef_106, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, of_apply, Int.cast_mul, Int.cast_natCast,
    ← Rat.mul_den_eq_num]
  rw [hk i j, Nat.cast_mul]
  ring
theorem matrix_prime_eq_of_det_lem {γ : CoreArithmeticNs1920 n ℚ} (h : γ.det ≠ 0) {a : CoreArithmeticNs1920 n (PolynomialRingsNs402 p)} (e : matrix_linear_prop_lem_860 p γ * a = 1) : matrix_linear_prop_lem_860 p γ⁻¹ = a := by
  rw [← Matrix.mul_one (matrix_linear_prop_lem_860 p γ⁻¹), ← e, ← Matrix.mul_assoc, ← matrix_eq_lem_1392, nonsing_inv_mul _ (Ne.isUnit h), convex_measure_eq_lem_3208, Matrix.one_mul]

theorem linear_recurrence_prop_of_prime_lem_4 {C : D.LinearRecurrenceNs6} {v : ArtinGaloisNs2550 p} [Fact p.Prime] {r₀ c F E N₀ d₀ : ℕ} {y : IsPolynomialRingsEqPred490 D.n ℝ} {u : ℕ → CoreArithmeticNs1920 D.n ℤ} {w : ℕ → matrixLinearDef_768 D.n}
    {γ γ' a w' : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)} {δ₀ : CoreArithmeticNs1920 D.n ℚ} (hr : ConvexMeasureSitesNs p (3 * r₀)) (hu : MatrixLinearNs2860 u γ) (hw : MatrixLinearNs2860 (fun M => (w M).1) w')
    (e : γ * γ' = 1) (hγ : ∀ q, CoreArithmeticNs816 q 1 γ') (e₁ : a * w' = 1) (ha : ∀ q, CoreArithmeticNs816 q 1 a) (m : LinearRecurrenceNs158 D 𝔱 x)
    (ta : ∀ z ∈ 𝔱, γ *ᵥ w' *ᵥ coreArithmeticDef_2748 p z = w' *ᵥ coreArithmeticDef_2748 p z) (i₀ : LinearRecurrenceNs20 D 𝔱 δ₀) (n₀ : CoreArithmeticNs3878 N₀ δ₀) (fx : ∀ z, δ₀ *ᵥ z = z ↔ z ∈ 𝔱)
    (sep : (minpoly ℚ δ₀).Separable ∧ D.n ≤ (minpoly ℚ δ₀).natDegree - 1 + Module.finrank ℚ 𝔱)
    (den : ∀ δ (N : ℕ), LinearRecurrenceNs20 D 𝔱 δ → 0 < N → IsIntegral ℤ ((N : ℚ) • δ) → ∃ d ≤ d₀, CoreArithmeticNs3878 (d * N) δ)
    (i : LinearRecurrenceNs20 D 𝔱 δ) (int : IsIntegral ℤ ((p : ℚ) ^ c • δ)) (hF : 0 < F) (IsArtinGaloisLtPred82 : w' * matrix_linear_prop_lem_860 p (δ ^ F) = γ ^ (c * F) * w')
    (matrix_linear_eq_lem_9940 : ∀ q : primeDef_186 p, q.1.1 ∣ 3 * r₀ → (w' * matrix_linear_prop_lem_860 p δ).map (· q) = (γ ^ c * w').map (· q))
    (st : ∀ M, ConvexMeasureSitesNs p M → w M ∈ D.core_arithmetic_eq_of_matrix_lem_476 3 ∧ PolynomialRingsNs1684.CoreArithmeticNs24 C v E M y (arithmeticAction (w M) x) ∧ PolynomialRingsNs1684.CoreArithmeticNs24 C v E M (arithmeticAction (w M) x) y)
    (b₁ : N₀ ≤ E) (b₂ : d₀ * p ^ c ≤ E) (b₃ : d₀ + (c + 1) * F ≤ E) : CoreArithmeticNs1450.PolynomialRingsNs1332 C v r₀ y u c E F x w 𝔱 δ₀ δ := by
  have hp : p.Prime := Fact.out
  have e₂ : w' * a = 1 := mul_eq_one_comm.1 e₁
  have key : ∀ M (k : ℕ) (z : CoreArithmeticNs1920 D.n ℚ) (q : primeDef_186 p), ConvexMeasureSitesNs p M → (w' * matrix_linear_prop_lem_860 p z).map (· q) = (γ ^ k * w').map (· q) →
      CoreArithmeticNs816 q 1 (matrix_linear_prop_lem_860 p z) ∧ CoreArithmeticNs816 q ‖(M : ℚ_[q.1.1])‖ (matrix_linear_prop_lem_860 p (matrixMatrixDef_106 (w M).1 * z) - matrix_linear_prop_lem_860 p (matrixMatrixDef_106 (u M ^ k * (w M).1))) := fun M k z q l h => by
    have h0 : CoreArithmeticNs816 q ‖(M : ℚ_[q.1.1])‖ (w' * matrix_linear_prop_lem_860 p z - γ ^ k * w') := fun i j => by
      exact (norm_eq_zero.2 (sub_eq_zero.2 (congrFun (congrFun h i) j))).trans_le (norm_nonneg _)
    have h1 : CoreArithmeticNs816 q 1 (matrix_linear_prop_lem_860 p z) := by
      rw [← Matrix.one_mul (matrix_linear_prop_lem_860 p z), ← e₁, Matrix.mul_assoc]
      exact (ha q).polynomial_rings_eq_of_matrix_lem_20 (h0.core_arithmetic_eq_lem_12460 (norm_le_lem_1184 q M) ((hu.int.pow k).polynomial_rings_eq_of_matrix_lem_20 hw.int))
    have h2 := norm_le_lem_270.1 (hw M l.1 l.2.2) q
    refine ⟨h1, ?_⟩
    rw [matrix_eq_lem_1324, matrix_eq_lem_1064, matrix_eq_lem_1392, matrix_eq_lem_1392, matrix_eq_lem_2774]
    exact ((h2.matrix_det_eq_zero_lem_2 (core_arithmetic_le_lem_1774 (norm_nonneg _)) (norm_nonneg _) (core_arithmetic_eq_lem_18032 _) h1).trans h0).trans
      (((norm_le_lem_270.1 (hu M l.1 l.2.2) q).computable_eq_lem (norm_nonneg _) (core_arithmetic_eq_lem_18032 _) hu.int k).matrix_det_eq_zero_lem_2 h2 (norm_nonneg _)
        ((core_arithmetic_eq_lem_18032 _).pow k) hw.int).symm
  refine ⟨⟨m.1, m.2, fun z => (fx z).symm⟩, ⟨i₀.1, N₀, b₁, n₀⟩, sep, fun M l => ⟨(st M l).1, fun M' l' d => ?_⟩,
    ⟨hF, by nlinarith, i.1, i.2.2, ?_, ?_, int, fun M l => polynomial_rings_prop_of_abs_lem_30 l.1 (norm_le_lem_270.2 fun q => (key M _ _ q l (by rw [IsArtinGaloisLtPred82])).2)⟩,
    fun j => ?_, fun M l => (st M l).2, fun M l z hz k => ?_⟩
  · exact combinatorics_graph_eq_of_coprime_lem_2 l.1 l.2.2 (norm_le_lem_270.2 fun q => (norm_le_lem_270.1 (hw M l.1 l.2.2) q).trans
      ((norm_le_lem_270.1 (hw M' l'.1 l'.2.2) q).mono (ideal_dvd_lem_2 q d)).symm)
  · obtain ⟨d, h1, h2⟩ := den δ (p ^ c) i (pow_pos hp.pos c) (by exact_mod_cast int)
    exact ⟨_, (Nat.mul_le_mul_right _ h1).trans b₂, h2⟩
  · obtain ⟨d, h1, h2, h3, A, B, hA, hB⟩ := den (δ ^ F) (p ^ (c * F)) (i.pow F) (pow_pos hp.pos _)
      (by rw [Nat.cast_pow, pow_mul, ← smul_pow]; exact int.pow F)
    have h4 : d * p ^ (c * F) ≤ p ^ E := (Nat.mul_le_mul_right _ (Nat.lt_pow_self hp.one_lt).le).trans
      (by rw [← pow_add]; exact Nat.pow_le_pow_right hp.pos (by nlinarith))
    obtain ⟨A', hA'⟩ := core_arithmetic_exists_of_coprime_lem hp h2 hA h4 fun q => (key _ _ _ q hr (by rw [IsArtinGaloisLtPred82])).1
    obtain ⟨B', hB'⟩ := core_arithmetic_exists_of_coprime_lem hp h2 hB h4 fun q => by
      rw [matrix_prime_eq_of_det_lem h3 (a := a * γ' ^ (c * F) * w') (mul_eq_one_comm.1 (by
        rw [Matrix.mul_assoc, IsArtinGaloisLtPred82, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ w',
          ← (show Commute γ' γ from (mul_eq_one_comm.1 e).trans e.symm).mul_pow, mul_eq_one_comm.1 e, one_pow,
          Matrix.one_mul, e₁]))]
      exact ((ha q).polynomial_rings_eq_of_matrix_lem_20 ((hγ q).pow _)).polynomial_rings_eq_of_matrix_lem_20 hw.int
    exact ⟨pow_pos hp.pos E, h3, A', B', hA', hB'⟩
  · have l : ConvexMeasureSitesNs p ((3 * r₀) ^ (j + 1)) := ⟨pow_pos hr.1 _, hr.2.1.trans (dvd_pow_self _ j.succ_ne_zero), hr.2.2.pow_left _⟩
    obtain ⟨d, A, -, h1, h2⟩ := core_arithmetic_ne_zero_lem_692 {q : primeDef_186 p | q.1.1 ∣ 3 * r₀} l.1 fun q hq => matrix_eq_lem_1244 _ _ ▸ (key _ c δ q l (matrix_linear_eq_lem_9940 q hq)).2
    refine ⟨d, A, Nat.coprime_of_dvd fun k hk h3 h4 => h1 ⟨⟨k, hk⟩, fun h5 => ?_⟩ h4 h3, h2⟩
    exact hk.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hr.2.2 h4 (dvd_of_eq h5))
  · let Z : CoreArithmeticNs1920 D.n ℤ := .of fun i _ => z i
    have h1 : γ * (w' * matrix_linear_prop_lem_860 p (matrixMatrixDef_106 Z)) = w' * matrix_linear_prop_lem_860 p (matrixMatrixDef_106 Z) := Matrix.ext fun i _ => congrFun (ta _ hz) i
    refine combinatorics_graph_eq_of_coprime_lem_2 (A := u M * ((w M).1 * Z)) (B := (w M).1 * Z) l.1 l.2.2 (norm_le_lem_270.2 fun q => ?_) k k
    have h2 := (norm_le_lem_270.1 (hw M l.1 l.2.2) q).matrix_det_eq_zero_lem_2 (core_arithmetic_le_lem_1774 (norm_nonneg _)) (norm_nonneg _) (core_arithmetic_eq_lem_18032 _) (core_arithmetic_eq_lem_18032 Z)
    rw [matrix_eq_lem_1324, matrix_eq_lem_1324, matrix_eq_lem_1392, matrix_eq_lem_1392]
    exact ((norm_le_lem_270.1 (hu M l.1 l.2.2) q).matrix_det_eq_zero_lem_2 h2 (norm_nonneg _) (core_arithmetic_eq_lem_18032 _) (hw.int.polynomial_rings_eq_of_matrix_lem_20 (core_arithmetic_eq_lem_18032 Z))).trans (h1.symm ▸ h2.symm)

end PureShimura.CoreArithmeticNs1734
