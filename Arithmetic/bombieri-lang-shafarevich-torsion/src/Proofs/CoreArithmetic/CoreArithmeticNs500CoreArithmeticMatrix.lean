import Proofs.CoreArithmetic.CoreArithmeticNs500CoreArithmeticLt
import Proofs.CoreArithmetic.CoreArithmeticNs500CoreArithmeticExists

namespace CoreArithmeticNs2522.AbelianHeightsNs4.CoreArithmeticNs500

open CoreArithmeticNs1168.K PolynomialRingsNs410 SchemesCurvesGaloisNs4 PolynomialRingsNs1366

variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)}

theorem core_arithmetic_prop_of_matrix_lem_144 {Ω : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (PolynomialRingsStruct384 (Fin g))} {q : ℕ}
    {F : V (Fin g) → ℂ} (h : MatrixLinearNs1424 Ω Λ q F) (c : ℂ) : MatrixLinearNs1424 Ω Λ q (c • F) :=
  ⟨h.1.smul c, fun l hl => funext fun x => by
    have := congrFun (h.2 l hl) x
    simp only [mvpoly_poly_eq_lem_4, Pi.smul_apply, smul_eq_mul] at this ⊢
    rw [mul_left_comm, this]⟩

theorem core_arithmetic_prop_of_prime_lem_88 (red : ArtinGaloisReductionNs) {X : PolynomialRingsNs1366 g k Γ} {N : ℕ} (N₀ : N ≠ 0)
    (four : 4 ∣ N) (form : ∀ b, MatrixLinearNs1424 X.Ω X.lattice (N ^ 2) (matrixDef_834 N X.Ω b)) {p : ℕ}
    [Fact p.Prime] (p₂ : p ≠ 2) {e : AlgebraicNumbers →+* ℂ} {ι : AlgebraicNumbers →+* PadicAlgCl p} {σ : Γ} {γ : RingAut AlgebraicNumbers}
    (hσ : ∀ z, σ.1 (e z) = e (γ z)) (hγ : IsNormAbsPrimeLePred ι 1 γ) {y : MatrixLinearNs1568 (Fin g) 8 → AlgebraicNumbers}
    (hy : PolynomialRingsRepresentsNs e y (matrixMatrixDef_44 8 X.Ω)) (core_arithmetic_eq_of_matrix_lem_476 : IsNormPrimeNeZeroPred ι y) (polynomial_rings_prop_lem_2038 : X.WittSubspacePointsNs4 σ (matrixDef_834 N X.Ω)) :
    X.IsAbelianHeightsEqZeroPred12 σ p := by
  obtain ⟨c, hc⟩ := four
  have c₀ : 0 < c := Nat.pos_of_ne_zero fun h => N₀ (by rw [hc, h, mul_zero])
  have h4 : c * 4 = N := by rw [hc, mul_comm]
  obtain ⟨d, -, hd⟩ := polynomial_rings_prop_lem_2038
  intro n P hn hP
  refine core_arithmetic_eq_lem_15348 (fun m m₀ P => core_arithmetic_exists_lem_12 _ m₀ P) (X.action σ) Fact.out (l := k * c)
    (mul_ne_zero X.ne_zero c₀.ne') (fun m Q hm hQ => ?_) n P hn hP
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective Q
  have m₀ : m ≠ 0 := by rintro rfl; exact hm (dvd_zero p)
  have ht : m • t ∈ X.lattice := (QuotientAddGroup.eq_zero_iff _).1 (by rw [QuotientAddGroup.mk_nsmul]; exact hQ)
  obtain ⟨t', mv⟩ := X.polynomial_rings_exists_lem_268 σ (n := 2 * m) (by positivity) t
  have act : X.action σ (t : PolynomialRingsStruct384 (Fin g) ⧸ X.lattice) = t' := by
    have h₁ := ConvexMeasureNs1152.polynomial_rings_eq_lem_88 (by positivity) (one_dvd _) mv
    rwa [ConvexMeasureNs1152, Nat.cast_one, inv_one, one_smul, one_smul] at h₁
  have ht' : m • t' ∈ X.lattice := mv.core_arithmetic_mem_lem_36 (by positivity) ht
  have val (b) : σ.1 (matrixDef_834 N X.Ω b (linear_recurrence_eq_of_computable_lem t)) = d * matrixDef_834 N X.Ω b (linear_recurrence_eq_of_computable_lem t') := by
    simpa using core_arithmetic_eq_lem_3816 (core_arithmetic_prop_of_matrix_lem_144 (form b) d) (hd b) m₀ ht mv
  have rel : σ.1 ∘ (matrixDef_834 4 X.Ω · (linear_recurrence_eq_of_computable_lem (c • t))) = d • (matrixDef_834 4 X.Ω · (linear_recurrence_eq_of_computable_lem (c • t'))) := by
    funext b
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, core_arithmetic_lt_lem_812, core_arithmetic_eq_of_matrix_lem_804 c₀ h4]
    exact val _
  have mem : c • t - c • t' ∈ MatrixLinearNs2444 (Fin g) := red g p X.Ω e ι y σ.1 γ (c • t) (c • t') m d X.absDef_314 p₂ hy core_arithmetic_eq_of_matrix_lem_476
    hσ hγ hm (by rw [← smul_sub, smul_comm, smul_sub m t t']; exact nsmul_mem (X.le (sub_mem ht ht')) c) rel
  have z := (QuotientAddGroup.eq_zero_iff _).2 (X.exponent _ mem)
  rw [act, ← neg_eq_zero, ← z]
  simp only [QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_sub, smul_sub, mul_smul, neg_sub]

end CoreArithmeticNs2522.AbelianHeightsNs4.CoreArithmeticNs500
