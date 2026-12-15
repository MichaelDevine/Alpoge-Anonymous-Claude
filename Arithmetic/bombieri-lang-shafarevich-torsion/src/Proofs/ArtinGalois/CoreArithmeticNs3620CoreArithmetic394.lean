import Proofs.PolynomialRings.PolynomialRingsNs410PolynomialRingsLe
import Proofs.ArtinGalois.ArtinGaloisNs2322CoreArithmeticLe
import Proofs.PolynomialRings.TPolyTotDeg
import Proofs.CoreArithmetic.CoreArithmeticNs3620CoreArithmeticStep
import Proofs.CoreArithmetic.CoreArithmeticNs3620CoreArithmeticEq

namespace CoreArithmeticNs3620

open ArtinGaloisNs790 SchemesCurvesNs286 PolynomialRingsNs410 CoreArithmeticNs1168.K Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : AlgClosureLoc10} [NumberField M] {E : ℚ → AlgebraicNumbers} {θ : PolynomialRingsStruct384 n → AlgebraicNumbers}
  {Φ : CoreArithmeticNs92 M →* AddMonoid.End (PolynomialRingsStruct384 n ⧸ MatrixLinearNs2444 n)} {e : AlgebraicNumbers →+* ℂ} {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (PolynomialRingsStruct384 n)} {R : Finset (PolynomialRingsStruct384 n)} {F : V n → ℂ}
set_option linter.unusedSectionVars false

def core_arithmetic_prop_lem_394 (Φ : CoreArithmeticNs92 M →* AddMonoid.End (PolynomialRingsStruct384 n ⧸ MatrixLinearNs2444 n)) (g : CoreArithmeticNs92 M) (A : ℕ) : Prop :=
  ∀ y, A • y = 0 → Φ g y = y

theorem artin_galois_exists_lem_916 (h : MatrixLinearOneNs2 E θ Φ) (g : CoreArithmeticNs92 M) {N : ℕ} (hN : N ≠ 0) : ∃ U, IsCoreArithmeticPropPred12 E θ g.1 N U ∧
    (∀ a : PolynomialRingsStruct384 n, N • a ∈ MatrixLinearNs2444 n → Φ g a = U a) ∧
      ∀ A, A ∣ N → core_arithmetic_prop_lem_394 Φ g A → ∀ a, A • a ∈ MatrixLinearNs2444 n → U a - a ∈ MatrixLinearNs2444 n := by
  obtain ⟨U, u1, core_arithmetic_eq_lem_20322⟩ := h.law g N hN
  refine ⟨U, u1, core_arithmetic_eq_lem_20322, ?_⟩
  rintro A ⟨c, rfl⟩ f a ha
  rw [← QuotientAddGroup.eq_iff_sub_mem, ← core_arithmetic_eq_lem_20322 a (by
    rw [mul_comm, mul_smul]; exact nsmul_mem ha c)]
  exact f _ ((QuotientAddGroup.eq_zero_iff (A • a)).2 ha)

theorem artin_galois_ne_zero_lem_182 {A B : ℕ} (h : A ∣ B) {a : PolynomialRingsStruct384 n} (ha : A • a ∈ MatrixLinearNs2444 n) : B • a ∈ MatrixLinearNs2444 n :=
  PolynomialRingsNs710.polynomial_rings_le_lem_1844 h ha

theorem artin_galois_eq_lem_3318 (h : MatrixLinearOneNs2 E θ Φ) {g : CoreArithmeticNs92 M} {m : ℕ} (hm : m ≠ 0) (f : core_arithmetic_prop_lem_394 Φ g (2 * m ^ 2))
    {a : PolynomialRingsStruct384 n} (ha : m • a ∈ MatrixLinearNs2444 n) : g.1 (θ a) = θ a := by
  obtain ⟨U, u1, -, wittMvpolyPolyDef_84⟩ := artin_galois_exists_lem_916 h g (N := 2 * m ^ 2) (by positivity)
  obtain ⟨y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := core_arithmetic_exists_lem_420 (h.matrixDef_210 2 le_rfl) hm (wittMvpolyPolyDef_84 _ dvd_rfl f) ha
  rw [(u1.2 a (artin_galois_ne_zero_lem_182 ⟨2 * m, by ring⟩ ha)).1, y2, (h.matrixDef_210 2 le_rfl).convex_measure_exists_lem_240 _ _ core_arithmetic_le_lem_1694, h_val_hyp_172, one_mul]

theorem artin_galois_prop_lem_826 {g : CoreArithmeticNs92 M} {A : ℕ} (hA : A ≠ 0) (h₁ : core_arithmetic_prop_lem_394 Φ g A)
    (h₂ : ∀ j, core_arithmetic_prop_lem_394 Φ g (2 ^ j)) (j : ℕ) : core_arithmetic_prop_lem_394 Φ g (A * 2 ^ j) := by
  intro D h
  obtain ⟨k, c, hc, e, he⟩ := T.PolynomialRingsNs1188.poly_tot_deg_mem_of_mvpoly_lem (r := 2) A hA
  obtain ⟨x, y, u⟩ := Nat.isCoprime_iff_coprime.2 (hc.pow_right (k + j))
  have e1 : D = x • c • D + y • 2 ^ (k + j) • D := by
    rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, u, one_smul]
  rw [e1, map_add, map_zsmul, map_zsmul, h₂ (k + j) (c • D) (by
    rw [smul_smul, show 2 ^ (k + j) * c = e * (A * 2 ^ j) by
      rw [pow_add]; linear_combination 2 ^ j * he, mul_smul, h, smul_zero]), h₁ _ (by
    rw [smul_smul, show A * 2 ^ (k + j) = 2 ^ k * (A * 2 ^ j) by ring, mul_smul, h, smul_zero])]

theorem artin_galois_prop_lem_1190 (h : MatrixLinearOneNs2 E θ Φ) {A : ℕ} (hA : A ≠ 0) : ∃ (K : AlgClosureLoc10) (_ : NumberField K) (le : M ≤ K),
    ∀ g : CoreArithmeticNs92 K, core_arithmetic_prop_lem_394 Φ (tensor_liouville_le_lem_2 le g) A := by
  obtain ⟨S, hS⟩ := h.cont A hA
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (S : Set AlgebraicNumbers)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ =>
      ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
  exact ⟨M ⊔ IntermediateField.adjoin ℚ (S : Set AlgebraicNumbers), ⟨⟩, le_sup_left, fun g => hS _ fun t ht =>
    g.2 t (le_sup_right (a := M) (IntermediateField.subset_adjoin _ _ ht))⟩

theorem norm_exists_of_prime_lem_10 (h : MatrixLinearOneNs2 E θ Φ) (k : MatrixLinearNs1644 e Ω c E θ) [Fact l.Prime] (h2 : ¬ l ∣ 2)
    (ι : AlgebraicNumbers →+* PadicAlgCl l) (u : ∀ g : CoreArithmeticNs92 M, IsNormAbsPrimeLePred ι 1 g.1 → ∀ j, core_arithmetic_prop_lem_394 Φ g (2 ^ j)) :
    ∃ a₀, 2 • a₀ ∈ MatrixLinearNs2444 n ∧ θ a₀ ≠ 0 ∧ ∀ a, ‖ι (θ a)‖ ≤ ‖ι (θ a₀)‖ ∧
      ∃ b, 2 • b ∈ MatrixLinearNs2444 n ∧ ‖ι (θ (a + b))‖ = ‖ι (θ a₀)‖ := by
  obtain ⟨a₀, z0, IsMatrixLinearLePred76⟩ := (core_arithmetic_eq_lem_25184 (h.matrixDef_210 2 le_rfl) ι).coreArithmeticDef_100 le_rfl (norm_eq_of_prime_lem_36 h2)
    (complex_analytic_eq_lem_204 k.sg le_rfl e k.mvpolyPolyDef_720 ι) fun N MatrixLinearNs996 => by
      obtain ⟨K, _, le, hK⟩ := artin_galois_prop_lem_1190 h (A := 2 * N ^ 2) (by positivity)
      obtain ⟨ρ, h_step_hyp_18308, hρ⟩ := CoreArithmeticNs2794.matrix_linear_eq_lem_10600 ι K
      refine ⟨ρ, h_step_hyp_18308, fun a j ha => ?_⟩
      obtain ⟨w, hw⟩ := ArtinGaloisNs2322.artin_galois_eq_lem_9026 K l ι (θ a) fun g hg =>
        artin_galois_eq_lem_3318 h (g := tensor_liouville_le_lem_2 le g) (m := N * 2 ^ j) (by positivity) (by
          rw [show 2 * (N * 2 ^ j) ^ 2 = 2 * N ^ 2 * 2 ^ (2 * j) by ring]
          exact artin_galois_prop_lem_826 (by positivity) (hK g) (u _ hg) _) ha
      by_cases polynomial_rings_lt_lem_158 : w = 0
      · left
        simpa [polynomial_rings_lt_lem_158] using hw
      · exact Or.inr (hw ▸ hρ w polynomial_rings_lt_lem_158)
  obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := (IsMatrixLinearLePred76 0).2
  rw [zero_add] at polynomial_rings_eq_lem_4406
  refine ⟨b, mvpoly_poly_eq_lem_1986, fun d => z0 (norm_eq_zero.1 (by rw [← polynomial_rings_eq_lem_4406, d, map_zero, norm_zero])), ?_⟩
  rwa [polynomial_rings_eq_lem_4406]

end CoreArithmeticNs3620
