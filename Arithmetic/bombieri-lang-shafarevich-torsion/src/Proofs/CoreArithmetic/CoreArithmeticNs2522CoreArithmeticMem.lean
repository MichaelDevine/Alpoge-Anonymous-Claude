import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticExistsPart4
import Proofs.ArtinGalois.CoreArithmeticNs2522CoreArithmeticModel

namespace CoreArithmeticNs2522

open Matrix CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 ArtinGaloisNs790 CoreArithmeticNs1650 CoreArithmeticNs1650.K

variable {L : AlgClosureLoc10} [NumberField L] {e : AlgebraicNumbers →+* ℂ} {E : ℚ → AlgebraicNumbers} {g p : ℕ} {X : Ab L e E (Fin g)} [Fact p.Prime]
  {ι : AlgebraicNumbers →+* PadicAlgCl p} {a₀ : PolynomialRingsStruct384 (Fin g)}

omit [NumberField L] in
theorem CoreArithmeticNs118.core_arithmetic_mem_of_norm_lem (h : CoreArithmeticNs118 ι X.θ a₀) (t : p ≠ 3) {a a' : PolynomialRingsStruct384 (Fin g)} {N : ℕ} (n : ¬ p ∣ N)
    (o : N • (a - a') ∈ MatrixLinearNs2444 _) {κ : AlgebraicNumbers} (k : ∀ b, ‖ι (polynomialRingsDef_1212 9 E X.θ a b - κ * polynomialRingsDef_1212 9 E X.θ a' b)‖ < ‖ι (X.θ a₀)‖) :
    a - a' ∈ MatrixLinearNs2444 _ := by
  obtain ⟨R, F, _, _, _, ρ, -, hR, hρ, -⟩ := CoreArithmeticNs2794.norm_iff_lem ι
  have m₀ := h.1
  have pos : 0 < ‖ι (X.θ a₀)‖ := norm_pos_iff.2 ((_root_.map_ne_zero ι).2 m₀)
  let w (s : ℚ) : R := ⟨E s, (hR _).2 (norm_eq_lem_146 (core_arithmetic_prop_of_matrix_lem_116 X.finrankDef_12) s).le⟩
  let ϑ (c : PolynomialRingsStruct384 (Fin g)) : R := ⟨X.θ c / X.θ a₀, (hR _).2 (by
    rw [map_div₀, norm_div]
    exact div_le_one_of_le₀ (h.2 c).1 pos.le)⟩
  have hθ (c) : X.θ c = X.θ a₀ * ϑ c := (mul_div_cancel₀ _ m₀).symm
  have matrixDef_210 : PolynomialRingsNs1700 3 (fun s => ρ (w s)) fun c => ρ (ϑ c) :=
    PolynomialRingsNs1700.matrix_linear_prop_of_mvpoly_poly_lem (f := R.subtype) R.subtype_injective ρ m₀ (by
      have := X.IsIntegralExistsPred.matrixDef_210 3 (by decide)
      rwa [funext hθ] at this)
  have three : ((3 : ℕ) : F) ≠ 0 := fun q =>
    t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).1 ((CharP.cast_eq_zero_iff F p 3).1 q))
  have supp : CombinatoricsGraphNs422 3 fun c => ρ (ϑ c) := fun c => (h.2 c).2.imp fun b hb => ⟨hb.1, fun q => by
    have := (hρ _).1 q
    rw [map_div₀, norm_div, hb.2, div_self pos.ne'] at this
    exact lt_irrefl _ this⟩
  have prim : MatrixLinearGenNs fun s => ρ (w s) := fun m hm => by
    have m0 : m ≠ 0 := by
      rintro rfl
      simp at hm
    have : NeZero (m : F) := ⟨hm⟩
    have root : IsPrimitiveRoot (w (2 / m)) m := by
      refine IsPrimitiveRoot.of_map_of_injective (f := e.comp R.subtype) ?_ (e.injective.comp Subtype.val_injective)
      convert Complex.isPrimitiveRoot_exp m m0 using 1
      change e (E _) = _
      rw [X.finrankDef_12.ex, CoreArithmeticNs1168.K.ex]
      congr 1
      push_cast
      ring
    rw [← Polynomial.isRoot_cyclotomic_iff, ← Polynomial.map_cyclotomic m ρ]
    exact (root.isRoot_cyclotomic (Nat.pos_of_ne_zero m0)).map
  obtain ⟨x, v, v'⟩ : ∃ x : PolynomialRingsStruct384 (Fin g) → MatrixLinearNs1568 (Fin g) 9 → R,
      (∀ c b, polynomialRingsDef_1212 9 (fun s => ρ (w s)) (fun c => ρ (ϑ c)) c b = ρ (x c b)) ∧ ∀ c b, polynomialRingsDef_1212 9 E X.θ c b = X.θ a₀ * x c b :=
    ⟨fun c b => w (IsMatrixSumEqPred2 (polynomialRingsDef_1072 b) (9 • c)) * ϑ (9 • c + polynomialRingsDef_1072 b), fun c b => (map_mul ρ _ _).symm, fun c b => by
      rw [polynomialRingsDef_1212, hθ (9 • c + polynomialRingsDef_1072 b), mul_left_comm, MulMemClass.coe_mul]⟩
  have sum_ne_zero_of_abs_lem (b) : ‖ι (x a b - κ * x a' b)‖ < 1 := by
    have := k b
    rwa [v', v', mul_left_comm, ← mul_sub, map_mul, norm_mul, mul_lt_iff_lt_one_right pos] at this
  have law : SchemesCurvesNs286.T.MvpolyPolyWeightedHomogStruct8 3 (polynomialRingsDef_1212 9 (fun s => ρ (w s)) fun c => ρ (ϑ c)) := SchemesCurvesNs286.T.schemes_curves_prop_lem_650 matrixDef_210 (by decide) three supp
  have κ₁ : κ ∈ R := by
    obtain ⟨b, hb⟩ := Function.ne_iff.1 (law.ne a')
    rw [v] at hb
    have := (hR _).1 (R.sub_mem (x a b).2 ((hR _).2 (sum_ne_zero_of_abs_lem b).le))
    rw [sub_sub_cancel, map_mul, norm_mul] at this
    exact (hR _).2 ((le_mul_of_one_le_right (norm_nonneg _) (not_lt.1 (mt (hρ _).2 hb))).trans this)
  obtain ⟨d, hd⟩ := SchemesCurvesNs286.T.PolynomialRingsNs1060.polynomial_rings_eq_lem_6078 law (a := a) (a' := a') (c := ρ ⟨κ, κ₁⟩) (funext fun b => by
    rw [Pi.smul_apply, v, v, smul_eq_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
    exact (hρ _).2 (sum_ne_zero_of_abs_lem b)) (-a')
  rw [add_neg_cancel, ← sub_eq_add_neg] at hd
  exact SchemesCurvesNs286.T.schemes_curves_mem_of_prime_lem_20 matrixDef_210 Nat.prime_three three supp prim (mt (CharP.cast_eq_zero_iff F p N).1 n) o hd

private theorem core_arithmetic_eq_lem_6182 {τ : CoreArithmeticNs92 L} (f : core_arithmetic_prop_lem_394 X.Φ τ (2 * 9 ^ 2)) {a a' : PolynomialRingsStruct384 (Fin g)} (u : X.Φ τ a = a') :
    ∃ c : AlgebraicNumbers, ∀ b, τ.1 (polynomialRingsDef_1212 9 E X.θ a b) = c * polynomialRingsDef_1212 9 E X.θ a' b := by
  have h := X.IsIntegralExistsPred.matrixDef_210 2 le_rfl
  have nine : (9 : ℕ) ≠ 0 := by decide
  obtain ⟨m, m₀, hm⟩ := K.den a
  obtain ⟨U, u₁, tensorLiouvilleDef_56, u₃⟩ := artin_galois_exists_lem_916 X.IsIntegralExistsPred τ (N := 2 * 9 ^ 2 * m) (by positivity)
  have ha : (2 * 9 ^ 2 * m) • a ∈ MatrixLinearNs2444 _ := artin_galois_ne_zero_lem_182 (dvd_mul_left _ _) hm
  have w := SchemesCurvesNs286.T.PolynomialRingsNs1060.polynomial_rings_eq_lem_4366 h nine a' (QuotientAddGroup.eq_iff_sub_mem.1 ((tensorLiouvilleDef_56 a ha).symm.trans u))
  rw [add_sub_cancel] at w
  refine ⟨_, fun b => Eq.trans ?_ (congrFun w b)⟩
  have hb := PolynomialRingsNs458.polynomial_rings_ne_zero_lem_242 nine b
  obtain ⟨y, y₁, y₂, y₃⟩ := core_arithmetic_exists_lem_420 h nine (u₃ _ (dvd_mul_right _ _) f) hb
  replace hb : (2 * 9 ^ 2 * m) • polynomialRingsDef_1072 b ∈ MatrixLinearNs2444 _ := artin_galois_ne_zero_lem_182 ⟨18 * m, by ring⟩ hb
  replace ha : (2 * 9 ^ 2 * m) • 9 • a ∈ MatrixLinearNs2444 _ := smul_comm 9 (2 * 9 ^ 2 * m) a ▸ nsmul_mem ha 9
  rw [PolynomialRingsNs410.polynomialRingsDef_1212, PolynomialRingsNs410.polynomialRingsDef_1212, map_mul, (u₁.2 _ hb).2 _ ha, (u₁.2 _ (by rw [smul_add]; exact add_mem ha hb)).1, map_add, map_nsmul,
    y₂, ← add_assoc, h.convex_measure_exists_lem_240 _ _ y₁, ← mul_assoc, ← h.add, ← mul_one (E (IsMatrixSumEqPred2 (polynomialRingsDef_1072 b) _)), ← y₃, ← h.add]
  congr 2
  simp only [PolynomialRingsNs458.polynomial_rings_eq_lem_4414, map_add, LinearMap.add_apply]
  linear_combination PolynomialRingsNs458.polynomial_rings_eq_lem_3086 y (9 • U a)

theorem CoreArithmeticNs118.core_arithmetic_prop_lem_394 (h : CoreArithmeticNs118 ι X.θ a₀) (t : p ≠ 3) {τ : CoreArithmeticNs92 L} (f : IsNormAbsPrimeLePred ι 1 τ.1) (fx : core_arithmetic_prop_lem_394 X.Φ τ 162)
    {N : ℕ} (n : ¬ p ∣ N) : core_arithmetic_prop_lem_394 X.Φ τ N := by
  intro y o
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨a', q⟩ := QuotientAddGroup.mk_surjective (X.Φ τ a)
  obtain ⟨c, hc⟩ := core_arithmetic_eq_lem_6182 fx q.symm
  have pos : 0 < ‖ι (X.θ a₀)‖ := norm_pos_iff.2 ((_root_.map_ne_zero ι).2 h.1)
  refine q.symm.trans (QuotientAddGroup.eq_iff_sub_mem.2 (h.core_arithmetic_mem_of_norm_lem t n (κ := c * X.θ a₀ / τ.1 (X.θ a₀))
    ((QuotientAddGroup.eq_zero_iff _).1 ?_) fun b => ?_)).symm
  · rw [QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_sub, q, smul_sub, ← map_nsmul, o, map_zero, sub_zero]
  have := f (polynomialRingsDef_1212 9 E X.θ a b / X.θ a₀) (by
    rw [map_div₀, norm_div, polynomialRingsDef_1212, map_mul, norm_mul, norm_eq_lem_146 (core_arithmetic_prop_of_matrix_lem_116 X.finrankDef_12), one_mul]
    exact div_le_one_of_le₀ (h.2 _).1 pos.le)
  rw [← mul_lt_iff_lt_one_right pos, ← norm_neg (ι (_ - _)), ← norm_mul, ← map_neg, ← map_mul, map_div₀ τ.1, hc] at this
  convert this using 3
  have := h.1
  field_simp
  ring

omit [NumberField L] in
private theorem core_arithmetic_prop_lem_2124 {τ : CoreArithmeticNs92 L} {A : ℕ} (hA : A ≠ 0) (h₁ : CoreArithmeticNs3620.core_arithmetic_prop_lem_394 X.Φ τ A)
    (h₂ : ∀ j, CoreArithmeticNs3620.core_arithmetic_prop_lem_394 X.Φ τ (3 ^ j)) (j : ℕ) : CoreArithmeticNs3620.core_arithmetic_prop_lem_394 X.Φ τ (A * 3 ^ j) := by
  intro D h
  obtain ⟨k, c, hc, d, hd⟩ := SchemesCurvesNs286.T.PolynomialRingsNs1188.poly_tot_deg_mem_of_mvpoly_lem (r := 3) A hA
  obtain ⟨x, y, u⟩ := Nat.isCoprime_iff_coprime.2 (hc.pow_right (k + j))
  have split : D = x • c • D + y • 3 ^ (k + j) • D := by
    rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, u, one_smul]
  rw [split, map_add, map_zsmul, map_zsmul, h₂ (k + j) (c • D) (by
    rw [smul_smul, show 3 ^ (k + j) * c = d * (A * 3 ^ j) by
      rw [pow_add]; linear_combination 3 ^ j * hd, mul_smul, h, smul_zero]), h₁ _ (by
    rw [smul_smul, show A * 3 ^ (k + j) = 3 ^ k * (A * 3 ^ j) by ring, mul_smul, h, smul_zero])]

theorem core_arithmetic_exists_lem_1188 (t : p ≠ 3) (u : ∀ τ : CoreArithmeticNs92 L, IsNormAbsPrimeLePred ι 1 τ.1 → ∀ j, CoreArithmeticNs3620.core_arithmetic_prop_lem_394 X.Φ τ (3 ^ j)) :
    ∃ a₀, 3 • a₀ ∈ MatrixLinearNs2444 _ ∧ CoreArithmeticNs118 ι X.θ a₀ := by
  obtain ⟨a₀, z₀, IsMatrixLinearLePred76⟩ := (core_arithmetic_eq_lem_25184 (X.IsIntegralExistsPred.matrixDef_210 3 (by decide)) ι).coreArithmeticDef_100 (by decide)
    (norm_eq_of_prime_lem_36 fun d => t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).1 d))
    (complex_analytic_eq_lem_204 X.finrankDef_12.sg (by decide) e X.finrankDef_12.mvpolyPolyDef_720 ι) fun N N₀ => by
      obtain ⟨K, _, le, hK⟩ := artin_galois_prop_lem_1190 X.IsIntegralExistsPred (A := 2 * N ^ 2) (by positivity)
      obtain ⟨ρ, ρ₁, hρ⟩ := CoreArithmeticNs2794.matrix_linear_eq_lem_10600 ι K
      refine ⟨ρ, ρ₁, fun a j ha => ?_⟩
      obtain ⟨w, hw⟩ := ArtinGaloisNs2322.artin_galois_eq_lem_9026 K p ι (X.θ a) fun σ hσ =>
        artin_galois_eq_lem_3318 X.IsIntegralExistsPred (g := tensor_liouville_le_lem_2 le σ) (m := N * 3 ^ j) (by positivity) (by
          rw [show 2 * (N * 3 ^ j) ^ 2 = 2 * N ^ 2 * 3 ^ (2 * j) by ring]
          exact core_arithmetic_prop_lem_2124 (by positivity) (hK σ) (u _ hσ) _) ha
      by_cases w₀ : w = 0
      · left
        simpa [w₀] using hw
      · exact Or.inr (hw ▸ hρ w w₀)
  obtain ⟨b, b₁, b₂⟩ := (IsMatrixLinearLePred76 0).2
  rw [zero_add] at b₂
  refine ⟨b, b₁, fun d => z₀ (norm_eq_zero.1 (by rw [← b₂, d, map_zero, norm_zero])), ?_⟩
  rwa [b₂]

end CoreArithmeticNs2522
