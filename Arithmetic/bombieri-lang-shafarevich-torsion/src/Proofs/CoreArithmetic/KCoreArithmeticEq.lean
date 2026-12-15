import Proofs.CoreArithmetic.CoreArithmeticUnitPart3

open ArtinGaloisNs790 SchemesCurvesNs36 SchemesCurvesNs286.T CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 Matrix Module

noncomputable section
namespace CoreArithmeticNs1650.K

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {E : ℚ → k} {θ : PolynomialRingsStruct384 n → k}
open PolynomialRingsNs410.PolynomialRingsNs458

theorem core_arithmetic_eq_lem_8262 (h : PolynomialRingsNs1700 2 E θ) (a : PolynomialRingsStruct384 n) {l} (hl : l ∈ MatrixLinearNs2444 n) :
    polynomialRingsDef_1212 4 E θ (a + l) = E (4 ^ 2 * (l.1 ⬝ᵥ l.2 + IsMatrixSumEqPred2 a l)) • polynomialRingsDef_1212 4 E θ a := by
  funext b
  obtain ⟨z, hz⟩ : ∃ z : ℤ, (4 : ℕ) * polynomialRingsDef_94 _ (polynomialRingsDef_1072 b) l = z := by
    obtain ⟨w, rfl⟩ := polynomial_rings_iff_lem_140.1 hl
    rw [← nsmul_eq_mul, ← LinearMap.smul_apply, ← map_nsmul, polynomial_rings_eq_lem_6162 four_ne_zero]
    exact ⟨(fun i => (b.1 i : ℤ)) ⬝ᵥ w.2 - (fun i => (b.2 i : ℤ)) ⬝ᵥ w.1, by
      simp [← polynomial_rings_eq_lem_4414, IsMatrixSumEqPred2, IsPolynomialRingsIffPred36, dotProduct]⟩
  rw [Pi.smul_apply, polynomialRingsDef_1212, polynomialRingsDef_1212, smul_add, add_right_comm, h.convex_measure_exists_lem_240 _ _ (nsmul_mem hl 4), smul_eq_mul,
    ← mul_assoc, ← mul_assoc, ← h.add, ← h.add, ← mul_one (E (4 ^ 2 * _ + _)), ← polynomial_rings_eq_lem_2226 h z, ← h.add,
    ← hz]
  congr 2
  simp only [polynomial_rings_eq_lem_4414, map_add, map_nsmul, LinearMap.add_apply, LinearMap.smul_apply, Prod.smul_fst,
    Prod.smul_snd, smul_dotProduct, dotProduct_smul]
  simp only [nsmul_eq_mul]
  push_cast
  ring

theorem den (a : PolynomialRingsStruct384 n) : ∃ N : ℕ, N ≠ 0 ∧ N • a ∈ MatrixLinearNs2444 n := by
  have : ∀ (N : ℕ) (x : ℚ), x.den ∣ N → ∃ z : ℤ, N * x = z := by
    rintro _ x ⟨c, rfl⟩
    exact ⟨c * x.num, by push_cast; rw [mul_comm (x.den : ℚ), mul_assoc, Rat.den_mul_eq_num]⟩
  refine ⟨(∏ i, (a.1 i).den) * ∏ i, (a.2 i).den, mul_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ =>
    Rat.den_nz _) (Finset.prod_ne_zero_iff.2 fun _ _ => Rat.den_nz _), PolynomialRingsNs2200.convex_measure_mem_lem_12.2 ⟨fun i => ?_,
      fun i => ?_⟩⟩
  · rw [← Nat.cast_smul_eq_nsmul ℚ]
    exact this _ _ ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_right _)
  · rw [← Nat.cast_smul_eq_nsmul ℚ]
    exact this _ _ ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _)

end CoreArithmeticNs1650.K

namespace CoreArithmeticNs1650.CoreArithmeticNs2796

variable {e : AlgebraicNumbers →+* ℂ} {ε : ℚ → AlgebraicNumbers}

theorem core_arithmetic_eq_lem_2910 {n : Type} [Fintype n] [DecidableEq n] {L : AlgClosureLoc10} [NumberField L] (Y : Ab L e ε n) {τ : CoreArithmeticNs92 L}
    (f : core_arithmetic_prop_lem_394 Y.Φ τ (2 * 4 ^ 2)) {a a' : PolynomialRingsStruct384 n} (u : Y.Φ τ a = a') :
    ∃ c : AlgebraicNumbers, ∀ b, τ.1 (PolynomialRingsNs410.polynomialRingsDef_1212 4 ε Y.θ a b) = c * PolynomialRingsNs410.polynomialRingsDef_1212 4 ε Y.θ a' b := by
  have h := Y.IsIntegralExistsPred.matrixDef_210 2 le_rfl
  obtain ⟨m, m₀, hm⟩ := K.den a
  obtain ⟨U, u₁, tensorLiouvilleDef_56, u₃⟩ := artin_galois_exists_lem_916 Y.IsIntegralExistsPred τ (N := 2 * 4 ^ 2 * m) (by positivity)
  have ha : (2 * 4 ^ 2 * m) • a ∈ MatrixLinearNs2444 n := artin_galois_ne_zero_lem_182 (dvd_mul_left _ _) hm
  have w := K.core_arithmetic_eq_lem_8262 h a' (QuotientAddGroup.eq_iff_sub_mem.1 ((tensorLiouvilleDef_56 a ha).symm.trans u))
  rw [add_sub_cancel] at w
  refine ⟨_, fun b => Eq.trans ?_ (congrFun w b)⟩
  have hb := PolynomialRingsNs458.polynomial_rings_ne_zero_lem_242 four_ne_zero b
  obtain ⟨y, y₁, y₂, y₃⟩ := core_arithmetic_exists_lem_420 h four_ne_zero (u₃ _ (dvd_mul_right _ _) f) hb
  replace hb : (2 * 4 ^ 2 * m) • polynomialRingsDef_1072 b ∈ MatrixLinearNs2444 n := artin_galois_ne_zero_lem_182 ⟨8 * m, by ring⟩ hb
  replace ha : (2 * 4 ^ 2 * m) • 4 • a ∈ MatrixLinearNs2444 n := smul_comm 4 (2 * 4 ^ 2 * m) a ▸ nsmul_mem ha 4
  rw [PolynomialRingsNs410.polynomialRingsDef_1212, PolynomialRingsNs410.polynomialRingsDef_1212, map_mul, (u₁.2 _ hb).2 _ ha, (u₁.2 _ (by rw [smul_add]; exact add_mem ha hb)).1, map_add, map_nsmul,
    y₂, ← add_assoc, h.convex_measure_exists_lem_240 _ _ y₁, ← mul_assoc, ← h.add, ← mul_one (ε (IsMatrixSumEqPred2 (polynomialRingsDef_1072 b) _)), ← y₃, ← h.add]
  congr 2
  simp only [PolynomialRingsNs458.polynomial_rings_eq_lem_4414, map_add, LinearMap.add_apply]
  linear_combination PolynomialRingsNs458.polynomial_rings_eq_lem_3086 y (4 • U a)

end CoreArithmeticNs1650.CoreArithmeticNs2796
