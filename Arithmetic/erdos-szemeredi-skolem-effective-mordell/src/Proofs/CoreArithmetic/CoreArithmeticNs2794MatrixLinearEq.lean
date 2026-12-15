import Proofs.PolynomialRings.PolynomialRingsNs410PolynomialRingsStruct384
import Proofs.ArtinGalois.ArtinGaloisNs790JacobianConvexMeasureCone
import Proofs.AbelianHeights.ArtinGaloisNs2322UltraNormLe964

namespace PolynomialRingsNs410.CoreArithmeticNs2794

open Complex CoreArithmeticNs1168 CoreArithmeticNs1168.K ArtinGaloisNs790 Polynomial Matrix

theorem matrix_linear_eq_lem_10600 {q : ℕ} [Fact q.Prime] (ε : AlgebraicNumbers →+* PadicAlgCl q) (K : AlgClosureLoc10) [NumberField K] :
    ∃ ρ : ℝ, 1 < ρ ∧ ∀ w : K, w ≠ 0 → ∃ z : ℤ, ‖ε w‖ = ρ ^ z := by
  let j : K →+* PadicAlgCl q := ε.comp (algebraMap K AlgebraicNumbers)
  obtain ⟨π, hπ⟩ := (ArtinGaloisNs2322.prime_eventually_lem j).valuation_exists_uniformizer K
  refine ⟨‖j π⁻¹‖, not_le.1 fun k => ?_, fun w hw =>
    ⟨WithZero.log ((ArtinGaloisNs2322.prime_eventually_lem j).valuation K w), ?_⟩⟩
  · rw [← ArtinGaloisNs2322.val_norm_iff_lem_12, map_inv₀, hπ, ← WithZero.exp_neg, ← WithZero.exp_zero,
      WithZero.exp_le_exp] at k
    omega
  · rw [map_inv₀, norm_inv, _root_.inv_zpow']
    exact ArtinGaloisNs2322.val_norm_eq_lem j hπ hw

section
variable {n : Type}

theorem polynomial_rings_iff_lem_140 {a : PolynomialRingsStruct384 n} : a ∈ MatrixLinearNs2444 n ↔ ∃ l : (n → ℤ) × (n → ℤ),
    a = (fun i => (l.1 i : ℚ), fun i => (l.2 i : ℚ)) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    choose x hx using fun i => AddSubgroup.mem_zmultiples_iff.1 (h₁ i trivial)
    choose y hy using fun i => AddSubgroup.mem_zmultiples_iff.1 (h₂ i trivial)
    exact ⟨(x, y), Prod.ext (funext fun i => by simp [← hx]) (funext fun i => by simp [← hy])⟩
  · rintro ⟨l, rfl⟩
    exact ⟨fun i _ => ⟨l.1 i, by simp⟩, fun i _ => ⟨l.2 i, by simp⟩⟩

theorem inj_eq_lem_52 : Function.Injective (PolynomialRingsNs410.linear_recurrence_eq_of_computable_lem : PolynomialRingsStruct384 n → V n) := fun a b h =>
  Prod.ext (funext fun i => Rat.cast_injective (α := ℝ) (congrFun (congrArg Prod.fst h) i))
    (funext fun i => Rat.cast_injective (α := ℝ) (congrFun (congrArg Prod.snd h) i))

theorem core_arithmetic_iff_lem_564 {a : PolynomialRingsStruct384 n} : a ∈ MatrixLinearNs2444 n ↔ ∃ l, PolynomialRingsNs410.linear_recurrence_eq_of_computable_lem a = polynomial_rings_ne_zero_of_matrix_abs_lem l :=
  polynomial_rings_iff_lem_140.trans (exists_congr fun l => by
    rw [← inj_eq_lem_52.eq_iff]
    exact Eq.congr_right (by ext <;> simp [PolynomialRingsNs410.linear_recurrence_eq_of_computable_lem, polynomial_rings_ne_zero_of_matrix_abs_lem]))

theorem core_arithmetic_exists_lem_1158 {x : V n} (h : IsRat x) : ∃ a, PolynomialRingsNs410.linear_recurrence_eq_of_computable_lem a = x := by
  obtain ⟨m, l, m0, h⟩ := h
  have m0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 m0
  refine ⟨(fun i => l.1 i / m, fun i => l.2 i / m), Prod.ext (funext fun i => ?_)
    (funext fun i => ?_)⟩
  · have : (m : ℝ) * x.1 i = l.1 i := congrFun (congrArg Prod.fst h) i
    simp [PolynomialRingsNs410.linear_recurrence_eq_of_computable_lem, ← this, m0]
  · have : (m : ℝ) * x.2 i = l.2 i := congrFun (congrArg Prod.snd h) i
    simp [PolynomialRingsNs410.linear_recurrence_eq_of_computable_lem, ← this, m0]

variable [Fintype n]

theorem core_arithmetic_ne_zero_lem_692 (a : PolynomialRingsStruct384 n) : ∃ m : ℕ, m ≠ 0 ∧ m • a ∈ MatrixLinearNs2444 n := by
  classical
  have key : ∀ (x : ℚ) (m : ℕ), x.den ∣ m → m • x ∈ AddSubgroup.zmultiples (1 : ℚ) := by
    rintro x _ ⟨c, rfl⟩
    refine ⟨c * x.num, ?_⟩
    simp only [zsmul_eq_mul, nsmul_eq_mul, mul_one]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  refine ⟨(∏ i, (a.1 i).den) * ∏ i, (a.2 i).den, by positivity, fun i _ => key _ _ ?_,
    fun i _ => key _ _ ?_⟩
  · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_right _
  · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _

theorem core_arithmetic_eq_lem_23332 {a b : PolynomialRingsStruct384 n} (ha : a ∈ MatrixLinearNs2444 n) (hb : b ∈ MatrixLinearNs2444 n) :
    ∃ s t : ℤ, IsMatrixSumEqPred2 a b = s ∧ b.1 ⬝ᵥ b.2 = t := by
  obtain ⟨x, rfl⟩ := polynomial_rings_iff_lem_140.1 ha
  obtain ⟨y, rfl⟩ := polynomial_rings_iff_lem_140.1 hb
  exact ⟨x.1 ⬝ᵥ y.2 - x.2 ⬝ᵥ y.1, y.1 ⬝ᵥ y.2, by simp [IsMatrixSumEqPred2, dotProduct], by simp [dotProduct]⟩

end

variable {σ : RingAut ℂ} {M : ℕ}
end PolynomialRingsNs410.CoreArithmeticNs2794
