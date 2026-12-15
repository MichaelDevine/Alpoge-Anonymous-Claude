import Proofs.CoreArithmetic.CoreArithmeticNs4008NormEq352
import Proofs.CoreArithmetic.CoreArithmeticNs4008Inj
import Proofs.CoreArithmetic.KCoreArithmeticExistsPart2

open ArtinGaloisNs790 SchemesCurvesNs36 SchemesCurvesNs286.T CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 Matrix Module

noncomputable section
namespace CoreArithmeticNs1650.CoreArithmeticNs2796

variable {e : AlgebraicNumbers →+* ℂ} {ε : ℚ → AlgebraicNumbers}

theorem core_arithmetic_prop_of_prime_lem_24 {L : AlgClosureLoc10} {p q : ℕ} [Fact p.Prime] {ι : AlgebraicNumbers →+* PadicAlgCl p} {γ : CoreArithmeticNs92 L} (f : IsNormAbsPrimeLePred ι q γ.1)
    (r : ℕ) : IsNormAbsPrimeLePred ι (q ^ r) (γ ^ r).1 := fun z m => by
  obtain ⟨R, F, _, _, _, ρ, -, hR, hρ, -⟩ := CoreArithmeticNs2794.norm_iff_lem ι
  obtain ⟨x, rfl⟩ : ∃ x : R, x = z := ⟨⟨z, (hR _).2 m⟩, rfl⟩
  obtain ⟨y', a, b⟩ : ∃ y' : R, (γ ^ r).1 x = y' ∧ ρ y' = ρ x ^ q ^ r := by
    induction r with
    | zero => exact ⟨x, by simp, by simp⟩
    | succ r k =>
      obtain ⟨y, a, b⟩ := k
      obtain ⟨y', a', b'⟩ := K.core_arithmetic_eq_lem_19574 hR hρ f y
      exact ⟨y', by rw [pow_succ', Subgroup.coe_mul, RingAut.mul_apply, a, a'],
        by rw [b', b, ← pow_mul, pow_succ]⟩
  have := (hρ (y' - x ^ q ^ r)).1 (by rw [map_sub, map_pow, b, sub_self])
  rwa [AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow, ← a] at this

theorem core_arithmetic_exists_of_prime_lem_2 {n : Type} [Fintype n] [DecidableEq n] {L : AlgClosureLoc10} [NumberField L] (Y : Ab L e ε n) {p : ℕ}
    [Fact p.Prime] {ι : AlgebraicNumbers →+* PadicAlgCl p} (t : p ≠ 2)
    (u : ∀ γ : CoreArithmeticNs92 L, IsNormAbsPrimeLePred ι 1 γ.1 → ∀ j, core_arithmetic_prop_lem_394 Y.Φ γ (2 ^ j)) : ∃ (F : Type) (_ : Field F) (E : ℚ → F)
      (θ : PolynomialRingsStruct384 n → F), CoreArithmeticNs1650.K.CombinatoricsGraphNs470 E θ ∧ (2 : F) ≠ 0 ∧ CombinatoricsGraphNs422 2 θ ∧ ∀ (τ : CoreArithmeticNs92 L) q, q ≠ 0 → IsNormAbsPrimeLePred ι q τ.1 →
        core_arithmetic_prop_lem_394 Y.Φ τ (2 * 4 ^ 2) → ∀ a a' : PolynomialRingsStruct384 n, Y.Φ τ a = a' →
          ∃ c, ∀ b, PolynomialRingsNs410.polynomialRingsDef_1212 4 E θ a b ^ q = c * PolynomialRingsNs410.polynomialRingsDef_1212 4 E θ a' b := by
  have h := K.core_arithmetic_prop_of_matrix_lem_116 Y.finrankDef_12
  obtain ⟨R, F, _, _, _, ρ, -, hR, hρ, -⟩ := CoreArithmeticNs2794.norm_iff_lem ι
  obtain ⟨a₀, -, m₀, IsMatrixLinearLePred76⟩ := norm_exists_of_prime_lem_10 Y.IsIntegralExistsPred Y.finrankDef_12 (fun d => t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 d))
    ι u
  have p₀ := norm_pos_iff.2 ((_root_.map_ne_zero ι).2 m₀)
  obtain ⟨ϑ, hθ⟩ : ∃ ϑ : PolynomialRingsStruct384 n → R, ∀ a, Y.θ a = Y.θ a₀ * ϑ a := ⟨fun a => ⟨Y.θ a / Y.θ a₀, (hR _).2 (by
    rw [map_div₀, norm_div, div_le_one p₀]; exact (IsMatrixLinearLePred76 a).1)⟩, fun a => (mul_div_cancel₀ _ m₀).symm⟩
  obtain ⟨w, hw⟩ : ∃ w : ℚ → R, ∀ s, ε s = w s := ⟨fun s => ⟨ε s, (hR _).2 (K.norm_eq_lem_146 h s).le⟩, fun _ => rfl⟩
  have k := K.core_arithmetic_eq_lem_6714 ρ h m₀ hw hθ
  have s : CombinatoricsGraphNs422 2 fun a => ρ (ϑ a) := fun a => (IsMatrixLinearLePred76 a).2.imp fun b o => ⟨o.1, fun z => by
    have := o.2
    rw [hθ (a + b), map_mul, norm_mul, mul_eq_left₀ p₀.ne'] at this
    exact ((hρ _).1 z).ne this⟩
  refine ⟨F, _, _, _, k, K.norm_exists_lem_34 (p := p) t, s, fun τ q q₀ f fx a a' v => ?_⟩
  obtain ⟨x, v₁, v₂⟩ : ∃ x : PolynomialRingsStruct384 n → MatrixLinearNs1568 n 4 → R,
      (∀ a b, PolynomialRingsNs410.polynomialRingsDef_1212 4 (fun s => ρ (w s)) (fun a => ρ (ϑ a)) a b = ρ (x a b)) ∧
        ∀ a b, PolynomialRingsNs410.polynomialRingsDef_1212 4 ε Y.θ a b = Y.θ a₀ * x a b :=
    ⟨fun a b => w (IsMatrixSumEqPred2 (polynomialRingsDef_1072 b) (4 • a)) * ϑ (4 • a + polynomialRingsDef_1072 b), fun a b => (map_mul ρ _ _).symm, fun a b => by
      rw [PolynomialRingsNs410.polynomialRingsDef_1212, hw, hθ (4 • a + polynomialRingsDef_1072 b), mul_left_comm, MulMemClass.coe_mul]⟩
  obtain ⟨y, hy⟩ := core_arithmetic_eq_lem_2910 Y fx v
  simp only [v₁]
  refine (K.core_arithmetic_exists_lem_558 hR hρ q₀ f (κ := y * Y.θ a₀ / τ.1 (Y.θ a₀)) (fun b => ?_)
    (by simpa only [v₁] using K.CoreArithmeticNs4008.core_arithmetic_exists_lem_62 k s a) (by simpa only [v₁] using K.CoreArithmeticNs4008.core_arithmetic_exists_lem_62 k s a')).imp
    fun _ => And.right
  have := hy b
  rw [v₂, v₂, map_mul] at this
  rw [div_mul_eq_mul_div, eq_div_iff ((_root_.map_ne_zero _).2 m₀), mul_comm, this, mul_assoc]

end CoreArithmeticNs1650.CoreArithmeticNs2796
