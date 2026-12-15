import Proofs.ArtinGalois.PolynomialRingsNs1172FinrankExistsPred26
import Proofs.CoreArithmetic.PolynomialRingsNs1172MatrixLinear486
import Proofs.ArtinGalois.ContainsSpecialLinearAbelianHeightsLe
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs1172.B
open MvPolynomial IntermediateField Module ArtinGaloisNs3042 PolynomialRingsNs ArtinGaloisNs2890 PolynomialRingsNs2312.ContainsSpecialLinear Arithmetic2.V.EffectiveForm Arithmetic2.PolynomialRingsNs86 Height
open Arithmetic2.V (CoreArithmeticNs62)
open Fintype (card)
noncomputable section

def MvpolyPolyStruct108 : Prop := ∀ (γ ι κ : Type) [Fintype ι] [Fintype κ] (M g : ℕ) (Y : κ → MvPolynomial (γ ⊕ ι) ℤ), card ι ≤ M →
  (∀ i, Bounded2 g (Y i)) → (∀ (Ω : Type) [Field Ω] [CharZero Ω] (c : γ → Ω), IsMvpolyPolyExistsPred234 Y c → ¬ AlgebraicIndependent ℚ c) →
  ∃ μ : MvPolynomial γ ℤ, μ ≠ 0 ∧ Bounded2 (matrixLinearDef_702 M g) μ ∧
    ∀ (Ω : Type) [Field Ω] [CharZero Ω] (c : γ → Ω), IsMvpolyPolyExistsPred234 Y c → aeval c μ = 0
def CurveReduction : Prop := ∀ G : ℕ → ℕ, Monotone G → (∀ k, k ≤ G k) → ∀ (F ι : Type) [Field F] [CharZero F] [Fintype ι] (c : ι → F)
  (k₀ : ℕ), 1 ≤ k₀ → ∃ (k : ℕ) (S : Finset ι), k₀ ≤ k ∧ k ≤ G^[card ι] k₀ ∧ ¬ Exceptional (G k) (fun t : S => c t) ∧
    ∀ i, AlgOfSize k (fun t : S => c t) (c i)
def MvpolyPolyDerivStruct24 : Prop := ∀ (F τ : Type) [Field F] [CharZero F] (t : τ → F) (a : F) (k : ℕ), ¬ Exceptional k t → AlgOfSize k t a →
  ∃ ρ : MvPolynomial (Option τ) ℤ, Bounded2 (2 ^ k * k) ρ ∧ aeval (fun o => o.elim a t) ρ = 0 ∧
    aeval (fun o : Option τ => o.elim a t) (pderiv none ρ) ≠ 0
def MvpolyPolyNcardStruct2 : Prop := ∀ (σ : Type) [Fintype σ] (e : ℕ), {H : MvPolynomial σ ℤ | Bounded2 e H}.encard ≤ (T 8 (e + card σ) : ℕ)
def ArtinGaloisStruct360 : Prop := ∀ (K τ : Type) [Field K] [Fintype τ] (ν n e : ℕ) (t : τ → K) (X : Set (ArtinGaloisStruct14 K ν)), ¬ Exceptional e t →
  GeneralPosition (T 12 (e + card τ + n * ν)) X → ∃ y : Fin n → ArtinGaloisStruct14 K ν, (∀ i, y i ∈ X ∧ y i 0 ≠ 0) ∧
    ¬ Exceptional e (Sum.elim t fun p : Fin n × Fin ν => y p.1 p.2.succ / y p.1 0)

def ConvexMeasureNs1988 {L τ κ : Type} [Field L] [CharZero L] [Fintype τ] [Fintype κ] (g : ℕ) (y : τ → L) (w : κ → L) : Prop :=
  AlgebraicIndependent ℚ y ∧ card τ + card κ ≤ g ∧ ∀ l, AlgOfSize g y (w l)
def ArtinGaloisStruct436 : Prop := ∀ (L τ κ : Type) [Field L] [CharZero L] [Fintype τ] [Fintype κ] (g : ℕ) (y : τ → L) (w : κ → L) (a : L),
  ConvexMeasureNs1988 g y w → QuotOfSize g w a → AlgOfSize (T 8 g) y a
def MvpolyPolyCoeffStruct26 : Prop := ∀ (L τ κ : Type) [Field L] [CharZero L] [Fintype τ] [Fintype κ] (g : ℕ) (y : τ → L) (w : κ → L), ConvexMeasureNs1988 g y w →
  (∀ O : ValuationSubring L, (∀ q : ℚ, (q : L) ∈ O) → ∃ l, 1 ≤ O.valuation (w l)) →
    ∃ R : MvPolynomial κ ℤ, Bounded2 (T 20 g) R ∧ aeval w R = 0 ∧ R.coeff 0 ≠ 0

structure MatrixLinearNs1644 {F ι π : Type} [Field F] [Fintype ι] [Fintype π] (c : ι → F) (S : Finset ι) (y : π → F) (k G : ℕ) : Type 1 where
  L : Type
  [polynomialRingsDef_528 : Field L]
  [matrix_linear_eventually_lem_106 : CharZero L]
  [tac_step_34 : IsAlgClosed L]
  ξ : ι → L
  η : π → L
  z : CoreArithmeticNs62 L F
  lin_indep_exists_lem : ConvexMeasureNs1988 k (Sum.elim (fun t : S => ξ t) η) (Sum.elim ξ η)
  alg : ∀ i, AlgOfSize k (fun t : S => ξ t) (ξ i)
  val : (∀ i, z.val (ξ i) = c i) ∧ ∀ p, z.val (η p) = y p
  polynomial_rings_mem_lem_620 : ∀ a, QuotOfSize G (Sum.elim ξ η) a → a ∈ z.A
attribute [instance] MatrixLinearNs1644.polynomialRingsDef_528 MatrixLinearNs1644.matrix_linear_eventually_lem_106 MatrixLinearNs1644.tac_step_34
def ArtinGaloisStruct8 : Prop := ∀ (F ι π : Type) [Field F] [CharZero F] [Fintype ι] [Fintype π] (c : ι → F) (S : Finset ι) (y : π → F)
  (k G : ℕ), 2 * (card ι + card π) ≤ k → T 2 k ≤ G → (∀ i, AlgOfSize k (fun t : S => c t) (c i)) →
  ¬ Exceptional (T 10 G) (Sum.elim (fun t : S => c t) y) → Nonempty (MatrixLinearNs1644 c S y (T 2 k) G)
def IsArtinGaloisNeZeroPred30 : Prop := ∀ (L F τ κ ι ι' B κ' : Type) [Field L] [CharZero L] [Field F] [NumberField F] [Fintype τ] [Fintype κ]
  [Fintype ι] [Fintype ι'] [Fintype B] [Fintype κ'] (g r : ℕ) (y : τ → L) (w : κ → L) (z : CoreArithmeticNs62 L F) (a : ι → L) (b : ι' → L)
  (g₀ : L) (j : B → L) (u : B → κ' → L) (C : ℝ), ConvexMeasureNs1988 g y w → r ≤ g → (∀ x, QuotOfSize (T 2 g) w x → x ∈ z.A) → a ≠ 0 → g₀ ≠ 0 →
  (∀ x ∈ insert g₀ (Set.range a ∪ Set.range b), QuotOfSize g w x) →
  (∀ β, j β ≠ 0 ∧ QuotOfSize g w (j β) ∧ ∀ i, u β i ≠ 0 ∧ QuotOfSize g w (u β i)) →
  (∀ O : ValuationSubring L, (∀ q : ℚ, (q : L) ∈ O) → ∃ β, (∀ i, O.valuation (u β i) = 1) ∧
    O.valuation g₀ * valDef_34 O a ≤ O.valuation (j β) ^ r * valDef_34 O b) →
  (∀ α β, artin_galois_lt_of_sum_lem (fun v => Real.log (norm_integral_eq_of_measurable_lem v)) (fun β => z.val (j β)) (fun β i => z.val (u β i)) α β ≤ C) →
  logHeight (fun i => z.val (a i)) ≤ logHeight (fun i => z.val (b i)) + r * C + finrank ℚ F * (T 50 g : ℕ)
def CoeffSumStruct2 : Prop := ∀ (L ι : Type) [Field L] [IsAlgClosed L] [CharZero L] (ξ : ι → L) (κ : Subfield L) (ν s b₀ : ℕ)
  (Φ : Fin (ν + 1) → MatrixLinearNs70 L ν) (A : Fin (ν + 1) → Fin (ν + 1) → MatrixLinearNs70 L ν) (x : ArtinGaloisStruct14 L ν) (K j : ℕ), (∀ i, ξ i ∈ κ) →
  (∀ a, (Φ a).IsHomogeneous s) → (∀ a α, (Φ a).coeff α ∈ insert 0 (Set.range ξ)) → (∀ c, X c ^ b₀ = ∑ i, A c i * Φ i) → x 0 = 1 →
  (AlgebraicIndependent κ fun a : Fin ν => x a.succ) → 0 < j → 2 * (j + ν) ≤ K →
  ∃ (D : Fin ν → Derivation κ (adjoin κ (Set.range fun a : Fin ν => x a.succ)) (adjoin κ (Set.range fun a : Fin ν => x a.succ)))
    (U : Finset (Fin ν → adjoin κ (Set.range fun a : Fin ν => x a.succ))),
    (∀ a b, D a ⟨x b.succ, subset_adjoin _ _ ⟨b, rfl⟩⟩ = if a = b then 1 else 0) ∧
    (∀ u ∈ U, IsInfPlaceFinPlaceExistsPred4 D u ≠ 0 ∧ ∀ b, QuotOfSize (T 12 (s + K)) (Sum.elim ξ fun a : Fin ν => x a.succ) (u b : L)) ∧
    ∀ (O : ValuationSubring L) (e : O.ValueGroup), (∀ q : ℚ, (q : L) ∈ O) → 1 ≤ e → (∀ a, PolynomialRingsNs1066 O (Φ a) e) →
      (∀ a b, PolynomialRingsNs1066 O (A a b) e) → ∃ u ∈ U, (∀ b, O.valuation (u b : L) = 1) ∧ ∃ ζ β, ArtinGaloisNs88 O Φ K (j + ν) (e ^ 2) ζ β ∧
        O.valuation β * valDef_34 O x ^ s = valDef_34 O (fun a => eval x (Φ a)) ∧ 1 ≤ O.valuation (ideal_deg_exists_of_mvpoly_poly_lem ζ).det ^ (j * j) * e ^ (2 * ν * j) *
          (O.valuation (IsInfPlaceFinPlaceExistsPred4 D u).1 * valDef_34 O x ^ (ν + 1)) ^ ((j + 2 * ν) * (j + ν))
def MatrixLinearNs1262 {L F κ : Type} [Field L] [Field F] [NumberField F] (w : κ → L) (z : CoreArithmeticNs62 L F) (g : ℕ)
    (f : ∀ O : ValuationSubring L, O.ValueGroup) (h : ℝ) : Prop := ∃ (ι : Type) (_ : Fintype ι) (b : ι → L),
  (∀ i, QuotOfSize g w (b i) ∧ b i ∈ z.A) ∧ (fun i => z.val (b i)) ≠ 0 ∧ (∀ O, valDef_34 O b = f O) ∧ logHeightFinrankDef_2 (fun i => z.val (b i)) = h
def ArtinGaloisStruct154 : Prop := ∀ (L F κ : Type) [Field L] [Field F] [NumberField F] (w : κ → L) (z : CoreArithmeticNs62 L F),
  (∀ g g' f h, g ≤ g' → MatrixLinearNs1262 w z g f h → MatrixLinearNs1262 w z g' f h) ∧
  (∀ g g' f f' h h', MatrixLinearNs1262 w z g f h → MatrixLinearNs1262 w z g' f' h' → MatrixLinearNs1262 w z (g + g') (fun O => f O * f' O) (h + h')) ∧
  (∀ g f h (n : ℕ), MatrixLinearNs1262 w z g f h → MatrixLinearNs1262 w z (n * g) (fun O => f O ^ n) (n * h)) ∧
  ∀ (ι : Type) [Fintype ι] g (f : ι → ∀ O : ValuationSubring L, O.ValueGroup) (h : ι → ℝ), (∀ i, MatrixLinearNs1262 w z g (f i) (h i)) →
    MatrixLinearNs1262 w z (card ι * g) (fun O => ∏ i, f i O) (∑ i, h i)
def ArtinGaloisStruct596 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] (n ν k g r : ℕ) (c : ι → F) (S : Finset ι)
  (y : Fin n × Fin ν → F) (M : MatrixLinearNs1644 c S y k (T 10 g)) (κ : Subfield M.L) (H : ℝ), k ≤ g → r ≤ g → n ≤ g → 0 ≤ H → (∀ i, M.ξ i ∈ κ) →
  ¬ Exceptional (T 30 g) (Sum.elim (fun t : S => c t) y) → (∀ l, logHeightFinrankDef_2 ![1, Sum.elim c y l] ≤ H) →
  ∀ (D : ∀ i, Fin ν → Derivation κ (adjoin κ (Set.range fun a => M.η (i, a))) (adjoin κ (Set.range fun a => M.η (i, a))))
    (U : ∀ i, Finset (Fin ν → adjoin κ (Set.range fun a => M.η (i, a)))),
  (∀ i a b, D i a ⟨M.η (i, b), subset_adjoin _ _ ⟨b, rfl⟩⟩ = if a = b then 1 else 0) →
  (∀ i, ∀ u ∈ U i, IsInfPlaceFinPlaceExistsPred4 (D i) u ≠ 0 ∧ ∀ b, QuotOfSize g (Sum.elim M.ξ fun a => M.η (i, a)) (u b : M.L)) →
  ∀ (g₀ : M.L) (a : ∀ O : ValuationSubring M.L, O.ValueGroup) (f : Fin n → ∀ O : ValuationSubring M.L, O.ValueGroup) (h h' : ℝ),
  g₀ ≠ 0 → QuotOfSize g (Sum.elim M.ξ M.η) g₀ → MatrixLinearNs1262 (Sum.elim M.ξ M.η) M.z g a h →
  (∀ i, ∃ h₁ ≤ h', MatrixLinearNs1262 (Sum.elim M.ξ M.η) M.z g (f i) h₁) →
  (∀ O : ValuationSubring M.L, (∀ q : ℚ, (q : M.L) ∈ O) → ∀ i, ∃ u ∈ U i, (∀ b, O.valuation (u b : M.L) = 1) ∧
    O.valuation g₀ * a O ≤ O.valuation (IsInfPlaceFinPlaceExistsPred4 (D i) u).1 ^ r * f i O) →
  n * h ≤ n * h' + r * (2 * (card ι : ℝ) ^ 2 + 1) * H + (T 70 g : ℕ) * (finrank ℚ F + discrLogAbsDef_2 F)
def IsMvpolyPolySumExistsPred10 : Prop := ∀ ν s, 2 ≤ s → ∃ b₀ c : ℕ, b₀ + c ≤ T 12 (ν + s) ∧ ∀ (K : Type) [Field K] [NumberField K] (Φ : ArtinGaloisNs2890.ArtinGaloisNs82 K ν s)
  (X Y : Set (ArtinGaloisStruct14 K ν)) (U η : ℝ) (m : ℕ), 1 ≤ U → Φ.PolynomialRingsNs4 X Y → AbelianHeightsNs112 U X → AbelianHeightsNs112 U Y →
  (∀ u : GL (Fin (ν + 1)) K, ¬ MatrixLinearNs2764 (c + m) X fun x => ht (u.1.mulVec x) ≤ η * U) →
  ∃ (r : K) (A : Fin (ν + 1) → Fin (ν + 1) → MatrixLinearNs70 K ν) (z : MatrixLinearNs1768 ν m → Fin (ν + 1) ⊕ Fin (ν + 1) → ArtinGaloisStruct14 K ν), r ≠ 0 ∧
    (∀ a, MvPolynomial.X a ^ b₀ = ∑ i, A a i * (C r * Φ.F i)) ∧ (∀ a b, (A a b).IsHomogeneous (b₀ - s)) ∧
    (∀ a α, logHeightFinrankDef_2 ![1, r * (Φ.F a).coeff α] ≤ c * U ∧ ∀ b, logHeightFinrankDef_2 ![1, (A a b).coeff α] ≤ c * U) ∧
    (∀ i t, z i t 0 = 1 ∧ ∃ e : K, e • z i t ∈ X) ∧ (∀ i, η * U < logHeightFinrankDef_2 (core_arithmetic_eq_lem_17920 (z i))) ∧
    ∀ t (G : MatrixLinearNs70 K ν), G.IsHomogeneous m → (∀ i, eval (z i t) G = 0) → G = 0
def IsArtinGaloisLePred150 : Prop := CurveReduction → ArtinGaloisStruct360 → ArtinGaloisStruct8 → CoeffSumStruct2 → ArtinGaloisStruct154 → ArtinGaloisStruct596 → IsMvpolyPolySumExistsPred10 → ∀ N, 1 ≤ N → IsFinrankExistsPred92 N

end
end PolynomialRingsNs1172.B
