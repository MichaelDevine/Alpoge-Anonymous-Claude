module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618FamilyArtinGalois72
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart27
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Drop
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MonoPart4
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart29

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

namespace ConvexMeasureNs618

def card_le_lem_910 (t : ℝ≥0) (j : ℕ) (x : ℝ≥0) : ℝ≥0 := min t (x - j * t)

theorem convex_measure_eq_lem_1016 {σ τ τ' : Type} {ω : ConvexMeasureNs10} {S : ℝ} {n q Q Q₁ : ℕ} (x : τ) (y : τ')
    (h₁ : ArtinGaloisNs1154 ω S n fun _ : τ => q) (h₂ : ArtinGaloisNs1154 ω S n fun _ : τ' => Q₁) (hq : q ≤ Q) (hQ : Q ≤ Q₁) (h_ne_zero_hyp_604 : 0 < Q) :
    ArtinGaloisNs1154 ω S n fun _ : σ => Q := by
  intro _
  refine ⟨le_trans (Real.log_le_log (by exact_mod_cast h_ne_zero_hyp_604) (by exact_mod_cast hQ)) (h₂ y).1, fun P hP => ?_⟩
  exact le_trans ((h₁ x).2 P hP) (by exact_mod_cast hq)

theorem convex_measure_prop_of_prime_lem_24 {σ : Type} [Fintype σ] [DecidableEq σ] {w : CombinatoricsGraphNs232} {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.ConvexMeasureNs74 ω S n a q B e) (hB : B ≤ B') (he : e ≤ e') : w.ConvexMeasureNs74 ω S n a q B' e' :=
  fun X hX => (h X hX).mono hB he

theorem convex_measure_prop_of_prime_lem_48 {σ : Type} [Fintype σ] [DecidableEq σ] {w : CombinatoricsGraphNs232} {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ}
    {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → towerBound → ℤ} {B e : ℝ} (h : w.ConvexMeasureNs1088 ω S n a V B e)
    (hab : ∀ P ∈ ω.S, a P = b P) : w.ConvexMeasureNs1088 ω S n b V B e := by
  obtain ⟨y, f, hy, hf, hfe, hd⟩ := h
  exact ⟨y, f, hy, hf, hfe, fun P hP E hE => by rw [← hab P hP]; exact hd P hP E hE⟩

theorem convex_measure_prop_of_prime_lem_52 {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {w : CombinatoricsGraphNs232}
    {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ} (eq : σ ≃ σ') {q : σ' → ℕ} [∀ β, NeZero (q β)] {p : σ → ℕ}
    [∀ α, NeZero (p α)] (hp : ∀ α, p α = q (eq α)) {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0} (hst : ConvexMeasureShapesNs ω S n a) (prop_fld_1970 : ∀ P ∈ ω.S, ∀ α, a P α = a' P (eq α))
    {B e : ℝ} (h : w.ConvexMeasureNs74 ω S n a p B e) : w.ConvexMeasureNs74 ω S n a' q B e := by
  obtain rfl : p = fun α => q (eq α) := funext hp
  intro X hX
  have hX' : MatrixLinearNs1134 fun o (α : σ) => X (eq α) o := by
    have := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hX (Equiv.piCongrLeft (fun β => ZMod (q β)) eq).symm
    convert this using 1
    funext o
    funext α
    simp [Equiv.piCongrLeft_symm_apply]
  have h1 := (h (fun α => X (eq α)) hX').tensor_liouville_eq_of_matrix_lem hst eq
  have key : ∀ β₁ β₂ : σ', β₁ = β₂ → core_arithmetic_iff_lem_206 (X β₁) = core_arithmetic_iff_lem_206 (X β₂) := by rintro _ _ rfl; rfl
  have e1 : ((fun α => core_arithmetic_iff_lem_206 (X (eq α))) ∘ eq.symm) = fun β => core_arithmetic_iff_lem_206 (X β) := by
    funext β
    exact key _ _ (eq.apply_symm_apply β)
  rw [e1] at h1
  refine convex_measure_prop_of_prime_lem_48 h1 fun P hP => ?_
  funext β
  simp [prop_fld_1970 P hP]

end ConvexMeasureNs618

end AnalyticZeroFree
