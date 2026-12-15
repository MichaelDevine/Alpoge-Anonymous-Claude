module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CardLe910Part2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MonoPart4
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart29
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart27
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Drop
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

section Reindex
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem CombinatoricsGraphNs232.ConvexMeasureNs74.tensor_liouville_eq_of_matrix_lem {w : CombinatoricsGraphNs232} {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : ConvexMeasureShapesNs ω S n a) {σ' : Type} [Fintype σ'] [DecidableEq σ'] {q' : σ' → ℕ} [∀ β, NeZero (q' β)]
    (eqv : σ ≃ σ') {B e : ℝ} (h : w.ConvexMeasureNs74 ω S n a (fun α => q' (eqv α)) B e) :
    w.ConvexMeasureNs74 ω S n (fun P => a P ∘ eqv.symm) q' B e := by
  intro X hX
  have hX' : MatrixLinearNs1134 fun o α => X (eqv α) o := by
    have := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hX (Equiv.piCongrLeft (fun β => ZMod (q' β)) eqv).symm
    convert this using 2
    funext α
    simp
  have h1 := (h (fun α => X (eqv α)) hX').tensor_liouville_eq_of_matrix_lem hst eqv
  have key : ∀ β₁ β₂ : σ', β₁ = β₂ → core_arithmetic_iff_lem_206 (X β₁) = core_arithmetic_iff_lem_206 (X β₂) := by
    rintro _ _ rfl
    rfl
  have h2 : ((fun α => core_arithmetic_iff_lem_206 (X (eqv α))) ∘ eqv.symm) = fun β => core_arithmetic_iff_lem_206 (X β) := by
    funext β
    exact key _ _ (eqv.apply_symm_apply β)
  rw [h2] at h1
  exact h1

theorem artin_galois_eq_lem_1054 {ω : ConvexMeasureNs10} {S : ℝ} {n Q : ℕ} (h : ArtinGaloisNs1154 ω S n fun _ : Unit => Q) (ι : Type) :
    ArtinGaloisNs1154 ω S n fun _ : ι => Q := fun _ => h ()

theorem convex_measure_eq_lem_1016 {ω : ConvexMeasureNs10} {S : ℝ} {n q₀ q₁ Q : ℕ} (h₀ : ArtinGaloisNs1154 ω S n fun _ : Unit => q₀)
    (h₁ : ArtinGaloisNs1154 ω S n fun _ : Unit => q₁) (hq₀ : 0 < q₀) (hlo : q₀ ≤ Q) (hhi : Q ≤ q₁) :
    ArtinGaloisNs1154 ω S n fun _ : Unit => Q := by
  intro _
  refine ⟨(Real.log_le_log (by exact_mod_cast hq₀.trans_le hlo) (by exact_mod_cast hhi)).trans (h₁ ()).1,
    fun P hP => ((h₀ ()).2 P hP).trans (by exact_mod_cast hlo)⟩

omit [Fintype σ] [DecidableEq σ] in
theorem artin_galois_prop_lem_1940 {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ} {σ' : Type} {q : σ → ℕ} {q' : σ' → ℕ} (h : ArtinGaloisNs1154 ω S n q)
    (h' : ArtinGaloisNs1154 ω S n q') : ArtinGaloisNs1154 ω S n (Sum.elim q q') := by
  rintro (x | x)
  exacts [h x, h' x]

end Reindex

def bijDef_18 (r : ℕ) : Fin (2 ^ r) ⊕ Fin (2 ^ r) ≃ Fin (2 ^ (r + 1)) :=
  Equiv.ofBijective
    (Sum.elim (fun β => ⟨2 * β, by have := β.2; rw [pow_succ]; omega⟩)
      (fun β => ⟨2 * β + 1, by have := β.2; rw [pow_succ]; omega⟩))
    (by
      constructor
      · rintro (x | x) (y | y) hxy <;> simp [Fin.ext_iff] at hxy
        · exact congrArg Sum.inl (Fin.ext hxy)
        · omega
        · omega
        · exact congrArg Sum.inr (Fin.ext hxy)
      · intro k
        have hk : (k : ℕ) < 2 ^ r * 2 := lt_of_lt_of_eq k.2 (pow_succ 2 r)
        rcases Nat.even_or_odd' k with ⟨j, hj | hj⟩
        · exact ⟨Sum.inl ⟨j, by omega⟩, Fin.ext (by simp [hj])⟩
        · exact ⟨Sum.inr ⟨j, by omega⟩, Fin.ext (by simp [hj])⟩)

theorem convex_measure_eq_lem_3506 (r : ℕ) (β : Fin (2 ^ r)) : ((bijDef_18 r (Sum.inl β) : Fin (2 ^ (r + 1))) : ℕ) = 2 * β :=
  rfl

theorem convex_measure_eq_lem_3568 (r : ℕ) (β : Fin (2 ^ r)) :
    ((bijDef_18 r (Sum.inr β) : Fin (2 ^ (r + 1))) : ℕ) = 2 * β + 1 :=
  rfl

end AnalyticZeroFree
