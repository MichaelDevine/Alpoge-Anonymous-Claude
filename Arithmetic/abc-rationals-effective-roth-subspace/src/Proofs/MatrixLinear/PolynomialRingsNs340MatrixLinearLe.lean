import Proofs.PolynomialRings.PolynomialRingsNs340LogAbsLe
import Proofs.PolynomialRings.PolynomialRingsNs340LogLe936
import Proofs.PolynomialRings.PolynomialRingsNs340HeightLogEqZero
import Proofs.MatrixLinear.PolynomialRingsNs340DegreesMatrixLinearMem
import Proofs.WittSubspace.PolynomialRingsNs340ScaleWittSubspaceEq

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.PolynomialRingsNs340
open PlacedTensorLiouville Arithmetic2 Arithmetic2.E PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

private theorem matrix_linear_le_of_prime_lem_36 {ι κ φ : Type} {n p : ℕ} [Fact p.Prime] {K : Type} [Field K] {k : ℕ}
    {r : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → CoreArithmeticNs16 K fun _ : ι => n} :
    Monotone (null p K n k r τ γ U) :=
  monotone_nat_of_le_succ fun _ => le_sup_left

private theorem matrix_linear_prop_of_prime_lem_22 {α : Type} {q p n : ℕ} (hp : p.Prime) (hpq : ¬ (p : ℤ) ∣ q)
    (y : α → ℤ) (e : α → ℕ) : ∃ w : α → ℤ, IsPolynomialRingsEqPred136 q ((p : ℤ) ^ n) y e w := by
  have hc : IsCoprime (q : ℤ) p := (Nat.isCoprime_iff_coprime.2
    ((Nat.Prime.coprime_iff_not_dvd hp).2 fun h => hpq (by exact_mod_cast h))).symm
  choose a b hab using fun l => (hc.pow : IsCoprime ((q : ℤ) ^ e l) ((p : ℤ) ^ n))
  refine ⟨fun l => a l * y l, fun l => Int.modEq_iff_dvd.2 ⟨y l * b l, ?_⟩⟩
  linear_combination (-(y l)) * hab l

variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

theorem matrix_linear_prop_of_mvpoly_poly_lem_402 (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) (hs : s ≤ k) {IsAbsExistsPred382 : ℕ} {J : ℝ}
    {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ}
    {τ : ι → ℝ} {γ : ℕ → ℝ} {q : ℕ} (matrix_eq_zero_lem_168 : 0 < J) (hC : ConstantTuple.IsMvpolyPolyPropPred182 s k IsAbsExistsPred382 J z ρ u g τ γ)
    (p : ℕ) [Fact p.Prime] (hpq : ¬ (p : ℤ) ∣ q)
    (h_step_hyp_14332 : ∀ z', IsPolynomialRingsEqPred136 q ((p : ℤ) ^ n) (absMvpolyPolyDef_6 n k q J z u)
        (mvpolyPolyDef_1046 n k q J τ z u) z' →
      ConstantTuple.IsMvpolyPolyPropPred30 n s (polynomialRingsDef_1110 k) p z' (mvpolyPolyAbsDef_20 n k τ ρ u)
        (fun j f => X (IsMvpolyPolyLtPred26 s j f)) g (mvpolyPolyDef_734 n k τ u) (polynomialRingsDef_254 k γ)) :
    ConstantTuple.IsMvpolyPolyPropPred30 n s k p z ρ u g τ γ := by
  obtain ⟨z', hz'⟩ := matrix_linear_prop_of_prime_lem_22 (n := n) Fact.out hpq (absMvpolyPolyDef_6 n k q J z u)
    (mvpolyPolyDef_1046 n k q J τ z u)
  suffices ∀ j ≤ s, ∀ P ∈ null p (MatrixLinearNs370.AlgClosureLoc6 p) n k (mvpolyPolyDef_948 p n ρ) τ γ
      (mvpolyPolyDef_1252 p n u g) j, ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) z) P = 0
    from this s le_rfl
  intro j
  induction j with
  | zero => rintro - P hP; rw [(Submodule.mem_bot _).1 hP, map_zero]
  | succ j ih =>
    intro hj P hP
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hP
    rw [map_add, ih (by omega) a ha, zero_add]
    obtain ⟨hle, h_step_hyp_34084⟩ := matrix_linear_prop_of_mvpoly_poly_lem_186 hn hι hκ hφ hnk hs matrix_eq_zero_lem_168 hC p
      (by omega) hb
    exact witt_subspace_prop_of_mvpoly_poly_lem_252 k hn J z u τ hpq _ hle hz'
      (h_step_hyp_14332 z' hz' _ (matrix_linear_le_of_prime_lem_36 (by omega : j + 1 ≤ s) h_step_hyp_34084))

end ExplicitBounds.PolynomialRingsNs340
