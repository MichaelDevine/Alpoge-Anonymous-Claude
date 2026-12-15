import Proofs.PolynomialRings.MatrixLinearNs2654WittSubspaceNs738
import Proofs.WittSubspace.WittSubspaceNs1048RingConvexMeasureLt
import Proofs.WittSubspace.WittSubspaceNs1048IdealEq354
import Proofs.MatrixLinear.WittSubspaceNs1048CountCardNcardAbs
import Proofs.WittSubspace.WittSubspaceNs882WittSubspace22

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.MatrixLinearNs2654
open Arithmetic2 Arithmetic2.ConstantTuple
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)

variable [PolynomialRingsNs10]

section chain
variable {ι κ φ : Type} {n s k : ℕ}

private theorem matrix_linear_eq_of_prime_lem_12 (p : ℕ) [Fact p.Prime] (r : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι =>
    n)) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n) (j : ℕ) :
    null p (MatrixLinearNs370.AlgClosureLoc6 p) n k r τ γ U (j + 1) = null p
        (MatrixLinearNs370.AlgClosureLoc6 p) n k r τ γ U j ⊔ CoreArithmeticNs200.submodulePrimeDef_2 p n k r τ γ U j :=
  rfl

theorem matrix_linear_eq_of_prime_abs_lem (p : ℕ) [Fact p.Prime] (r : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι =>
    n)) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n) (w : ArtinGaloisNs1088 p ι (MatrixLinearNs370.AlgClosureLoc6 p)) :
    ∀ (j : ℕ) (F : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n), F ∈ null p (MatrixLinearNs370.AlgClosureLoc6 p) n k r τ γ U j →
      ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) w F ≠ 0 →
      ∃ i < j, ∃ G ∈ CoreArithmeticNs200.submodulePrimeDef_2 p n k r τ γ U i, ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) w G ≠ 0
  | 0, F, hF, coeff_ne_zero_of_val_lem => by
    have h0 : F = 0 := (Submodule.mem_bot _).1 hF
    exact (coeff_ne_zero_of_val_lem (by rw [h0, map_zero])).elim
  | j + 1, F, hF, coeff_ne_zero_of_val_lem => by
    rw [matrix_linear_eq_of_prime_lem_12] at hF
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hF
    by_cases polynomial_rings_eq_lem_496 : ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) w b = 0
    · have ha0 : ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) w a ≠ 0 := by
        intro h; exact coeff_ne_zero_of_val_lem (by rw [map_add, h, polynomial_rings_eq_lem_496, add_zero])
      obtain ⟨i, hi, G, hG, h_ne_zero_hyp_1506⟩ := matrix_linear_eq_of_prime_abs_lem p r τ γ U w j a ha ha0
      exact ⟨i, Nat.lt_succ_of_lt hi, G, hG, h_ne_zero_hyp_1506⟩
    · exact ⟨j, Nat.lt_succ_self j, b, hb, polynomial_rings_eq_lem_496⟩

theorem matrix_linear_prop_of_prime_lem_16 (p : ℕ) [Fact p.Prime] (y : CoreArithmeticNs200.PolynomialRingsNs2322 ι κ φ s → ℤ) (z : ι → ℤ)
    (h : ∀ m, y (.inl m) ≡ z m [ZMOD (p : ℤ) ^ n]) (F : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n) :
    ev (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs200.primeDef_182 ι κ φ n s) (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) y)
        (CoreArithmeticNs200.primeDef_264 (κ := κ) (φ := φ) (s :=
        s) p n F) =
      ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) z) F := by
  unfold CoreArithmeticNs200.primeDef_264 ev
  rw [MvPolynomial.aeval_rename]
  congr 1
  congr 1
  funext v
  have ht := witt_eq_lem_16 (p := p) (S := MatrixLinearNs370.AlgClosureLoc6 p) (ι := Unit) (z := fun _ => y (.inl v.1.1))
    (z' := fun _ => z v.1.1) (l := ()) (n := n) (h v.1.1)
  exact WittSubspaceNs882.witt_coeff_iff_lem_8.1 ht v.1.2 v.2

end chain

section constants
private theorem polynomial_rings_le_lem_560 (k s j : ℕ) : 0 ≤ CoreArithmeticNs200.polynomialRingsDef_958 k s j := by
  unfold CoreArithmeticNs200.polynomialRingsDef_958 CoreArithmeticNs200.polynomialRingsDef_1106 CoreArithmeticNs200.polynomialRingsDef_1178
  split_ifs
  · exact le_rfl
  · positivity

theorem matrix_linear_le_lem_734 {k s : ℕ} (hθ : 0 < CoreArithmeticNs200.polynomialRingsDef_56 k s) (j : ℕ) : CoreArithmeticNs200.polynomialRingsDef_56 k s ≤
    CoreArithmeticNs200.polynomialRingsDef_1194 k s j := by
  unfold CoreArithmeticNs200.polynomialRingsDef_1194
  have : (0 : ℝ) ≤ ((s - j : ℕ) : ℝ) := Nat.cast_nonneg _
  exact le_mul_of_one_le_left hθ.le (by linarith)

theorem matrix_linear_le_lem_152 (k s j : ℕ) : CoreArithmeticNs200.polynomialRingsDef_56 k s ≤ CoreArithmeticNs200.sumDef_214 k s j := by
  unfold CoreArithmeticNs200.sumDef_214
  refine le_add_of_nonneg_right (mul_nonneg ?_ (Finset.sum_nonneg fun i _ => polynomial_rings_le_lem_560 k s i))
  unfold CoreArithmeticNs200.polynomialRingsDef_1106; positivity

end constants

section count
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

theorem matrix_linear_mem_of_prime_lem_30 {ι : Type} [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) {K : Type}
    [CommRing K]
    {θ N μ : ℝ} (T : Finset ι) (hN : 0 ≤ N) (hμ : θ ≤ μ) {R : CoreArithmeticNs16 K dep} (hR : R ∈ IsSubmoduleAbsLtPred2 p dep K 1
        (θ * N)) :
    R ∈ IsSubmoduleAbsLePred p dep K (wittSubspaceDef_564 T) (μ * N) ∧ R ∈ IsSubmoduleAbsLePred p dep K 1 (μ * N) := by
  have h_le_hyp_15394 : θ * N ≤ μ * N := mul_le_mul_of_nonneg_right hμ hN
  constructor
  · rw [supp_iff_lem_50]
    intro a ha
    have h1 : deg_ne_lem p (wittSubspaceDef_564 T) a ≤ deg_ne_lem p 1 a :=
      sum_le_lem_1482 (fun l => by unfold wittSubspaceDef_564; split_ifs <;> simp) a
    linarith [(supp_iff_lem_40.1 hR) a ha]
  · rw [supp_iff_lem_50]
    intro a ha
    linarith [(supp_iff_lem_40.1 hR) a ha]
end count

end ExplicitBounds.MatrixLinearNs2654
