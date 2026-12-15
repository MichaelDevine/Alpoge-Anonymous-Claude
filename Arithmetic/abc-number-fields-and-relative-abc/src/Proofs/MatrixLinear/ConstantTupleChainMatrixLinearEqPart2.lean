import Proofs.MatrixLinear.ConstantTupleSubmodulePrime4
import Proofs.WittSubspace.WittSubspaceNs1048RingConvexMeasureLt
import Proofs.WittSubspace.WittSubspaceNs1048IdealEq354
import Proofs.MatrixLinear.WittSubspaceNs1048CountCardNcardAbs
import Proofs.WittSubspace.WittSubspaceNs882WittSubspace22

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.ConstantTuple
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)

section chain
variable {ι κ φ : Type} {n s k : ℕ}

theorem matrix_linear_eq_of_prime_lem_12 (p : ℕ) [Fact p.Prime] (r : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n))
    (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n) (j : ℕ) :
    null p (MatrixLinearNs370.AlgClosureLoc6 p) n k r τ γ U (j + 1) =
        null p (MatrixLinearNs370.AlgClosureLoc6 p) n k r τ γ U j ⊔ submodulePrimeDef_4 p n k r τ γ U j :=
  rfl

theorem matrix_linear_eq_of_prime_abs_lem (p : ℕ) [Fact p.Prime] (r : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n))
    (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n) (w : ArtinGaloisNs1088 p ι (MatrixLinearNs370.AlgClosureLoc6 p)) :
    ∀ (j : ℕ) (F : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n), F ∈ null p (MatrixLinearNs370.AlgClosureLoc6 p) n k r τ γ U j →
      ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) w F ≠ 0 →
      ∃ i < j, ∃ G ∈ submodulePrimeDef_4 p n k r τ γ U i, ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) w G ≠ 0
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

end chain

section constants
private theorem polynomial_rings_le_lem_560 (k s j : ℕ) : 0 ≤ mvpoly_poly_coeff_le_lem_92 k s j := by
  unfold mvpoly_poly_coeff_le_lem_92 mvpoly_poly_tot_deg_eq_lem_16 polynomialRingsDef_244
  split_ifs
  · exact le_rfl
  · positivity

theorem matrix_linear_le_lem_1268 (k : ℕ) : 0 ≤ polynomialRingsDef_244 k := by
  unfold polynomialRingsDef_244; positivity

theorem matrix_linear_le_lem_734 {k s : ℕ} (hθ : 0 < artinGaloisDef_1422 k s) (j : ℕ) : artinGaloisDef_1422 k s ≤ polynomialRingsDef_974 k s j := by
  unfold polynomialRingsDef_974
  have : (0 : ℝ) ≤ ((s - j : ℕ) : ℝ) := Nat.cast_nonneg _
  exact le_mul_of_one_le_left hθ.le (by linarith)

theorem matrix_linear_le_lem_152 (k s j : ℕ) : artinGaloisDef_1422 k s ≤ sumDef_160 k s j := by
  unfold sumDef_160
  refine le_add_of_nonneg_right (mul_nonneg ?_ (Finset.sum_nonneg fun i _ => polynomial_rings_le_lem_560 k s i))
  unfold mvpoly_poly_tot_deg_eq_lem_16; positivity

theorem matrix_linear_le_lem_96 {k s i j : ℕ} (hij : i ≤ j) : polynomialRingsDef_984 k s i ≤ polynomialRingsDef_984 k s j := by
  unfold polynomialRingsDef_984
  refine div_le_div_of_nonneg_right ?_ (mul_nonneg (polynomial_rings_le_lem_560 k s 1) (matrix_linear_le_lem_1268 k))
  refine pow_le_pow_right₀ ?_ (by omega)
  have : 0 ≤ (k : ℝ) ^ 2 / (3 * polynomialRingsDef_244 k) :=
      div_nonneg (sq_nonneg _) (by have := matrix_linear_le_lem_1268 k; positivity)
  linarith

end constants

section count
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

theorem abs_eq_lem_234 (hs : 0 < s) : IsAbsLePred118 (ι := ι) (φ := φ) κ (⟨s - 1, by omega⟩ : Fin s) =
    Finset.univ := by
  ext l
  simp only [IsAbsLePred118, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  rcases l with m | c | detDef_26 | matrix_linear_ne_zero_lem_760 | u
  · trivial
  · trivial
  · trivial
  · exact Fin.le_iff_val_le_val.2 (by have := matrix_linear_ne_zero_lem_760.1.isLt; simp only; omega)
  · trivial

theorem card_le_lem_1220 (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k) (hφ : Fintype.card φ ≤ k)
    (hn : n ≤ k) (hs : s ≤ k) : Fintype.card (ConvexMeasureNs106 (absDef_140 ι κ φ n s)) ≤
        (4 * k ^ 2 + 2 * k + 1) * k := by
  have e : ConvexMeasureNs106 (absDef_140 ι κ φ n s) ≃ Σ l, Fin (absDef_140 ι κ φ n s l) :=
    { toFun := fun v => ⟨v.1.1, ⟨v.1.2, v.2⟩⟩
      invFun := fun x => ⟨(x.1, x.2.1), x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun l _ => Fintype.card_fin _)) ?_
  simp only [Fintype.sum_sum_type, absDef_140, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, smul_eq_mul, Fintype.card_unit, mul_one, Fintype.card_sum]
  have h1 := Nat.mul_le_mul hι hn
  have h2 := Nat.mul_le_mul hκ hn
  have h3 := Nat.mul_le_mul hs hφ
  have h4 := Nat.mul_le_mul (Nat.mul_le_mul hs hι) hn
  have h5 : k * k ≤ k * k * k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · simp [h]
    · exact Nat.le_mul_of_pos_right _ h
  nlinarith

theorem finrank_lt_of_prime_lem {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (dep : ι → ℕ) {N : ℝ}
    (hN : 0 < N) : 0 < Module.finrank (MatrixLinearNs370.AlgClosureLoc6 p) (SubmoduleStruct50 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N) := by
  rw [Subspace.dual_finrank_eq]
  have h1 : (1 : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) dep) ∈ submoduleDef_258 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N := by
    rw [supp_iff_lem_40]
    intro a ha
    rw [support_one, Finset.mem_singleton] at ha
    subst ha
    simpa [deg_ne_lem] using hN
  exact Module.finrank_pos_iff_exists_ne_zero.2
      ⟨⟨1, h1⟩, fun h => one_ne_zero (congrArg Subtype.val h)⟩

theorem matrix_linear_mem_of_prime_lem_30 {ι : Type} [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) {K : Type}
    [CommRing K]
    {θ N μ : ℝ} (T : Finset ι) (hN : 0 ≤ N) (hμ : θ ≤ μ) {R : CoreArithmeticNs16 K dep}
    (hR : R ∈ IsSubmoduleAbsLtPred2 p dep K 1 (θ * N)) :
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

end Arithmetic2.ConstantTuple
