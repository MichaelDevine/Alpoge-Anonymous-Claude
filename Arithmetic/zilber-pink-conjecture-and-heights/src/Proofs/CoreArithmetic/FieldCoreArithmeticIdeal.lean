module
public import Proofs.CoreArithmetic.FieldCoreArithmeticEqPart7
public import Proofs.WittSubspace.FieldWittSubspaceExists

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

theorem core_arithmetic_prop_of_ideal_prime_lem_14 [IsDedekindDomain O] {T : Closed2} {ω : Module.Basis D ℤ O} {P : Nat.Primes}
    (hT : T.MatrixLinearNs P) {ε : ℕ → O} (hε : IsIdealMemPred8 P ε) (𝔓 : Ideal O) [𝔓.IsPrime] (val : O → ℕ)
    (zmodDef_48 : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : O) = 1)
    (prop_fld_734 : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (h_ideal_hyp_140 : Ideal O), h_ideal_hyp_140.IsPrime → ((P : ℕ) : O) ∈ h_ideal_hyp_140 → h_ideal_hyp_140 ≠ 𝔓 → ε N ∈ h_ideal_hyp_140 ^ N)
    {f : ℕ} (B : MatrixLinearNs1482 T ω f) (hu : CoreArithmeticStruct310 T ω ε B.u) {κ : Type} [Fintype κ] [DecidableEq κ]
    {X : T.Sub (κ × D)} (hX : X ∈ T.C (κ × D)) (hst : IsMatrixLePred38 T ω X) (hIn : B.ArtinGaloisNs846 X) (a : O) (ha : a ≠ 0) :
    matrixDef_708 T ω a X = T.tensorPower (val a : ℝ) X := by
  have hC : ∀ φ : ℝ, X ⊓ T.tensorPower (-φ) (B.u κ) ∈ T.C (κ × D) := fun φ =>
    (T.C _).inf_mem hX (T.submodule_lt_lem_10 _ _ B.core_arithmetic_mem_lem_318)
  have hS : ∀ φ : ℝ, IsMatrixLePred38 T ω (X ⊓ T.tensorPower (-φ) (B.u κ)) := fun φ =>
    core_arithmetic_prop_lem_2604 (h := hst) (h' := core_arithmetic_prop_lem_2086 B.core_arithmetic_mem_lem_318 (B.schemes_curves_eq_lem_248 κ) _)
  have mvpoly_poly_supp_mem_lem_114 : ∀ φ : ℝ, matrixDef_708 T ω a (X ⊓ T.tensorPower (-φ) (B.u κ)) = T.tensorPower (val a : ℝ) (X ⊓ T.tensorPower (-φ) (B.u κ)) :=
    fun φ => witt_subspace_prop_of_ideal_prime_lem T ω hT hε 𝔓 val zmodDef_48 hP prop_fld_734 hε0 hu _ (hC φ) (hS φ) φ inf_le_right a ha
  have hlim : Tendsto (fun φ : ℝ => T.rel X (X ⊓ T.tensorPower (-φ) (B.u κ))) atTop (𝓝 0) :=
    hIn.congr (fun φ => (T.prop_fld_2318 _ _).symm)
  have val_fld_3716 : ∀ φ : ℝ, matrixDef_708 T ω a (X ⊓ T.tensorPower (-φ) (B.u κ)) ≤ matrixDef_708 T ω a X := fun φ =>
    CoreArithmeticNs170.Sub.matrix_le_lem_6 _ inf_le_left
  have val_fld_2744 : ∀ φ : ℝ, matrixDef_708 T ω a (X ⊓ T.tensorPower (-φ) (B.u κ)) ≤ T.tensorPower (val a : ℝ) X := fun φ => by
    rw [mvpoly_poly_supp_mem_lem_114 φ]
    exact (Closed2.submodule_abs_le_lem_32 _ (hC φ) hX).2 inf_le_left
  have artin_galois_eq_lem_6348 : ∀ φ : ℝ, T.rel (matrixDef_708 T ω a X) (T.tensorPower (val a : ℝ) X) ≤ T.rel X (X ⊓ T.tensorPower (-φ) (B.u κ)) :=
    fun φ => by
      calc T.rel (matrixDef_708 T ω a X) (T.tensorPower (val a : ℝ) X)
          ≤ T.rel (matrixDef_708 T ω a X) (matrixDef_708 T ω a (X ⊓ T.tensorPower (-φ) (B.u κ)))
            + T.rel (matrixDef_708 T ω a (X ⊓ T.tensorPower (-φ) (B.u κ))) (T.tensorPower (val a : ℝ) X) :=
            CoreArithmeticNs3730.convex_measure_le_lem_2974 _ _ _ _
        _ = T.rel (matrixDef_708 T ω a X) (matrixDef_708 T ω a (X ⊓ T.tensorPower (-φ) (B.u κ))) := by
            rw [T.convex_measure_eq_zero_lem_766 (val_fld_2744 φ), add_zero]
        _ ≤ T.rel X (X ⊓ T.tensorPower (-φ) (B.u κ)) := CoreArithmeticNs3730.convex_measure_le_of_mono_lem _ _ _ _
  have core_arithmetic_eq_of_matrix_lem_356 : ∀ φ : ℝ, T.rel (T.tensorPower (val a : ℝ) X) (matrixDef_708 T ω a X) ≤ T.rel X (X ⊓ T.tensorPower (-φ) (B.u κ)) :=
    fun φ => by
      calc T.rel (T.tensorPower (val a : ℝ) X) (matrixDef_708 T ω a X)
          ≤ T.rel (T.tensorPower (val a : ℝ) X) (matrixDef_708 T ω a (X ⊓ T.tensorPower (-φ) (B.u κ)))
            + T.rel (matrixDef_708 T ω a (X ⊓ T.tensorPower (-φ) (B.u κ))) (matrixDef_708 T ω a X) :=
            CoreArithmeticNs3730.convex_measure_le_lem_2974 _ _ _ _
        _ = T.rel (T.tensorPower (val a : ℝ) X) (T.tensorPower (val a : ℝ) (X ⊓ T.tensorPower (-φ) (B.u κ))) := by
            rw [T.convex_measure_eq_zero_lem_766 (val_fld_3716 φ), add_zero, mvpoly_poly_supp_mem_lem_114 φ]
        _ = T.rel X (X ⊓ T.tensorPower (-φ) (B.u κ)) := Closed2.convex_measure_eq_lem_4098 _ hX (hC φ)
  have h1 : T.rel (matrixDef_708 T ω a X) (T.tensorPower (val a : ℝ) X) ≤ 0 := ge_of_tendsto' hlim artin_galois_eq_lem_6348
  have h2 : T.rel (T.tensorPower (val a : ℝ) X) (matrixDef_708 T ω a X) ≤ 0 := ge_of_tendsto' hlim core_arithmetic_eq_of_matrix_lem_356
  exact le_antisymm (T.strict (le_antisymm h1 bot_le)) (T.strict (le_antisymm h2 bot_le))

end AnalyticZeroFree.Field
