module
public import Proofs.Topology.FilterEnnrealEq
public import Proofs.Matrix.MatrixIdealPrimeExists

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace aux_sym_9833.Field
open aux_sym_4249

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

theorem eq_of_ideal_lem_101 [IsDedekindDomain O] {T : aux_sym_223} {ω : Module.Basis D ℤ O} {P : Nat.Primes}
    (hT : T.AuxNs4 P) {ε : ℕ → O} (hε : idealDef_36 P ε) (𝔓 : Ideal O) [𝔓.IsPrime] (val : O → ℕ)
    (aux_sym_1515 : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : O) = 1)
    (aux_sym_3785 : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (h_step_53303 : Ideal O), h_step_53303.IsPrime → ((P : ℕ) : O) ∈ h_step_53303 → h_step_53303 ≠ 𝔓 → ε N ∈ h_step_53303 ^ N)
    {f : ℕ} (B : AuxNs3670 T ω f) (hu : auxDef_8472 T ω ε B.u) {κ : Type} [Fintype κ] [DecidableEq κ]
    {X : T.Sub (κ × D)} (hX : X ∈ T.C (κ × D)) (hst : auxDef_13445 T ω X) (hIn : B.AuxStruct101 X) (a : O) (ha : a ≠ 0) :
    matrixDef_268 T ω a X = T.aux_sym_9569 (val a : ℝ) X := by
  have hC : ∀ φ : ℝ, X ⊓ T.aux_sym_9569 (-φ) (B.u κ) ∈ T.C (κ × D) := fun φ =>
    (T.C _).inf_mem hX (T.aux_sym_7336 _ _ B.aux_lem_7351)
  have hS : ∀ φ : ℝ, auxDef_13445 T ω (X ⊓ T.aux_sym_9569 (-φ) (B.u κ)) := fun φ =>
    aux_lem_22300 (h := hst) (h' := aux_lem_17426 B.aux_lem_7351 (B.aux_sym_940 κ) _)
  have aux_sym_9897 : ∀ φ : ℝ, matrixDef_268 T ω a (X ⊓ T.aux_sym_9569 (-φ) (B.u κ)) = T.aux_sym_9569 (val a : ℝ) (X ⊓ T.aux_sym_9569 (-φ) (B.u κ)) :=
    fun φ => eq_of_ideal_lem_45 T ω hT hε 𝔓 val aux_sym_1515 hP aux_sym_3785 hε0 hu _ (hC φ) (hS φ) φ inf_le_right a ha
  have hlim : Tendsto (fun φ : ℝ => T.rel X (X ⊓ T.aux_sym_9569 (-φ) (B.u κ))) atTop (𝓝 0) :=
    hIn.congr (fun φ => (T.fld_2898 _ _).symm)
  have aux_sym_6200 : ∀ φ : ℝ, matrixDef_268 T ω a (X ⊓ T.aux_sym_9569 (-φ) (B.u κ)) ≤ matrixDef_268 T ω a X := fun φ =>
    AuxStruct26.Sub.aux_lem_91 _ inf_le_left
  have aux_sym_4620 : ∀ φ : ℝ, matrixDef_268 T ω a (X ⊓ T.aux_sym_9569 (-φ) (B.u κ)) ≤ T.aux_sym_9569 (val a : ℝ) X := fun φ => by
    rw [aux_sym_9897 φ]
    exact (aux_sym_223.aux_sym_4375 _ (hC φ) hX).2 inf_le_left
  have aux_sym_6793 : ∀ φ : ℝ, T.rel (matrixDef_268 T ω a X) (T.aux_sym_9569 (val a : ℝ) X) ≤ T.rel X (X ⊓ T.aux_sym_9569 (-φ) (B.u κ)) :=
    fun φ => by
      calc T.rel (matrixDef_268 T ω a X) (T.aux_sym_9569 (val a : ℝ) X)
          ≤ T.rel (matrixDef_268 T ω a X) (matrixDef_268 T ω a (X ⊓ T.aux_sym_9569 (-φ) (B.u κ)))
            + T.rel (matrixDef_268 T ω a (X ⊓ T.aux_sym_9569 (-φ) (B.u κ))) (T.aux_sym_9569 (val a : ℝ) X) :=
            AuxStruct318.aux_le_lem_7259 _ _ _ _
        _ = T.rel (matrixDef_268 T ω a X) (matrixDef_268 T ω a (X ⊓ T.aux_sym_9569 (-φ) (B.u κ))) := by
            rw [T.aux_sym_7315 (aux_sym_4620 φ), add_zero]
        _ ≤ T.rel X (X ⊓ T.aux_sym_9569 (-φ) (B.u κ)) := AuxStruct318.aux_le_lem_1306 _ _ _ _
  have aux_sym_4295 : ∀ φ : ℝ, T.rel (T.aux_sym_9569 (val a : ℝ) X) (matrixDef_268 T ω a X) ≤ T.rel X (X ⊓ T.aux_sym_9569 (-φ) (B.u κ)) :=
    fun φ => by
      calc T.rel (T.aux_sym_9569 (val a : ℝ) X) (matrixDef_268 T ω a X)
          ≤ T.rel (T.aux_sym_9569 (val a : ℝ) X) (matrixDef_268 T ω a (X ⊓ T.aux_sym_9569 (-φ) (B.u κ)))
            + T.rel (matrixDef_268 T ω a (X ⊓ T.aux_sym_9569 (-φ) (B.u κ))) (matrixDef_268 T ω a X) :=
            AuxStruct318.aux_le_lem_7259 _ _ _ _
        _ = T.rel (T.aux_sym_9569 (val a : ℝ) X) (T.aux_sym_9569 (val a : ℝ) (X ⊓ T.aux_sym_9569 (-φ) (B.u κ))) := by
            rw [T.aux_sym_7315 (aux_sym_6200 φ), add_zero, aux_sym_9897 φ]
        _ = T.rel X (X ⊓ T.aux_sym_9569 (-φ) (B.u κ)) := aux_sym_223.aux_eq_lem_9031 _ hX (hC φ)
  have h1 : T.rel (matrixDef_268 T ω a X) (T.aux_sym_9569 (val a : ℝ) X) ≤ 0 := ge_of_tendsto' hlim aux_sym_6793
  have h2 : T.rel (T.aux_sym_9569 (val a : ℝ) X) (matrixDef_268 T ω a X) ≤ 0 := ge_of_tendsto' hlim aux_sym_4295
  exact le_antisymm (T.strict (le_antisymm h1 bot_le)) (T.strict (le_antisymm h2 bot_le))

end aux_sym_9833.Field
