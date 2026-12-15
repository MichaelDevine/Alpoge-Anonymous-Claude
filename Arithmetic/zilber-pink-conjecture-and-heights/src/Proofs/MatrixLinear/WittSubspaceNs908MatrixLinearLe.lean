import Proofs.WittSubspace.WittSubspaceNs908Abs130

noncomputable section
namespace Arithmetic2.E.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

theorem matrix_linear_le_of_prime_lem_36 {ι κ φ : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ)
    (r : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ) (U : ℕ → φ → CoreArithmeticNs16 K fun _ : ι => n)
    {j m : ℕ} (hjm : j ≤ m) : null p K n k r τ γ U j ≤ null p K n k r τ γ U m := by
  induction hjm with
  | refl => exact le_rfl
  | step _ ih =>
    exact ih.trans (le_sup_left : _ ≤ null p K n k r τ γ U _ ⊔ _)

theorem matrix_linear_prop_of_prime_lem_22 {α : Type} (q p n : ℕ) (hp : p.Prime) (hpq : ¬ (p : ℤ) ∣ q) (y : α → ℤ) (e : α → ℕ) :
    ∃ y' : α → ℤ, IsPolynomialRingsEqPred136 q ((p : ℤ) ^ n) y e y' := by
  have hpq' : ¬ p ∣ q := fun h => hpq (by exact_mod_cast h)
  have hc : IsCoprime (p : ℤ) q := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpq')
  choose a b hab using fun l => (hc.symm.pow : IsCoprime ((q : ℤ) ^ e l) ((p : ℤ) ^ n))
  refine ⟨fun l => a l * y l, fun l => Int.modEq_iff_dvd.2 ⟨y l * b l, ?_⟩⟩
  linear_combination (-(y l)) * hab l

theorem matrix_linear_eq_lem_6004 : IsWittSubspaceEqPred1542 := by
  intro hKc witt_subspace_eq_lem_1574 ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs IsAbsExistsPred382 J z ρ u g τ γ q matrix_eq_zero_lem_168 hH p _ hpq h_step_hyp_14332
  obtain ⟨z', hz'⟩ := matrix_linear_prop_of_prime_lem_22 q p n (Fact.out) hpq (y' n k q J z u) (e' n k q J τ z u)
  have key : ∀ j ≤ s, ∀ F ∈ null p (MatrixLinearNs370.AlgClosureLoc6 p) n k
      (fun i => aeval (threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p)) (ρ i)) τ γ
      (fun j f => IsPolynomialRingsExistsPred102 p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) j,
      ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) z) F = 0 := by
    intro j
    induction j with
    | zero =>
      intro _ F hF
      rw [(Submodule.mem_bot _).1 hF, map_zero]
    | succ j ih =>
      intro hj F hF
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hF
      rw [map_add, ih (by omega) a ha, zero_add]
      obtain ⟨hle, h_step_hyp_34084⟩ :=
        hKc ι κ φ n s k hn hι hκ hφ hnk hs IsAbsExistsPred382 J z ρ u g τ γ matrix_eq_zero_lem_168 hH p j (by omega) b hb
      exact witt_subspace_eq_lem_1574 ι φ n s k hn J z u τ q p hpq (MatrixLinearNs1910 n k γ j) b hle z' hz'
        (h_step_hyp_14332 z' hz' _ (matrix_linear_le_of_prime_lem_36 p _ n (polynomialRingsDef_150 k) _ _ _ _ (by omega : j + 1 ≤ s) h_step_hyp_34084))
  exact key s le_rfl

end Arithmetic2.E.WittSubspaceNs908
