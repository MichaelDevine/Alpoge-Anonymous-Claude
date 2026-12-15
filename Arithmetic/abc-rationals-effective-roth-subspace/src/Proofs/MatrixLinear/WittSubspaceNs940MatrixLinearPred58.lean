import Proofs.WittSubspace.WittSubspaceNs1048RingConvexMeasureLt
import Proofs.CoreArithmetic.CoreCardExistsPred32Part2

noncomputable section

namespace ExplicitBounds.WittSubspaceNs940

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

def IsMatrixLinearPropPred58 (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k J₀ Q : ℕ) :
    Prop :=
  ∀ (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ), J₀ ≤ J → (∀ l, Arithmetic2.artinGaloisDef (z l) ≤ τ l * J ∧ τ l ≤
        k) →
    (∀ i, Arithmetic2.ArtinGaloisNs60 k Q J (ρ i) ∧ eval z (ρ i) = 0) →
    (∀ j < s, (∀ f, Arithmetic2.ArtinGaloisNs60 k Q J (u j f) ∧ g j f ≤ k ∧ 0 < eval z (u j f) ∧
        Arithmetic2.artinGaloisDef (eval z (u j f)) ≤ k * J) ∧
      Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧
      0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * (Arithmetic2.artinGaloisDef (eval z (u j f)) / J)) →
    M ≠ 0 → Arithmetic2.artinGaloisDef M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      ∀ F ∈ Arithmetic2.null p (MatrixLinearNs370.AlgClosureLoc6 p) n k
          (fun i => aeval (threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p)) (ρ i)) τ γ
          (fun j f => IsPolynomialRingsExistsPred102 p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) s,
        ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) z) F = 0

theorem matrix_linear_le_of_prime_lem_32 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ φ : Type} (n : ℕ)
    {k k' : ℕ} (hk : k ≤ k') {c : ℝ} (hc : 0 < c) (r : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 K fun _ : ι => n)) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → CoreArithmeticNs16 K fun _ : ι => n) (j : ℕ) :
    Arithmetic2.null p K n k r τ γ U j ≤
      Arithmetic2.null p K n k' r (fun l => τ l / c) (fun j => γ j / c) U j := by
  have one : ∀ {ν : Type}, IsSubmoduleAbsLePred p (fun _ : ν => n) K 1 k ≤ IsSubmoduleAbsLePred p (fun _ : ν => n) K 1 k' :=
    fun h => supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 h a ha).trans (Nat.cast_le.2 hk)
  have div : ∀ x : ℝ,
      IsSubmoduleAbsLePred p (fun _ : ι => n) K τ x ≤ IsSubmoduleAbsLePred p (fun _ : ι => n) K (fun l => τ l / c) (x / c) := by
    intro x Q h
    refine supp_iff_lem_50.2 fun a ha => ?_
    have e : deg_ne_lem p (fun l => τ l / c) a = deg_ne_lem p τ a / c := by
      simp only [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum, Finset.sum_div, nsmul_eq_mul]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [e]
    exact div_le_div_of_nonneg_right (supp_iff_lem_50.1 h a ha) hc.le
  have base : Arithmetic2.submoduleAbsDef_20 p K n k r ≤ Arithmetic2.submoduleAbsDef_20 p K n k' r := Submodule.map_mono
      (inf_le_inf_left _ one)
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    exact sup_le_sup ih (inf_le_inf (inf_le_inf one (div _))
      (iInf_mono fun f => mul_le_mul' (sup_le_sup (sup_le_sup_left base _) ih) one))

theorem matrix_linear_prop_lem_1026 {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ]
    {n s k J₀ Q : ℕ} (hk : 0 < k) (h : Arithmetic2.PolynomialRingsNs32 ι κ φ n s (4 * k ^ 2) J₀ Q) :
    IsMatrixLinearPropPred58 ι κ φ n s k J₀ Q := by
  intro J z ρ u g τ γ M matrix_eq_zero_lem_168 hz hρ hu hM h_matrix_hyp_10
  have hc : (0 : ℝ) < 4 * k := by positivity
  have ConvexMeasureNs1902 : 0 ≤ J := (Nat.cast_nonneg J₀).trans matrix_eq_zero_lem_168
  have h_le_hyp_916 : k ≤ 4 * k ^ 2 := by nlinarith
  have h_le_hyp_4674 : J ≤ 4 * k * J := by nlinarith [(Nat.one_le_cast (α := ℝ)).2 hk]
  have witt_subspace_prop_of_exp_tot_deg_lem {F : MvPolynomial ι ℤ} (hF : Arithmetic2.ArtinGaloisNs60 k Q J F) : Arithmetic2.ArtinGaloisNs60 (4 * k ^ 2)
      Q (4 * k * J) F :=
    ⟨hF.1.trans h_le_hyp_916, fun a => (hF.2 a).trans h_le_hyp_4674⟩
  obtain ⟨p, hp, h_not_hyp_164, hkp, hF⟩ :=
    h (4 * k * J) z ρ u g (fun l => τ l / (4 * k)) (fun j => γ j / (4 * k)) M (matrix_eq_zero_lem_168.trans h_le_hyp_4674)
      (fun l => ⟨(hz l).1.trans_eq (by field_simp), by rw [div_le_iff₀ hc]; linarith [(hz l).2]⟩)
      (fun i => ⟨witt_subspace_prop_of_exp_tot_deg_lem (hρ i).1, (hρ i).2⟩)
      (fun j hj => by
        obtain ⟨h₁, h₂, h₃, h₄⟩ := hu j hj
        refine ⟨fun f => ⟨witt_subspace_prop_of_exp_tot_deg_lem (h₁ f).1, (h₁ f).2.1.trans h_le_hyp_916, (h₁ f).2.2.1,
          by linarith [(h₁ f).2.2.2]⟩, h₂, div_nonneg h₃ hc.le, ?_⟩
        have e₁ : γ j / (4 * k) + 1 / ((4 * k ^ 2 : ℕ) : ℝ) = (γ j + 1 / k) / (4 * k) := by
          push_cast
          field_simp
        have e₂ : ∑ f, (g j f : ℝ) * (Arithmetic2.artinGaloisDef (eval z (u j f)) / (4 * k * J)) =
            (∑ f, (g j f : ℝ) * (Arithmetic2.artinGaloisDef (eval z (u j f)) / J)) / (4 * k) := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun f _ => by
            rw [mul_comm (4 * (k : ℝ)) J, ← div_div, mul_div_assoc]
        rw [e₁, e₂]
        exact div_le_div_of_nonneg_right h₄ hc.le)
      hM (h_matrix_hyp_10.trans (mul_le_mul (Nat.cast_le.2 h_le_hyp_916) h_le_hyp_4674 ConvexMeasureNs1902 (Nat.cast_nonneg _)))
  exact ⟨p, hp, h_not_hyp_164, h_le_hyp_916.trans_lt hkp,
    fun F hF' => hF F (matrix_linear_le_of_prime_lem_32 p _ n h_le_hyp_916 hc _ τ γ _ s hF')⟩

end ExplicitBounds.WittSubspaceNs940
