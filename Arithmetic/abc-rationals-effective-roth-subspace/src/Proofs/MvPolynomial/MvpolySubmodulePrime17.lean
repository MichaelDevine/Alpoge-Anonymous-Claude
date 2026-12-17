import Proofs.WittVector.WittMvpolyFinrankLt
import Proofs.General.Card28

noncomputable section

namespace aux_sym_4781.aux_sym_8528

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

def mvpolyPrimeAevalDef_12 (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k J₀ Q : ℕ) :
    Prop :=
  ∀ (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ), J₀ ≤ J → (∀ l, aux_sym_5167.aux_sym_17 (z l) ≤ τ l * J ∧ τ l ≤
        k) →
    (∀ i, aux_sym_5167.AuxNs296 k Q J (ρ i) ∧ eval z (ρ i) = 0) →
    (∀ j < s, (∀ f, aux_sym_5167.AuxNs296 k Q J (u j f) ∧ g j f ≤ k ∧ 0 < eval z (u j f) ∧
        aux_sym_5167.aux_sym_17 (eval z (u j f)) ≤ k * J) ∧
      Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧
      0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * (aux_sym_5167.aux_sym_17 (eval z (u j f)) / J)) →
    M ≠ 0 → aux_sym_5167.aux_sym_17 M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      ∀ F ∈ aux_sym_5167.null p (aux_sym_1256.aux_sym_7932 p) n k
          (fun i => aeval (aux_sym_3790 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p)) (ρ i)) τ γ
          (fun j f => aux_sym_2528 p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) s,
        ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) z) F = 0

theorem le_of_prime_lem_61 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ φ : Type} (n : ℕ)
    {k k' : ℕ} (hk : k ≤ k') {c : ℝ} (hc : 0 < c) (r : aux_sym_3628 p κ (AuxStruct4 K fun _ : ι => n)) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → AuxStruct4 K fun _ : ι => n) (j : ℕ) :
    aux_sym_5167.null p K n k r τ γ U j ≤
      aux_sym_5167.null p K n k' r (fun l => τ l / c) (fun j => γ j / c) U j := by
  have one : ∀ {ν : Type}, submoduleDef_45 p (fun _ : ν => n) K 1 k ≤ submoduleDef_45 p (fun _ : ν => n) K 1 k' :=
    fun h => aux_sym_6919.2 fun a ha => (aux_sym_6919.1 h a ha).trans (Nat.cast_le.2 hk)
  have div : ∀ x : ℝ,
      submoduleDef_45 p (fun _ : ι => n) K τ x ≤ submoduleDef_45 p (fun _ : ι => n) K (fun l => τ l / c) (x / c) := by
    intro x Q h
    refine aux_sym_6919.2 fun a ha => ?_
    have e : aux_sym_377 p (fun l => τ l / c) a = aux_sym_377 p τ a / c := by
      simp only [aux_sym_377, Finsupp.weight_apply, Finsupp.sum, Finset.sum_div, nsmul_eq_mul]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [e]
    exact div_le_div_of_nonneg_right (aux_sym_6919.1 h a ha) hc.le
  have base : aux_sym_5167.aux_sym_8787 p K n k r ≤ aux_sym_5167.aux_sym_8787 p K n k' r := Submodule.map_mono
      (inf_le_inf_left _ one)
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    exact sup_le_sup ih (inf_le_inf (inf_le_inf one (div _))
      (iInf_mono fun f => mul_le_mul' (sup_le_sup (sup_le_sup_left base _) ih) one))

theorem aux_lem_14123 {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ]
    {n s k J₀ Q : ℕ} (hk : 0 < k) (h : aux_sym_5167.AuxStruct12 ι κ φ n s (4 * k ^ 2) J₀ Q) :
    mvpolyPrimeAevalDef_12 ι κ φ n s k J₀ Q := by
  intro J z ρ u g τ γ M aux_sym_5952 hz hρ hu hM h_step_19980
  have hc : (0 : ℝ) < 4 * k := by positivity
  have aux_sym_9461 : 0 ≤ J := (Nat.cast_nonneg J₀).trans aux_sym_5952
  have h_step_3248 : k ≤ 4 * k ^ 2 := by nlinarith
  have h_step_16957 : J ≤ 4 * k * J := by nlinarith [(Nat.one_le_cast (α := ℝ)).2 hk]
  have aux_sym_4420 {F : MvPolynomial ι ℤ} (hF : aux_sym_5167.AuxNs296 k Q J F) : aux_sym_5167.AuxNs296 (4 * k ^ 2)
      Q (4 * k * J) F :=
    ⟨hF.1.trans h_step_3248, fun a => (hF.2 a).trans h_step_16957⟩
  obtain ⟨p, hp, h_step_41104, hkp, hF⟩ :=
    h (4 * k * J) z ρ u g (fun l => τ l / (4 * k)) (fun j => γ j / (4 * k)) M (aux_sym_5952.trans h_step_16957)
      (fun l => ⟨(hz l).1.trans_eq (by field_simp), by rw [div_le_iff₀ hc]; linarith [(hz l).2]⟩)
      (fun i => ⟨aux_sym_4420 (hρ i).1, (hρ i).2⟩)
      (fun j hj => by
        obtain ⟨h₁, h₂, h₃, h₄⟩ := hu j hj
        refine ⟨fun f => ⟨aux_sym_4420 (h₁ f).1, (h₁ f).2.1.trans h_step_3248, (h₁ f).2.2.1,
          by linarith [(h₁ f).2.2.2]⟩, h₂, div_nonneg h₃ hc.le, ?_⟩
        have e₁ : γ j / (4 * k) + 1 / ((4 * k ^ 2 : ℕ) : ℝ) = (γ j + 1 / k) / (4 * k) := by
          push_cast
          field_simp
        have e₂ : ∑ f, (g j f : ℝ) * (aux_sym_5167.aux_sym_17 (eval z (u j f)) / (4 * k * J)) =
            (∑ f, (g j f : ℝ) * (aux_sym_5167.aux_sym_17 (eval z (u j f)) / J)) / (4 * k) := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun f _ => by
            rw [mul_comm (4 * (k : ℝ)) J, ← div_div, mul_div_assoc]
        rw [e₁, e₂]
        exact div_le_div_of_nonneg_right h₄ hc.le)
      hM (h_step_19980.trans (mul_le_mul (Nat.cast_le.2 h_step_3248) h_step_16957 aux_sym_9461 (Nat.cast_nonneg _)))
  exact ⟨p, hp, h_step_41104, h_step_3248.trans_lt hkp,
    fun F hF' => hF F (le_of_prime_lem_61 p _ n h_step_3248 hc _ τ γ _ s hF')⟩

end aux_sym_4781.aux_sym_8528
