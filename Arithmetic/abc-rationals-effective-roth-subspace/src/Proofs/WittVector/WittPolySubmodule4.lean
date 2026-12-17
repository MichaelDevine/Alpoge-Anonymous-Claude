import Proofs.WittVector.WittPolyPrimeEqZero2
import Proofs.WittVector.WittPolyPrime

section

noncomputable section

namespace aux_sym_4781.aux_sym_5760

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 Polynomial aux_sym_4781.AuxNs265

def aux_decl_717 (G c : ℕ) : ℕ → ℕ
  | 0 => c
  | j + 1 => 2 * c + (G + 1) * aux_decl_717 G c j

theorem aux_mono_lem_123 (G c : ℕ) : Monotone (aux_decl_717 G c) :=
  monotone_nat_of_le_succ fun j => by simp only [aux_decl_717]; nlinarith

def wittPolyPrimeDef_7 (G c n c' : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η S : Type) [CommRing S]
    [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S) (u : S),
    g.natDegree ≤ G → (∀ k, AuxNs4910 p K n x c (g.coeff k)) → g.eval θ = 0 →
    u * ((derivative g).eval θ).coeff 0 = 1 →
    AuxNs4910 p K n x c (WittVector.teichmuller p (θ.coeff 0)) →
    AuxNs4910 p K n x c (WittVector.teichmuller p u) → AuxNs4910 p K n x c' θ

theorem aux_lem_10384 (G c n : ℕ) : wittPolyPrimeDef_7 G c n (aux_decl_717 G c n) := by
  intro p _ K _ _ η S _ _ x g θ u hG hg aux_sym_5102 hu hθ hu'
  rcases subsingleton_or_nontrivial S with hS | hS
  · intro j _
    rw [Subsingleton.elim (θ.coeff j) 0]
    exact Submodule.zero_mem _
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  have hc (j : ℕ) : (c : ℝ) ≤ aux_decl_717 G c j := by
    exact_mod_cast aux_mono_lem_123 G c (Nat.zero_le j)
  have hlt {i j : ℕ} (h : i < j) : (aux_sym_1769 θ j).coeff i = θ.coeff i := by simp [aux_sym_1769, h]
  have aux_sym_1561 {i j : ℕ} (h : j ≤ i) : (aux_sym_1769 θ j).coeff i = 0 := by
    simp [aux_sym_1769, Nat.not_lt.2 h]
  have key (j : ℕ) : AuxNs4910 p K n x (aux_decl_717 G c j) (aux_sym_1769 θ (j + 1)) := by
    induction j with
    | zero =>
      have h : aux_sym_1769 θ 1 = WittVector.teichmuller p (θ.coeff 0) := by
        ext (_ | i) <;> simp [aux_sym_1769, WittVector.teichmuller_coeff_pos]
      rw [h]
      exact hθ
    | succ j ih =>
      intro l hl
      rcases lt_trichotomy l (j + 1) with hlj | rfl | hlj
      · have h := ih l hl
        rw [hlt hlj] at h
        rw [hlt (by omega)]
        exact aux_lem_8859 p K n x
          (by gcongr; exact_mod_cast aux_mono_lem_123 G c (Nat.le_succ j)) h
      · rw [hlt (by omega)]
        have aux_sym_8526 := coeff_eval_of_witt_lem_2 (j := j + 1) g θ (by omega)
        rw [aux_sym_5102, WittVector.zero_coeff] at aux_sym_8526
        have hD : u ^ p ^ (j + 1) * ((derivative g).eval θ).coeff 0 ^ p ^ (j + 1) = 1 := by
          rw [← mul_pow, hu, one_pow]
        have h_step_37815 : θ.coeff (j + 1) =
            -(u ^ p ^ (j + 1) * (g.eval (aux_sym_1769 θ (j + 1))).coeff (j + 1)) := by
          linear_combination u ^ p ^ (j + 1) * aux_sym_8526.symm - θ.coeff (j + 1) * hD
        have h_step_51652 := aux_lem_4412 (hu' 0 (by omega)) (p ^ (j + 1))
        rw [WittVector.teichmuller_coeff_zero] at h_step_51652
        have aux_sym_398 := AuxNs4910.eval g (fun k => (hg k).mono (hc j)) ih hG (j + 1) hl
        rw [h_step_37815]
        refine Submodule.neg_mem _ (aux_lem_8859 p K n x ?_ (aux_mem_lem_1003 h_step_51652 aux_sym_398))
        calc _ = ((c + (G + 1) * aux_decl_717 G c j : ℕ) : ℝ) * (p : ℝ) ^ (j + 1 + 1) / p ^ n := by
              push_cast; ring
          _ ≤ _ := by gcongr; simp only [aux_decl_717]; omega
      · rw [aux_sym_1561 (by omega)]
        exact Submodule.zero_mem _
  intro j hj
  simpa [hlt (Nat.lt_succ_of_lt hj)] using key n j hj

theorem aux_lem_19167 : wittPolyPrimeDef_13 :=
  fun G c n => ⟨aux_decl_717 G c n, aux_lem_10384 G c n⟩

end aux_sym_4781.aux_sym_5760
