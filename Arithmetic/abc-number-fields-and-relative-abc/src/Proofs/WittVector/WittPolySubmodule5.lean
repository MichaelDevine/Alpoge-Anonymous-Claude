import Proofs.WittVector.WittMvpolyFinrankDefs3
import Proofs.WittVector.WittNumberFieldMvpoly62
import Proofs.MvPolynomial.Mvpoly46
import Proofs.WittVector.WittMvpolyPolyMono2

section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.Loc.AuxNs302
open Polynomial aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V.aux_sym_280

def wittPolyPrimeDef_5 (G c n c' : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η S : Type)
  [CommRing S] [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S)
      (u : S),
    g.natDegree ≤ G → (∀ k, AuxNs1362 p K n x c (g.coeff k)) → g.eval θ = 0 →
        u * ((derivative g).eval θ).coeff 0 = 1 →
    AuxNs1362 p K n x c (WittVector.teichmuller p (θ.coeff 0)) →
        AuxNs1362 p K n x c (WittVector.teichmuller p u) →
    AuxNs1362 p K n x c' θ

theorem aux_lem_23726 (hs : wittPrimeDef_11) (G c n : ℕ) : wittPolyPrimeDef_5 G c n (aux_decl_717 G c n) := by
  intro p _ K _ _ η S _ _ x g θ u hG hg aux_sym_5102 hu hθ hu'
  rcases subsingleton_or_nontrivial S with hS | hS
  · intro j _
    rw [Subsingleton.elim (θ.coeff j) 0]
    exact Submodule.zero_mem _
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨mono, one, h_step_29763, -, int, h_step_18727, mulI, -⟩ := hs p K n η S x
  have h_step_39732 : ∀ {a b : ℕ} {z : WittVector p S}, a ≤ b → AuxNs1362 p K n x a z →
      AuxNs1362 p K n x b z := by
    intro a b z hab h j hj
    exact mono (by gcongr <;> exact_mod_cast hab) (h j hj)
  have h_step_13964 : ∀ a : ℕ, AuxNs1362 p K n x a (0 : WittVector p S) := fun a j _ => by
    simp only [WittVector.zero_coeff]; exact Submodule.zero_mem _
  have h_step_49828 : ∀ {a : ℕ} {z : WittVector p S}, AuxNs1362 p K n x a z → ∀ m : ℕ,
      AuxNs1362 p K n x (m * a : ℕ) (z ^ m) := by
    intro a z hz m
    induction m with
    | zero => simpa using int 1
    | succ m ih => rw [pow_succ, show (m + 1) * a = m * a + a by ring]; exact mulI _ _ _ _ ih hz
  have aux_sym_10013 : ∀ {a : ℝ} {y : S}, y ∈ submoduleDef_114 p K n x a → ∀ m : ℕ,
      y ^ m ∈ submoduleDef_114 p K n x (m * a) := by
    intro a y hy m
    induction m with
    | zero => simpa using one
    | succ m ih =>
      rw [pow_succ, show ((m + 1 : ℕ) : ℝ) * a = m * a + a by push_cast; ring]
      exact h_step_29763 _ _ _ _ ih hy
  have h_step_50944 : ∀ (C : ℕ) (s : Finset ℕ) (f : ℕ → WittVector p S),
      (∀ k ∈ s, AuxNs1362 p K n x C (f k)) →
      AuxNs1362 p K n x C (∑ k ∈ s, f k) := fun C s f hf =>
    Finset.sum_induction f (AuxNs1362 p K n x C) (fun a b ha hb => (h_step_18727 C a b ha hb).1)
        (h_step_13964 C) hf
  have hu0 : ∀ j < n, u ^ p ^ j ∈ submoduleDef_114 p K n x (c * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j hj
    have h1 := hu' 0 (by omega)
    rw [WittVector.teichmuller_coeff_zero] at h1
    have h2 := aux_sym_10013 h1 (p ^ j)
    convert h2 using 2
    push_cast; ring
  have main : ∀ j < n, θ.coeff j ∈ submoduleDef_114 p K n x
      (aux_decl_717 G c j * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    intro hj
    cases j with
    | zero =>
      have h1 := hθ 0 hj
      rw [WittVector.teichmuller_coeff_zero] at h1
      rw [show aux_decl_717 G c 0 = c from rfl]
      exact h1
    | succ i =>
      have h_step_23956 : AuxNs1362 p K n x (aux_decl_717 G c i) (aux_sym_1769 θ (i + 1)) := by
        intro l hl
        by_cases hli : l < i + 1
        · simp only [aux_sym_1769, WittVector.coeff_mk, if_pos hli]
          exact mono (by gcongr <;> exact_mod_cast aux_mono_lem_123 G c (show l ≤ i by omega))
              (ih l hli hl)
        · simp only [aux_sym_1769, WittVector.coeff_mk, if_neg hli]
          exact Submodule.zero_mem _
      have aux_sym_398 : AuxNs1362 p K n x (c + G * aux_decl_717 G c i : ℕ) (g.eval (aux_sym_1769 θ (i + 1))) := by
        rw [eval_eq_sum_range' (Nat.lt_succ_of_le hG)]
        refine h_step_50944 _ _ _ fun k hk => ?_
        have hk' : k ≤ G := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        exact h_step_39732 (by gcongr) (mulI _ _ _ _ (hg k) (h_step_49828 h_step_23956 k))
      have aux_sym_8526 := coeff_eval_of_witt_lem_2 (j := i + 1) g θ (by omega)
      rw [aux_sym_5102] at aux_sym_8526
      simp only [WittVector.zero_coeff] at aux_sym_8526
      have hD : u ^ p ^ (i + 1) * ((derivative g).eval θ).coeff 0 ^ p ^ (i + 1) = 1 := by
        rw [← mul_pow, hu, one_pow]
      have h_step_37815 : θ.coeff (i + 1) = -(u ^ p ^ (i + 1) * (g.eval (aux_sym_1769 θ (i + 1))).coeff
          (i + 1)) := by
        linear_combination u ^ p ^ (i + 1) * aux_sym_8526.symm - θ.coeff (i + 1) * hD
      rw [h_step_37815]
      refine Submodule.neg_mem _ ?_
      have hm := h_step_29763 _ _ _ _ (hu0 (i + 1) hj) (aux_sym_398 (i + 1) hj)
      refine mono ?_ hm
      have hb : c + (c + G * aux_decl_717 G c i) ≤ aux_decl_717 G c (i + 1) := by
        show _ ≤ 2 * c + (G + 1) * aux_decl_717 G c i
        nlinarith [Nat.zero_le (aux_decl_717 G c i)]
      calc _ = ((c + (c + G * aux_decl_717 G c i) : ℕ) : ℝ) * (p : ℝ) ^ (i + 1 + 1) / p ^ n := by
            push_cast; ring
        _ ≤ _ := by gcongr <;> exact_mod_cast hb
  intro j hj
  exact mono (by gcongr <;> exact_mod_cast aux_mono_lem_123 G c hj.le) (main j hj)

end aux_sym_5167.aux_sym_10678.Loc.AuxNs302
