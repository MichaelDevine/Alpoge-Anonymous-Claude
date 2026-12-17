import Mathlib
import Proofs.Derivation.DerivationMvpolyMatrixEq4

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.aux_sym_6392.AuxNs831

open MvPowerSeries aux_sym_8266.aux_sym_6392 aux_sym_8266.aux_sym_6392.Z aux_sym_8266.aux_sym_6392.AuxNs4676 aux_sym_8266.aux_sym_6392.AuxNs1321

noncomputable section

def auxDef_9148 (i : Fin 4) (k : ℕ) : aux_sym_7951 :=
  if k % 2 = 0 then aux_sym_1878 i ^ (k / 2) else aux_sym_1878 i ^ ((k - 3) / 2) * aux_sym_5721 i

def aux_sym_27 (J : Finset (Fin 4)) (K : ℕ) (n : ↥J → Fin (K + 1)) : aux_sym_7951 := ∏ i : ↥J, auxDef_9148 i (n i)

theorem eq_of_finset_lem_375 (J : Finset (Fin 4)) (K : ℕ) (a b : Fin 4 → ℕ) (h : finsetDef_175 J K a b)
    (hb : ∀ i, b i ≤ 1) :
    aux_sym_176 a b = aux_sym_27 J K (fun i => ⟨2 * a i + 3 * b i, Nat.lt_succ_of_le (h.2 i)⟩) := by
  rw [aux_sym_176, aux_sym_27, Finset.prod_coe_sort J (fun i => auxDef_9148 i (2 * a i + 3 * b i))]
  symm
  rw [Finset.prod_subset (Finset.subset_univ J)]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [auxDef_9148]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hb i) with h0 | h1
    · rw [h0]
      have : (2 * a i + 3 * 0) % 2 = 0 := by omega
      rw [if_pos this, show (2 * a i + 3 * 0) / 2 = a i by omega]
      simp
    · rw [h1]
      have : ¬ (2 * a i + 3 * 1) % 2 = 0 := by omega
      rw [if_neg this, show (2 * a i + 3 * 1 - 3) / 2 = a i by omega, pow_one]
  · intro i _ hi
    rw [(h.1 i hi).1, (h.1 i hi).2]
    simp [auxDef_9148]

theorem poly_lt_of_complex_lem {l : ℂ} (Λ : AuxNs420 l) (i : Fin 4) : (Λ.aux_sym_3081 i).natDegree < 4 := by
  have := poly_le_of_complex_lem_6 (Λ.aux_sym_7739 i) (aux_decl_67 l)
  rw [AuxNs420.aux_sym_3081]
  omega

theorem reduce {l : ℂ} (Λ : AuxNs420 l) (J : Finset (Fin 4)) (K : ℕ) {V : Type} [AddCommGroup V]
    [Module ℂ V] (Ψ : aux_sym_7951 →ₗ[ℂ] V)
    (hΨ : ∀ q, ∀ i ∈ J, Ψ (q * (aux_sym_5721 i ^ 2 - Polynomial.aeval (aux_sym_1878 i) (Λ.aux_sym_3081 i))) = 0) :
    ∀ a b, finsetDef_175 J K a b → Ψ (aux_sym_176 a b) ∈ Submodule.span ℂ (Set.range fun n => Ψ (aux_sym_27 J K n)) := by
  classical
  have main : ∀ N, ∀ a b, ∑ i, b i = N → finsetDef_175 J K a b →
      Ψ (aux_sym_176 a b) ∈ Submodule.span ℂ (Set.range fun n => Ψ (aux_sym_27 J K n)) := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro a b hN h
      by_cases hb : ∀ i, b i ≤ 1
      · rw [eq_of_finset_lem_375 J K a b h hb]
        exact Submodule.subset_span ⟨_, rfl⟩
      · push Not at hb
        obtain ⟨i, hi⟩ := hb
        have h_step_1603 : i ∈ J := by
          by_contra hn
          have := (h.1 i hn).2
          omega
        set b' : Fin 4 → ℕ := Function.update b i (b i - 2) with hb'
        have h_step_51704 : b = b' + Pi.single i 2 := by
          funext j
          by_cases hj : j = i
          · subst hj
            simp [hb']
            omega
          · simp [hb', hj]
        have hsum : ∑ j, b j = ∑ j, b' j + 2 := by
          rw [h_step_51704]
          simp only [Pi.add_apply]
          rw [Finset.sum_add_distrib]
          simp
        have h_step_16576 : aux_sym_176 a b = aux_sym_176 a b' * aux_sym_5721 i ^ 2 := by
          rw [h_step_51704, show a = a + 0 by simp, aux_eq_lem_2993, ← Pi.single_zero i, aux_eq_lem_7259]
          simp
        have aux_sym_1068 : ∀ k : ℕ, k ≤ 3 → Ψ (aux_sym_176 (a + Pi.single i k) b') ∈
            Submodule.span ℂ (Set.range fun n => Ψ (aux_sym_27 J K n)) := by
          intro k hk
          refine ih (∑ j, b' j) (by omega) _ _ rfl ⟨fun j hj => ?_, fun j => ?_⟩
          · have hji : j ≠ i := fun e => hj (e ▸ h_step_1603)
            simp [hb', hji, (h.1 j hj).1, (h.1 j hj).2]
          · have := h.2 j
            by_cases hj : j = i
            · subst hj
              simp [hb']
              omega
            · simp [hb', hj]
              omega
        have h_step_25907 := hΨ (aux_sym_176 a b') i h_step_1603
        rw [mul_sub, map_sub, sub_eq_zero] at h_step_25907
        rw [h_step_16576, h_step_25907, Polynomial.aeval_eq_sum_range' (poly_lt_of_complex_lem Λ i), Finset.mul_sum,
          map_sum]
        refine Submodule.sum_mem _ fun k hk => ?_
        have aux_sym_9068 : k ≤ 3 := by
          have := Finset.mem_range.mp hk
          omega
        rw [mul_smul_comm, map_smul]
        refine Submodule.smul_mem _ _ ?_
        have : aux_sym_176 a b' * aux_sym_1878 i ^ k = aux_sym_176 (a + Pi.single i k) b' := by
          rw [show b' = b' + 0 by simp, aux_eq_lem_2993, ← Pi.single_zero i, aux_eq_lem_7259]
          simp
        rw [this]
        exact aux_sym_1068 k aux_sym_9068
  intro a b h
  exact main _ a b rfl h

theorem finrank_submodule_le_of_linear_map_lem (J : Finset (Fin 4)) (K : ℕ) {V : Type} [AddCommGroup V] [Module ℂ V]
    (Ψ : aux_sym_7951 →ₗ[ℂ] V) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range fun n => Ψ (aux_sym_27 J K n))) ≤ (K + 1) ^ J.card := by
  have := finrank_range_le_card (R := ℂ) (fun n : ↥J → Fin (K + 1) => Ψ (aux_sym_27 J K n))
  rw [Set.finrank] at this
  simpa [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] using this

def auxDef_4501 (σ T' k : ℕ) {m : ℕ} (j : Fin m) : ℕ := if (j : ℕ) < σ then k * T' else k

def finsuppDef_22 {m : ℕ} (a : Fin m → ℕ) (ν : (j : Fin m) → Fin (a j)) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => (ν j : ℕ)

theorem aux_eq_lem_10080 {m : ℕ} (a : Fin m → ℕ) (ν : (j : Fin m) → Fin (a j)) (j : Fin m) :
    finsuppDef_22 a ν j = ν j := rfl

theorem aux_injective_lem_299 {m : ℕ} (a : Fin m → ℕ) : Function.Injective (finsuppDef_22 a) := by
  intro ν ν' h
  funext j
  exact Fin.ext (by rw [← aux_eq_lem_10080, ← aux_eq_lem_10080, h])

theorem finsupp_lt_lem_3 (σ T' k : ℕ) {m : ℕ} (hm : m ≤ 4) (hk : 1 ≤ k) (hT : 1 ≤ T')
    (ν : (j : Fin m) → Fin (auxDef_4501 σ T' k j)) :
    Finsupp.weight (wt σ T') (finsuppDef_22 (auxDef_4501 σ T' k) ν) < 4 * k * T' := by
  rw [aux_lem_11979]
  have h_step_12338 : ∀ j : Fin m, finsuppDef_22 (auxDef_4501 σ T' k) ν j * wt σ T' j ≤ k * T' - 1 := by
    intro j
    rw [aux_eq_lem_10080]
    have hν := (ν j).isLt
    unfold auxDef_4501 at hν
    unfold wt
    split_ifs at hν ⊢ with h
    · omega
    · have : (ν j : ℕ) ≤ k - 1 := by omega
      calc (ν j : ℕ) * T' ≤ (k - 1) * T' := Nat.mul_le_mul_right _ this
        _ = k * T' - T' := by rw [Nat.sub_mul, one_mul]
        _ ≤ k * T' - 1 := by omega
  have hs := Finset.sum_le_card_nsmul Finset.univ _ _ (fun j _ => h_step_12338 j)
  rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
  have h_step_33949 : 1 ≤ k * T' := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have : m * (k * T' - 1) ≤ 4 * (k * T' - 1) := Nat.mul_le_mul_right _ hm
  have e : 4 * k * T' = 4 * (k * T') := by ring
  rw [e]
  omega

theorem card_eq_lem_66 (σ T' k : ℕ) {m : ℕ} (hσ : σ ≤ m) :
    Fintype.card ((j : Fin m) → Fin (auxDef_4501 σ T' k j)) = k ^ m * T' ^ σ := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  show ∏ i : Fin m, (if (i : ℕ) < σ then k * T' else k) = _
  rw [Fin.prod_univ_eq_prod_range (fun j => if j < σ then k * T' else k) m]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hσ
  rw [Finset.prod_range_add]
  have h1 : ∏ x ∈ Finset.range σ, (if x < σ then k * T' else k) = (k * T') ^ σ := by
    rw [Finset.prod_congr rfl fun x hx => if_pos (Finset.mem_range.mp hx), Finset.prod_const,
      Finset.card_range]
  have h2 : ∏ x ∈ Finset.range r, (if σ + x < σ then k * T' else k) = k ^ r := by
    rw [Finset.prod_congr rfl fun x _ => if_neg (by omega), Finset.prod_const, Finset.card_range]
  rw [h1, h2, mul_pow, pow_add]
  ring

end

end aux_sym_8266.aux_sym_6392.AuxNs831
