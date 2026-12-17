import Proofs.MvPolynomial.MvpolyDetLinearMap2
import Proofs.MvPolynomial.MvpolySubmoduleLinearMapLe2

open MvPolynomial Finsupp
noncomputable section
namespace aux_sym_5167.aux_sym_9444
open aux_sym_4249.AuxNs4096.aux_sym_9450

private theorem card_eq_lem_148 (r n : ℕ) : Fintype.card (aux_sym_384 (auxDef_2553 r n)) = r * n := by
  let e : aux_sym_384 (auxDef_2553 r n) ≃ Fin r × Fin n :=
    { toFun := fun v => (v.1.1, ⟨v.1.2, v.2⟩)
      invFun := fun x => ⟨(x.1, x.2.1), x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

private theorem aux_eq_lem_12504 (p : ℕ) [Fact p.Prime] {r m : ℕ} (a : aux_sym_87 (auxDef_2553 r (m + 1))) :
    (weight (fun v : aux_sym_384 (auxDef_2553 r (m + 1)) => p ^ v.1.2) a : ℝ) = aux_sym_377 p 1 a * (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [aux_sym_377, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_mul, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, aux_sym_3308, Pi.one_apply, one_mul, auxDef_2553]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

theorem aux_lem_1415 : auxDef_12985 := by
  intro aux_sym_1389 aux_sym_484 low p _ K _ _ _ r m N Q γ hN hp hQ hγ h_step_3007
  have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have h_step_2030 : (r * m).factorial * (N + 1) ^ (r * m) ≤ p := by
    refine le_of_lt (lt_of_le_of_lt ?_ hp)
    unfold aux_decl_936
    have h1 : 1 ≤ (r * (m + 1) + 2) * N := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc (r * m).factorial * (N + 1) ^ (r * m) = 1 * ((r * m).factorial * (N + 1) ^ (r * m)) := (one_mul _).symm
      _ ≤ (r * (m + 1) + 2) * N * ((r * m).factorial * (N + 1) ^ (r * m)) := Nat.mul_le_mul_right _ h1
      _ = _ := by ring
  have h_step_12739 : Q ∈ submoduleDef_45 p _ K 1 (N : ℕ) := aux_sym_6919.2 fun a ha => (aux_iff_lem_956.1 hγ a ha).le.trans h_step_3007
  obtain ⟨ρ, R, hρ, h_step_12408, hRs, h_step_45480, h_step_31068⟩ :=
    aux_sym_1389 p K r m Q N 1 (N + 1) hQ h_step_12739 Nat.one_pos hN (by rw [mul_one]) h_step_2030
  set w : aux_sym_384 (auxDef_2553 r (m + 1)) → ℕ := fun v => p ^ v.1.2 with hw
  set c : ℕ := N * (r * m).factorial * (N + 1) ^ (r * m) * p ^ m with hc
  have h_step_38055 : AuxNs4017 w R (c * ρ) := by
    intro a ha
    have h1 := aux_sym_6919.1 h_step_31068 a ha
    have h2 := aux_eq_lem_12504 p a
    have h3 : (weight w a : ℝ) ≤ ((c * ρ : ℕ) : ℝ) := by
      rw [h2, hc]
      push_cast at h1 ⊢
      nlinarith
    exact_mod_cast h3
  obtain ⟨G, h_step_41509, h_step_22058, h_step_48072, h_step_4985⟩ := aux_sym_484 p (aux_sym_384 (auxDef_2553 r (m + 1))) K w _ _ R ρ c hρ h_step_12408 hRs h_step_45480 h_step_38055
  have h_step_53182 : ∀ a ∈ G.support, aux_sym_377 p 1 a ≤ aux_decl_936 r m N := by
    intro a ha
    have h1 : (weight w a : ℝ) ≤ (((Fintype.card (aux_sym_384 (auxDef_2553 r (m + 1))) + 2) * c : ℕ) : ℝ) :=
      Nat.cast_le.2 (h_step_4985 a ha)
    rw [aux_eq_lem_12504 p a, card_eq_lem_148, hc] at h1
    unfold aux_decl_936
    push_cast at h1 ⊢
    have h2 : aux_sym_377 p 1 a * (p : ℝ) ^ m ≤
        ((r * (m + 1) + 2) * N * (r * m).factorial * (N + 1) ^ (r * m)) * (p : ℝ) ^ m := by
      linarith
    exact le_of_mul_le_mul_right h2 hp0
  obtain ⟨a₀, ha₀⟩ := MvPolynomial.support_nonempty.2 h_step_41509
  set G' := aux_sym_9444.comp p _ K (aux_sym_377 p 1 a₀) G with hG'
  have hcoeff : ∀ a, G'.coeff a = if aux_sym_377 p 1 a = aux_sym_377 p 1 a₀ then G.coeff a else 0 := fun a => by
    rw [hG', aux_sym_9444.comp, coeff_weightedHomogeneousComponent]
    rfl
  have h_step_20820 : G' ≠ 0 := by
    intro h
    have h1 : G'.coeff a₀ = G.coeff a₀ := by simp [hcoeff]
    rw [h] at h1
    exact MvPolynomial.mem_support_iff.1 ha₀ (by simpa using h1.symm)
  have h_step_7921 : G' ∈ submoduleDef_85 p _ K 1 (aux_sym_377 p 1 a₀) := by
    refine aux_iff_lem_956.2 fun a ha => ?_
    have := MvPolynomial.mem_support_iff.1 ha
    rw [hcoeff] at this
    by_contra h
    exact this (by simp [h])
  have hsupp : G'.support ⊆ G.support := fun a ha => by
    have := MvPolynomial.mem_support_iff.1 ha
    rw [hcoeff] at this
    split_ifs at this
    · exact MvPolynomial.mem_support_iff.2 this
    · exact absurd rfl this
  have h_step_18300 : G' ∈ supported K {v : aux_sym_384 (auxDef_2553 r (m + 1)) | v.1.2 = 0} := by
    rw [MvPolynomial.mem_supported] at h_step_22058 ⊢
    intro v aux_sym_6589
    obtain ⟨d, hd, h_step_35170⟩ := (mem_vars_iff_mem_support v).1 aux_sym_6589
    exact h_step_22058 ((mem_vars_iff_mem_support v).2 ⟨d, hsupp hd, h_step_35170⟩)
  have h_step_20798 : G' ∈ aux_sym_7393 p ((2 * (r * m) + 1) * (1 : ℕ)) Q := by
    have h := aux_sym_9444.submodule_lem_16 (δ := aux_sym_377 p 1 a₀) hγ h_step_48072 1
    rw [mul_one] at h
    refine (Submodule.span_le (p := (aux_sym_7393 p _ Q).restrictScalars K)).2 ?_ h
    rintro _ ⟨I, hI, A, -, rfl⟩
    exact Ideal.mul_mem_right _ _ (aux_sym_9444.aux_sym_6734 hI Q)
  obtain ⟨I, h, δ, hI, hh, hhom, hδ, h_step_36098⟩ := low p K r m G' (aux_sym_377 p 1 a₀) h_step_20820 h_step_18300 h_step_7921
  refine ⟨h, δ, hh, hhom, ?_, ?_⟩
  · exact_mod_cast hδ.trans (h_step_53182 a₀ ha₀)
  · rw [h_step_36098]
    refine aux_sym_9444.aux_le_lem_5763 ?_ Q (aux_sym_9444.aux_mem_lem_2395 h_step_20798 I)
    push_cast
    linarith

end aux_sym_5167.aux_sym_9444
