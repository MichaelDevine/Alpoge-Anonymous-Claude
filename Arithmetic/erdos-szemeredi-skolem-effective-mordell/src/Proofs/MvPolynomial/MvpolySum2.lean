module
public import Proofs.WittVector.WittMvpolySubmoduleLe15
public import Proofs.MvPolynomial.MvpolySubmoduleAlgHomLe3
public import Proofs.MvPolynomial.MvpolyLogFinsetLe4

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

theorem aux_lem_7199 : auxDef_10281 := by
  unfold auxDef_10281
  intro h_step_54407 h_step_3954 aux_sym_10106 h_step_10585 h_step_36959 h_step_29849 _ h_step_1523 hY hE h_step_44478 n d k r K h e t₀ ν hd ht₀ _ hA h_step_52766 h_step_22293
  obtain ⟨hn, hν, h_step_13652, hh, h_step_45680, aux_sym_9068⟩ := hA
  intro F hF ha
  obtain ⟨D, hD0, h_step_54758, h_step_13365⟩ := h_step_54407 d F (by omega) hF ha
  refine ⟨D, hD0, ?_, ?_⟩
  · refine h_step_54758.trans (mul_le_mul_of_nonneg_right ?_ (by linarith [log_le_of_mvpoly_lem_2 F]))
    exact_mod_cast aux_sym_9068
  intro x y hx hy hxy hF0 p hp hkp h_step_5827 lam s M τ aux_sym_6910 hs hM h_step_33150 hτ h_step_31128 hτ1 hτ2
  have h_step_26085 : ¬ (p : ℤ) ∣ D := fun h' => h_step_5827 (dvd_mul_of_dvd_right h' _)
  have hpxy : ¬ (p : ℤ) ∣ x * y := fun h' => h_step_5827 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h' _) _)
  obtain ⟨ha0, hsq⟩ := h_step_13365 p h_step_26085
  obtain ⟨α, β, h_step_53365, hprim, hind⟩ := h_step_3954 p n d F (by omega) hF.1 ha0 hsq
  obtain ⟨Q, h_step_17208, hQ, h_step_7225⟩ := h_step_22293 p α β hprim
  have hS : ∑ l : Fin 2, (auxDef_9200 n l - 1) ≤ 2 * (n - 1) := by simp [auxDef_9200, Fin.sum_univ_two]
  obtain ⟨f, δ, aux_sym_706, hfh, hδ, h_step_51677⟩ := h_step_36959 (2 * (n - 1)) e p (by omega) (aux_sym_1256.aux_sym_7932 p) (Fin 2) (auxDef_9200 n) Q e
    (fun _ => hn) hS h_step_17208 hQ le_rfl
  refine ⟨aux_sym_2528 p _ _ (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * h), ?_, h_step_44478 p n r h F x y hn hpxy⟩
  refine mvpoly_mem_of_prime_lem_4 h_step_29849 hn aux_sym_706 hfh (by omega) h_step_45680 hQ h_step_51677 (fun I hI => ?_) h_step_31128 hτ1
  refine mvpoly_mem_of_witt_prime_lem h_step_1523 hY hE aux_sym_10106 h_step_10585 hn (by omega) hF.1 h_step_53365 hprim hind hQ h_step_7225 h_step_13652 (by omega) h_step_52766
    ht₀ aux_sym_6910 hs hM h_step_33150 hτ h_step_31128 hτ1 hτ2 I ?_
  have h4 : ((t₀ + 2 * (2 * (n - 1)) : ℕ) : ℝ) ≤ ν := by exact_mod_cast (by omega : t₀ + 2 * (2 * (n - 1)) ≤ ν)
  push_cast at h4 hI ⊢
  linarith

end aux_sym_5167.AuxNs191
