import Mathlib
import Proofs.Polynomial.PolySubmoduleLinearMapLe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.aux_sym_6392.Z

open MvPowerSeries aux_sym_8266.aux_sym_6392 aux_sym_8266.aux_sym_6392.AuxNs831

theorem aux_lem_12026 : AuxNs2366 := by
  intro hinj l Λ D T' c σ J m u Γ p1 L hT' hm hσ hu hli h_step_16749 hdist hp1 h2 hL hI
  have hw1 : ∀ j : Fin m, 1 ≤ wt σ T' j := fun j => by
    rw [wt]
    split_ifs <;> omega
  have h_step_12318 : m ≤ 4 := by
    rw [hm]
    exact (Finset.card_le_univ J).trans (by simp)
  have h_step_21633 : ∀ γ ∈ Γ, ∀ b ∈ L, AuxNs3026 Λ u (p1 + γ) b ∈ AuxNs3503 (wt σ T') T' := by
    intro γ hγ b hb μ hμ
    have hf := (hI γ hγ).1 (AuxNs3026 Λ u (p1 + γ) b) (Ideal.subset_span ⟨b, hb, rfl⟩)
    exact coeff_eq_zero_of_lt_weightedOrder _ (lt_of_lt_of_le (by exact_mod_cast hμ) hf)
  have h_step_30410 : ∀ γ ∈ Γ, ∀ i ∈ J,
      AuxNs3026 Λ u (p1 + γ) (aux_sym_5721 i ^ 2 - Polynomial.aeval (aux_sym_1878 i) (Λ.aux_sym_3081 i)) = 0 :=
    fun γ hγ i hi => poly_aeval_eq_zero_of_complex_lem Λ u _ i (of_complex_lem_48 _ _ (h2 γ hγ i hi))
  have hbase := card_mem_of_lin_indep_complex_lem Λ hinj J u hu hli Γ p1 h_step_16749 hdist h2 (4 * c)
  obtain ⟨K0, hK0⟩ : ∃ K0, K0 = 2 * (4 * c) + 3 * (4 * c) * Γ.card := ⟨_, rfl⟩
  rw [← hK0] at hbase
  have h_step_48755 : ∀ s : ℕ, ∀ t : (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ,
      aux_decl_173 Λ u p1 Γ J (K0 + 36 * D * s) (wt σ T') (s * T') t := by
    classical
    intro s
    induction s with
    | zero =>
      intro t
      exact ⟨0, Submodule.zero_mem _, fun γ _ μ hμ => absurd hμ (by simp)⟩
    | succ s ih =>
      have h_step_50762 : ∀ (r : (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ) (b : aux_sym_7951), b ∈ L →
          aux_decl_173 Λ u p1 Γ J (K0 + 36 * D * (s + 1)) (wt σ T') ((s + 1) * T')
            (fun γ => r γ * AuxNs3026 Λ u (p1 + γ) b) := by
        intro r b hb
        obtain ⟨q, hq, hqr⟩ := ih r
        refine ⟨q * b, ?_, fun γ hγ => ?_⟩
        · have := mem_of_finset_lem_68 J _ _ q b hq (mem_of_mvpoly_complex_lem_15 J (12 * D) b (hL b hb).1 (hL b hb).2)
          rwa [show K0 + 36 * D * s + 3 * (12 * D) = K0 + 36 * D * (s + 1) by ring] at this
        · rw [map_mul, ← sub_mul]
          have := aux_le_lem_2762 (wt σ T') (s * T') T' (Ideal.mul_mem_mul (hqr γ hγ) (h_step_21633 γ hγ b hb))
          rwa [show s * T' + T' = (s + 1) * T' by ring] at this
      have h_step_8889 : ∀ h_step_18614 ∈ Γ, ∀ y ∈ Ideal.span (mvpolyComplexAevalDef_6 Λ u (p1 + h_step_18614) '' L),
          aux_decl_173 Λ u p1 Γ J (K0 + 36 * D * (s + 1)) (wt σ T') ((s + 1) * T') (Pi.single h_step_18614 y) := by
        intro h_step_18614 _ y hy
        obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.mp hy
        have hg : ∀ i, ∃ b ∈ L, AuxNs3026 Λ u (p1 + h_step_18614) b = ↑(g i) := fun i => (g i).2
        choose aux_sym_1749 h_step_23925 h_step_51704 using hg
        have hsplit : Pi.single h_step_18614 y =
            ∑ i, fun γ => (Pi.single h_step_18614 (f i) : (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ) γ *
              AuxNs3026 Λ u (p1 + γ) (aux_sym_1749 i) := by
          funext γ
          rw [← hfg, Finset.sum_apply]
          by_cases hγ : γ = h_step_18614
          · subst hγ
            simp [h_step_51704, smul_eq_mul]
          · simp [hγ]
        rw [hsplit]
        exact sum_mem_of_finset_lem_58 Λ u p1 Γ J _ (wt σ T') _ Finset.univ _ fun i _ => h_step_50762 _ (aux_sym_1749 i) (h_step_23925 i)
      intro t
      obtain ⟨q0, aux_sym_2439, h_step_53866⟩ := hbase t
      have h_step_31253 : ∀ γ, ∃ y z, γ ∈ Γ → (y ∈ Ideal.span (mvpolyComplexAevalDef_6 Λ u (p1 + γ) '' L) ∧
          z ∈ aux_sym_6263 m ^ ((s + 1) * T') ∧ t γ - AuxNs3026 Λ u (p1 + γ) q0 = y + z) := by
        intro γ
        by_cases hγ : γ ∈ Γ
        · obtain ⟨y, hy, z, hz, hyz⟩ :=
            Submodule.mem_sup.mp ((hI γ hγ).2 ((s + 1) * T') (h_step_53866 γ hγ))
          exact ⟨y, z, fun _ => ⟨hy, hz, hyz.symm⟩⟩
        · exact ⟨0, 0, fun h => absurd h hγ⟩
      choose Y Z h_step_4428 using h_step_31253
      have g1 : aux_decl_173 Λ u p1 Γ J (K0 + 36 * D * (s + 1)) (wt σ T') ((s + 1) * T')
          (fun γ => AuxNs3026 Λ u (p1 + γ) q0) :=
        ⟨q0, mono_of_finset_lem_2 J (by omega) aux_sym_2439, fun γ _ => by rw [sub_self]; exact Submodule.zero_mem _⟩
      have g2 : aux_decl_173 Λ u p1 Γ J (K0 + 36 * D * (s + 1)) (wt σ T') ((s + 1) * T')
          (∑ h_step_18614 ∈ Γ, Pi.single h_step_18614 (Y h_step_18614)) :=
        sum_mem_of_finset_lem_58 Λ u p1 Γ J _ (wt σ T') _ Γ _ fun h_step_18614 h_step_29846 => h_step_8889 h_step_18614 h_step_29846 (Y h_step_18614) (h_step_4428 h_step_18614 h_step_29846).1
      have aux_sym_8244 : aux_decl_173 Λ u p1 Γ J (K0 + 36 * D * (s + 1)) (wt σ T') ((s + 1) * T') Z :=
        ⟨0, Submodule.zero_mem _, fun γ hγ => by
          rw [map_zero, sub_zero]
          exact aux_le_lem_10127 (wt σ T') hw1 _ (h_step_4428 γ hγ).2.1⟩
      refine of_complex_lem_19 Λ u p1 Γ J _ (wt σ T') _ t _ (aux_lem_2297 Λ u p1 Γ J _ (wt σ T') _ _ _
        (aux_lem_2297 Λ u p1 Γ J _ (wt σ T') _ _ _ g1 g2) aux_sym_8244) fun γ hγ => ?_
      have hsum : (∑ h_step_18614 ∈ Γ, Pi.single h_step_18614 (Y h_step_18614)) γ = Y γ := by
        rw [Finset.sum_apply, Finset.sum_eq_single γ]
        · simp
        · intro b _ hb
          simp [Ne.symm hb]
        · intro h
          exact absurd hγ h
      simp only [Pi.add_apply]
      rw [hsum]
      have := (h_step_4428 γ hγ).2.2
      linear_combination this
  have h_step_26588 : ∀ k, 1 ≤ k → Γ.card * T' ^ σ * k ^ m ≤ (144 * D * k + (K0 + 1)) ^ m := by
    intro k hk
    have h_step_40890 : Fintype.card ↥Γ * Fintype.card ((j : Fin m) → Fin (auxDef_4501 σ T' k j)) ≤
        (K0 + 36 * D * (4 * k) + 1) ^ J.card := by
      refine aux_le_lem_100 Λ J (K0 + 36 * D * (4 * k)) (4 * k * T') (fun x : ↥Γ => AuxNs3026 Λ u (p1 + ↑x))
        ?_ ?_ (finsuppDef_22 (auxDef_4501 σ T' k)) (aux_injective_lem_299 _) (wt σ T') ?_ ?_
      · intro x c q
        exact eq_of_complex_lem_259 Λ u _ c q
      · intro x i hi
        exact h_step_30410 x.1 x.2 i hi
      · exact finsupp_lt_lem_3 σ T' k h_step_12318 hk hT'
      · intro t
        classical
        obtain ⟨q, hq, hqt⟩ := h_step_48755 (4 * k)
          (fun γ => if h : γ ∈ Γ then t ⟨γ, h⟩ else 0)
        refine ⟨q, hq, fun x => ?_⟩
        simpa [dif_pos x.2] using hqt x.1 x.2
    rw [Fintype.card_coe, card_eq_lem_66 σ T' k hσ, ← hm,
      show K0 + 36 * D * (4 * k) + 1 = 144 * D * k + (K0 + 1) by ring] at h_step_40890
    calc Γ.card * T' ^ σ * k ^ m = Γ.card * (k ^ m * T' ^ σ) := by ring
      _ ≤ _ := h_step_40890
  exact aux_le_lem_8387 _ (144 * D) (K0 + 1) m (by omega) h_step_26588
