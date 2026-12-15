import Proofs.ArtinGalois.CoreArithmeticNs3662MvpolyPoly1390

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.PointBounds.ArtinGaloisNs1932

open Arithmetic2.CoreArithmeticNs3662

variable {Ω F : Type} [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F]

def CoreArithmeticNs50 (V : Submodule Ω F) : Prop :=
  ∀ (j : F ≃+* F) (σ : Ω ≃ₐ[ℂ] Ω), (∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c)) →
    ∀ v ∈ V, j v ∈ V

theorem matrix_linear_exists_of_submodule_lem_48 (h_mem_hyp_2074 : Submodule.span Ω (mvpolyPolyDef_1390 Ω F : Set F) = ⊤)
    {V W : Submodule Ω F} (hV : CoreArithmeticNs50 V) {v : F} (core_arithmetic_eq_lem_15176 : v ∈ V) (h_step_hyp_192 : v ∉ W) :
    ∃ w ∈ mvpolyPolyDef_1390 Ω F, w ∈ V ∧ w ∉ W := by
  classical
  let comb : (mvpolyPolyDef_1390 Ω F →₀ Ω) →ₗ[Ω] F :=
    Finsupp.linearCombination Ω (fun u : mvpolyPolyDef_1390 Ω F => (u : F))
  have hex : ∃ n, ∃ c : mvpolyPolyDef_1390 Ω F →₀ Ω, c.support.card = n ∧ comb c ∈ V ∧ comb c ∉ W := by
    have hv' : v ∈ Submodule.span Ω (Set.range fun u : mvpolyPolyDef_1390 Ω F => (u : F)) := by
      rw [Subtype.range_coe_subtype]
      exact h_mem_hyp_2074 ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hv'
    have h_exp_le_hyp_16 : comb c = v := by rw [← hc, Finsupp.linearCombination_apply]
    exact ⟨_, c, rfl, h_exp_le_hyp_16 ▸ core_arithmetic_eq_lem_15176, h_exp_le_hyp_16 ▸ h_step_hyp_192⟩
  obtain ⟨c, core_arithmetic_mem_lem_832, h_mem_hyp_452, h_step_hyp_42952⟩ := Nat.find_spec hex
  have artin_galois_exists_of_submodule_matrix_lem : ∀ e : mvpolyPolyDef_1390 Ω F →₀ Ω, e.support.card < Nat.find hex → comb e ∈ V →
      comb e ∈ W := fun e he h_mem_hyp_2844 => by
    by_contra h_step_hyp_45142
    exact Nat.find_min hex he ⟨e, rfl, h_mem_hyp_2844, h_step_hyp_45142⟩
  obtain ⟨u₀, h_ne_zero_hyp_810⟩ : c.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, Finsupp.support_eq_empty]
    rintro rfl
    exact h_step_hyp_42952 (by rw [map_zero]; exact W.zero_mem)
  have hc₀ : c u₀ ≠ 0 := Finsupp.mem_support_iff.1 h_ne_zero_hyp_810
  set b := (c u₀)⁻¹ • c with hb
  have hbs : b.support = c.support := Finsupp.support_smul_eq (inv_ne_zero hc₀)
  have h_step_hyp_40382 : comb b ∈ V := by rw [hb, map_smul]; exact V.smul_mem _ h_mem_hyp_452
  have h_step_hyp_63144 : comb b ∉ W := by
    rw [hb, map_smul]
    intro h
    apply h_step_hyp_42952
    have := W.smul_mem (c u₀) h
    rwa [smul_smul, mul_inv_cancel₀ hc₀, one_smul] at this
  have hb₁ : b u₀ = 1 := by simp [hb, hc₀]
  clear_value b
  refine ⟨comb b, ?_, h_step_hyp_40382, h_step_hyp_63144⟩
  intro j σ hj
  have hact : ∀ e : mvpolyPolyDef_1390 Ω F →₀ Ω,
      j (comb e) = comb (e.mapRange σ (map_zero σ)) := fun e => by
    simp only [comb, Finsupp.linearCombination_apply]
    rw [map_finsuppSum, Finsupp.sum_mapRange_index
      (h := fun (i : mvpolyPolyDef_1390 Ω F) (a : Ω) => a • (i : F)) fun _ => zero_smul Ω _]
    refine Finsupp.sum_congr fun u _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, hj, u.2 j σ hj]
  set d := b.mapRange σ (map_zero σ) - b with hd
  have h_step_hyp_9120 : ∀ u, d u = σ (b u) - b u := fun u => by simp [hd]
  have hdb : ∀ u, b u = 0 → d u = 0 := fun u h => by rw [h_step_hyp_9120, h, map_zero, sub_zero]
  have h_step_hyp_57016 : comb d = j (comb b) - comb b := by rw [hd, map_sub, hact]
  clear_value d
  have h_mem_hyp_2414 : comb d ∈ V := h_step_hyp_57016 ▸ V.sub_mem (hV j σ hj _ h_step_hyp_40382) h_step_hyp_40382
  have hlt : ∀ e : mvpolyPolyDef_1390 Ω F →₀ Ω, ∀ u ∈ b.support, e.support ⊆ b.support.erase u →
      e.support.card < Nat.find hex := fun e u hu he => by
    rw [← core_arithmetic_mem_lem_832, ← hbs]
    exact (Finset.card_le_card he).trans_lt (Finset.card_erase_lt_of_mem hu)
  have h_tot_deg_le_hyp_12 : comb d ∈ W := by
    refine artin_galois_exists_of_submodule_matrix_lem d (hlt d u₀ (hbs ▸ h_ne_zero_hyp_810) fun u hu => ?_) h_mem_hyp_2414
    rw [Finsupp.mem_support_iff] at hu
    refine Finset.mem_erase.2 ⟨?_, Finsupp.mem_support_iff.2 fun h => hu (hdb u h)⟩
    rintro rfl
    exact hu (by rw [h_step_hyp_9120, hb₁, map_one, sub_self])
  have core_arithmetic_exists_lem_828 : d = 0 := by
    by_contra coeff_ne_zero_of_val_lem
    obtain ⟨u₁, hu₁⟩ : d.support.Nonempty := Finsupp.support_nonempty_iff.2 coeff_ne_zero_of_val_lem
    have hd₁ : d u₁ ≠ 0 := Finsupp.mem_support_iff.1 hu₁
    set e := b - (b u₁ / d u₁) • d with he
    have hce : comb e = comb b - (b u₁ / d u₁) • comb d := by rw [he, map_sub, map_smul]
    have h_step_hyp_35250 : ∀ u, e u = b u - b u₁ / d u₁ * d u := fun u => by simp [he]
    clear_value e
    have h_mem_hyp_2844 : comb e ∈ V := by
      rw [hce]
      exact V.sub_mem h_step_hyp_40382 (V.smul_mem _ h_mem_hyp_2414)
    have h_step_hyp_45142 : comb e ∈ W := by
      have h_supp_mem_hyp_38 : u₁ ∈ b.support := Finsupp.mem_support_iff.2 fun h => hd₁ (hdb u₁ h)
      refine artin_galois_exists_of_submodule_matrix_lem e (hlt e u₁ h_supp_mem_hyp_38 fun u hu => ?_) h_mem_hyp_2844
      rw [Finsupp.mem_support_iff] at hu
      have hu' := h_step_hyp_35250 u
      refine Finset.mem_erase.2
        ⟨?_, Finsupp.mem_support_iff.2 fun h => hu (by rw [hu', h, hdb u h]; ring)⟩
      rintro rfl
      exact hu (by rw [hu', div_mul_cancel₀ _ hd₁, sub_self])
    apply h_step_hyp_63144
    have : comb b = comb e + (b u₁ / d u₁) • comb d := by
      rw [hce, sub_add_cancel]
    rw [this]
    exact W.add_mem h_step_hyp_45142 (W.smul_mem _ h_tot_deg_le_hyp_12)
  have : j (comb b) - comb b = 0 := by rw [← h_step_hyp_57016, core_arithmetic_exists_lem_828, map_zero]
  exact sub_eq_zero.1 this

end Arithmetic2.CoreArithmeticNs3662.PointBounds.ArtinGaloisNs1932
