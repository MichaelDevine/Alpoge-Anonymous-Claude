import Proofs.IntermediateField.IntermediateFieldRingHomAlgHom16

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs395.AuxNs4214

open aux_sym_5167.AuxNs6291

variable {Ω F : Type} [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F]

def AuxNs99 (V : Submodule Ω F) : Prop :=
  ∀ (j : F ≃+* F) (σ : Ω ≃ₐ[ℂ] Ω), (∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c)) →
    ∀ v ∈ V, j v ∈ V

theorem mem_of_submodule_lem_115 (h_step_26873 : Submodule.span Ω (aux_sym_10631 Ω F : Set F) = ⊤)
    {V W : Submodule Ω F} (hV : AuxNs99 V) {v : F} (aux_sym_6589 : v ∈ V) (h_step_144 : v ∉ W) :
    ∃ w ∈ aux_sym_10631 Ω F, w ∈ V ∧ w ∉ W := by
  classical
  let comb : (aux_sym_10631 Ω F →₀ Ω) →ₗ[Ω] F :=
    Finsupp.linearCombination Ω (fun u : aux_sym_10631 Ω F => (u : F))
  have hex : ∃ n, ∃ c : aux_sym_10631 Ω F →₀ Ω, c.support.card = n ∧ comb c ∈ V ∧ comb c ∉ W := by
    have hv' : v ∈ Submodule.span Ω (Set.range fun u : aux_sym_10631 Ω F => (u : F)) := by
      rw [Subtype.range_coe_subtype]
      exact h_step_26873 ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hv'
    have h_step_8070 : comb c = v := by rw [← hc, Finsupp.linearCombination_apply]
    exact ⟨_, c, rfl, h_step_8070 ▸ aux_sym_6589, h_step_8070 ▸ h_step_144⟩
  obtain ⟨c, aux_sym_7077, h_step_5169, h_step_37944⟩ := Nat.find_spec hex
  have aux_sym_2099 : ∀ e : aux_sym_10631 Ω F →₀ Ω, e.support.card < Nat.find hex → comb e ∈ V →
      comb e ∈ W := fun e he h_step_36868 => by
    by_contra h_step_39866
    exact Nat.find_min hex he ⟨e, rfl, h_step_36868, h_step_39866⟩
  obtain ⟨u₀, h_step_22970⟩ : c.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, Finsupp.support_eq_empty]
    rintro rfl
    exact h_step_37944 (by rw [map_zero]; exact W.zero_mem)
  have hc₀ : c u₀ ≠ 0 := Finsupp.mem_support_iff.1 h_step_22970
  set b := (c u₀)⁻¹ • c with hb
  have hbs : b.support = c.support := Finsupp.support_smul_eq (inv_ne_zero hc₀)
  have h_step_35645 : comb b ∈ V := by rw [hb, map_smul]; exact V.smul_mem _ h_step_5169
  have h_step_55926 : comb b ∉ W := by
    rw [hb, map_smul]
    intro h
    apply h_step_37944
    have := W.smul_mem (c u₀) h
    rwa [smul_smul, mul_inv_cancel₀ hc₀, one_smul] at this
  have hb₁ : b u₀ = 1 := by simp [hb, hc₀]
  clear_value b
  refine ⟨comb b, ?_, h_step_35645, h_step_55926⟩
  intro j σ hj
  have hact : ∀ e : aux_sym_10631 Ω F →₀ Ω,
      j (comb e) = comb (e.mapRange σ (map_zero σ)) := fun e => by
    simp only [comb, Finsupp.linearCombination_apply]
    rw [map_finsuppSum, Finsupp.sum_mapRange_index
      (h := fun (i : aux_sym_10631 Ω F) (a : Ω) => a • (i : F)) fun _ => zero_smul Ω _]
    refine Finsupp.sum_congr fun u _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, hj, u.2 j σ hj]
  set d := b.mapRange σ (map_zero σ) - b with hd
  have h_step_8014 : ∀ u, d u = σ (b u) - b u := fun u => by simp [hd]
  have hdb : ∀ u, b u = 0 → d u = 0 := fun u h => by rw [h_step_8014, h, map_zero, sub_zero]
  have h_step_50466 : comb d = j (comb b) - comb b := by rw [hd, map_sub, hact]
  clear_value d
  have h_step_31238 : comb d ∈ V := h_step_50466 ▸ V.sub_mem (hV j σ hj _ h_step_35645) h_step_35645
  have hlt : ∀ e : aux_sym_10631 Ω F →₀ Ω, ∀ u ∈ b.support, e.support ⊆ b.support.erase u →
      e.support.card < Nat.find hex := fun e u hu he => by
    rw [← aux_sym_7077, ← hbs]
    exact (Finset.card_le_card he).trans_lt (Finset.card_erase_lt_of_mem hu)
  have h_step_9116 : comb d ∈ W := by
    refine aux_sym_2099 d (hlt d u₀ (hbs ▸ h_step_22970) fun u hu => ?_) h_step_31238
    rw [Finsupp.mem_support_iff] at hu
    refine Finset.mem_erase.2 ⟨?_, Finsupp.mem_support_iff.2 fun h => hu (hdb u h)⟩
    rintro rfl
    exact hu (by rw [h_step_8014, hb₁, map_one, sub_self])
  have aux_sym_6653 : d = 0 := by
    by_contra aux_sym_8036
    obtain ⟨u₁, hu₁⟩ : d.support.Nonempty := Finsupp.support_nonempty_iff.2 aux_sym_8036
    have hd₁ : d u₁ ≠ 0 := Finsupp.mem_support_iff.1 hu₁
    set e := b - (b u₁ / d u₁) • d with he
    have hce : comb e = comb b - (b u₁ / d u₁) • comb d := by rw [he, map_sub, map_smul]
    have h_step_31082 : ∀ u, e u = b u - b u₁ / d u₁ * d u := fun u => by simp [he]
    clear_value e
    have h_step_36868 : comb e ∈ V := by
      rw [hce]
      exact V.sub_mem h_step_35645 (V.smul_mem _ h_step_31238)
    have h_step_39866 : comb e ∈ W := by
      have h_step_25215 : u₁ ∈ b.support := Finsupp.mem_support_iff.2 fun h => hd₁ (hdb u₁ h)
      refine aux_sym_2099 e (hlt e u₁ h_step_25215 fun u hu => ?_) h_step_36868
      rw [Finsupp.mem_support_iff] at hu
      have hu' := h_step_31082 u
      refine Finset.mem_erase.2
        ⟨?_, Finsupp.mem_support_iff.2 fun h => hu (by rw [hu', h, hdb u h]; ring)⟩
      rintro rfl
      exact hu (by rw [hu', div_mul_cancel₀ _ hd₁, sub_self])
    apply h_step_55926
    have : comb b = comb e + (b u₁ / d u₁) • comb d := by
      rw [hce, sub_add_cancel]
    rw [this]
    exact W.add_mem h_step_39866 (W.smul_mem _ h_step_9116)
  have : j (comb b) - comb b = 0 := by rw [← h_step_50466, aux_sym_6653, map_zero]
  exact sub_eq_zero.1 this

end aux_sym_5167.AuxNs6291.AuxNs395.AuxNs4214
