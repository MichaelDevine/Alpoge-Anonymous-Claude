import Proofs.General.AuxDefs40

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

namespace AuxNs3310

open Module IntermediateField

theorem bound (hE : AuxNs401) {M : AuxNs400} (Γ : aux_sym_2892 M) (ψ : M.K) (Z : AuxNs157 Γ ψ)
    (hψ : Transcendental M.F ψ) (m : ℕ) (f : Γ.V) (hf : f.1 ∈ aux_sym_1962 M.F ψ m) :
    Γ.ρ f ∈ submodule_aux M.auxDef_206 (fun Q => Γ.ρ (Z.t Q)) m := by
  refine Submodule.subset_span ?_
  intro Q hQ
  obtain ⟨hg, heq⟩ := Z.germ Q hQ
  have h1 := ((hE M Γ Q (Z.A Q) ψ hg hψ).2 _ heq).2.1 m f.1 f.2 hf
  have h2 : Γ.ρ (Z.t Q ^ m * f) ∈ (Q : Set Γ.L) := by
    rw [← hg.image]
    exact ⟨_, by simpa using h1, rfl⟩
  simpa [map_mul, map_pow] using h2

theorem le (hD : AuxNs273) {M : AuxNs400} (Γ : aux_sym_2892 M) (ψ : M.K) (Z : AuxNs157 Γ ψ)
    (hψ : Transcendental M.F ψ) :
    ∑ Q ∈ Z.S, aux_sym_5593 M.auxDef_206 Q (Γ.ρ (Z.t Q)) ≤ finrank M.F⟮ψ⟯ M.K := by
  have aux_sym_3171 : ∀ Q ∈ Z.S, Over M.auxDef_206 Q := Z.divisor.1
  have h := hD M Z.S (fun _ => Γ) (fun Q => Q.1) (fun Q => Z.A Q.1) ψ
    (fun Q => (Z.germ Q.1 (aux_sym_3171 Q.1 Q.2)).1) ?_ hψ (fun Q => Z.t Q.1)
    (fun Q => (Z.germ Q.1 (aux_sym_3171 Q.1 Q.2)).2)
  · rwa [Finset.sum_coe_sort Z.S (fun Q => aux_sym_5593 M.auxDef_206 Q (Γ.ρ (Z.t Q)))] at h
  · intro Q Q' h
    apply Subtype.ext
    have hQ := (Z.germ Q.1 (aux_sym_3171 Q.1 Q.2)).1.image
    have hQ' := (Z.germ Q'.1 (aux_sym_3171 Q'.1 Q'.2)).1.image
    have h' : Z.A Q.1 = Z.A Q'.1 := h
    rw [h'] at hQ
    exact SetLike.coe_injective (hQ.symm.trans hQ')

theorem aux_decl_218 (h_step_21800 : AuxStruct306) (h_step_7988 : AuxNs2341) (hG : AuxNs290) (hP : auxDef_5750)
    (h_step_17875 : AuxNs4317) (hE : AuxNs401) (h_step_9985 : AuxNs82) {M : AuxNs400} (Γ : aux_sym_2892 M) (ψ : M.K)
    (Z : AuxNs157 Γ ψ) (hψ : Transcendental M.F ψ) :
    finrank M.F⟮ψ⟯ M.K ≤ ∑ Q ∈ Z.S, aux_sym_5593 M.auxDef_206 Q (Γ.ρ (Z.t Q)) := by
  have aux_sym_3753 : auxDef_145 M.F M.K := M.function.1
  have hfin : FiniteDimensional M.F⟮ψ⟯ M.K := (h_step_7988 M.F M.K aux_sym_3753).1 ψ hψ
  obtain ⟨c, hc⟩ := h_step_21800.slope M.F M.K ψ hψ hfin
  obtain ⟨c', hc'⟩ := hG M.auxDef_206 Γ.L (h_step_17875 M Γ).2.1
  have key : ∀ m : ℕ, (m * finrank M.F⟮ψ⟯ M.K : ℤ) - c ≤
      c' + m * ∑ Q ∈ Z.S, aux_sym_5593 M.auxDef_206 Q (Γ.ρ (Z.t Q)) := by
    intro m
    have hfd : FiniteDimensional M.F (aux_sym_1962 M.F ψ m) := (hP M.F M.K aux_sym_3753 ψ m hψ).1
    obtain ⟨E', h_step_55987, h_step_769⟩ := h_step_9985 M Γ (aux_sym_1962 M.F ψ m) hfd
    obtain ⟨h_step_15206, hsle⟩ := hc' (fun Q => Γ.ρ (Z.t Q)) Z.S m Z.divisor
    have hle : E' ≤ submodule_aux M.auxDef_206 (fun Q => Γ.ρ (Z.t Q)) m := by
      intro y hy
      have hy' : y ∈ (E' : Set Γ.L) := hy
      rw [h_step_55987] at hy'
      obtain ⟨f, hf, rfl⟩ := hy'
      exact bound hE Γ ψ Z hψ m f hf
    have h1 := Submodule.finrank_mono hle
    have h3 : (finrank M.F (aux_sym_1962 M.F ψ m) : ℤ) ≤
        c' + m * ∑ Q ∈ Z.S, aux_sym_5593 M.auxDef_206 Q (Γ.ρ (Z.t Q)) := by
      exact_mod_cast h_step_769 ▸ h1.trans hsle
    have h2 := (abs_le.mp (hc m)).1
    linarith
  by_contra hlt
  rw [not_le] at hlt
  set d := ∑ Q ∈ Z.S, aux_sym_5593 M.auxDef_206 Q (Γ.ρ (Z.t Q))
  set n := finrank M.F⟮ψ⟯ M.K
  have hm := key (c.toNat + c' + 1)
  have hc0 : c ≤ (c.toNat : ℤ) := Int.self_le_toNat c
  have hmul : ((c.toNat + c' + 1 : ℕ) : ℤ) * (d + 1) ≤ (c.toNat + c' + 1 : ℕ) * n := by
    exact_mod_cast Nat.mul_le_mul_left _ hlt
  push_cast at hm hmul
  nlinarith

end AuxNs3310

theorem AuxNs3310 : auxDef_7249 := by
  intro h_step_21800 h_step_7988 hG hP h_step_17875 hE hD h_step_9985 M Γ ψ Z hψ
  exact ⟨le_antisymm (AuxNs3310.le hD Γ ψ Z hψ)
      (AuxNs3310.aux_decl_218 h_step_21800 h_step_7988 hG hP h_step_17875 hE h_step_9985 Γ ψ Z hψ),
    fun m f hf => AuxNs3310.bound hE Γ ψ Z hψ m f hf⟩

end aux_sym_5167.AuxNs2369
