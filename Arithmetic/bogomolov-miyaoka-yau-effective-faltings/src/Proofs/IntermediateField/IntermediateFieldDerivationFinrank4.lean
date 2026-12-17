import Proofs.IntermediateField.IntermediateFieldDerivationRingHom5

namespace aux_sym_5167.AuxNs6291.Pair

open Module IntermediateField aux_sym_5167.AuxNs6291 aux_sym_5167.AuxNs6291.Pair.IntermediateFieldDerivationNs39

theorem aux_decl_1000 : auxDef_1311 := by
  intro hw hp L Ω F _ _ _ _ _ _ t hB hg C r d₀ d a₀ a hS
  obtain ⟨-, θ, hθ, -, -, hconj⟩ := hp Ω F C.X
  have hfin : FiniteDimensional Ω (C.X.R 2 0) := hw.fld_1753 Ω F _
  have aux_sym_8921 : ((2 : ℤ) • C.X.K + 0 : AuxNs84 Ω F).aux_sym_377 = 2 * (2 * (aux_sym_2928 Ω F : ℤ) - 2) := by
    rw [add_zero, AuxNs84.aux_lem_9692, hw.fld_1093 Ω F C.X]
  have hR : (finrank Ω (C.X.R 2 0) : ℤ) = 3 * aux_sym_2928 Ω F - 3 := by
    have := hw.fld_1690 Ω F ((2 : ℤ) • C.X.K + 0) (by rw [aux_sym_8921]; omega)
    rw [aux_sym_8921] at this
    unfold Frame.R
    linarith
  set K := LinearMap.ker (θ d₀) with h_step_23840
  have h_step_32951 : r ≤ finrank Ω K := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (θ d₀)
    have h2 : finrank Ω (LinearMap.range (θ d₀)) ≤ 1 := (Submodule.finrank_le _).trans (by simp)
    have h3 := hS.card
    rw [← h_step_23840] at h1
    omega
  let Φ : K →ₗ[Ω] (Fin r → Ω) := LinearMap.pi fun i => (θ (d i)).comp K.subtype
  have hΦ : ∀ k i, Φ k i = θ (d i) k.1 := fun k i => rfl
  have aux_sym_1427 : ∀ q : C.X.R 2 0, aux_sym_1211 C.X a₀ q = θ d₀ q := hθ d₀ a₀ hS.lift.1
  have h_step_50864 : ∀ i (q : C.X.R 2 0), aux_sym_1211 C.X (a i) q = θ (d i) q := fun i =>
    hθ (d i) (a i) (hS.lift.2 i)
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro k hk
    have h0 : ((k : C.X.R 2 0) : F) = 0 :=
      hS.inj _ k.1.2 ((aux_sym_1427 k.1).trans (LinearMap.mem_ker.mp k.2)) fun i => by
        rw [h_step_50864, ← hΦ, hk]
        rfl
    exact Subtype.ext (Subtype.ext h0)
  have h_step_10229 : finrank Ω K ≤ r := by
    simpa using LinearMap.finrank_le_finrank_of_injective hinj
  have hsurj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_fin_fun]; omega)).mp hinj
  let E := LinearEquiv.ofBijective Φ ⟨hinj, hsurj⟩
  have hE : ∀ c, Φ (E.symm c) = c := fun c => E.apply_symm_apply c
  let e : Fin r → F := fun i => ((E.symm (Pi.single i 1)).1 : F)
  have hsum : ∀ c : Fin r → Ω, ∑ l, c l • e l = ((E.symm c).1 : F) := by
    intro c
    have hc : c = ∑ l, c l • (Pi.single l 1 : Fin r → Ω) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hc]
    simp [e, map_sum, map_smul]
  have hmem : ∀ c : Fin r → Ω, ((E.symm c).1 : F) ∈ C.X.R 2 0 := fun c => (E.symm c).1.2
  have h_step_53651 : ∀ c : Fin r → Ω, aux_sym_1211 C.X a₀ ((E.symm c).1 : F) = 0 := fun c =>
    (aux_sym_1427 _).trans (LinearMap.mem_ker.mp (E.symm c).2)
  have h_step_54 : ∀ c i, aux_sym_1211 C.X (a i) ((E.symm c).1 : F) = c i := fun c i => by
    rw [h_step_50864, ← hΦ, hE]
  refine ⟨e, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    rw [hsum] at hc
    have h0 : E.symm c = E.symm 0 := (Subtype.ext (Subtype.ext hc)).trans (map_zero E.symm).symm
    simpa using congrFun (E.symm.injective h0) i
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨hmem _, h_step_53651 _⟩
    · rw [Submodule.span_le]
      rintro q ⟨hq, aux_sym_2439⟩
      let k : K := ⟨⟨q, hq⟩, LinearMap.mem_ker.mpr ((aux_sym_1427 ⟨q, hq⟩).symm.trans aux_sym_2439)⟩
      have h_step_51432 : q = ∑ l, Φ k l • e l := by
        rw [hsum]
        have hk : E.symm (Φ k) = k := E.symm_apply_apply k
        rw [hk]
      rw [h_step_51432]
      exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  · intro γ i
    have hjc : ∀ c, C.ρ γ (algebraMap Ω F c) = algebraMap Ω F (γ.toRingEquiv c) := C.aux_sym_1933 γ
    have h_step_30343 : C.ρ γ C.X.x = C.X.x := C.fix γ
    have hfix : ∀ y ∈ L⟮t⟯, γ.toRingEquiv y = y := fun y hy => by
      simpa using γ.commutes ⟨y, C.N.1.algebraMap_mem ⟨y, hy⟩⟩
    have hcomm : ∀ δ : Derivation ℤ Ω Ω, δ t ∈ L⟮t⟯ → (∀ c : L, δ (algebraMap L Ω c) ∈ L⟮t⟯) →
        ∀ c, δ (γ.toRingEquiv c) = γ.toRingEquiv (δ c) := fun δ ht hL =>
      aux_eq_lem_16078 hB hw.fld_2684 δ (fun y hy => mem_of_derivation_alg_hom_lem_5 t δ ht hL hy) _ hfix
    have hc0 := hcomm d₀ (by rw [hS.aux_sym_6637.1]; exact one_mem _) fun c => by
      rw [hS.aux_sym_6637.2]
      exact zero_mem _
    have hci : ∀ l c, d l (γ.toRingEquiv c) = γ.toRingEquiv (d l c) := fun l =>
      hcomm (d l) (by rw [(hS.aux_sym_648 l).1]; exact zero_mem _) fun c => by
        obtain ⟨c', hc'⟩ := (hS.aux_sym_648 l).2 c
        rw [hc']
        exact IntermediateField.algebraMap_mem _ c'
    have h_step_35353 : ∀ q ∈ C.X.R 2 0, C.ρ γ q ∈ C.X.R 2 0 := fun q hq =>
      mem_of_ring_hom_alg_hom_lem_4 hw C.X (C.ρ γ) γ.toRingEquiv hjc h_step_30343 2 hq
    have h_step_37815 : ∀ δ : Derivation ℤ Ω Ω, (∀ c, δ (γ.toRingEquiv c) = γ.toRingEquiv (δ c)) →
        ∀ q : C.X.R 2 0, θ δ ⟨C.ρ γ q, h_step_35353 q q.2⟩ = γ.toRingEquiv (θ δ q) := fun δ hδ q =>
      hconj (C.ρ γ) γ.toRingEquiv hjc δ δ hδ q ⟨C.ρ γ q, h_step_35353 q q.2⟩ (by simp [h_step_30343, C.X.hD])
    set k := E.symm (Pi.single i 1) with h_step_4589
    have aux_sym_6142 : θ d₀ ⟨C.ρ γ k.1, h_step_35353 _ k.1.2⟩ = 0 := by
      rw [h_step_37815 d₀ hc0, LinearMap.mem_ker.mp k.2, map_zero]
    let k' : K := ⟨⟨C.ρ γ k.1, h_step_35353 _ k.1.2⟩, LinearMap.mem_ker.mpr aux_sym_6142⟩
    have h_step_3248 : k' = k := hinj (by
      funext l
      have hk : Φ k = Pi.single i 1 := hE _
      change θ (d l) ⟨C.ρ γ k.1, h_step_35353 _ k.1.2⟩ = Φ k l
      rw [h_step_37815 (d l) (hci l), ← hΦ, hk]
      by_cases h : l = i
      · subst h
        simp
      · simp [h])
    exact congrArg (fun x : K => ((x.1 : C.X.R 2 0) : F)) h_step_3248
  · intro c
    rw [hsum]
    exact ⟨hmem c, h_step_53651 c, h_step_54 c⟩

end aux_sym_5167.AuxNs6291.Pair
