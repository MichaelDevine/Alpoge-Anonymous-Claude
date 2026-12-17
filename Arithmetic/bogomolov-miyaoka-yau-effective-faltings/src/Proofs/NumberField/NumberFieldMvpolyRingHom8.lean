import Proofs.General.AuxLemmas874
import Proofs.NumberField.NumberFieldMvpolyAlgHomIff

namespace AuxNs4536

open CategoryTheory AlgebraicGeometry MonObj NumberField MvPolynomial AuxNs3019.AuxNs3294 AuxNs5806
  AuxNs5191

namespace AuxNs1169

theorem of_mvpoly_lem_376 {k : Type} [Field k] {r : ℕ} {κ : Type} {ρ : κ → MvPolynomial (Fin (r + 1)) k}
    {ω : AuxNs3590 ρ} (G : ω.AuxNs4382) (hΛ : ∀ b, ω.Λ b = ∅) : G.auxDef_120 := by
  refine ⟨∅, fun L _ _ O _ n P x y _ hx _ _ => ?_⟩
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun l => O.valuation (x l)) Finset.univ_nonempty
  have hxb : x b ≠ 0 := by
    intro h0
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hx.1
    have h1 := hb l (Finset.mem_univ _)
    rw [h0, map_zero, le_zero_iff, map_eq_zero] at h1
    exact hl h1
  refine ⟨b, hΛ b, hxb, fun l => ?_⟩
  rw [← O.valuation_le_one_iff, div_eq_mul_inv, map_mul, map_inv₀]
  calc O.valuation (x l) * (O.valuation (x b))⁻¹ ≤ O.valuation (x b) * (O.valuation (x b))⁻¹ :=
        mul_le_mul_left (hb l (Finset.mem_univ _)) _
    _ = 1 := mul_inv_cancel₀ ((map_ne_zero _).2 hxb)

theorem ne_zero_of_subgroup_lem_2 {M N : Type} [Group M] [AddCommGroup N] (f : Additive M ≃+ N) {Γ Γ₀ : Subgroup M}
    (h : ∀ Q ∈ Γ, ∃ n : ℕ, n ≠ 0 ∧ Q ^ n ∈ Γ₀) :
    ∀ v ∈ Γ.toAddSubgroup.map f.toAddMonoidHom, ∃ n : ℕ, n ≠ 0 ∧ n • v ∈ Γ₀.toAddSubgroup.map f.toAddMonoidHom := by
  rintro _ ⟨Q, hQ, rfl⟩
  obtain ⟨n, hn, h_step_22423⟩ := h (Additive.toMul Q) hQ
  refine ⟨n, hn, ⟨.ofMul (Additive.toMul Q ^ n), h_step_22423, ?_⟩⟩
  change f (.ofMul (Additive.toMul Q ^ n)) = n • f Q
  rw [ofMul_pow, ofMul_toMul, map_nsmul]

end AuxNs1169

open AuxNs1169 in
theorem aux_lem_21097 : AuxNs1169 := by
  intro aux_sym_10633 aux_sym_3527 cut presentation aux_sym_2765 K _ A X hX Γ Γ₀ h_step_34017 aux_sym_2075
  obtain ⟨m, ⟨c⟩⟩ := aux_sym_10633 K A
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (aux_sym_356 c)
  obtain ⟨n', σ, h_step_47735, hσ⟩ := cut K A r c X hX
  obtain ⟨n, ρ, ω, G, f, hρ, span, closed, hΛ, hf⟩ := mvpoly_iff_lem_5 aux_sym_3527 presentation c
  haveI : IsAlgClosure K aux_sym_335 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  obtain ⟨s, hs⟩ := aux_sym_2765 K r (Fin n) (Fin n') ρ hρ ω G span closed (of_mvpoly_lem_376 G hΛ) aux_sym_335
    (fun i => map (algebraMap K aux_sym_335) (σ i)) (fun i => (h_step_47735 i).imp fun _ h => h.map _)
    (Γ.toAddSubgroup.map f.toAddMonoidHom) (Γ₀.toAddSubgroup.map f.toAddMonoidHom) (of_subgroup_lem_12 f h_step_34017)
    (ne_zero_of_subgroup_lem_2 f aux_sym_2075)
  classical
  refine ⟨s.image fun a => ((f.symm a.1).toMul, aux_decl_258 f a.2), fun P => ?_⟩
  have on : (f (.ofMul P)).aux_sym_7508 (fun i => map (algebraMap K aux_sym_335) (σ i)) ↔ Set.range P.left ⊆ X := by
    rw [← aux_sym_7477 hf hσ P]
    simp only [AuxNs3590.AuxStruct13.aux_sym_7508, aeval_map_algebraMap]
  have mem : f (.ofMul P) ∈ Γ.toAddSubgroup.map f.toAddMonoidHom ↔ P ∈ Γ := by
    rw [AddSubgroup.mem_map_equiv, AddEquiv.symm_apply_apply]
    rfl
  rw [← mem, ← on, hs]
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨_, Finset.mem_image_of_mem _ ha, (aux_iff_lem_1793 f a P).2 h⟩
  · rintro ⟨_, hb, h⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    exact ⟨a, ha, (aux_iff_lem_1793 f a P).1 h⟩

namespace AuxNs1624

open AuxNs1169 in
theorem aux_lem_21097 : AuxNs1169 := by
  intro ext embeds h_step_48402 aux_sym_10633 sat aux_sym_2765 K _ G X hX Γ Γ₀ h_step_34017 aux_sym_2075
  obtain ⟨r, n, ρ, T, E, ψ, hρ, h_step_206, hψ⟩ := ext K G
  obtain ⟨r', n', ρ', T', φ, o, e, ω, h, h_step_39170, hφ, h0, hΛ, h_step_8686⟩ := embeds K r (Fin n) ρ hρ T h_step_206 G.t E
  obtain ⟨H, span, closed, hH⟩ := h_step_48402 K r' (Fin n') ρ' h_step_39170 T' o e h0 ω h hΛ h_step_8686
  have aux_sym_2694 : H.auxDef_120 :=
    sat K r (Fin n) ρ hρ T h_step_206 G.t E r' (Fin n') ρ' h_step_39170 T' φ hφ ω H hΛ hH
  let ψ' : ∀ (R : Type) [CommRing R] [Algebra K R],
      T'.aux_sym_3628 R ≃+ Additive (Over.mk (schemeRingHomDef_27 (algebraMap K R)) ⟶ G.X) := fun R _ _ => (φ R).symm.trans (ψ R)
  have hψ' : ∀ (R S : Type) [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] (f : R →ₐ[K] S) (P : T'.aux_sym_3628 R),
      (ψ' S (T'.map f P)).toMul.left = schemeRingHomDef_27 (f : R →+* S) ≫ (ψ' R P).toMul.left := by
    intro R S _ _ _ _ f P
    obtain ⟨Q, rfl⟩ := (φ R).surjective P
    simp only [ψ', AddEquiv.trans_apply]
    rw [← hφ, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
    exact hψ R S f Q
  obtain ⟨-, h_step_26491⟩ := aux_sym_10633 K G r' (Fin n') ρ' T' ψ' hψ'
  obtain ⟨eL, h_step_47537⟩ := hH aux_sym_335
  let f : Additive G.AuxStruct13 ≃+ H.AuxStruct13 aux_sym_335 := (ψ' aux_sym_335).symm.trans eL
  obtain ⟨n'', σ, h_step_47735, hσ⟩ := h_step_26491 X hX
  have on : ∀ P : G.AuxStruct13, (f (.ofMul P)).aux_sym_7508 (fun i => map (algebraMap K aux_sym_335) (σ i)) ↔
      Set.range P.left ⊆ X := by
    intro P
    have hQ := (h_step_47537 ((ψ' aux_sym_335).symm (.ofMul P)) _).1
      ⟨(eL ((ψ' aux_sym_335).symm (.ofMul P))).1.rep_nonzero, (eL ((ψ' aux_sym_335).symm (.ofMul P))).1.mk_rep⟩
    have key := hσ _ _ hQ
    rw [AddEquiv.apply_symm_apply, toMul_ofMul] at key
    rw [key]
    simp only [f, AddEquiv.trans_apply, AuxNs3590.AuxStruct13.aux_sym_7508, aeval_map_algebraMap]
  haveI : IsAlgClosure K aux_sym_335 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  obtain ⟨s, hs⟩ := aux_sym_2765 K r' (Fin n') (Fin n'') ρ' h_step_39170 ω H span closed aux_sym_2694 aux_sym_335
    (fun i => map (algebraMap K aux_sym_335) (σ i)) (fun i => (h_step_47735 i).imp fun _ h => h.map _)
    (Γ.toAddSubgroup.map f.toAddMonoidHom) (Γ₀.toAddSubgroup.map f.toAddMonoidHom) (of_subgroup_lem_12 f h_step_34017)
    (ne_zero_of_subgroup_lem_2 f aux_sym_2075)
  classical
  refine ⟨s.image fun a => ((f.symm a.1).toMul, aux_decl_258 f a.2), fun P => ?_⟩
  have mem : f (.ofMul P) ∈ Γ.toAddSubgroup.map f.toAddMonoidHom ↔ P ∈ Γ := by
    rw [AddSubgroup.mem_map_equiv, AddEquiv.symm_apply_apply]
    rfl
  rw [← mem, ← on, hs]
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨_, Finset.mem_image_of_mem _ ha, (aux_iff_lem_1793 f a P).2 h⟩
  · rintro ⟨_, hb, h⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    exact ⟨a, ha, (aux_iff_lem_1793 f a P).1 h⟩

theorem aux_lem_30985 : auxDef_4758 := by
  intro aux_sym_2765 K _ G X hX
  letI : IsCommMonObj G.X := G.comm
  obtain ⟨s, hs⟩ := aux_sym_2765 K G X hX (CommGroup.torsion G.AuxStruct13) ⊥
    ⟨∅, by rw [Finset.coe_empty, Subgroup.closure_empty]⟩ fun Q (hQ : IsOfFinOrder Q) =>
      ⟨orderOf Q, hQ.orderOf_pos.ne', by rw [pow_orderOf_eq_one]; exact Subgroup.one_mem _⟩
  exact ⟨s, hs⟩

end AuxNs1624
end AuxNs4536
