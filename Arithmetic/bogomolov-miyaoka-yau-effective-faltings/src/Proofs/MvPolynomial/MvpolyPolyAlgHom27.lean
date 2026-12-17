import Proofs.MvPolynomial.MvpolyIdealLocalizationEq4
noncomputable section
namespace aux_sym_5167.aux_sym_7037
open MvPolynomial V.aux_sym_956 AuxNs5782 Encodable MvpolyIdealNs14
open scoped Classical

theorem aux_sym_732 : auxDef_9753 := by
  intro T aux_sym_2321 aux_sym_4588 aux_sym_5538 PB aux_sym_8415 aux_sym_5919 E r m x hP hL
  rcases PB r m x hL with hpos | h_step_21078
  · obtain ⟨n, N, h⟩ := hpos
    exact ⟨n, N, Or.inl h⟩
  simp only [auxDef_1818, not_forall, not_le] at h_step_21078
  obtain ⟨L, Ω, iL, h_step_34747, iA, τ, hB, x', hS, hlt⟩ := h_step_21078
  have := hB.char
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  have h_step_15048 : ∀ j, aux_sym_23 r x j = 0 ↔ x' j = 0 := fun j => by simpa using hS (X j)
  have hL' : aux_sym_4546 r x' := by
    obtain ⟨⟨i, hi, h1⟩, ⟨j, hj, h2⟩⟩ := hL
    refine ⟨⟨i, hi, fun h => h1 ?_⟩, ⟨j, hj, fun h => h2 ?_⟩⟩
    · have := (h_step_15048 (2 * i)).2 h
      simpa [aux_sym_23, show 2 * i < 2 * r by omega] using this
    · have := (h_step_15048 (2 * j + 1)).2 h
      simpa [aux_sym_23, show 2 * j + 1 < 2 * r by omega] using this
  obtain ⟨n, N, γ, f, hf, hneg⟩ := aux_sym_8415 L Ω τ hB r x' hL' hlt
  obtain ⟨w', hw'⟩ := aux_sym_2321.embed (ℕ ⊕ ℕ ⊕ Bool) Ω
    (Sum.elim x' (Sum.elim (fun i => algebraMap L Ω (γ i)) fun b => cond b τ f))
  obtain ⟨K0, _, φ, ψ, g, hφ, hψ⟩ := ring_hom_eq_lem_19 _ w' hw'
  have ha : φ ∘ (fun i => g (.inl i)) = x' := funext fun i => congrFun hφ (.inl i)
  have hg : φ ∘ (fun i => g (.inr (.inl i))) = fun i => algebraMap L Ω (γ i) :=
    funext fun i => congrFun hφ (.inr (.inl i))
  have ht : φ (g (.inr (.inr true))) = τ := congrFun hφ (.inr (.inr true))
  have aux_sym_706 : φ (g (.inr (.inr false))) = f := congrFun hφ (.inr (.inr false))
  have hB0 : auxDef_10885 r n N (fun i => g (.inl i)) (fun i => g (.inr (.inl i))) (g (.inr (.inr true)))
      (g (.inr (.inr false))) := by
    rw [← iff_of_ring_hom_lem_30 aux_sym_5538 φ, ha, hg, ht, aux_sym_706]
    exact hneg
  have h_step_26314 : auxDef_55 r (ψ ∘ fun i => g (.inl i)) n N (ψ ∘ fun i => g (.inr (.inl i))) (ψ (g (.inr (.inr true)))) := by
    refine ⟨ψ (g (.inr (.inr false))), fun h => hf ?_, (iff_of_ring_hom_lem_30 aux_sym_5538 ψ _ _ _ _ _ _ _).2 hB0⟩
    rw [← aux_sym_706, (map_eq_zero ψ).1 h, map_zero]
  have hz : ∀ j, (ψ ∘ fun i => g (.inl i)) j = 0 ↔ x' j = 0 := fun j => by
    rw [← ha]
    simp only [Function.comp_apply, map_eq_zero]
  have hS'' : aux_sym_7859 (aux_sym_23 r x) (ψ ∘ fun i => g (.inl i)) := fun q => by
    rw [hS q, ← ha, aeval_lem_43, aeval_lem_43, map_eq_zero φ, map_eq_zero ψ]
  obtain ⟨aux_sym_6966, -, h_step_11403⟩ := aux_sym_5919.proj
  have hP'' : Proj E r (ψ ∘ fun i => g (.inl i)) := by
    have h1 : auxDef_258 (aux_sym_6966 (E, r)) (aux_sym_23 r x) := (h_step_11403 (E, r) _).1 ((iff_of_complex_list_lem_5 E r x).2 hP)
    exact (h_step_11403 (E, r) _).2 (aux_sym_2321.shadow _ _ _ hS'' h1)
  have h_step_21556 : aux_sym_4546 r (ψ ∘ fun i => g (.inl i)) := by
    obtain ⟨⟨i, hi, h1⟩, ⟨j, hj, h2⟩⟩ := hL'
    exact ⟨⟨i, hi, fun h => h1 ((hz _).1 h)⟩, ⟨j, hj, fun h => h2 ((hz _).1 h)⟩⟩
  obtain ⟨EN, -, h_step_29946⟩ := aux_sym_5919.neg
  obtain ⟨W, -, hW⟩ := aux_sym_4588
  obtain ⟨p, hpW, ⟨t0, aux_sym_9449⟩, h_step_49023⟩ := hW (EN (E, r, n, N)) (ψ ∘ fun i => g (.inr (.inl i)))
  have aux_sym_7472 : auxDef_258 (EN (E, r, n, N)) (aux_decl_83 (ψ (g (.inr (.inr true)))) (ψ ∘ fun i => g (.inr (.inl i)))) :=
    (h_step_29946 (E, r, n, N) _).1 ⟨_, hP'', h_step_21556, h_step_26314⟩
  have aux_sym_8036 : p.val (aux_decl_83 (ψ (g (.inr (.inr true)))) (ψ ∘ fun i => g (.inr (.inl i)))) ≠ 0 := by
    intro h0
    have e1 : p.val (aux_decl_83 (g (.inr (.inr true))) fun i => g (.inr (.inl i))) = 0 := by
      apply (map_eq_zero ψ).1
      rw [aux_eq_lem_13763, aux_eq_lem_8798]
      exact h0
    have e2 : (Polynomial.aeval τ).toRingHom (p.val (aux_decl_83 Polynomial.X fun i => Polynomial.C (γ i))) = 0 := by
      have e : (Polynomial.aeval τ).toRingHom (p.val (aux_decl_83 Polynomial.X fun i => Polynomial.C (γ i))) =
          φ (p.val (aux_decl_83 (g (.inr (.inr true))) fun i => g (.inr (.inl i)))) := by
        rw [aux_eq_lem_13763, aux_eq_lem_13763, aux_eq_lem_8798, aux_eq_lem_8798, ht, hg]
        congr 2
        · simp
        · funext i
          simp
      rw [e, e1, map_zero]
    have aux_sym_7858 : p.val (aux_decl_83 Polynomial.X fun i => Polynomial.C (γ i)) = 0 := by
      by_contra hP0
      exact hB.trans ⟨_, hP0, e2⟩
    have aux_sym_755 : p.val (aux_decl_83 Polynomial.X fun i => Polynomial.C (g (.inr (.inl i)))) = 0 := by
      have e : Polynomial.mapRingHom φ (p.val (aux_decl_83 Polynomial.X fun i => Polynomial.C (g (.inr (.inl i))))) =
          Polynomial.mapRingHom (algebraMap L Ω) (p.val (aux_decl_83 Polynomial.X fun i => Polynomial.C (γ i))) := by
        rw [aux_eq_lem_13763, aux_eq_lem_13763, aux_eq_lem_8798, aux_eq_lem_8798]
        congr 2
        · simp
        · funext i
          simp only [Function.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C]
          exact congrArg Polynomial.C (congrFun hg i)
      rw [aux_sym_7858, map_zero, Polynomial.coe_mapRingHom, Polynomial.map_eq_zero_iff φ.injective] at e
      exact e
    apply aux_sym_9449
    have aux_sym_6595 : ((Polynomial.evalRingHom t0).comp (Polynomial.mapRingHom ψ))
        (p.val (aux_decl_83 Polynomial.X fun i => Polynomial.C (g (.inr (.inl i))))) =
          p.val (aux_decl_83 t0 (ψ ∘ fun i => g (.inr (.inl i)))) := by
      rw [aux_eq_lem_13763, aux_eq_lem_8798]
      congr 2
      · simp
      · funext i
        simp
    rw [← aux_sym_6595, aux_sym_755, map_zero]
  rcases h_step_49023 with hA | hB'
  · exact absurd (hA _ aux_sym_7472) aux_sym_8036
  refine ⟨n, max N (W (encode (EN (E, r, n, N)))), Or.inr ⟨ψ ∘ fun i => g (.inr (.inl i)), p,
    le_max_of_le_right hpW, ⟨t0, aux_sym_9449⟩, fun s hs => ?_⟩⟩
  have h_step_45126 : auxDef_258 (EN (E, r, n, N)) (aux_decl_83 s (ψ ∘ fun i => g (.inr (.inl i)))) := by
    by_contra hc
    exact hs (hB' s hc)
  obtain ⟨aux_sym_9616, h1, h2, h3⟩ := (h_step_29946 (E, r, n, N) _).2 h_step_45126
  exact ⟨aux_sym_9616, h1, h2, aux_lem_20591 aux_sym_5538 (le_max_left _ _) h3⟩

end aux_sym_5167.aux_sym_7037
