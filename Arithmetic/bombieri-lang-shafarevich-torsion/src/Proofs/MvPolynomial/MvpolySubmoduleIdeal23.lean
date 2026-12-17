import Proofs.MvPolynomial.MvpolyMatrixDet128
set_option autoImplicit false

open MvPolynomial aux_sym_7646 aux_sym_4033

theorem aux_sym_7646.aux_lem_21009 : aux_sym_7646.idealRingHomEvalDef_2 → aux_sym_7646.mvpolyRingHomEvalDef_6 → aux_sym_7646.AuxNs48 → aux_sym_7646.submoduleIdealDef_2 := by
  intro hSB h_step_16681 h_step_23409 N n d a b K J _ _ _ I G hM h_step_48183 hG
  obtain ⟨h1, h2, -, -, h5, aux_sym_10106, -⟩ := hSB N K (aux_sym_7646.gen G)
  obtain ⟨aux_sym_2202, -, -, -⟩ := h_step_16681 N K J G
  have hgen : aux_sym_7646.gen G = Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d} := by
    show Ideal.span (Set.range G) = _
    refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 fun g hg => ?_)
    · rintro _ ⟨j, rfl⟩
      exact Ideal.subset_span ((hG (G j)).1 (Submodule.subset_span ⟨j, rfl⟩))
    · exact (Submodule.span_le (p := (Ideal.span (Set.range G)).restrictScalars K)).2
        (fun x hx => Ideal.subset_span hx) ((hG g).2 hg)
  have h_step_32556 : aux_sym_7646.aux_decl_279 (aux_sym_7646.gen G) = I := by
    ext f
    rw [hM.cut f, ← hgen]
    exact Iff.rfl
  obtain ⟨P, hPp, h_step_8685, h_step_29688⟩ := hM.integral K (RingHom.id K)
  have h_step_21528 : I.map (MvPolynomial.map (RingHom.id K)) = I := by
    rw [show (MvPolynomial.map (RingHom.id K) : aux_sym_7646.aux_sym_123 N K →+* aux_sym_7646.aux_sym_123 N K) = RingHom.id _ from
      RingHom.ext MvPolynomial.map_id, Ideal.map_id]
  have h_step_41573 : aux_sym_7646.aux_decl_279 I = I := by rw [← h_step_32556]; exact h2
  have hIP : ∀ f ∈ I, f ∈ P := fun f hf => (h_step_8685 f).2 (by rw [h_step_21528]; exact fun _ => ⟨0, by simpa using hf⟩)
  have h_step_50880 : ∀ f ∈ P, f ∈ I := fun f hf => by
    have h := (h_step_8685 f).1 hf
    rw [h_step_21528] at h
    rw [← h_step_41573]
    exact h
  have h_step_52942 : ∀ l, (X l : aux_sym_7646.aux_sym_123 N K) ∉ P := fun l h =>
    MvPolynomial.X_ne_zero l (h_step_29688 _ h (MvPolynomial.isHomogeneous_X (R := K) l))
  obtain ⟨e, γ, hc⟩ := hM.canonical
  have aux_sym_4071 : aux_sym_7646.AuxNs3658 n a b e (aux_sym_7646.gen G) γ := (aux_sym_10106 n a b e γ).1 (by rw [h_step_32556]; exact hc)
  have hfr : ∀ (k : Type) [Field k] (φ : K →+* k) (x : Fin N → k), aux_sym_7646.aux_sym_7508 (aux_sym_7646.gen G) φ x →
      ∃ w : Fin (n + 1) → Fin N → k, aux_sym_7646.AuxNs564 (aux_sym_7646.gen G) φ x w := by
    intro k _ φ x hx
    obtain ⟨w, -, hw, hs, -⟩ := aux_sym_4071.2 k φ x hx.1 hx.2
    exact ⟨w, hw, hs⟩
  have aux_sym_4595 : aux_sym_7646.ringHomEvalDef_3 (N - (n + 1)) G := by
    refine h_step_23409 N (N - (n + 1)) K J G (fun k _ φ x hx => ?_) (fun ι κ => ?_)
    · obtain ⟨w, hw⟩ := hfr k φ x hx
      exact (((aux_sym_2202 k φ x).2 hx).2 n w hw).2.1
    · intro l
      obtain ⟨f, hf⟩ := h5 (aux_sym_14 G ι κ) (fun k _ φ x hx => by
        obtain ⟨w, hw⟩ := hfr k φ x hx
        exact (((aux_sym_2202 k φ x).2 hx).2 n w hw).2.2 ι κ) l
      have hfI : (X l * aux_sym_14 G ι κ) ^ f ∈ I := by rw [← h_step_32556]; exact h1 hf
      have hm : aux_sym_14 G ι κ ∈ P :=
        (hPp.mem_or_mem (hPp.mem_of_pow_mem f (hIP _ hfI))).resolve_left (h_step_52942 l)
      have h_step_24723 : aux_sym_14 G ι κ ∈ aux_sym_7646.aux_decl_279 (aux_sym_7646.gen G) := by rw [h_step_32556]; exact h_step_50880 _ hm
      exact h_step_24723 l
  have aux_sym_2720 : aux_sym_7646.AuxNs4866 (aux_sym_7646.gen G) := by
    intro k _ _ φ l hl
    obtain ⟨Q, hQp, h_step_3818, h_step_19548⟩ := hM.integral k φ
    have h_step_23533 : ∀ p ∈ I.map (MvPolynomial.map φ), p ∈ Q := fun p hp =>
      (h_step_3818 p).2 fun _ => ⟨0, by simpa using hp⟩
    have h_step_3470 : (∑ i, C (l i) * X i : aux_sym_7646.aux_sym_123 N k) ∈ (I.map (MvPolynomial.map φ)).radical := by
      rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := k), MvPolynomial.mem_vanishingIdeal_iff]
      intro x hx
      by_cases h0 : x = 0
      · subst h0
        simp
      · have hon : aux_sym_7646.aux_sym_7508 (aux_sym_7646.gen G) φ x := ⟨h0, fun f hf => by
          have hfI : f ∈ I := by rw [← h_step_32556]; exact h1 hf
          have := MvPolynomial.mem_zeroLocus_iff.1 hx _ (Ideal.mem_map_of_mem (MvPolynomial.map φ) hfI)
          simpa [MvPolynomial.aeval_def, MvPolynomial.eval₂_map] using this⟩
        have := hl x hon
        simpa [MvPolynomial.aeval_def, map_sum] using this
    obtain ⟨m, hm⟩ := h_step_3470
    have h_step_14704 : (∑ i, C (l i) * X i : aux_sym_7646.aux_sym_123 N k) = 0 := h_step_19548 _ (hQp.mem_of_pow_mem m (h_step_23533 _ hm))
      (MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => (MvPolynomial.isHomogeneous_X (R := k) i).C_mul (l i))
    funext i
    have := congrArg (MvPolynomial.eval (Pi.single i (1 : k))) h_step_14704
    simpa [Pi.single_apply] using this
  refine ⟨?_, h_step_32556⟩
  unfold aux_sym_7646.submoduleDef_8 aux_sym_7646.auxDef_2101
  refine ⟨⟨fun j => ((hG (G j)).1 (Submodule.subset_span ⟨j, rfl⟩)).2, aux_sym_4595, e, γ, aux_sym_4071⟩, aux_sym_2720,
    by rw [h_step_32556]; exact h_step_48183, fun f hf hd => (hG f).2 ⟨by rw [← h_step_32556]; exact hf, hd⟩⟩
