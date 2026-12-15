import Proofs.MatrixLinear.ProjectiveVarietiesDefsCombinatoricsGraphNs8
set_option autoImplicit false

open MvPolynomial ProjectiveVarieties SmoothHypersurfaces

theorem ProjectiveVarieties.matrix_linear_eq_lem_8926 : ProjectiveVarieties.IsIdealIffPred12 → ProjectiveVarieties.IsDerivSumIffPred → ProjectiveVarieties.CoreArithmeticNs18 → ProjectiveVarieties.IsIdealSubmoduleIffPred := by
  intro hSB h_step_hyp_18880 h_step_hyp_26470 N n d a b K J _ _ _ I G hM h_step_hyp_54414 hG
  obtain ⟨h1, h2, -, -, h5, core_arithmetic_eq_lem_23628, -⟩ := hSB N K (ProjectiveVarieties.gen G)
  obtain ⟨matrix_linear_exists_lem_288, -, -, -⟩ := h_step_hyp_18880 N K J G
  have hgen : ProjectiveVarieties.gen G = Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d} := by
    show Ideal.span (Set.range G) = _
    refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 fun g hg => ?_)
    · rintro _ ⟨j, rfl⟩
      exact Ideal.subset_span ((hG (G j)).1 (Submodule.subset_span ⟨j, rfl⟩))
    · exact (Submodule.span_le (p := (Ideal.span (Set.range G)).restrictScalars K)).2
        (fun x hx => Ideal.subset_span hx) ((hG g).2 hg)
  have h_exists_hyp_278 : ProjectiveVarieties.IsAbsExistsPred10 (ProjectiveVarieties.gen G) = I := by
    ext f
    rw [hM.cut f, ← hgen]
    exact Iff.rfl
  obtain ⟨P, hPp, h_step_hyp_9870, h_step_hyp_33710⟩ := hM.integral K (RingHom.id K)
  have h_step_hyp_24296 : I.map (MvPolynomial.map (RingHom.id K)) = I := by
    rw [show (MvPolynomial.map (RingHom.id K) : ProjectiveVarieties.CombinatoricsGraphNs8 N K →+* ProjectiveVarieties.CombinatoricsGraphNs8 N K) = RingHom.id _ from
      RingHom.ext MvPolynomial.map_id, Ideal.map_id]
  have h_step_hyp_47052 : ProjectiveVarieties.IsAbsExistsPred10 I = I := by rw [← h_exists_hyp_278]; exact h2
  have hIP : ∀ f ∈ I, f ∈ P := fun f hf => (h_step_hyp_9870 f).2 (by rw [h_step_hyp_24296]; exact fun _ => ⟨0, by simpa using hf⟩)
  have h_mem_hyp_3946 : ∀ f ∈ P, f ∈ I := fun f hf => by
    have h := (h_step_hyp_9870 f).1 hf
    rw [h_step_hyp_24296] at h
    rw [← h_step_hyp_47052]
    exact h
  have h_le_hyp_14620 : ∀ l, (X l : ProjectiveVarieties.CombinatoricsGraphNs8 N K) ∉ P := fun l h =>
    MvPolynomial.X_ne_zero l (h_step_hyp_33710 _ h (MvPolynomial.isHomogeneous_X (R := K) l))
  obtain ⟨e, γ, hc⟩ := hM.canonical
  have polyCoeffSumDef_2 : ProjectiveVarieties.WittSubspaceNs614 n a b e (ProjectiveVarieties.gen G) γ := (core_arithmetic_eq_lem_23628 n a b e γ).1 (by rw [h_exists_hyp_278]; exact hc)
  have hfr : ∀ (k : Type) [Field k] (φ : K →+* k) (x : Fin N → k), ProjectiveVarieties.ArtinGaloisNs2186 (ProjectiveVarieties.gen G) φ x →
      ∃ w : Fin (n + 1) → Fin N → k, ProjectiveVarieties.IsFrame (ProjectiveVarieties.gen G) φ x w := by
    intro k _ φ x hx
    obtain ⟨w, -, hw, hs, -⟩ := polyCoeffSumDef_2.2 k φ x hx.1 hx.2
    exact ⟨w, hw, hs⟩
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ProjectiveVarieties.IdealStruct78 (N - (n + 1)) G := by
    refine h_step_hyp_26470 N (N - (n + 1)) K J G (fun k _ φ x hx => ?_) (fun ι κ => ?_)
    · obtain ⟨w, hw⟩ := hfr k φ x hx
      exact (((matrix_linear_exists_lem_288 k φ x).2 hx).2 n w hw).2.1
    · intro l
      obtain ⟨f, hf⟩ := h5 (mvpolyPolyMvpolyDef G ι κ) (fun k _ φ x hx => by
        obtain ⟨w, hw⟩ := hfr k φ x hx
        exact (((matrix_linear_exists_lem_288 k φ x).2 hx).2 n w hw).2.2 ι κ) l
      have hfI : (X l * mvpolyPolyMvpolyDef G ι κ) ^ f ∈ I := by rw [← h_exists_hyp_278]; exact h1 hf
      have hm : mvpolyPolyMvpolyDef G ι κ ∈ P :=
        (hPp.mem_or_mem (hPp.mem_of_pow_mem f (hIP _ hfI))).resolve_left (h_le_hyp_14620 l)
      have h_ne_zero_hyp_884 : mvpolyPolyMvpolyDef G ι κ ∈ ProjectiveVarieties.IsAbsExistsPred10 (ProjectiveVarieties.gen G) := by rw [h_exists_hyp_278]; exact h_mem_hyp_3946 _ hm
      exact h_ne_zero_hyp_884 l
  have mvpoly_poly_submodule_exists_lem_6 : ProjectiveVarieties.CoreArithmeticNs2844 (ProjectiveVarieties.gen G) := by
    intro k _ _ φ l hl
    obtain ⟨Q, hQp, h_step_hyp_4346, h_step_hyp_22098⟩ := hM.integral k φ
    have h_le_hyp_6572 : ∀ p ∈ I.map (MvPolynomial.map φ), p ∈ Q := fun p hp =>
      (h_step_hyp_4346 p).2 fun _ => ⟨0, by simpa using hp⟩
    have h_integral_hyp_2 : (∑ i, C (l i) * X i : ProjectiveVarieties.CombinatoricsGraphNs8 N k) ∈ (I.map (MvPolynomial.map φ)).radical := by
      rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := k), MvPolynomial.mem_vanishingIdeal_iff]
      intro x hx
      by_cases h0 : x = 0
      · subst h0
        simp
      · have hon : ProjectiveVarieties.ArtinGaloisNs2186 (ProjectiveVarieties.gen G) φ x := ⟨h0, fun f hf => by
          have hfI : f ∈ I := by rw [← h_exists_hyp_278]; exact h1 hf
          have := MvPolynomial.mem_zeroLocus_iff.1 hx _ (Ideal.mem_map_of_mem (MvPolynomial.map φ) hfI)
          simpa [MvPolynomial.aeval_def, MvPolynomial.eval₂_map] using this⟩
        have := hl x hon
        simpa [MvPolynomial.aeval_def, map_sum] using this
    obtain ⟨m, hm⟩ := h_integral_hyp_2
    have h_le_hyp_4022 : (∑ i, C (l i) * X i : ProjectiveVarieties.CombinatoricsGraphNs8 N k) = 0 := h_step_hyp_22098 _ (hQp.mem_of_pow_mem m (h_le_hyp_6572 _ hm))
      (MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => (MvPolynomial.isHomogeneous_X (R := k) i).C_mul (l i))
    funext i
    have := congrArg (MvPolynomial.eval (Pi.single i (1 : k))) h_le_hyp_4022
    simpa [Pi.single_apply] using this
  refine ⟨?_, h_exists_hyp_278⟩
  unfold ProjectiveVarieties.IsSubmoduleMemPred2 ProjectiveVarieties.IsMatrixLinearExistsPred82
  refine ⟨⟨fun j => ((hG (G j)).1 (Submodule.subset_span ⟨j, rfl⟩)).2, polynomial_rings_eq_of_mvpoly_poly_lem_560, e, γ, polyCoeffSumDef_2⟩, mvpoly_poly_submodule_exists_lem_6,
    by rw [h_exists_hyp_278]; exact h_step_hyp_54414, fun f hf hd => (hG f).2 ⟨by rw [← h_exists_hyp_278]; exact hf, hd⟩⟩
