module
public import Proofs.MatrixLinear.ExplicitInequalitiesSpecialise

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.ExplicitInequalities

open MvPolynomial Matrix Arithmetic2.V.EffectiveForm Arithmetic2.ArtinGaloisNs1256
open scoped Nat

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_1018 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) : Bounded2 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun _ _ _ _ h ↦ Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using hP.2

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_652 {c ι B : Type} [CommRing B] (w : ι → B)
    (P : MvPolynomial (c ⊕ ι) ℤ) :
    aeval (Sum.elim X (C ∘ w)) (mvpolyPolyIdealDef_42 B P) = specialise c w P := by
  rw [aeval_def, eval₂_map, specialise, coe_eval₂Hom]
  congr 1

private theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_136 {c ι B : Type} [CommRing B] (w : ι → B)
    (det_exists_lem_30 : IsMvpolyPolyEqPred102) {F : MvPolynomial ι ℤ} (hF : aeval w F = 0) :
    specialise c w (rename Sum.inr F) = 0 := by
  rw [← RingHom.mem_ker, det_exists_lem_30 c ι B w]
  exact Ideal.mem_map_of_mem _ hF

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_722 {c ι κ B : Type} [CommRing B] {n : ℕ} {w : ι → B}
    {h : κ → MvPolynomial ι ℤ} (hn : IsUnit (n : B))
    (hrel : ∀ F : MvPolynomial ι ℤ, aeval w F = 0 → ∃ e : ℕ, n ^ e • F ∈ Ideal.span (Set.range h))
    {F : MvPolynomial ι ℤ} (hF : aeval w F = 0) :
    mvpolyPolyIdealDef_42 B (rename (Sum.inr (α := c)) F) ∈ mvpolyPolyIdealDef_16 B fun j ↦ rename Sum.inr (h j) := by
  obtain ⟨e, he⟩ := hrel F hF
  have hmem := Ideal.mem_map_of_mem (mvpolyPolyIdealDef_42 B)
    (Ideal.mem_map_of_mem (rename (Sum.inr (α := c))) he)
  rw [Ideal.map_span, Ideal.map_span, ← Set.range_comp, ← Set.range_comp, map_nsmul, map_nsmul,
    nsmul_eq_mul] at hmem
  have hu : IsUnit ((n : MvPolynomial (c ⊕ ι) B) ^ e) := by
    simpa only [map_natCast] using (hn.map (C : B →+* MvPolynomial (c ⊕ ι) B)).pow e
  rw [Nat.cast_pow] at hmem
  exact (Ideal.unit_mul_mem_iff_mem _ hu).1 hmem

theorem polynomial_rings_eq_lem_4308 : IsMatrixLinearEqPred1846 := by
  intro h_step_hyp_50840 det_exists_lem_30 G hG c ι κ B _ _ _ _ N n g a b w h A hgen hN hn hunit hκ hh hrel hA
  obtain ⟨m, A', hA', h_le_hyp_2876, hlift⟩ := hG g (c ⊕ ι) (Fin a) (Fin b) κ A
    (fun j ↦ rename Sum.inr (h j)) hA hκ fun j ↦
      polynomial_rings_prop_of_mvpoly_poly_lem_1018 Sum.inr_injective (hh j).2
  refine ⟨m, A', hA', fun v ↦ ⟨fun core_arithmetic_eq_lem_15176 ↦ ?_, ?_⟩⟩
  · choose k P hP using fun l ↦ h_step_hyp_50840 c ι B N w hgen (v l)
    set K := ∑ l, k l
    set x : Fin b → MvPolynomial (c ⊕ ι) ℤ := fun l ↦ (N : MvPolynomial (c ⊕ ι) ℤ) ^ (K - k l) * P l
    have hx : specialise c w ∘ x = (N : MvPolynomial c B) ^ K • v := by
      ext1 l
      simp only [x, Function.comp_apply, map_mul, map_pow, map_natCast, ← hP, ← mul_assoc,
        ← pow_add, Pi.smul_apply, smul_eq_mul]
      rw [Nat.sub_add_cancel (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l))]
    have hAx : ∀ i, mvpolyPolyIdealDef_42 B ((A *ᵥ x) i) ∈ mvpolyPolyIdealDef_16 B fun j ↦ rename Sum.inr (h j) := by
      intro i
      have hi : (A *ᵥ x) i ∈ RingHom.ker (specialise c w) := by
        rw [RingHom.mem_ker, RingHom.map_mulVec, hx, mulVec_smul, core_arithmetic_eq_lem_15176, smul_zero, Pi.zero_apply]
      rw [det_exists_lem_30 c ι B w] at hi
      have hle : (RingHom.ker (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] B)).map
          (rename Sum.inr : MvPolynomial ι ℤ →ₐ[ℤ] MvPolynomial (c ⊕ ι) ℤ) ≤
          (mvpolyPolyIdealDef_16 B fun j ↦ rename Sum.inr (h j)).comap (mvpolyPolyIdealDef_42 B) :=
        Ideal.map_le_iff_le_comap.2 fun F hF ↦ polynomial_rings_prop_of_mvpoly_poly_lem_722 hn hrel hF
      exact hle hi
    obtain ⟨z, hz⟩ := hlift B hunit (mvpolyPolyIdealDef_42 B ∘ x) fun i ↦ by
      rw [← RingHom.map_mulVec]
      exact hAx i
    set ψ : MvPolynomial (c ⊕ ι) B →+* MvPolynomial c B :=
      (aeval (Sum.elim X (C ∘ w)) : MvPolynomial (c ⊕ ι) B →ₐ[B] MvPolynomial c B).toRingHom
    have hψ : A'.map (specialise c w) *ᵥ (ψ ∘ z) = (N : MvPolynomial c B) ^ K • v := by
      ext1 l
      have mvpoly_poly_coeff_eq_lem_106 : (A'.map (mvpolyPolyIdealDef_42 B)).map ψ = A'.map (specialise c w) := by
        rw [Matrix.map_map]
        exact congrArg A'.map (funext fun P ↦ polynomial_rings_eq_of_mvpoly_poly_lem_652 w P)
      rw [← mvpoly_poly_coeff_eq_lem_106, ← RingHom.map_mulVec, hz, ← hx]
      exact polynomial_rings_eq_of_mvpoly_poly_lem_652 w (x l)
    obtain ⟨u, hu⟩ := ((hN.map (C : B →+* MvPolynomial c B)).pow K)
    refine ⟨(↑u⁻¹ : MvPolynomial c B) • (ψ ∘ z), ?_⟩
    rw [mulVec_smul, hψ, smul_smul, ← map_natCast (C : B →+* MvPolynomial c B) N, ← hu,
      Units.inv_mul, one_smul]
  · rintro ⟨z, rfl⟩
    have witt_subspace_eq_zero_lem_174 : (A * A').map (specialise c w) = 0 := by
      have hle : Ideal.span (Set.range fun j ↦ rename Sum.inr (h j)) ≤
          RingHom.ker (specialise c w) := by
        refine Ideal.span_le.2 ?_
        rintro _ ⟨l, rfl⟩
        exact polynomial_rings_eq_zero_of_mvpoly_poly_lem_136 w det_exists_lem_30 (hh l).1
      exact Matrix.ext fun i j ↦ RingHom.mem_ker.1 (hle (h_le_hyp_2876 i j))
    rw [mulVec_mulVec, ← Matrix.map_mul, witt_subspace_eq_zero_lem_174, zero_mulVec]

end Arithmetic2.AbelianHeights.ExplicitInequalities
