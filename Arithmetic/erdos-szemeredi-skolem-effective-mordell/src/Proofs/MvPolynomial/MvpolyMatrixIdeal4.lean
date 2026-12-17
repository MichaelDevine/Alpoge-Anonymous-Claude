module
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule39

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs3439

open MvPolynomial Matrix aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs2876
open scoped Nat

private theorem of_mvpoly_lem_408 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    {g : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) : aux_sym_388 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun _ _ _ _ h ↦ Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using hP.2

private theorem aux_sym_5394 {c ι B : Type} [CommRing B] (w : ι → B)
    (P : MvPolynomial (c ⊕ ι) ℤ) :
    aeval (Sum.elim X (C ∘ w)) (aux_sym_1546 B P) = aux_sym_9076 c w P := by
  rw [aeval_def, eval₂_map, aux_sym_9076, coe_eval₂Hom]
  congr 1

private theorem eq_zero_of_mvpoly_aeval_lem_6 {c ι B : Type} [CommRing B] (w : ι → B)
    (aux_sym_5181 : mvpolyRingHomAlgHomDef_16) {F : MvPolynomial ι ℤ} (hF : aeval w F = 0) :
    aux_sym_9076 c w (rename Sum.inr F) = 0 := by
  rw [← RingHom.mem_ker, aux_sym_5181 c ι B w]
  exact Ideal.mem_map_of_mem _ hF

private theorem aux_sym_7031 {c ι κ B : Type} [CommRing B] {n : ℕ} {w : ι → B}
    {h : κ → MvPolynomial ι ℤ} (hn : IsUnit (n : B))
    (hrel : ∀ F : MvPolynomial ι ℤ, aeval w F = 0 → ∃ e : ℕ, n ^ e • F ∈ Ideal.span (Set.range h))
    {F : MvPolynomial ι ℤ} (hF : aeval w F = 0) :
    aux_sym_1546 B (rename (Sum.inr (α := c)) F) ∈ mvpolyIdealDef_4 B fun j ↦ rename Sum.inr (h j) := by
  obtain ⟨e, he⟩ := hrel F hF
  have hmem := Ideal.mem_map_of_mem (aux_sym_1546 B)
    (Ideal.mem_map_of_mem (rename (Sum.inr (α := c))) he)
  rw [Ideal.map_span, Ideal.map_span, ← Set.range_comp, ← Set.range_comp, map_nsmul, map_nsmul,
    nsmul_eq_mul] at hmem
  have hu : IsUnit ((n : MvPolynomial (c ⊕ ι) B) ^ e) := by
    simpa only [map_natCast] using (hn.map (C : B →+* MvPolynomial (c ⊕ ι) B)).pow e
  rw [Nat.cast_pow] at hmem
  exact (Ideal.unit_mul_mem_iff_mem _ hu).1 hmem

theorem aux_lem_19516 : auxDef_13058 := by
  intro h_step_45022 aux_sym_5181 G hG c ι κ B _ _ _ _ N n g a b w h A hgen hN hn hunit hκ hh hrel hA
  obtain ⟨m, A', hA', h_step_10589, hlift⟩ := hG g (c ⊕ ι) (Fin a) (Fin b) κ A
    (fun j ↦ rename Sum.inr (h j)) hA hκ fun j ↦
      of_mvpoly_lem_408 Sum.inr_injective (hh j).2
  refine ⟨m, A', hA', fun v ↦ ⟨fun aux_sym_6589 ↦ ?_, ?_⟩⟩
  · choose k P hP using fun l ↦ h_step_45022 c ι B N w hgen (v l)
    set K := ∑ l, k l
    set x : Fin b → MvPolynomial (c ⊕ ι) ℤ := fun l ↦ (N : MvPolynomial (c ⊕ ι) ℤ) ^ (K - k l) * P l
    have hx : aux_sym_9076 c w ∘ x = (N : MvPolynomial c B) ^ K • v := by
      ext1 l
      simp only [x, Function.comp_apply, map_mul, map_pow, map_natCast, ← hP, ← mul_assoc,
        ← pow_add, Pi.smul_apply, smul_eq_mul]
      rw [Nat.sub_add_cancel (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l))]
    have hAx : ∀ i, aux_sym_1546 B ((A *ᵥ x) i) ∈ mvpolyIdealDef_4 B fun j ↦ rename Sum.inr (h j) := by
      intro i
      have hi : (A *ᵥ x) i ∈ RingHom.ker (aux_sym_9076 c w) := by
        rw [RingHom.mem_ker, RingHom.map_mulVec, hx, mulVec_smul, aux_sym_6589, smul_zero, Pi.zero_apply]
      rw [aux_sym_5181 c ι B w] at hi
      have hle : (RingHom.ker (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] B)).map
          (rename Sum.inr : MvPolynomial ι ℤ →ₐ[ℤ] MvPolynomial (c ⊕ ι) ℤ) ≤
          (mvpolyIdealDef_4 B fun j ↦ rename Sum.inr (h j)).comap (aux_sym_1546 B) :=
        Ideal.map_le_iff_le_comap.2 fun F hF ↦ aux_sym_7031 hn hrel hF
      exact hle hi
    obtain ⟨z, hz⟩ := hlift B hunit (aux_sym_1546 B ∘ x) fun i ↦ by
      rw [← RingHom.map_mulVec]
      exact hAx i
    set ψ : MvPolynomial (c ⊕ ι) B →+* MvPolynomial c B :=
      (aeval (Sum.elim X (C ∘ w)) : MvPolynomial (c ⊕ ι) B →ₐ[B] MvPolynomial c B).toRingHom
    have hψ : A'.map (aux_sym_9076 c w) *ᵥ (ψ ∘ z) = (N : MvPolynomial c B) ^ K • v := by
      ext1 l
      have aux_sym_5060 : (A'.map (aux_sym_1546 B)).map ψ = A'.map (aux_sym_9076 c w) := by
        rw [Matrix.map_map]
        exact congrArg A'.map (funext fun P ↦ aux_sym_5394 w P)
      rw [← aux_sym_5060, ← RingHom.map_mulVec, hz, ← hx]
      exact aux_sym_5394 w (x l)
    obtain ⟨u, hu⟩ := ((hN.map (C : B →+* MvPolynomial c B)).pow K)
    refine ⟨(↑u⁻¹ : MvPolynomial c B) • (ψ ∘ z), ?_⟩
    rw [mulVec_smul, hψ, smul_smul, ← map_natCast (C : B →+* MvPolynomial c B) N, ← hu,
      Units.inv_mul, one_smul]
  · rintro ⟨z, rfl⟩
    have aux_sym_6647 : (A * A').map (aux_sym_9076 c w) = 0 := by
      have hle : Ideal.span (Set.range fun j ↦ rename Sum.inr (h j)) ≤
          RingHom.ker (aux_sym_9076 c w) := by
        refine Ideal.span_le.2 ?_
        rintro _ ⟨l, rfl⟩
        exact eq_zero_of_mvpoly_aeval_lem_6 w aux_sym_5181 (hh l).1
      exact Matrix.ext fun i j ↦ RingHom.mem_ker.1 (hle (h_step_10589 i j))
    rw [mulVec_mulVec, ← Matrix.map_mul, aux_sym_6647, zero_mulVec]

end aux_sym_5167.aux_sym_6953.AuxNs3439
