module

public import Proofs.WittVector.WittMvpolyPolyDefs2

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs60

open aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

private def aux_decl_236 (𝒞 : Cone) (l : 𝒞.θ ⊕ 𝒞.η) : aux_sym_384 𝒞.depth :=
  ⟨(l, 0), by cases l <;> simp [Cone.depth]⟩

private def auxDef_6998 (𝒞 : Cone) (m : 𝒞.θ) : aux_sym_384 𝒞.depth :=
  ⟨(.inl m, 1), by simp [Cone.depth]⟩

private theorem aux_lem_9765 {σ τ R M : Type*} [CommSemiring R]
    [AddCommMonoid M] {w : σ → M} {w' : τ → M} {e : σ → τ} (he : ∀ i, w' (e i) = w i)
    {G : MvPolynomial σ R} {m : M} (hG : G.IsWeightedHomogeneous w m) :
    (rename e G).IsWeightedHomogeneous w' m := by
  rw [G.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun d hd => ?_
  rw [rename_monomial]
  refine isWeightedHomogeneous_monomial _ _ _ ?_
  rw [← hG (mem_support_iff.mp hd), Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul])]
  simp [he]

private theorem sum_le_of_mvpoly_finset_lem_7 {σ ι R : Type*} [CommSemiring R] {w : σ → ℕ}
    (s : Finset ι) (T : ι → MvPolynomial σ R) (n : ι → ℕ) {N : ℕ}
    (hT : ∀ i ∈ s, (T i).IsWeightedHomogeneous w (n i)) (hn : ∀ i ∈ s, n i ≤ N) :
    (∑ i ∈ s, T i).weightedTotalDegree w ≤ N := by
  classical
  refine Finset.sup_le fun d hd => ?_
  obtain ⟨i, hi, hd⟩ := Finset.mem_biUnion.mp (support_sum hd)
  rw [hT i hi (mem_support_iff.mp hd)]
  exact hn i hi

theorem aux_lem_20729 : auxDef_9403 := by
  intro hB 𝒞
  obtain ⟨c, hc⟩ := hB 𝒞
  refine ⟨c, fun p _ k _ J 𝒮 𝒜 ρ f w P hP => ?_⟩
  have aux_sym_4336 : ∀ I ∈ P.support, ∃ (d : ℕ) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k),
      d + p * I.degree = w ∧ G.IsWeightedHomogeneous 𝒞.aux_sym_257 d ∧ G.totalDegree ≤ d + c ∧
        ρ.mvpoly_alg_hom_fld G = P.coeff I := by
    intro I hI
    obtain ⟨d, hd, hmem⟩ := (hP I).resolve_left (mem_support_iff.mp hI)
    obtain ⟨G, hG, h_step_15831⟩ := ρ.aux_sym_3218 d _ hmem
    obtain ⟨G', hG', aux_sym_8921, hrel⟩ := hc k d G hG
    refine ⟨d, G', hd, hG', aux_sym_8921, ?_⟩
    have h : ρ.mvpoly_alg_hom_fld (G - G') = 0 := by 
      rw [← RingHom.mem_ker, ρ.ring_hom_fld]
      exact Ideal.mem_sup_left hrel
    rw [map_sub, sub_eq_zero] at h
    rw [← h_step_15831, h]
  choose! d G hd hG aux_sym_8921 aux_sym_1515 using aux_sym_4336
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have h_step_16576 : ∀ I : 𝒮.Coord →₀ ℕ,
      (∏ i, X (auxDef_6998 𝒞 (ρ.aux_sym_7810 f i)) ^ I i : AuxStruct4 k 𝒞.depth).totalDegree ≤ I.degree := by
    intro I
    refine (totalDegree_finsetProd _ _).trans (le_of_eq ?_)
    simp [totalDegree_X_pow, Finsupp.degree_eq_sum]
  have hX : ∀ m, (X (auxDef_6998 𝒞 m) : AuxStruct4 k 𝒞.depth).IsWeightedHomogeneous
      (fun v : aux_sym_384 𝒞.depth => 𝒞.aux_sym_257 v.1.1 * p ^ v.1.2) p := fun m => by
    simpa [auxDef_6998, Cone.aux_sym_257] using isWeightedHomogeneous_X k
      (fun v : aux_sym_384 𝒞.depth => 𝒞.aux_sym_257 v.1.1 * p ^ v.1.2) (auxDef_6998 𝒞 m)
  have hX₁ : ∀ m, (X (auxDef_6998 𝒞 m) : AuxStruct4 k 𝒞.depth).IsWeightedHomogeneous
      (fun v : aux_sym_384 𝒞.depth => v.1.2) 1 := fun m => isWeightedHomogeneous_X k _ (auxDef_6998 𝒞 m)
  refine ⟨∑ I ∈ P.support, rename (aux_decl_236 𝒞) (G I) *
    ∏ i, X (auxDef_6998 𝒞 (ρ.aux_sym_7810 f i)) ^ I i, ?_, ?_, ?_, ?_⟩
  · refine IsWeightedHomogeneous.sum _ _ _ fun I hI => ?_
    convert (aux_lem_9765
      (w' := fun v : aux_sym_384 𝒞.depth => 𝒞.aux_sym_257 v.1.1 * p ^ v.1.2) (e := aux_decl_236 𝒞)
      (fun l => by simp [aux_decl_236])
      (hG I hI)).mul
      (IsWeightedHomogeneous.prod _ (fun i => X (auxDef_6998 𝒞 (ρ.aux_sym_7810 f i)) ^ I i)
        (fun i => I i • p) fun i _ => (hX _).pow (I i)) using 1
    simp [← hd I hI, Finsupp.degree_eq_sum, Finset.mul_sum, mul_comm]
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun I hI => ?_)
    refine (totalDegree_mul _ _).trans ?_
    have h1 := (totalDegree_rename_le (aux_decl_236 𝒞) _).trans (aux_sym_8921 I hI)
    have h2 : d I + I.degree ≤ w := hd I hI ▸ Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hp) _
    have := h_step_16576 I
    omega
  · refine sum_le_of_mvpoly_finset_lem_7 _ _ (fun I => I.degree) (fun I hI => ?_)
      (fun I hI => le_totalDegree hI)
    convert (aux_lem_9765 (w := fun _ : 𝒞.θ ⊕ 𝒞.η => 0)
      (w' := fun v : aux_sym_384 𝒞.depth => v.1.2) (e := aux_decl_236 𝒞) (fun l => by simp [aux_decl_236])
      (G := G I) (m := 0) (fun d _ => by simp [Finsupp.weight_apply])).mul
      (IsWeightedHomogeneous.prod _ (fun i => X (auxDef_6998 𝒞 (ρ.aux_sym_7810 f i)) ^ I i)
        (fun i => I i • 1) fun i _ => (hX₁ _).pow (I i)) using 1
    simp [Finsupp.degree_eq_sum]
  · intro A _ _ y x hx
    have hcomp : (x.comp ρ.mvpoly_alg_hom_fld : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k →ₐ[k] A) =
        aeval fun l => (y l).coeff 0 := algHom_ext fun l => by simp [hx]
    rw [eval₂_eq', ev]
    simp only [map_sum, map_mul, map_prod, map_pow, aeval_X, aeval_rename]
    refine Finset.sum_congr rfl fun I hI => ?_
    rw [← aux_sym_1515 I hI]
    exact congrArg₂ _ (DFunLike.congr_fun hcomp (G I)).symm rfl

end aux_sym_5167.aux_sym_6953.AuxNs60
