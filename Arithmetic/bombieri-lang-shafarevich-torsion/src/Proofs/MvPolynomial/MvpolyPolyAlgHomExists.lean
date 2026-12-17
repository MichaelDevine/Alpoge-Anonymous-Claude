module
public import Proofs.Valuation.ValuationMvpolyAlgHom
public import Proofs.Valuation.ValuationPolyFinset

@[expose] public section
namespace aux_sym_5167.AuxNs416

private theorem aux_exists_lem_281 {k K ι : Type} [Field k] [Field K] [Algebra k K] {b : ι → K}
    {f : K} (hf : IsIntegral (Algebra.adjoin k (Set.range b)) f) : ∃ e, algHomDef_203 k b e f := by
  classical
  obtain ⟨p, aux_sym_6094, hp⟩ := hf
  have hc : ∀ j, ∃ e, algHomDef_203 k b e ((p.map (algebraMap (Algebra.adjoin k (Set.range b)) K)).coeff j) :=
    fun j => by
      rw [Polynomial.coeff_map]
      exact AuxNs681.aux_exists_lem_529 (p.coeff j).2
  choose e he using hc
  refine ⟨(Finset.range (p.natDegree + 1)).sup e,
    AuxNs681.of_poly_coeff_lem_6 (aux_sym_6094.map (algebraMap _ K)) ?_ fun j => ?_⟩
  · rw [Polynomial.eval_map]
    exact hp
  · by_cases hj : j ≤ p.natDegree
    · exact AuxNs681.aux_lem_12171
        (Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le hj))) (he j)
    · rw [Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.1 hj), map_zero]
      intro O _ B _ _
      simp

theorem aux_lem_22910 : AuxNs681 := by
  intro k K ι _ _ _ _ n τ b hτ
  classical
  have := Fintype.ofFinite ι
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range τ)) K := hτ.isAlgebraic
  obtain ⟨y, hy0, hy⟩ :=
    Algebra.IsAlgebraic.exists_integral_multiples (Algebra.adjoin k (Set.range τ)) (Finset.univ.image b)
  have hint : ∀ i, ∃ e, algHomDef_203 k τ e ((y : K) * b i) := fun i => by
    have h := hy (b i) (Finset.mem_image_of_mem b (Finset.mem_univ i))
    rw [Algebra.smul_def] at h
    exact aux_exists_lem_281 h
  choose e he using hint
  have hmem : (y : K) ∈ (MvPolynomial.aeval (R := k) τ).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval k τ]
    exact y.2
  obtain ⟨q, hq⟩ := hmem
  replace hq : MvPolynomial.aeval τ q = (y : K) := hq
  refine ⟨q, Finset.univ.sup e, ?_, fun i => ?_⟩
  · rintro rfl
    apply hy0
    ext
    simp [← hq]
  · rw [hq]
    exact AuxNs681.aux_lem_12171 (Finset.le_sup (Finset.mem_univ i)) (he i)

end aux_sym_5167.AuxNs416
