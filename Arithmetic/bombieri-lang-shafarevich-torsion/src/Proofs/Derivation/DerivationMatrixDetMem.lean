module
public import Proofs.NumberField.NumberFieldValuationDerivation2

public section

noncomputable section

namespace aux_sym_5167.AuxNs416.AuxNs4109

open IsLocalRing Matrix

theorem sum_mem_of_derivation_ideal_lem_2 {R ι : Type} [CommRing R] [Fintype ι] (I : Ideal R) (d : Derivation ℤ R R)
    (a q : ι → R) (hq : ∀ k, q k ∈ I) : d (∑ k, a k * q k) - ∑ k, a k * d (q k) ∈ I := by
  have h : d (∑ k, a k * q k) - ∑ k, a k * d (q k) = ∑ k, q k * d (a k) := by
    simp only [map_sum, Derivation.leibniz, smul_eq_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h]
  exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_right _ _ (hq k)

theorem mem_of_matrix_det_lem_9 {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (I : Ideal R) (D : Matrix ι ι R)
    (hD : IsUnit D.det) (b : ι → R) (hb : ∀ j, (b ᵥ* D) j ∈ I) (k : ι) : b k ∈ I := by
  have h : b = (b ᵥ* D) ᵥ* D⁻¹ := by rw [vecMul_vecMul, mul_nonsing_inv D hD, vecMul_one]
  rw [h]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (hb j)

theorem det_ne_zero_of_matrix_lem_3 {K : Type} [Field K] {r n : ℕ} (M : Matrix (Fin r) (Fin n) K)
    (hM : LinearIndependent K M.row) : ∃ l : Fin r ↪ Fin n, (M.submatrix id l).det ≠ 0 := by
  have hrank : M.rank = r := by
    rw [rank_eq_finrank_span_row, finrank_span_eq_card hM, Fintype.card_fin]
  obtain ⟨κ, a, ha, h_step_26873, hli⟩ := exists_linearIndependent' K M.col
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = r := by
    rw [← finrank_span_eq_card hli, h_step_26873, ← rank_eq_finrank_span_cols, hrank]
  let e : Fin r ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨⟨a ∘ e, ha.comp e.injective⟩, ?_⟩
  have hcols : LinearIndependent K (M.submatrix id (a ∘ e)).col := hli.comp e e.injective
  exact ((isUnit_iff_isUnit_det _).1 (linearIndependent_cols_iff_isUnit.1 hcols)).ne_zero

end aux_sym_5167.AuxNs416.AuxNs4109

namespace aux_sym_5167.AuxNs416

open IsLocalRing Matrix AuxNs4109

theorem aux_lem_16950 : AuxNs4109 := by
  intro R _ _ n r δ p z hp aux_sym_6395 hz
  have aux_sym_6094 : ∀ k, p k ∈ maximalIdeal R := fun k => hp ▸ Ideal.subset_span (Set.mem_range_self k)
  have hza : ∀ i, ∃ a : Fin n → R, ∑ k, a k * p k = z i := fun i =>
    Ideal.mem_span_range_iff_exists_fun.1 (hp ▸ hz.1 i)
  choose a ha using hza
  let Z : Matrix (Fin r) (Fin n) (ResidueField R) := (Matrix.of fun i j => δ j (z i)).map (residue R)
  have hrows : LinearIndependent (ResidueField R) Z.row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    choose c hc using fun i => residue_surjective (g i)
    let b : Fin n → R := fun k => ∑ i, c i * a i k
    have hsum : ∑ i, c i * z i = ∑ k, b k * p k := by
      simp only [b, ← ha, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
    have aux_sym_10077 : ∀ j, ∑ i, c i * δ j (z i) ∈ maximalIdeal R := by
      intro j
      rw [← residue_eq_zero_iff]
      have := congrFun hg j
      simpa [Z, hc] using this
    have h_step_34884 : ∀ j, (b ᵥ* Matrix.of fun k j => δ j (p k)) j ∈ maximalIdeal R := by
      intro j
      have h1 := sum_mem_of_derivation_ideal_lem_2 _ (δ j) c z hz.1
      have h2 := sum_mem_of_derivation_ideal_lem_2 _ (δ j) b p aux_sym_6094
      have h3 : (b ᵥ* Matrix.of fun k j => δ j (p k)) j = ∑ i, c i * δ j (z i)
          + (δ j (∑ i, c i * z i) - ∑ i, c i * δ j (z i)) - (δ j (∑ k, b k * p k) - ∑ k, b k * δ j (p k)) := by
        rw [hsum]
        simp only [vecMul, dotProduct, of_apply]
        abel
      rw [h3]
      exact Ideal.sub_mem _ (Ideal.add_mem _ (aux_sym_10077 j) h1) h2
    have hb : ∀ k, b k ∈ maximalIdeal R := mem_of_matrix_det_lem_9 _ _ aux_sym_6395 b h_step_34884
    have aux_sym_3668 : ∑ i, c i * z i ∈ maximalIdeal R ^ 2 := by
      rw [hsum, pow_two]
      exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_mul (hb k) (aux_sym_6094 k)
    intro i
    rw [← hc i]
    exact (residue_eq_zero_iff _).2 (hz.2 c aux_sym_3668 i)
  obtain ⟨l, hl⟩ := det_ne_zero_of_matrix_lem_3 Z hrows
  refine ⟨l, ?_⟩
  rw [← residue_ne_zero_iff_isUnit, aux_sym_211, RingHom.map_det]
  convert hl using 2
  ext i m
  simp [Z]

end aux_sym_5167.AuxNs416
