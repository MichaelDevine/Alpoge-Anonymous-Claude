import Proofs.MvPolynomial.MvpolyPolyMatrix96
import Proofs.Matrix.MatrixDetTrace18

open aux_sym_4781.AuxNs5210
namespace AuxNs4304.AuxNs2639

open Finset Matrix

variable {R S : Type} [CommRing R] [CommRing S] {g M D t : ℕ} {ζ : R} {d : Fin g → Fin g →
    Fin (t + 1)}
  (μ : Fin D → auxDef_246 (Fin g) M)

theorem eq_of_ring_hom_lem_342 (φ : R →+* S) : φ (auxDef_1722 ζ d μ) = auxDef_1722 (φ ζ) d μ := by
  simp only [auxDef_1722, map_sum, map_pow]

theorem aux_eq_zero_lem_1749 {i j : Fin g} (h : d i j ≠ d j i) : auxDef_1722 ζ d μ = 0 := by
  refine sum_eq_zero fun v aux_sym_6589 => (h (Fin.ext ?_)).elim
  obtain ⟨-, -, aux_sym_6589⟩ := mem_filter.1 aux_sym_6589
  rw [← aux_sym_6589 i j, ← aux_sym_6589 j i]
  simp only [add_comm]

private noncomputable def aux_sym_203 (v : Fin g → ℤ) : Sym2 (Fin g) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sym2.lift ⟨fun i j => (v i + v j).natAbs ^ 2, fun i j => by
    simp only [add_comm]⟩)

private theorem aux_eq_lem_13687 (v : Fin g → ℤ) (i j : Fin g) :
    aux_sym_203 v s(i, j) = (v i + v j).natAbs ^ 2 := rfl

private theorem aux_iff_lem_1378 {m m' : Sym2 (Fin g) →₀ ℕ} :
    m = m' ↔ ∀ i j, m s(i, j) = m' s(i, j) :=
  ⟨fun h _ _ => h ▸ rfl, fun h => Finsupp.ext (Sym2.ind h)⟩

private def box (t : ℕ) (b : auxDef_246 (Fin g) M) : Finset (Fin g → ℤ) :=
  {v ∈ Fintype.piFinset fun _ : Fin g => Icc (-t : ℤ) t | ∀ i, (M : ℤ) ∣ v i - (b.1 i : ℕ)}

private theorem aux_mem_lem_2625 {x : ℤ} {t : ℕ} (h : (x + x).natAbs ^ 2 ≤ t) :
    x ∈ Icc (-t : ℤ) t := by
  have := (Nat.le_self_pow two_ne_zero _).trans h
  rw [mem_Icc]
  omega

private theorem coeff_sum_eq_lem_20 (η : R) (b : auxDef_246 (Fin g) M) {m : Sym2 (Fin g) →₀ ℕ}
    (hm : ∀ i, m s(i, i) ≤ t) :
    MvPowerSeries.coeff m (finsetSumDef_41 M η b) = MvPowerSeries.coeff m
      (∑ v ∈ box t b,
        MvPowerSeries.monomial (aux_sym_203 v) (η ^ ((∑ i, v i * (b.2 i : ℕ)) % M ^ 2).toNat)) := by
  classical
  simp only [map_sum, MvPowerSeries.coeff_monomial, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext v
  simp only [box, mem_filter, Fintype.mem_piFinset, aux_iff_lem_1378, aux_eq_lem_13687]
  exact ⟨fun h => ⟨⟨fun i => aux_mem_lem_2625 (h.2.2 i i ▸ hm i), h.2.1⟩, h.2.2⟩,
    fun h => ⟨fun i => aux_mem_lem_2625 (h.2 i i ▸ Finsupp.le_degree _ m), h.1.2, h.2⟩⟩

private theorem sum_prod_eq_of_finset_lem_14 {ι : Type} {η : R} {N : ℕ} (hN : N ≠ 0) (hη : η ^ N = 1)
    (s : Finset ι)
    (a : ι → ℤ) : ∏ j ∈ s, η ^ (a j % N).toNat = η ^ ((∑ j ∈ s, a j) % N).toNat := by
  have h0 : ∀ x : ℤ, ((x % N).toNat : ℤ) = x % N := fun x =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.2 hN))
  rw [prod_pow_eq_pow_sum]
  refine pow_eq_pow_of_modEq (Int.natCast_modEq_iff.1 ?_) hη
  rw [Nat.cast_sum, h0, Int.ModEq, Int.emod_emod, sum_int_mod s N a]
  simp only [h0]

theorem coeff_prod_eq_lem_10 (hM : M ≠ 0) (hζ : ζ ^ (2 * M ^ 2) = 1) {n : Sym2 (Fin g) →₀ ℕ}
    (h : ∀ i j, n s(i, j) = d i j) :
    auxDef_1722 ζ d μ = MvPowerSeries.coeff n (∏ j, finsetSumDef_41 M (ζ ^ 2) (μ j)) := by
  classical
  have finite :
    MvPowerSeries.coeff n (∏ j, finsetSumDef_41 M (ζ ^ 2) (μ j)) = MvPowerSeries.coeff n (∏ j,
    ∑ v ∈ box t (μ j),
      MvPowerSeries.monomial (aux_sym_203 v) ((ζ ^ 2) ^ ((∑ i,
        v i * ((μ j).2 i : ℕ)) % M ^ 2).toNat)) := by
    rw [MvPowerSeries.coeff_prod, MvPowerSeries.coeff_prod]
    refine sum_congr rfl fun l hl => prod_congr rfl fun j _ => coeff_sum_eq_lem_20 _ _ fun i => ?_
    have : l j ≤ n := (mem_finsuppAntidiag.1 hl).1 ▸ single_le_sum (fun _ _ => zero_le) (mem_univ j)
    exact (this _).trans ((h i i).trans_le (Nat.lt_succ_iff.1 (d i i).2))
  rw [finite, prod_univ_sum]
  simp only [map_sum, MvPowerSeries.prod_monomial, MvPowerSeries.coeff_monomial, ← sum_filter]
  refine sum_congr ?_ fun v _ => ?_
  · ext v
    simp only [box, mem_filter, Fintype.mem_piFinset, aux_iff_lem_1378, aux_eq_lem_13687, h,
      auxDef_12637,
      Finsupp.finsetSum_apply, forall_and, and_assoc, eq_comm]
  · rw [← Nat.cast_pow, sum_prod_eq_of_finset_lem_14 (pow_ne_zero 2 hM) ((pow_mul ζ 2 _).symm.trans hζ),
      ← pow_mul]
    rfl

end AuxNs4304.AuxNs2639
