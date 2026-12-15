module
public import Proofs.ArtinGalois.CurveReductionAlgebraArtinGaloisNs2758

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {R S : Type} [CommRing R] [CommRing S] {d d' : ℕ} {q q' : R[X][Y]}

theorem coeff_nat_deg_abs_iff_lem : ArtinGaloisNs2758 d q ↔ ∀ j, q.coeff j = 0 ∨ (q.coeff j).natDegree + j ≤ d := by
  refine ⟨fun h j => or_iff_not_imp_left.2 fun hq => h _ _ (leadingCoeff_ne_zero.2 hq),
    fun h i j hij => ?_⟩
  rcases h j with h0 | h1
  · simp [h0] at hij
  · exact (Nat.add_le_add_right (le_natDegree_of_ne_zero hij) j).trans h1

theorem ArtinGaloisNs2758.mono (h : ArtinGaloisNs2758 d q) (hd : d ≤ d') : ArtinGaloisNs2758 d' q := by
  exact fun i j hij => (h i j hij).trans hd

theorem ArtinGaloisNs2758.nat_deg_abs_le_lem_2 (h : ArtinGaloisNs2758 d q) : q.natDegree ≤ d := by
  rcases coeff_nat_deg_abs_iff_lem.1 h q.natDegree with h0 | h1
  · simp [leadingCoeff_eq_zero.1 h0]
  · omega

theorem ArtinGaloisNs2758.coeff_nat_deg_abs_eq_zero_lem (h : ArtinGaloisNs2758 d q) (j : ℕ) : (q.coeff j).natDegree ≤ d - j := by
  rcases coeff_nat_deg_abs_iff_lem.1 h j with h0 | h1
  · simp [h0]
  · omega

private theorem ArtinGaloisNs2758.coeff_eq_zero_lem_16 (h : ArtinGaloisNs2758 d q) {i j : ℕ} (hij : ¬i + j ≤ d) :
    (q.coeff j).coeff i = 0 :=
  not_imp_comm.1 (h i j) hij

theorem ArtinGaloisNs2758.add (h : ArtinGaloisNs2758 d q) (h' : ArtinGaloisNs2758 d q') : ArtinGaloisNs2758 d (q + q') := by
  intro i j hij
  by_contra hlt
  rw [coeff_add, coeff_add, h.coeff_eq_zero_lem_16 hlt, h'.coeff_eq_zero_lem_16 hlt, add_zero] at hij
  exact hij rfl

theorem ArtinGaloisNs2758.core_arithmetic_prop_lem_12 (h : ArtinGaloisNs2758 d q) (h' : ArtinGaloisNs2758 d q') : ArtinGaloisNs2758 d (q - q') := by
  intro i j hij
  by_contra hlt
  rw [coeff_sub, coeff_sub, h.coeff_eq_zero_lem_16 hlt, h'.coeff_eq_zero_lem_16 hlt, sub_zero] at hij
  exact hij rfl

theorem ArtinGaloisNs2758.mul (h : ArtinGaloisNs2758 d q) (h' : ArtinGaloisNs2758 d' q') : ArtinGaloisNs2758 (d + d') (q * q') := by
  intro i j hij
  rw [coeff_mul, finsetSum_coeff] at hij
  obtain ⟨x, hx, hx0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  rw [coeff_mul] at hx0
  obtain ⟨y, hy, hy0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx0
  have h1 := h _ _ (left_ne_zero_of_mul hy0)
  have h2 := h' _ _ (right_ne_zero_of_mul hy0)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx hy
  omega

theorem ArtinGaloisNs2758.pow (h : ArtinGaloisNs2758 d q) (m : ℕ) : ArtinGaloisNs2758 (m * d) (q ^ m) := by
  induction m with
  | zero =>
    intro i j hij
    rw [pow_zero, coeff_one] at hij
    split_ifs at hij with hj
    · rw [coeff_one] at hij
      split_ifs at hij with hi
      · omega
      · exact absurd rfl hij
    · exact absurd (coeff_zero i) hij
  | succ m ih => rw [pow_succ, add_one_mul]; exact ih.mul h

theorem ArtinGaloisNs2758.core_arithmetic_prop_lem_8 {ι : Type} (s : Finset ι) {f : ι → R[X][Y]} (h : ∀ i ∈ s, ArtinGaloisNs2758 d (f i)) :
    ArtinGaloisNs2758 d (∑ i ∈ s, f i) := by
  exact Finset.sum_induction _ (ArtinGaloisNs2758 d) (fun _ _ => ArtinGaloisNs2758.add) (fun i j hij => by simp at hij) h

theorem coeff_eq_of_nat_deg_lem_2 {p : R[X]} (hp : p.natDegree ≤ d) : ArtinGaloisNs2758 d (C p) := by
  intro i j hij
  rw [coeff_C] at hij
  split_ifs at hij with hj
  · have := le_natDegree_of_ne_zero hij
    omega
  · simp at hij

theorem deriv_coeff_eq_lem_78 : ArtinGaloisNs2758 1 (Y : R[X][Y]) := by
  intro i j hij
  rw [coeff_X] at hij
  split_ifs at hij with hj
  · rw [coeff_one] at hij
    split_ifs at hij with hi
    · omega
    · exact absurd rfl hij
  · exact absurd (coeff_zero i) hij

theorem ArtinGaloisNs2758.mvpoly_poly_deriv_mem_lem (h : ArtinGaloisNs2758 d q) : ArtinGaloisNs2758 (d - 1) (derivative q) := by
  intro i j hij
  rw [coeff_derivative, ← Nat.cast_succ, coeff_mul_natCast] at hij
  have := h i (j + 1) (left_ne_zero_of_mul hij)
  omega

theorem ArtinGaloisNs2758.map (h : ArtinGaloisNs2758 d q) (f : R →+* S) : ArtinGaloisNs2758 d (q.map (mapRingHom f)) := by
  intro i j hij
  rw [coeff_map, coe_mapRingHom, coeff_map] at hij
  exact h i j fun h0 => hij (by rw [h0, map_zero])

theorem ArtinGaloisNs2758.matrix_linear_prop_of_mvpoly_poly_lem {f : R →+* S} (hf : Function.Injective f)
    (h : ArtinGaloisNs2758 d (q.map (mapRingHom f))) : ArtinGaloisNs2758 d q := by
  intro i j hij
  refine h i j ?_
  rw [coeff_map, coe_mapRingHom, coeff_map]
  exact fun h0 => hij (hf (by rw [h0, map_zero]))

private theorem ArtinGaloisNs2758.coeff_sum_mem_lem_44 [Algebra R S] (h : ArtinGaloisNs2758 d q) (u v : S) :
    aevalAeval u v q = ∑ j ∈ Finset.range (d + 1), ∑ i ∈ Finset.range (d + 1 - j),
      algebraMap R S ((q.coeff j).coeff i) * u ^ i * v ^ j := by
  conv_lhs => rw [q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le h.nat_deg_abs_le_lem_2)]
  simp only [map_sum, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
  refine Finset.sum_congr rfl fun j hj => ?_
  have := h.coeff_nat_deg_abs_eq_zero_lem j
  rw [Finset.mem_range] at hj
  rw [aeval_eq_sum_range' (n := d + 1 - j) (by omega), Finset.sum_mul]
  simp only [Algebra.smul_def]

theorem ArtinGaloisNs2758.artin_galois_eq_lem_3922 [Algebra R S] (h : ArtinGaloisNs2758 d q) (u v : S) :
    aevalAeval u v q = coeffNatDegSumDef_20 d q 1 u v := by
  rw [h.coeff_sum_mem_lem_44, coeffNatDegSumDef_20]
  simp only [one_pow, mul_one]

theorem artin_galois_eq_lem_1866 [Algebra R S] (d : ℕ) (q : R[X][Y]) (t w u v : S) :
    coeffNatDegSumDef_20 d q (t * w) (t * u) (t * v) = t ^ d * coeffNatDegSumDef_20 d q w u v := by
  simp only [coeffNatDegSumDef_20, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi hj
  obtain ⟨k, rfl⟩ : ∃ k, d = i + j + k := ⟨d - i - j, by omega⟩
  rw [show i + j + k - i - j = k by omega]
  ring

theorem ArtinGaloisNs2758.coeff_nat_deg_mem_of_poly_lem_4 {E : Type} [Field E] [Algebra R E] (h : ArtinGaloisNs2758 d q) {w : E}
    (hw : w ≠ 0) (u v : E) : coeffNatDegSumDef_20 d q w u v = w ^ d * aevalAeval (u / w) (v / w) q := by
  rw [h.artin_galois_eq_lem_3922, ← artin_galois_eq_lem_1866, mul_one, mul_div_cancel₀ _ hw, mul_div_cancel₀ _ hw]

section WittSubspaceWeightsNs4

variable [Algebra R S] {io : Type} {e : io → S} {m m' : ℕ}

theorem mvpoly_poly_eq_lem_518 {s : S} :
    s ∈ submoduleAbsDef_6 R e m ↔ ∃ Φ : MvPolynomial io R, Φ.IsHomogeneous m ∧ MvPolynomial.aeval e Φ = s := by
  simp [submoduleAbsDef_6, Submodule.mem_map]

theorem mvpoly_poly_submodule_mem_lem_16 : submoduleAbsDef_6 R e 1 = Submodule.span R (Set.range e) := by
  rw [submoduleAbsDef_6, MvPolynomial.homogeneousSubmodule_one_eq_span_X, Submodule.map_span,
    ← Set.range_comp]
  simp [Function.comp_def]

theorem artin_galois_mem_lem_1156 {s t : S} (hs : s ∈ submoduleAbsDef_6 R e m) (ht : t ∈ submoduleAbsDef_6 R e m') :
    s * t ∈ submoduleAbsDef_6 R e (m + m') := by
  obtain ⟨Φ, hΦ, rfl⟩ := mvpoly_poly_eq_lem_518.1 hs
  obtain ⟨Ψ, hΨ, rfl⟩ := mvpoly_poly_eq_lem_518.1 ht
  exact mvpoly_poly_eq_lem_518.2 ⟨Φ * Ψ, hΦ.mul hΨ, map_mul _ _ _⟩

theorem artin_galois_mem_lem_52 {s : S} (hs : s ∈ submoduleAbsDef_6 R e m) (j : ℕ) :
    s ^ j ∈ submoduleAbsDef_6 R e (j * m) := by
  obtain ⟨Φ, hΦ, rfl⟩ := mvpoly_poly_eq_lem_518.1 hs
  exact mvpoly_poly_eq_lem_518.2 ⟨Φ ^ j, by rw [mul_comm]; exact hΦ.pow j, map_pow _ _ _⟩

theorem artin_galois_mem_lem_886 {w u v : S} (hw : w ∈ submoduleAbsDef_6 R e 1) (hu : u ∈ submoduleAbsDef_6 R e 1)
    (core_arithmetic_eq_lem_15176 : v ∈ submoduleAbsDef_6 R e 1) (d : ℕ) (q : R[X][Y]) : coeffNatDegSumDef_20 d q w u v ∈ submoduleAbsDef_6 R e d := by
  refine Submodule.sum_mem _ fun j hj => Submodule.sum_mem _ fun i hi => ?_
  rw [Finset.mem_range] at hi hj
  rw [mul_assoc, mul_assoc, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  convert artin_galois_mem_lem_1156 (artin_galois_mem_lem_52 hu i)
    (artin_galois_mem_lem_1156 (artin_galois_mem_lem_52 core_arithmetic_eq_lem_15176 j) (artin_galois_mem_lem_52 hw (d - i - j))) using 2
  omega

end WittSubspaceWeightsNs4

end Arithmetic2.CurveReduction
