module
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly89

@[expose] public section

noncomputable section

open aux_sym_6463.V AuxNs4718 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {R S : Type} [CommRing R] [CommRing S] {d d' : ℕ} {q q' : R[X][Y]}

theorem aux_sym_3492 : AuxNs5989 d q ↔ ∀ j, q.coeff j = 0 ∨ (q.coeff j).natDegree + j ≤ d := by
  refine ⟨fun h j => or_iff_not_imp_left.2 fun hq => h _ _ (leadingCoeff_ne_zero.2 hq),
    fun h i j hij => ?_⟩
  rcases h j with h0 | h1
  · simp [h0] at hij
  · exact (Nat.add_le_add_right (le_natDegree_of_ne_zero hij) j).trans h1

theorem AuxNs5989.mono (h : AuxNs5989 d q) (hd : d ≤ d') : AuxNs5989 d' q := by
  exact fun i j hij => (h i j hij).trans hd

theorem AuxNs5989.poly_le_lem_3 (h : AuxNs5989 d q) : q.natDegree ≤ d := by
  rcases aux_sym_3492.1 h q.natDegree with h0 | h1
  · simp [leadingCoeff_eq_zero.1 h0]
  · omega

theorem AuxNs5989.poly_coeff_le_lem_37 (h : AuxNs5989 d q) (j : ℕ) : (q.coeff j).natDegree ≤ d - j := by
  rcases aux_sym_3492.1 h j with h0 | h1
  · simp [h0]
  · omega

private theorem AuxNs5989.coeff_eq_zero_lem_3 (h : AuxNs5989 d q) {i j : ℕ} (hij : ¬i + j ≤ d) :
    (q.coeff j).coeff i = 0 :=
  not_imp_comm.1 (h i j) hij

theorem AuxNs5989.add (h : AuxNs5989 d q) (h' : AuxNs5989 d q') : AuxNs5989 d (q + q') := by
  intro i j hij
  by_contra hlt
  rw [coeff_add, coeff_add, h.coeff_eq_zero_lem_3 hlt, h'.coeff_eq_zero_lem_3 hlt, add_zero] at hij
  exact hij rfl

theorem AuxNs5989.aux_sym_60 (h : AuxNs5989 d q) (h' : AuxNs5989 d q') : AuxNs5989 d (q - q') := by
  intro i j hij
  by_contra hlt
  rw [coeff_sub, coeff_sub, h.coeff_eq_zero_lem_3 hlt, h'.coeff_eq_zero_lem_3 hlt, sub_zero] at hij
  exact hij rfl

theorem AuxNs5989.mul (h : AuxNs5989 d q) (h' : AuxNs5989 d' q') : AuxNs5989 (d + d') (q * q') := by
  intro i j hij
  rw [coeff_mul, finsetSum_coeff] at hij
  obtain ⟨x, hx, hx0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  rw [coeff_mul] at hx0
  obtain ⟨y, hy, hy0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx0
  have h1 := h _ _ (left_ne_zero_of_mul hy0)
  have h2 := h' _ _ (right_ne_zero_of_mul hy0)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx hy
  omega

theorem AuxNs5989.pow (h : AuxNs5989 d q) (m : ℕ) : AuxNs5989 (m * d) (q ^ m) := by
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

theorem AuxNs5989.aux_sym_39 {ι : Type} (s : Finset ι) {f : ι → R[X][Y]} (h : ∀ i ∈ s, AuxNs5989 d (f i)) :
    AuxNs5989 d (∑ i ∈ s, f i) := by
  exact Finset.sum_induction _ (AuxNs5989 d) (fun _ _ => AuxNs5989.add) (fun i j hij => by simp at hij) h

theorem of_poly_lem_21 {p : R[X]} (hp : p.natDegree ≤ d) : AuxNs5989 d (C p) := by
  intro i j hij
  rw [coeff_C] at hij
  split_ifs at hij with hj
  · have := le_natDegree_of_ne_zero hij
    omega
  · simp at hij

theorem poly_lem_158 : AuxNs5989 1 (Y : R[X][Y]) := by
  intro i j hij
  rw [coeff_X] at hij
  split_ifs at hij with hj
  · rw [coeff_one] at hij
    split_ifs at hij with hi
    · omega
    · exact absurd rfl hij
  · exact absurd (coeff_zero i) hij

theorem AuxNs5989.aux_lem_224 (h : AuxNs5989 d q) : AuxNs5989 (d - 1) (derivative q) := by
  intro i j hij
  rw [coeff_derivative, ← Nat.cast_succ, coeff_mul_natCast] at hij
  have := h i (j + 1) (left_ne_zero_of_mul hij)
  omega

theorem AuxNs5989.map (h : AuxNs5989 d q) (f : R →+* S) : AuxNs5989 d (q.map (mapRingHom f)) := by
  intro i j hij
  rw [coeff_map, coe_mapRingHom, coeff_map] at hij
  exact h i j fun h0 => hij (by rw [h0, map_zero])

theorem AuxNs5989.aux_lem_51 {f : R →+* S} (hf : Function.Injective f)
    (h : AuxNs5989 d (q.map (mapRingHom f))) : AuxNs5989 d q := by
  intro i j hij
  refine h i j ?_
  rw [coeff_map, coe_mapRingHom, coeff_map]
  exact fun h0 => hij (hf (by rw [h0, map_zero]))

private theorem AuxNs5989.coeff_sum_eq_lem_18 [Algebra R S] (h : AuxNs5989 d q) (u v : S) :
    aevalAeval u v q = ∑ j ∈ Finset.range (d + 1), ∑ i ∈ Finset.range (d + 1 - j),
      algebraMap R S ((q.coeff j).coeff i) * u ^ i * v ^ j := by
  conv_lhs => rw [q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le h.poly_le_lem_3)]
  simp only [map_sum, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
  refine Finset.sum_congr rfl fun j hj => ?_
  have := h.poly_coeff_le_lem_37 j
  rw [Finset.mem_range] at hj
  rw [aeval_eq_sum_range' (n := d + 1 - j) (by omega), Finset.sum_mul]
  simp only [Algebra.smul_def]

theorem AuxNs5989.aux_eq_lem_6292 [Algebra R S] (h : AuxNs5989 d q) (u v : S) :
    aevalAeval u v q = aux_decl_932 d q 1 u v := by
  rw [h.coeff_sum_eq_lem_18, aux_decl_932]
  simp only [one_pow, mul_one]

theorem eq_of_poly_lem_45 [Algebra R S] (d : ℕ) (q : R[X][Y]) (t w u v : S) :
    aux_decl_932 d q (t * w) (t * u) (t * v) = t ^ d * aux_decl_932 d q w u v := by
  simp only [aux_decl_932, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi hj
  obtain ⟨k, rfl⟩ : ∃ k, d = i + j + k := ⟨d - i - j, by omega⟩
  rw [show i + j + k - i - j = k by omega]
  ring

theorem AuxNs5989.aux_lem_15212 {E : Type} [Field E] [Algebra R E] (h : AuxNs5989 d q) {w : E}
    (hw : w ≠ 0) (u v : E) : aux_decl_932 d q w u v = w ^ d * aevalAeval (u / w) (v / w) q := by
  rw [h.aux_eq_lem_6292, ← eq_of_poly_lem_45, mul_one, mul_div_cancel₀ _ hw, mul_div_cancel₀ _ hw]

section AuxNs5246

variable [Algebra R S] {io : Type} {e : io → S} {m m' : ℕ}

theorem mvpoly_aeval_iff_lem_3 {s : S} :
    s ∈ submoduleDef_18 R e m ↔ ∃ Φ : MvPolynomial io R, Φ.IsHomogeneous m ∧ MvPolynomial.aeval e Φ = s := by
  simp [submoduleDef_18, Submodule.mem_map]

theorem submodule_eq_lem_32 : submoduleDef_18 R e 1 = Submodule.span R (Set.range e) := by
  rw [submoduleDef_18, MvPolynomial.homogeneousSubmodule_one_eq_span_X, Submodule.map_span,
    ← Set.range_comp]
  simp [Function.comp_def]

theorem aux_mem_lem_2288 {s t : S} (hs : s ∈ submoduleDef_18 R e m) (ht : t ∈ submoduleDef_18 R e m') :
    s * t ∈ submoduleDef_18 R e (m + m') := by
  obtain ⟨Φ, hΦ, rfl⟩ := mvpoly_aeval_iff_lem_3.1 hs
  obtain ⟨Ψ, hΨ, rfl⟩ := mvpoly_aeval_iff_lem_3.1 ht
  exact mvpoly_aeval_iff_lem_3.2 ⟨Φ * Ψ, hΦ.mul hΨ, map_mul _ _ _⟩

theorem aux_mem_lem_76 {s : S} (hs : s ∈ submoduleDef_18 R e m) (j : ℕ) :
    s ^ j ∈ submoduleDef_18 R e (j * m) := by
  obtain ⟨Φ, hΦ, rfl⟩ := mvpoly_aeval_iff_lem_3.1 hs
  exact mvpoly_aeval_iff_lem_3.2 ⟨Φ ^ j, by rw [mul_comm]; exact hΦ.pow j, map_pow _ _ _⟩

theorem mem_of_poly_lem_16 {w u v : S} (hw : w ∈ submoduleDef_18 R e 1) (hu : u ∈ submoduleDef_18 R e 1)
    (aux_sym_6589 : v ∈ submoduleDef_18 R e 1) (d : ℕ) (q : R[X][Y]) : aux_decl_932 d q w u v ∈ submoduleDef_18 R e d := by
  refine Submodule.sum_mem _ fun j hj => Submodule.sum_mem _ fun i hi => ?_
  rw [Finset.mem_range] at hi hj
  rw [mul_assoc, mul_assoc, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  convert aux_mem_lem_2288 (aux_mem_lem_76 hu i)
    (aux_mem_lem_2288 (aux_mem_lem_76 aux_sym_6589 j) (aux_mem_lem_76 hw (d - i - j))) using 2
  omega

end AuxNs5246

end aux_sym_5167.aux_sym_3096
