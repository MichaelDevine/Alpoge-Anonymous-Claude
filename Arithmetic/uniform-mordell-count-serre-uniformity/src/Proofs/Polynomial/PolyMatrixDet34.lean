module
public import Proofs.NumberField.NumberFieldMatrixRingHom8

@[expose] public section

namespace AuxNs3019.PolyMatrixNs32

open AuxNs3019 aux_sym_4157 Matrix
open scoped MatrixGroups Classical

variable {p : ℕ} [Fact p.Prime]

section Reduce

variable {K : Type} [Field K] (χ : aux_sym_540 p →+* K)

noncomputable def aux_decl_974 (z : ℂ) : K :=
  if h : z ∈ aux_sym_540 p then χ ⟨z, h⟩ else 0

theorem aux_eq_lem_13559 {z : ℂ} (h : z ∈ aux_sym_540 p) : aux_decl_974 χ z = χ ⟨z, h⟩ := by
  simp [aux_decl_974, h]

theorem aux_eq_lem_10977 {z w : ℂ} (hz : z ∈ aux_sym_540 p) (hw : w ∈ aux_sym_540 p) :
    aux_decl_974 χ (z + w) = aux_decl_974 χ z + aux_decl_974 χ w := by
  rw [aux_eq_lem_13559 χ (add_mem hz hw), aux_eq_lem_13559 χ hz, aux_eq_lem_13559 χ hw, ← map_add]
  rfl

theorem aux_eq_lem_9174 {z w : ℂ} (hz : z ∈ aux_sym_540 p) (hw : w ∈ aux_sym_540 p) :
    aux_decl_974 χ (z * w) = aux_decl_974 χ z * aux_decl_974 χ w := by
  rw [aux_eq_lem_13559 χ (mul_mem hz hw), aux_eq_lem_13559 χ hz, aux_eq_lem_13559 χ hw, ← map_mul]
  rfl

theorem complex_eq_lem_423 (m : ℕ) : aux_decl_974 χ (m : ℂ) = m := by
  rw [aux_eq_lem_13559 χ (natCast_mem _ m), ← map_natCast χ m]
  rfl

theorem complex_eq_lem_77 (m : ℤ) : aux_decl_974 χ (m : ℂ) = m := by
  rw [aux_eq_lem_13559 χ (intCast_mem _ m), ← map_intCast χ m]
  rfl

theorem aux_eq_zero_lem_597 : aux_decl_974 χ 0 = 0 := by exact_mod_cast complex_eq_lem_423 χ 0

theorem aux_eq_lem_9408 : aux_decl_974 χ 1 = 1 := by exact_mod_cast complex_eq_lem_423 χ 1

theorem sum_eq_of_finset_lem_10 {ι : Type*} (t : Finset ι) (f : ι → ℂ)
    (h : ∀ i ∈ t, f i ∈ aux_sym_540 p) :
    aux_decl_974 χ (∑ i ∈ t, f i) = ∑ i ∈ t, aux_decl_974 χ (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [aux_eq_zero_lem_597]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      aux_eq_lem_10977 χ (h a (Finset.mem_insert_self a t))
        (sum_mem fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

end Reduce

theorem aux_mem_lem_612 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ aux_sym_540 p := by
  unfold aux_sym_540
  exact Subring.subset_closure (Set.mem_singleton _)

theorem eq_of_zmod_lem_7 (s t : ZMod p) : zmodComplexDef_9 (s + t) = zmodComplexDef_9 s * zmodComplexDef_9 t := by
  simp only [zmodComplexDef_9, mul_add, AddChar.map_add_eq_mul]

theorem zmod_eq_lem_132 : zmodComplexDef_9 (0 : ZMod p) = 1 := by
  simp [zmodComplexDef_9]

theorem mem_of_zmod_lem_17 (t : ZMod p) : zmodComplexDef_9 t ∈ aux_sym_540 p := by
  have h : zmodComplexDef_9 t = (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ ((48 : ZMod p)⁻¹ * t).val := by
    rw [zmodComplexDef_9, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  rw [h]
  exact pow_mem aux_mem_lem_612 _

theorem eq_of_zmod_lem_173 (t : ZMod p) : zmodComplexDef_9 t * zmodComplexDef_9 (-t) = 1 := by
  rw [← eq_of_zmod_lem_7, add_neg_cancel, zmod_eq_lem_132]

theorem zmod_sum_eq_zero_lem_2 (h_step_17377 : (48 : ZMod p) ≠ 0) : ∑ t : ZMod p, zmodComplexDef_9 t = 0 := by
  have aux_sym_8036 : (ZMod.stdAddChar (N := p)).mulShift (48 : ZMod p)⁻¹ ≠ 1 :=
    ZMod.isPrimitive_stdAddChar p (inv_ne_zero h_step_17377)
  simpa [AddChar.mulShift_apply, zmodComplexDef_9] using AddChar.sum_eq_zero_of_ne_one aux_sym_8036

theorem aux_mem_lem_12 {z : ℂ} (hz : z ∈ aux_sym_540 p) :
    starRingEnd ℂ z ∈ aux_sym_540 p := by
  have hgen : starRingEnd ℂ (ZMod.stdAddChar (1 : ZMod p)) ∈ aux_sym_540 p := by
    rw [← AddChar.map_neg_eq_conj]
    have h : (ZMod.stdAddChar (-1 : ZMod p) : ℂ) =
        (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ (-1 : ZMod p).val := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    rw [h]
    exact pow_mem aux_mem_lem_612 _
  have aux_sym_5060 : (aux_sym_540 p).map (starRingEnd ℂ) ≤ aux_sym_540 p := by
    unfold aux_sym_540
    rw [RingHom.map_closure, Subring.closure_le]
    rintro _ ⟨y, hy, rfl⟩
    rw [Set.mem_singleton_iff.1 hy]
    exact hgen
  exact aux_sym_5060 ⟨z, hz, rfl⟩

theorem eq_of_zmod_complex_lem_4 (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (g h : SL(2, ZMod p))
    (f : (Fin 3 → ZMod p) → ℂ) : aux_sym_9481 ρ (g * h) f = aux_sym_9481 ρ g (aux_sym_9481 ρ h f) := by
  funext x
  simp only [aux_sym_9481, map_mul, Matrix.mul_apply]
  rw [Finset.sum_congr rfl fun y _ => by rw [Finset.prod_univ_sum]]
  simp only [Fintype.piFinset_univ, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

def finsetDef_107 (n : ℕ) : Finset (Fin 3 → ℤ) :=
  (Fintype.piFinset fun _ => Finset.Icc (-6 : ℤ) 6).filter
    fun w => w 0 * w 0 + w 1 * w 1 + w 2 * w 2 = 2 * n ∧ (6 : ℤ) ∣ w 0 + w 1 + w 2

theorem card_le_lem_109 {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) :
    (finsetDef_107 n).card ≤ 36 ∧ 0 < (finsetDef_107 n).card := by
  rcases hn with rfl | rfl | rfl | rfl <;> decide +kernel

theorem aux_iff_lem_931 {n : ℕ} {w : Fin 3 → ℤ} : w ∈ finsetDef_107 n ↔ (∀ i, -6 ≤ w i ∧ w i ≤ 6) ∧
    w 0 * w 0 + w 1 * w 1 + w 2 * w 2 = 2 * n ∧ (6 : ℤ) ∣ w 0 + w 1 + w 2 := by
  simp [finsetDef_107, Fintype.mem_piFinset]

theorem aux_lem_28549 {n : ℕ} (hn : n ≤ 19) {w : Fin 3 → ℤ} (hw : w ⬝ᵥ w = 2 * n)
    (aux_sym_10106 : (6 : ℤ) ∣ ∑ i, w i) : w ∈ finsetDef_107 n := by
  simp only [dotProduct, Fin.sum_univ_three] at hw aux_sym_10106
  have hn' : (n : ℤ) ≤ 19 := by exact_mod_cast hn
  refine aux_iff_lem_931.2 ⟨fun i => ?_, hw, aux_sym_10106⟩
  fin_cases i <;> simp <;> constructor <;>
    nlinarith [mul_self_nonneg (w 0), mul_self_nonneg (w 1), mul_self_nonneg (w 2)]

theorem eq_of_zmod_lem_166 (hp : 13 ≤ p) {n : ℕ} {w w' : Fin 3 → ℤ} (hw : w ∈ finsetDef_107 n)
    (hw' : w' ∈ finsetDef_107 n) (h : (fun i => (w i : ZMod p)) = fun i => (w' i : ZMod p)) : w = w' := by
  funext i
  have hi := congrFun h i
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hi
  have b := (aux_iff_lem_931.1 hw).1 i
  have b' := (aux_iff_lem_931.1 hw').1 i
  have hlt : |w' i - w i| < (p : ℤ) := by
    rw [abs_lt]
    constructor <;> omega
  have := Int.eq_zero_of_abs_lt_dvd hi hlt
  omega

theorem aux_sym_4954 {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : complexExpSumDef_7 n κ)
    {w : Fin 3 → ℤ} (hw : w ∈ finsetDef_107 n) : κ w = 1 ∨ κ w = -1 := by
  obtain ⟨-, hsq, aux_sym_10106⟩ := aux_iff_lem_931.1 hw
  have h := hκ.1 w
  have hc : (6 : ℤ) ∣ ∑ i, w i ∧ w ⬝ᵥ w ≡ 2 * n [ZMOD 48] := by
    refine ⟨by simpa [Fin.sum_univ_three] using aux_sym_10106, ?_⟩
    simp only [dotProduct, Fin.sum_univ_three]
    rw [hsq]
  simp only [hc, and_self, ite_true] at h
  have h2 : (κ w - 1) * (κ w + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h2 with h1 | h1
  · left; linarith
  · right; linarith

theorem zmod_sum_eq_lem_5 {n : ℕ} (hn : n ≤ 19) {κ : (Fin 3 → ℤ) → ℤ}
    (hκ : complexExpSumDef_7 n κ) (x : Fin 3 → ZMod p) :
    zmodSumDef_3 n κ x = ∑ w ∈ finsetDef_107 n, if (fun i => (w i : ZMod p)) = x then κ w else 0 := by
  classical
  unfold zmodSumDef_3
  have aux_sym_7472 : ∀ w : Fin 3 → ℤ, (∑ᶠ (_ : w ⬝ᵥ w = 2 * n ∧ (fun i => (w i : ZMod p)) = x), κ w) =
      if w ⬝ᵥ w = 2 * n ∧ (fun i => (w i : ZMod p)) = x then κ w else 0 := fun w => finsum_eq_if
  simp_rw [aux_sym_7472]
  rw [finsum_eq_sum_of_support_subset (s := finsetDef_107 n)]
  · refine Finset.sum_congr rfl fun w hw => ?_
    have hsq : w ⬝ᵥ w = 2 * n := by
      simp only [dotProduct, Fin.sum_univ_three]
      exact (aux_iff_lem_931.1 hw).2.1
    simp [hsq]
  · intro w hw
    rw [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hw
    obtain ⟨⟨hsq, -⟩, h_step_49592⟩ := hw
    refine aux_lem_28549 hn hsq ?_
    have h := hκ.1 w
    have aux_sym_8036 : κ w ^ 2 ≠ 0 := pow_ne_zero 2 h_step_49592
    rw [h] at aux_sym_8036
    by_contra aux_sym_10106
    exact aux_sym_8036 (ite_eq_right_iff.2 fun hc => absurd hc.1 aux_sym_10106)

section Cube

variable {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ}

theorem sum_eq_of_zmod_complex_lem_2 (hρ : matrixZmodComplexDef_7 ρ) {g : SL(2, ZMod p)} (hg : g 1 0 ≠ 0)
    (V : Finset (Fin 3 → ZMod p)) (ν : ZMod p) (φ : (Fin 3 → ZMod p) → ℂ) (hφ : ∀ y ∉ V, φ y = 0)
    (hV : ∀ y ∈ V, y ⬝ᵥ y = ν) (x : Fin 3 → ZMod p) :
    aux_sym_9481 ρ g φ x = ∑ y ∈ V, (ρ g 0 0 ^ 3 * zmodComplexDef_9 (g 1 1 * ν / g 1 0) * φ y) *
      zmodComplexDef_9 ((g 0 0 * (x ⬝ᵥ x) - 2 * (x ⬝ᵥ y)) / g 1 0) := by
  obtain ⟨C, hC⟩ := hρ.2.2.1 g hg
  have aux_sym_9176 : ρ g 0 0 = C := by rw [hC]; simp [zmod_eq_lem_132]
  unfold aux_sym_9481
  rw [← Finset.sum_subset (Finset.subset_univ V) fun y _ hy => by rw [hφ y hy, mul_zero]]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [aux_sym_9176]
  simp only [hC, Fin.prod_univ_three]
  have key : zmodComplexDef_9 ((g 0 0 * x 0 ^ 2 - 2 * x 0 * y 0 + g 1 1 * y 0 ^ 2) / g 1 0) *
      zmodComplexDef_9 ((g 0 0 * x 1 ^ 2 - 2 * x 1 * y 1 + g 1 1 * y 1 ^ 2) / g 1 0) *
      zmodComplexDef_9 ((g 0 0 * x 2 ^ 2 - 2 * x 2 * y 2 + g 1 1 * y 2 ^ 2) / g 1 0) =
      zmodComplexDef_9 (g 1 1 * ν / g 1 0) * zmodComplexDef_9 ((g 0 0 * (x ⬝ᵥ x) - 2 * (x ⬝ᵥ y)) / g 1 0) := by
    rw [← eq_of_zmod_lem_7, ← eq_of_zmod_lem_7, ← eq_of_zmod_lem_7]
    congr 1
    rw [← hV y hy]
    simp only [dotProduct, Fin.sum_univ_three]
    ring
  linear_combination (C ^ 3 * φ y) * key

theorem eq_zero_of_zmod_complex_lem (hρ : matrixZmodComplexDef_7 ρ) {g : SL(2, ZMod p)} (hg : g 1 0 = 0)
    (φ : (Fin 3 → ZMod p) → ℂ) (x : Fin 3 → ZMod p) (hx : φ (fun i => g 0 0 * x i) = 0) :
    aux_sym_9481 ρ g φ x = 0 := by
  classical
  obtain ⟨C, -, hC⟩ := hρ.2.2.2 g hg
  unfold aux_sym_9481
  refine Finset.sum_eq_zero fun y _ => ?_
  by_cases hy : y = fun i => g 0 0 * x i
  · rw [hy, hx, mul_zero]
  · obtain ⟨i, hi⟩ : ∃ i, y i ≠ g 0 0 * x i := by
      by_contra h
      push Not at h
      exact hy (funext h)
    rw [Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [hC]; exact ite_eq_right_iff.2 fun h => absurd h hi), zero_mul]

theorem complex_eq_of_zmod_lem_5 (hρ : matrixZmodComplexDef_7 ρ) {g : SL(2, ZMod p)} (hg : g 1 0 ≠ 0) :
    (p : ℂ) * (ρ g 0 0 * starRingEnd ℂ (ρ g 0 0)) = 1 := by
  obtain ⟨C, hC⟩ := hρ.2.2.1 g hg
  have aux_sym_9176 : ρ g 0 0 = C := by rw [hC]; simp [zmod_eq_lem_132]
  have h1 := congrFun (congrFun (hρ.1 g) 0) 0
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
  have h_step_12338 : ∀ y, ρ g 0 y * (ρ g)ᴴ y 0 = C * starRingEnd ℂ C := fun y => by
    rw [Matrix.conjTranspose_apply, hC]
    simp only [star_mul', RCLike.star_def]
    have hw : ∀ t : ZMod p, zmodComplexDef_9 t * starRingEnd ℂ (zmodComplexDef_9 t) = 1 := fun t => by
      rw [zmodComplexDef_9, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, add_neg_cancel,
        AddChar.map_zero_eq_one]
    linear_combination (C * starRingEnd ℂ C) *
      hw ((g 0 0 * 0 ^ 2 - 2 * 0 * y + g 1 1 * y ^ 2) / g 1 0)
  simp only [h_step_12338, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at h1
  rw [aux_sym_9176]
  exact h1

end Cube

theorem zmod_ne_zero_lem_13 {m : ℕ} (h0 : 0 < m) (hm : m < p) : (m : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => absurd (Nat.le_of_dvd h0 h) (by omega)

theorem ne_zero_of_matrix_trace_lem (hp : 5 ≤ p) {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (aux_sym_6778 : J.trace = 0) (h_step_42554 : J 1 0 ≠ 0) : ∃ g ∈ matrixZmodFinsetDef_7 J, g 1 0 ≠ 0 := by
  classical
  have h_step_11541 : J 1 1 = -J 0 0 := by
    rw [Matrix.trace_fin_two] at aux_sym_6778
    linear_combination aux_sym_6778
  set d : ZMod p := -J 0 0 ^ 2 - J 0 1 * J 1 0 with hd
  have h2 : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast zmod_ne_zero_lem_13 (p := p) (m := 2) (by omega) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by
    exact_mod_cast zmod_ne_zero_lem_13 (p := p) (m := 3) (by omega) (by omega)
  obtain ⟨a, ha, hN⟩ : ∃ a : ZMod p, a ≠ 0 ∧ a ^ 2 + d ≠ 0 := by
    by_cases h1 : (1 : ZMod p) + d = 0
    · refine ⟨2, h2, fun h => h3 ?_⟩
      linear_combination h - h1
    · exact ⟨1, one_ne_zero, by simpa using h1⟩
  set N := a ^ 2 + d
  let M : Matrix (Fin 2) (Fin 2) (ZMod p) :=
    !![N⁻¹ * (a ^ 2 - d + 2 * a * J 0 0), N⁻¹ * (2 * a * J 0 1);
      N⁻¹ * (2 * a * J 1 0), N⁻¹ * (a ^ 2 - d - 2 * a * J 0 0)]
  have hM : M.det = 1 := by
    rw [Matrix.det_fin_two_of]
    field_simp
    rw [hd]
    ring
  refine ⟨⟨M, hM⟩, ?_, ?_⟩
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl ?_⟩
    change M * J = J * M
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two, h_step_11541] <;> ring
  · change N⁻¹ * (2 * a * J 1 0) ≠ 0
    exact mul_ne_zero (inv_ne_zero hN) (mul_ne_zero (mul_ne_zero h2 ha) h_step_42554)

theorem det_trace_eq_zero_of_matrix_lem_3 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {a b : Fin 2 → ZMod p}
    {c : ZMod p} (hp : p ≠ 2) (hc : c ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (haJ : a ᵥ* J = c • a)
    (h_step_47458 : b ᵥ* J = -c • b) : J.trace = 0 ∧ J.det = -c ^ 2 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h')
  have e1 := congrFun haJ 0
  have e2 := congrFun haJ 1
  have aux_sym_7858 := congrFun h_step_47458 0
  have aux_sym_755 := congrFun h_step_47458 1
  simp only [vecMul, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at e1 e2 aux_sym_7858 aux_sym_755
  have h_step_44196 : (a 0 * b 1 - a 1 * b 0) * J 0 0 = c * (a 0 * b 1 + a 1 * b 0) := by
    linear_combination b 1 * e1 - a 1 * aux_sym_7858
  have h_step_11541 : (a 0 * b 1 - a 1 * b 0) * J 1 1 = -c * (a 1 * b 0 + a 0 * b 1) := by
    linear_combination -b 0 * e2 + a 0 * aux_sym_755
  have aux_sym_3145 : (a 0 * b 1 - a 1 * b 0) * J 0 1 = 2 * c * a 1 * b 1 := by
    linear_combination b 1 * e2 - a 1 * aux_sym_755
  have h_step_42554 : (a 0 * b 1 - a 1 * b 0) * J 1 0 = -2 * c * a 0 * b 0 := by
    linear_combination -b 0 * e1 + a 0 * aux_sym_7858
  have hd : a 0 * b 1 - a 1 * b 0 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h_step_44196 aux_sym_3145 h_step_42554
    have s1 : a 0 * b 1 + a 1 * b 0 = 0 := (mul_eq_zero.mp h_step_44196.symm).resolve_left hc
    have h_step_35336 : a 0 * b 1 = 0 := by
      have h' : 2 * (a 0 * b 1) = 0 := by linear_combination s1 + h0
      exact (mul_eq_zero.mp h').resolve_left h2
    have h_step_43820 : a 1 * b 0 = 0 := by linear_combination s1 - h_step_35336
    have h_step_5931 : a 1 * b 1 = 0 := by
      have h' : (2 * c) * (a 1 * b 1) = 0 := by linear_combination -aux_sym_3145
      exact (mul_eq_zero.mp h').resolve_left (mul_ne_zero h2 hc)
    have h_step_18498 : a 0 * b 0 = 0 := by
      have h' : (2 * c) * (a 0 * b 0) = 0 := by linear_combination h_step_42554
      exact (mul_eq_zero.mp h').resolve_left (mul_ne_zero h2 hc)
    apply hb
    by_cases ha0 : a 0 = 0
    · have aux_sym_4153 : a 1 ≠ 0 := by
        intro aux_sym_4153
        apply ha
        ext i
        fin_cases i <;> simp [ha0, aux_sym_4153]
      ext i
      fin_cases i
      · simpa using (mul_eq_zero.mp h_step_43820).resolve_left aux_sym_4153
      · simpa using (mul_eq_zero.mp h_step_5931).resolve_left aux_sym_4153
    · ext i
      fin_cases i
      · simpa using (mul_eq_zero.mp h_step_18498).resolve_left ha0
      · simpa using (mul_eq_zero.mp h_step_35336).resolve_left ha0
  constructor
  · rw [trace_fin_two]
    refine mul_left_cancel₀ hd ?_
    linear_combination h_step_44196 + h_step_11541
  · rw [det_fin_two]
    refine mul_left_cancel₀ (pow_ne_zero 2 hd) ?_
    linear_combination ((a 0 * b 1 - a 1 * b 0) * J 1 1) * h_step_44196 +
      (c * (a 0 * b 1 + a 1 * b 0)) * h_step_11541 - ((a 0 * b 1 - a 1 * b 0) * J 1 0) * aux_sym_3145 -
      (2 * c * a 1 * b 1) * h_step_42554

theorem card_eq_zero_of_matrix_zmod_lem {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (h_step_42554 : J 1 0 ≠ 0)
    {R : Finset SL(2, ZMod p)} (hR : R ⊆ matrixZmodFinsetDef_7 J) :
    (R.filter fun g => g 1 0 = 0).card ≤ 4 := by
  have key : ∀ g ∈ R.filter (fun g : SL(2, ZMod p) => g 1 0 = 0), g 1 0 = 0 ∧
      g 0 0 ^ 4 = 1 ∧ g 0 0 * g 1 1 = 1 ∧
      g 0 1 * J 1 0 = (g 0 0 ^ 2 - 1) * g 0 0 * J 0 0 := by
    intro g hg
    rw [Finset.mem_filter] at hg
    obtain ⟨h_step_52882, hg10⟩ := hg
    have hN := hR h_step_52882
    simp only [matrixZmodFinsetDef_7, Finset.mem_filter, Finset.mem_univ, true_and] at hN
    have aux_sym_6395 : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      have h' := g.2
      rwa [det_fin_two] at h'
    rw [hg10, mul_zero, sub_zero] at aux_sym_6395
    rcases hN with h | h
    · have h_step_10996 := congrFun (congrFun h 0) 0
      have aux_sym_6475 := congrFun (congrFun h 1) 0
      simp only [mul_apply, Fin.sum_univ_two] at h_step_10996 aux_sym_6475
      have h_step_19138 : g 1 1 = g 0 0 :=
        mul_right_cancel₀ h_step_42554 (by linear_combination aux_sym_6475 - J 0 0 * hg10 + J 1 1 * hg10)
      have h_step_39727 : g 0 1 * J 1 0 = 0 := by linear_combination h_step_10996 + J 0 1 * hg10
      have sq : g 0 0 ^ 2 = 1 := by linear_combination aux_sym_6395 - g 0 0 * h_step_19138
      refine ⟨hg10, ?_, aux_sym_6395, ?_⟩
      · linear_combination (g 0 0 ^ 2 + 1) * sq
      · rw [h_step_39727, sq]; ring
    · have h_step_10996 := congrFun (congrFun h 0) 0
      have aux_sym_6475 := congrFun (congrFun h 1) 0
      simp only [mul_apply, Fin.sum_univ_two, Matrix.neg_apply] at h_step_10996 aux_sym_6475
      have h_step_19138 : g 1 1 = -g 0 0 :=
        mul_right_cancel₀ h_step_42554 (by linear_combination aux_sym_6475 - J 0 0 * hg10 - J 1 1 * hg10)
      have sq : g 0 0 ^ 2 = -1 := by
        linear_combination -aux_sym_6395 + g 0 0 * h_step_19138
      refine ⟨hg10, ?_, aux_sym_6395, ?_⟩
      · linear_combination (g 0 0 ^ 2 - 1) * sq
      · linear_combination h_step_10996 - J 0 1 * hg10 - (g 0 0 * J 0 0) * sq
  calc (R.filter fun g => g 1 0 = 0).card
      ≤ (Polynomial.nthRoots 4 (1 : ZMod p)).toFinset.card := by
        refine Finset.card_le_card_of_injOn (fun g => g 0 0) ?_ ?_
        · intro g hg
          simp only [Finset.mem_coe, Multiset.mem_toFinset]
          rw [Polynomial.mem_nthRoots (by norm_num)]
          exact (key g hg).2.1
        · intro g hg h hh e
          obtain ⟨aux_sym_8560, -, aux_sym_1573, aux_sym_4026⟩ := key g hg
          obtain ⟨h_step_42131, -, hd, aux_sym_3145⟩ := key h hh
          simp only at e
          have hg0 : g 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one aux_sym_1573
          have h_step_17584 : g 0 1 = h 0 1 := mul_right_cancel₀ h_step_42554 (by rw [aux_sym_4026, aux_sym_3145, e])
          have aux_sym_1278 : g 1 1 = h 1 1 := mul_left_cancel₀ hg0 (by rw [aux_sym_1573, e, hd])
          apply Subtype.ext
          rw [eta_fin_two g.1, eta_fin_two h.1]
          rw [e, h_step_17584, aux_sym_1278, aux_sym_8560, h_step_42131]
    _ ≤ 4 := (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots 4 1)

theorem zmod_mem_of_matrix_lem (δ : SL(2, ZMod p)) {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {g : SL(2, ZMod p)} (hg : g ∈ matrixZmodFinsetDef_7 J) :
    δ⁻¹ * g * δ ∈ matrixZmodFinsetDef_7 ((δ⁻¹ : SL(2, ZMod p)).1 * J * δ.1) := by
  have hδ : δ.1 * (δ⁻¹ : SL(2, ZMod p)).1 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  unfold matrixZmodFinsetDef_7 at hg ⊢
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  have e1 : (δ⁻¹ : SL(2, ZMod p)).1 * g.1 * δ.1 * ((δ⁻¹ : SL(2, ZMod p)).1 * J * δ.1) =
      (δ⁻¹ : SL(2, ZMod p)).1 * (g.1 * J) * δ.1 := by
    rw [show (δ⁻¹ : SL(2, ZMod p)).1 * g.1 * δ.1 * ((δ⁻¹ : SL(2, ZMod p)).1 * J * δ.1) =
      (δ⁻¹ : SL(2, ZMod p)).1 * g.1 * (δ.1 * (δ⁻¹ : SL(2, ZMod p)).1) * J * δ.1 by
        simp only [Matrix.mul_assoc], hδ, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  have e2 : (δ⁻¹ : SL(2, ZMod p)).1 * J * δ.1 * ((δ⁻¹ : SL(2, ZMod p)).1 * g.1 * δ.1) =
      (δ⁻¹ : SL(2, ZMod p)).1 * (J * g.1) * δ.1 := by
    rw [show (δ⁻¹ : SL(2, ZMod p)).1 * J * δ.1 * ((δ⁻¹ : SL(2, ZMod p)).1 * g.1 * δ.1) =
      (δ⁻¹ : SL(2, ZMod p)).1 * J * (δ.1 * (δ⁻¹ : SL(2, ZMod p)).1) * g.1 * δ.1 by
        simp only [Matrix.mul_assoc], hδ, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  rw [e1, e2]
  rcases hg with h | h
  · exact Or.inl (by rw [h])
  · exact Or.inr (by rw [h, Matrix.mul_neg, Matrix.neg_mul])

theorem sum_eq_of_matrix_zmod_lem_2 (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (h : SL(2, ZMod p)) {ι : Type*} (t : Finset ι) (f : ι → (Fin 3 → ZMod p) → ℂ)
    (x : Fin 3 → ZMod p) :
    aux_sym_9481 ρ h (fun y => ∑ i ∈ t, f i y) x = ∑ i ∈ t, aux_sym_9481 ρ h (f i) x := by
  unfold aux_sym_9481
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

end AuxNs3019.PolyMatrixNs32
