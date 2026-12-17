module
public import Proofs.NumberField.NumberFieldMatrixDet50
import Proofs.Matrix.MatrixFinset6
import Proofs.Polynomial.PolyMatrixZmodEqZero
import Proofs.NumberField.NumberFieldFinrankLog40

@[expose] public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open AuxNs3019 Matrix
open scoped MatrixGroups

namespace AuxNs1943

section aux_sym_5890

variable {L : Subfield ℂ} (v : AbsoluteValue L ℝ) (aux_sym_6589 : IsNonarchimedean v)

def aux_decl_438 : Subring L where
  carrier := {a | v a ≤ 1}
  mul_mem' {a b} ha hb := by
    have ha' : v a ≤ 1 := ha
    have hb' : v b ≤ 1 := hb
    show v (a * b) ≤ 1
    rw [map_mul]
    nlinarith [v.nonneg a, v.nonneg b]
  one_mem' := by simp
  add_mem' {a b} ha hb := (aux_sym_6589 a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

def aux_decl_283 : Ideal (aux_decl_438 v aux_sym_6589) where
  carrier := {a | v a < 1}
  add_mem' {a b} ha hb := (aux_sym_6589 a b).trans_lt (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' c a ha := by
    have ha' : v (a : L) < 1 := ha
    show v ((c : L) * a) < 1
    rw [map_mul]
    calc v c * v a ≤ 1 * v a := mul_le_mul_of_nonneg_right c.2 (v.nonneg _)
      _ < 1 := by rwa [one_mul]

theorem aux_lem_28731 : (aux_decl_283 v aux_sym_6589).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h => ?_, fun I x hle hx hxI => ?_⟩
  · have h1 : v ((1 : aux_decl_438 v aux_sym_6589) : L) < 1 := h
    simp at h1
  · have hx1 : v (x : L) = 1 := le_antisymm x.2 (not_lt.mp hx)
    have hx0 : (x : L) ≠ 0 := by
      intro h
      rw [h, map_zero] at hx1
      exact zero_ne_one hx1
    have hinv : (x : L)⁻¹ ∈ aux_decl_438 v aux_sym_6589 := by
      show v (x : L)⁻¹ ≤ 1
      rw [map_inv₀, hx1, inv_one]
    have h1 : (1 : aux_decl_438 v aux_sym_6589) = ⟨(x : L)⁻¹, hinv⟩ * x :=
      Subtype.ext (by simp [hx0])
    rw [h1]
    exact I.mul_mem_left _ hxI

instance : (aux_decl_283 v aux_sym_6589).IsMaximal := aux_lem_28731 v aux_sym_6589

abbrev aux_sym_269 : Type := aux_decl_438 v aux_sym_6589 ⧸ aux_decl_283 v aux_sym_6589

noncomputable instance : Field (aux_sym_269 v aux_sym_6589) := Ideal.Quotient.field _

noncomputable def aux_decl_226 : Subring ℂ := (aux_decl_438 v aux_sym_6589).map L.subtype

theorem aux_lem_384 {z : ℂ} : z ∈ aux_decl_226 v aux_sym_6589 ↔ ∃ a : L, v a ≤ 1 ∧ (a : ℂ) = z := by
  simp only [aux_decl_226, Subring.mem_map]
  rfl

noncomputable def idealRingHomDef_18 : aux_decl_226 v aux_sym_6589 →+* aux_sym_269 v aux_sym_6589 :=
  (Ideal.Quotient.mk (aux_decl_283 v aux_sym_6589)).comp
    ((aux_decl_438 v aux_sym_6589).equivMapOfInjective L.subtype Subtype.val_injective).symm.toRingHom

noncomputable def reduce (z : ℂ) : aux_sym_269 v aux_sym_6589 := by
  classical
  exact if h : z ∈ aux_decl_226 v aux_sym_6589 then idealRingHomDef_18 v aux_sym_6589 ⟨z, h⟩ else 0

theorem aux_eq_lem_542 {z : ℂ} (h : z ∈ aux_decl_226 v aux_sym_6589) : reduce v aux_sym_6589 z = idealRingHomDef_18 v aux_sym_6589 ⟨z, h⟩ := by
  simp [reduce, h]

theorem aux_eq_lem_16068 {z w : ℂ} (hz : z ∈ aux_decl_226 v aux_sym_6589) (hw : w ∈ aux_decl_226 v aux_sym_6589) :
    reduce v aux_sym_6589 (z + w) = reduce v aux_sym_6589 z + reduce v aux_sym_6589 w := by
  rw [aux_eq_lem_542 v aux_sym_6589 (add_mem hz hw), aux_eq_lem_542 v aux_sym_6589 hz, aux_eq_lem_542 v aux_sym_6589 hw, ← map_add]
  rfl

theorem aux_lem_17956 {z w : ℂ} (hz : z ∈ aux_decl_226 v aux_sym_6589) (hw : w ∈ aux_decl_226 v aux_sym_6589) :
    reduce v aux_sym_6589 (z * w) = reduce v aux_sym_6589 z * reduce v aux_sym_6589 w := by
  rw [aux_eq_lem_542 v aux_sym_6589 (mul_mem hz hw), aux_eq_lem_542 v aux_sym_6589 hz, aux_eq_lem_542 v aux_sym_6589 hw, ← map_mul]
  rfl

theorem aux_eq_lem_12068 : reduce v aux_sym_6589 1 = 1 := by
  rw [aux_eq_lem_542 v aux_sym_6589 (one_mem _), ← map_one (idealRingHomDef_18 v aux_sym_6589)]
  rfl

theorem aux_eq_zero_lem_559 : reduce v aux_sym_6589 0 = 0 := by
  rw [aux_eq_lem_542 v aux_sym_6589 (zero_mem _), ← map_zero (idealRingHomDef_18 v aux_sym_6589)]
  rfl

theorem complex_eq_lem_88 (m : ℕ) : reduce v aux_sym_6589 (m : ℂ) = m := by
  rw [aux_eq_lem_542 v aux_sym_6589 (natCast_mem _ m), ← map_natCast (idealRingHomDef_18 v aux_sym_6589) m]
  rfl

theorem sum_eq_of_finset_lem_125 {ι : Type*} (t : Finset ι) (f : ι → ℂ) (h : ∀ i ∈ t, f i ∈ aux_decl_226 v aux_sym_6589) :
    reduce v aux_sym_6589 (∑ i ∈ t, f i) = ∑ i ∈ t, reduce v aux_sym_6589 (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [aux_eq_zero_lem_559]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      aux_eq_lem_16068 v aux_sym_6589 (h a (Finset.mem_insert_self a t))
        (sum_mem fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

theorem aux_lem_25203 {a : L} (ha : v a ≤ 1) :
    reduce v aux_sym_6589 (a : ℂ) = Ideal.Quotient.mk (aux_decl_283 v aux_sym_6589) ⟨a, ha⟩ := by
  have hm : (a : ℂ) ∈ aux_decl_226 v aux_sym_6589 := (aux_lem_384 v aux_sym_6589).2 ⟨a, ha, rfl⟩
  rw [aux_eq_lem_542 v aux_sym_6589 hm]
  have he : ((aux_decl_438 v aux_sym_6589).equivMapOfInjective L.subtype Subtype.val_injective).symm ⟨(a : ℂ), hm⟩ =
      ⟨a, ha⟩ := by
    rw [RingEquiv.symm_apply_eq]
    rfl
  change Ideal.Quotient.mk _
    (((aux_decl_438 v aux_sym_6589).equivMapOfInjective L.subtype Subtype.val_injective).symm ⟨(a : ℂ), hm⟩) = _
  rw [he]

theorem aux_ne_zero_lem_903 {a : L} (ha : v a = 1) : reduce v aux_sym_6589 (a : ℂ) ≠ 0 := by
  rw [aux_lem_25203 v aux_sym_6589 ha.le, Ne, Ideal.Quotient.eq_zero_iff_mem]
  intro h
  have h1 : v a < 1 := h
  rw [ha] at h1
  exact lt_irrefl _ h1

theorem complex_eq_lem_377 {z : ℂ} (hz : z ∈ aux_decl_226 v aux_sym_6589) (h : reduce v aux_sym_6589 z ≠ 0) :
    ∃ a : L, (a : ℂ) = z ∧ v a = 1 := by
  obtain ⟨a, ha, rfl⟩ := (aux_lem_384 v aux_sym_6589).1 hz
  refine ⟨a, rfl, le_antisymm ha (not_lt.mp fun hlt => h ?_)⟩
  rw [aux_lem_25203 v aux_sym_6589 ha, Ideal.Quotient.eq_zero_iff_mem]
  exact hlt

end aux_sym_5890

section h_step_6800

variable {p : ℕ} [Fact p.Prime]

theorem eq_of_zmod_lem_7 (s t : ZMod p) : zmodComplexDef_9 (s + t) = zmodComplexDef_9 s * zmodComplexDef_9 t := by
  simp only [zmodComplexDef_9, mul_add, AddChar.map_add_eq_mul]

theorem zmod_eq_lem_132 : zmodComplexDef_9 (0 : ZMod p) = 1 := by
  simp [zmodComplexDef_9]

theorem complex_eq_of_subfield_zmod_lem {L : Subfield ℂ} (v : AbsoluteValue L ℝ)
    (hζ : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L) (t : ZMod p) :
    ∃ a : L, (a : ℂ) = zmodComplexDef_9 t ∧ v a = 1 := by
  set ζ : L := ⟨_, hζ⟩ with h_step_35449
  have aux_sym_5406 : ζ ^ p = 1 := by
    apply Subtype.ext
    simp only [h_step_35449, SubmonoidClass.coe_pow, OneMemClass.coe_one]
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self, AddChar.map_zero_eq_one]
  have hv1 : v ζ = 1 := by
    have h : v ζ ^ p = 1 := by rw [← map_pow, aux_sym_5406, map_one]
    exact (pow_eq_one_iff_of_nonneg (v.nonneg _) (Fact.out : p.Prime).ne_zero).1 h
  refine ⟨ζ ^ ((48 : ZMod p)⁻¹ * t).val, ?_, by rw [map_pow, hv1, one_pow]⟩
  simp only [h_step_35449, SubmonoidClass.coe_pow, zmodComplexDef_9]
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

theorem zmod_sum_eq_zero_lem_2 (h_step_17377 : (48 : ZMod p) ≠ 0) : ∑ t : ZMod p, zmodComplexDef_9 t = 0 := by
  have aux_sym_8036 : (ZMod.stdAddChar (N := p)).mulShift (48 : ZMod p)⁻¹ ≠ 1 :=
    ZMod.isPrimitive_stdAddChar p (inv_ne_zero h_step_17377)
  simpa [AddChar.mulShift_apply, zmodComplexDef_9] using AddChar.sum_eq_zero_of_ne_one aux_sym_8036

end h_step_6800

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

theorem eq_of_zmod_lem_166 {p : ℕ} (hp : 13 ≤ p) {n : ℕ} {w w' : Fin 3 → ℤ} (hw : w ∈ finsetDef_107 n)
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

theorem aux_sym_4954 {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : complexExpSumDef_7 n κ) {w : Fin 3 → ℤ}
    (hw : w ∈ finsetDef_107 n) : κ w = 1 ∨ κ w = -1 := by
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

theorem zmod_complex_eq_of_prime_lem_5 {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : n ≤ 19) {κ : (Fin 3 → ℤ) → ℤ}
    (hκ : complexExpSumDef_7 n κ) (x : Fin 3 → ZMod p) :
    zmodSumDef_3 n κ x = ∑ w ∈ finsetDef_107 n, if (fun i => (w i : ZMod p)) = x then (κ w : ℂ) else 0 := by
  classical
  unfold zmodSumDef_3
  have aux_sym_7472 : ∀ w : Fin 3 → ℤ, (∑ᶠ (_ : w ⬝ᵥ w = 2 * n ∧ (fun i => (w i : ZMod p)) = x), (κ w : ℂ)) =
      if w ⬝ᵥ w = 2 * n ∧ (fun i => (w i : ZMod p)) = x then (κ w : ℂ) else 0 := fun w => finsum_eq_if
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
    have aux_sym_8036 : κ w ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast h_step_49592)
    rw [h] at aux_sym_8036
    by_contra aux_sym_10106
    exact aux_sym_8036 (ite_eq_right_iff.2 fun hc => absurd hc.1 aux_sym_10106)

section Cube

variable {p : ℕ} [Fact p.Prime] {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ}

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
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hC]; exact ite_eq_right_iff.2 fun h => absurd h hi),
      zero_mul]

theorem eq_of_zmod_complex_lem_11 (φ : (Fin 3 → ZMod p) → ℂ) : aux_sym_9481 ρ 1 φ = φ := by
  classical
  funext x
  unfold aux_sym_9481
  rw [map_one, Finset.sum_eq_single x (fun y _ hy => ?_) (by simp)]
  · simp [Matrix.one_apply_eq]
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra h
      push Not at h
      exact hy (funext h).symm
    rw [Finset.prod_eq_zero (Finset.mem_univ i)
      (show (1 : Matrix (ZMod p) (ZMod p) ℂ) (x i) (y i) = 0 from Matrix.one_apply_ne hi), zero_mul]

theorem ne_zero_of_zmod_lem_18 (hρ : matrixZmodComplexDef_7 ρ) {g : SL(2, ZMod p)} (hg : g 1 0 ≠ 0) : ρ g 0 0 ≠ 0 := by
  obtain ⟨C, hC⟩ := hρ.2.2.1 g hg
  intro h0
  have aux_sym_9176 : C = 0 := by rw [← h0, hC]; simp [zmod_eq_lem_132]
  have hz : ρ g = 0 := by
    ext x y
    rw [hC, aux_sym_9176, zero_mul, Matrix.zero_apply]
  have h1 := hρ.1 g
  rw [hz, zero_mul] at h1
  exact zero_ne_one h1

end Cube

section PolyMatrixNs13

variable {p : ℕ} [Fact p.Prime]

theorem aux_ne_zero_lem_18 {m : ℕ} (h0 : 0 < m) (hm : m < p) : (m : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => absurd (Nat.le_of_dvd h0 h) (by omega)

theorem ne_zero_of_matrix_trace_lem (hp : 5 ≤ p) {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (aux_sym_6778 : J.trace = 0)
    (h_step_42554 : J 1 0 ≠ 0) : ∃ g ∈ matrixZmodFinsetDef_7 J, g 1 0 ≠ 0 := by
  classical
  have h_step_11541 : J 1 1 = -J 0 0 := by
    rw [Matrix.trace_fin_two] at aux_sym_6778
    linear_combination aux_sym_6778
  set d : ZMod p := -J 0 0 ^ 2 - J 0 1 * J 1 0 with hd
  have h2 : (2 : ZMod p) ≠ 0 := by exact_mod_cast aux_ne_zero_lem_18 (p := p) (m := 2) (by omega) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by exact_mod_cast aux_ne_zero_lem_18 (p := p) (m := 3) (by omega) (by omega)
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
    show M * J = J * M
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two, h_step_11541] <;> ring
  · show N⁻¹ * (2 * a * J 1 0) ≠ 0
    exact mul_ne_zero (inv_ne_zero hN) (mul_ne_zero (mul_ne_zero h2 ha) h_step_42554)

theorem aux_lem_82 (hp : p ≠ 2) {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (aux_sym_6778 : J.trace = 0)
    (aux_sym_6395 : J.det ≠ 0) (h_step_42554 : J 1 0 ≠ 0) {R : Finset SL(2, ZMod p)} (hR : R ⊆ matrixZmodFinsetDef_7 J) :
    (R.filter fun g => g 1 0 = 0).card ≤ 4 := by
  classical
  refine le_trans (Finset.card_le_card ?_)
    (aux_lem_16015 p hp J aux_sym_6778 aux_sym_6395 h_step_42554 0 0 1 (by simp))
  intro g hg
  rw [Finset.mem_filter] at hg ⊢
  exact ⟨hR hg.1, by simp [hg.2]⟩

end PolyMatrixNs13

section Character

variable {L : Subfield ℂ} (v : AbsoluteValue L ℝ) (aux_sym_6589 : IsNonarchimedean v) {p : ℕ} [Fact p.Prime]

theorem mem_of_zmod_lem_17 (hζ : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L) (t : ZMod p) :
    zmodComplexDef_9 t ∈ aux_decl_226 v aux_sym_6589 := by
  obtain ⟨a, ha, h1⟩ := complex_eq_of_subfield_zmod_lem v hζ t
  exact (aux_lem_384 v aux_sym_6589).2 ⟨a, h1.le, ha⟩

noncomputable def auxDef_11422 (hζ : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L) :
    AddChar (ZMod p) (aux_sym_269 v aux_sym_6589) where
  toFun t := reduce v aux_sym_6589 (zmodComplexDef_9 t)
  map_zero_eq_one' := by rw [zmod_eq_lem_132, aux_eq_lem_12068]
  map_add_eq_mul' a b := by
    rw [eq_of_zmod_lem_7, aux_lem_17956 v aux_sym_6589 (mem_of_zmod_lem_17 v aux_sym_6589 hζ a) (mem_of_zmod_lem_17 v aux_sym_6589 hζ b)]

theorem eq_of_zmod_complex_lem_9 (hζ : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L) (t : ZMod p) :
    auxDef_11422 v aux_sym_6589 hζ t = reduce v aux_sym_6589 (zmodComplexDef_9 t) := rfl

end Character

end AuxNs1943

open AuxNs1943 in
theorem aux_lem_14766 : AuxNs1943 := by
  intro h_step_34044 h_step_43318 p n s k _ κ ρ J R h L v h_step_44698 hθ hκ hρ aux_sym_6778 aux_sym_6395 h_step_42554 hR aux_sym_6589 hζ h_step_40064
  classical
  have hp : 100 ≤ p := by
    have h1 := AuxNs3019.AuxNs6203.aux_le_lem_5736 h_step_44698
    have h2 : (100 : ℝ) ≤ 2 ^ 200 := by norm_num
    exact_mod_cast h2.trans h1
  have hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19 := hθ.1
  have h_step_8955 : n ≤ 19 := by omega
  have h_step_17377 : (48 : ZMod p) ≠ 0 := by
    exact_mod_cast aux_ne_zero_lem_18 (p := p) (m := 48) (by omega) (by omega)
  have hE : ∀ g x y, ρ g x y ∈ aux_decl_226 v aux_sym_6589 := fun g x y => by
    obtain ⟨a, ha, hle, -⟩ := h_step_43318 p ρ L v (by omega) hρ aux_sym_6589 hζ h_step_40064 g x y
    exact (aux_lem_384 v aux_sym_6589).2 ⟨a, hle, ha⟩
  have h_step_28534 : ∀ t : ZMod p, zmodComplexDef_9 t ∈ aux_decl_226 v aux_sym_6589 := mem_of_zmod_lem_17 v aux_sym_6589 hζ
  have h_step_32201 : ∀ g (φ : (Fin 3 → ZMod p) → ℂ), (∀ y, φ y ∈ aux_decl_226 v aux_sym_6589) →
      ∀ x, aux_sym_9481 ρ g φ x ∈ aux_decl_226 v aux_sym_6589 :=
    fun g φ hφ x => sum_mem fun y _ => mul_mem (prod_mem fun i _ => hE g _ _) (hφ y)
  set e : (Fin 3 → ZMod p) → ℂ := zmodSumDef_3 (p := p) n κ with he
  set V : Finset (Fin 3 → ZMod p) := (finsetDef_107 n).image fun w i => (w i : ZMod p)
  have h_step_28032 : ∀ x, e x ∈ aux_decl_226 v aux_sym_6589 := fun x => by
    rw [he, zmod_complex_eq_of_prime_lem_5 h_step_8955 hκ x]
    exact sum_mem fun w _ => by split_ifs; exacts [intCast_mem _ _, zero_mem _]
  have h_step_11756 : ∀ x ∉ V, e x = 0 := fun x hx => by
    rw [he, zmod_complex_eq_of_prime_lem_5 h_step_8955 hκ x]
    exact Finset.sum_eq_zero fun w hw =>
      ite_eq_right_iff.2 fun hwx => absurd (Finset.mem_image.2 ⟨w, hw, hwx⟩) hx
  have h_step_37747 : ∀ x ∈ V, ∃ a : L, (a : ℂ) = e x ∧ v a = 1 := fun x hx => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hx
    rw [he, zmod_complex_eq_of_prime_lem_5 h_step_8955 hκ, Finset.sum_eq_single w]
    · refine ⟨(κ w : L), by simp, ?_⟩
      rcases aux_sym_4954 hκ hw with h1 | h1 <;> simp [h1]
    · intro w' hw' aux_sym_8036
      exact ite_eq_right_iff.2 fun hc => absurd (eq_of_zmod_lem_166 (by omega) hw' hw hc) aux_sym_8036
    · intro hw'
      exact absurd hw hw'
  have h_step_33802 : V.card ≤ 36 := Finset.card_image_le.trans (card_le_lem_109 hn).1
  have h_step_30291 : V.Nonempty := (Finset.card_pos.1 (card_le_lem_109 hn).2).image _
  set ν : ZMod p := 2 * n
  have h_step_17130 : ∀ y ∈ V, y ⬝ᵥ y = ν := fun y hy => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hy
    have h1 := congrArg (Int.cast : ℤ → ZMod p) (aux_iff_lem_931.1 hw).2.1
    push_cast at h1
    simp only [dotProduct, Fin.sum_univ_three]
    exact h1
  have hν : ν ≠ 0 := by
    have h1 := aux_ne_zero_lem_18 (p := p) (m := 2 * n) (by omega) (by omega)
    push_cast at h1
    exact h1
  set ψ := auxDef_11422 v aux_sym_6589 hζ with h_step_40154
  have hψ : ψ ≠ 1 := by
    intro h1
    have aux_sym_3246 : ∀ t, reduce v aux_sym_6589 (zmodComplexDef_9 t) = 1 := fun t => by
      rw [← eq_of_zmod_complex_lem_9 v aux_sym_6589 hζ, ← h_step_40154, h1, AddChar.one_apply]
    have hsum := congrArg (reduce v aux_sym_6589) (zmod_sum_eq_zero_lem_2 h_step_17377)
    rw [sum_eq_of_finset_lem_125 v aux_sym_6589 _ _ fun t _ => h_step_28534 t, aux_eq_zero_lem_559] at hsum
    simp only [aux_sym_3246, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one] at hsum
    have hp0 := aux_ne_zero_lem_903 v aux_sym_6589 (h_step_40064 (p : L) (by simp))
    rw [show (((p : L)) : ℂ) = (p : ℂ) by simp, complex_eq_lem_88] at hp0
    exact hp0 hsum
  set s' := R.filter fun g => g 1 0 ≠ 0 with h_step_2211
  set Z := ((R.filter fun g => g 1 0 = 0) ×ˢ V).image fun q => (q.1 0 0)⁻¹ • q.2
  have aux_sym_5944 : Z.card ≤ 200 := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product]
    have h4 := aux_lem_82 (by omega) aux_sym_6778 aux_sym_6395 h_step_42554 hR.1
    nlinarith
  have h_step_47886 : s'.Nonempty := by
    obtain ⟨g, hg, hg10⟩ := ne_zero_of_matrix_trace_lem (by omega) aux_sym_6778 h_step_42554
    rcases hR.2.1 g hg with h_step_52882 | h_step_52882
    · exact ⟨g, Finset.mem_filter.2 ⟨h_step_52882, hg10⟩⟩
    · refine ⟨-g, Finset.mem_filter.2 ⟨h_step_52882, ?_⟩⟩
      simpa [Matrix.SpecialLinearGroup.coe_neg] using hg10
  have h_step_48218 : ∀ g ∈ s', g 1 0 ≠ 0 ∧ -g ∉ s' := fun g hg => by
    rw [Finset.mem_filter] at hg
    exact ⟨hg.2, fun hng => hR.2.2 g hg.1 (Finset.mem_filter.1 hng).1⟩
  set c : SL(2, ZMod p) → (Fin 3 → ZMod p) → aux_sym_269 v aux_sym_6589 :=
    fun g y => reduce v aux_sym_6589 (ρ g 0 0 ^ 3 * zmodComplexDef_9 (g 1 1 * ν / g 1 0) * e y)
  have hc : ∀ g ∈ s', ∀ y ∈ V, c g y ≠ 0 := fun g hg y hy => by
    have hg10 := (Finset.mem_filter.1 hg).2
    obtain ⟨a₁, ha₁, hv₁⟩ : ∃ a : L, (a : ℂ) = ρ g 0 0 ∧ v a = 1 := by
      obtain ⟨a, ha, -, h1⟩ := h_step_43318 p ρ L v (by omega) hρ aux_sym_6589 hζ h_step_40064 g 0 0
      exact ⟨a, ha, h1 (ne_zero_of_zmod_lem_18 hρ hg10)⟩
    obtain ⟨a₂, ha₂, hv₂⟩ := complex_eq_of_subfield_zmod_lem v hζ (g 1 1 * ν / g 1 0)
    obtain ⟨a₃, ha₃, aux_sym_8314⟩ := h_step_37747 y hy
    have hmul : ((a₁ ^ 3 * a₂ * a₃ : L) : ℂ) = ρ g 0 0 ^ 3 * zmodComplexDef_9 (g 1 1 * ν / g 1 0) * e y := by
      simp [ha₁, ha₂, ha₃]
    have hvm : v (a₁ ^ 3 * a₂ * a₃) = 1 := by
      rw [map_mul, map_mul, map_pow, hv₁, hv₂, aux_sym_8314]
      norm_num
    have := aux_ne_zero_lem_903 v aux_sym_6589 hvm
    rwa [hmul] at this
  obtain ⟨x, h_step_48475, hx⟩ := h_step_34044 p (aux_sym_269 v aux_sym_6589) ψ J s' V Z ν c hψ h_step_44698 aux_sym_6778 aux_sym_6395 h_step_42554
    ((Finset.filter_subset _ _).trans hR.1) h_step_47886 h_step_48218 h_step_30291 h_step_33802 hν h_step_17130 aux_sym_5944 hc
  set u := matrixZmodComplexDef_15 ρ R e with h_step_37092
  have h_step_28086 : ∀ y, u y ∈ aux_decl_226 v aux_sym_6589 := fun y => by
    rw [h_step_37092, matrixZmodComplexDef_15, Finset.sum_apply]
    exact sum_mem fun g _ => h_step_32201 g e h_step_28032 y
  have h_step_54074 : reduce v aux_sym_6589 (u x) ≠ 0 := by
    have hsplit : u x = ∑ g ∈ s', aux_sym_9481 ρ g e x := by
      rw [h_step_37092, matrixZmodComplexDef_15, Finset.sum_apply, h_step_2211, Finset.sum_filter_of_ne]
      intro g hg aux_sym_8036 hg10
      apply aux_sym_8036
      refine eq_zero_of_zmod_complex_lem hρ hg10 e x (h_step_11756 _ fun hmem => h_step_48475 ?_)
      have h_step_43954 : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
        have h1 := g.2
        rwa [Matrix.det_fin_two] at h1
      have h_step_44196 : g 0 0 ≠ 0 := by
        intro h0
        rw [h0, hg10] at h_step_43954
        simp at h_step_43954
      refine Finset.mem_image.2 ⟨(g, fun i => g 0 0 * x i),
        Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hg, hg10⟩, hmem⟩, ?_⟩
      funext i
      simp [← mul_assoc, inv_mul_cancel₀ h_step_44196]
    have hA : ∀ g y, ρ g 0 0 ^ 3 * zmodComplexDef_9 (g 1 1 * ν / g 1 0) * e y ∈ aux_decl_226 v aux_sym_6589 :=
      fun g y => mul_mem (mul_mem (pow_mem (hE g 0 0) 3) (h_step_28534 _)) (h_step_28032 y)
    rw [hsplit, Finset.sum_congr rfl fun g hg =>
      sum_eq_of_zmod_complex_lem_2 hρ (Finset.mem_filter.1 hg).2 V ν e h_step_11756 h_step_17130 x,
      sum_eq_of_finset_lem_125 v aux_sym_6589 _ _ fun g _ => sum_mem fun y _ => mul_mem (hA g y) (h_step_28534 _)]
    convert hx using 1
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [sum_eq_of_finset_lem_125 v aux_sym_6589 _ _ fun y _ => mul_mem (hA g y) (h_step_28534 _)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [aux_lem_17956 v aux_sym_6589 (hA g y) (h_step_28534 _)]
    rfl
  have h_step_17676 : ∀ y, aux_sym_9481 ρ h u y ∈ aux_decl_226 v aux_sym_6589 := h_step_32201 h u h_step_28086
  refine ⟨fun y => ?_, ?_⟩
  · obtain ⟨a, ha, h1⟩ := (aux_lem_384 v aux_sym_6589).1 (h_step_17676 y)
    exact ⟨a, h1, ha⟩
  · by_contra hno
    push Not at hno
    have aux_sym_6647 : ∀ y, reduce v aux_sym_6589 (aux_sym_9481 ρ h u y) = 0 := fun y => by
      by_contra hy
      obtain ⟨a, ha, h1⟩ := complex_eq_lem_377 v aux_sym_6589 (h_step_17676 y) hy
      exact hno y a ha h1
    have h_step_14939 : u x = aux_sym_9481 ρ h⁻¹ (aux_sym_9481 ρ h u) x := by
      rw [← aux_lem_9181, inv_mul_cancel, eq_of_zmod_complex_lem_11]
    apply h_step_54074
    rw [h_step_14939]
    show reduce v aux_sym_6589 (∑ y, (∏ i, ρ h⁻¹ (x i) (y i)) * aux_sym_9481 ρ h u y) = 0
    rw [sum_eq_of_finset_lem_125 v aux_sym_6589 _ _ fun y _ => mul_mem (prod_mem fun i _ => hE _ _ _) (h_step_17676 y)]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [aux_lem_17956 v aux_sym_6589 (prod_mem fun i _ => hE _ _ _) (h_step_17676 y), aux_sym_6647 y, mul_zero]

end aux_sym_5167.AuxNs105.aux_sym_66
