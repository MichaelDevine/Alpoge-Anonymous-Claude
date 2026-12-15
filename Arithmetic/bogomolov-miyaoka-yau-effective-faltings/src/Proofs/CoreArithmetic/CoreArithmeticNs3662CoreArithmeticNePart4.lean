import Proofs.CombinatoricsGraph.CoreArithmeticNs3662DenseContAbsLe

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662

open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {S : MatrixLinearNs2202 L} {t : Ω}

variable (Ω) in
def CoreArithmeticNs3360.o (V : CoreArithmeticNs3360 F S) (i : S.ι) (P : Place L (S.K i)) (a : F) : ℤ :=
  P.nat_deg_exists_lem (V.red i (Classical.epsilon (fun c : Ω => V.v i (c • a) = 1) • a))

namespace CoreArithmeticNs1792
variable {b : ArtinGaloisDefsNs6 L t} {V : CoreArithmeticNs3360 F S} (h : CoreArithmeticNs1792 b.1 V) (hC : LinearRecurrenceNs64) (hR : ArtinGaloisStruct332 L t)
include h

include hR in
theorem core_arithmetic_ne_zero_lem_562 {i : S.ι} {e : Ω} (he : b.1 e = 1) {a : F} (ha : V.v i a ≤ 1) :
    ∃ l : L, l ≠ 0 ∧ b.1 (e - algebraMap L Ω l) < 1 ∧ V.red i (e • a) = algebraMap L (S.K i) l * V.red i a := by
  obtain ⟨l, hl⟩ := hR.residue b e he.le
  refine ⟨l, ?_, hl, ?_⟩
  · rintro rfl
    simp [he] at hl
  · rw [Algebra.smul_def, h.zmod_le_lem_74 i _ _ ((h.ext i e).trans he).le ha, h.core_arithmetic_eq_lem_18132 (b.artin_galois_exists_lem_4 l) hl]

theorem core_arithmetic_lt_of_matrix_lem {i : S.ι} (hg : ∀ f, ∃ c, V.v i f = b.1 c) {a : F} (ha : a ≠ 0) :
    ∃ c : Ω, c ≠ 0 ∧ V.v i (c • a) = 1 := by
  obtain ⟨c, hc⟩ := hg a
  have h0 : b.1 c ≠ 0 := hc ▸ (map_ne_zero _).mpr ha
  exact ⟨c⁻¹, inv_ne_zero ((map_ne_zero _).mp h0), by rw [h.core_arithmetic_le_lem_834, hc, map_inv₀, inv_mul_cancel₀ h0]⟩

include hC hR

theorem core_arithmetic_eq_lem_23322 {i : S.ι} (P : Place L (S.K i)) {a : F} {c c' : Ω} (hc : V.v i (c • a) = 1)
    (hc' : V.v i (c' • a) = 1) : P.nat_deg_exists_lem (V.red i (c • a)) = P.nat_deg_exists_lem (V.red i (c' • a)) := by
  have h0 : c' ≠ 0 := by
    rintro rfl
    simp at hc'
  have e : c • a = (c / c') • c' • a := by rw [smul_smul, div_mul_cancel₀ _ h0]
  have he : b.1 (c / c') = 1 := by rwa [e, h.core_arithmetic_le_lem_834, hc', mul_one] at hc
  obtain ⟨l, hl, -, hr⟩ := h.core_arithmetic_ne_zero_lem_562 hR he hc'.le
  rw [e, hr, P.matrix_linear_eq_lem_1704 hC.val_eq_lem_308 hC.val_fld_270 hl]

theorem core_arithmetic_eq_lem_3826 {i : S.ι} (P : Place L (S.K i)) {a : F} {c : Ω} (hc : V.v i (c • a) = 1) :
    V.o Ω i P a = P.nat_deg_exists_lem (V.red i (c • a)) :=
  h.core_arithmetic_eq_lem_23322 hC hR P (Classical.epsilon_spec (p := fun c : Ω => V.v i (c • a) = 1) ⟨c, hc⟩) hc

theorem core_arithmetic_eq_lem_10024 {i : S.ι} (P : Place L (S.K i)) {a : F} (ha : V.v i a = 1) : V.o Ω i P a = P.nat_deg_exists_lem (V.red i a) := by
  simpa using h.core_arithmetic_eq_lem_3826 hC hR P (c := 1) (by simpa using ha)

theorem core_arithmetic_eq_zero_lem_750 {i : S.ι} (P : Place L (S.K i)) {e : Ω} (he : e ≠ 0) : V.o Ω i P (algebraMap Ω F e) = 0 := by
  have e1 : e⁻¹ • algebraMap Ω F e = 1 := by rw [Algebra.smul_def, ← map_mul, inv_mul_cancel₀ he, map_one]
  rw [h.core_arithmetic_eq_lem_3826 hC hR P (c := e⁻¹) (by rw [e1, map_one]), e1, h.ideal_iff_lem_106, P.artin_galois_eq_zero_lem_10 hC.val_eq_lem_308]

variable {i : S.ι} (hg : ∀ f, ∃ c, V.v i f = b.1 c) (P : Place L (S.K i))
include hg

theorem core_arithmetic_eq_lem_16186 {a a' : F} (ha : a ≠ 0) (ha' : a' ≠ 0) : V.o Ω i P (a * a') = V.o Ω i P a + V.o Ω i P a' := by
  obtain ⟨c, -, hc⟩ := h.core_arithmetic_lt_of_matrix_lem hg ha
  obtain ⟨c', -, hc'⟩ := h.core_arithmetic_lt_of_matrix_lem hg ha'
  have e : (c * c') • (a * a') = (c • a) * (c' • a') := by rw [smul_mul_smul_comm]
  rw [h.core_arithmetic_eq_lem_3826 hC hR P (c := c * c') (by rw [e, map_mul, hc, hc', mul_one]), h.core_arithmetic_eq_lem_3826 hC hR P hc, h.core_arithmetic_eq_lem_3826 hC hR P hc', e,
    h.zmod_le_lem_74 i _ _ hc.le hc'.le,
    hC.val_eq_lem_308 _ _ P _ _ ((h.core_arithmetic_iff_lem_1046 hc.le).mp hc) ((h.core_arithmetic_iff_lem_1046 hc'.le).mp hc')]

theorem core_arithmetic_eq_lem_3088 {a : F} (ha : a ≠ 0) : V.o Ω i P a⁻¹ = -V.o Ω i P a := by
  have h1 := h.core_arithmetic_eq_lem_16186 hC hR hg P ha (inv_ne_zero ha)
  have h2 := h.core_arithmetic_eq_zero_lem_750 hC hR P (one_ne_zero (α := Ω))
  rw [map_one] at h2
  rw [mul_inv_cancel₀ ha, h2] at h1
  omega

theorem core_arithmetic_lt_lem_74 {e : Ω} (he : e ≠ 0) {a : F} (ha : a ≠ 0) : V.o Ω i P (e • a) = V.o Ω i P a := by
  rw [Algebra.smul_def, h.core_arithmetic_eq_lem_16186 hC hR hg P ((map_ne_zero _).mpr he) ha, h.core_arithmetic_eq_zero_lem_750 hC hR P he, zero_add]

theorem core_arithmetic_ne_zero_lem_508 {a a' : F} (hlt : V.v i (a' - a) < V.v i a) : V.o Ω i P a' = V.o Ω i P a := by
  have ha : a ≠ 0 := by
    rintro rfl
    simp at hlt
  obtain ⟨c, hc0, hc⟩ := h.core_arithmetic_lt_of_matrix_lem hg ha
  have h1 : V.v i (c • a' - c • a) < 1 := by
    rw [← smul_sub, ← hc, h.core_arithmetic_le_lem_834, h.core_arithmetic_le_lem_834]
    exact mul_lt_mul_of_pos_left hlt (pos_iff_ne_zero.mpr ((map_ne_zero _).mpr hc0))
  have h2 : V.v i (c • a') = 1 := by
    rw [← hc]
    exact Valuation.map_eq_of_sub_lt _ (hc ▸ h1)
  rw [h.core_arithmetic_eq_lem_3826 hC hR P hc, h.core_arithmetic_eq_lem_3826 hC hR P h2, (h.zmod_iff_lem_40 h2.le hc.le).mpr h1]

end CoreArithmeticNs1792

theorem CoreArithmeticNs2878.sum_le_lem_1498 {b : ArtinGaloisDefsNs6 L t} {M : ComplexAnalyticNs64 Ω F S} (h : CoreArithmeticNs2878 b.1 M) (hC : LinearRecurrenceNs64) (hR : ArtinGaloisStruct332 L t)
    (hg : ∀ i f, ∃ c, M.v i f = b.1 c) (β : S.CoreArithmeticNs3758) {a : F} (ha : a ≠ 0) : M.card_le_of_mvpoly_poly_lem_20 β a =
      M.toCoreArithmeticNs3360.o Ω β.1 β.2 a + if β ∈ S.convexMeasureDef_14 then M.toCoreArithmeticNs3360.o Ω (S.matrix_linear_eq_lem_3368 β).1 (S.matrix_linear_eq_lem_3368 β).2 a else 0 := by
  obtain ⟨c, -, hc⟩ := h.toCoreArithmeticNs1792.core_arithmetic_lt_of_matrix_lem (hg β.1) ha
  obtain ⟨c', -, hc'⟩ := h.toCoreArithmeticNs1792.core_arithmetic_lt_of_matrix_lem (hg (S.matrix_linear_eq_lem_3368 β).1) ha
  rw [h.toCoreArithmeticNs1792.core_arithmetic_eq_lem_3826 hC hR _ hc, h.toCoreArithmeticNs1792.core_arithmetic_eq_lem_3826 hC hR _ hc']
  exact h.slope β a c c' hc hc'

def witt_subspace_eq_zero_lem (p : Place Ω F → Prop) (a : F) : ℤ := ∑ᶠ (x) (_ : p x), x.nat_deg_exists_lem a

theorem sum_mem_lem_710 (p : Place Ω F → Prop) (a : F) (s : Finset (Place Ω F)) (hs : ∀ x, p x → x.nat_deg_exists_lem a ≠ 0 → x ∈ s) :
    witt_subspace_eq_zero_lem p a = ∑ x ∈ s, if p x then x.nat_deg_exists_lem a else 0 := by
  have e : (fun x => ∑ᶠ (_ : p x), x.nat_deg_exists_lem a) = fun x => if p x then x.nat_deg_exists_lem a else 0 := funext fun x => finsum_eq_if
  unfold witt_subspace_eq_zero_lem
  rw [e]
  refine finsum_eq_sum_of_support_subset _ fun x hx => ?_
  by_cases hp : p x
  · exact hs x hp (by simpa [hp] using hx)
  · simp [hp] at hx

theorem core_arithmetic_ne_zero_lem_580 {p : Place Ω F → Prop} {a : F} (h : ∀ x, p x → x.nat_deg_exists_lem a = 0) : witt_subspace_eq_zero_lem p a = 0 := by
  rw [sum_mem_lem_710 p a ∅ fun x hp hx => (hx (h x hp)).elim, Finset.sum_empty]

theorem core_arithmetic_eq_lem_17850 [MatrixLinearNs232 Ω F] (hC : LinearRecurrenceNs64) (p : Place Ω F → Prop) {a a' : F} (ha : a ≠ 0) (ha' : a' ≠ 0) :
    witt_subspace_eq_zero_lem p (a * a') = witt_subspace_eq_zero_lem p a + witt_subspace_eq_zero_lem p a' := by
  let s := (hC.val_fld_6160 Ω F a ha).toFinset ∪ (hC.val_fld_6160 Ω F a' ha').toFinset
  have h1 : ∀ x, x.nat_deg_exists_lem a ≠ 0 → x ∈ s := fun x hx => Finset.mem_union_left _ (by simpa using hx)
  have h2 : ∀ x, x.nat_deg_exists_lem a' ≠ 0 → x ∈ s := fun x hx => Finset.mem_union_right _ (by simpa using hx)
  rw [sum_mem_lem_710 p a s fun x _ => h1 x, sum_mem_lem_710 p a' s fun x _ => h2 x, sum_mem_lem_710 p _ s fun x _ hx => ?_,
    ← Finset.sum_add_distrib]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [hC.val_eq_lem_308 _ _ x _ _ ha ha']
    split_ifs <;> simp
  · rw [hC.val_eq_lem_308 _ _ x _ _ ha ha'] at hx
    by_cases h0 : x.nat_deg_exists_lem a = 0
    · exact h2 x (by omega)
    · exact h1 x h0

theorem core_arithmetic_eq_zero_of_supp_lem (φ : F → ℤ) (hφ : ∀ a a', a ≠ 0 → a' ≠ 0 → φ (a * a') = φ a + φ a') {e : Ω} (he : e ≠ 0)
    {x u : F} (hx : x ≠ 0) (hu : u ≠ 0) (k : ℤ) (m : Ω →₀ ℤ) (h0 : φ (algebraMap Ω F e) = 0) (h1 : k = 0 ∨ φ x = 0)
    (h2 : φ u = 0) (h3 : ∀ ξ ∈ m.support, x - algebraMap Ω F ξ ≠ 0 ∧ φ (x - algebraMap Ω F ξ) = 0) :
    φ (e • (x ^ k * m.prod (fun ξ j => (x - algebraMap Ω F ξ) ^ j) * u)) = 0 := by
  have one : φ 1 = 0 := by
    have := hφ 1 1 one_ne_zero one_ne_zero
    rw [mul_one] at this
    omega
  let A : Submonoid F :=
    { carrier := {a | a ≠ 0 ∧ φ a = 0}
      mul_mem' := fun ha ha' => ⟨mul_ne_zero ha.1 ha'.1, by rw [hφ _ _ ha.1 ha'.1, ha.2, ha'.2, add_zero]⟩
      one_mem' := ⟨one_ne_zero, one⟩ }
  have zp : ∀ a ∈ A, ∀ j : ℤ, a ^ j ∈ A := by
    intro a ha j
    have hi : a⁻¹ ∈ A := ⟨inv_ne_zero ha.1, by
      have := hφ a a⁻¹ ha.1 (inv_ne_zero ha.1)
      rw [mul_inv_cancel₀ ha.1, one, ha.2] at this
      omega⟩
    rcases j with j | j
    · simpa using A.pow_mem ha j
    · simpa [zpow_negSucc, inv_pow] using A.pow_mem hi (j + 1)
  have hk : x ^ k ∈ A := by
    rcases h1 with rfl | h1
    · simpa using A.one_mem
    · exact zp x ⟨hx, h1⟩ k
  rw [Algebra.smul_def]
  exact (A.mul_mem ⟨(map_ne_zero _).mpr he, h0⟩ (A.mul_mem (A.mul_mem hk
    (A.prod_mem fun ξ hξ => zp _ (h3 ξ hξ) _)) ⟨hu, h2⟩)).2

end Arithmetic2.CoreArithmeticNs3662
