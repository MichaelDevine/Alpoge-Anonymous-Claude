import Proofs.Valuation.ValuationAlgHomNnrealNeZero

noncomputable section

namespace aux_sym_5167.AuxNs6291

open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {S : AuxNs5357 L} {t : Ω}

variable (Ω) in
def AuxStruct285.o (V : AuxStruct285 F S) (i : S.ι) (P : aux_sym_9762 L (S.K i)) (a : F) : ℤ :=
  P.aux_sym_61 (V.red i (Classical.epsilon (fun c : Ω => V.v i (c • a) = 1) • a))

namespace AuxStruct159
variable {b : aux_sym_3292 L t} {V : AuxStruct285 F S} (h : AuxStruct159 b.1 V) (hC : AuxNs2638) (hR : GaloisFinrankAlgHomStruct L t)
include h

include hR in
theorem alg_hom_ne_zero_lem_35 {i : S.ι} {e : Ω} (he : b.1 e = 1) {a : F} (ha : V.v i a ≤ 1) :
    ∃ l : L, l ≠ 0 ∧ b.1 (e - algebraMap L Ω l) < 1 ∧ V.red i (e • a) = algebraMap L (S.K i) l * V.red i a := by
  obtain ⟨l, hl⟩ := hR.residue b e he.le
  refine ⟨l, ?_, hl, ?_⟩
  · rintro rfl
    simp [he] at hl
  · rw [Algebra.smul_def, h.aux_sym_6601 i _ _ ((h.ext i e).trans he).le ha, h.alg_hom_eq_lem_282 (b.alg_hom_le_lem l) hl]

theorem aux_lem_4866 {i : S.ι} (hg : ∀ f, ∃ c, V.v i f = b.1 c) {a : F} (ha : a ≠ 0) :
    ∃ c : Ω, c ≠ 0 ∧ V.v i (c • a) = 1 := by
  obtain ⟨c, hc⟩ := hg a
  have h0 : b.1 c ≠ 0 := hc ▸ (map_ne_zero _).mpr ha
  exact ⟨c⁻¹, inv_ne_zero ((map_ne_zero _).mp h0), by rw [h.aux_eq_lem_1998, hc, map_inv₀, inv_mul_cancel₀ h0]⟩

include hC hR

theorem aux_eq_lem_15072 {i : S.ι} (P : aux_sym_9762 L (S.K i)) {a : F} {c c' : Ω} (hc : V.v i (c • a) = 1)
    (hc' : V.v i (c' • a) = 1) : P.aux_sym_61 (V.red i (c • a)) = P.aux_sym_61 (V.red i (c' • a)) := by
  have h0 : c' ≠ 0 := by
    rintro rfl
    simp at hc'
  have e : c • a = (c / c') • c' • a := by rw [smul_smul, div_mul_cancel₀ _ h0]
  have he : b.1 (c / c') = 1 := by rwa [e, h.aux_eq_lem_1998, hc', mul_one] at hc
  obtain ⟨l, hl, -, hr⟩ := h.alg_hom_ne_zero_lem_35 hR he hc'.le
  rw [e, hr, P.alg_hom_eq_lem_51 hC.aux_sym_7194 hC.fld_124 hl]

theorem aux_sym_1826 {i : S.ι} (P : aux_sym_9762 L (S.K i)) {a : F} {c : Ω} (hc : V.v i (c • a) = 1) :
    V.o Ω i P a = P.aux_sym_61 (V.red i (c • a)) :=
  h.aux_eq_lem_15072 hC hR P (Classical.epsilon_spec (p := fun c : Ω => V.v i (c • a) = 1) ⟨c, hc⟩) hc

theorem aux_eq_lem_6448 {i : S.ι} (P : aux_sym_9762 L (S.K i)) {a : F} (ha : V.v i a = 1) : V.o Ω i P a = P.aux_sym_61 (V.red i a) := by
  simpa using h.aux_sym_1826 hC hR P (c := 1) (by simpa using ha)

theorem alg_hom_eq_zero_lem_26 {i : S.ι} (P : aux_sym_9762 L (S.K i)) {e : Ω} (he : e ≠ 0) : V.o Ω i P (algebraMap Ω F e) = 0 := by
  have e1 : e⁻¹ • algebraMap Ω F e = 1 := by rw [Algebra.smul_def, ← map_mul, inv_mul_cancel₀ he, map_one]
  rw [h.aux_sym_1826 hC hR P (c := e⁻¹) (by rw [e1, map_one]), e1, h.aux_lem_22769, P.aux_lem_603 hC.aux_sym_7194]

variable {i : S.ι} (hg : ∀ f, ∃ c, V.v i f = b.1 c) (P : aux_sym_9762 L (S.K i))
include hg

theorem aux_eq_lem_10451 {a a' : F} (ha : a ≠ 0) (ha' : a' ≠ 0) : V.o Ω i P (a * a') = V.o Ω i P a + V.o Ω i P a' := by
  obtain ⟨c, -, hc⟩ := h.aux_lem_4866 hg ha
  obtain ⟨c', -, hc'⟩ := h.aux_lem_4866 hg ha'
  have e : (c * c') • (a * a') = (c • a) * (c' • a') := by rw [smul_mul_smul_comm]
  rw [h.aux_sym_1826 hC hR P (c := c * c') (by rw [e, map_mul, hc, hc', mul_one]), h.aux_sym_1826 hC hR P hc, h.aux_sym_1826 hC hR P hc', e,
    h.aux_sym_6601 i _ _ hc.le hc'.le,
    hC.aux_sym_7194 _ _ P _ _ ((h.aux_iff_lem_2068 hc.le).mp hc) ((h.aux_iff_lem_2068 hc'.le).mp hc')]

theorem aux_eq_lem_2112 {a : F} (ha : a ≠ 0) : V.o Ω i P a⁻¹ = -V.o Ω i P a := by
  have h1 := h.aux_eq_lem_10451 hC hR hg P ha (inv_ne_zero ha)
  have h2 := h.alg_hom_eq_zero_lem_26 hC hR P (one_ne_zero (α := Ω))
  rw [map_one] at h2
  rw [mul_inv_cancel₀ ha, h2] at h1
  omega

theorem aux_eq_lem_1804 {e : Ω} (he : e ≠ 0) {a : F} (ha : a ≠ 0) : V.o Ω i P (e • a) = V.o Ω i P a := by
  rw [Algebra.smul_def, h.aux_eq_lem_10451 hC hR hg P ((map_ne_zero _).mpr he) ha, h.alg_hom_eq_zero_lem_26 hC hR P he, zero_add]

theorem aux_eq_lem_10180 {a a' : F} (hlt : V.v i (a' - a) < V.v i a) : V.o Ω i P a' = V.o Ω i P a := by
  have ha : a ≠ 0 := by
    rintro rfl
    simp at hlt
  obtain ⟨c, hc0, hc⟩ := h.aux_lem_4866 hg ha
  have h1 : V.v i (c • a' - c • a) < 1 := by
    rw [← smul_sub, ← hc, h.aux_eq_lem_1998, h.aux_eq_lem_1998]
    exact mul_lt_mul_of_pos_left hlt (pos_iff_ne_zero.mpr ((map_ne_zero _).mpr hc0))
  have h2 : V.v i (c • a') = 1 := by
    rw [← hc]
    exact Valuation.map_eq_of_sub_lt _ (hc ▸ h1)
  rw [h.aux_sym_1826 hC hR P hc, h.aux_sym_1826 hC hR P h2, (h.aux_iff_lem_1135 h2.le hc.le).mpr h1]

end AuxStruct159

theorem AuxNs4937.aux_lem_31969 {b : aux_sym_3292 L t} {M : AuxStruct121 Ω F S} (h : AuxNs4937 b.1 M) (hC : AuxNs2638) (hR : GaloisFinrankAlgHomStruct L t)
    (hg : ∀ i f, ∃ c, M.v i f = b.1 c) (β : S.aux_sym_10325) {a : F} (ha : a ≠ 0) : M.aux_sym_4293 β a =
      M.toAuxStruct285.o Ω β.1 β.2 a + if β ∈ S.aux_decl_114 then M.toAuxStruct285.o Ω (S.aux_sym_2786 β).1 (S.aux_sym_2786 β).2 a else 0 := by
  obtain ⟨c, -, hc⟩ := h.toAuxStruct159.aux_lem_4866 (hg β.1) ha
  obtain ⟨c', -, hc'⟩ := h.toAuxStruct159.aux_lem_4866 (hg (S.aux_sym_2786 β).1) ha
  rw [h.toAuxStruct159.aux_sym_1826 hC hR _ hc, h.toAuxStruct159.aux_sym_1826 hC hR _ hc']
  exact h.slope β a c c' hc hc'

def aux_decl_108 (p : aux_sym_9762 Ω F → Prop) (a : F) : ℤ := ∑ᶠ (x) (_ : p x), x.aux_sym_61 a

theorem sum_eq_of_finset_lem_54 (p : aux_sym_9762 Ω F → Prop) (a : F) (s : Finset (aux_sym_9762 Ω F)) (hs : ∀ x, p x → x.aux_sym_61 a ≠ 0 → x ∈ s) :
    aux_decl_108 p a = ∑ x ∈ s, if p x then x.aux_sym_61 a else 0 := by
  have e : (fun x => ∑ᶠ (_ : p x), x.aux_sym_61 a) = fun x => if p x then x.aux_sym_61 a else 0 := funext fun x => finsum_eq_if
  unfold aux_decl_108
  rw [e]
  refine finsum_eq_sum_of_support_subset _ fun x hx => ?_
  by_cases hp : p x
  · exact hs x hp (by simpa [hp] using hx)
  · simp [hp] at hx

theorem aux_eq_zero_lem_1620 {p : aux_sym_9762 Ω F → Prop} {a : F} (h : ∀ x, p x → x.aux_sym_61 a = 0) : aux_decl_108 p a = 0 := by
  rw [sum_eq_of_finset_lem_54 p a ∅ fun x hp hx => (hx (h x hp)).elim, Finset.sum_empty]

theorem aux_eq_lem_11526 [AuxNs699 Ω F] (hC : AuxNs2638) (p : aux_sym_9762 Ω F → Prop) {a a' : F} (ha : a ≠ 0) (ha' : a' ≠ 0) :
    aux_decl_108 p (a * a') = aux_decl_108 p a + aux_decl_108 p a' := by
  let s := (hC.fld_2726 Ω F a ha).toFinset ∪ (hC.fld_2726 Ω F a' ha').toFinset
  have h1 : ∀ x, x.aux_sym_61 a ≠ 0 → x ∈ s := fun x hx => Finset.mem_union_left _ (by simpa using hx)
  have h2 : ∀ x, x.aux_sym_61 a' ≠ 0 → x ∈ s := fun x hx => Finset.mem_union_right _ (by simpa using hx)
  rw [sum_eq_of_finset_lem_54 p a s fun x _ => h1 x, sum_eq_of_finset_lem_54 p a' s fun x _ => h2 x, sum_eq_of_finset_lem_54 p _ s fun x _ hx => ?_,
    ← Finset.sum_add_distrib]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [hC.aux_sym_7194 _ _ x _ _ ha ha']
    split_ifs <;> simp
  · rw [hC.aux_sym_7194 _ _ x _ _ ha ha'] at hx
    by_cases h0 : x.aux_sym_61 a = 0
    · exact h2 x (by omega)
    · exact h1 x h0

theorem alg_hom_prod_eq_zero_lem (φ : F → ℤ) (hφ : ∀ a a', a ≠ 0 → a' ≠ 0 → φ (a * a') = φ a + φ a') {e : Ω} (he : e ≠ 0)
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

end aux_sym_5167.AuxNs6291
