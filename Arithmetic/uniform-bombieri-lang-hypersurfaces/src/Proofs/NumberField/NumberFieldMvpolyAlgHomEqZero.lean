import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace8
import Proofs.NumberField.NumberFieldMvpolyRingHomLt
import Proofs.IntermediateField.IntermediateFieldMvpolyAlgHomEq4

noncomputable section

open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_956 NumberField Module Height

namespace aux_sym_5167.AuxNs5216.AuxNs2168

open aux_sym_5167.AuxNs5216.AuxNs5170

section auxDef_5149

variable {K F E : Type} [Field K] [Field F] [Field E]

theorem aux_eq_zero_lem_891 (z : AuxStruct13 K F) : z.val 0 = 0 := by
  rw [aux_sym_6400 z (zero_mem _)]
  exact map_zero z.φ

theorem val_neg' (z : AuxStruct13 K F) {a : K} (ha : a ∈ z.A) : z.val (-a) = -z.val a := by
  rw [eq_neg_iff_add_eq_zero, ← aux_lem_530 z (neg_mem ha) ha, neg_add_cancel, aux_eq_zero_lem_891]

def subringDef_27 (π : AuxStruct13 F E) (s : AuxStruct13 K F) : Subring K where
  carrier := {a | a ∈ s.A ∧ s.val a ∈ π.A}
  mul_mem' {a b} ha hb := ⟨mul_mem ha.1 hb.1, by rw [aux_lem_585 s ha.1 hb.1]; exact mul_mem ha.2 hb.2⟩
  one_mem' := ⟨one_mem _, by rw [aux_lem_319]; exact one_mem _⟩
  add_mem' {a b} ha hb := ⟨add_mem ha.1 hb.1, by rw [aux_lem_530 s ha.1 hb.1]; exact add_mem ha.2 hb.2⟩
  zero_mem' := ⟨zero_mem _, by rw [aux_eq_zero_lem_891]; exact zero_mem _⟩
  neg_mem' {a} ha := ⟨neg_mem ha.1, by rw [val_neg' s ha.1]; exact neg_mem ha.2⟩

def comp (π : AuxStruct13 F E) (s : AuxStruct13 K F) : AuxStruct13 K E where
  A := subringDef_27 π s
  φ := { toFun := fun a => π.val (s.val a)
         map_one' := by simp only [OneMemClass.coe_one, aux_lem_319]
         map_mul' := fun a b => by
           simp only [MulMemClass.coe_mul]
           rw [aux_lem_585 s a.2.1 b.2.1, aux_lem_585 π a.2.2 b.2.2]
         map_zero' := by simp only [ZeroMemClass.coe_zero, aux_eq_zero_lem_891]
         map_add' := fun a b => by
           simp only [AddMemClass.coe_add]
           rw [aux_lem_530 s a.2.1 b.2.1, aux_lem_530 π a.2.2 b.2.2] }


theorem aux_eq_zero_lem_611 (z : AuxStruct13 K F) {a : K} (ha : a ∉ z.A) : z.val a = 0 := by
  simp [AuxStruct13.val, ha]

theorem aux_eq_lem_12422 (z : AuxStruct13 K F) (n : ℤ) : z.val (n : K) = n := by
  rw [aux_sym_6400 z (intCast_mem _ n)]
  exact map_intCast z.φ n

theorem aux_iff_lem_1306 {π : AuxStruct13 F E} {s : AuxStruct13 K F} {a : K} : a ∈ (comp π s).A ↔ a ∈ s.A ∧ s.val a ∈ π.A := Iff.rfl

theorem aux_eq_lem_15704 (π : AuxStruct13 F E) (s : AuxStruct13 K F) (a : K) : (comp π s).val a = π.val (s.val a) := by
  by_cases ha : a ∈ s.A
  · by_cases hb : s.val a ∈ π.A
    · rw [aux_sym_6400 (comp π s) (aux_iff_lem_1306.2 ⟨ha, hb⟩)]
      rfl
    · rw [aux_eq_zero_lem_611 (comp π s) (fun h => hb (aux_iff_lem_1306.1 h).2), aux_eq_zero_lem_611 π hb]
  · rw [aux_eq_zero_lem_611 (comp π s) (fun h => ha (aux_iff_lem_1306.1 h).1), aux_eq_zero_lem_611 s ha, aux_eq_zero_lem_891]

theorem aux_eq_zero_lem_371 {π : AuxStruct13 F E} (hπ : AuxNs3083 π) {s : AuxStruct13 K F} {a : K} (ha : a ∈ s.A) (ha' : a⁻¹ ∈ s.A) :
    a ∈ (comp π s).A ∨ (a⁻¹ ∈ (comp π s).A ∧ (comp π s).val a⁻¹ = 0) := by
  rcases hπ (s.val a) with h | ⟨h1, h2⟩
  · exact Or.inl (aux_iff_lem_1306.2 ⟨ha, h⟩)
  · right
    have aux_sym_6589 : s.val a⁻¹ = (s.val a)⁻¹ := aux_sym_63 s ha ha'
    exact ⟨aux_iff_lem_1306.2 ⟨ha', aux_sym_6589 ▸ h1⟩, by rw [aux_eq_lem_15704, aux_sym_6589, h2]⟩

theorem mem_of_alg_hom_lem_43 [CharZero E] {k : Type} [Field k] [Algebra k K] [Algebra k F] {π : AuxStruct13 F E}
    (hπ : AuxNs3083 π) {s : AuxStruct13 K F} (hk : ∀ a : k, s.val (algebraMap k K a) = algebraMap k F a) (q : ℚ) :
    (q : K) ∈ (comp π s).A := by
  have hq : (q : K) = algebraMap k K (q : k) := (map_ratCast (algebraMap k K) q).symm
  have hmem : (q : K) ∈ s.A := hq ▸ alg_hom_mem_lem s hk (q : k)
  refine aux_iff_lem_1306.2 ⟨hmem, ?_⟩
  rw [hq, hk, map_ratCast]
  rcases hπ ((q.den : ℕ) : F)⁻¹ with h | ⟨h1, h2⟩
  · rw [Rat.cast_def, div_eq_mul_inv]
    exact mul_mem (intCast_mem _ _) h
  · exfalso
    rw [inv_inv] at h1 h2
    rw [show (((q.den : ℕ) : F)) = ((q.den : ℤ) : F) by push_cast; rfl] at h2
    have := aux_eq_lem_12422 π (q.den : ℤ)
    rw [h2] at this
    exact (Nat.cast_ne_zero.2 q.den_nz) (by exact_mod_cast this.symm)

theorem aeval_eq_of_mvpoly_alg_hom_lem_14 {k : Type} [Field k] [Algebra k K] [Algebra k F] {M : ℕ} (s : AuxStruct13 K F)
    (hk : ∀ a : k, s.val (algebraMap k K a) = algebraMap k F a) (x : Fin (M + 1) → K) (y : Fin (M + 1) → F)
    (hx : ∀ i, x i ∈ s.A ∧ y i = y 0 * s.val (x i)) {Q : MvPolynomial (Fin (M + 1)) k} {n : ℕ}
    (hQ : Q.IsHomogeneous n) : aeval x Q ∈ s.A ∧ aeval y Q = y 0 ^ n * s.val (aeval x Q) := by
  obtain ⟨hmem, aux_sym_1515⟩ := aeval_eq_of_mvpoly_lem_144 s hk x (fun i => (hx i).1) Q
  refine ⟨hmem, ?_⟩
  have hy : y = fun i => y 0 * s.val (x i) := funext fun i => (hx i).2
  rw [aux_sym_1515]
  conv_lhs => rw [hy]
  exact IntermediateFieldMvpolyNs66.aeval_lem_22 hQ _ _

end auxDef_5149

end aux_sym_5167.AuxNs5216.AuxNs2168
