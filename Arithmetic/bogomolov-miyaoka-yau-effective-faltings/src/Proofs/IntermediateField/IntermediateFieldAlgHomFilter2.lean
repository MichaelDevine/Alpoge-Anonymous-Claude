import Proofs.IntermediateField.IntermediateFieldDerivationFinrankNe
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxStruct29

open Module AuxNs6291 IntermediateField aux_sym_170 AuxNs96 Filter AuxNs5946 Val
open scoped Classical NNReal

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def AuxNs346 (y : aux_sym_9762 k K) (a : K) (c : k) : Prop := y.aux_decl_218 0 a ∧ y.val a = c

variable [AuxNs699 k K] (cl : AuxNs2638) {y : aux_sym_9762 k K} {a a' : K} {c c' : k}
include cl

theorem aux_iff_lem_2001 {X : Frame k K} {w : ℕ} : a ∈ X.R w 0 ↔ ∀ y : aux_sym_9762 k K, y.aux_decl_218 (-(w * X.K y)) a := by
  rw [Frame.R, cl.aux_sym_3971]
  simp

theorem AuxNs346.const (c : k) : AuxNs346 y (algebraMap k K c) c :=
  ⟨y.aux_sym_1816 cl.fld_124 c, y.alg_hom_eq_lem_71 cl.aux_sym_7194 cl.aux_sym_3120 cl.fld_124 cl.aux_sym_7926 c⟩

theorem AuxNs346.add (h : AuxNs346 y a c) (h' : AuxNs346 y a' c') : AuxNs346 y (a + a') (c + c') :=
  ⟨cl.aux_sym_3120 k K y 0 _ _ h.1 h'.1, by rw [y.aux_lem_530 cl.aux_sym_7194 cl.aux_sym_3120 cl.fld_124 cl.aux_sym_7926 h.1 h'.1, h.2, h'.2]⟩

theorem AuxNs346.mul (h : AuxNs346 y a c) (h' : AuxNs346 y a' c') : AuxNs346 y (a * a') (c * c') :=
  ⟨by simpa using y.aux_sym_1014 cl.aux_sym_7194 h.1 h'.1,
    by rw [y.aux_lem_585 cl.aux_sym_7194 cl.aux_sym_3120 cl.fld_124 cl.aux_sym_7926 h.1 h'.1, h.2, h'.2]⟩

theorem AuxNs346.smul (h : AuxNs346 y a c) (e : k) : AuxNs346 y (e • a) (e * c) := by
  rw [Algebra.smul_def]
  exact (AuxNs346.const cl e).mul cl h

theorem AuxNs346.aux_sym_191 (h : AuxNs346 y a c) : AuxNs346 y (-a) (-c) := by simpa using h.smul cl (-1)

theorem AuxNs346.aux_sym_60 (h : AuxNs346 y a c) (h' : AuxNs346 y a' c') : AuxNs346 y (a - a') (c - c') := by
  simpa [sub_eq_add_neg] using h.add cl (h'.aux_sym_191 cl)

theorem AuxNs346.aux_sym_39 {ι : Type} (s : Finset ι) {f : ι → K} {g : ι → k} (h : ∀ i ∈ s, AuxNs346 y (f i) (g i)) :
    AuxNs346 y (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using AuxNs346.const cl (y := y) 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).add cl (ih fun j hj => h j (by simp [hj]))

theorem AuxNs346.aux_decl_100 {ι : Type} (s : Finset ι) {f : ι → K} {g : ι → k} (h : ∀ i ∈ s, AuxNs346 y (f i) (g i)) :
    AuxNs346 y (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using AuxNs346.const cl (y := y) 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (by simp)).mul cl (ih fun j hj => h j (by simp [hj]))

theorem AuxNs346.pow (h : AuxNs346 y a c) (n : ℕ) : AuxNs346 y (a ^ n) (c ^ n) := by
  simpa using AuxNs346.aux_decl_100 cl (Finset.range n) fun _ _ => h

theorem AuxNs346.aux_sym_4252 (h : y.aux_decl_218 1 (a - algebraMap k K c)) : AuxNs346 y a c :=
  ⟨by simpa using cl.aux_sym_3120 k K y 0 _ _ (y.aux_lem_27824 zero_le_one h) (y.aux_sym_1816 cl.fld_124 c),
    y.aux_lem_611 cl.aux_sym_7194 cl.aux_sym_3120 cl.fld_124 cl.aux_sym_7926 h⟩

theorem AuxNs346.aux_decl_218 (h : AuxNs346 y a c) : y.aux_decl_218 1 (a - algebraMap k K c) := h.2 ▸ cl.aux_sym_7926 k K y a h.1

theorem AuxNs346.aux_decl_130 (h : AuxNs346 y a c) (hc : c ≠ 0) : AuxNs346 y a⁻¹ c⁻¹ := by
  have ha : a ≠ 0 := by
    rintro rfl
    exact hc (h.2.symm.trans (by simpa using (AuxNs346.const cl (y := y) 0).2))
  have h0 : y.aux_decl_218 0 a⁻¹ := by
    rw [y.aux_iff_lem_967 (inv_ne_zero ha), y.aux_eq_lem_15486 cl.aux_sym_7194 ha]
    by_contra h1
    exact hc (h.2.symm.trans (AuxNs346.aux_sym_4252 cl (by simpa using (y.aux_iff_lem_967 ha).mpr (by omega))).2)
  have h1 := (h.mul cl ⟨h0, rfl⟩).2
  rw [mul_inv_cancel₀ ha, show y.val (1 : K) = 1 by simpa using (AuxNs346.const cl (y := y) 1).2] at h1
  exact ⟨h0, eq_inv_of_mul_eq_one_right h1.symm⟩

theorem AuxNs346.aux_sym_308 (h : ¬y.aux_decl_218 0 a) : AuxNs346 y a⁻¹ 0 := by
  have ha : a ≠ 0 := fun e => h (.inl e)
  rw [y.aux_iff_lem_967 ha] at h
  exact AuxNs346.aux_sym_4252 cl (by simpa using (y.aux_iff_lem_967 (inv_ne_zero ha)).mpr (by rw [y.aux_eq_lem_15486 cl.aux_sym_7194 ha]; omega))

theorem aux_lem_32906 {n : ℤ} (h : y.aux_decl_218 n a) (m : ℕ) : y.aux_decl_218 (m * n) (a ^ m) := by
  induction m with
  | zero => simpa using y.aux_sym_1816 cl.fld_124 1
  | succ m ih => simpa [pow_succ, add_mul] using y.aux_sym_1014 cl.aux_sym_7194 ih h

theorem AuxNs346.aux_sym_310 {X : Frame k K} (h : AuxNs346 y X.x c) {s : ℕ} (b : Fin s → k) : AuxNs346 y (aux_sym_310 X b) (∏ i, (c - b i)) :=
  AuxNs346.aux_decl_100 cl _ fun i _ => h.aux_sym_60 cl (.const cl (b i))

theorem aux_lem_13935 (X : Frame k K) (h : y.aux_decl_218 0 a) : y.aux_decl_218 (-X.K y) (X.D a) := by
  have hz := y.aux_eq_lem_12895 cl.fld_1474
  obtain ⟨h1, h2⟩ := X.aux_ne_zero_lem_1183 cl.fld_124 cl.aux_sym_4124 cl.fld_949 cl.fld_1197 y hz
  have h3 := (cl.fld_264 k K y y.aux_sym_350 (((X.D y.aux_sym_350)⁻¹ • X.D).restrictScalars ℤ) 0 hz (by simp)).1.mpr
    (by simp [h1]) a ((cl.aux_sym_1768 k K y a).mpr h)
  have h4 := y.aux_sym_1014 cl.aux_sym_7194 ((y.aux_iff_lem_967 h1).mpr le_rfl) ((cl.aux_sym_1768 k K y _).mp h3)
  simpa [h1, h2] using h4

end aux_sym_5167.AuxNs6225.AuxStruct29
