import Proofs.IntermediateField.IntermediateFieldDerivationMatrix10
import Proofs.Derivation.DerivationAlgHomFinsetEq3
import Proofs.LinearMap.LinearMapRingHomNnreal
import Proofs.IntermediateField.IntermediateFieldValuationFinrankEqZero

noncomputable section

namespace aux_sym_5167.AuxNs727.AuxNs5216

open AuxNs6291 AuxNs253
open scoped Classical NNReal

section
variable {k F : Type} [Field k] [Field F] [Algebra k F] {X : Frame k F}

theorem eq_of_finset_lem_278 (T : Finset (aux_sym_9762 k F)) (y : aux_sym_9762 k F) : aux_sym_8060 T y = if y ∈ T then 1 else 0 :=
  finsupp_sum_eq_of_finset_lem T 1 y

theorem finsupp_eq_lem_38 (y : aux_sym_9762 k F) (n : ℤ) : AuxNs84.aux_sym_377 (Finsupp.single y n) = n := Finsupp.sum_single_index rfl

theorem finsupp_of_finset_lem {T : Finset (aux_sym_9762 k F)} {y : aux_sym_9762 k F} (h : y ∉ T) :
    aux_sym_8060 (insert y T) = Finsupp.single y 1 + aux_sym_8060 T := Finset.sum_insert h

variable [AuxNs699 k F]

theorem card_eq_of_finset_lem_13 (T : Finset (aux_sym_9762 k F)) : (aux_sym_8060 T).aux_sym_377 = T.card := by
  induction T using Finset.induction_on with
  | empty => simp [aux_sym_8060, AuxNs84.aux_sym_377]
  | insert y T h ih =>
    rw [finsupp_of_finset_lem h, AuxNs84.aux_lem_25787, ih, finsupp_eq_lem_38, Finset.card_insert_of_notMem h]; push_cast; ring

theorem aux_lem_31732 {E E' : AuxNs84 k F} (h : E ≤ E') : E.aux_sym_377 ≤ E'.aux_sym_377 := by
  have : 0 ≤ (E' - E).aux_sym_377 := Finset.sum_nonneg fun y _ => by simpa using h y
  rw [AuxNs84.aux_lem_22815] at this
  omega

theorem aux_sym_7402 (cl : AuxNs2638) {n : ℤ} {q : F} : q ∈ X.R n 0 ↔ ∀ y : aux_sym_9762 k F, y.aux_decl_218 (-(n * X.K y)) q := by
  simp [aux_iff_lem_444 cl]

theorem aux_lem_8533 (cl : AuxNs2638) {n : ℤ} {q : F} {T : Finset (aux_sym_9762 k F)} :
    q ∈ X.R n (-aux_sym_8060 T) ↔ q ∈ X.R n 0 ∧ ∀ y ∈ T, AuxNs6466 X n y q := by
  rw [aux_iff_lem_444 cl, aux_sym_7402 cl]
  simp only [Finsupp.neg_apply, neg_neg, eq_of_finset_lem_278]
  refine ⟨fun h => ⟨fun y => y.aux_lem_27824 ?_ (h y), fun y hy => by simpa [hy, AuxNs6466] using h y⟩, fun h y => ?_⟩
  · split_ifs <;> omega
  · split_ifs with hy
    · exact h.2 y hy
    · simpa using h.1 y

theorem aux_mem_lem_85 (cl : AuxNs2638) {S : Set (aux_sym_9762 k F)} {q : F} (h : q ∈ aux_sym_2534 X S) : q ∈ X.R 3 0 := by
  obtain ⟨-, T, -, hT⟩ := h
  exact ((aux_lem_8533 cl).1 (hT ▸ Submodule.mem_span_singleton_self q)).1

theorem aux_ne_zero_lem_831 (cl : AuxNs2638) {n : ℤ} {q : F} {y : aux_sym_9762 k F} (hq : q ∈ X.R n 0) (h : ¬AuxNs6466 X n y q) :
    q ≠ 0 ∧ y.aux_sym_61 q = -(n * X.K y) := by
  have h0 : q ≠ 0 := fun e => h (Or.inl e)
  have h1 := (y.aux_iff_lem_967 h0).1 ((aux_sym_7402 cl).1 hq y)
  rw [AuxNs6466, y.aux_iff_lem_967 h0] at h
  exact ⟨h0, by omega⟩

theorem aux_lem_18349 (cl : AuxNs2638) {n : ℤ} {q q' : F} {y : aux_sym_9762 k F} (hq : q ∈ X.R n 0) (hq' : q' ∈ X.R n 0)
    (h : ¬AuxNs6466 X n y q') : y.aux_decl_218 0 (q / q') := by
  obtain ⟨h0, h1⟩ := aux_ne_zero_lem_831 cl hq' h
  rcases (aux_sym_7402 cl).1 hq y with rfl | h2
  · exact Or.inl (zero_div _)
  by_cases h3 : q = 0
  · exact Or.inl (by rw [h3, zero_div])
  · exact Or.inr (by rw [y.aux_eq_lem_10546 cl.aux_sym_7194 h3 h0]; omega)

theorem aux_lem_30976 (cl : AuxNs2638) {n : ℤ} {q : F} {y : aux_sym_9762 k F} {c : k} (hc : c ≠ 0) :
    AuxNs6466 X n y (c • q) ↔ AuxNs6466 X n y q :=
  ⟨fun h => by simpa [hc, AuxNs6466] using aux_lem_20476 cl c⁻¹ h, aux_lem_20476 cl c⟩

theorem aux_lem_119 (cl : AuxNs2638) {y : aux_sym_9762 k F} (c : k) {f : F} (hf : y.aux_decl_218 0 f) : y.val (c • f) = c * y.val f := by
  rw [Algebra.smul_def, y.aux_lem_585 cl.aux_sym_7194 cl.aux_sym_3120 cl.fld_124 cl.aux_sym_7926 (y.aux_sym_1816 cl.fld_124 c) hf,
    y.alg_hom_eq_lem_71 cl.aux_sym_7194 cl.aux_sym_3120 cl.fld_124 cl.aux_sym_7926]

theorem aux_lem_580 (cl : AuxNs2638) {y : aux_sym_9762 k F} {f : F} (hf : y.aux_decl_218 0 f) : y.val f = 0 ↔ y.aux_decl_218 1 f :=
  ⟨fun h => by simpa [h] using y.aux_sym_1310 cl.aux_sym_7926 hf,
    fun h => y.aux_lem_611 cl.aux_sym_7194 cl.aux_sym_3120 cl.fld_124 cl.aux_sym_7926 (by simpa using h)⟩

theorem aux_iff_lem_1017 (H : aux_decl_922) {n : ℤ} {q : F} (hq : q ∈ X.R n 0) (y : aux_sym_9762 k F) :
    AuxNs6466 X n y q ↔ aux_decl_138 X n y.aux_sym_350 y 0 q = 0 := by
  have hz := y.aux_eq_lem_12895 H.aux_sym_5632.fld_1474
  have h0 := (aux_iff_lem_1283 X H.trace.fld_1918 hz n 0 q).1 (by simpa using (aux_sym_7402 H.aux_sym_5632).1 hq y)
  rw [AuxNs6466, aux_iff_lem_1283 X H.trace.fld_1918 hz]
  refine ⟨fun h => h 0 one_pos, fun h l hl => ?_⟩
  rcases (Int.lt_add_one_iff.1 (by simpa using hl) : l ≤ 0).lt_or_eq with h1 | rfl
  exacts [h0 l h1, h]

theorem aux_decl_108 (cl : AuxNs2638) {n : ℤ} {q : F} (hq : q ∈ X.R n 0) (h0 : q ≠ 0) : ∃ E : AuxNs84 k F,
    E = aux_decl_448 k q + n • X.K ∧ 0 ≤ E ∧ E.aux_sym_377 = n * (2 * aux_sym_2928 k F - 2) ∧ (∀ y, E y = y.aux_sym_61 q + n * X.K y) ∧
      ∀ y, y ∈ E.support ↔ AuxNs6466 X n y q := by
  have h1 : ∀ y, (aux_decl_448 k q + n • X.K) y = y.aux_sym_61 q + n * X.K y := fun y => by simp [aux_sym_171 cl.fld_2726 h0]
  have h2 := fun y : aux_sym_9762 k F => (y.aux_iff_lem_967 h0).1 ((aux_sym_7402 cl).1 hq y)
  refine ⟨_, rfl, fun y => ?_, ?_, h1, fun y => ?_⟩
  · have := h2 y
    rw [h1, Finsupp.zero_apply]; omega
  · rw [AuxNs84.aux_lem_25787, AuxNs84.aux_lem_9692, cl.fld_2902 k F q h0, cl.fld_1093 k F X, zero_add]
  · have := h2 y
    rw [Finsupp.mem_support_iff, h1, AuxNs6466, y.aux_iff_lem_967 h0]; omega

theorem aux_le_lem_8643 {E : AuxNs84 k F} (h : 0 ≤ E) : (E.support.card : ℤ) ≤ E.aux_sym_377 := by
  rw [← card_eq_of_finset_lem_13]
  refine aux_lem_31732 fun y => ?_
  have := h y
  rw [eq_of_finset_lem_278]
  split_ifs with hy
  · have := Finsupp.mem_support_iff.1 hy
    simp only [Finsupp.zero_apply] at *; omega
  · exact this

theorem aux_exists_lem_195 (cl : AuxNs2638) (n : ℤ) (E : AuxNs84 k F) : ∃ (r : ℕ) (e : Fin r → F), submoduleLinIndepDef k e (X.R n E) :=
  haveI : FiniteDimensional k (X.R n E) := cl.fld_1753 k F _
  ⟨_, _, submodule_lin_indep_eq_lem_5 _⟩

end

theorem AuxNs420.aux_sym_356 {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0}
    {W : Submodule Ω V} (h : AuxNs420 b ν W) {v : V} (aux_sym_6589 : v ∈ W) (h0 : v ≠ 0) : ν v ≠ 0 := by
  obtain ⟨r, e, rfl, h_step_2341⟩ := h
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 aux_sym_6589
  rw [h_step_2341 a]
  intro h
  refine h0 (Finset.sum_eq_zero fun i _ => ?_)
  have : b (a i) ≤ 0 := h ▸ Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ i)
  rw [(map_eq_zero b).1 (nonpos_iff_eq_zero.1 this), zero_smul]

theorem aux_le_lem_8501 (H : aux_decl_922) {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [AuxNs699 Ω F]
    {t : Ω} (ht : AuxNs311 L t) (hg : 2 ≤ aux_sym_2928 Ω F) (C : AuxNs409 L F t) {n : ℤ} (hn : 2 ≤ n) :
    0 ≤ aux_sym_2348 (C.ν n) (C.X.R n 0) := by
  obtain ⟨h1, h2, -⟩ := H.positivity L Ω F t ht hg C
  rw [(H.fld_1364 L Ω F t ht hg C).2.2 n hn]
  have h3 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h4 : 0 ≤ C.la := by unfold AuxNs409.aux_sym_5702 at h1; linarith
  have h5 : (0 : ℝ) ≤ n * (n - 1) / 2 := by nlinarith
  positivity

end aux_sym_5167.AuxNs727.AuxNs5216
