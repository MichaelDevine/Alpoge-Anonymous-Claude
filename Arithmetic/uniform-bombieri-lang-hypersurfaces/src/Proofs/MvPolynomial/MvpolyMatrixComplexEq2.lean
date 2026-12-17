import Proofs.General.AuxLemmas649

noncomputable section

open Metric Set Filter Topology Complex
open scoped ContDiff

namespace aux_sym_5167.AuxNs5459.AuxNs376.AuxNs3344.AuxNs662.MvpolyMatrixNs26

open aux_sym_5167.AuxNs5459.AuxNs376

variable {N n : ℕ}

lemma eval_eq_lem_43 {p : MvPolynomial (Fin N) ℂ} {d : ℕ} (hp : p.IsHomogeneous d)
    (a : ℂ) (y : AuxStruct22 N) : MvPolynomial.eval (a • y) p = a ^ d * MvPolynomial.eval y p := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hd := hp (MvPolynomial.mem_support_iff.mp hm)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← hd, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp only [Pi.one_apply, smul_eq_mul, mul_one]
  rw [Finset.sum_subset (Finset.subset_univ m.support) (fun i _ hi => by simpa using hi)]
  ring

lemma eq_of_mvpoly_complex_lem_37 {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : AuxStruct22 N) (a : ℂ)
    (c : AuxStruct22 R) : aux_decl_119 σ y (a • c) = a • aux_decl_119 σ y c := by
  funext l
  simp only [aux_decl_119, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma sum_eq_of_mvpoly_complex_lem_2 {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : AuxStruct22 N) {ι : Type}
    (s : Finset ι) (c : ι → AuxStruct22 R) : aux_decl_119 σ y (∑ i ∈ s, c i) = ∑ i ∈ s, aux_decl_119 σ y (c i) := by
  funext l
  simp only [aux_decl_119, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

lemma eq_of_mvpoly_complex_lem_48 {R P d : ℕ} {σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ}
    (hσ : ∀ i l, (σ i l).IsHomogeneous d) (a : ℂ) (y : AuxStruct22 N) (c : AuxStruct22 R) :
    aux_decl_119 σ (a • y) c = a ^ d • aux_decl_119 σ y c := by
  funext l
  simp only [aux_decl_119, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, eval_eq_lem_43 (hσ _ l)]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma eq_of_complex_lem_683 (C : Pair N n) {a : ℂ} (ha : a ≠ 0) (y : AuxStruct22 N) (c : AuxStruct22 C.R) :
    aux_decl_119 C.field (a • y) (a ^ ((1 : ℤ) - C.e) • c) = a • aux_decl_119 C.field y c := by
  rw [eq_of_mvpoly_complex_lem_37, eq_of_mvpoly_complex_lem_48 C.degrees.1, smul_smul]
  congr 1
  rw [← zpow_natCast, ← zpow_add₀ ha]
  simp

lemma aux_eq_lem_11612 (C : Pair N n) {a : ℂ} (ha : a ≠ 0) (y : AuxStruct22 N) (c : Fin n → AuxStruct22 C.R) :
    C.aux_sym_77 (a • y) (fun j => a ^ ((1 : ℤ) - C.e) • c j) = a ^ (C.k + 1) • C.aux_sym_77 y c := by
  have aux_sym_6589 : ∀ d, aux_decl_119 C.value (a • y) (a ^ ((1 : ℤ) - C.e) • d) = a ^ (C.k + 1) • aux_decl_119 C.value y d := by
    intro d
    rw [eq_of_mvpoly_complex_lem_37, eq_of_mvpoly_complex_lem_48 C.degrees.2.1, smul_smul]
    congr 1
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ ha]
    congr 1
    push_cast
    ring
  funext a' l
  refine Fin.cases ?_ (fun j => ?_) a'
  · simp [Pair.aux_sym_77, eval_eq_lem_43 (C.degrees.2.2 l)]
  · simp only [Pair.aux_sym_77, Fin.cons_succ, Pi.smul_apply]
    rw [aux_sym_6589]
    rfl

lemma of_complex_lem_917 (hC : complexDef_582) {C : Pair N n} {y : AuxStruct22 N}
    {c : Fin n → AuxStruct22 C.R} {a : ℂ} (ha : a ≠ 0) (h : C.AuxNs146 y c) :
    C.AuxNs146 (a • y) (fun j => a ^ ((1 : ℤ) - C.e) • c j) := by
  refine ⟨((hC N n C.toCone).2.2 y h.1).1 a ha |>.1, ?_⟩
  rw [aux_eq_lem_11612 C ha]
  exact h.2.units_smul (fun _ => Units.mk0 _ (pow_ne_zero _ ha))

lemma continuous_of_mvpoly_complex_lem_3 {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (b : AuxStruct22 R) :
    Continuous fun z : AuxStruct22 N => aux_decl_119 σ z b := by
  refine continuous_pi fun l => ?_
  simp only [aux_decl_119]
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (MvPolynomial.continuous_eval _)

lemma continuous_lem_145 (C : Pair N n) (c : Fin n → AuxStruct22 C.R) :
    Continuous fun z : AuxStruct22 N => C.aux_sym_77 z c := by
  unfold Pair.aux_sym_77
  exact Continuous.finCons (continuous_pi fun a => (MvPolynomial.continuous_eval _))
    (continuous_pi fun j => continuous_of_mvpoly_complex_lem_3 _ _)

lemma aux_eq_lem_4425 (hF : aux_decl_748) {C : aux_sym_1527 N n} {δ : ℝ} {φ : AuxStruct22 N → ℝ}
    (hφ : auxDef_262 φ) {y : AuxStruct22 N} (hy : y ∈ C.aux_sym_8060) (a : ℂ) (V : AuxStruct22 N) :
    C.aux_sym_198 δ φ y (a • V) = ‖a‖ ^ 2 * C.aux_sym_198 δ φ y V := by
  obtain ⟨H, -, hH⟩ := (hF N n C δ φ hφ).1
  rw [(hH y hy).2, (hH y hy).2]
  simp only [aux_sym_1413, Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [← mul_assoc, RCLike.star_def, Complex.mul_conj']
  have : ((‖a‖ : ℂ) ^ 2) = ((‖a‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.re_ofReal_mul]

lemma eq_zero_of_complex_lem_87 (hF : aux_decl_748) {C : aux_sym_1527 N n} {δ : ℝ} {φ : AuxStruct22 N → ℝ}
    (hφ : auxDef_262 φ) {y : AuxStruct22 N} (hy : y ∈ C.aux_sym_8060) (a : ℂ) : C.aux_sym_198 δ φ y (a • y) = 0 := by
  obtain ⟨b, hb⟩ := (hF N n C δ φ hφ).2.1
  have h := ((hb y hy).2 0).2.2 1 a one_ne_zero
  simp only [one_smul, smul_zero, zero_add] at h
  rw [h]
  simpa using aux_eq_lem_4425 hF (δ := δ) hφ hy 0 0

end aux_sym_5167.AuxNs5459.AuxNs376.AuxNs3344.AuxNs662.MvpolyMatrixNs26
