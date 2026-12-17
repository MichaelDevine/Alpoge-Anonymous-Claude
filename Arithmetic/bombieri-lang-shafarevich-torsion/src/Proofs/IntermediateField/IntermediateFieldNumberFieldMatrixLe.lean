import Proofs.General.AuxLemmas451
import Proofs.Valuation.ValuationMatrixLinearMap
import Proofs.Matrix.MatrixComplexDeriv

namespace AuxNs4304

open AuxNs2092.K Matrix Complex aux_sym_5167.aux_sym_6953 Module

variable {g M : ℕ}

open Submodule in
private theorem intermediate_field_finrank_le_of_complex_lem_2 {K ι : Type} [Field K] [Algebra K ℂ] [Fintype ι] {y : ι → ℂ} {n : ι → ℕ}
    (hn : ∀ i, 2 ≤ n i) (h : ∀ i, y i ^ n i ∈ span K (insert 1 (Set.range y))) :
    FiniteDimensional K (IntermediateField.adjoin K (Set.range y)) ∧
      finrank K (IntermediateField.adjoin K (Set.range y)) ≤ ∏ i, n i := by
  classical
  let W := span K (Set.range fun e : ∀ i, Fin (n i) => ∏ i, y i ^ (e i : ℕ))
  have mono : ∀ d (e : ι → ℕ), ∑ i, e i < d → ∏ i, y i ^ e i ∈ W := fun d => by
    induction d with
    | zero => simp
    | succ d ih =>
      intro e he
      by_cases! k : ∀ i, e i < n i
      · exact subset_span ⟨fun i => ⟨e i, k i⟩, rfl⟩
      obtain ⟨i, hi⟩ := k
      obtain ⟨e, rfl⟩ := exists_add_of_le (show Pi.single i (n i) ≤ e from fun j => by
        by_cases c : j = i <;> simp [c, hi])
      have single : ∀ j m, ∏ l, y l ^ (Pi.single j m + e : ι → ℕ) l = y j ^ m * ∏ l, y l ^ e l := fun j m => by
        simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
        simp [Pi.single_apply]
      have := hn i
      simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, ite_true] at he
      rw [single]
      refine (span_le (p := W.comap (LinearMap.mulRight K _))).2 ?_ (h i)
      rintro _ (rfl | ⟨j, rfl⟩)
      · simpa using ih e (by omega)
      · have := ih (Pi.single j 1 + e) (by simp [Finset.sum_add_distrib]; omega)
        rwa [single, pow_one] at this
  have le : (Algebra.adjoin K (Set.range y)).toSubmodule ≤ W := by
    rw [Algebra.adjoin_eq_span, span_le]
    intro x hx
    obtain ⟨e, rfl⟩ := Submonoid.mem_closure_range_iff_of_fintype.1 hx
    exact mono _ e (Nat.lt_succ_self _)
  have : FiniteDimensional K W := FiniteDimensional.span_of_finite K (Set.finite_range _)
  have fin := Submodule.finiteDimensional_of_le le
  rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun x hx => (IsIntegral.of_mem_of_fg _
    (Module.Finite.iff_fg.1 fin) x (Algebra.subset_adjoin hx)).isAlgebraic] at le fin
  exact ⟨fin, (finrank_mono le).trans ((finrank_range_le_card _).trans (by simp))⟩

private theorem eq_of_matrix_complex_lem_281 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : aux_sym_4990 Ω) (M₀ : M ≠ 0)
    (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    ∃ (n : ℤ) (r : aux_sym_6119 (Fin g) M), aux_sym_4578 Ω (aux_decl_185 M l) = ex (1 / M ^ 2) ^ n * aux_sym_1156 M Ω r := by
  have e : aux_sym_283 (0 : aux_sym_6119 (Fin g) 1) = 0 := by ext <;> simp [aux_sym_283]
  simpa [aux_eq_lem_13289 h, aux_sym_79, e, sym, aux_sym_6445.aux_eq_lem_5043] using eq_of_matrix_complex_lem_154 h M₀ (one_dvd M) l 0

private theorem aux_eq_lem_12971 {k : ℕ} (N₀ : M * k ≠ 0) :
    ex (1 / M ^ 2) = ex (1 / (M * k : ℕ) ^ 2) ^ ((k : ℤ) ^ 2) := by
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul N₀)
  have : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul N₀)
  rw [← eq_of_complex_lem_414]
  congr 1
  push_cast
  field_simp

private theorem aux_eq_lem_4191 (b : aux_sym_6119 (Fin g) M) :
    complexDef_561 b = ex (1 / M ^ 2) ^ (∑ i, (b.1 i : ℕ) * (b.2 i : ℕ)) := by
  rw [← zpow_natCast, ← eq_of_complex_lem_414, complexDef_561]
  congr 1
  simp only [aux_sym_822, aux_sym_283, dotProduct]
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

open aux_sym_6445 in
private theorem complex_card_eq_of_matrix_lem_3 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : aux_sym_4990 Ω) : ∃ c : aux_sym_6119 (Fin g) 2 → ℂ,
    (∀ x, Fintype.card (aux_sym_6119 (Fin g) 2) * aux_sym_4578 Ω ((1 / 2 : ℝ) • x) ^ 4 = ∑ b, c b * aux_sym_296 2 Ω x b) ∧
      ∀ b x, c b * aux_sym_296 2 Ω x b = ∑ d : aux_sym_6119 (Fin g) 2, ex (-2 * sym (aux_sym_283 b) (aux_sym_5846 (up d))) *
        (ex ((up d).1 ⬝ᵥ (up d).2 : ℤ) * (ex (sym (aux_sym_5846 (up d)) x) * aux_sym_4578 Ω ((1 / 2 : ℝ) • (x + aux_sym_5846 (up d))) ^ 4)) := by
  have aux_sym_5811 : aux_sym_8435 Ω 1 fun x => aux_sym_4578 Ω ((1 / 2 : ℝ) • x) ^ 4 := by
    simpa only [add_zero, pow_succ, pow_zero, one_mul] using aux_lem_19747 h (a := 0) (b := 0) (c := 0) (d := 0) (by simp)
  choose c hc using aux_sym_5281 (m := 2) h even_two aux_sym_5811 fun l => funext fun x => by
    rw [aux_sym_79, smul_add, smul_smul, Nat.cast_ofNat, one_div_mul_cancel two_ne_zero, one_smul, complex_eq_lem_355 h, ← aux_lem_5761,
      ← aux_lem_32162, mul_pow, ← mul_assoc, ← zpow_natCast (ex _), ← eq_of_complex_lem_414, ← aux_lem_32162,
      eq_of_complex_lem_13 (t := 0) (2 * (l.1 ⬝ᵥ l.2)), aux_eq_lem_5043, one_mul]
    rw [aux_eq_lem_6377, aux_eq_lem_9227]
    push_cast
    ring
  refine ⟨c, fun x => ?_, fun b x => ?_⟩
  · exact (congrFun (complex_card_eq_lem_9 (m := 2) (F := fun x => aux_sym_4578 Ω ((1 / 2 : ℝ) • x) ^ 4)) x).symm.trans
      ((Finset.sum_apply _ _ _).trans (Finset.sum_congr rfl fun b _ => aux_eq_lem_13289 h x b ▸ congrFun (hc b) x))
  · rw [aux_eq_lem_13289 h]
    refine (congrFun (hc b) x).symm.trans ?_
    simp only [P, S, aux_sym_79, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ofReal_one, one_mul]

theorem submodule_mem_of_matrix_subfield_lem {Ω : Matrix (Fin g) (Fin g) ℂ} (h : aux_sym_4990 Ω) {κ : ℂ} (aux_sym_6518 : κ ≠ 0) {K : Subfield ℂ}
    (four : ∀ d : aux_sym_6119 (Fin g) 4, aux_sym_4578 Ω (aux_sym_283 d) / κ ∈ K) (M₀ : M ≠ 0) (hM : 4 ∣ M) (root : ex (1 / M ^ 2) ∈ K)
    (r : aux_sym_6119 (Fin g) M) : (aux_sym_1156 M Ω r / κ) ^ 4 ∈ Submodule.span K (Set.range fun r => aux_sym_1156 M Ω r / κ) := by
  obtain ⟨c, hc, hc'⟩ := complex_card_eq_of_matrix_lem_3 h
  have card : (Fintype.card (aux_sym_6119 (Fin g) 2) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have small : ex (1 / (4 : ℕ) ^ 2) ∈ K := by
    obtain ⟨j, rfl⟩ := hM
    exact aux_eq_lem_12971 M₀ ▸ zpow_mem root _
  have phase : ∀ (n : ℤ) l l', ex (n * sym (aux_decl_185 4 l) (aux_decl_185 (ν := Fin g) 4 l')) ∈ K := fun n l l' => by
    convert zpow_mem small (n * (l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1)) using 1
    rw [← eq_of_complex_lem_414, aux_decl_185, aux_decl_185, aux_sym_6445.aux_eq_lem_6377, aux_sym_6445.aux_eq_lem_9227, aux_sym_6445.aux_eq_lem_5543]
    congr 1
    push_cast
    ring
  have aux_sym_2168 : ∀ l, aux_sym_5846 l = aux_decl_185 (ν := Fin g) 4 ((4 : ℤ) • l) := fun l => by
    rw [aux_decl_185, aux_sym_6445.aux_eq_lem_10001, smul_smul]
    norm_num
  have aux_sym_8482 : ∀ l, aux_decl_185 2 l = aux_decl_185 (ν := Fin g) 4 ((2 : ℤ) • l) := fun l => by
    rw [aux_decl_185, aux_decl_185, aux_sym_6445.aux_eq_lem_10001, smul_smul]
    norm_num
  have coeff : ∀ b, c b / κ ^ 3 ∈ K := fun b => by
    obtain ⟨b', hb⟩ := Function.ne_iff.1 (aux_ne_zero_lem_1156 h even_two two_ne_zero 0)
    rw [aux_eq_lem_13289 h, aux_sym_79, zero_add] at hb
    have ne : aux_sym_296 2 Ω (aux_decl_185 2 (aux_sym_6445.up b' - aux_sym_6445.up b)) b ≠ 0 := by
      have e : aux_decl_185 2 (aux_sym_6445.up b' - aux_sym_6445.up b) + aux_sym_283 b = aux_sym_283 b' := by
        rw [aux_sym_6445.aux_sym_10726, aux_sym_6445.aux_sym_10726, aux_decl_185, ← smul_add, ← aux_sym_6445.aux_lem_8507, sub_add_cancel]
      rw [aux_eq_lem_13289 h, aux_sym_79, e]
      exact mul_ne_zero (aux_sym_6445.aux_ne_zero_lem_866 _) (right_ne_zero_of_mul hb)
    have e := hc' b (aux_decl_185 2 (aux_sym_6445.up b' - aux_sym_6445.up b))
    generalize aux_sym_6445.up b' - aux_sym_6445.up b = l at ne e
    have value : aux_sym_296 2 Ω (aux_decl_185 2 l) b / κ ∈ K := by
      obtain ⟨n, r, e⟩ := eq_of_matrix_complex_lem_154 h four_ne_zero (by norm_num : 2 ∣ 4) ((2 : ℤ) • l) b
      rw [aux_sym_8482, e, mul_div_assoc]
      exact mul_mem (zpow_mem small n) (four r)
    have sum : c b * aux_sym_296 2 Ω (aux_decl_185 2 l) b / κ ^ 4 ∈ K := by
      rw [e, Finset.sum_div]
      refine sum_mem fun d _ => ?_
      have e' : (1 / 2 : ℝ) • (aux_decl_185 2 l + aux_sym_5846 (aux_sym_6445.up d)) = aux_decl_185 4 (l + (2 : ℤ) • aux_sym_6445.up d) := by
        rw [aux_decl_185, aux_decl_185, aux_sym_6445.aux_lem_8507, aux_sym_6445.aux_eq_lem_10001]
        push_cast
        module
      obtain ⟨n, r, e''⟩ := eq_of_matrix_complex_lem_281 h four_ne_zero (l + (2 : ℤ) • aux_sym_6445.up d)
      rw [mul_div_assoc, mul_div_assoc, mul_div_assoc, ← div_pow, e', e'', mul_div_assoc]
      refine mul_mem ?_ (mul_mem (aux_sym_6445.aux_lem_5761 _ ▸ zpow_mem (neg_mem (one_mem _)) _) (mul_mem ?_
        (pow_mem (mul_mem (zpow_mem small n) (four r)) 4)))
      · have := phase (-2) ((2 : ℤ) • aux_sym_6445.up b) ((4 : ℤ) • aux_sym_6445.up d)
        rwa [← aux_sym_2168, ← aux_sym_8482, aux_decl_185, ← aux_sym_6445.aux_sym_10726, Int.cast_neg, Int.cast_ofNat] at this
      · simpa only [← aux_sym_2168, ← aux_sym_8482, Int.cast_one, one_mul] using phase 1 ((4 : ℤ) • aux_sym_6445.up d) ((2 : ℤ) • l)
    convert div_mem sum value using 1
    field_simp
  have mem : ∀ b, aux_sym_296 2 Ω (aux_decl_185 M ((2 : ℤ) • aux_sym_6445.up r)) b / κ ∈
      Submodule.span K (Set.range fun r => aux_sym_1156 M Ω r / κ) := fun b => by
    obtain ⟨n, r, e⟩ := eq_of_matrix_complex_lem_154 h M₀ (dvd_trans (by norm_num : 2 ∣ 4) hM) ((2 : ℤ) • aux_sym_6445.up r) b
    rw [e, mul_div_assoc]
    exact Submodule.smul_mem _ (⟨_, zpow_mem root n⟩ : K) (Submodule.subset_span ⟨r, rfl⟩)
  rw [aux_decl_185, aux_sym_6445.aux_eq_lem_10001, smul_comm, ← aux_sym_6445.aux_sym_10726] at mem
  have e₁ := hc (((2 : ℤ) : ℝ) • aux_sym_283 r)
  rw [smul_smul, show (1 / 2 : ℝ) * (2 : ℤ) = 1 by norm_num, one_smul] at e₁
  have e : (aux_sym_1156 M Ω r / κ) ^ 4 = Fintype.card (aux_sym_6119 (Fin g) 2) * aux_sym_4578 Ω (aux_sym_283 r) ^ 4 /
      (κ ^ 4 * Fintype.card (aux_sym_6119 (Fin g) 2)) := by
    rw [aux_sym_1156]
    field_simp
  rw [e, e₁, Finset.sum_div]
  refine sum_mem fun b _ => ?_
  convert Submodule.smul_mem _ (⟨_, div_mem (coeff b) (natCast_mem K (Fintype.card (aux_sym_6119 (Fin g) 2)))⟩ : K)
    (mem b) using 1
  simp only [Subfield.smul_def, smul_eq_mul]
  field_simp

theorem number_field_finrank_le_of_matrix_lem (M₀ : M ≠ 0) (h₄ : 4 ∣ M) {k : ℕ} (hk : k ≠ 0) (Ω : Matrix (Fin g) (Fin g) ℂ)
    (h : AuxNs1421 Ω) (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : aux_sym_10374 g M → L)
    (hy : ringHomComplexDef_4 i (matrixComplexDef_138 M Ω) y) :
    ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (z : AuxNs4635 g (M * k) L'),
      z.Ω = Ω ∧ z.i.comp (algebraMap L L') = i ∧ finrank L L' ≤ auxDef_7278 g (M * k) := by
  obtain ⟨κ, hκ⟩ := hy
  have N₀ : M * k ≠ 0 := mul_ne_zero M₀ hk
  have value : ∀ b : aux_sym_6119 (Fin g) M,
      ex (1 / M ^ 2) ^ (∑ i, (b.1 i : ℕ) * (b.2 i : ℕ)) * aux_sym_1156 M Ω b = κ * i (y b) := fun b =>
    aux_eq_lem_4191 b ▸ (aux_eq_lem_6215 h.1 b).symm.trans (congrFun hκ b)
  have aux_sym_6518 : κ ≠ 0 := by
    rintro rfl
    refine aux_ne_zero_lem_1156 (Ω := Ω) h (even_iff_two_dvd.2 (dvd_trans (by norm_num) h₄)) M₀ 0 (funext fun b => ?_)
    have e : aux_sym_4578 Ω (aux_sym_283 b) = 0 :=
      (mul_eq_zero.1 ((value b).trans (zero_mul _))).resolve_left (pow_ne_zero _ (aux_sym_6445.aux_ne_zero_lem_866 _))
    rw [aux_eq_lem_13289 h, aux_sym_79, zero_add, e, mul_zero, Pi.zero_apply]
  let := i.toAlgebra
  let u : Unit → ℂ := fun _ => ex (1 / (M * k : ℕ) ^ 2)
  obtain ⟨aux_sym_4056, le₁⟩ := intermediate_field_finrank_le_of_complex_lem_2 (K := L) (y := u) (n := fun _ => 2 * (M * k) ^ 2)
    (fun _ => Nat.le_mul_of_pos_right 2 (by positivity)) fun _ => by
      have : ((M * k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N₀
      rw [← zpow_natCast, ← eq_of_complex_lem_414, aux_sym_6445.eq_of_complex_lem_13 (t := 0) 1 (by
        rw [Int.cast_natCast, Nat.cast_mul 2, Nat.cast_pow]
        field_simp
        norm_num), aux_sym_6445.aux_eq_lem_5043]
      exact Submodule.subset_span (Set.mem_insert _ _)
  set E := IntermediateField.adjoin L (Set.range u)
  have root : ex (1 / (M * k : ℕ) ^ 2) ∈ E := IntermediateField.subset_adjoin _ _ ⟨(), rfl⟩
  have aux_sym_8209 : ex (1 / M ^ 2) ∈ E := aux_eq_lem_12971 N₀ ▸ zpow_mem root _
  have four : ∀ d : aux_sym_6119 (Fin g) 4, aux_sym_4578 Ω (aux_sym_283 d) / κ ∈ E := fun d => by
    obtain ⟨j, hj⟩ := h₄
    have e : aux_sym_283 d = aux_decl_185 M ((j : ℤ) • aux_sym_6445.up d) := by
      have : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hj ▸ M₀))
      rw [aux_sym_6445.aux_sym_10726, aux_decl_185, aux_sym_6445.aux_eq_lem_10001, smul_smul, hj]
      congr 1
      push_cast
      field_simp
    obtain ⟨n, r, e'⟩ := eq_of_matrix_complex_lem_281 h M₀ ((j : ℤ) • aux_sym_6445.up d)
    rw [e, e', mul_div_assoc]
    refine mul_mem (zpow_mem aux_sym_8209 n) ?_
    convert div_mem (E.algebraMap_mem (y r)) (pow_mem aux_sym_8209 (∑ i, (r.1 i : ℕ) * (r.2 i : ℕ))) using 1
    rw [div_eq_div_iff aux_sym_6518 (pow_ne_zero _ (aux_sym_6445.aux_ne_zero_lem_866 _)), mul_comm, value, mul_comm]
    rfl
  let x : aux_sym_6119 (Fin g) (M * k) → ℂ := fun r => aux_sym_1156 (M * k) Ω r / κ
  obtain ⟨aux_sym_2722, le₂⟩ := intermediate_field_finrank_le_of_complex_lem_2 (K := E) (y := x) (n := fun _ => 4) (fun _ => by norm_num) fun r =>
    Submodule.span_mono (Set.subset_insert _ _)
      (submodule_mem_of_matrix_subfield_lem h aux_sym_6518 (K := E.toSubfield) four N₀ (h₄.mul_right k) root r)
  set F := IntermediateField.adjoin E (Set.range x)
  have : FiniteDimensional L F := FiniteDimensional.trans L E F
  refine ⟨F, inferInstance, NumberField.of_module_finite L F, inferInstance,
    ⟨Ω, algebraMap F ℂ, fun r => ⟨x r, IntermediateField.subset_adjoin _ _ ⟨r, rfl⟩⟩, h,
      ⟨algebraMap E F ⟨_, root⟩, rfl⟩, κ, aux_sym_6518, funext fun r => (mul_div_cancel₀ _ aux_sym_6518).symm⟩, rfl, rfl, ?_⟩
  have := Module.Free.of_divisionRing E F
  rw [← finrank_mul_finrank L E F]
  exact Nat.mul_le_mul (le₁.trans_eq (by simp)) (le₂.trans_eq (by simp [two_mul, pow_add]))

end AuxNs4304
