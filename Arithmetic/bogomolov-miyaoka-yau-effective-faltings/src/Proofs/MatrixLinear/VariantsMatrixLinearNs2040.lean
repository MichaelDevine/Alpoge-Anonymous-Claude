import Proofs.MatrixLinear.VariantsConvexMeasureNs26
import Proofs.MatrixLinear.MatrixLinearNs86MatrixLinearEqPart13
import Proofs.CoreArithmetic.MatrixLinearNs86CoreArithmeticEqPart4
import Proofs.CoreArithmetic.MatrixLinearNs86Split

namespace Arithmetic2.CoreArithmeticNs3662.Variants

open Module MatrixLinearNs86
open scoped Classical

set_option linter.unusedVariables false

section
variable {k F : Type} [Field k] [Field F] [Algebra k F] (X : Frame k F) {r : ℕ}

def MatrixLinearNs2040 (n : ℤ) (P : Place k F) (z : F) (e : ℕ → F) : Prop := ∀ j : ℕ, e j ∈ X.R n (Finsupp.single P ((j : ℤ) + 1)) ∧
  ((n = 1 ∧ j = 0 ∧ e j = 0) ∨ ∀ i, coeff_eq_lem_6 X n z P (matrix_linear_eq_lem_8260 i) (e j) = if i = j then 1 else 0)

def IsMatrixLinearPropPred18 (n : ℤ) (a : Derivation ℤ F F) (D : Finset (Place k F)) (z : Place k F → F) (N : ℕ) (q : Fin r → F)
    (τ : k) : Prop := ∃ e, (∀ P ∈ D, MatrixLinearNs2040 X n P (z P) (e P)) ∧ IsCoreArithmeticPropPred56 X n a D z N e q τ

variable [MatrixLinearNs232 k F]

theorem matrix_linear_eq_lem_12280 (cl : LinearRecurrenceNs64) (co : IsMatrixLinearIffPred34) (X : Frame k F) {P : Place k F} {z : F} (hz : P.nat_deg_exists_lem z = 1)
    (n i l : ℤ) : coeff_eq_lem_6 X n z P i (z ^ l * X.D z ^ n) = if i = l then 1 else 0 := by
  rw [coeff_eq_lem_6, mul_div_assoc, div_self (zpow_ne_zero n (X.matrix_linear_ne_zero_lem_434 cl.val_fld_270 cl.val_fld_2444 cl.val_fld_2134 P hz)),
    (co k F X P z hz).2.2.1, ← (algebraMap k F).map_one, (co k F X P z hz).2.2.2.1]
  simp only [sub_eq_zero]

theorem matrix_linear_exists_lem_1126 (cl : LinearRecurrenceNs64) (co : IsMatrixLinearIffPred34) {P : Place k F} {z : F} (hz : P.nat_deg_exists_lem z = 1) : ∃ e, MatrixLinearNs2040 X 1 P z e := by
  have : ∀ j : ℕ, ∃ f, f ∈ X.R 1 (Finsupp.single P (((j + 1 : ℕ) : ℤ) + 1)) ∧
      ∀ i, coeff_eq_lem_6 X 1 z P (matrix_linear_eq_lem_8260 i) f = if i = j + 1 then 1 else 0 := fun j => by
    obtain ⟨f, f1, f2⟩ := (cl.core_arithmetic_eq_lem_1738 k F X X.K {P} fun _ => z ^ matrix_linear_eq_lem_8260 (j + 1) * X.D z ^ (1 : ℤ)).2 fun q hq => by
      obtain ⟨c, rfl⟩ := cl.val_fld_4084 k F q fun Q => by simpa using (artin_galois_iff_lem_136 cl).1 hq Q
      have := matrix_linear_eq_lem_12280 cl co X hz 1 (-1) (matrix_linear_eq_lem_8260 (j + 1))
      rw [if_neg (by rw [matrix_linear_eq_lem_8260]; omega), coeff_eq_lem_6, zpow_one] at this
      rw [Finset.sum_singleton, mul_comm, (cl.val_fld_5768 k F X P _ 0 c).2, (co k F X P z hz).2.2.2.2.2.2.2.2.2,
        zpow_one, this, mul_zero]
    have h : ∀ l < 0, coeff_eq_lem_6 X 1 z P l f = if l = matrix_linear_eq_lem_8260 (j + 1) then 1 else 0 := fun l hl => by
      have := (core_arithmetic_iff_lem_658 X co hz 1 0 _).1 (by simpa only [zero_sub, one_mul] using f1 P (by simp)) l hl
      rwa [← core_arithmetic_iff_lem_474 X co hz, map_sub, sub_eq_zero, core_arithmetic_iff_lem_474, core_arithmetic_iff_lem_474, matrix_linear_eq_lem_12280 cl co X hz] at this
    refine ⟨f, (artin_galois_iff_lem_136 cl).2 fun Q => ?_, fun i => ?_⟩
    · by_cases c : Q = P
      · subst c
        refine (core_arithmetic_iff_lem_658 X co hz 1 _ _).2 fun l hl => ?_
        rw [Finsupp.single_eq_same] at hl
        rw [h l (by omega), if_neg (by rw [matrix_linear_eq_lem_8260]; omega)]
      · simpa [Finsupp.single_eq_of_ne c] using f2 Q (by simpa using c)
    · rw [h _ (by rw [matrix_linear_eq_lem_8260]; omega)]
      simp only [matrix_linear_eq_lem_8260, neg_inj, add_left_inj, Nat.cast_inj]
  choose e e1 e2 using this
  refine ⟨fun j => j.casesOn 0 e, ?_⟩
  rintro (_ | j)
  exacts [⟨zero_mem _, Or.inl ⟨rfl, rfl, rfl⟩⟩, ⟨e1 j, Or.inr (e2 j)⟩]

theorem matrix_linear_eq_lem_2870 (cl : LinearRecurrenceNs64) (co : IsMatrixLinearIffPred34) {n : ℤ} {z : Place k F → F} (hz : ∀ P : Place k F, P.nat_deg_exists_lem (z P) = 1)
    {P : Place k F} {e : ℕ → F} (he : MatrixLinearNs2040 X n P (z P) e) (j : ℕ) (Q : Place k F) (i : ℕ) :
    coeff_eq_lem_6 X n (z Q) Q (matrix_linear_eq_lem_8260 i) (e (j + 1)) = if P = Q ∧ j + 1 = i then 1 else 0 := by
  by_cases c : Q = P
  · simp [c, (he (j + 1)).2.resolve_left (by simp), eq_comm]
  · rw [if_neg fun h => c h.1.symm]
    exact (core_arithmetic_iff_lem_658 X co (hz Q) n 0 _).1 (by simpa [Finsupp.single_eq_of_ne c] using (artin_galois_iff_lem_136 cl).1 (he (j + 1)).1 Q) _
      (by rw [matrix_linear_eq_lem_8260]; omega)

theorem matrix_linear_exists_of_submodule_lem_10 (cl : LinearRecurrenceNs64) (co : IsMatrixLinearIffPred34) (la : IsMatrixLinearExistsPred214) (lo : IsMatrixLinearExistsPred52) {d : Derivation ℤ k k}
    {a : Derivation ℤ F F} {D : Finset (Place k F)} {z : Place k F → F} {N : ℕ} {e : Place k F → ℕ → F}
    {q : Fin r → F} (ha : ConvexMeasureNs256 d a) (hp : CoreArithmeticNs524 a D z N) (he : ∀ P ∈ D, MatrixLinearNs2040 X 1 P (z P) (e P))
    (hq : Submodule.span k (Set.range q) = X.R 1 0) : ∃ τ, IsCoreArithmeticPropPred56 X 1 a D z N e q τ := by
  have : ∀ i, ∃ m : Fin r → k, ∑ j, m j • q j = sum_eq_lem_6 X 1 a (q i) -
      ∑ x ∈ D, ∑ j ∈ Finset.range N, coeff_eq_lem_6 X 1 (z x) x (matrix_linear_eq_lem_8260 j) (sum_eq_lem_6 X 1 a (q i)) • e x j := fun i => by
    have submoduleMatrixMatrixDef_2 : ∀ P : Place k F, P.suppSumProdDef (0 - 1 * X.K P) (q i) := fun P => by
      simpa using (artin_galois_iff_lem_136 cl).1 (hq.le (Submodule.subset_span ⟨i, rfl⟩)) P
    have off : ∀ (P : Place k F) (c : Place k F → ℕ → k), P.suppSumProdDef (0 - 1 * X.K P)
        (∑ x ∈ D.erase P, ∑ j ∈ Finset.range N, c x j • e x j) := fun P c =>
      P.sum_mem_lem_1008 cl.artinGaloisDef_482 _ _ _ fun x hx => P.sum_mem_lem_1008 cl.artinGaloisDef_482 _ _ _ fun j _ => combinatorics_graph_prop_lem_968 cl _ (by
        simpa [Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hx).symm] using
          (artin_galois_iff_lem_136 cl).1 (he x (Finset.mem_of_mem_erase hx) j).1 P)
    refine (Submodule.mem_span_range_iff_exists_fun k).1 (hq.ge ((artin_galois_iff_lem_136 cl).2 fun P => ?_))
    by_cases c : P ∈ D
    · have matrix_linear_mem_lem_1776 := (hp.1 P c).1
      have d0 := X.matrix_linear_ne_zero_lem_434 cl.val_fld_270 cl.val_fld_2444 cl.val_fld_2134 P matrix_linear_mem_lem_1776
      have abelianHeightsDef_526 : coeff_eq_lem_6 X 1 (z P) P (matrix_linear_eq_lem_8260 0) (sum_eq_lem_6 X 1 a (q i)) = 0 := by
        obtain ⟨a1, -, -, -, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148, -, -, artin_galois_le_lem_2288, -⟩ := co k F X P _ matrix_linear_mem_lem_1776
        have h1 := (((lo k F X d _ (core_arithmetic_prop_lem_3708 (X := X) ha (-(a (z P) / X.D (z P))))).2 P _ matrix_linear_mem_lem_1776).2.1
          (Or.inl (by simp [d0])) _).1 ((artin_galois_le_lem_2288 1 0 _).1 (submoduleMatrixMatrixDef_2 P))
        rw [coeff_eq_lem_6, ((la k F X).2.2.2 d a ha).2 1 _ _ d0]
        generalize q i / X.D (z P) ^ (1 : ℤ) = h at h1
        rw [show a h + ((1 : ℤ) : F) * (X.D (a (z P)) / X.D (z P)) * h =
          (a + mvpoly_poly_val_exists_lem X (-(a (z P) / X.D (z P)))) h + X.D (a (z P) * h) / X.D (z P) by simp; ring, a1, polynomial_rings_exists_lem_148,
          (polynomial_rings_le_lem_1056 _ _).1 h1 _ (by decide)]
        simp [matrix_linear_eq_lem_8260]
      rw [← Finset.add_sum_erase _ _ c, ← sub_sub]
      refine P.matrix_linear_eq_lem_4472 cl.val_eq_lem_308 cl.artinGaloisDef_482 ((core_arithmetic_iff_lem_658 X co matrix_linear_mem_lem_1776 1 0 _).2 fun l hl => ?_) (off P _)
      obtain ⟨i', rfl⟩ : ∃ i', l = matrix_linear_eq_lem_8260 i' := ⟨(-l - 1).toNat, by rw [matrix_linear_eq_lem_8260]; omega⟩
      rw [← core_arithmetic_iff_lem_474 X co matrix_linear_mem_lem_1776, map_sub, map_sum, Finset.sum_congr rfl
        (g := fun j => if i' = j then coeff_eq_lem_6 X 1 (z P) P (matrix_linear_eq_lem_8260 j) (sum_eq_lem_6 X 1 a (q i)) else 0) fun j _ => by
          rcases (he P c j).2 with ⟨-, rfl, -⟩ | h
          exacts [by simp [abelianHeightsDef_526], by simp [core_arithmetic_iff_lem_474, h]], Finset.sum_ite_eq, core_arithmetic_iff_lem_474]
      split_ifs with h
      · exact sub_self _
      · rw [sub_zero]
        refine (core_arithmetic_iff_lem_658 X co matrix_linear_mem_lem_1776 1 (-N) _).1 (P.sum_mem_lem_1812 (by omega)
          ((((lo k F X d a ha).2 P _ matrix_linear_mem_lem_1776).1 N (hp.1 P c).2 _ _ (submoduleMatrixMatrixDef_2 P)).2 1)) _ ?_
        rw [Finset.mem_range] at h
        rw [matrix_linear_eq_lem_8260]
        omega
    · refine P.matrix_linear_eq_lem_4472 cl.val_eq_lem_308 cl.artinGaloisDef_482 ?_ (Finset.erase_eq_of_notMem c ▸ off P _)
      simpa using (((lo k F X d a ha).2 P _ (P.matrix_linear_exists_lem_1188 cl.val_fld_3306)).2.1 (hp.2 P c) _).2 1 (by simpa using submoduleMatrixMatrixDef_2 P)
  choose m hm using this
  exact ⟨_, Matrix.of m, fun i => eq_add_of_sub_eq (hm i).symm, rfl⟩

end

def IsMatrixLinearExistsPred282 : Prop := CoreArithmeticNs3454 fun k F _ _ _ _ X => ∀ f (D : Finset (Place k F)) z N, D.Nonempty →
  CoreArithmeticNs524 (mvpoly_poly_val_exists_lem X f) D z N → ∃ σ : k, ∀ n ≥ (1 : ℤ), ∀ (r : ℕ) (q : Fin r → F) τ, IsSubmodulePropPred k q (X.R n 0) →
    IsMatrixLinearPropPred18 X n (mvpoly_poly_val_exists_lem X f) D z N q τ → τ = (matrixLinearDef_210 n : k) * σ

def IsMatrixLinearLtPred24 : Prop := CoreArithmeticNs3454 fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) a (D D' : Finset (Place k F)) z z'
  (N N' : ℕ), ConvexMeasureNs256 d a → CoreArithmeticNs524 a D z N → D ⊆ D' → N < N' → (∀ P ∈ D, z' P = z P) → (∀ P ∈ D', P.nat_deg_exists_lem (z' P) = 1) →
    CoreArithmeticNs524 a D' z' N' ∧ ∀ n (e e' : Place k F → ℕ → F) (r : ℕ) (q : Fin r → F) τ, (∀ P ∈ D, e' P = e P) →
      (∀ P ∈ D', MatrixLinearNs2040 X n P (z' P) (e' P)) → (∀ i, q i ∈ X.R n 0) → IsCoreArithmeticPropPred56 X n a D z N e q τ →
        IsCoreArithmeticPropPred56 X n a D' z' N' e' q τ

def IsDisjointExistsPred : Prop := CoreArithmeticNs3454 fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) (u : k) a a'
  (D D' : Finset (Place k F)) z z' N N', ConvexMeasureNs256 d a → ConvexMeasureNs256 (u • d) a' → CoreArithmeticNs524 a D z N → CoreArithmeticNs524 a' D' z' N' →
    Disjoint D D' → D'.Nonempty → ∃ σ : k, ∀ n ≥ (1 : ℤ), ∀ (r : ℕ) (q : Fin r → F) τ τ', IsSubmodulePropPred k q (X.R n 0) →
      IsMatrixLinearPropPred18 X n a D z N q τ → IsMatrixLinearPropPred18 X n a' D' z' N' q τ' → τ' = u * τ + (matrixLinearDef_210 n : k) * σ

def IsMatrixDetSumNeZeroPred2 : Prop := CoreArithmeticNs3454 fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) a (D : Finset (Place k F)) z N n
  (r : ℕ) (q : Fin r → F) (g : Matrix (Fin r) (Fin r) k) τ, ConvexMeasureNs256 d a → (∀ P ∈ D, P.nat_deg_exists_lem (z P) = 1) →
    (∀ i, q i ∈ X.R n 0) → g.det ≠ 0 → IsMatrixLinearPropPred18 X n a D z N q τ →
      IsMatrixLinearPropPred18 X n a D z N (fun i => ∑ j, g i j • q j) (τ + d g.det / g.det)

open MatrixLinearNs1862 in
theorem matrix_linear_eq_lem_2000 : LinearRecurrenceNs64 → IsMatrixLinearIffPred34 → IsMatrixDetAbsExistsPred10 → IsMatrixDetSumNeZeroPred2 := by
  intro _ hC matrix_eq_zero_lem_168 k F _ _ _ _ X d a D z N n r q g τ hl hz hq hg hH
  obtain ⟨e, he, m, artin_galois_le_lem_3434, hτ⟩ := hH
  have hu : IsUnit g.det := isUnit_iff_ne_zero.mpr hg
  refine ⟨e, he, (g * m + g.map d) * g⁻¹, fun i => ?_, ?_⟩
  · beta_reduce at artin_galois_le_lem_3434 ⊢
    have hc : ∀ x ∈ D, ∀ j : ℕ, coeff_eq_lem_6 X n (z x) x (matrix_linear_eq_lem_8260 j) (sum_eq_lem_6 X n a (∑ l, g i l • q l)) =
        ∑ l, g i l * coeff_eq_lem_6 X n (z x) x (matrix_linear_eq_lem_8260 j) (sum_eq_lem_6 X n a (q l)) := by
      intro x hx j
      obtain ⟨L, hL⟩ := matrix_linear_eq_lem_13664 hC X x (hz x hx) n (matrix_linear_eq_lem_8260 j)
      have h0 : ∀ l, L (q l) = 0 := fun l => (hL _).symm.trans (matrix_linear_eq_zero_lem_810 hC X x (hz x hx) n j (hq l))
      simp only [hL, sum_eq_lem_10 X n hl, map_sum, map_add, map_smul, h0, smul_eq_mul, mul_zero, add_zero]
    have hp : ∑ x ∈ D, ∑ j ∈ Finset.range N, coeff_eq_lem_6 X n (z x) x (matrix_linear_eq_lem_8260 j) (sum_eq_lem_6 X n a (∑ l, g i l • q l)) • e x j =
        ∑ l, g i l • ∑ x ∈ D, ∑ j ∈ Finset.range N, coeff_eq_lem_6 X n (z x) x (matrix_linear_eq_lem_8260 j) (sum_eq_lem_6 X n a (q l)) • e x j := by
      rw [Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun j _ => by rw [hc x hx j, Finset.sum_smul]]
      simp only [Finset.smul_sum, smul_smul]
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
    have hr : ∑ l, g i l • sum_eq_lem_6 X n a (q l) = ∑ l, g i l • (∑ j, m l j • q j +
        ∑ x ∈ D, ∑ j ∈ Finset.range N, coeff_eq_lem_6 X n (z x) x (matrix_linear_eq_lem_8260 j) (sum_eq_lem_6 X n a (q l)) • e x j) :=
      Finset.sum_congr rfl fun l _ => congrArg _ (artin_galois_le_lem_3434 l)
    rw [hp, sum_eq_of_matrix_lem_252, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one, sum_eq_lem_10 X n hl]
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib, Matrix.map_apply]
    rw [← sum_eq_of_matrix_lem_252 g m, hr]
    simp only [smul_add, Finset.sum_add_distrib]
    abel
  · rw [hτ, Matrix.add_mul, Matrix.trace_add, matrix_eq_zero_lem_168 k d r g hg, Matrix.mul_assoc, Matrix.trace_mul_comm,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
    ring

open CoreArithmeticNs1330 in
theorem matrix_linear_mem_lem_658 : LinearRecurrenceNs64 → IsMatrixLinearIffPred34 → IsMatrixLinearExistsPred52 → IsMatrixLinearLtPred24 := by
  intro hL hC hO k F _ _ _ _ X d a D D' z z' N N' hlift mvpoly_poly_log_height_exists_lem_14 hsub hN hz hz'
  have hnew : ∀ P ∈ D', P ∉ D → P.suppSumProdDef 0 (a (z' P)) := by
    intro P hP h_step_hyp_56208
    have hp := P.matrix_linear_exists_lem_1188 hL.val_fld_3306
    refine (((hO k F X d a hlift).2 P P.polynomial_rings_exists_lem_18 hp).2.1 (mvpoly_poly_log_height_exists_lem_14.2 P h_step_hyp_56208) (z' P)).1 (Or.inr ?_)
    rw [hz' P hP]
    norm_num
  refine ⟨⟨fun P hP => ⟨hz' P hP, ?_⟩, fun P hP => mvpoly_poly_log_height_exists_lem_14.2 P fun h => hP (hsub h)⟩, ?_⟩
  · by_cases h_step_hyp_56208 : P ∈ D
    · rw [hz P h_step_hyp_56208]
      exact P.sum_mem_lem_1812 (by omega) (mvpoly_poly_log_height_exists_lem_14.1 P h_step_hyp_56208).2
    · exact P.sum_mem_lem_1812 (by omega) (hnew P hP h_step_hyp_56208)
  intro n e e' r q τ he hpe hq hτ
  have hV : ∀ P ∈ D', ∀ f, P.suppSumProdDef (-(n * X.K P)) f → ∀ l < -((if P ∈ D then N else 0 : ℕ) : ℤ),
      coeff_eq_lem_6 X n (z' P) P l (sum_eq_lem_6 X n a f) = 0 := by
    intro P hP f hf l hl
    obtain ⟨-, -, -, -, IsSumExistsPred28, -, -, -, log_height_le_lem_26, -⟩ := hC k F X P (z' P) (hz' P hP)
    obtain ⟨h1, h2, -, -⟩ := (hO k F X d a hlift).2 P (z' P) (hz' P hP)
    by_cases h_step_hyp_56208 : P ∈ D
    · simp only [h_step_hyp_56208, ↓reduceIte] at hl
      exact core_arithmetic_eq_zero_lem_316 X IsSumExistsPred28 log_height_le_lem_26 ((h1 N (by rw [hz P h_step_hyp_56208]; exact (mvpoly_poly_log_height_exists_lem_14.1 P h_step_hyp_56208).2) _ f hf).2 n) hl
    · simp only [h_step_hyp_56208, ↓reduceIte, Nat.cast_zero] at hl
      exact core_arithmetic_eq_zero_lem_316 X IsSumExistsPred28 log_height_le_lem_26 (M := 0) (by rw [sub_zero]; exact (h2 (hnew P hP h_step_hyp_56208) f).2 n hf) hl
  have hW : ∀ P ∈ D', ∀ j : ℕ, (if P ∈ D then N else 0) ≤ j →
      coeff_eq_lem_6 X n (z' P) P (matrix_linear_eq_lem_8260 j) (sum_eq_lem_6 X n a (e' P j)) - P.mvpoly_poly_tot_deg_exists_lem (z' P) 1 (a (z' P)) * ((matrix_linear_eq_lem_8260 j + n : ℤ) : k) = 0 := by
    intro P hP j hj
    obtain ⟨matrix_linear_le_lem_250, -, hshift, hconst, IsSumExistsPred28, -, -, -, log_height_le_lem_26, -⟩ := hC k F X P (z' P) (hz' P hP)
    have hDz := X.matrix_linear_ne_zero_lem_434 hL.val_fld_270 hL.val_fld_2444 hL.val_fld_2134 P (hz' P hP)
    rcases (hpe P hP j).2 with ⟨rfl, rfl, h0⟩ | h0
    · simp [h0, sum_eq_lem_6, matrix_linear_eq_lem_8260, ← core_arithmetic_iff_lem_474 X hC (hz' P hP)]
    have hreg := core_arithmetic_prop_lem_1436 X (n := n) matrix_linear_le_lem_250 hshift hconst IsSumExistsPred28 log_height_le_lem_26 hDz
      (e := fun l => if l = j then e' P j else z' P ^ matrix_linear_eq_lem_8260 l * X.D (z' P) ^ n) (fun i l => by
        by_cases c : l = j
        · simp [c, h0]
        · simp only [if_neg c, matrix_linear_eq_lem_12280 hL hC X (hz' P hP), matrix_linear_eq_lem_8260, neg_inj, add_left_inj, Nat.cast_inj]) j
    simp only [if_true] at hreg
    have hsplit : e' P j = (e' P j - z' P ^ matrix_linear_eq_lem_8260 j * X.D (z' P) ^ n) + z' P ^ matrix_linear_eq_lem_8260 j * X.D (z' P) ^ n := by ring
    rw [hsplit, CoreArithmeticNs1330.core_arithmetic_eq_lem_296, mvpoly_poly_eq_lem_1564 X matrix_linear_le_lem_250, hV P hP _ hreg _ ?_,
      ((hO k F X d a hlift).2 P (z' P) (hz' P hP)).2.2.2 n (matrix_linear_eq_lem_8260 j) (matrix_linear_eq_lem_8260 j)]
    · simp
    · unfold matrix_linear_eq_lem_8260
      split_ifs at hj ⊢ <;> omega
  have hqr : ∀ (i : Fin r) (P : Place k F), P.suppSumProdDef (-(n * X.K P)) (q i) := fun i P => by
    have h := (hL.val_fld_2362 k F (n • X.K + 0) (q i)).1 (hq i) P
    simpa [Finsupp.smul_apply] using h
  have hrange : Finset.range N ⊆ Finset.range N' := fun j hj =>
    Finset.mem_range.2 ((Finset.mem_range.1 hj).trans_le hN.le)
  obtain ⟨m, hm1, matrix_linear_eq_zero_lem_508⟩ := hτ
  unfold IsCoreArithmeticPropPred56 IsMatrixLinearPropPred88
  beta_reduce at hm1 matrix_linear_eq_zero_lem_508 ⊢
  refine ⟨m, fun i => (hm1 i).trans ?_, matrix_linear_eq_zero_lem_508.trans ?_⟩
  · congr 1
    calc ∑ x ∈ D, ∑ j ∈ Finset.range N, coeff_eq_lem_6 X n (z x) x (matrix_linear_eq_lem_8260 j) (sum_eq_lem_6 X n a (q i)) • e x j
        = ∑ x ∈ D, ∑ j ∈ Finset.range N, coeff_eq_lem_6 X n (z' x) x (matrix_linear_eq_lem_8260 j) (sum_eq_lem_6 X n a (q i)) • e' x j :=
          Finset.sum_congr rfl fun x hx => by rw [hz x hx, he x hx]
      _ = ∑ x ∈ D, ∑ j ∈ Finset.range N', coeff_eq_lem_6 X n (z' x) x (matrix_linear_eq_lem_8260 j) (sum_eq_lem_6 X n a (q i)) • e' x j :=
          Finset.sum_congr rfl fun x hx => Finset.sum_subset hrange  fun j _ h_le_hyp_8252 => by
            rw [hV x (hsub hx) _ (hqr i x) _ (by simp only [hx, ↓reduceIte]; simp at h_le_hyp_8252; unfold matrix_linear_eq_lem_8260; omega),
              zero_smul]
      _ = _ := Finset.sum_subset hsub fun x hx hxD => Finset.sum_eq_zero fun j _ => by
            rw [hV x hx _ (hqr i x) _ (by simp only [hxD, ↓reduceIte, Nat.cast_zero]; unfold matrix_linear_eq_lem_8260; omega), zero_smul]
  · congr 1
    calc ∑ x ∈ D, ∑ j ∈ Finset.range N, (coeff_eq_lem_6 X n (z x) x (matrix_linear_eq_lem_8260 j) (sum_eq_lem_6 X n a (e x j)) -
          x.mvpoly_poly_tot_deg_exists_lem (z x) 1 (a (z x)) * ((matrix_linear_eq_lem_8260 j + n : ℤ) : k))
        = ∑ x ∈ D, ∑ j ∈ Finset.range N, (coeff_eq_lem_6 X n (z' x) x (matrix_linear_eq_lem_8260 j) (sum_eq_lem_6 X n a (e' x j)) -
          x.mvpoly_poly_tot_deg_exists_lem (z' x) 1 (a (z' x)) * ((matrix_linear_eq_lem_8260 j + n : ℤ) : k)) :=
          Finset.sum_congr rfl fun x hx => by rw [hz x hx, he x hx]
      _ = ∑ x ∈ D, ∑ j ∈ Finset.range N', (coeff_eq_lem_6 X n (z' x) x (matrix_linear_eq_lem_8260 j) (sum_eq_lem_6 X n a (e' x j)) -
          x.mvpoly_poly_tot_deg_exists_lem (z' x) 1 (a (z' x)) * ((matrix_linear_eq_lem_8260 j + n : ℤ) : k)) :=
          Finset.sum_congr rfl fun x hx => Finset.sum_subset hrange  fun j _ h_le_hyp_8252 =>
            hW x (hsub hx) j (by simp only [hx, ↓reduceIte]; simpa using h_le_hyp_8252)
      _ = _ := Finset.sum_subset hsub fun x hx hxD => Finset.sum_eq_zero fun j _ =>
            hW x hx j (by simp only [hxD, ↓reduceIte]; omega)

theorem matrix_linear_mem_lem_752 : LinearRecurrenceNs64 → IsMatrixLinearIffPred34 → IsMatrixLinearExistsPred214 → IsMatrixLinearLtPred24 → IsMatrixLinearExistsPred282 → IsDisjointExistsPred := by
  intro cl co la en IsNormLePred22 k F _ _ _ _ X d u a a' D D' z z' N N' ha ha' hp hp' hd coeff_ne_zero_of_val_lem
  have nm : ∀ P ∈ D', P ∉ D := fun P h => Finset.disjoint_right.1 hd h
  have hz : ∀ P ∈ D ∪ D', P.nat_deg_exists_lem (if P ∈ D then z P else z' P) = 1 := fun P hP => by
    split_ifs with h
    exacts [(hp.1 P h).1, (hp'.1 P (by simpa [h] using hP)).1]
  obtain ⟨p1, e1⟩ := en k F X d a D (D ∪ D') z _ N (N + N' + 1) ha hp Finset.subset_union_left (by omega)
    (fun P h => if_pos h) hz
  obtain ⟨p2, e2⟩ := en k F X _ a' D' (D ∪ D') z' _ N' (N + N' + 1) ha' hp' Finset.subset_union_right (by omega)
    (fun P h => if_neg (nm P h)) hz
  obtain ⟨f, hf⟩ : ∃ f, mvpoly_poly_val_exists_lem X f = a' + algebraMap k F (-u) • a := ⟨_, by
    rw [map_neg, neg_smul, ← sub_eq_add_neg, eq_sub_iff_add_eq']
    exact (((la k F X).2.2.2 _ _ (matrix_linear_prop_lem_6 ha u)).1 a' ha').symm⟩
  obtain ⟨σ, hσ⟩ := IsNormLePred22 k F X f _ _ _ (coeff_ne_zero_of_val_lem.mono Finset.subset_union_right) (hf ▸ p2.add cl (p1.smul cl _))
  refine ⟨σ, fun n hn r q τ τ' hq ⟨e, he, h⟩ ⟨e', matrix_linear_eq_zero_lem_1192, h'⟩ => ?_⟩
  have core_arithmetic_eq_lem_16174 : ∀ P ∈ D ∪ D', MatrixLinearNs2040 X n P (if P ∈ D then z P else z' P) (if P ∈ D then e P else e' P) := fun P hP => by
    split_ifs with c
    exacts [he P c, matrix_linear_eq_zero_lem_1192 P (by simpa [c] using hP)]
  have injDef_100 : ∀ i, q i ∈ X.R n 0 := fun i => hq.2 ▸ Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨m, m1, log_sum_prod_exists_lem⟩ := e1 n e _ r q τ (fun P h => if_pos h) core_arithmetic_eq_lem_16174 injDef_100 h
  obtain ⟨m', h_step_hyp_12540, h_step_hyp_59498⟩ := e2 n e' _ r q τ' (fun P h => if_neg (nm P h)) core_arithmetic_eq_lem_16174 injDef_100 h'
  have ap : ∀ g, mvpoly_poly_val_exists_lem X f g = a' g + (-u) • a g := fun g => by rw [hf, Algebra.smul_def]; rfl
  have li : ∀ g, sum_eq_lem_6 X n (mvpoly_poly_val_exists_lem X f) g = sum_eq_lem_6 X n a' g + (-u) • sum_eq_lem_6 X n a g := fun g => by
    simp only [sum_eq_lem_6, ap, map_add, X.D.map_smul, smul_add, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    ring
  have lc : ∀ P ∈ D ∪ D', ∀ i g, coeff_eq_lem_6 X n (if P ∈ D then z P else z' P) P i (sum_eq_lem_6 X n (mvpoly_poly_val_exists_lem X f) g) = _ :=
    fun P hP i g => by rw [li, ← core_arithmetic_iff_lem_474 X co (hz P hP), map_add, map_smul, core_arithmetic_iff_lem_474, core_arithmetic_iff_lem_474, smul_eq_mul]
  refine eq_add_of_sub_eq' (Eq.trans (by ring) (hσ n hn r q (τ' + -u * τ) hq ⟨_, core_arithmetic_eq_lem_16174, m' + (-u) • m, fun i => ?_, ?_⟩))
  · simp only []
    rw [Finset.sum_congr (s₁ := D ∪ D') rfl fun P hP => Finset.sum_congr rfl fun j _ => by rw [lc P hP], li]
    refine (congrArg₂ (fun x y => x + (-u) • y) (h_step_hyp_12540 i) (m1 i)).trans ?_
    simp only [smul_add, Finset.smul_sum, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_smul, mul_smul,
      Finset.sum_add_distrib]
    abel
  · rw [log_sum_prod_exists_lem, h_step_hyp_59498, Matrix.trace_add, Matrix.trace_smul, mul_add, add_add_add_comm, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun P hP => ?_)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only []
    rw [lc P hP, ap, (co k F X P _ (hz P hP)).1, (co k F X P _ (hz P hP)).2.1]
    ring

theorem matrix_linear_prop_lem_888 (fl : MatrixLinearStruct368) (matrixLinearDef_486 : SumStruct26) (cc : IsTensorLiouvilleEventuallyPred) (wi : WittSubspaceNs46) :
    LinearRecurrenceNs64 → IsMatrixLinearIffPred34 → IsMatrixLinearExistsPred214 → IsMatrixLinearEqZeroPred40 → IsMatrixLinearIffPred90 → IsMatrixLinearExistsPred282 := by
  intro cl co la abs_ne_zero_lem_124 cs k F _ _ _ hc X f D z N ⟨Q, hQ⟩ hp
  have := hc.val_fld_5046
  obtain ⟨z', hz', hD, hD'⟩ : ∃ z' : Place k F → F, (∀ P : Place k F, P.nat_deg_exists_lem (z' P) = 1) ∧ (∀ P ∈ D, z' P = z P) ∧
      ∀ P ∉ D, z' P = P.polynomial_rings_exists_lem_18 := by
    refine ⟨fun P => if P ∈ D then z P else P.polynomial_rings_exists_lem_18, fun P => ?_, fun P h => if_pos h, fun P h => if_neg h⟩
    by_cases h : P ∈ D
    · simpa [h] using (hp.1 P h).1
    · simpa [h] using P.matrix_linear_exists_lem_1188 cl.val_fld_3306
  let α : F → Place k F → ℤ → k := fun g P i => P.mvpoly_poly_tot_deg_exists_lem (z' P) i (g * X.D (z' P))
  refine ⟨(IsAbsPropPred42 (α 1) (α (X.x * f)) + IsAbsPropPred42 (α f) (α X.x)) / 12, fun n hn r q τ hq ⟨e, he, m, hm, hτ⟩ => ?_⟩
  obtain ⟨Y, hY, hG, ap, hT⟩ := cs k F X n z' hz'
  choose T hT IsMatrixSumEqPred2 using hT
  have sp : T f + T f = T 1 * T (X.x * f) - T (X.x * f) * T 1 + (T f * T X.x - T X.x * T f) :=
    LinearMap.ext fun g => by simpa [hT] using CoreArithmeticNs1078.split la X n f g
  have mvpolyPolyDef_720 : ∀ P i, i < (if P ∈ D.image id then 1 - (N : ℤ) else 0) → α f P i = 0 := fun P i hi => by
    refine ((co k F X P _ (hz' P)).2.2.2.2.1 _ _).1 ?_ i hi
    by_cases h : P ∈ D
    · simpa [h, hD P h] using (hp.1 P h).2
    · simpa [h, hD' P h] using hp.2 P h
  have ta : IsMatrixLinearPropPred88 (fun x i => Y.c (id x) i) (T f) n (fun x => α f (id x) 1) D N e q τ := by
    refine ⟨m, fun i => ?_, hτ.trans (congrArg _ (Finset.sum_congr rfl fun x hx => by simp [hY, hD x hx, hT, α]))⟩
    rw [hT]
    exact (hm i).trans (congrArg _ (Finset.sum_congr rfl fun x hx => by simp [hY, hD x hx]))
  have ap' : ∀ v : Place k F × ℕ →₀ k, ∃ g, ∀ y : Place k F × ℕ, y.1 ∉ D.image id → Y.matrix_linear_eq_of_mvpoly_poly_lem_274 g y = v y := fun v =>
    (ap Q v).imp fun g hg y hy => hg y fun h => hy (by simp [h, hQ])
  have sq : ∀ g, g ∈ Submodule.span k (Set.range q) ↔ ∀ P, Y.G P 0 g := fun g => by simp [hq.2, artin_galois_iff_lem_136 cl, hG]
  rcases hn.eq_or_lt with rfl | hn'
  · have combinatorics_graph_eq_lem_5482 : ∀ P e, MatrixLinearNs2040 X 1 P (z' P) e → ∀ j, Y.matrix_linear_eq_of_mvpoly_poly_lem_274 (e (j + 1)) = Finsupp.single (P, j + 1) 1 := fun P e he j =>
      Finsupp.ext fun y => by simp [WittSubspaceNs1120.matrix_linear_eq_lem_8884, hY, matrix_linear_eq_lem_2870 X cl co hz' he, Finsupp.single_apply, Prod.ext_iff]
    have := matrix_linear_prop_lem_298 fl matrixLinearDef_486 cc wi ⟨fun _ _ _ _ h => h, hq.1, fun g hg => (sq g).2 fun P l hl => by
        rw [← show matrix_linear_eq_lem_8260 (-l - 1).toNat = l by rw [matrix_linear_eq_lem_8260]; omega]
        exact DFunLike.congr_fun hg (P, _),
      fun i P j => (sq _).1 (Submodule.subset_span ⟨i, rfl⟩) P _ (by rw [matrix_linear_eq_lem_8260]; omega),
      fun P j => (matrix_linear_exists_lem_1126 X cl co (hz' P)).elim fun e he => ⟨_, combinatorics_graph_eq_lem_5482 P e he j⟩,
      fun x hx => combinatorics_graph_eq_lem_5482 x _ (hD x hx ▸ he x hx), ap'⟩ (IsMatrixSumEqPred2 f) (IsMatrixSumEqPred2 1) (IsMatrixSumEqPred2 X.x) (IsMatrixSumEqPred2 (X.x * f)) sp mvpolyPolyDef_720 ta
    rw [show matrixLinearDef_210 1 = 1 from rfl, Int.cast_one]
    linear_combination this / 12
  have := abs_ne_zero_lem_124 k F _ _ Y n ∅ ⊤ id D e r q _ _ _ _ _ _ _ _ N τ ⟨hn, fun _ _ _ _ h => h, by simp, by simp, by simp, hq.1,
    fun g => by simp [sq], fun x hx j => ⟨trivial, fun P _ i => ?_⟩, ap'⟩
    (IsMatrixSumEqPred2 f) (IsMatrixSumEqPred2 1) (IsMatrixSumEqPred2 X.x) (IsMatrixSumEqPred2 (X.x * f)) sp (fun P i hi => mvpolyPolyDef_720 P i (by simpa using hi)) ta
  · simp only [Finset.sum_empty, mul_zero, add_zero] at this
    linear_combination this / 12
  · by_cases h : P = x
    · simp [h, hY, hD x hx, (he x hx j).2.resolve_left fun c => hn'.ne' c.1]
    · rw [if_neg fun c => h c.1]
      exact (hG P 0 _).2 (by simpa [Finsupp.single_eq_of_ne h] using (artin_galois_iff_lem_136 cl).1 (he x hx j).1 P) _
        (by rw [matrix_linear_eq_lem_8260]; omega)

end Arithmetic2.CoreArithmeticNs3662.Variants
