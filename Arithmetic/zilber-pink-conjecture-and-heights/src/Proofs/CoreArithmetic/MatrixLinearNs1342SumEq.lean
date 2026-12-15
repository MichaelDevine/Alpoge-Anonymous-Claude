import Proofs.MatrixLinear.MatrixLinearNs1342MatrixLinearIff
import Proofs.MatrixLinear.MatrixLinearNs1342MatrixLinearNs1586
import Proofs.CoreArithmetic.MatrixLinearNs1342MvpolyPolySum

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1342
open Matrix Finset
variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {ϖ u v m : IsMvpolyPolyEqPred104 r} {s : Finset (IsMvpolyPolyEqPred104 r)} {col I : Finset (Fin r)} {i : Fin r}
variable {n : ℕ} {g : Fin n → Fin r} {a b k : Fin (n + 1)} {p q : s}

variable (g) in
def IsHasSumEqPred (k : Fin (n + 1)) : IsMvpolyPolyEqPred104 r := ∑ i with i.1 < k.1, Pi.single (g i) 1
variable (A ϖ g) in
def complex_analytic_eq_lem_4 (m : IsMvpolyPolyEqPred104 r) : Finset (Fin (n + 1)) := {k | ∃ l, IsHasSumEqPred g k ⬝ᵥ wt A ϖ m < IsHasSumEqPred g l ⬝ᵥ wt A ϖ m}
variable (s g) in
def CoreArithmeticNs1070 (a b : Fin (n + 1)) : CombinatoricsGraphNs978 s := of fun p q => if q.1 = p.1 + (IsHasSumEqPred g b - IsHasSumEqPred g a) then 1 else 0
variable (s g) in
def MatrixLinearNs540 (m : IsMvpolyPolyEqPred104 r) : Matrix s (Fin (n + 1)) ℂ := of fun p k => if p.1 = m + IsHasSumEqPred g k then 1 else 0
variable (A ϖ s g) in
def PolynomialRingsNs8 {R : Type} [CommRing R] (x : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : Matrix s s R := of fun p q =>
  if ∀ j ∉ univ.image g, p.1 j = q.1 j then mvpolyPolySumDef_62 x (complex_analytic_eq_lem_4 A ϖ g p) (complex_analytic_eq_lem_4 A ϖ g q) else 0
theorem core_arithmetic_eq_zero_lem_1022 : IsHasSumEqPred g 0 = 0 := by simp [IsHasSumEqPred]
theorem core_arithmetic_eq_zero_lem_296 (i : Fin n) : IsHasSumEqPred g i.succ - IsHasSumEqPred g i.castSucc = Pi.single (g i) 1 := by
  rw [IsHasSumEqPred, IsHasSumEqPred, show univ.filter (fun j : Fin n => j.1 < i.succ.1) = insert i (univ.filter fun j => j.1 < i.castSucc.1) from
    Finset.ext fun j => by simp [Fin.ext_iff]; omega, sum_insert (by simp), add_sub_cancel_right]
theorem core_arithmetic_eq_zero_lem_844 : ∀ j ∉ univ.image g, (IsHasSumEqPred g b - IsHasSumEqPred g a) j = 0 := fun j h => by
  simp [IsHasSumEqPred, Pi.single_eq_of_ne fun e : j = g _ => h (e ▸ mem_image_of_mem g (mem_univ _))]
theorem core_arithmetic_eq_lem_22074 {m m' : IsMvpolyPolyEqPred104 r} (h : ∀ i, wt A ϖ m (g i) = wt A ϖ m' (g i)) : complex_analytic_eq_lem_4 A ϖ g m = complex_analytic_eq_lem_4 A ϖ g m' := by
  simp only [complex_analytic_eq_lem_4, IsHasSumEqPred, sum_dotProduct, single_dotProduct, h]
theorem matrix_eq_lem_584 : (CoreArithmeticNs1070 s g a b)ᵀ = CoreArithmeticNs1070 s g b a := Matrix.ext fun p q => if_congr (by grind) rfl rfl
theorem core_arithmetic_eq_lem_21766 {d d' : s → ℂ} (h : ∀ p q : s, q.1 = p.1 + (IsHasSumEqPred g b - IsHasSumEqPred g a) → d q = d' p) :
    CoreArithmeticNs1070 s g a b * diagonal d = diagonal d' * CoreArithmeticNs1070 s g a b := matrix_linear_iff_lem_452 fun p q n => h p q (ite_ne_right_iff.1 n).1

variable (w : MatrixLinearNs2862 A ϖ s col) (c : A.submatrix g g = CartanMatrix.A n)
include w
theorem matrix_eq_zero_lem_52 (i : Fin n) : zmodDef_102 A ϖ s col (Pi.single (g i) 1) = CoreArithmeticNs1070 s g i.castSucc i.succ := Matrix.ext fun p q => by
  rw [w.matrix_linear_eq_lem_1642, CoreArithmeticNs1070, core_arithmetic_eq_zero_lem_296]; rfl
theorem core_arithmetic_eq_zero_lem_980 (h : MatrixLinearNs42 a b) : CoreArithmeticNs1070 s g a b ∈ complexAnalyticDef_6 A ϖ s col (univ.image g) ∧ CoreArithmeticNs1070 s g a b * CoreArithmeticNs1070 s g a b = 0 := by
  have e := fun i => w.matrix_linear_eq_zero_lem_142 (mem_image_of_mem g (mem_univ i))
  rcases h with h | h
  · obtain ⟨i, rfl, rfl⟩ : ∃ i : Fin n, i.castSucc = a ∧ i.succ = b := ⟨⟨a, by omega⟩, rfl, Fin.ext h⟩
    exact matrix_eq_zero_lem_52 w i ▸ ⟨mvpoly_poly_mem_lem_184 (e i), (w.abs_eq_zero_lem_334 (e i)).2.2⟩
  · obtain ⟨i, rfl, rfl⟩ : ∃ i : Fin n, i.castSucc = b ∧ i.succ = a := ⟨⟨b, by omega⟩, rfl, Fin.ext h⟩
    rw [← matrix_eq_lem_584, ← transpose_mul, ← matrix_eq_zero_lem_52 w i, (w.abs_eq_zero_lem_334 (e i)).2.2]
    exact ⟨w.submodule_mem_lem_360 (e i), rfl⟩
theorem core_arithmetic_eq_lem_2160 {C : CombinatoricsGraphNs978 s} (h : ∀ a b, a ≠ b → C * CoreArithmeticNs1070 s g a b = CoreArithmeticNs1070 s g a b * C) : CoreArithmeticNs782 (complexAnalyticDef_6 A ϖ s col (univ.image g)) C := fun _ m =>
  sub_eq_zero.1 (mem_lowerBounds.1 w.submodule_lt_lem.2 (submoduleDef_184 C ⊥) ⟨fun _ u _ v => have := And.intro (sub_eq_zero.1 u) (sub_eq_zero.1 v)
    sub_eq_zero.2 (Commute.sub_right (.mul_right this.1 this.2) (.mul_right this.2 this.1)), forall_mem_image.2 fun i _ => by
      rw [matrix_eq_zero_lem_52 w, matrix_eq_lem_584]
      exact ⟨sub_eq_zero.2 (h _ _ i.castSucc_lt_succ.ne), sub_eq_zero.2 (h _ _ i.castSucc_lt_succ.ne')⟩⟩ m)
include c
theorem core_arithmetic_eq_zero_lem_936 (k l : Fin (n + 1)) : IsHasSumEqPred g k ⬝ᵥ A *ᵥ IsHasSumEqPred g l =
    1 - (if k = 0 then 1 else 0) - (if l = 0 then 1 else 0) + if k = l then 1 else 0 := by
  induction k using Fin.induction with
  | zero => simp [core_arithmetic_eq_zero_lem_1022, eq_comm]
  | succ i ih =>
    rw [eq_add_of_sub_eq (core_arithmetic_eq_zero_lem_296 i), add_dotProduct, ih, w.supp_coeff_eq_lem_16]
    clear ih
    induction l using Fin.induction with
    | zero => simp [core_arithmetic_eq_zero_lem_1022]
    | succ j ih =>
      rw [eq_add_of_sub_eq (core_arithmetic_eq_zero_lem_296 j), add_dotProduct, show Pi.single (g j) 1 ⬝ᵥ A *ᵥ Pi.single (g i) 1 = CartanMatrix.A n j i by
        simp [← c]]
      simp only [CartanMatrix.A, of_apply, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc, Fin.val_zero] at ih ⊢
      grind
theorem core_arithmetic_mem_lem_862 (h : a ≠ b) : ArtinGaloisNs2632 A (univ.image g) (IsHasSumEqPred g b - IsHasSumEqPred g a) :=
  ⟨by simp only [mulVec_sub, sub_dotProduct, dotProduct_sub, core_arithmetic_eq_zero_lem_936 w c]; grind, core_arithmetic_eq_zero_lem_844⟩
theorem core_arithmetic_mem_lem_778 (h : m ∈ s) (a b : Fin (n + 1)) : IsHasSumEqPred g b ⬝ᵥ wt A ϖ m - IsHasSumEqPred g a ⬝ᵥ wt A ϖ m =
    (if a ∈ complex_analytic_eq_lem_4 A ϖ g m then 1 else 0) - if b ∈ complex_analytic_eq_lem_4 A ϖ g m then 1 else 0 := by
  have k : ∀ a b, IsHasSumEqPred g b ⬝ᵥ wt A ϖ m - IsHasSumEqPred g a ⬝ᵥ wt A ϖ m ≤ 1 := fun a b => (eq_or_ne a b).elim (by simp [·])
    fun e => (sub_dotProduct _ _ _).symm.trans_le (w.up (core_arithmetic_mem_lem_862 w c e) h).2.2
  simp only [complex_analytic_eq_lem_4, mem_filter, mem_univ, true_and]
  split_ifs with u v v
  · obtain ⟨⟨x, u⟩, y, v⟩ := And.intro u v
    linarith [k a y, k b x]
  · obtain ⟨x, u⟩ := u
    linarith [k a b, not_lt.1 (not_exists.1 v x)]
  · obtain ⟨x, v⟩ := v
    linarith [k b a, not_lt.1 (not_exists.1 u x)]
  · linarith [not_lt.1 (not_exists.1 u b), not_lt.1 (not_exists.1 v a)]
theorem core_arithmetic_mem_lem_354 (h : m ∈ s) (i : Fin n) : wt A ϖ m (g i) =
    (if i.castSucc ∈ complex_analytic_eq_lem_4 A ϖ g m then 1 else 0) - if i.succ ∈ complex_analytic_eq_lem_4 A ϖ g m then 1 else 0 := by
  rw [← core_arithmetic_mem_lem_778 w c h, ← sub_dotProduct, core_arithmetic_eq_zero_lem_296, single_dotProduct, one_mul]
theorem core_arithmetic_iff_lem_942 (h : m ∈ s) (e : a ≠ b) : m + (IsHasSumEqPred g b - IsHasSumEqPred g a) ∈ s ↔ a ∈ complex_analytic_eq_lem_4 A ϖ g m ∧ b ∉ complex_analytic_eq_lem_4 A ϖ g m := by
  rw [(w.up (core_arithmetic_mem_lem_862 w c e) h).1, sub_dotProduct, core_arithmetic_mem_lem_778 w c h]
  grind
theorem core_arithmetic_eq_lem_14992 (h : m ∈ s) (e : a ≠ b) (h' : m + (IsHasSumEqPred g b - IsHasSumEqPred g a) ∈ s) :
    complex_analytic_eq_lem_4 A ϖ g (m + (IsHasSumEqPred g b - IsHasSumEqPred g a)) = insert b ((complex_analytic_eq_lem_4 A ϖ g m).erase a) := Finset.ext fun k => by
  have a1 := (core_arithmetic_iff_lem_942 w c h e).1 h'
  have a2 := (core_arithmetic_iff_lem_942 w c h' e.symm).1 (by simpa [add_assoc] using h)
  have a3 := core_arithmetic_mem_lem_778 w c h' k a
  have polynomial_rings_le_lem_1128 := core_arithmetic_mem_lem_778 w c h k a
  simp only [w.coreArithmeticDef_1110, mulVec_sub, dotProduct_sub, core_arithmetic_eq_zero_lem_936 w c] at a3
  grind
theorem core_arithmetic_mem_lem_452 (h : m ∈ s) (e : complex_analytic_eq_lem_4 A ϖ g m = {a}) (b : Fin (n + 1)) :
    m + (IsHasSumEqPred g b - IsHasSumEqPred g a) ∈ s ∧ complex_analytic_eq_lem_4 A ϖ g (m + (IsHasSumEqPred g b - IsHasSumEqPred g a)) = {b} := by
  by_cases q : a = b
  · simpa [← q] using ⟨h, e⟩
  have := (core_arithmetic_iff_lem_942 w c h q).2 (by simp [e, Ne.symm q])
  exact ⟨this, by simp [core_arithmetic_eq_lem_14992 w c h q this, e]⟩
theorem matrix_eq_lem_3008 : PolynomialRingsNs8 A ϖ s g (1 : Matrix _ _ ℂ) = 1 := Matrix.ext fun p q => by
  rw [PolynomialRingsNs8, of_apply, matrix_linear_mem_lem_2708, ← ite_and, one_apply]
  refine if_congr ⟨fun h => Subtype.ext (sub_eq_zero.1 (w.det_deriv_eq_zero_lem (fun j u => sub_eq_zero.2 (h.1 j u)) (forall_mem_image.2 fun i _ => ?_))),
    fun h => h ▸ ⟨fun _ _ => rfl, rfl⟩⟩ rfl rfl
  simpa [core_arithmetic_mem_lem_354 w c p.2, core_arithmetic_mem_lem_354 w c q.2, h.2] using (w.absDef_16 (v := Pi.single (g i) 1) q p).symm
theorem core_arithmetic_eq_of_matrix_lem_372 (h : MatrixLinearNs42 a b) (x : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (t : ℂ) :
    PolynomialRingsNs8 A ϖ s g (x * transvection a b t) = PolynomialRingsNs8 A ϖ s g x * (1 + t • CoreArithmeticNs1070 s g a b) := Matrix.ext fun p q => by
  have e : b ≠ a := by rintro rfl; simp [MatrixLinearNs42] at h
  rw [mul_add, mul_one, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply, ← matrix_eq_lem_584, mul_apply]
  simp only [PolynomialRingsNs8, of_apply, core_arithmetic_mem_of_matrix_lem_20 h, ← core_arithmetic_iff_lem_942 w c q.2 e, transpose_apply, CoreArithmeticNs1070]
  by_cases u : q.1 + (IsHasSumEqPred g a - IsHasSumEqPred g b) ∈ s
  · rw [sum_eq_single ⟨_, u⟩ (fun k _ n => by rw [if_neg (mt Subtype.ext n), mul_zero]) (by simp), core_arithmetic_eq_lem_14992 w c q.2 e u]
    simp +contextual only [u, Pi.add_apply, core_arithmetic_eq_zero_lem_844, if_true, add_zero, not_false_eq_true]
    split_ifs <;> simp
  · rw [sum_eq_zero fun k _ => by rw [if_neg (ne_of_mem_of_not_mem k.2 u), mul_zero]]
    simp [u]
variable (h : m ∈ s) (e : complex_analytic_eq_lem_4 A ϖ g m = {0})
include h e
theorem IsIdealAbsExistsPred (k : Fin (n + 1)) : m + IsHasSumEqPred g k ∈ s ∧ complex_analytic_eq_lem_4 A ϖ g (m + IsHasSumEqPred g k) = {k} := by simpa [core_arithmetic_eq_zero_lem_1022] using core_arithmetic_mem_lem_452 w c h e k
theorem coreArithmeticDef_2210 {κ : Type} (M : Matrix κ s ℂ) (i : κ) (k : Fin (n + 1)) : (M * MatrixLinearNs540 s g m) i k = M i ⟨_, (IsIdealAbsExistsPred w c h e k).1⟩ := by
  rw [mul_apply, sum_eq_single ⟨_, (IsIdealAbsExistsPred w c h e k).1⟩ (fun k _ n => by simp [MatrixLinearNs540, mt Subtype.ext n]) (by simp)]
  simp [MatrixLinearNs540]
theorem complexAnalyticDef_78 : (MatrixLinearNs540 s g m)ᵀ * MatrixLinearNs540 s g m = 1 := Matrix.ext fun k l => (coreArithmeticDef_2210 w c h e _ k l).trans (if_congr ⟨fun u => singleton_injective
  ((IsIdealAbsExistsPred w c h e k).2.symm.trans ((congrArg _ u.symm).trans (IsIdealAbsExistsPred w c h e l).2)), fun u => u ▸ rfl⟩ rfl rfl)
theorem ConvexMeasureNs918 (u : a ≠ b) : CoreArithmeticNs1070 s g a b * MatrixLinearNs540 s g m = MatrixLinearNs540 s g m * single a b (1 : ℂ) := Matrix.ext fun p l => by
  rw [coreArithmeticDef_2210 w c h e, CoreArithmeticNs1070, of_apply]
  by_cases v : l = b
  · rw [v, mul_single_apply_same, mul_one]
    exact if_congr (by grind) rfl rfl
  · rw [mul_single_apply_of_ne _ _ _ _ _ v]
    refine if_neg fun z => v (mem_singleton.1 ((IsIdealAbsExistsPred w c h e l).2 ▸ ((core_arithmetic_iff_lem_942 w c (IsIdealAbsExistsPred w c h e l).1 u.symm).1 ?_).1)).symm
    simp [show m + IsHasSumEqPred g l = _ from z, add_assoc]

end PureShimura.MatrixLinearNs1342
