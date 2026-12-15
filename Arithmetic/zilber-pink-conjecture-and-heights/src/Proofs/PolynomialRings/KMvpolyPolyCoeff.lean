import Proofs.CoreArithmetic.KSumEq62

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.K
open Finset PolynomialRingsNs274 Matrix P
variable {s : Sc} {i j k l n : ℕ} {K α β γ δ σ τ υ ι E : Type} [Field K] [MatrixLinearNs44 K α] [MatrixLinearNs44 K β] [MatrixLinearNs44 K γ] [MatrixLinearNs44 K δ] [MatrixLinearNs44 K E]

theorem mvpoly_poly_coeff_ne_zero_lem (s : Sc) (n : ℕ) {f : α → β} {j : ℕ} [h : PolynomialRingsNs782 K s f j] (l : j ≤ n := by first | decide | omega) : MatrixLinearNs2040 K (s.convex_measure_le_lem_54 n) f :=
  mono h.p.h (s.up l)
theorem core_arithmetic_le_lem (s : Sc) (n : ℕ) {b : β} {j : ℕ} [h : PolynomialRingsNs782 K s (fun _ : Unit => b) j] (l : j ≤ n := by first | decide | omega) :
    IsArtinGaloisEqPred1018 K (s.convex_measure_le_lem_54 n) b := fun x =>
  let ⟨P, p, e⟩ := mvpoly_poly_coeff_ne_zero_lem s n (h := h) l x
  (congrArg _ ((e ()).trans ((congrArg _ (MvPolynomial.eq_C_of_isEmpty (σ := Empty) P)).trans (MvPolynomial.eval_C _)))).mpr (p.2 0)
instance PolynomialRingsNs782.convexMeasureDef_16 {f : α → β} [h : CoreArithmeticNs226 K s f i] : PolynomialRingsNs782 K s f i := ⟨h⟩
namespace CoreArithmeticNs226
theorem up {f : α → β} (h : CoreArithmeticNs226 K s f i) (l : i ≤ j := by omega) : CoreArithmeticNs226 K s f j := ⟨h.c.trans (s.up l), mono h.h (s.up l)⟩
theorem convexMeasureDef_16 {f : α → β} [CoreArithmeticNs1070 s (diff_deriv_eq_lem K α) i] {R : ℕ} (h : MatrixLinearNs2040 K R f) [CoreArithmeticNs1070 s R j] : CoreArithmeticNs226 K s f (max i j) := ⟨absDef s _ _, mono h (absDef s _ _)⟩
theorem IsCombinatoricsGraphLePred60 {f : α → β} (c : diff_deriv_eq_lem K α ≤ s.convex_measure_le_lem_54 i) (h : MatrixLinearNs2040 K (tensorPower^[k] (s.convex_measure_le_lem_54 i)) f) (l : k ≤ 99 := by omega) : CoreArithmeticNs226 K s f (i + 1) :=
  ⟨c.trans s.up, mono h (s.matrix_linear_le_lem_32 i k l)⟩
theorem polynomial_rings_eq_lem_78 {f g : α → β} (h : CoreArithmeticNs226 K s f i) (e : ∀ a, g a = f a) : CoreArithmeticNs226 K s g i := funext e ▸ h
theorem comp {g : β → γ} (h : CoreArithmeticNs226 K s g i) (α : Type) [MatrixLinearNs44 K α] (f : α → β) (j : ℕ) [h' : PolynomialRingsNs782 K s f j] :
    CoreArithmeticNs226 K s (fun a => g (f a)) (max i j + 1) := IsCombinatoricsGraphLePred60 h'.p.up.c (P.comp h'.p.up.c h.up.c (IsCoreArithmeticEqPred2 (s.abs_lt_lem_418 _)) h'.p.up.h h.up.h)
section
variable [Fintype σ] [Fintype τ]
local instance (priority := 20) coreArithmeticDef_34 {f : α → σ → β} [CoreArithmeticNs1070 s (diff_deriv_eq_lem K α) i] [h : ∀ x, CoreArithmeticNs226 K s (fun a => f a x) j] : CoreArithmeticNs226 K s f (max i j) :=
  ⟨absDef s _ _, fun y => (h y.1).up.h y.2⟩
instance (priority := 30) matrix_linear_exists_lem_20 {f : α → σ → β} {x : σ} [h : CoreArithmeticNs226 K s f i] : CoreArithmeticNs226 K s (fun a => f a x) i := ⟨h.c, fun y => h.h (x, y)⟩
instance (priority := 30) row {f : α → Matrix σ τ β} {x : σ} [h : CoreArithmeticNs226 K s f i] : CoreArithmeticNs226 K s (fun a => (f a x : τ → β)) i :=
  ⟨h.c, fun y => h.h (x, y)⟩
theorem artinGaloisDef_934 {f : α → Matrix σ τ β} (h : CoreArithmeticNs226 K s f i) (x y) : CoreArithmeticNs226 K s (fun a => f a x y) i := ⟨h.c, fun z => h.h (x, y, z)⟩
theorem matrixDef {f : α → Matrix σ τ β} (c : diff_deriv_eq_lem K α ≤ s.convex_measure_le_lem_54 i) (h : ∀ x y, CoreArithmeticNs226 K s (fun a => f a x y) i) : CoreArithmeticNs226 K s f i :=
  ⟨c, fun y => (h y.1 y.2.1).h y.2.2⟩
local instance of' {f : α → σ → τ → β} [h : CoreArithmeticNs226 K s f i] : CoreArithmeticNs226 K s (fun a => Matrix.of (f a)) i := ⟨h.c, h.h⟩
instance mvpoly_poly_eq_lem_4 {f : α → Matrix σ τ β} [h : CoreArithmeticNs226 K s f i] : CoreArithmeticNs226 K s (fun a => (f a)ᵀ) i := matrixDef h.c fun x y => h.artinGaloisDef_934 y x
instance h_step_hyp_48244 {σ' τ' : Type} [Fintype σ'] [Fintype τ'] {f : α → Matrix σ τ β} {p : σ' → σ} {q : τ' → τ} [h : CoreArithmeticNs226 K s f i] :
    CoreArithmeticNs226 K s (fun a => (f a).submatrix p q) i := matrixDef h.c fun x y => h.artinGaloisDef_934 (p x) (q y)
local instance val_mem_lem {f : α → σ → β} {p : τ → σ} [h : CoreArithmeticNs226 K s f i] : CoreArithmeticNs226 K s (fun a => f a ∘ p) i := ⟨h.c, fun y => h.h (p y.1, y.2)⟩
local instance elim {_ : Fintype (σ ⊕ τ)} {f : α → σ → β} {g : α → τ → β} [h : CoreArithmeticNs226 K s f i] [h' : CoreArithmeticNs226 K s g j] :
    CoreArithmeticNs226 K s (fun a => Sum.elim (f a) (g a)) (max i j) :=
  ⟨h.up.c, fun | (.inl x, y) => h.up.h (x, y) | (.inr x, y) => h'.up.h (x, y)⟩
instance witt_subspace_eq_lem_6 {f : α → Matrix σ τ β} {g : β → γ} [h' : CoreArithmeticNs226 K s g j] [h : CoreArithmeticNs226 K s f i] : CoreArithmeticNs226 K s (fun a => (f a).map g) (max j i + 1) :=
  matrixDef h.up.c fun x y => h'.comp α (fun a => f a x y) i
end
instance computable_eq_lem_10 {f : α → β × γ} [h : CoreArithmeticNs226 K s f i] : CoreArithmeticNs226 K s (fun a => (f a).1) i := ⟨h.c, fun y => h.h (.inl y)⟩
instance snd {f : α → β × γ} [h : CoreArithmeticNs226 K s f i] : CoreArithmeticNs226 K s (fun a => (f a).2) i := ⟨h.c, fun y => h.h (.inr y)⟩
local instance mk' {f : α → β} {g : α → γ} [h : CoreArithmeticNs226 K s f i] [h' : CoreArithmeticNs226 K s g j] : CoreArithmeticNs226 K s (fun a => (f a, g a)) (max i j) :=
  ⟨h.up.c, Sum.rec h.up.h h'.up.h⟩
local instance computable_eq_lem_50 {p : Prop} {_ : Decidable p} {f g : α → β} [h : CoreArithmeticNs226 K s f i] [h' : CoreArithmeticNs226 K s g j] :
    CoreArithmeticNs226 K s (fun a => if p then f a else g a) (max i j) := by split_ifs; exacts [h.up, h'.up]
instance (priority := 2000) id' [h : CoreArithmeticNs1070 s (diff_deriv_eq_lem K α) i] : CoreArithmeticNs226 K s (fun a : α => a) i := ⟨h.le, matrix_linear_eq_lem_5714 (IsCoreArithmeticEqPred2 (s.abs_lt_lem_418 i))⟩
instance h_step_hyp_24842 [h : CoreArithmeticNs1070 s (diff_deriv_eq_lem K α) i] : CoreArithmeticNs226 K s (id : α → α) i := id'
instance h_step_hyp_51272 [h : CoreArithmeticNs1070 s (diff_deriv_eq_lem K (α × β)) i] : CoreArithmeticNs226 K s (Prod.fst : α × β → α) i := computable_eq_lem_10 (h := id')
instance h_step_hyp_38558 [h : CoreArithmeticNs1070 s (diff_deriv_eq_lem K (α × β)) i] : CoreArithmeticNs226 K s (Prod.snd : α × β → β) i := snd (h := id')
instance (priority := 2000) const {b : β} [h : LinearRecurrenceNs138 K s b j] [CoreArithmeticNs1070 s (diff_deriv_eq_lem K α) i] : CoreArithmeticNs226 K s (fun _ : α => b) (max i j) := ⟨absDef s _ _, IsAbelianHeightsLePred24 h.up⟩
theorem comp₂ {g : β → γ → δ} (h : CoreArithmeticNs226 K s (fun p : β × γ => g p.1 p.2) i) (α : Type) [MatrixLinearNs44 K α] (f : α → β) (f' : α → γ) (j k : ℕ)
    [u : PolynomialRingsNs782 K s f j] [v : PolynomialRingsNs782 K s f' k] : CoreArithmeticNs226 K s (fun a => g (f a) (f' a)) (max i (max j k) + 1) :=
  h.comp α (fun a => (f a, f' a)) _ (h' := ⟨mk' (h := u.p) (h' := v.p)⟩)
section
variable [AddCommGroup β] [v : PolynomialRingsChainNs4 K β] {f g : α → β}
theorem sum' {t : Finset ι} {f : ι → α → β} (c : diff_deriv_eq_lem K α ≤ s.convex_measure_le_lem_54 i) (u : t.card ≤ s.convex_measure_le_lem_54 i) (h : ∀ x ∈ t, CoreArithmeticNs226 K s (f x) i) :
    CoreArithmeticNs226 K s (fun a => ∑ x ∈ t, f x a) (i + 1) := IsCombinatoricsGraphLePred60 c (matrix_linear_le_lem_2000 fun y => by
  simpa only [← Finset.sum_apply, ← fun a => show MatrixLinearNs44.e _ = ∑ x ∈ t, MatrixLinearNs44.e (f x a) from map_sum (AddMonoidHom.mk' _ v.add) _ t] using
    P.core_arithmetic_prop_lem_8 u fun x m => co (h x m).h y)
local instance core_arithmetic_prop_lem_8 {t : Finset ι} {f : α → ι → β} [CoreArithmeticNs1070 s (diff_deriv_eq_lem K α) i] [CoreArithmeticNs1070 s t.card k] [h : ∀ x, CoreArithmeticNs226 K s (fun a => f a x) j] :
    CoreArithmeticNs226 K s (fun a => t.sum (f a)) (max i (max k j) + 1) := sum' (absDef s _ _) (absDef s _ _) fun x _ => (h x).up
variable [h : CoreArithmeticNs226 K s f i] [h' : CoreArithmeticNs226 K s g j]
local instance add : CoreArithmeticNs226 K s (fun a => f a + g a) (max i j + 1) := (sum' (t := univ) (f := fun b a => cond b (f a) (g a)) h.up.c (IsCoreArithmeticEqPred2 (s.abs_lt_lem_418 _) (k := 2))
  fun | true, _ => h.up | false, _ => h'.up).polynomial_rings_eq_lem_78 fun _ => by simp
omit h' in
local instance mvpoly_poly_eq_lem_14 : CoreArithmeticNs226 K s (fun a => -f a) (i + 1) := IsCombinatoricsGraphLePred60 (k := 8) h.c (matrix_linear_le_lem_2000 fun y => (congrArg _ (funext fun a => (congrFun (map_neg (AddMonoidHom.mk' _ v.add) _) y).trans
  (by simp))).mpr (P.sum_prod_mem_of_mvpoly_poly_lem (t := univ) (f := fun b a => cond b (MatrixLinearNs44.e (K := K) (f a) y) ((-1 : ℤ) : K)) h.c (IsCoreArithmeticEqPred2 (s.abs_lt_lem_418 i) (k := 2))
    fun | true, _ => co h.h y | false, _ => IsAbelianHeightsLePred24 fun _ => polynomial_rings_le_of_abs_lem_8 (by simpa using IsCoreArithmeticEqPred2 (s.abs_lt_lem_418 i) (k := 1)) (IsCoreArithmeticEqPred2 (s.abs_lt_lem_418 i))))
local instance core_arithmetic_prop_lem_12 : CoreArithmeticNs226 K s (fun a => f a - g a) (max i (j + 1) + 1) := (add (g := fun a => -g a)).polynomial_rings_eq_lem_78 fun _ => sub_eq_add_neg _ _
end
variable [CommRing E] [r : PolynomialRingsNs1660 K E]
theorem sum_prod_eq_lem_80 {t : Finset ι} {f : ι → α → E} (c : diff_deriv_eq_lem K α ≤ s.convex_measure_le_lem_54 i) (u : t.card ≤ s.convex_measure_le_lem_54 i) (h : ∀ x ∈ t, CoreArithmeticNs226 K s (f x) i) :
    CoreArithmeticNs226 K s (fun a => ∏ x ∈ t, f x a) (i + 1) := IsCombinatoricsGraphLePred60 c (r.prod (s.abs_lt_lem_418 i) c u fun x m => (h x m).h)
instance sum_prod_mem_of_mvpoly_poly_lem {t : Finset ι} {f : α → ι → E} [CoreArithmeticNs1070 s (diff_deriv_eq_lem K α) i] [CoreArithmeticNs1070 s t.card k] [h : ∀ x, CoreArithmeticNs226 K s (fun a => f a x) j] :
    CoreArithmeticNs226 K s (fun a => t.prod (f a)) (max i (max k j) + 1) := sum_prod_eq_lem_80 (absDef s _ _) (absDef s _ _) fun x _ => (h x).up
instance mul {f g : α → E} [h : CoreArithmeticNs226 K s f i] [h' : CoreArithmeticNs226 K s g j] : CoreArithmeticNs226 K s (fun a => f a * g a) (max i j + 1) :=
  (sum_prod_eq_lem_80 (t := univ) (f := fun b a => cond b (f a) (g a)) h.up.c (IsCoreArithmeticEqPred2 (s.abs_lt_lem_418 _) (k := 2)) fun | true, _ => h.up | false, _ => h'.up).polynomial_rings_eq_lem_78
    fun _ => by simp
instance pow {f : α → E} [h : CoreArithmeticNs226 K s f i] [CoreArithmeticNs1070 s n j] : CoreArithmeticNs226 K s (fun a => f a ^ n) (max i j + 1) :=
  (sum_prod_eq_lem_80 (t := range n) (f := fun _ => f) h.up.c (absDef s _ _) fun _ _ => h.up).polynomial_rings_eq_lem_78 fun _ => by simp
instance core_arithmetic_eq_lem_300 {E : Type} [MatrixLinearNs44 K E] [Field E] [PolynomialRingsNs1660 K E] {f : α → E} {c : E} [LinearRecurrenceNs138 K s c j] [h : CoreArithmeticNs226 K s f i] :
    CoreArithmeticNs226 K s (fun a => f a / c) (max i (max i (j + 1)) + 1) :=
  have : CoreArithmeticNs1070 s (diff_deriv_eq_lem K α) i := ⟨h.c⟩
  mul.polynomial_rings_eq_lem_78 fun _ => div_eq_mul_inv _ _
section
variable [Fintype σ] [Fintype τ] [Fintype υ] [CoreArithmeticNs1070 s (Fintype.card τ) k]
local instance sum_eq_lem_42 {f g : α → τ → E} [h : CoreArithmeticNs226 K s f i] [CoreArithmeticNs226 K s g j] : CoreArithmeticNs226 K s (fun a => f a ⬝ᵥ g a) (max k (max i j + 1) + 1) :=
  sum' h.up.c (absDef s (Fintype.card τ) _) fun _ _ => mul.up
local instance matrix_linear_eq_lem_120 {f : α → Matrix σ τ E} {g : α → τ → E} [h : CoreArithmeticNs226 K s f i] [CoreArithmeticNs226 K s g j] :
    CoreArithmeticNs226 K s (fun a => f a *ᵥ g a) (max k (max i j + 1) + 1) := ⟨h.up.c, fun y => (sum_eq_lem_42 (h := row (h := h))).h y.2⟩
local instance polynomial_rings_eq_lem_7108 {f : α → τ → E} {g : α → Matrix τ σ E} [h : CoreArithmeticNs226 K s f i] [CoreArithmeticNs226 K s g j] :
    CoreArithmeticNs226 K s (fun a => f a ᵥ* g a) (max k (max j i + 1) + 1) := matrix_linear_eq_lem_120.polynomial_rings_eq_lem_78 fun _ => (mulVec_transpose _ _).symm
instance complexAnalyticDef_6 {f : α → Matrix σ τ E} {g : α → Matrix τ υ E} [h : CoreArithmeticNs226 K s f i] [h' : CoreArithmeticNs226 K s g j] :
    CoreArithmeticNs226 K s (fun a => f a * g a) (max k (max i j + 1) + 1) := matrixDef h.up.c fun x y => sum_eq_lem_42 (f := fun a => f a x) (g := fun a => (g a)ᵀ y)
instance mvpoly_poly_tot_deg_le_lem_20 {f : α → Matrix τ τ E} [h : CoreArithmeticNs226 K s f i] : CoreArithmeticNs226 K s (fun a => (f a).trace) (max k i + 1) :=
  sum' h.up.c (absDef s (Fintype.card τ) _) fun _ _ => (matrix_linear_exists_lem_20 (h := row (h := h))).up
variable [DecidableEq τ]
instance h_step_hyp_16568 {f g : α → Matrix τ τ E} [CoreArithmeticNs226 K s f i] [CoreArithmeticNs226 K s g j] :
    CoreArithmeticNs226 K s (fun a => @HMul.hMul _ _ _ instHMul (f a) (g a)) (max k (max i j + 1) + 1) := complexAnalyticDef_6
instance cont_measurable_norm_eq_lem {f : α → Matrix τ τ E} [CoreArithmeticNs226 K s f i] : CoreArithmeticNs226 K s (fun a => f a ^ 2) (max k (max i i + 1) + 1) := complexAnalyticDef_6.polynomial_rings_eq_lem_78 fun _ => pow_two _
instance convexMeasureDef_696 {f : α → Matrix τ τ E} [CoreArithmeticNs226 K s f i] : CoreArithmeticNs226 K s (fun a => f a ^ 3) (max k (max i (max k (max i i + 1) + 1) + 1) + 1) :=
  complexAnalyticDef_6.polynomial_rings_eq_lem_78 fun _ => pow_three _
instance det {f : α → Matrix τ τ E} [h : CoreArithmeticNs226 K s f i] : CoreArithmeticNs226 K s (fun a => (f a).det) (max k i + 3) :=
  have : CoreArithmeticNs1070 s (diff_deriv_eq_lem K α) i := ⟨h.c⟩
  (sum' h.up.c (Fintype.card_perm.trans_le (absDef s _ _)) fun p _ =>
    have : CoreArithmeticNs1070 s (Equiv.Perm.sign p : ℤ).natAbs 0 := ⟨(Int.units_natAbs _).trans_le (IsCoreArithmeticEqPred2 s.matrix_linear_mem_of_mvpoly_poly_lem_134)⟩
    mul.up).polynomial_rings_eq_lem_78 fun _ => det_apply' _
omit [CoreArithmeticNs1070 s (Fintype.card τ) k]
local instance matrix_linear_le_lem_12 {f : α → τ → E} [h : CoreArithmeticNs226 K s f i] : CoreArithmeticNs226 K s (fun a => diagonal (f a)) i :=
  have : CoreArithmeticNs1070 s (diff_deriv_eq_lem K α) i := ⟨h.c⟩
  matrixDef h.c fun _ _ => computable_eq_lem_50.up
instance _root_.PureShimuraBounds.K.LinearRecurrenceNs138.matrix_sum_mem_lem_10 : LinearRecurrenceNs138 K s (1 : Matrix τ τ E) 1 := ⟨fun y => by
  change PolynomialRingsNs410 _ (MatrixLinearNs44.e (if y.1 = y.2.1 then (1 : E) else 0) y.2.2)
  split_ifs; exacts [LinearRecurrenceNs138.mvpoly_poly_eq_lem.al _, LinearRecurrenceNs138.mvpoly_poly_eq_lem_20.up (by omega) _]⟩
instance _root_.PureShimuraBounds.K.LinearRecurrenceNs138.sum_prod_eq_lem_184 {x : τ} : LinearRecurrenceNs138 K s (Pi.single x 1 : τ → E) 1 :=
  (funext fun _ => one_eq_pi_single : (1 : Matrix τ τ E) x = Pi.single x 1) ▸ LinearRecurrenceNs138.row (h := LinearRecurrenceNs138.matrix_sum_mem_lem_10)
end
end CoreArithmeticNs226
variable (K E β) in
class CoreArithmeticNs930 [SMul E β] : Prop where
  h : ∀ {α : Type} [MatrixLinearNs44 K α] {s i} {f : α → E} {g : α → β}, CoreArithmeticNs226 K s f i → CoreArithmeticNs226 K s g i → CoreArithmeticNs226 K s (fun a => f a • g a) (i + 1)
section
variable [SMul E β] [SMul E γ] [u : CoreArithmeticNs930 K β E] [v : CoreArithmeticNs930 K γ E] [Fintype σ] [Fintype τ]
instance : CoreArithmeticNs930 K (σ → β) E := ⟨fun h h' => ⟨h.up.c, fun y => (u.h h (.matrix_linear_exists_lem_20 (h := h'))).h y.2⟩⟩
instance : CoreArithmeticNs930 K (Matrix σ τ β) E := inferInstanceAs (CoreArithmeticNs930 K (σ → τ → β) E)
instance : CoreArithmeticNs930 K (β × γ) E := ⟨fun h h' => ⟨h.up.c, Sum.rec (u.h h (.computable_eq_lem_10 (h := h'))).h (v.h h (.snd (h := h'))).h⟩⟩
local instance CoreArithmeticNs226.smul {f : α → E} {g : α → β} [h : CoreArithmeticNs226 K s f i] [h' : CoreArithmeticNs226 K s g j] : CoreArithmeticNs226 K s (fun a => f a • g a) (max i j + 1) := u.h h.up h'.up
end
instance [CommRing E] [PolynomialRingsNs1660 K E] : CoreArithmeticNs930 K E E := ⟨fun h h' => (CoreArithmeticNs226.mul (h := h) (h' := h')).up⟩

namespace PolynomialRingsNs782
variable [Fintype σ] [Fintype τ]
instance (priority := 20) coreArithmeticDef_34 {f : α → σ → β} [CoreArithmeticNs1070 s (diff_deriv_eq_lem K α) i] [h : ∀ x, PolynomialRingsNs782 K s (fun a => f a x) j] : PolynomialRingsNs782 K s f (max i j) :=
  ⟨.coreArithmeticDef_34 (h := fun x => (h x).p)⟩
instance (priority := 20) mk' {f : α → β} {g : α → γ} [h : PolynomialRingsNs782 K s f i] [h' : PolynomialRingsNs782 K s g j] : PolynomialRingsNs782 K s (fun a => (f a, g a)) (max i j) :=
  ⟨.mk' (h := h.p) (h' := h'.p)⟩
instance of' {f : α → σ → τ → β} [h : PolynomialRingsNs782 K s f i] : CoreArithmeticNs226 K s (fun a => Matrix.of (f a)) i := .of' (h := h.p)
instance val_mem_lem {f : α → σ → β} {p : τ → σ} [h : PolynomialRingsNs782 K s f i] : CoreArithmeticNs226 K s (fun a => f a ∘ p) i := .val_mem_lem (h := h.p)
instance elim {_ : Fintype (σ ⊕ τ)} {f : α → σ → β} {g : α → τ → β} [h : PolynomialRingsNs782 K s f i] [h' : PolynomialRingsNs782 K s g j] :
    CoreArithmeticNs226 K s (fun a => Sum.elim (f a) (g a)) (max i j) := .elim (h := h.p) (h' := h'.p)
section
variable {f g : α → β} [h : PolynomialRingsNs782 K s f i] [h' : PolynomialRingsNs782 K s g j]
instance computable_eq_lem_50 {p : Prop} {_ : Decidable p} : CoreArithmeticNs226 K s (fun a => if p then f a else g a) (max i j) := .computable_eq_lem_50 (h := h.p) (h' := h'.p)
instance smul [SMul E β] [CoreArithmeticNs930 K β E] {c : α → E} [CoreArithmeticNs226 K s c k] : CoreArithmeticNs226 K s (fun a => c a • g a) (max k j + 1) := .smul (h' := h'.p)
variable [AddCommGroup β] [PolynomialRingsChainNs4 K β]
instance add : CoreArithmeticNs226 K s (fun a => f a + g a) (max i j + 1) := .add (h := h.p) (h' := h'.p)
instance core_arithmetic_prop_lem_12 : CoreArithmeticNs226 K s (fun a => f a - g a) (max i (j + 1) + 1) := .core_arithmetic_prop_lem_12 (h := h.p) (h' := h'.p)
instance mvpoly_poly_eq_lem_14 : CoreArithmeticNs226 K s (fun a => -f a) (i + 1) := .mvpoly_poly_eq_lem_14 (h := h.p)
instance core_arithmetic_prop_lem_8 {t : Finset ι} {f : α → ι → β} [CoreArithmeticNs1070 s (diff_deriv_eq_lem K α) i] [CoreArithmeticNs1070 s t.card k] [h : ∀ x, PolynomialRingsNs782 K s (fun a => f a x) j] :
    CoreArithmeticNs226 K s (fun a => t.sum (f a)) (max i (max k j) + 1) := .core_arithmetic_prop_lem_8 (h := fun x => (h x).p)
end
variable [CommRing E] [PolynomialRingsNs1660 K E] {f g : α → τ → E} [h : PolynomialRingsNs782 K s f i] [h' : PolynomialRingsNs782 K s g j]
instance matrix_linear_le_lem_12 [DecidableEq τ] : CoreArithmeticNs226 K s (fun a => diagonal (f a)) i := .matrix_linear_le_lem_12 (h := h.p)
variable [CoreArithmeticNs1070 s (Fintype.card τ) k]
instance sum_eq_lem_42 : CoreArithmeticNs226 K s (fun a => f a ⬝ᵥ g a) (max k (max i j + 1) + 1) := have := h'.p; .sum_eq_lem_42 (h := h.p)
instance matrix_linear_eq_lem_120 {M : α → Matrix σ τ E} [CoreArithmeticNs226 K s M l] : CoreArithmeticNs226 K s (fun a => M a *ᵥ g a) (max k (max l j + 1) + 1) := have := h'.p; .matrix_linear_eq_lem_120
instance polynomial_rings_eq_lem_7108 {M : α → Matrix τ σ E} [CoreArithmeticNs226 K s M l] : CoreArithmeticNs226 K s (fun a => f a ᵥ* M a) (max k (max l i + 1) + 1) := .polynomial_rings_eq_lem_7108 (h := h.p)
end PolynomialRingsNs782
end PureShimuraBounds.K
