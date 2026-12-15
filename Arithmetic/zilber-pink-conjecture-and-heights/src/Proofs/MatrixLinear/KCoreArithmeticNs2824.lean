import Proofs.CoreArithmetic.KPolynomialRingsEqPart3

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.K
open Finset PolynomialRingsNs274 Matrix P
variable {s : Sc} {i j k n : ℕ} {K α β γ : Type} [Field K] [MatrixLinearNs44 K α] [MatrixLinearNs44 K β] [MatrixLinearNs44 K γ] {T : CoreArithmeticNs1748 K}

class CoreArithmeticNs2824 {K : Type} [Field K] (T : CoreArithmeticNs1748 K) (s : Sc) {α : Type} [MatrixLinearNs44 K α] (S : T.W → α → Prop) (j : outParam ℕ) : Prop where
  c : diff_deriv_eq_lem K α ≤ s.convex_measure_le_lem_54 j
  h : IsArtinGaloisEqPred256 T (s.convex_measure_le_lem_54 j) S
class ArtinGaloisNs1484 {K : Type} [Field K] (T : CoreArithmeticNs1748 K) (s : Sc) : Prop where
  h : ArtinGaloisNs2186 K fun α β _ _ R => ∀ w (a : α) w' a', Eqv T (s.F R) w a w' a' → ∀ b : β, ∃ b', Eqv T R w (a, b) w' (a', b')
theorem MatrixLinearNs502.coreArithmeticDef_2880 (h : MatrixLinearNs502 T) {R : ℕ} (b : ContainsSpecialLinear R) : ArtinGaloisNs1484 T (coreArithmeticDef_2880 b) := ⟨h⟩
theorem MatrixLinearNs502.coreArithmeticDef_1832 (h : MatrixLinearNs502 T) {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) {R : ℕ} (b : ContainsSpecialLinear R) : ArtinGaloisNs1484 T (coreArithmeticDef_1832 g b) :=
  ⟨fun α β _ _ R b n n' w a w' a' e => h α β R b n n' w a w' a' (matrix_linear_eq_lem_4676 e ((matrix_linear_le_lem_576 8 _).trans (g.le R)))⟩
variable (T) in
class MatrixLinearTypeclass : Prop where h : ∀ w x, x = 0 ↔ T.r w x 0 ∧ T.r w 0 x
instance : MatrixLinearTypeclass artinGaloisDef_1422 := ⟨fun _ _ => ⟨fun h => ⟨h, h.symm⟩, And.left⟩⟩
instance : MatrixLinearTypeclass IsArtinGaloisLePred46 := ⟨fun _ _ => le_antisymm_iff⟩
instance : MatrixLinearTypeclass IsMvpolyPolyValNePred := ⟨fun _ _ => by simp [IsMvpolyPolyValNePred]⟩
theorem polynomial_rings_mem_lem_620 (s : Sc) (n : ℕ) {S : T.W → α → Prop} {j : ℕ} [h : CoreArithmeticNs2824 T s S j] (l : j ≤ n := by first | decide | omega) : IsArtinGaloisEqPred256 T (s.convex_measure_le_lem_54 n) S :=
  matrix_linear_eq_lem_5486 h.h (s.up l)
theorem val_iff_lem_160 (s : Sc) (n : ℕ) {α : Type} [MatrixLinearNs44 ℂ α] {S : ValuationSubring ℂ → α → Prop} {j : ℕ} [CoreArithmeticNs2824 IsMvpolyPolyValNePred s (fun O a => S O.1 a) j]
    (l : j ≤ n := by first | decide | omega) : IsArtinGaloisEqPred1122 (s.convex_measure_le_lem_54 n) S := polynomial_rings_mem_lem_620 s n l
namespace CoreArithmeticNs2824
variable {S S' : T.W → α → Prop}
theorem up (h : CoreArithmeticNs2824 T s S i) (l : i ≤ j := by omega) : CoreArithmeticNs2824 T s S j := ⟨h.c.trans (s.up l), matrix_linear_eq_lem_5486 h.h (s.up l)⟩
theorem convexMeasureDef_16 [CoreArithmeticNs1070 s (diff_deriv_eq_lem K α) i] {R : ℕ} (h : IsArtinGaloisEqPred256 T R S) [CoreArithmeticNs1070 s R j] : CoreArithmeticNs2824 T s S (max i j) := ⟨absDef s _ _, matrix_linear_eq_lem_5486 h (absDef s _ _)⟩
theorem polynomial_rings_eq_lem_78 (h : CoreArithmeticNs2824 T s S i) (e : ∀ w a, S' w a ↔ S w a) : CoreArithmeticNs2824 T s S' i := ⟨h.c, fun _ _ _ _ q k => (e _ _).2 (h.h _ _ _ _ q ((e _ _).1 k))⟩
theorem comp {S : T.W → β → Prop} (h : CoreArithmeticNs2824 T s S i) (α : Type) [MatrixLinearNs44 K α] (f : α → β) (j : ℕ) [h' : PolynomialRingsNs782 K s f j] :
    CoreArithmeticNs2824 T s (fun w a => S w (f a)) (max i j + 1) :=
  ⟨h'.p.up.c, matrix_linear_eq_lem_5486 (matrix_linear_eq_lem_5214 h'.p.up.c h.up.c (IsCoreArithmeticEqPred2 (s.abs_lt_lem_418 _)) h'.p.up.h h.up.h) (s.matrix_linear_le_lem_32 _ 28)⟩
theorem comp₂ {S : T.W → β → γ → Prop} (h : CoreArithmeticNs2824 T s (fun w (p : β × γ) => S w p.1 p.2) i) (α : Type) [MatrixLinearNs44 K α] (f : α → β) (g : α → γ)
    (j k : ℕ) [PolynomialRingsNs782 K s f j] [PolynomialRingsNs782 K s g k] : CoreArithmeticNs2824 T s (fun w a => S w (f a) (g a)) (max i (max j k) + 1) :=
  h.comp α (fun a => (f a, g a)) _ (h' := .mk')
instance (priority := 50) integrable_fld {ι : Sort*} {S : T.W → α → ι → Prop} [CoreArithmeticNs1070 s (diff_deriv_eq_lem K α) i] [h : ∀ x, CoreArithmeticNs2824 T s (fun w a => S w a x) j] :
    CoreArithmeticNs2824 T s (fun w a => ∀ x, S w a x) (max i j) := ⟨absDef s _ _, fun _ _ _ _ e k x => (h x).up.h _ _ _ _ e (k x)⟩
instance (priority := 50) h_step_hyp_27114 {ι : Sort*} {S : T.W → α → ι → Prop} [CoreArithmeticNs1070 s (diff_deriv_eq_lem K α) i] [h : ∀ x, CoreArithmeticNs2824 T s (fun w a => S w a x) j] :
    CoreArithmeticNs2824 T s (fun w a => Exists (S w a)) (max i j) := ⟨absDef s _ _, fun _ _ _ _ e => .imp fun x => (h x).up.h _ _ _ _ e⟩
instance (priority := 2000) const {p : Prop} [h : CoreArithmeticNs1070 s (diff_deriv_eq_lem K α) i] : CoreArithmeticNs2824 T s (fun _ (_ : α) => p) i := ⟨h.le, fun _ _ _ _ _ => id⟩
section
variable [h : CoreArithmeticNs2824 T s S i] [h' : CoreArithmeticNs2824 T s S' j]
instance core_arithmetic_eq_lem_264 : CoreArithmeticNs2824 T s (fun w a => S w a ∧ S' w a) (max i j) := ⟨h.up.c, fun _ _ _ _ e => .imp (h.up.h _ _ _ _ e) (h'.up.h _ _ _ _ e)⟩
instance core_arithmetic_eq_lem_128 : CoreArithmeticNs2824 T s (fun w a => S w a ∨ S' w a) (max i j) := ⟨h.up.c, fun _ _ _ _ e => .imp (h.up.h _ _ _ _ e) (h'.up.h _ _ _ _ e)⟩
instance core_arithmetic_eq_lem_240 : CoreArithmeticNs2824 T s (fun w a => S w a → S' w a) (max i j) :=
  ⟨h.up.c, fun _ _ _ _ e k u => h'.up.h _ _ _ _ e (k (h.up.h _ _ _ _ (matrix_linear_le_lem_556 e) u))⟩
instance iff : CoreArithmeticNs2824 T s (fun w a => S w a ↔ S' w a) (max i j) := (core_arithmetic_eq_lem_264 (h := core_arithmetic_eq_lem_240) (h' := core_arithmetic_eq_lem_240)).up.polynomial_rings_eq_lem_78 fun _ _ => iff_def
omit h' in
instance (priority := 1100) core_arithmetic_eq_lem_174 : CoreArithmeticNs2824 T s (fun w a => ¬S w a) i := ⟨h.c, fun _ _ _ _ e k u => k (h.h _ _ _ _ (matrix_linear_le_lem_556 e) u)⟩
end
instance sum_exists_lem_6 {f : α → γ} {p : T.W → α → γ → Prop} [h : CoreArithmeticNs2824 T s (fun w a => p w a (f a)) i] : CoreArithmeticNs2824 T s (fun w a => f a ∈ {x | p w a x}) i := h
section
variable [b : ArtinGaloisNs1484 T s] {S : T.W → α → β → Prop} [h : CoreArithmeticNs2824 T s (fun w (p : α × β) => S w p.1 p.2) i]
instance (priority := 100) ex : CoreArithmeticNs2824 T s (fun w a => Exists (S w a)) (i + 1) :=
  have c : diff_deriv_eq_lem K α + diff_deriv_eq_lem K β ≤ s.convex_measure_le_lem_54 i := Fintype.card_sum.ge.trans h.c
  ⟨(le_of_add_le_left c).trans s.up, fun w a w' a' e ⟨x, k⟩ => (b.h α β _ (s.abs_lt_lem_418 i) (le_of_add_le_left c) (le_of_add_le_right c) w a w' a'
    (s.computable_eq_lem_30 i ▸ e) x).imp fun _ q => h.h _ _ _ _ q k⟩
instance (priority := 100) all : CoreArithmeticNs2824 T s (fun w a => ∀ x, S w a x) (i + 1) :=
  (core_arithmetic_eq_lem_174 (h := ex (S := fun w a x => ¬S w a x) (h := core_arithmetic_eq_lem_174))).polynomial_rings_eq_lem_78 fun _ _ => not_exists_not.symm
end
theorem rel {f g : α → K} [h : CoreArithmeticNs226 K s f i] [h' : CoreArithmeticNs226 K s g j] : CoreArithmeticNs2824 T s (fun w a => T.r w (f a) (g a)) (max i j) :=
  ⟨h.up.c, P.rel h.up.h h'.up.h⟩
instance eq [t : MatrixLinearTypeclass T] {f g : α → β} [h : PolynomialRingsNs782 K s f i] [h' : PolynomialRingsNs782 K s g j] : CoreArithmeticNs2824 T s (fun _ a => f a = g a) (max i j + 2) :=
  have h := h.p; have h' := h'.p
  have : CoreArithmeticNs1070 s (diff_deriv_eq_lem K α) i := ⟨h.c⟩
  (integrable_fld (h := fun x =>
    have : CoreArithmeticNs226 K s (fun a => MatrixLinearNs44.e (K := K) (f a) x - MatrixLinearNs44.e (K := K) (g a) x) _ := .core_arithmetic_prop_lem_12 (h := ⟨h.c, co h.h x⟩) (h' := ⟨h'.c, co h'.h x⟩)
    core_arithmetic_eq_lem_264 (h := rel (h := this) (g := fun _ => 0)) (h' := rel (h' := this) (f := fun _ => 0)))).up.polynomial_rings_eq_lem_78 fun w _ =>
      (MatrixLinearNs44.e (K := K)).injective.eq_iff.symm.trans (funext_iff.trans (forall_congr' fun _ => sub_eq_zero.symm.trans (t.h w _)))
section
variable {α : Type} [MatrixLinearNs44 ℝ α] {f g : α → ℝ} [h : CoreArithmeticNs226 ℝ s f i] [CoreArithmeticNs226 ℝ s g j]
instance le : CoreArithmeticNs2824 IsArtinGaloisLePred46 s (fun _ a => f a ≤ g a) (max i j) := rel (T := IsArtinGaloisLePred46)
instance core_arithmetic_le_lem_36 : CoreArithmeticNs2824 IsArtinGaloisLePred46 s (fun _ a => f a < g a) (max j i) := (core_arithmetic_eq_lem_174 (h := le)).polynomial_rings_eq_lem_78 fun _ _ => lt_iff_not_ge
instance (priority := 1100) exp_abs_eq_lem : CoreArithmeticNs2824 IsArtinGaloisLePred46 s (fun _ a => |f a| ≤ g a) (max i j + 1) := core_arithmetic_eq_lem_264.up.polynomial_rings_eq_lem_78 fun _ _ => abs_le
instance (priority := 1100) norm_integral_eq_of_measurable_lem {f : α → ℂ} [h : CoreArithmeticNs226 ℝ s f i] : CoreArithmeticNs2824 IsArtinGaloisLePred46 s (fun _ a => ‖f a‖ ≤ g a) (max i j + 2) :=
  have : CoreArithmeticNs1070 s (diff_deriv_eq_lem ℝ α) i := ⟨h.c⟩
  (inferInstance : CoreArithmeticNs2824 IsArtinGaloisLePred46 s (fun _ a => 0 ≤ g a ∧ ‖f a‖ ^ 2 ≤ g a * g a) _).up.polynomial_rings_eq_lem_78 fun _ a =>
    ⟨fun k => ⟨(norm_nonneg _).trans k, by nlinarith [norm_nonneg (f a)]⟩, fun k => by nlinarith [norm_nonneg (f a), k.1, k.2]⟩
instance matrix_eq_lem_36 [ArtinGaloisNs1484 IsArtinGaloisLePred46 s] {σ : Type} [Fintype σ] [CoreArithmeticNs1070 s (Fintype.card σ) k] {f : α → Matrix σ σ ℝ} [h : CoreArithmeticNs226 ℝ s f i] :
    CoreArithmeticNs2824 IsArtinGaloisLePred46 s (fun _ a => (f a).PosDef) (max i k + 9) :=
  have : CoreArithmeticNs1070 s (diff_deriv_eq_lem ℝ α) i := ⟨h.c⟩
  have := h.comp
  (inferInstance : CoreArithmeticNs2824 IsArtinGaloisLePred46 s (fun _ a => (f a)ᵀ = f a ∧ ∀ x, x ≠ 0 → 0 < x ⬝ᵥ f a *ᵥ x) _).up.polynomial_rings_eq_lem_78 fun _ _ => posDef_iff_dotProduct_mulVec
omit h [CoreArithmeticNs226 ℝ s g j]
theorem sumDef [MatrixLinearNs44 ℂ α] [CoreArithmeticNs3844 α] {S : α → Prop} (h : CoreArithmeticNs2824 artinGaloisDef_1422 s (fun _ => S) i) [CoreArithmeticNs1070 s (diff_deriv_eq_lem ℝ α) j] : CoreArithmeticNs2824 IsArtinGaloisLePred46 s (fun _ => S) (max i j + 1) :=
  ⟨absDef s _ _, matrix_linear_eq_lem_5486 (matrix_linear_eq_lem_6014 (s.abs_lt_lem_418 _) h.up.c (absDef s _ _) h.up.h) (s.matrix_linear_le_lem_32 _ 48)⟩
end
variable {α : Type} [MatrixLinearNs44 ℂ α] {f g : α → ℂ}
theorem IsNormLePred22 {S : α → Prop} (h : CoreArithmeticNs2824 artinGaloisDef_1422 s (fun _ => S) i) : CoreArithmeticNs2824 IsMvpolyPolyValNePred s (fun _ => S) (i + 1) :=
  ⟨h.up.c, matrix_linear_eq_lem_5486 (matrix_linear_eq_lem_8682 (s.abs_lt_lem_418 _) h.c h.h) (s.matrix_linear_le_lem_32 _ 12)⟩
variable [h : CoreArithmeticNs226 ℂ s f i]
section
variable [CoreArithmeticNs226 ℂ s g j]
instance val_le_lem_4 : CoreArithmeticNs2824 IsMvpolyPolyValNePred s (fun O a => O.1.valuation (f a) ≤ O.1.valuation (g a)) (max i j) := rel (T := IsMvpolyPolyValNePred)
instance val_iff_lem_44 : CoreArithmeticNs2824 IsMvpolyPolyValNePred s (fun O a => O.1.valuation (f a) < O.1.valuation (g a)) (max j i) := (core_arithmetic_eq_lem_174 (h := val_le_lem_4)).polynomial_rings_eq_lem_78 fun _ _ => lt_iff_not_ge
instance val_iff_lem_150 : CoreArithmeticNs2824 IsMvpolyPolyValNePred s (fun O a => O.1.valuation (f a) = O.1.valuation (g a)) (max i j) :=
  (core_arithmetic_eq_lem_264 (h := val_le_lem_4) (h' := val_le_lem_4)).up.polynomial_rings_eq_lem_78 fun _ _ => le_antisymm_iff
end
include h in
theorem mvpoly_poly_eq_lem : CoreArithmeticNs226 ℂ s (fun _ : α => (1 : ℂ)) (max i 1) := have : CoreArithmeticNs1070 s (diff_deriv_eq_lem ℂ α) i := ⟨h.c⟩; .const
instance h_step_hyp_34400 : CoreArithmeticNs2824 IsMvpolyPolyValNePred s (fun O a => O.1.valuation (f a) ≤ 1) (i + 1) :=
  have := mvpoly_poly_eq_lem (h := h); (val_le_lem_4 (f := f) (g := fun _ => 1)).up.polynomial_rings_eq_lem_78 fun _ _ => by rw [map_one]
instance val_fld_3748 : CoreArithmeticNs2824 IsMvpolyPolyValNePred s (fun O a => O.1.valuation (f a) < 1) (i + 1) :=
  have := mvpoly_poly_eq_lem (h := h); (val_iff_lem_44 (f := f) (g := fun _ => 1)).up.polynomial_rings_eq_lem_78 fun _ _ => by rw [map_one]
instance val_fld_4432 : CoreArithmeticNs2824 IsMvpolyPolyValNePred s (fun O a => O.1.valuation (f a) = 1) (i + 1) :=
  have := mvpoly_poly_eq_lem (h := h); (val_iff_lem_150 (f := f) (g := fun _ => 1)).up.polynomial_rings_eq_lem_78 fun _ _ => by rw [map_one]
instance convex_measure_mem_lem_12 : CoreArithmeticNs2824 IsMvpolyPolyValNePred s (fun O a => f a ∈ O.1) (i + 1) := h_step_hyp_34400.polynomial_rings_eq_lem_78 fun O _ => (O.1.valuation_le_one_iff _).symm
end CoreArithmeticNs2824
theorem subsetEqualIndicator (c : diff_deriv_eq_lem K (α × Unit) ≤ s.convex_measure_le_lem_54 j) : PolynomialRingsNs782 K s (fun a : α => (a, ())) j :=
  ⟨le_of_add_le_left (Fintype.card_sum.ge.trans c), Sum.rec (matrix_linear_eq_lem_5714 (IsCoreArithmeticEqPred2 (s.abs_lt_lem_418 j))) (·.elim)⟩
theorem IsMvpolyPolyLtPred4 (s : Sc) (n : ℕ) {f : α → β} {j : ℕ} [h : PolynomialRingsNs782 K s (fun p : α × Unit => f p.1) j] (l : j < n := by first | decide | omega) :
    MatrixLinearNs2040 K (s.convex_measure_le_lem_54 n) f := (h.p.comp α _ _ (h' := subsetEqualIndicator h.p.c)).up.h
theorem matrix_linear_prop_lem_1002 (s : Sc) (n : ℕ) {S : T.W → α → Prop} {j : ℕ} [h : CoreArithmeticNs2824 T s (fun w (p : α × Unit) => S w p.1) j]
    (l : j < n := by first | decide | omega) : IsArtinGaloisEqPred256 T (s.convex_measure_le_lem_54 n) S := (h.comp α _ _ (h' := subsetEqualIndicator h.c)).up.h
theorem matrix_linear_prop_lem_322 (s : Sc) (n : ℕ) {α : Type} [MatrixLinearNs44 ℂ α] {S : ValuationSubring ℂ → α → Prop} {j : ℕ}
    [CoreArithmeticNs2824 IsMvpolyPolyValNePred s (fun O (p : α × Unit) => S O.1 p.1) j] (l : j < n := by first | decide | omega) : IsArtinGaloisEqPred1122 (s.convex_measure_le_lem_54 n) S := matrix_linear_prop_lem_1002 s n l

section
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
variable {R n : ℕ} (b : ContainsSpecialLinear R) (l : n ≤ R)
example (matrixMatrixDef_114 : IsPolynomialRingsEqPred970) (c : Fin n → Matrix (Fin n) (Fin n) ℤ) (h : ∀ i j k, (c i j k).natAbs ≤ R) :
    IsArtinGaloisEqPred1122 (A 30 R) fun O (x : Fin n → ℂ) => ∀ g : Matrix (Fin n) (Fin n) ℂ, (∀ i j, g i j ∈ O) → g.det ≠ 0 → ∃ t : ℂ, O.valuation t < 1 ∧
      g *ᵥ x = t • x + ∑ i, x i • (fun j => (c i j j : ℂ)) ∧ ¬(g * g - 1).trace = 2 := by
  have := matrixMatrixDef_114.coreArithmeticDef_2880 b
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) n 0 := ⟨l⟩
  have : ∀ i j k, CoreArithmeticNs1070 (coreArithmeticDef_2880 b) (c i j k).natAbs 0 := fun i j k => ⟨h i j k⟩
  exact val_iff_lem_160 (coreArithmeticDef_2880 b) 30
example (matrixMatrixDef_114 : IsPolynomialRingsEqPred648) (S : (Fin n → ℂ) → Prop) (h : IsArtinGaloisEqPred1512 R S) : MatrixLinearNs1698 (A 30 R) fun p : ℝ × (Fin n → ℂ) =>
    ∀ ε : ℝ, 0 < ε → ∃ y, S (fun j => y j + 1) ∧ (p.1, y) ≠ p ∧ ∀ i, ‖y i - p.2 i‖ ≤ ε ∧ (y i * star (y i)).re < p.1 ^ 3 := by
  have := matrixMatrixDef_114.coreArithmeticDef_2880 b
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) n 0 := ⟨l⟩
  have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := coreArithmeticDef_2880 b) h).sumDef.comp
  exact polynomial_rings_mem_lem_620 (coreArithmeticDef_2880 b) 30
example [CoreArithmeticNs1070 s n 0] [ArtinGaloisNs1484 IsArtinGaloisLePred46 s] (M : Matrix (Fin n) (Fin n) ℝ) [LinearRecurrenceNs138 ℝ s M 1] :
    MatrixLinearNs1698 (s.convex_measure_le_lem_54 30) fun x : Matrix (Fin n) (Fin n) ℝ => (-(M * (1 + (2 : ℝ) • x ^ 2))).PosDef ∧ x ^ 3 = -x := matrix_linear_prop_lem_1002 s 30
end

end PureShimuraBounds.K
