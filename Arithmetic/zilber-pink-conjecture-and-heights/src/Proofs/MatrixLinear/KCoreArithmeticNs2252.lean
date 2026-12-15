import Proofs.MatrixLinear.KCoreArithmeticNs2824

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace PureShimuraBounds.K
open Matrix P
variable {s : Sc} {i j k n : ℕ} {K α β γ δ σ τ E : Type} [Field K] [MatrixLinearNs44 K α] [MatrixLinearNs44 K β] [MatrixLinearNs44 K γ] [MatrixLinearNs44 K δ] [MatrixLinearNs44 K E] {T : CoreArithmeticNs1748 K}

class CoreArithmeticNs2252 {K : Type} [Field K] (T : CoreArithmeticNs1748 K) (s : Sc) {α β : Type} [MatrixLinearNs44 K α] [MatrixLinearNs44 K β] (f : α → β) (j : outParam ℕ) : Prop where
  g : CoreArithmeticNs2824 T s (fun _ (p : α × β) => p.2 = f p.1) j
class IsCoeffExistsPred14 {K : Type} [Field K] (T : CoreArithmeticNs1748 K) (s : Sc) {α β : Type} [MatrixLinearNs44 K α] [MatrixLinearNs44 K β] (f : α → β) (j : outParam ℕ) : Prop where
  p : CoreArithmeticNs2252 T s f j
class PolynomialRingsNs1076 {K : Type} [Field K] (T : CoreArithmeticNs1748 K) (s : Sc) {α β : Type} [MatrixLinearNs44 K α] [MatrixLinearNs44 K β] (f : α → β) (j : outParam ℕ) : Prop where
  p : CoreArithmeticNs2252 T s f j
theorem CoreArithmeticNs1070.core_arithmetic_mem_lem_6 (c : diff_deriv_eq_lem K (α × β) ≤ s.convex_measure_le_lem_54 i) : CoreArithmeticNs1070 s (diff_deriv_eq_lem K α) i := ⟨le_of_add_le_left (Fintype.card_sum.ge.trans c)⟩
theorem CoreArithmeticNs1070.r (c : diff_deriv_eq_lem K (α × β) ≤ s.convex_measure_le_lem_54 i) : CoreArithmeticNs1070 s (diff_deriv_eq_lem K β) i := ⟨le_of_add_le_right (Fintype.card_sum.ge.trans c)⟩
instance IsCoeffExistsPred14.convexMeasureDef_16 {f : α → β} [h : CoreArithmeticNs2252 T s f i] : IsCoeffExistsPred14 T s f i := ⟨h⟩
instance (priority := 20) IsCoeffExistsPred14.coreArithmeticDef_34 [Fintype σ] {f : α → σ → β} [CoreArithmeticNs1070 s (diff_deriv_eq_lem K (α × (σ → β))) i] [h : ∀ x, IsCoeffExistsPred14 T s (fun a => f a x) j] :
    IsCoeffExistsPred14 T s f (max i j + 1) :=
  ⟨⟨(CoreArithmeticNs2824.integrable_fld (h := fun x => (h x).p.g.comp₂ (S := fun _ a b => b = f a x) _ Prod.fst (fun p : α × (σ → β) => p.2 x) _ _)).up.polynomial_rings_eq_lem_78 fun _ _ => funext_iff⟩⟩
namespace CoreArithmeticNs2252
variable {f : α → β}
theorem up (h : CoreArithmeticNs2252 T s f i) (l : i ≤ j := by omega) : CoreArithmeticNs2252 T s f j := ⟨h.g.up l⟩
theorem polynomial_rings_eq_lem_78 {g : α → β} (h : CoreArithmeticNs2252 T s f i) (e : ∀ a, g a = f a) : CoreArithmeticNs2252 T s g i := funext e ▸ h
instance (priority := 2000) polynomialRingsDef_1072 [MatrixLinearTypeclass T] [h : PolynomialRingsNs782 K s f i] [CoreArithmeticNs1070 s (diff_deriv_eq_lem K β) j] : CoreArithmeticNs2252 T s f (max i j + 4) :=
  have : CoreArithmeticNs1070 s (diff_deriv_eq_lem K α) i := ⟨h.p.c⟩
  have := h.p.comp
  ⟨CoreArithmeticNs2824.eq.up⟩
variable [ArtinGaloisNs1484 T s]
theorem polynomial_rings_prop_lem_664 (h : CoreArithmeticNs2252 T s f i) {S : T.W → α → β → Prop} (h' : CoreArithmeticNs2824 T s (fun w (p : α × β) => S w p.1 p.2) j) :
    CoreArithmeticNs2824 T s (fun w a => S w a (f a)) (max i j + 1) :=
  (CoreArithmeticNs2824.ex (S := fun w a b => b = f a ∧ S w a b) (h := .core_arithmetic_eq_lem_264 (h := h.g) (h' := h'))).polynomial_rings_eq_lem_78 fun _ _ => exists_eq_left.symm
theorem comp {g : β → γ} (h : CoreArithmeticNs2252 T s g i) (α : Type) [MatrixLinearNs44 K α] (f : α → β) (j : ℕ) [h' : IsCoeffExistsPred14 T s f j] :
    CoreArithmeticNs2252 T s (fun a => g (f a)) (max i j + 4) :=
  have := CoreArithmeticNs1070.core_arithmetic_mem_lem_6 h'.p.g.c; have := CoreArithmeticNs1070.core_arithmetic_mem_lem_6 h.g.c; have := CoreArithmeticNs1070.r h.g.c
  ⟨(polynomial_rings_prop_lem_664 (f := fun p : α × γ => f p.1) ⟨h'.p.g.comp₂ (S := fun _ a b => b = f a) _ (fun p : (α × γ) × β => p.1.1) Prod.snd _ _⟩
    (S := fun _ p b => p.2 = g b) (h.g.comp₂ (S := fun _ b c => c = g b) _ Prod.snd (fun p : (α × γ) × β => p.1.2) _ _)).up⟩
omit [ArtinGaloisNs1484 T s] in
theorem mk' {g : α → γ} (h : CoreArithmeticNs2252 T s f i) (h' : CoreArithmeticNs2252 T s g j) : CoreArithmeticNs2252 T s (fun a => (f a, g a)) (max i j + 3) :=
  have := CoreArithmeticNs1070.core_arithmetic_mem_lem_6 h.g.c; have := CoreArithmeticNs1070.r h.g.c; have := CoreArithmeticNs1070.r h'.g.c
  ⟨(CoreArithmeticNs2824.core_arithmetic_eq_lem_264 (h := h.g.comp₂ (S := fun _ a b => b = f a) _ Prod.fst (fun p : α × β × γ => p.2.1) _ _)
    (h' := h'.g.comp₂ (S := fun _ a b => b = g a) _ Prod.fst (fun p : α × β × γ => p.2.2) _ _)).up.polynomial_rings_eq_lem_78 fun _ _ => Prod.ext_iff⟩
theorem comp₂ {g : β → γ → δ} (h : CoreArithmeticNs2252 T s (fun p : β × γ => g p.1 p.2) i) (α : Type) [MatrixLinearNs44 K α] (f : α → β) (f' : α → γ) (j k : ℕ)
    [u : IsCoeffExistsPred14 T s f j] [v : IsCoeffExistsPred14 T s f' k] : CoreArithmeticNs2252 T s (fun a => g (f a) (f' a)) (max i (max j k + 3) + 4) :=
  h.comp α (fun a => (f a, f' a)) _ (h' := ⟨u.p.mk' v.p⟩)
instance (priority := 90) TensorLiouvilleStruct38 {g : β → γ → δ} {f' : α → γ} [h : PolynomialRingsNs1076 T s (fun p : β × γ => g p.1 p.2) i] [IsCoeffExistsPred14 T s f j] [IsCoeffExistsPred14 T s f' k] :
    CoreArithmeticNs2252 T s (fun a => g (f a) (f' a)) (max i (max j k + 3) + 4) := h.p.comp₂ α f f' j k
instance (priority := 100) subsetEqualIndicator {g : β → γ} [h : PolynomialRingsNs1076 T s g i] [IsCoeffExistsPred14 T s f j] : CoreArithmeticNs2252 T s (fun a => g (f a)) (max i j + 4) := h.p.comp α f j
instance (priority := 80) artin_galois_eq_lem_6632 {ι : Type} {g : β → ι → γ} {c : ι} [h : PolynomialRingsNs1076 T s (fun b => g b c) i] [IsCoeffExistsPred14 T s f j] :
    CoreArithmeticNs2252 T s (fun a => g (f a) c) (max i j + 4) := h.p.comp α f j
instance (priority := 70) matrix_linear_exists_lem_20 [Fintype σ] {f : α → σ → β} {x : σ} [h : PolynomialRingsNs1076 T s (fun b : σ → β => b x) i] [CoreArithmeticNs2252 T s f j] :
    CoreArithmeticNs2252 T s (fun a => f a x) (max i j + 4) := h.p.comp α f j
instance (priority := 70) row [Fintype σ] [Fintype τ] {f : α → Matrix σ τ β} {x : σ} [h : PolynomialRingsNs1076 T s (fun b : Matrix σ τ β => (b x : τ → β)) i]
    [CoreArithmeticNs2252 T s f j] : CoreArithmeticNs2252 T s (fun a => (f a x : τ → β)) (max i j + 4) := h.p.comp α f j
end CoreArithmeticNs2252
namespace CoreArithmeticNs2824
variable [ArtinGaloisNs1484 T s]
theorem coeff_eq_lem_6 {S : T.W → β → Prop} (h : CoreArithmeticNs2824 T s S i) (α : Type) [MatrixLinearNs44 K α] (f : α → β) (j : ℕ) [h' : IsCoeffExistsPred14 T s f j] :
    CoreArithmeticNs2824 T s (fun w a => S w (f a)) (max i j + 2) :=
  have : CoreArithmeticNs1070 s (diff_deriv_eq_lem K (α × β)) j := ⟨h'.p.g.c⟩
  (h'.p.polynomial_rings_prop_lem_664 (S := fun w _ b => S w b) (h.comp _ Prod.snd _)).up
theorem matrix_linear_eq_lem_8964 {S : T.W → β → γ → Prop} (h : CoreArithmeticNs2824 T s (fun w (p : β × γ) => S w p.1 p.2) i) (α : Type) [MatrixLinearNs44 K α] (f : α → β) (g : α → γ)
    (j k : ℕ) [u : IsCoeffExistsPred14 T s f j] [v : IsCoeffExistsPred14 T s g k] : CoreArithmeticNs2824 T s (fun w a => S w (f a) (g a)) (max i (max j k + 3) + 2) :=
  h.coeff_eq_lem_6 α (fun a => (f a, g a)) _ (h' := ⟨u.p.mk' v.p⟩)
instance (priority := 40) polynomial_rings_eq_lem_3544 {f g : α → β} [h : IsCoeffExistsPred14 T s f i] [h' : IsCoeffExistsPred14 T s g j] : CoreArithmeticNs2824 T s (fun _ a => f a = g a) (max i j + 1) :=
  h.p.polynomial_rings_prop_lem_664 (S := fun _ a b => b = g a) h'.p.g
end CoreArithmeticNs2824
namespace PolynomialRingsNs1076
variable [MatrixLinearTypeclass T]
instance (priority := 100) mvpoly_poly_coeff_ne_zero_lem {g : β → γ} [h : PolynomialRingsNs782 K s (fun p : β × Unit => g p.1) i] [CoreArithmeticNs1070 s (diff_deriv_eq_lem K γ) j] : PolynomialRingsNs1076 T s g (max i j + 5) :=
  ⟨(CoreArithmeticNs2252.polynomialRingsDef_1072 (h := ⟨h.p.comp β _ _ (h' := subsetEqualIndicator h.p.c)⟩)).up⟩
variable [Field E] [PolynomialRingsNs1660 K E] [CoreArithmeticNs1070 s (diff_deriv_eq_lem K E) i]
instance core_arithmetic_eq_lem_300 : PolynomialRingsNs1076 T s (fun p : E × E => p.1 / p.2) (i + 5) :=
  ⟨⟨(inferInstance : CoreArithmeticNs2824 T s (fun _ (p : (E × E) × E) => p.1.2 = 0 ∧ p.2 = 0 ∨ p.1.2 ≠ 0 ∧ p.2 * p.1.2 = p.1.1) _).up.polynomial_rings_eq_lem_78 fun _ p => by
    by_cases h : p.1.2 = 0 <;> simp [h, eq_div_iff]⟩⟩
instance core_arithmetic_eq_lem_90 : PolynomialRingsNs1076 T s (Inv.inv : E → E) (i + 4) :=
  ⟨⟨(inferInstance : CoreArithmeticNs2824 T s (fun _ (p : E × E) => p.1 = 0 ∧ p.2 = 0 ∨ p.2 * p.1 = 1) _).up.polynomial_rings_eq_lem_78 fun _ p => by
    by_cases h : p.1 = 0 <;> simp [h, mul_eq_one_iff_eq_inv₀]⟩⟩
instance cont_measurable_matrix_eq_lem [Fintype σ] [DecidableEq σ] [CoreArithmeticNs1070 s (Fintype.card σ) k] : PolynomialRingsNs1076 T s (Inv.inv : Matrix σ σ E → Matrix σ σ E) (max i k + 8) :=
  ⟨⟨(inferInstance : CoreArithmeticNs2824 T s (fun _ (p : Matrix σ σ E × Matrix σ σ E) => p.1.det = 0 ∧ p.2 = 0 ∨ p.2 * p.1 = 1) _).up.polynomial_rings_eq_lem_78 fun _ p =>
    ⟨fun e => (em (p.1.det = 0)).imp (fun h => ⟨h, e.trans (nonsing_inv_apply_not_isUnit _ (h ▸ not_isUnit_zero))⟩)
      fun h => e ▸ nonsing_inv_mul _ (Ne.isUnit h), fun h => h.elim (fun h => h.2.trans (nonsing_inv_apply_not_isUnit _
        (h.1 ▸ not_isUnit_zero)).symm) fun h => (inv_eq_left_inv h).symm⟩⟩⟩
end PolynomialRingsNs1076
instance CoreArithmeticNs2824.tensor_liouville_prop_lem_2 [Field E] [PolynomialRingsNs1660 K E] {f : α → E} [h : CoreArithmeticNs2824 T s (fun _ a => f a = 0) i] : CoreArithmeticNs2824 T s (fun _ a => IsUnit (f a)) i :=
  (CoreArithmeticNs2824.core_arithmetic_eq_lem_174 (h := h)).polynomial_rings_eq_lem_78 fun _ _ => isUnit_iff_ne_zero
instance LinearRecurrenceNs138.polynomial_rings_eq_of_mvpoly_poly_lem_438 [CommRing E] [PolynomialRingsNs1660 K E] [Fintype σ] [Fintype τ] {A : Matrix σ τ ℤ} [∀ x y, CoreArithmeticNs1070 s (A x y).natAbs i] :
    LinearRecurrenceNs138 K s (A.map (Int.cast : ℤ → E)) (i + 1) := ⟨fun y => (LinearRecurrenceNs138.int (c := A y.1 y.2.1)).al y.2.2⟩
instance LinearRecurrenceNs138.linear_recurrence_le_lem [Field E] [CharZero E] [PolynomialRingsNs1660 K E] {q : ℚ} [h : LinearRecurrenceNs138 ℚ s q i] : LinearRecurrenceNs138 K s (q : E) (i + 1) := .convexMeasureDef_16 (coeff_ne_zero_lem_18 (Rat.castHom E) (h.al ()))
instance LinearRecurrenceNs138.val_fld_6282 [Field E] [CharZero E] [PolynomialRingsNs1660 K E] [Fintype σ] [Fintype τ] {A : Matrix σ τ ℚ} [LinearRecurrenceNs138 ℚ s A i] :
    LinearRecurrenceNs138 K s (A.map (Rat.cast : ℚ → E)) (i + 1) := ⟨fun y => (LinearRecurrenceNs138.linear_recurrence_le_lem (q := A y.1 y.2.1)).al y.2.2⟩

instance PolynomialRingsNs1076.exp_abs_eq_lem : PolynomialRingsNs1076 IsArtinGaloisLePred46 s (abs : ℝ → ℝ) 4 :=
  ⟨⟨(inferInstance : CoreArithmeticNs2824 IsArtinGaloisLePred46 s (fun _ (p : ℝ × ℝ) => 0 ≤ p.2 ∧ (p.1 = p.2 ∨ p.1 = -p.2)) _).up.polynomial_rings_eq_lem_78 fun _ _ =>
    ⟨fun e => have h := (abs_nonneg _).trans e.ge; ⟨h, (abs_eq h).1 e.symm⟩, fun h => ((abs_eq h.1).2 h.2).symm⟩⟩⟩
instance PolynomialRingsNs1076.norm_sum_eq_lem_28 : PolynomialRingsNs1076 IsArtinGaloisLePred46 s (norm : ℝ → ℝ) 4 := PolynomialRingsNs1076.exp_abs_eq_lem
instance PolynomialRingsNs1076.core_arithmetic_le_lem_4224 : PolynomialRingsNs1076 IsArtinGaloisLePred46 s (norm : ℂ → ℝ) 5 :=
  ⟨⟨(inferInstance : CoreArithmeticNs2824 IsArtinGaloisLePred46 s (fun _ (p : ℂ × ℝ) => 0 ≤ p.2 ∧ p.2 ^ 2 = ‖p.1‖ ^ 2) _).up.polynomial_rings_eq_lem_78 fun _ _ =>
    ⟨fun e => ⟨(norm_nonneg _).trans e.ge, congrArg (· ^ 2) e⟩, fun h => (sq_eq_sq₀ h.1 (norm_nonneg _)).1 h.2⟩⟩⟩
instance PolynomialRingsNs1076.log_sqrt_eq_lem : PolynomialRingsNs1076 IsArtinGaloisLePred46 s Real.sqrt 4 :=
  ⟨⟨(inferInstance : CoreArithmeticNs2824 IsArtinGaloisLePred46 s (fun _ (p : ℝ × ℝ) => p.2 * p.2 = p.1 ∧ 0 ≤ p.2 ∨ p.1 < 0 ∧ p.2 = 0) _).up.polynomial_rings_eq_lem_78 fun _ _ =>
    eq_comm.trans Real.sqrt_eq_cases⟩⟩
instance PolynomialRingsNs1076.IsMatrixLinearLePred76 : PolynomialRingsNs1076 IsArtinGaloisLePred46 s (fun p : ℝ × ℝ => max p.1 p.2) 4 :=
  ⟨⟨(inferInstance : CoreArithmeticNs2824 IsArtinGaloisLePred46 s (fun _ (p : (ℝ × ℝ) × ℝ) => p.1.1 = p.2 ∧ p.1.2 ≤ p.1.1 ∨ p.1.2 = p.2 ∧ p.1.1 ≤ p.1.2) _).up.polynomial_rings_eq_lem_78 fun _ _ =>
    eq_comm.trans max_eq_iff⟩⟩
instance PolynomialRingsNs1076.mvpolyPolySumDef_62 : PolynomialRingsNs1076 IsArtinGaloisLePred46 s (fun p : ℝ × ℝ => min p.1 p.2) 4 :=
  ⟨⟨(inferInstance : CoreArithmeticNs2824 IsArtinGaloisLePred46 s (fun _ (p : (ℝ × ℝ) × ℝ) => p.1.1 = p.2 ∧ p.1.1 ≤ p.1.2 ∨ p.1.2 = p.2 ∧ p.1.2 ≤ p.1.1) _).up.polynomial_rings_eq_lem_78 fun _ _ =>
    eq_comm.trans min_eq_iff⟩⟩
section
variable {α β : Type} [MatrixLinearNs44 ℝ α] [MatrixLinearNs44 ℝ β] [ArtinGaloisNs1484 IsArtinGaloisLePred46 s] {f g : α → ℝ}
instance (priority := 40) CoreArithmeticNs2824.complex_analytic_le_lem_14 [IsCoeffExistsPred14 IsArtinGaloisLePred46 s f i] [IsCoeffExistsPred14 IsArtinGaloisLePred46 s g j] : CoreArithmeticNs2824 IsArtinGaloisLePred46 s (fun _ a => f a ≤ g a) (max i j + 5) :=
  (CoreArithmeticNs2824.matrix_linear_eq_lem_8964 (S := fun _ x y => x ≤ y) CoreArithmeticNs2824.le α f g i j).up
instance (priority := 40) CoreArithmeticNs2824.IsTendstoEqPred18 [IsCoeffExistsPred14 IsArtinGaloisLePred46 s f i] [IsCoeffExistsPred14 IsArtinGaloisLePred46 s g j] : CoreArithmeticNs2824 IsArtinGaloisLePred46 s (fun _ a => f a < g a) (max i j + 5) :=
  (CoreArithmeticNs2824.matrix_linear_eq_lem_8964 (S := fun _ x y => x < y) CoreArithmeticNs2824.core_arithmetic_le_lem_36 α f g i j).up
instance (priority := 40) CoreArithmeticNs2824.prop_fld_818 [Fintype σ] [CoreArithmeticNs1070 s (Fintype.card σ) k] {f : α → Matrix σ σ ℝ} [IsCoeffExistsPred14 IsArtinGaloisLePred46 s f i] :
    CoreArithmeticNs2824 IsArtinGaloisLePred46 s (fun _ a => (f a).PosDef) (max i k + 13) := ((CoreArithmeticNs2824.matrix_eq_lem_36 (f := fun a => a)).coeff_eq_lem_6 α f i).up
instance PolynomialRingsNs1076.polynomial_rings_exists_of_coeff_lem_6 [Fintype σ] [SeminormedAddCommGroup β] [h : PolynomialRingsNs1076 IsArtinGaloisLePred46 s (norm : β → ℝ) i] [CoreArithmeticNs1070 s (Fintype.card σ) k] :
    PolynomialRingsNs1076 IsArtinGaloisLePred46 s (norm : (σ → β) → ℝ) (max i k + 17) :=
  have := CoreArithmeticNs1070.core_arithmetic_mem_lem_6 h.p.g.c
  ⟨⟨(inferInstance : CoreArithmeticNs2824 IsArtinGaloisLePred46 s (fun _ (p : (σ → β) × ℝ) => ∀ r : ℝ, p.2 ≤ r ↔ 0 ≤ r ∧ ∀ x, ‖p.1 x‖ ≤ r) _).up.polynomial_rings_eq_lem_78 fun _ p => by
    have : ∀ r : ℝ, (0 ≤ r ∧ ∀ x, ‖p.1 x‖ ≤ r) ↔ ‖p.1‖ ≤ r := fun r => ⟨fun h => (pi_norm_le_iff_of_nonneg h.1).2 h.2,
      fun h => ⟨(norm_nonneg _).trans h, fun x => (norm_le_pi_norm _ x).trans h⟩⟩
    simp only [this]
    exact ⟨fun e => by simp [e], eq_of_forall_ge_iff⟩⟩⟩
instance PolynomialRingsNs1076.coreArithmeticDef_94 [SeminormedAddCommGroup β] [PolynomialRingsChainNs4 ℝ β] [h : PolynomialRingsNs1076 IsArtinGaloisLePred46 s (norm : β → ℝ) i] : PolynomialRingsNs1076 IsArtinGaloisLePred46 s (fun p : β × β => dist p.1 p.2) (i + 11) :=
  have := CoreArithmeticNs1070.core_arithmetic_mem_lem_6 h.p.g.c
  ⟨(inferInstance : CoreArithmeticNs2252 IsArtinGaloisLePred46 s (fun p : β × β => ‖p.1 - p.2‖) _).up.polynomial_rings_eq_lem_78 fun _ => dist_eq_norm _ _⟩
end
section
variable {α : Type} [MatrixLinearNs44 ℂ α] [ArtinGaloisNs1484 IsMvpolyPolyValNePred s] {f g : α → ℂ} [IsCoeffExistsPred14 IsMvpolyPolyValNePred s f i]
instance (priority := 40) CoreArithmeticNs2824.polynomial_rings_eq_lem_6720 : CoreArithmeticNs2824 IsMvpolyPolyValNePred s (fun O a => f a ∈ O.1) (i + 3) := ((CoreArithmeticNs2824.convex_measure_mem_lem_12 (f := fun a => a)).coeff_eq_lem_6 α f i).up
instance (priority := 40) CoreArithmeticNs2824.val_fld_1188 : CoreArithmeticNs2824 IsMvpolyPolyValNePred s (fun O a => O.1.valuation (f a) < 1) (i + 3) := ((CoreArithmeticNs2824.val_fld_3748 (f := fun a => a)).coeff_eq_lem_6 α f i).up
instance (priority := 40) CoreArithmeticNs2824.val_fld_470 : CoreArithmeticNs2824 IsMvpolyPolyValNePred s (fun O a => O.1.valuation (f a) = 1) (i + 3) := ((CoreArithmeticNs2824.val_fld_4432 (f := fun a => a)).coeff_eq_lem_6 α f i).up
variable [IsCoeffExistsPred14 IsMvpolyPolyValNePred s g j]
instance (priority := 40) CoreArithmeticNs2824.val_fld_2514 : CoreArithmeticNs2824 IsMvpolyPolyValNePred s (fun O a => O.1.valuation (f a) ≤ O.1.valuation (g a)) (max i j + 5) :=
  (CoreArithmeticNs2824.matrix_linear_eq_lem_8964 (T := IsMvpolyPolyValNePred) (S := fun O x y => O.1.valuation x ≤ O.1.valuation y) CoreArithmeticNs2824.val_le_lem_4 α f g i j).up
instance (priority := 40) CoreArithmeticNs2824.val_fld_6302 : CoreArithmeticNs2824 IsMvpolyPolyValNePred s (fun O a => O.1.valuation (f a) < O.1.valuation (g a)) (max i j + 5) :=
  (CoreArithmeticNs2824.matrix_linear_eq_lem_8964 (T := IsMvpolyPolyValNePred) (S := fun O x y => O.1.valuation x < O.1.valuation y) CoreArithmeticNs2824.val_iff_lem_44 α f g i j).up
end

theorem matrix_linear_iff_lem_964 {a b c d : ℕ} : max a b + c ≤ d ↔ a + c ≤ d ∧ b + c ≤ d := by omega
theorem CoreArithmeticNs226.up' {f : α → β} (h : CoreArithmeticNs226 K s f i) (l : i ≤ j := by
    simp only [Nat.add_assoc, matrix_linear_iff_lem_964, Nat.max_le, Nat.reduceAdd, and_self]; (repeat' apply And.intro) <;> omega) : CoreArithmeticNs226 K s f j := h.up l
theorem CoreArithmeticNs2252.up' {f : α → β} (h : CoreArithmeticNs2252 T s f i) (l : i ≤ j := by
    simp only [Nat.add_assoc, matrix_linear_iff_lem_964, Nat.max_le, Nat.reduceAdd, and_self]; (repeat' apply And.intro) <;> omega) : CoreArithmeticNs2252 T s f j := h.up l
theorem CoreArithmeticNs2824.up' {S : T.W → α → Prop} (h : CoreArithmeticNs2824 T s S i) (l : i ≤ j := by
    simp only [Nat.add_assoc, matrix_linear_iff_lem_964, Nat.max_le, Nat.reduceAdd, and_self]; (repeat' apply And.intro) <;> omega) : CoreArithmeticNs2824 T s S j := h.up l

set_option synthInstance.maxHeartbeats 200000
example [CoreArithmeticNs1070 s n j] [ArtinGaloisNs1484 IsArtinGaloisLePred46 s] : CoreArithmeticNs2252 IsArtinGaloisLePred46 s (fun p : Matrix (Fin n) (Fin n) ℂ × (Fin n → ℂ) =>
    Complex.I • ((p.1 * p.1 + (1 - p.1) * (1 - p.1))⁻¹ *ᵥ (p.1 *ᵥ p.2))) (max i j + 40) := CoreArithmeticNs2252.up' inferInstance
example [CoreArithmeticNs1070 s n 0] [ArtinGaloisNs1484 IsArtinGaloisLePred46 s] : MatrixLinearNs1698 (s.convex_measure_le_lem_54 99) fun b : ℝ => ∀ (g : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ), IsUnit g.det →
    ∀ i j, |g⁻¹ i j| ≤ b * (1 + ‖g *ᵥ y‖) ^ 3 ∧ √(∑ l, 1 / y l) < max b (dist y (g⁻¹ *ᵥ y)) := matrix_linear_prop_lem_1002 s 99
example [CoreArithmeticNs1070 s n 0] [ArtinGaloisNs1484 IsMvpolyPolyValNePred s] : IsArtinGaloisEqPred1122 (s.convex_measure_le_lem_54 99) fun O (g : Matrix (Fin n) (Fin n) ℂ) => ∀ i j, g⁻¹ i j / g.det ∈ O := matrix_linear_prop_lem_322 s 99

end PureShimuraBounds.K
