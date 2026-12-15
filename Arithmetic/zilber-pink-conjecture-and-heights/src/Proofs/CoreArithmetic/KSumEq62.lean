import Proofs.MatrixLinear.PMono

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.K
open Finset PolynomialRingsNs274 Matrix P
attribute [local irreducible] tensorPower

structure Sc where
  F : ℕ → ℕ
  R : ℕ
  mono : Monotone F
  le : ∀ x, ContainsSpecialLinear x → tensorPower^[99] x ≤ F x
  matrix_linear_mem_of_mvpoly_poly_lem_134 : ContainsSpecialLinear R
def sum_eq_lem_62 (m : ℕ) {R : ℕ} (b : ContainsSpecialLinear R) : Sc := ⟨ack (m + 4), R, ack_mono_right _, fun _ b => (abs_le_of_mono_lem_12 (IsCoreArithmeticEqPred2 b)).trans (ack_le_ack (by omega) le_rfl), b⟩
def coreArithmeticDef_2880 {R : ℕ} (b : ContainsSpecialLinear R) : Sc := sum_eq_lem_62 2 b
def coreArithmeticDef_1832 {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) {R : ℕ} (b : ContainsSpecialLinear R) : Sc := ⟨F, R, g.mono, fun x b => ((mvpoly_poly_le_lem_174 b).trans (matrix_linear_le_lem_576 8 _)).trans (g.le x), b⟩
namespace Sc
variable (s : Sc) {i j : ℕ}
def convex_measure_le_lem_54 (j : ℕ) : ℕ := s.F^[j] s.R
theorem computable_eq_lem_30 (j : ℕ) : s.convex_measure_le_lem_54 (j + 1) = s.F (s.convex_measure_le_lem_54 j) := Function.iterate_succ_apply' _ _ _
theorem abs_lt_lem_418 (j : ℕ) : ContainsSpecialLinear (s.convex_measure_le_lem_54 j) := j.rec s.matrix_linear_mem_of_mvpoly_poly_lem_134 fun j b => b.trans (((polynomial_rings_le_lem_384 _ _).trans (s.le _ b)).trans (s.computable_eq_lem_30 j).ge)
theorem matrix_linear_le_lem_32 (j : ℕ) (k : ℕ) (h : k ≤ 99 := by omega) : tensorPower^[k] (s.convex_measure_le_lem_54 j) ≤ s.convex_measure_le_lem_54 (j + 1) :=
  (polynomial_rings_le_lem_1484 h _).trans ((s.le _ (s.abs_lt_lem_418 j)).trans (s.computable_eq_lem_30 j).ge)
theorem up (h : i ≤ j := by omega) : s.convex_measure_le_lem_54 i ≤ s.convex_measure_le_lem_54 j := monotone_nat_of_le_succ (s.matrix_linear_le_lem_32 · 0) h
end Sc
theorem core_arithmetic_le_lem_2526 {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) {j n : ℕ} (h : j ≤ 9 * n) (R : ℕ) : A j R ≤ F^[n] R :=
  (Function.monotone_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) h R).trans ((congrFun (Function.iterate_mul _ 9 n) R).trans_le
    (g.mono.le_iterate_of_le g.le n R))

class CoreArithmeticNs1070 (s : Sc) (n : ℕ) (j : outParam ℕ) : Prop where le : n ≤ s.convex_measure_le_lem_54 j
variable {s : Sc} {i j k l m n : ℕ} {K α β γ σ τ υ ι E : Type}
theorem absDef (s : Sc) (n k : ℕ) {j : ℕ} [h : CoreArithmeticNs1070 s n j] (l : j ≤ k := by first | decide | omega) : n ≤ s.convex_measure_le_lem_54 k := h.le.trans (s.up l)
namespace CoreArithmeticNs1070
class CoreArithmeticTypeclass (b : Bool) : Prop where h : b = true
instance : CoreArithmeticTypeclass (no_index true) := ⟨rfl⟩
instance (priority := 10) core_arithmetic_eq_lem_126 [h : CoreArithmeticTypeclass (Nat.ble n 65536)] : CoreArithmeticNs1070 s (no_index (OfNat.ofNat n)) 0 := ⟨IsCoreArithmeticEqPred2 s.matrix_linear_mem_of_mvpoly_poly_lem_134 (Nat.le_of_ble_eq_true h.h)⟩
instance convex_measure_le_lem_54 : CoreArithmeticNs1070 s (s.convex_measure_le_lem_54 j) j := ⟨le_rfl⟩
instance h_step_hyp_4830 {R : ℕ} {b : ContainsSpecialLinear R} : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) R 0 := ⟨le_rfl⟩
instance h_step_hyp_59698 {F R} {g : PolynomialRingsNs712 F} {b : ContainsSpecialLinear R} : CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) R 0 := ⟨le_rfl⟩
instance h_step_hyp_60944 {R : ℕ} {b : ContainsSpecialLinear R} : CoreArithmeticNs1070 (sum_eq_lem_62 k b) R 0 := ⟨le_rfl⟩
section
variable [a : CoreArithmeticNs1070 s m i] [b : CoreArithmeticNs1070 s n j]
instance mul : CoreArithmeticNs1070 s (m * n) (max i j + 1) := ⟨(tensor_liouville_le_lem_8 (absDef s m _) (absDef s n _)).trans (s.matrix_linear_le_lem_32 _ 1)⟩
instance add : CoreArithmeticNs1070 s (m + n) (max i j + 1) := ⟨le_trans (by nlinarith [absDef s m (max i j), absDef s n (max i j)]) ((sqrt_norm_sum_le_lem _).trans (s.matrix_linear_le_lem_32 _ 1))⟩
instance pow : CoreArithmeticNs1070 s (m ^ n) (max i j + 1) := ⟨(artin_galois_le_of_nat_deg_lem ((absDef s m _).trans (Nat.le_add_right _ _)) ((absDef s n _).trans (Nat.le_add_right _ _))).trans
  (s.matrix_linear_le_lem_32 _ 1)⟩
instance IsMatrixLinearLePred76 : CoreArithmeticNs1070 s (max m n) (max i j) := ⟨max_le (absDef s m _) (absDef s n _)⟩
omit b
instance computable_abs_exists_lem : CoreArithmeticNs1070 s m.factorial (i + 1) := ⟨((Nat.factorial_le a.le).trans (polynomial_rings_le_lem_838 _)).trans (s.matrix_linear_le_lem_32 _ 1)⟩
instance core_arithmetic_prop_lem_12 : CoreArithmeticNs1070 s (m - n) i := ⟨(Nat.sub_le _ _).trans a.le⟩
instance core_arithmetic_eq_lem_300 : CoreArithmeticNs1070 s (m / n) i := ⟨(Nat.div_le_self _ _).trans a.le⟩
instance IsMatrixLinearLePred72 : CoreArithmeticNs1070 s (range m).card i := ⟨(card_range m).trans_le a.le⟩
instance val (x : Fin m) : CoreArithmeticNs1070 s x.1 i := ⟨x.2.le.trans a.le⟩
theorem polynomial_rings_eq_lem_78 {σ : Type} {u v : Fintype σ} (e : @Fintype.card σ v = m) : CoreArithmeticNs1070 s (@Fintype.card σ u) i :=
  ⟨(Subsingleton.elim u v ▸ e :).trans_le a.le⟩
instance fin {_ : Fintype (Fin m)} : CoreArithmeticNs1070 s (Fintype.card (Fin m)) i := polynomial_rings_eq_lem_78 (Fintype.card_fin m)
end
instance tensor_liouville_prop_lem_2 {_ : Fintype Unit} : CoreArithmeticNs1070 s (Fintype.card Unit) 0 := polynomial_rings_eq_lem_78 (a := ⟨IsCoreArithmeticEqPred2 s.matrix_linear_mem_of_mvpoly_poly_lem_134⟩) Fintype.card_unit
instance empty {_ : Fintype Empty} : CoreArithmeticNs1070 s (Fintype.card Empty) 0 := polynomial_rings_eq_lem_78 (a := ⟨IsCoreArithmeticEqPred2 s.matrix_linear_mem_of_mvpoly_poly_lem_134⟩) Fintype.card_empty
instance h_step_hyp_14 {_ : Fintype Bool} : CoreArithmeticNs1070 s (Fintype.card Bool) 0 := polynomial_rings_eq_lem_78 (a := ⟨IsCoreArithmeticEqPred2 s.matrix_linear_mem_of_mvpoly_poly_lem_134⟩) Fintype.card_bool
section
variable [Fintype σ] [Fintype τ] [a : CoreArithmeticNs1070 s (Fintype.card σ) i] [CoreArithmeticNs1070 s (Fintype.card τ) j]
instance card_prod_le_lem_40 {_ : Fintype (σ × τ)} : CoreArithmeticNs1070 s (Fintype.card (σ × τ)) (max i j + 1) := polynomial_rings_eq_lem_78 (Fintype.card_prod σ τ)
instance matrix_linear_le_lem_2338 {_ : Fintype (σ ⊕ τ)} : CoreArithmeticNs1070 s (Fintype.card (σ ⊕ τ)) (max i j + 1) := polynomial_rings_eq_lem_78 (Fintype.card_sum (α := σ) (β := τ))
instance polynomial_rings_eq_lem_74 {_ : Fintype (τ → σ)} : CoreArithmeticNs1070 s (Fintype.card (τ → σ)) (max i j + 1) := by classical exact polynomial_rings_eq_lem_78 Fintype.card_fun
instance opt {_ : Fintype (Option σ)} : CoreArithmeticNs1070 s (Fintype.card (Option σ)) (max i 0 + 1) := polynomial_rings_eq_lem_78 (a := add (b := ⟨IsCoreArithmeticEqPred2 s.matrix_linear_mem_of_mvpoly_poly_lem_134⟩)) Fintype.card_option
instance h_step_hyp_16152 {p : σ → Prop} {_ : Fintype {x // p x}} : CoreArithmeticNs1070 s (Fintype.card {x // p x}) i := ⟨(Fintype.card_subtype_le p).trans a.le⟩
instance (priority := 100) norm_ne_zero_of_deriv_inj_lem (t : Finset σ) : CoreArithmeticNs1070 s t.card i := ⟨t.card_le_univ.trans a.le⟩
end
instance matrix_linear_lt_lem_72 : CoreArithmeticNs1070 s (diff_deriv_eq_lem K K) 0 := ⟨IsCoreArithmeticEqPred2 s.matrix_linear_mem_of_mvpoly_poly_lem_134 (k := 1)⟩
instance matrix_linear_le_lem_1868 : CoreArithmeticNs1070 s (diff_deriv_eq_lem ℝ ℂ) 0 := ⟨IsCoreArithmeticEqPred2 s.matrix_linear_mem_of_mvpoly_poly_lem_134 (k := 2)⟩
instance h_step_hyp_2612 : CoreArithmeticNs1070 s (diff_deriv_eq_lem K Unit) 0 := ⟨Fintype.card_empty.trans_le (Nat.zero_le _)⟩
variable [MatrixLinearNs44 K α] [MatrixLinearNs44 K β] [CoreArithmeticNs1070 s (diff_deriv_eq_lem K α) i] [CoreArithmeticNs1070 s (diff_deriv_eq_lem K β) j] {_ : Fintype σ} {_ : Fintype τ} [CoreArithmeticNs1070 s (Fintype.card σ) k]
  [CoreArithmeticNs1070 s (Fintype.card τ) l]
instance cont_eq_lem_288 : CoreArithmeticNs1070 s (diff_deriv_eq_lem K (α × β)) (max i j + 1) := polynomial_rings_eq_lem_78 (m := diff_deriv_eq_lem K α + diff_deriv_eq_lem K β) Fintype.card_sum
instance card_le_lem_12 : CoreArithmeticNs1070 s (diff_deriv_eq_lem K (σ → α)) (max k i + 1) := polynomial_rings_eq_lem_78 (m := Fintype.card σ * diff_deriv_eq_lem K α) (Fintype.card_prod _ _)
instance polynomial_rings_eq_lem_3906 : CoreArithmeticNs1070 s (diff_deriv_eq_lem K (Matrix σ τ α)) (max k (max l i + 1) + 1) := card_le_lem_12 (α := τ → α)
end CoreArithmeticNs1070

variable [Field K] [MatrixLinearNs44 K α] [MatrixLinearNs44 K β] [MatrixLinearNs44 K γ] [MatrixLinearNs44 K E]
class LinearRecurrenceNs138 (K : Type) [Field K] (s : Sc) {β : Type} [MatrixLinearNs44 K β] (b : β) (j : outParam ℕ) : Prop where al : IsArtinGaloisEqPred1018 K (s.convex_measure_le_lem_54 j) b
class CoreArithmeticNs226 (K : Type) [Field K] (s : Sc) {α β : Type} [MatrixLinearNs44 K α] [MatrixLinearNs44 K β] (f : α → β) (j : outParam ℕ) : Prop where
  c : diff_deriv_eq_lem K α ≤ s.convex_measure_le_lem_54 j
  h : MatrixLinearNs2040 K (s.convex_measure_le_lem_54 j) f
class PolynomialRingsNs782 (K : Type) [Field K] (s : Sc) {α β : Type} [MatrixLinearNs44 K α] [MatrixLinearNs44 K β] (f : α → β) (j : outParam ℕ) : Prop where p : CoreArithmeticNs226 K s f j
variable (K β) in
class PolynomialRingsChainNs4 [AddCommGroup β] : Prop where add : ∀ x y : β, MatrixLinearNs44.e (K := K) (x + y) = MatrixLinearNs44.e x + MatrixLinearNs44.e y
variable (K E) in
class PolynomialRingsNs1660 [CommRing E] : Prop extends PolynomialRingsChainNs4 K E where
  prod : ∀ {α ι : Type} [MatrixLinearNs44 K α] {R : ℕ}, ContainsSpecialLinear R → diff_deriv_eq_lem K α ≤ R → ∀ {t : Finset ι} {f : ι → α → E}, t.card ≤ R → (∀ i ∈ t, MatrixLinearNs2040 K R (f i)) →
    MatrixLinearNs2040 K (tensorPower^[28] R) fun a => ∏ i ∈ t, f i a
  al : ∀ {R : ℕ} {z : E}, ContainsSpecialLinear R → PolynomialRingsNs410 R z → IsArtinGaloisEqPred1018 K (tensorPower^[8] R) z
  la : ∀ {R : ℕ} {z : E}, ContainsSpecialLinear R → IsArtinGaloisEqPred1018 K R z → PolynomialRingsNs410 (tensorPower^[8] R) z
instance : PolynomialRingsNs1660 K K where
  add _ _ := rfl
  prod _ n _ _ c h := mono (sum_prod_mem_of_mvpoly_poly_lem n c h) (polynomial_rings_le_lem_1484 (by omega) _)
  al _ h _ := polynomial_rings_le_lem_1476 h (polynomial_rings_le_lem_384 _ _)
  la _ h := polynomial_rings_le_lem_1476 (h ()) (polynomial_rings_le_lem_384 _ _)
instance : PolynomialRingsNs1660 ℝ ℂ where
  add _ _ := funext fun j => by fin_cases j <;> rfl
  prod b n _ _ := prod_mem_of_card_lem_14 b n
  al b := matrix_linear_eq_lem_12432 b
  la {R z} b h := (congrArg _ (Complex.re_add_im z)).mp (polynomial_rings_le_lem_932 (R := tensorPower^[4] R) (polynomial_rings_le_lem_1476 (coeff_ne_zero_lem_18 Complex.ofRealHom (h (0 : Fin 2))) (polynomial_rings_le_lem_384 4 R))
    (card_sum_le_lem_134 (coeff_ne_zero_lem_18 Complex.ofRealHom (h (1 : Fin 2))) (poly_coeff_eq_zero_lem_24 b 1 (by omega) (by simp)) (IsCoreArithmeticEqPred2 b)) ((IsCoreArithmeticEqPred2 b).trans (polynomial_rings_le_lem_384 4 R)))
section
variable [AddCommGroup α] [AddCommGroup β] [u : PolynomialRingsChainNs4 K α] [v : PolynomialRingsChainNs4 K β] [Fintype σ] [Fintype τ]
instance : PolynomialRingsChainNs4 K (α × β) := ⟨fun x y => funext (Sum.rec (congrFun (u.add x.1 y.1)) (congrFun (v.add x.2 y.2)))⟩
instance : PolynomialRingsChainNs4 K (σ → α) := ⟨fun x y => funext fun j => congrFun (u.add (x j.1) (y j.1)) j.2⟩
instance : PolynomialRingsChainNs4 K (Matrix σ τ α) := inferInstanceAs (PolynomialRingsChainNs4 K (σ → τ → α))
instance LinearRecurrenceNs138.mvpoly_poly_eq_lem_20 : LinearRecurrenceNs138 K s (0 : β) 0 := ⟨fun j => (congrFun (AddMonoidHom.mk' _ v.add).map_zero j).symm ▸ polynomial_rings_le_lem_102 (IsCoreArithmeticEqPred2 s.matrix_linear_mem_of_mvpoly_poly_lem_134)⟩
end
namespace LinearRecurrenceNs138
theorem up {b : β} (h : LinearRecurrenceNs138 K s b i) (l : i ≤ j := by omega) : IsArtinGaloisEqPred1018 K (s.convex_measure_le_lem_54 j) b := fun x => polynomial_rings_le_lem_1476 (h.al x) (s.up l)
instance mk' {a : α} {b : β} [h : LinearRecurrenceNs138 K s a i] [h' : LinearRecurrenceNs138 K s b j] : LinearRecurrenceNs138 K s (a, b) (max i j) := ⟨Sum.rec h.up h'.up⟩
instance (priority := 100) matrix_linear_exists_lem_20 [Fintype σ] {b : σ → β} {x : σ} [h : LinearRecurrenceNs138 K s b i] : LinearRecurrenceNs138 K s (b x) i := ⟨fun y => h.al (x, y)⟩
instance (priority := 100) row [Fintype σ] [Fintype τ] {b : Matrix σ τ β} {x : σ} [h : LinearRecurrenceNs138 K s b i] : LinearRecurrenceNs138 K s (b x : τ → β) i :=
  ⟨fun y => h.al (x, y)⟩
instance core_arithmetic_eq_lem_90 [Field E] [r : PolynomialRingsNs1660 K E] {z : E} [h : LinearRecurrenceNs138 K s z i] : LinearRecurrenceNs138 K s z⁻¹ (i + 1) :=
  ⟨fun y => polynomial_rings_le_lem_1476 (r.al ((s.abs_lt_lem_418 i).trans (polynomial_rings_le_lem_384 8 _)) (poly_coeff_nat_deg_ne_zero_lem (r.la (s.abs_lt_lem_418 i) h.al)) y) (s.matrix_linear_le_lem_32 i 16)⟩
variable [CommRing E] [r : PolynomialRingsNs1660 K E]
theorem convexMeasureDef_16 {z : E} (h : PolynomialRingsNs410 (s.convex_measure_le_lem_54 i) z) : LinearRecurrenceNs138 K s z (i + 1) := ⟨fun y => polynomial_rings_le_lem_1476 (r.al (s.abs_lt_lem_418 i) h y) (s.matrix_linear_le_lem_32 i 8)⟩
instance int {c : ℤ} [h : CoreArithmeticNs1070 s c.natAbs i] : LinearRecurrenceNs138 K s (c : E) (i + 1) := convexMeasureDef_16 (polynomial_rings_le_of_abs_lem_8 ((Int.natCast_natAbs c).ge.trans (Int.ofNat_le.2 h.le)) (IsCoreArithmeticEqPred2 (s.abs_lt_lem_418 i)))
instance polynomial_rings_eq_of_mvpoly_poly_lem_4 [h : CoreArithmeticNs1070 s n i] : LinearRecurrenceNs138 K s (n : E) (i + 1) := Int.cast_natCast (R := E) n ▸ int (c := n) (h := h)
instance mvpoly_poly_eq_lem : LinearRecurrenceNs138 K s (1 : E) 1 := Nat.cast_one (R := E) ▸ polynomial_rings_eq_of_mvpoly_poly_lem_4 (h := ⟨IsCoreArithmeticEqPred2 s.matrix_linear_mem_of_mvpoly_poly_lem_134⟩)
instance core_arithmetic_eq_lem_126 [n.AtLeastTwo] [CoreArithmeticNs1070.CoreArithmeticTypeclass (Nat.ble n 65536)] : LinearRecurrenceNs138 K s (no_index (OfNat.ofNat n) : E) 1 := polynomial_rings_eq_of_mvpoly_poly_lem_4 (h := .core_arithmetic_eq_lem_126)
instance IsSubmoduleAbsExistsPred2 [MatrixLinearNs44 K ℂ] [PolynomialRingsNs1660 K ℂ] : LinearRecurrenceNs138 K s Complex.I 1 := convexMeasureDef_16 (poly_coeff_eq_zero_lem_24 (s.abs_lt_lem_418 0) 1 (by omega) (by simp))
end LinearRecurrenceNs138

end PureShimuraBounds.K
