import Proofs.PolynomialRings.PolynomialRingsNs1402CoreArithmeticNs1474
import Proofs.CoreArithmetic.NAbsLe420
import Proofs.WittSubspace.KAbs16

set_option autoImplicit false
namespace PureShimuraBounds.PolynomialRingsNs1402
open PureShimura PureShimura.PolynomialRingsNs280
open CoreArithmeticNs3740 (ConvexMeasureCellNs8)
variable {F G : ℕ → ℕ} {D : PolynomialRingsNs280} {R R' B B' j k r M : ℕ} {κ : Type}
theorem mono_eq_lem_66 (j k R : ℕ) : A j (A k R) = A (j + k) R := (Function.iterate_add_apply _ _ _ _).symm
theorem mono_le_lem_88 (j : ℕ) : Monotone (A j) := (ack_mono_right 6).iterate j
theorem core_arithmetic_le_lem_4240 (h : j ≤ k) (R : ℕ) : A j R ≤ A k R := Function.monotone_iterate_of_id_le (fun n => (lt_ack_right 6 n).le) h R
theorem matrix_linear_le_lem_576 (j R : ℕ) : R ≤ A j R := core_arithmetic_le_lem_4240 j.zero_le R
theorem abs_sum_eq_lem_10 (b : ℕ) : (b + 3) ^ (b + 3) ≤ A 1 b := (N.matrix_linear_eq_lem_192 b).trans (N.matrix_linear_mem_of_mvpoly_poly_lem_134 b)
theorem core_arithmetic_le_lem_2846 (h : 9 ≤ j) : PolynomialRingsNs712 (A j) := ⟨mono_le_lem_88 j, core_arithmetic_le_lem_4240 h⟩
theorem abs_eq_lem_1510 (g : PolynomialRingsNs712 F) (R : ℕ) : R ≤ F R := (matrix_linear_le_lem_576 9 R).trans (g.le R)
theorem polynomial_rings_le_lem_860 (g : PolynomialRingsNs712 F) (h : j ≤ k) (R : ℕ) : F^[j] R ≤ F^[k] R := Function.monotone_iterate_of_id_le (abs_eq_lem_1510 g) h R
theorem mono_lt_lem (g : PolynomialRingsNs712 F) (j : ℕ) : Monotone F^[j] := g.mono.iterate j
theorem abs_le_lem_2042 (g : PolynomialRingsNs712 F) (h : 0 < j) : PolynomialRingsNs712 F^[j] := ⟨mono_lt_lem g j, fun R => (g.le R).trans (polynomial_rings_le_lem_860 g (j := 1) h R)⟩
theorem card_abs_le_lem_6 (g : PolynomialRingsNs712 F) (j R : ℕ) : A (9 * j) R ≤ F^[j] R := by
  induction j with
  | zero => rfl
  | succ j h => rw [Nat.mul_succ, add_comm, ← mono_eq_lem_66, Function.iterate_succ_apply']; exact (g.le _).trans (g.mono h)
theorem abs_le_lem_1068 (F : ℕ → ℕ) (j : ℕ) : IsCombinatoricsGraphLePred60^[j] F = F^[99 ^ j] := by
  induction j with
  | zero => rfl
  | succ j h => rw [Function.iterate_succ_apply', h, pow_succ, Function.iterate_mul]; rfl
theorem matrix_linear_le_lem_554 {K : Type} [CommRing K] {z : K} (h : PolynomialRingsNs410 R z) (l : R ≤ R') : PolynomialRingsNs410 R' z :=
  h.imp fun _ u => ⟨u.1, u.2.1.trans l, fun i => (u.2.2.1 i).trans (Nat.cast_le.2 l), u.2.2.2⟩
theorem core_arithmetic_le_lem_6262 {K α : Type} [Field K] [MatrixLinearNs44 K α] {z : α} (h : IsArtinGaloisEqPred1018 K R z) (l : R ≤ R') : IsArtinGaloisEqPred1018 K R' z := fun i => matrix_linear_le_lem_554 (h i) l
theorem matrix_iff_lem_174 {α : Type} [MatrixLinearNs44 ℂ α] {S : α → Prop} (h : IsArtinGaloisEqPred1512 R S) (l : R ≤ R') : IsArtinGaloisEqPred1512 R' S := fun w a w' a' e =>
  h w a w' a' fun P Q p q => e P Q ⟨p.1.trans l, fun m => matrix_linear_le_lem_554 (p.2 m) l⟩ ⟨q.1.trans l, fun m => matrix_linear_le_lem_554 (q.2 m) l⟩
theorem matrix_linear_eq_lem_12628 (h : ArtinGaloisNs818 D R) (l : R ≤ R') : ArtinGaloisNs818 D R' :=
  ⟨le_trans h.1 l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Nat.cast_le.2 l)⟩, core_arithmetic_le_lem_6262 h.2.2 l⟩
theorem core_arithmetic_le_of_matrix_lem_48 {σ τ : Type} {α : Matrix σ τ ℚ} (h : MatrixLinearNs1734 R α) (l : R ≤ R') : MatrixLinearNs1734 R' α := fun i j => matrix_linear_le_lem_554 (h i j) l
theorem core_arithmetic_le_lem_6596 (h : ConvexMeasureSitesNs M R) (l : R ≤ R') : ConvexMeasureSitesNs M R' := ⟨h.1, h.2.1, h.2.2.trans l⟩
theorem core_arithmetic_le_lem_1238 {Γ} (h : ConvexMeasureCellNs8 D Γ R) (l : R ≤ R') : ConvexMeasureCellNs8 D Γ R' := ⟨h.1, h.2.1, h.2.2.trans l⟩
theorem core_arithmetic_le_lem_308 {n} {γ : matrixLinearDef_768 n} (h : MatrixLinearNs1282 R γ) (l : R ≤ R') : MatrixLinearNs1282 R' γ :=
  fun i j => ⟨(h i j).1.trans (Nat.cast_le.2 l), (h i j).2.trans (Nat.cast_le.2 l)⟩
theorem core_arithmetic_le_lem_6114 (h : IsAbsExistsPred132 D M R) (l : R ≤ R') : IsAbsExistsPred132 D M R' :=
  ⟨h.1.trans (Subgroup.closure_mono fun _ u => ⟨u.1, core_arithmetic_le_lem_308 u.2 l⟩), fun γ m => (h.2 γ m).imp fun _ u => ⟨core_arithmetic_le_lem_308 u.1 l, u.2⟩⟩
theorem PolynomialRingsNs402.mono {x : κ → ℂ} (h : PolynomialRingsNs402 R x) (l : R ≤ R') : PolynomialRingsNs402 R' x := ⟨h.1, h.2.imp fun _ u => ⟨u.1, fun i => matrix_linear_le_lem_554 (u.2 i) l⟩⟩
theorem CoreArithmeticNs782.mono {y} (h : CoreArithmeticNs782 D R y) (l : R ≤ R') : CoreArithmeticNs782 D R' y := ⟨h.1, core_arithmetic_le_lem_6262 h.2 l⟩
theorem CoreArithmeticNs1462.mono {K K' : ℂ → Prop} {η : _ → Fin r → ℂ} {f : _ → κ → ℂ} (h : CoreArithmeticNs1462 D K j η f) (l : ∀ z, K z → K' z) : CoreArithmeticNs1462 D K' j η f :=
  h.imp fun _ => .imp fun _ u => ⟨u.1, fun i => ⟨(u.2 i).1, fun m => l _ ((u.2 i).2.1 m), (u.2 i).2.2⟩⟩
theorem matrix_linear_exists_lem_1514 {η : _ → Fin r → ℂ} (h : MatrixLinearNs826.ComplexAnalyticNs18 M k η) : SchemesCurvesStruct258 D M k η := ⟨h.2.2.2.1, h.2.1, fun j f => ⟨h.2.2.2.2 j f, fun ⟨P, a, b⟩ =>
  PolynomialRingsNs1568.K.witt_subspace_eq_lem_792 (PolynomialRingsNs1568.K.witt_subspace_eq_of_mvpoly_poly_lem_6 (wt := 1) (fun o => (mul_one k).symm ▸ h.2.2.1 o) a) b⟩⟩
variable (f : F ≤ G) (l : R ≤ R')
include f
theorem PolynomialRingsNs1532.mono {Γ} {u : _ → Fin r → ℂ} (h : PolynomialRingsNs1532 F D B Γ k u) : PolynomialRingsNs1532 G D B Γ k u :=
  ⟨⟨core_arithmetic_le_lem_1238 h.sz.1 (f _), h.sz.2.1.trans (f _), fun B b y c => (h.sz.2.2 B b y c).mono (f _)⟩, h.polynomial_rings_iff_lem_218, h.sep⟩
theorem CoreArithmeticNs1074.mono (h : CoreArithmeticNs1074 F) : CoreArithmeticNs1074 G := fun D R y s p => ⟨(h D R y s p).1.imp fun _ u => ⟨u.1, u.2.mono (f _)⟩, fun α a b c =>
  let ⟨u, v, N, w, w'⟩ := (h D R y s p).2 α a b c
  ⟨⟨u.1, fun a z => (u.2 a z).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (f _))
    (pos_of_mul_pos_left (one_pos.trans_le ((u.2 a z).trans_eq (mul_comm _ _))) (Nat.cast_nonneg _)).le)⟩, v, N, w.trans (f _), w'⟩⟩
theorem CoreArithmeticNs3728.mono (h : CoreArithmeticNs3728 F) : CoreArithmeticNs3728 G := fun D R s => let ⟨m, E, π, ι, a, b⟩ := h D R s
  ⟨m, E, π, ι, fun j => ⟨matrix_linear_eq_lem_12628 (a j).1 (f _), (a j).2.1, core_arithmetic_le_of_matrix_lem_48 (a j).2.2.1 (f _), core_arithmetic_le_of_matrix_lem_48 (a j).2.2.2.1 (f _), (a j).2.2.2.2⟩, b⟩
theorem CoreArithmeticNs452.mono (h : CoreArithmeticNs452 F) : CoreArithmeticNs452 G := fun H D φ z M R a b c d e i j k m =>
  (h H D φ z M R a b c d e i j k m).imp fun _ u => ⟨core_arithmetic_le_lem_1238 u.1 (f _), u.2⟩
theorem CoreArithmeticNs1860.mono (h : CoreArithmeticNs1860 F) : CoreArithmeticNs1860 G := fun D R c a b => (h D R c a b).imp fun _ u => ⟨core_arithmetic_le_of_matrix_lem_48 u.1 (f _), core_arithmetic_le_of_matrix_lem_48 u.2.1 (f _), u.2.2⟩
omit f in
theorem core_arithmetic_eq_lem_12796 (g : PolynomialRingsNs712 F) (h : IsArtinGaloisExistsPred504 F) (j : ℕ) : IsArtinGaloisExistsPred504 F^[j + 1] := fun D R s =>
  have e : F^[j + 1] R = F (F^[j] R) := Function.iterate_succ_apply' _ _ _
  have l := polynomial_rings_le_lem_860 g (Nat.le_add_left 1 j) R
  ⟨e ▸ (h D _ (matrix_linear_eq_lem_12628 s (polynomial_rings_le_lem_860 g j.zero_le R))).1, fun U y N v a b c i k => ((h D R s).2.1 U y N v a b c i k).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (sq_nonneg _)), fun M a b => core_arithmetic_le_lem_6114 ((h D R s).2.2 M a b) l⟩
include l
theorem Val.mono {u : _ → κ → ℂ} (h : Val F D R u) : Val G D R' u := fun B b y c => (h B (l.trans b) y c).mono (f _)
theorem CoreArithmeticNs842.mono (h : CoreArithmeticNs842 F D R) : CoreArithmeticNs842 G D R' := ⟨matrix_linear_eq_lem_12628 h.sd l, fun B b Γ k n u x y z => (h.dim B (l.trans b) Γ k n u x y z).trans
  (Nat.mul_le_mul_right _ (f _)), fun B b Γ k k' u x y z => h.core_arithmetic_eq_lem_9302 B (l.trans b) Γ k k' u x y fun y c => z y (c.mono (f _)),
    fun B b M m => core_arithmetic_le_lem_6114 (h.gen B (l.trans b) M m) (f _)⟩
theorem CoreArithmeticNs886.mono (h : CoreArithmeticNs886 F D R) : CoreArithmeticNs886 G D R' := fun B b M m =>
  let ⟨Γ, a, k, r, u, c⟩ := h B (l.trans b) M m; ⟨Γ, a, k, r, u, c.mono f⟩
theorem ConvexMeasureNs74.mono {P Q : ∀ (_ _ : ℕ) {r : ℕ}, (IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ) → Prop} (h : ConvexMeasureNs74 F D P R) (q : ∀ M w r η, @P M w r η → Q M w η) :
    ConvexMeasureNs74 G D Q R' := fun B b M m x y z => let ⟨w, r, η, a, c, d, e⟩ := h B (l.trans b) M m x y z
  ⟨w, r, η, a, c.trans (f _), q _ _ _ _ d, e.mono f le_rfl⟩
end PureShimuraBounds.PolynomialRingsNs1402
