import Proofs.SchemesCurves.CMatrixLinearNs2678
import Proofs.MatrixLinear.KCoreArithmeticNs2252
import Proofs.MatrixLinear.PolynomialRingsNs274MatrixLinearLe
import Proofs.ArtinGalois.PArtinGaloisDet
import Proofs.LinearRecurrence.MatrixLinearNs2048LinearRecurrenceIff
import Proofs.CoreArithmetic.PCoreArithmeticEqPart7

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.C.J
open Matrix PureShimura PureShimura.MatrixLinearNs2048
structure MatrixLinearNs1568 (U : Type) (n N : ℕ) where
  IsCombinatoricsGraphLePred60 : Fin n → U → U → Prop
  z : Fin n → U
  β : Fin N → U
  val_fld_6250 : Fin n → Fin N → U
  h : ∀ l r, IsCombinatoricsGraphLePred60 l (β r) (val_fld_6250 l r)
abbrev CoreArithmeticNs112 (n : ℕ) := Bool ⊕ Fin n
abbrev tensorLiouvilleDef_74 (U : Type) (n : ℕ) := (Option (Fin n) × U × U) ⊕ (Fin n × Fin n)
section
variable {U A A' : Type} [Fintype U] [CommRing A] [CommRing A'] {n N : ℕ} (I : MatrixLinearNs1568 U n N)
def MatrixLinearNs2038 (w : CoreArithmeticNs112 n → Matrix U (Fin N) A) (κ : Option (Fin n) → Matrix U U A) (T : Matrix (Fin n) (Fin n) A)
    (Γ : Fin n → Matrix (Fin N) (Fin N) A) (e : Matrix (Fin N) (Fin N) A) : Prop :=
  (∀ i u u', I.IsCombinatoricsGraphLePred60 i u u' → (w (.inl false) * Γ i + w (.inr i)) u = w (.inl false) u') ∧
  w (.inl true) * e = κ none * w (.inl false) ∧
  (κ none * w (.inl false)).submatrix I.z id = T * (w (.inl false)).submatrix I.z id ∧
  ∀ i, (κ (some i) * w (.inl false) + κ none * (w (.inl false) * Γ i + w (.inr i))).submatrix I.β id =
    ∑ l, T l i • (κ none * w (.inl false)).submatrix (I.val_fld_6250 l) id
def PolynomialRingsNs1582 (w : CoreArithmeticNs112 n → Matrix U (Fin N) A) (k : tensorLiouvilleDef_74 U n → A) := MatrixLinearNs2038 I w (fun o => of fun u v => k (.inl (o, u, v))) (of fun b i => k (.inr (b, i)))
def core_arithmetic_eq_lem_6 (π : A →+* A) (d : Fin n → Derivation ℤ A A) : CoreArithmeticNs112 n → A → A
  | .inl false => id
  | .inl true => π
  | .inr i => d i
def card_le_lem_444 (d : Fin n → Derivation ℤ A A) (κ : U → U → A) (t : Fin n → A) : tensorLiouvilleDef_74 U n → A
  | .inl (none, u, v) => κ u v
  | .inl (some i, u, v) => d i (κ u v)
  | .inr (b, i) => d i (t b)
variable {I} {w : CoreArithmeticNs112 n → Matrix U (Fin N) A} {k : tensorLiouvilleDef_74 U n → A} {Γ : Fin n → CoreArithmeticNs1920 N A} {e : CoreArithmeticNs1920 N A} (φ : A →+* A')
theorem PolynomialRingsNs1582.map (h : PolynomialRingsNs1582 I w k Γ e) : PolynomialRingsNs1582 I (fun o => (w o).map φ) (φ ∘ k) (fun i => (Γ i).map φ) (e.map φ) := by
  obtain ⟨a, b, c, d⟩ := h
  refine ⟨fun i u u' n => funext fun k => ?_, Matrix.ext fun p k => ?_, Matrix.ext fun p k => ?_, fun i => Matrix.ext fun p k => ?_⟩
  on_goal 1 => have := congrArg φ (congrFun (a i u u' n) k)
  on_goal 2 => have := congrArg φ (congrFun₂ b p k)
  on_goal 3 => have := congrArg φ (congrFun₂ c p k)
  on_goal 4 => have := congrArg φ (congrFun₂ (d i) p k)
  all_goals simpa only [Matrix.mul_apply, Matrix.add_apply, Matrix.map_apply, submatrix_apply, id, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum,
    map_mul, map_add, of_apply, Function.comp_apply] using this
theorem PolynomialRingsNs1582.matrix_linear_prop_of_mvpoly_poly_lem (f : Function.Injective φ) (h : PolynomialRingsNs1582 I (fun o => (w o).map φ) (φ ∘ k) (fun i => (Γ i).map φ) (e.map φ)) :
    PolynomialRingsNs1582 I w k Γ e := by
  obtain ⟨a, b, c, d⟩ := h
  refine ⟨fun i u u' n => funext fun k => f ?_, Matrix.ext fun p k => f ?_, Matrix.ext fun p k => f ?_,
    fun i => Matrix.ext fun p k => f ?_⟩
  on_goal 1 => have := congrFun (a i u u' n) k
  on_goal 2 => have := congrFun₂ b p k
  on_goal 3 => have := congrFun₂ c p k
  on_goal 4 => have := congrFun₂ (d i) p k
  all_goals simpa only [Matrix.mul_apply, Matrix.add_apply, Matrix.map_apply, submatrix_apply, id, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum,
    map_mul, map_add, of_apply, Function.comp_apply] using this
theorem PolynomialRingsNs1582.artinGaloisDef_1432 (h : PolynomialRingsNs1582 I w k Γ e) (i : Fin n) : (w (.inl false)).submatrix I.β id * Γ i =
    (w (.inl false)).submatrix (I.val_fld_6250 i) id - (w (.inr i)).submatrix I.β id :=
  eq_sub_of_add_eq (funext fun r => h.1 i _ _ (I.h i r))
omit [Fintype U] in
theorem solve {B X : CoreArithmeticNs1920 N A} {Y : CoreArithmeticNs1920 N A'} (u : IsUnit B.det) (h : B.map φ * Y = X.map φ) : Y = (B⁻¹ * X).map φ := by
  rw [Matrix.map_mul, ← h, ← Matrix.mul_assoc, ← Matrix.map_mul, nonsing_inv_mul _ u, Matrix.map_one _ φ.map_zero φ.map_one,
    Matrix.one_mul]
theorem ideal_prime_eq_zero_lem (f : Function.Injective φ) (u : ∀ b, IsUnit ((w (.inl b)).submatrix I.β id).det)
    (h : ∃ Γ e, PolynomialRingsNs1582 I (fun o => (w o).map φ) (φ ∘ k) Γ e) : ∃ Γ e, PolynomialRingsNs1582 I w k Γ e := by
  obtain ⟨Γ, e, h⟩ := h
  have a := funext fun i => solve φ (u false) (Y := Γ i) (X := (w (.inl false)).submatrix (I.val_fld_6250 i) id - (w (.inr i)).submatrix I.β id)
    ((h.artinGaloisDef_1432 i).trans (Matrix.map_sub _ φ.map_sub _ _).symm)
  have b := solve φ (u true) (Y := e) (X := ((of fun u v => k (.inl (none, u, v))) * w (.inl false)).submatrix I.β id)
    ((congrArg (·.submatrix I.β id) h.2.1).trans (congrArg (submatrix · I.β id)
      (Matrix.map_mul (f := φ) (L := of fun u v => k (.inl (none, u, v))) (M := w (.inl false))).symm))
  rw [a, b] at h
  exact ⟨_, _, h.matrix_linear_prop_of_mvpoly_poly_lem φ f⟩

theorem matrixLinearDef_510 {α β γ : Type} [Fintype β] (d : Derivation ℤ A A) (M : Matrix α β A) (M' : Matrix β γ A) :
    (M * M').map d = M.map d * M' + M * M'.map d := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.map_apply, map_sum, Derivation.leibniz, smul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring
variable {π : A →+* A} {d : Fin n → Derivation ℤ A A} {κ : Matrix U U A} {t : Fin n → A} {j : Matrix U (Fin N) A}
theorem core_arithmetic_eq_of_matrix_lem_106 {m : ℕ} {ρ : Matrix U (Fin m) A} {V : Matrix (Fin N) (Fin m) A} {W : Matrix (Fin m) (Fin N) A} {g : CoreArithmeticNs1920 m A}
    (artinGaloisDef_1574 : j * V = ρ) (matrixDetDef_36 : V * W = 1) (a : ∀ i u u', I.IsCombinatoricsGraphLePred60 i u u' → ρ.map (d i) u = ρ u') (b : ρ.map π * g = κ * ρ)
    (c : ∀ b, (κ * ρ) (I.z b) = ∑ i, d i (t b) • ρ (I.z i))
    (e : ∀ i r, (κ * ρ).map (d i) (I.β r) = ∑ l, d i (t l) • (κ * ρ) (I.val_fld_6250 l r)) :
    ∃ Γ e, PolynomialRingsNs1582 I (fun o => j.map (core_arithmetic_eq_lem_6 π d o)) (card_le_lem_444 d κ t) Γ e := by
  have abelianHeightsDef_260 : ρ * W = j := by rw [← artinGaloisDef_1574, Matrix.mul_assoc, matrixDetDef_36, Matrix.mul_one]
  have complexAnalyticDef_38 : ∀ i, j * (V.map (d i) * W) + j.map (d i) = ρ.map (d i) * W := fun i => by
    rw [← artinGaloisDef_1574, matrixLinearDef_510, Matrix.add_mul, Matrix.mul_assoc, matrixDetDef_36, Matrix.mul_one, Matrix.mul_assoc, add_comm]
  have complexAnalyticDef_128 : κ * j = κ * ρ * W := by rw [Matrix.mul_assoc, abelianHeightsDef_260]
  refine ⟨fun i => V.map (d i) * W, V.map π * g * W, fun i u u' h => ?_, ?_, ?_, fun i => ?_⟩
  · exact (congrFun (complexAnalyticDef_38 i) u).trans ((congrArg (· ᵥ* W) (a i u u' h)).trans (congrFun abelianHeightsDef_260 u'))
  · change j.map π * _ = κ * j
    rw [complexAnalyticDef_128, ← b, ← artinGaloisDef_1574, Matrix.map_mul]
    simp only [Matrix.mul_assoc]
  · change (κ * j).submatrix I.z id = (of fun b i => d i (t b)) * j.submatrix I.z id
    rw [complexAnalyticDef_128, ← abelianHeightsDef_260]
    funext p
    refine (congrArg (· ᵥ* W) (c p)).trans (funext fun q => ?_)
    simp only [sum_vecMul, smul_vecMul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply (M := of fun b i => d i (t b))]
    rfl
  · change (κ.map (d i) * j + κ * (j * (V.map (d i) * W) + j.map (d i))).submatrix I.β id =
      ∑ l, d i (t l) • (κ * j).submatrix (I.val_fld_6250 l) id
    rw [complexAnalyticDef_38, complexAnalyticDef_128, ← abelianHeightsDef_260, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.add_mul, ← matrixLinearDef_510]
    funext p
    refine (congrArg (· ᵥ* W) (e i p)).trans (funext fun q => ?_)
    simp only [sum_vecMul, smul_vecMul, Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply]
    rfl
theorem flat (h : PolynomialRingsNs1582 I (fun o => j.map (core_arithmetic_eq_lem_6 π d o)) (card_le_lem_444 d κ t) Γ e) {Z : CoreArithmeticNs1920 N A} (z : Z * j.submatrix I.β id = 1)
    (ch : ∀ i a, d i (π a) = ∑ l, d i (t l) * π (d l a)) (i : Fin n) :
    e.map (d i) + e * Γ i = (∑ l, d i (t l) • (Γ l).map π) * e := by
  have b : ∀ f : Fin N → U, (j.submatrix f id).map π * e = (κ * j).submatrix f id := fun f => congrArg (·.submatrix f id) h.2.1
  have g : ∀ l, j.submatrix I.β id * Γ l = j.submatrix (I.val_fld_6250 l) id - (j.submatrix I.β id).map (d l) := h.artinGaloisDef_1432
  have c : ((κ * j).submatrix I.β id).map (d i) + (κ * j).submatrix I.β id * Γ i = ∑ l, d i (t l) • (κ * j).submatrix (I.val_fld_6250 l) id := by
    refine Eq.trans ?_ (h.2.2.2 i)
    change ((κ * j).map (d i) + κ * j * Γ i).submatrix I.β id = (κ.map (d i) * j + κ * (j * Γ i + j.map (d i))).submatrix I.β id
    rw [matrixLinearDef_510, Matrix.mul_add, Matrix.mul_assoc, add_assoc, add_comm (κ * j.map _)]
  have f : ((j.submatrix I.β id).map π).map (d i) = ∑ l, d i (t l) • ((j.submatrix I.β id).map (d l)).map π :=
    Matrix.ext fun p q => by rw [Matrix.sum_apply]; exact ch i _
  have z' : Z.map π * (j.submatrix I.β id).map π = 1 := by rw [← Matrix.map_mul, z, Matrix.map_one _ π.map_zero π.map_one]
  simp only [← b] at c
  generalize j.submatrix I.β id = B at *
  refine (IsUnit.of_mul_eq_one_right _ z').mul_left_cancel ?_
  rw [matrixLinearDef_510, f, add_assoc, ← eq_sub_iff_add_eq', mul_assoc, ← mul_add] at c
  rw [c]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← mul_assoc, ← Matrix.map_mul, g,
    Matrix.map_sub _ π.map_sub, sub_mul, smul_sub, Finset.sum_sub_distrib]

section
variable {P : MatrixLinearNs1610 A N n} (ok : P.ConvexMeasureSitesNs2)
include ok
theorem norm_abs_exists_lem_4 (i : Fin n) (r : IsPolynomialRingsEqPred490 N A) : (of fun j => (P.d i ∘ r + r ᵥ* P.Γ i) ᵥ* P.c j) =
    (of fun j => r ᵥ* P.c j).map (P.d i) + (of fun j => r ᵥ* P.c j) * P.Γ i + (P.Γ i)ᵀ * of fun j => r ᵥ* P.c j := by
  funext j
  have a : (of fun j => r ᵥ* P.c j).map (P.d i) j = (P.d i ∘ r) ᵥ* P.c j + r ᵥ* (P.c j).map (P.d i) :=
    congrFun (matrixLinearDef_510 (P.d i) (of fun _ : Unit => r) (P.c j)) ()
  have b : ((P.Γ i)ᵀ * of fun j => r ᵥ* P.c j) j = r ᵥ* cont_eq_lem_14 P.c ((P.Γ i)ᵀ j) := by
    rw [cont_eq_lem_14, vecMul_sum]
    funext k
    simp only [vecMul_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, of_apply]
  change (P.d i ∘ r + r ᵥ* P.Γ i) ᵥ* P.c j = (of fun j => r ᵥ* P.c j).map (P.d i) j + (r ᵥ* P.c j) ᵥ* P.Γ i +
    ((P.Γ i)ᵀ * of fun j => r ᵥ* P.c j) j
  rw [a, b, add_vecMul, vecMul_vecMul, vecMul_vecMul, sub_eq_iff_eq_add.1 (ok.deriv_sum_eq_of_coeff_lem i j), vecMul_add, vecMul_add]
  abel
theorem convexMeasureDef_36 [NoZeroDivisors A] [CharZero A] : ∃ X : Matrix (Fin N) (Fin n) A, P.l * X = 1 := by
  have a : cont_eq_lem_14 P.c P.h *ᵥ P.h = 0 := funext fun k => by
    refine add_self_eq_zero.1 ?_
    simp only [cont_eq_lem_14, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    nth_rewrite 1 [Finset.sum_comm]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [ok.lie.1 i j k]; ring
  have b : P.l *ᵥ P.h = 0 := neg_eq_zero.1 (by rw [← neg_mulVec, ← ok.matrixLinearDef_1292.2, ← mulVec_mulVec, a, mulVec_zero])
  refine ⟨(of fun i => P.d i ∘ P.h - P.Γ i *ᵥ P.h)ᵀ, Matrix.ext fun p i => ?_⟩
  have c : P.d i (P.l p ⬝ᵥ P.h) = (P.d i ∘ P.l p) ⬝ᵥ P.h + P.l p ⬝ᵥ (P.d i ∘ P.h) :=
    congrFun₂ (matrixLinearDef_510 (P.d i) P.l (of fun k (_ : Unit) => P.h k)) p ()
  have e : (P.d i ∘ P.l p + P.l p ᵥ* P.Γ i) ⬝ᵥ P.h = _ := ok.sumDef_80 i p
  rw [show P.l p ⬝ᵥ P.h = 0 from congrFun b p, map_zero] at c
  rw [add_dotProduct, ← dotProduct_mulVec] at e
  change P.l p ⬝ᵥ (P.d i ∘ P.h - P.Γ i *ᵥ P.h) = _
  rw [dotProduct_sub, Matrix.one_apply]
  simp only [eq_comm (a := p)]
  split_ifs at e ⊢ <;> linear_combination -c - e
end
end

open K (CoreArithmeticNs1070 LinearRecurrenceNs138 CoreArithmeticNs226 PolynomialRingsNs782 CoreArithmeticNs2824 CoreArithmeticNs2252 IsCoeffExistsPred14 coreArithmeticDef_2880 coreArithmeticDef_1832 Sc polynomial_rings_mem_lem_620 absDef)
open ArtinGaloisNs1350 (CombinatoricsGraphNs618 ArtinGaloisNs300 Is AlgebraicNumbers)
open M (polynomial_rings_eq_lem_4492 MatrixLinearNs14 GeneralPosition IsMultiplicativeSpectrumPoint PolynomialRingsNs90)
structure PolynomialRingsNs2228 (F : ℕ → ℕ) : Prop where
  g : PolynomialRingsNs712 F
  matrixMatrixDef_114 : K.IsPolynomialRingsEqPred1502
  wi : K.IsPolynomialRingsEqPred660
  abelianHeightsDef_526 : K.IsPolynomialRingsEqPred330
  r1 : M.IsMatrixLinearEqPred1538 F
  matrix_linear_exists_lem_470 : IsMvpolyPolyTotDegExistsPred8 F
  IsMatrixLinearExistsPred212 : IsCardExistsPred112 F
section
variable {F : ℕ → ℕ} {R R' : ℕ} {α β γ σ : Type} [MatrixLinearNs44 ℂ α] [MatrixLinearNs44 ℂ β] [MatrixLinearNs44 ℂ γ] [Fintype σ] {a : α} {x : β}
theorem matrix_linear_eq_lem_7370 (h : ArtinGaloisNs2632 ℂ R a x) (l : R ≤ R') : ArtinGaloisNs2632 ℂ R' a x := fun j => (h j).imp fun _ k => ⟨PolynomialRingsNs274.polynomial_rings_eq_lem_1320 k.1 l, k.2⟩
theorem polynomial_rings_eq_lem_1738 {y : σ → β} : ArtinGaloisNs2632 ℂ R a y ↔ ∀ i, ArtinGaloisNs2632 ℂ R a (y i) := ⟨fun h i j => h (i, j), fun h j => h j.1 j.2⟩
theorem polynomial_rings_eq_lem_4326 {y : γ} (h : ArtinGaloisNs2632 ℂ R a x) (h' : ArtinGaloisNs2632 ℂ R a y) : ArtinGaloisNs2632 ℂ R a (x, y) := Sum.rec h h'
theorem polynomial_rings_eq_lem_1274 {c : γ} (h : ArtinGaloisNs2632 ℂ R x c) : ArtinGaloisNs2632 ℂ R (a, x) c := fun j => by
  obtain ⟨P, p, e, t, n⟩ := h j
  have v : ∀ t : ℂ, ev (K := ℂ) ((a, x), t) (MvPolynomial.rename (Sum.map Sum.inr id) P) = ev (x, t) P := fun t =>
    (MvPolynomial.eval_rename _ _ _).trans (congrArg (MvPolynomial.eval · P) (funext (Sum.rec (fun _ => rfl) fun _ => rfl)))
  exact ⟨_, PolynomialRingsNs274.artin_galois_prop_of_mvpoly_poly_lem_46 (Sum.inr_injective.sumMap Function.injective_id) p, (v _).trans e, t, (v t).trans_ne n⟩
variable (H : PolynomialRingsNs2228 F) (b : ContainsSpecialLinear R) {f : β → γ} (i : ℕ) (hf : CoreArithmeticNs2252 artinGaloisDef_1422 (coreArithmeticDef_2880 ((coreArithmeticDef_1832 H.g b).abs_lt_lem_418 i)) f 30)
theorem polynomial_rings_le_lem_80 (j : ℕ) (l : j ≤ 36 := by omega) : A j ((coreArithmeticDef_1832 H.g b).convex_measure_le_lem_54 i) ≤ (coreArithmeticDef_1832 H.g b).convex_measure_le_lem_54 (i + 4) :=
  (K.core_arithmetic_le_lem_2526 H.g (n := 4) l _).trans_eq ((Function.iterate_add_apply F 4 i R).symm.trans (congrArg (F^[·] R) (add_comm 4 i)))
include hf
theorem polynomial_rings_le_lem_432 (x : β) : ArtinGaloisNs2632 ℂ (A 32 ((coreArithmeticDef_1832 H.g b).convex_measure_le_lem_54 i)) x (f x) :=
  ((H.wi β γ _ ((coreArithmeticDef_2880 ((coreArithmeticDef_1832 H.g b).abs_lt_lem_418 i)).abs_lt_lem_418 30) (CoreArithmeticNs1070.core_arithmetic_mem_lem_6 hf.g.c).le (CoreArithmeticNs1070.r hf.g.c).le _ hf.g.h () x _ rfl).2
    (Set.countable_singleton (f x))).1
theorem core_arithmetic_eq_lem_154 (c : diff_deriv_eq_lem ℂ α ≤ R) (h : ArtinGaloisNs2632 ℂ ((coreArithmeticDef_1832 H.g b).convex_measure_le_lem_54 i) a x) : ArtinGaloisNs2632 ℂ ((coreArithmeticDef_1832 H.g b).convex_measure_le_lem_54 (i + 5)) a (f x) := fun j =>
  matrix_linear_eq_lem_7370 (H.r1 α β _ ((coreArithmeticDef_1832 H.g b).abs_lt_lem_418 (i + 4)) (c.trans ((coreArithmeticDef_1832 H.g b).up (i := 0))) ((CoreArithmeticNs1070.core_arithmetic_mem_lem_6 hf.g.c).le.trans (polynomial_rings_le_lem_80 H b i 30)) a x _
    (matrix_linear_eq_lem_7370 h (coreArithmeticDef_1832 H.g b).up) (polynomial_rings_eq_lem_1274 fun _ => matrix_linear_eq_lem_7370 (polynomial_rings_le_lem_432 H b i hf x) (polynomial_rings_le_lem_80 H b i 32) j)) ((coreArithmeticDef_1832 H.g b).computable_eq_lem_30 _).ge ()
theorem poly_le_lem_50 (h : IsArtinGaloisEqPred1018 ℂ ((coreArithmeticDef_1832 H.g b).convex_measure_le_lem_54 i) x) : IsArtinGaloisEqPred1018 ℂ ((coreArithmeticDef_1832 H.g b).convex_measure_le_lem_54 (i + 4)) (f x) := fun j =>
  PolynomialRingsNs274.polynomial_rings_le_lem_1476 (H.abelianHeightsDef_526.1 β γ _ ((coreArithmeticDef_2880 ((coreArithmeticDef_1832 H.g b).abs_lt_lem_418 i)).abs_lt_lem_418 32) ((CoreArithmeticNs1070.core_arithmetic_mem_lem_6 hf.g.c).le.trans (PolynomialRingsNs274.mono_eq_lem_126 (by omega) _))
    ((CoreArithmeticNs1070.r hf.g.c).le.trans (PolynomialRingsNs274.mono_eq_lem_126 (by omega) _)) x _ (fun j => PolynomialRingsNs274.polynomial_rings_le_lem_1476 (h j) (PolynomialRingsNs274.matrix_linear_le_lem_576 32 _)) (polynomial_rings_le_lem_432 H b i hf x) j)
    (polynomial_rings_le_lem_80 H b i 33)
end

section
variable {T : CombinatoricsGraphNs618} {m : T.MatrixLinearNs1644} {n R R' : ℕ} (a : MatrixLinearNs1998 m n) {x ξ : T.X} {B : Subgroup T.G} {ι : Type}
theorem polynomial_rings_le_lem_500 (h : MatrixLinearNs14 m R) (l : R ≤ R') : MatrixLinearNs14 m R' :=
  ⟨h.1.trans l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l, h.2.2.2.2.1.trans l, K.P.matrix_linear_eq_lem_5486 h.2.2.2.2.2 l⟩
theorem polynomial_rings_eq_lem_6688 {f : T.R} (h : IsMultiplicativeSpectrumPoint m R f) : ∃ p : (m.κ → ℂ) → ℂ, MatrixLinearNs2040 ℂ R p ∧ ∀ x, T.ev x f = p (polynomial_rings_eq_lem_4492 m x) := by
  obtain ⟨P, p, rfl⟩ := h
  refine ⟨fun y => MvPolynomial.aeval y P, fun _ => ⟨MvPolynomial.rename (·, ()) (MvPolynomial.map (algebraMap AlgebraicNumbers ℂ) P),
    PolynomialRingsNs274.artin_galois_prop_of_mvpoly_poly_lem_46 (Prod.mk_left_injective ()) ⟨le_trans (Finset.sup_mono (MvPolynomial.support_map_subset _ _)) p.1, fun μ => ?_⟩,
    fun y => ((MvPolynomial.eval_rename (·, ()) (fun j => y j.1) _).trans (MvPolynomial.eval_map (algebraMap AlgebraicNumbers ℂ) y P)).symm⟩, fun x => mvpoly_poly_eq_lem_850 m x P⟩
  rw [MvPolynomial.coeff_map]
  exact K.P.coeff_ne_zero_lem_18 _ (p.2 μ)
theorem polynomial_rings_eq_lem_3696 : T.PolynomialRingsNs64 (T.k * (T.n + 1) + 2) (m.z (a.I 0) * m.J a.I) := by
  rw [mul_comm (m.z _)]
  exact linear_recurrence_eq_lem_494 (j := 1) (SchemesCurvesNs.P.core_arithmetic_eq_lem_18068 a.I) (m.matrix_linear_mem_lem_1776 _)
theorem polynomial_rings_eq_lem_3570 (h : GeneralPosition ξ) (hx : a.ArtinGaloisNs846 x) (g : T.G) : a.ArtinGaloisNs846 (g • ξ) := fun e => hx (by
  rw [← inv_inv g, ← linear_recurrence_eq_lem_196, map_eq_zero_iff _ h, map_eq_zero_iff _ (T.ρ _).injective] at e
  rw [e, map_zero])
theorem convex_measure_prop_lem_432 (q : AlgebraicNumbers) : Val B x (linearRecurrenceDef_76 T q) q := ⟨0, _, fun g _ => (T.ρ g).commutes q, 1, linear_recurrence_mem_lem_82, linear_recurrence_eq_lem_908 q, linear_recurrence_eq_lem_462,
  by simp, by rw [map_one, mul_one, linear_recurrence_exists_lem_36], by rw [map_one, mul_one]; exact ((T.ev x).commutes q).symm⟩
theorem sum_mem_lem_4 (s : Finset ι) {f : ι → T.F} {v : ι → ℂ} (h : ∀ i, Val B x (f i) (v i)) : Val B x (∑ i ∈ s, f i) (∑ i ∈ s, v i) :=
  Finset.sum_hom_rel (r := Val B x) linear_recurrence_eq_lem_136 fun i _ _ => linear_recurrence_eq_lem_28 (h i)
theorem sum_eq_lem_1872 [Fintype ι] {g : T.G} {π : T.F →+* T.F} (p : PolynomialRingsNs1260 g π) (o : CoreArithmeticNs112 n) (c : ι → AlgebraicNumbers) (f : ι → T.F) :
    core_arithmetic_eq_lem_6 π a.d o (∑ i, linearRecurrenceDef_76 T (c i) * f i) = ∑ i, linearRecurrenceDef_76 T (c i) * core_arithmetic_eq_lem_6 π a.d o (f i) := by
  have e : ∀ q, π (linearRecurrenceDef_76 T q) = linearRecurrenceDef_76 T q := fun q => T.φ.injective (by
    rw [p, linear_recurrence_exists_lem_36, P.matrix_linear_eq_lem_8470]; exact congrArg _ ((T.ρ _).commutes q))
  rcases o with (_ | _) | i
  exacts [rfl, by simp only [core_arithmetic_eq_lem_6, map_sum, map_mul, e], by
    simp only [core_arithmetic_eq_lem_6, map_sum, Derivation.leibniz, linear_recurrence_eq_zero_lem_6, mul_zero, add_zero, smul_eq_mul]]
abbrev CombinatoricsGraphNs4 (κ : Type) [Fintype κ] (R d : ℕ) := {p : Fin (R + 1) × (κ → Fin (R * d + 1)) // ∑ i, (p.2 i).1 = d * p.1.1}
def matrix_linear_eq_lem_120 {κ : Type} [Fintype κ] (R d : ℕ) (i : κ) (p : (κ → ℂ) → ℂ) (y : κ → ℂ) (μ : CombinatoricsGraphNs4 κ R d) : ℂ :=
  (∏ j, y j ^ (μ.1.2 j).1) / (y i * p y) ^ μ.1.1.1
open Classical in
theorem sum_eq_lem_2484 (hx : a.ArtinGaloisNs846 x) (R : ℕ) {p : (m.κ → ℂ) → ℂ} (hp : ∀ x, T.ev x (m.J a.I) = p (polynomial_rings_eq_lem_4492 m x)) :
    ∃ φ : CombinatoricsGraphNs4 m.κ R (T.k * (T.n + 1) + 2) → T.F, (∀ x, a.ArtinGaloisNs846 x → ∀ μ, Val m.Γ x (φ μ) (matrix_linear_eq_lem_120 R _ (a.I 0) p (polynomial_rings_eq_lem_4492 m x) μ)) ∧
      ∀ f, ArtinGaloisNs2824 R m a (fun _ => True) f → ∃ c : _ → AlgebraicNumbers, f = ∑ μ, linearRecurrenceDef_76 T (c μ) * φ μ := by
  have dg : ∀ μ : CombinatoricsGraphNs4 m.κ R (T.k * (T.n + 1) + 2), T.PolynomialRingsNs64 ((T.k * (T.n + 1) + 2) * μ.1.1.1) (∏ j, m.z j ^ (μ.1.2 j).1) := fun μ s x => by
    simp only [← μ.2, map_prod, map_pow, linear_recurrence_iff_lem_20.1 (m.matrix_linear_mem_lem_1776 _) s x, mul_pow, pow_one, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
  choose φ hφ using fun μ => (T.matrix_linear_iff_lem_150 _).2 ⟨_, _, _, dg μ, abs_eq_lem_346 (polynomial_rings_eq_lem_3696 a) μ.1.1.1, rfl⟩
  have polynomial_rings_lt_lem_158 : ∀ e, T.ι ((m.z (a.I 0) * m.J a.I) ^ e) ≠ 0 := fun e => by rw [map_pow]; exact pow_ne_zero _ (linear_recurrence_ne_zero_lem_40 hx)
  refine ⟨φ, fun x h μ => ?_, ?_⟩
  · have e : T.ev x ((m.z (a.I 0) * m.J a.I) ^ μ.1.1.1) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ h
    refine ⟨_, _, Finset.prod_induction _ (· ∈ T.polynomial_rings_exists_lem m.Γ) (fun _ _ => linear_recurrence_mem_lem_32) linear_recurrence_mem_lem_82 fun j _ => linear_recurrence_mem_lem (P.core_arithmetic_mem_lem_118 j) _, _,
      linear_recurrence_mem_lem (linear_recurrence_mem_lem_32 (P.core_arithmetic_mem_lem_118 _) (m.matrixLinearDef_602 _)) _, dg μ, abs_eq_lem_346 (polynomial_rings_eq_lem_3696 a) _, e, by rw [hφ, div_mul_cancel₀ _ (polynomial_rings_lt_lem_158 _)],
      (eq_div_iff e).1 ?_⟩
    simp only [matrix_linear_eq_lem_120, map_prod, map_pow, map_mul, hp, polynomial_rings_eq_lem_4492]
  rintro f ⟨e, le, Φ, fx, -, d, q⟩
  obtain ⟨Q, hQ, rfl⟩ : ∃ Q : MvPolynomial m.κ AlgebraicNumbers, Q.IsHomogeneous (e * (T.k * (T.n + 1) + 2)) ∧ MvPolynomial.aeval m.z Q = Φ := by
    obtain ⟨Q, rfl⟩ : ∃ Q, MvPolynomial.aeval m.z Q = Φ := (Algebra.adjoin_range_eq_range_aeval AlgebraicNumbers m.z).le ((m.full _).1 fx)
    have := linear_recurrence_eq_zero_of_sum_lem_4 d (fun i => mvpoly_poly_prop_lem_10 m (Q.homogeneousComponent_isHomogeneous i))
      ((congrArg _ Q.sum_homogeneousComponent.symm).trans (map_sum _ _ _))
    by_cases h : e * (T.k * (T.n + 1) + 2) ∈ Finset.range (Q.totalDegree + 1)
    exacts [⟨_, Q.homogeneousComponent_isHomogeneous _, (this.1 _ h).trans (if_pos rfl)⟩,
      ⟨0, MvPolynomial.isHomogeneous_zero _ _ _, (map_zero _).trans (this.2 h).symm⟩]
  have : Nonempty (CombinatoricsGraphNs4 m.κ R (T.k * (T.n + 1) + 2)) := ⟨⟨0, by simp⟩⟩
  choose! μ h1 h2 using fun ν (h : ν ∈ Q.support) => show ∃ μ : CombinatoricsGraphNs4 m.κ R (T.k * (T.n + 1) + 2), μ.1.1.1 = e ∧ ∀ j, (μ.1.2 j).1 = ν j from
    have s : ∑ j, ν j = e * (T.k * (T.n + 1) + 2) := by
      rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
      exact hQ (MvPolynomial.mem_support_iff.1 h)
    ⟨⟨(⟨e, Nat.lt_succ_of_le le⟩, fun j => ⟨ν j, Nat.lt_succ_of_le (((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)).trans_eq s).trans (Nat.mul_le_mul_right _ le))⟩), s.trans (mul_comm _ _)⟩, rfl, fun _ => rfl⟩
  refine ⟨fun μ' => ∑ ν ∈ Q.support with μ ν = μ', Q.coeff ν, Eq.trans (T.φ.injective ?_)
    ((Finset.sum_fiberwise Q.support μ fun ν => linearRecurrenceDef_76 T (Q.coeff ν) * φ (μ ν)).symm.trans (Finset.sum_congr rfl fun μ' _ => ?_))⟩
  · rw [← map_pow, ← eq_div_iff (polynomial_rings_lt_lem_158 e)] at q
    rw [q, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', map_sum, map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun ν h => ?_
    rw [map_mul, map_mul, linear_recurrence_exists_lem_36, hφ, h1 ν h, mul_div_assoc, Finset.prod_congr rfl fun j _ => congrArg (m.z j ^ ·) (h2 ν h j)]
  · rw [map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun ν h => by rw [(Finset.mem_filter.1 h).2]
end

section
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
variable (s : Sc) [K.ArtinGaloisNs1484 artinGaloisDef_1422 s] {κ U V M : Type} [Fintype κ] [Fintype U] [Fintype V] [Fintype M] {n N R d : ℕ}
  [CoreArithmeticNs1070 s (Fintype.card κ) 0] [CoreArithmeticNs1070 s (Fintype.card U) 0] [CoreArithmeticNs1070 s (Fintype.card V) 0] [CoreArithmeticNs1070 s (Fintype.card M) 0] [CoreArithmeticNs1070 s n 0] [CoreArithmeticNs1070 s N 0]
theorem polynomial_rings_prop_lem_1734 {α β : Type} [MatrixLinearNs44 ℂ α] [MatrixLinearNs44 ℂ β] {f : α → β} {j : ℕ} [h : IsCoeffExistsPred14 artinGaloisDef_1422 s (fun p : α × Unit => f p.1) j] (l : j ≤ 26 := by decide) :
    CoreArithmeticNs2252 artinGaloisDef_1422 s f 30 :=
  have := CoreArithmeticNs1070.r h.p.g.c
  have := CoreArithmeticNs1070.core_arithmetic_mem_lem_6 (CoreArithmeticNs1070.core_arithmetic_mem_lem_6 h.p.g.c).le
  have i : CoreArithmeticNs226 ℂ s (fun p : α × β => p) (max j j + 1) := .id'
  have q : PolynomialRingsNs782 ℂ s (fun p : α × β => ((p.1, ()), p.2)) (max j j + 1) :=
    ⟨i.c, Sum.rec (Sum.rec (fun y => i.h (.inl y)) (·.elim)) fun y => i.h (.inr y)⟩
  ⟨(h.p.g.comp _ _ _ (h' := q)).up⟩
open Classical in
theorem matrix_det_eq_lem_308 [CoreArithmeticNs1070 s R 0] [CoreArithmeticNs1070 s d 0] (i : κ) {p : (κ → ℂ) → ℂ} (h : MatrixLinearNs2040 ℂ R p) : CoreArithmeticNs2252 artinGaloisDef_1422 s (matrix_linear_eq_lem_120 R d i p) 30 := by
  have := (CoreArithmeticNs226.convexMeasureDef_16 (s := s) h).comp
  unfold matrix_linear_eq_lem_120
  exact polynomial_rings_prop_lem_1734 s
theorem matrix_eq_lem_182 (c : U → V → M → ℂ) [LinearRecurrenceNs138 ℂ s c 0] : CoreArithmeticNs2252 artinGaloisDef_1422 s (fun v : M → ℂ => of fun u k => c u k ⬝ᵥ v) 30 := polynomial_rings_prop_lem_1734 s
theorem polynomial_rings_eq_of_matrix_lem_94 {C : Matrix U V ℂ → Prop} {Q : (CoreArithmeticNs112 n → Matrix U V ℂ) × (κ → ℂ) → Prop} {S : ((CoreArithmeticNs112 n × M) ⊕ κ → ℂ) → Prop}
    (c : IsArtinGaloisEqPred1512 (s.convex_measure_le_lem_54 0) C) (q : IsArtinGaloisEqPred1512 (s.convex_measure_le_lem_54 0) Q) (h : IsArtinGaloisEqPred1512 (s.convex_measure_le_lem_54 0) S) : CoreArithmeticNs2824 artinGaloisDef_1422 s (fun _ (p : (M → ℂ) × (U → V → M → ℂ)) =>
      C (of fun u k => p.2 u k ⬝ᵥ p.1) ∧ ∀ v, S v → Q (fun o => of fun u k => p.2 u k ⬝ᵥ fun μ => v (.inl (o, μ)), v ∘ .inr)) 30 := by
  have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := s) c).comp
  have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := s) q).comp
  have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := s) h).comp
  exact CoreArithmeticNs2824.up inferInstance (by decide)
variable (I : MatrixLinearNs1568 U n N)
def CoreArithmeticNs966 (v : Matrix U (Fin N) ℂ) : Prop := ¬(v.submatrix I.β id).det = 0 ∧ ∃ X : Matrix (Fin N) (Fin n) ℂ, v.submatrix I.z id * X = 1
def Qq (p : (CoreArithmeticNs112 n → Matrix U (Fin N) ℂ) × (tensorLiouvilleDef_74 U n → ℂ)) : Prop :=
  (∀ b, ¬((p.1 (.inl b)).submatrix I.β id).det = 0) → ∃ Γ e, PolynomialRingsNs1582 I p.1 p.2 Γ e
theorem polynomial_rings_eq_lem_2930 : IsArtinGaloisEqPred1512 (s.convex_measure_le_lem_54 30) (CoreArithmeticNs966 I) := by
  unfold CoreArithmeticNs966
  exact K.matrix_linear_prop_lem_1002 s 30
theorem matrix_exists_lem_56 : IsArtinGaloisEqPred1512 (s.convex_measure_le_lem_54 36) (Qq I) := by
  have : CoreArithmeticNs2824 artinGaloisDef_1422 s (fun _ (p : (CoreArithmeticNs112 n → Matrix U (Fin N) ℂ) × (Option (Fin n) → Matrix U U ℂ) × Matrix (Fin n) (Fin n) ℂ) =>
      ∃ Γ e, MatrixLinearNs2038 I p.1 p.2.1 p.2.2 Γ e) 30 := by
    unfold MatrixLinearNs2038
    exact CoreArithmeticNs2824.up inferInstance (by decide)
  have : CoreArithmeticNs2824 artinGaloisDef_1422 s (fun _ (p : (CoreArithmeticNs112 n → Matrix U (Fin N) ℂ) × (tensorLiouvilleDef_74 U n → ℂ)) => ∃ Γ e, PolynomialRingsNs1582 I p.1 p.2 Γ e) 32 :=
    (this.comp _ (fun p : (CoreArithmeticNs112 n → Matrix U (Fin N) ℂ) × (tensorLiouvilleDef_74 U n → ℂ) =>
      (p.1, fun o => of fun u v => p.2 (.inl (o, u, v)), of fun b i => p.2 (.inr (b, i)))) _).up (by decide)
  unfold Qq
  exact polynomial_rings_mem_lem_620 s 36
theorem matrix_sum_eq_lem_64 : CoreArithmeticNs2252 artinGaloisDef_1422 s (fun v : Matrix U (Fin N) ℂ => v * (v.submatrix I.β id)⁻¹) 30 := polynomial_rings_prop_lem_1734 s
theorem matrix_sum_eq_lem_76 (p q : Fin n → U) : CoreArithmeticNs2252 artinGaloisDef_1422 s (fun v : Matrix U (Fin N) ℂ =>
    of fun j k => ∑ i, (v (p i) k * v (q i) j - v (p i) j * v (q i) k)) 30 := polynomial_rings_prop_lem_1734 s
theorem polynomial_rings_eq_lem_4360 : CoreArithmeticNs2252 artinGaloisDef_1422 s (fun p : CoreArithmeticNs1920 N ℂ × CoreArithmeticNs1920 N ℂ × CoreArithmeticNs1920 N ℂ => p.1 + p.2.1 * p.2.2 + p.2.2ᵀ * p.2.1) 30 := polynomial_rings_prop_lem_1734 s
theorem matrix_eq_lem_102 : CoreArithmeticNs2252 artinGaloisDef_1422 s (fun c : Fin N → CoreArithmeticNs1920 N ℂ => (of fun i j => (c i * c j).trace)⁻¹) 30 := polynomial_rings_prop_lem_1734 s
theorem matrix_eq_lem_1660 (u v : U) (i : κ) [CoreArithmeticNs1070 s R 0] [CoreArithmeticNs1070 s d 0] {q : (κ → ℂ) → ℂ} (h : MatrixLinearNs2040 ℂ R q) :
    CoreArithmeticNs2252 artinGaloisDef_1422 s (fun p : (Matrix U U ℂ × Matrix U (Fin N) ℂ × CoreArithmeticNs1920 N ℂ) × (κ → ℂ) =>
      (p.1.1 * p.1.2.1 * p.1.2.2 * (p.1.1 * p.1.2.1)ᵀ) u v * (p.2 i * q p.2) ^ d) 30 := by
  have := (CoreArithmeticNs226.convexMeasureDef_16 (s := s) h).comp
  exact polynomial_rings_prop_lem_1734 s
theorem card_le_lem_80 (p : Fin n → κ) (i : κ) : CoreArithmeticNs2252 artinGaloisDef_1422 s (fun y : κ → ℂ => fun b => y (p b) / y i) 30 := polynomial_rings_prop_lem_1734 s
end

section
variable {F : ℕ → ℕ} (H : PolynomialRingsNs2228 F) {T : CombinatoricsGraphNs618} {m : T.MatrixLinearNs1644} {n N R : ℕ} (a : MatrixLinearNs1998 m n) {x ξ : T.X} {ε : T.F →+* ℂ} {g : T.G} {π : T.F →+* T.F}
  {U V κ : Type} [Fintype U] [Fintype V] [Fintype κ]
theorem card_le_lem_720 (h : Fintype.card κ ≤ R) : diff_deriv_eq_lem ℂ (κ → ℂ) ≤ R := ((Fintype.card_prod κ Unit).trans (mul_one _)).trans_le h
theorem polynomial_rings_ne_zero_lem_12 (b : ContainsSpecialLinear R) {k : ℕ} (h : k ≤ R) (i : ℕ) : CoreArithmeticNs1070 (coreArithmeticDef_2880 ((coreArithmeticDef_1832 H.g b).abs_lt_lem_418 i)) k 0 := ⟨h.trans ((coreArithmeticDef_1832 H.g b).up (Nat.zero_le i))⟩
theorem polynomial_rings_le_lem_8 (b : ContainsSpecialLinear R) (k i : ℕ) {j : ℕ} [CoreArithmeticNs1070 (coreArithmeticDef_2880 ((coreArithmeticDef_1832 H.g b).abs_lt_lem_418 0)) k j] (l : j ≤ 9 := by decide) :
    CoreArithmeticNs1070 (coreArithmeticDef_2880 ((coreArithmeticDef_1832 H.g b).abs_lt_lem_418 (i + 1))) k 0 := ⟨((absDef (coreArithmeticDef_2880 ((coreArithmeticDef_1832 H.g b).abs_lt_lem_418 0)) k 9 l).trans (H.g.le R)).trans ((coreArithmeticDef_1832 H.g b).up (Nat.le_add_left 1 i))⟩
theorem polynomial_rings_eq_lem_1228 {B : Subgroup T.G} (c : κ → AlgebraicNumbers) {f : κ → T.F} {v : κ → ℂ} (h : ∀ i, Val B x (f i) (v i)) :
    Val B x (∑ i, linearRecurrenceDef_76 T (c i) * f i) ((fun i => (c i : ℂ)) ⬝ᵥ v) := sum_mem_lem_4 _ fun i => linear_recurrence_eq_lem_120 (convex_measure_prop_lem_432 _) (h i)
include H in
open Classical in
theorem spec (h0 : MatrixLinearNs14 m R) (gp : CoreArithmeticNs4008 ξ ε) (hx : a.ArtinGaloisNs846 x) (pb : PolynomialRingsNs1260 g π) (coreArithmeticDef_584 : ∀ x a c, Val ⊥ x (π a) c ↔ Val ⊥ (g • x) a c)
    {p : (m.κ → ℂ) → ℂ} (hp : MatrixLinearNs2040 ℂ R p) (h_step_hyp_44194 : ∀ x, T.ev x (m.J a.I) = p (polynomial_rings_eq_lem_4492 m x)) (matrixLinearDef_1608 : IsArtinGaloisEqPred1018 ℂ R (polynomial_rings_eq_lem_4492 m x))
    (r1 : ArtinGaloisNs2632 ℂ R (polynomial_rings_eq_lem_4492 m ξ) (polynomial_rings_eq_lem_4492 m ξ)) (polynomial_rings_eq_lem_3886 : ArtinGaloisNs2632 ℂ R (polynomial_rings_eq_lem_4492 m ξ) (polynomial_rings_eq_lem_4492 m (g • ξ))) (h_le_hyp_6934 : Fintype.card U ≤ R) (coreArithmeticDef_800 : Fintype.card V ≤ R)
    (h_eq_hyp_3782 : Fintype.card κ ≤ R) {j₀ : Matrix U V T.F} (matrix_linear_eventually_lem_124 : ∀ u v, ArtinGaloisNs2824 R m a (fun _ => True) (j₀ u v)) {k : κ → T.F}
    (rk : ArtinGaloisNs2632 ℂ R (polynomial_rings_eq_lem_4492 m ξ) (ε ∘ k)) {C : Matrix U V ℂ → Prop} {Q : (CoreArithmeticNs112 n → Matrix U V ℂ) × (κ → ℂ) → Prop} (discrDef_14 : IsArtinGaloisEqPred1512 R C) (logSumDef_26 : IsArtinGaloisEqPred1512 R Q)
    (hC : ∀ v : Matrix U V ℂ, (∀ u i, Val ⊥ x (j₀ u i) (v u i)) → C v)
    (hQ : ∀ x (w : CoreArithmeticNs112 n → Matrix U V ℂ) k', (∀ o u i, Val ⊥ x (core_arithmetic_eq_lem_6 π a.d o (j₀ u i)) (w o u i)) → (∀ i, Val ⊥ x (k i) (k' i)) → Q (w, k')) :
    ∃ j : Matrix U V T.F, (∃ v : Matrix U V ℂ, (∀ u i, Val m.Γ x (j u i) (v u i)) ∧ C v) ∧
      Q (fun o => (j.map (core_arithmetic_eq_lem_6 π a.d o)).map ε, ε ∘ k) ∧ ArtinGaloisNs2632 ℂ (F^[17] R) (polynomial_rings_eq_lem_4492 m ξ) (j.map ε) := by
  have b := h0.1
  have u0 := fun i => (coreArithmeticDef_1832 H.g b).up (Nat.zero_le i)
  have := fun i => H.matrixMatrixDef_114.coreArithmeticDef_2880 ((coreArithmeticDef_1832 H.g b).abs_lt_lem_418 i)
  have := polynomial_rings_ne_zero_lem_12 H b h0.2.1
  have := polynomial_rings_ne_zero_lem_12 H b h0.2.2.2.1
  have := polynomial_rings_ne_zero_lem_12 H b h0.2.2.2.2.1
  have := polynomial_rings_ne_zero_lem_12 H b (a.hn.trans_le h0.2.2.2.1)
  have := polynomial_rings_ne_zero_lem_12 H b le_rfl
  have := polynomial_rings_ne_zero_lem_12 H b h_le_hyp_6934
  have := polynomial_rings_ne_zero_lem_12 H b coreArithmeticDef_800
  have := polynomial_rings_ne_zero_lem_12 H b h_eq_hyp_3782
  have zmod_le_lem_104 := fun i => polynomial_rings_le_lem_8 H b (Fintype.card (CombinatoricsGraphNs4 m.κ R (T.k * (T.n + 1) + 2))) i
  have polynomial_rings_iff_lem_218 := have := polynomial_rings_le_lem_8 H b (T.k * (T.n + 1) + 2) 0; matrix_det_eq_lem_308 (coreArithmeticDef_2880 ((coreArithmeticDef_1832 H.g b).abs_lt_lem_418 (0 + 1))) (d := T.k * (T.n + 1) + 2) (a.I 0) hp
  obtain ⟨φ, v1, v2⟩ := sum_eq_lem_2484 a hx R h_step_hyp_44194
  choose c hc using fun u i => v2 _ (matrix_linear_eventually_lem_124 u i)
  have h_step_hyp_54526 : a.ArtinGaloisNs846 ξ := one_smul T.G ξ ▸ polynomial_rings_eq_lem_3570 a gp.1 hx 1
  have witt_subspace_eq_lem_336 := core_arithmetic_eq_lem_154 H b 1 polynomial_rings_iff_lem_218 (card_le_lem_720 h0.2.1) (matrix_linear_eq_lem_7370 r1 (u0 _))
  have core_arithmetic_exists_lem_182 := core_arithmetic_eq_lem_154 H b 1 polynomial_rings_iff_lem_218 (card_le_lem_720 h0.2.1) (matrix_linear_eq_lem_7370 polynomial_rings_eq_lem_3886 (u0 _))
  have matrixDef_332 := poly_le_lem_50 H b 1 polynomial_rings_iff_lem_218 fun j => PolynomialRingsNs274.polynomial_rings_le_lem_1476 (matrixLinearDef_1608 j) (u0 _)
  rw [← funext fun μ => linear_recurrence_eq_lem_438 (gp.2 _) (P.tensor_liouville_eq_zero_lem_4 (v1 ξ h_step_hyp_54526 μ))] at witt_subspace_eq_lem_336
  rw [← funext fun μ => linear_recurrence_eq_lem_438 (gp.2 _) ((coreArithmeticDef_584 _ _ _).2 (P.tensor_liouville_eq_zero_lem_4 (v1 _ (polynomial_rings_eq_lem_3570 a gp.1 hx g) μ)))] at core_arithmetic_exists_lem_182
  generalize matrix_linear_eq_lem_120 R (T.k * (T.n + 1) + 2) (a.I 0) p = mv at *
  obtain ⟨S, IsZmodEqPred32, h_step_hyp_6876, schemesCurvesDef_666⟩ := H.IsMatrixLinearExistsPred212 T m _ (polynomial_rings_le_lem_500 h0 (u0 7)) ξ ε gp _ (Sum.elim (fun o : CoreArithmeticNs112 n × _ => core_arithmetic_eq_lem_6 π a.d o.1 (φ o.2)) k)
    (((absDef (coreArithmeticDef_2880 ((coreArithmeticDef_1832 H.g b).abs_lt_lem_418 (0 + 1))) _ 9).trans (polynomial_rings_le_lem_80 H b 1 9)).trans (coreArithmeticDef_1832 H.g b).up) (polynomial_rings_eq_lem_1738.2 (by
      rintro (⟨(_ | _) | i, μ⟩ | i)
      exacts [matrix_linear_eq_lem_7370 (polynomial_rings_eq_lem_1738.1 witt_subspace_eq_lem_336 μ) (coreArithmeticDef_1832 H.g b).up, matrix_linear_eq_lem_7370 (polynomial_rings_eq_lem_1738.1 core_arithmetic_exists_lem_182 μ) (coreArithmeticDef_1832 H.g b).up, matrix_linear_eq_lem_7370 (H.matrix_linear_exists_lem_470 T m _ (polynomial_rings_le_lem_500 h0 (u0 _)) ξ ε gp n a i _ h_step_hyp_54526
        (polynomial_rings_eq_lem_1738.1 witt_subspace_eq_lem_336 μ)) ((coreArithmeticDef_1832 H.g b).computable_eq_lem_30 6).ge, matrix_linear_eq_lem_7370 (polynomial_rings_eq_lem_1738.1 rk i) (u0 _)]))
  have D := polynomial_rings_eq_of_matrix_lem_94 (coreArithmeticDef_2880 ((coreArithmeticDef_1832 H.g b).abs_lt_lem_418 (7 + 1))) (K.P.matrix_linear_eq_lem_5486 discrDef_14 (u0 _)) (K.P.matrix_linear_eq_lem_5486 logSumDef_26 (u0 _)) (K.P.matrix_linear_eq_lem_5486 IsZmodEqPred32 ((coreArithmeticDef_1832 H.g b).computable_eq_lem_30 7).ge)
  obtain ⟨y, ⟨core_arithmetic_le_lem_1694, y2⟩, ry⟩ := (H.wi _ _ _ ((coreArithmeticDef_2880 ((coreArithmeticDef_1832 H.g b).abs_lt_lem_418 8)).abs_lt_lem_418 30) (CoreArithmeticNs1070.core_arithmetic_mem_lem_6 D.c).le (CoreArithmeticNs1070.r D.c).le _ D.h () (mv (polynomial_rings_eq_lem_4492 m x))
    (fun u i μ => (c u i μ : ℂ)) ⟨hC _ fun u i => hc u i ▸ polynomial_rings_eq_lem_1228 _ fun μ => P.tensor_liouville_eq_zero_lem_4 (v1 x hx μ), fun v core_arithmetic_eq_lem_15176 => by
      obtain ⟨x', h⟩ := schemesCurvesDef_666 v core_arithmetic_eq_lem_15176
      refine hQ x' _ _ (fun o u i => ?_) fun i => h (.inr i)
      rw [hc, sum_eq_lem_1872 a pb]
      exact polynomial_rings_eq_lem_1228 _ fun μ => h (.inl (o, μ))⟩).1
  have ay : IsArtinGaloisEqPred1018 ℂ ((coreArithmeticDef_1832 H.g b).convex_measure_le_lem_54 (8 + 4)) y := fun j => PolynomialRingsNs274.polynomial_rings_le_lem_1476 (H.abelianHeightsDef_526.1 _ _ _ ((coreArithmeticDef_2880 ((coreArithmeticDef_1832 H.g b).abs_lt_lem_418 8)).abs_lt_lem_418 32)
    ((CoreArithmeticNs1070.core_arithmetic_mem_lem_6 D.c).le.trans (PolynomialRingsNs274.mono_eq_lem_126 (by omega) _)) ((CoreArithmeticNs1070.r D.c).le.trans (PolynomialRingsNs274.mono_eq_lem_126 (by omega) _)) _ y
    (fun j => PolynomialRingsNs274.polynomial_rings_le_lem_1476 (matrixDef_332 j) (((coreArithmeticDef_1832 H.g b).up (j := 8)).trans (PolynomialRingsNs274.matrix_linear_le_lem_576 32 _))) ry j) (polynomial_rings_le_lem_80 H b 8 33)
  obtain ⟨c', rfl⟩ : ∃ c' : U → V → _ → AlgebraicNumbers, y = fun u i μ => (c' u i μ : ℂ) := ⟨fun u i μ => ⟨y u i μ, mem_algebraicClosure_iff.2
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 ((ay (u, i, μ, ())).imp fun _ h => ⟨h.1, h.2.2.2⟩))⟩, rfl⟩
  have e : ∀ o, ((of fun u i => ∑ μ, linearRecurrenceDef_76 T (c' u i μ) * φ μ).map (core_arithmetic_eq_lem_6 π a.d o)).map ε =
      of fun u i => (fun μ => (c' u i μ : ℂ)) ⬝ᵥ fun μ => ε (core_arithmetic_eq_lem_6 π a.d o (φ μ)) := fun o => Matrix.ext fun u i =>
    (congrArg ε (sum_eq_lem_1872 a pb o _ _)).trans (linear_recurrence_eq_lem_438 (gp.2 _) (polynomial_rings_eq_lem_1228 _ fun _ => gp.2 _))
  refine ⟨_, ⟨_, fun u i => polynomial_rings_eq_lem_1228 _ (v1 x hx), core_arithmetic_le_lem_1694⟩, funext e ▸ y2 _ h_step_hyp_6876, ?_⟩
  have : LinearRecurrenceNs138 ℂ (coreArithmeticDef_2880 ((coreArithmeticDef_1832 H.g b).abs_lt_lem_418 (11 + 1))) (fun u i μ => (c' u i μ : ℂ)) 0 := ⟨ay⟩
  have := core_arithmetic_eq_lem_154 H b (11 + 1) (matrix_eq_lem_182 _ fun u i μ => (c' u i μ : ℂ)) (card_le_lem_720 h0.2.1) (matrix_linear_eq_lem_7370 witt_subspace_eq_lem_336 ((coreArithmeticDef_1832 H.g b).up (i := 1 + 5)))
  exact (congrArg _ (e (.inl false))).mpr this

theorem finrank_exists_of_card_abs_lem {I : MatrixLinearNs1568 U n N} {A : Type} [Field A] (i : T.F →+* A) {w : CoreArithmeticNs112 n → Matrix U (Fin N) T.F} {k : tensorLiouvilleDef_74 U n → T.F}
    {w' : CoreArithmeticNs112 n → Matrix U (Fin N) ℂ} {k' : tensorLiouvilleDef_74 U n → ℂ} (hw : ∀ o u i, Val ⊥ x (w o u i) (w' o u i)) (hk : ∀ i, Val ⊥ x (k i) (k' i))
    (d : ∀ b, ¬((w' (.inl b)).submatrix I.β id).det = 0)
    (h : (∀ b, ¬(((w (.inl b)).map i).submatrix I.β id).det = 0) → ∃ Γ e, PolynomialRingsNs1582 I (fun o => (w o).map i) (i ∘ k) Γ e) :
    (∃ Γ e, PolynomialRingsNs1582 I w' k' Γ e) ∧ ∃ (Γ : Fin n → CoreArithmeticNs1920 N (linearRecurrenceDef_30 T ⊥ x)) (e Z : CoreArithmeticNs1920 N (linearRecurrenceDef_30 T ⊥ x)),
      PolynomialRingsNs1582 I w k (fun i => (Γ i).map (↑)) (e.map (↑)) ∧ Z.map (↑) * (w (.inl false)).submatrix I.β id = 1 := by
  obtain ⟨w, rfl⟩ : ∃ w₀ : CoreArithmeticNs112 n → Matrix U (Fin N) (linearRecurrenceDef_30 T ⊥ x), w = fun o => (w₀ o).map (linearRecurrenceDef_30 T ⊥ x).subtype :=
    ⟨fun o u i => ⟨_, _, hw o u i⟩, rfl⟩
  obtain ⟨k, rfl⟩ : ∃ k₀ : tensorLiouvilleDef_74 U n → linearRecurrenceDef_30 T ⊥ x, k = (linearRecurrenceDef_30 T ⊥ x).subtype ∘ k₀ := ⟨fun i => ⟨_, _, hk i⟩, rfl⟩
  obtain rfl : w' = fun o => (w o).map (linearRecurrenceDef_204 T ⊥ x) := funext fun o => Matrix.ext fun u i => linear_recurrence_eq_lem_438 (hw o u i) (linear_recurrence_iff_lem_72 _)
  obtain rfl : k' = linearRecurrenceDef_204 T ⊥ x ∘ k := funext fun i => linear_recurrence_eq_lem_438 (hk i) (linear_recurrence_iff_lem_72 _)
  have u : ∀ b, IsUnit ((w (.inl b)).submatrix I.β id).det := fun b =>
    have z := ((linearRecurrenceDef_204 T ⊥ x).map_det ((w (.inl b)).submatrix I.β id)).trans_ne (d b)
    .of_mul_eq_one ⟨_, _, linear_recurrence_eq_lem_294 (linear_recurrence_iff_lem_72 _) z⟩ (Subtype.ext (mul_inv_cancel₀ fun e => z (by
      rw [show ((w (.inl b)).submatrix I.β id).det = 0 from Subtype.ext e, map_zero])))
  obtain ⟨Γ, e, E⟩ := ideal_prime_eq_zero_lem (i.comp (linearRecurrenceDef_30 T ⊥ x).subtype) (i.injective.comp Subtype.val_injective) u (h fun b =>
    ((i.comp (linearRecurrenceDef_30 T ⊥ x).subtype).map_det ((w (.inl b)).submatrix I.β id)).symm.trans_ne ((u b).map _).ne_zero)
  exact ⟨⟨_, _, E.map _⟩, Γ, e, _, E.map (linearRecurrenceDef_30 T ⊥ x).subtype, (Matrix.map_mul (f := (linearRecurrenceDef_30 T ⊥ x).subtype)).symm.trans
    ((congrArg (·.map (linearRecurrenceDef_30 T ⊥ x).subtype) (nonsing_inv_mul _ (u false))).trans (Matrix.map_one _ (map_zero _) (map_one _)))⟩
theorem polynomial_rings_eq_lem_452 (h : a.ArtinGaloisNs846 x) (b : Fin n) : Val m.Γ x (a.t b) (polynomial_rings_eq_lem_4492 m x (a.I (b.cast a.hn).succ) / polynomial_rings_eq_lem_4492 m x (a.I 0)) :=
  have z := left_ne_zero_of_mul ((map_mul _ _ _).symm.trans_ne h)
  ⟨1, _, P.core_arithmetic_mem_lem_118 _, _, P.core_arithmetic_mem_lem_118 _, m.matrix_linear_mem_lem_1776 _, m.matrix_linear_mem_lem_1776 _, z, by rw [(a.ht b).1, div_mul_cancel₀ _ (linear_recurrence_ne_zero_lem_40 z)], div_mul_cancel₀ _ z⟩
theorem polynomial_rings_exists_lem_714 (h : GeneralPosition ξ) : ∃ ε, CoreArithmeticNs4008 ξ ε := by
  have l : ∀ f, f ∈ linearRecurrenceDef_30 T ⊥ ξ := fun f => by
    obtain ⟨j, p, q, dp, dq, e⟩ := (T.matrix_linear_iff_lem_150 _).1 ⟨f, rfl⟩
    obtain rfl | z := eq_or_ne q 0
    · rw [map_zero, div_zero, map_eq_zero] at e
      exact e ▸ zero_mem _
    have y := (map_ne_zero_iff _ h).2 z
    exact ⟨_, j, p, linear_recurrence_mem_lem_104 _, q, linear_recurrence_mem_lem_104 _, dp, dq, y, by rw [e, div_mul_cancel₀ _ (linear_recurrence_ne_zero_lem_40 y)], div_mul_cancel₀ _ y⟩
  exact ⟨(linearRecurrenceDef_204 T ⊥ ξ).comp ((RingHom.id _).codRestrict _ l), h, fun f => linear_recurrence_iff_lem_72 ⟨f, l f⟩⟩
theorem mvpoly_poly_le_of_deg_lem {A : Type} [CommRing A] (b : 1 ≤ R) (ν : κ →₀ ℕ) (z : ℤ) (l : ν.sum (fun _ => id) ≤ 1) (h : |z| ≤ 1) :
    PolynomialRingsNs8 R (MvPolynomial.monomial ν (z : A)) := by
  classical
  have c : ∀ z : ℤ, |z| ≤ 1 → PolynomialRingsNs410 R (z : A) := fun z h => ⟨_, Polynomial.X_sub_C_ne_zero z,
    (Polynomial.natDegree_X_sub_C_le _).trans b, fun i => le_trans (by
      rcases i with _ | _ | i <;> simp [Polynomial.coeff_X, h, -eq_intCast]) (Nat.one_le_cast.2 b), by simp⟩
  refine ⟨((MvPolynomial.totalDegree_monomial_le _ _).trans l).trans b, fun ν' => ?_⟩
  rw [MvPolynomial.coeff_monomial]
  split_ifs
  exacts [c z h, Int.cast_zero (R := A) ▸ c 0 (by simp)]
theorem mvpoly_poly_nat_deg_eq_lem_22 (b : 1 ≤ R) (i : m.κ) : PolynomialRingsNs90 m R (m.z i) := by
  refine ⟨_, Polynomial.monic_X_sub_C (m.z i), (Polynomial.natDegree_X_sub_C_le _).trans b, fun k => ?_, by simp⟩
  rcases k with _ | _ | k
  · refine ⟨_, mvpoly_poly_le_of_deg_lem b (.single i 1) (-1) (by simp) (by simp), ?_⟩
    rw [MvPolynomial.aeval_monomial, map_intCast]
    simp
  · refine ⟨_, mvpoly_poly_le_of_deg_lem b 0 1 (by simp) (by simp), ?_⟩
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_zero_index, map_intCast]
    simp
  · refine ⟨_, mvpoly_poly_le_of_deg_lem b 0 0 (by simp) (by simp), ?_⟩
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_zero_index, map_intCast]
    simp [Polynomial.coeff_X]
theorem polynomial_rings_eq_of_abs_lem_4 : ∀ w : List (Fin n), w.length ≤ 3 → ∀ b, ∃ u : ArtinGaloisJoinNs n, absDef_16 u = w ∧ u.2 = b
  | [], _, b => ⟨(![none, none, none], b), by simp [absDef_16], rfl⟩
  | [i], _, b => ⟨(![some i, none, none], b), by simp [absDef_16], rfl⟩
  | [i, j], _, b => ⟨(![some i, some j, none], b), by simp [absDef_16], rfl⟩
  | [i, j, k], _, b => ⟨(![some i, some j, some k], b), by simp [absDef_16], rfl⟩
  | _ :: _ :: _ :: _ :: _, h, _ => by simp only [List.length_cons] at h; omega
theorem matrix_eq_lem_2014 (b : Fin n) : absDef_16 (fun _ => none, b) = [] := by simp [absDef_16]
theorem IsAbsExistsPred204 {A : Type} [CommRing A] (Q : MatrixLinearNs1610 A N n) {j : Matrix (ArtinGaloisJoinNs n) (Fin N) A} (z : ∀ b, Q.l b = j (fun _ => none, b))
    (h : ∀ i u u', absDef_16 u' = i :: absDef_16 u ∧ u'.2 = u.2 → (j * Q.Γ i + j.map (Q.d i)) u = j u') (u : ArtinGaloisJoinNs n) : Q.mvpoly_poly_ideal_eq_zero_lem_10 (absDef_16 u) u.2 = j u := by
  induction e : absDef_16 u generalizing u with
  | nil =>
    refine (z _).trans (congrArg j (Prod.ext (funext fun i => ?_) rfl))
    cases q : u.1 i with
    | none => rfl
    | some k => exact absurd (e ▸ show k ∈ absDef_16 u from List.mem_filterMap.2 ⟨some k, List.mem_ofFn.2 ⟨i, q⟩, rfl⟩) List.not_mem_nil
  | cons i w ih =>
    have l : (absDef_16 u).length ≤ 3 := (List.length_filterMap_le _ _).trans_eq List.length_ofFn
    obtain ⟨u', rfl, p⟩ := polynomial_rings_eq_of_abs_lem_4 w (by rw [e, List.length_cons] at l; omega) u.2
    rw [← h i u' u ⟨e, p.symm⟩, ← p]
    exact (congrArg (fun r => Q.d i ∘ r + r ᵥ* Q.Γ i) (ih u' rfl)).trans (add_comm _ _)
theorem witt_subspace_exists_lem_116 {A : Type} [CommRing A] (σ : A →+* A) {Z B Γ : CoreArithmeticNs1920 N A} (z : Z * B = 1) (b : B.map σ = B) (h : (B * Γ).map σ = B * Γ) :
    Γ.map σ = Γ := by
  rw [Matrix.map_mul, b] at h
  exact (IsUnit.of_mul_eq_one_right _ z).mul_left_cancel h
end
end PureShimuraBounds.C.J
