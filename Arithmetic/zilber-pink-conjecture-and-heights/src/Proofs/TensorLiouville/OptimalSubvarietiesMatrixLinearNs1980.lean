import Proofs.TensorLiouville.OptimalSubvarietiesConvexMeasureZmod
import Proofs.MatrixLinear.OptimalSubvarietiesCoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex MatrixLinearNs2372 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

def MatrixLinearNs1980 {ι : Type} (K : Subfield ℂ) (f : (ι → ℂ) → ℂ) : Prop := ∃ P, Over K P ∧ ∀ x, f x = eval x P
namespace MatrixLinearNs1980
variable {ι : Type} {K : Subfield ℂ} {f f' : (ι → ℂ) → ℂ}
theorem polynomialRingsDef_42 (i : ι) : MatrixLinearNs1980 K fun x => x i := ⟨X i, mvpoly_poly_mem_lem_214 K i, fun _ => (eval_X _).symm⟩
theorem const {c : ℂ} (h : c ∈ K) : MatrixLinearNs1980 K fun _ : ι → ℂ => c := ⟨C c, mvpoly_poly_eq_lem_490 h, fun _ => (eval_C _).symm⟩
theorem mul (h : MatrixLinearNs1980 K f) (h' : MatrixLinearNs1980 K f') : MatrixLinearNs1980 K fun x => f x * f' x :=
  let ⟨P, a, b⟩ := h
  let ⟨Q, c, d⟩ := h'
  ⟨P * Q, a.mul c, fun x => by rw [map_mul, ← b, ← d]⟩
theorem add (h : MatrixLinearNs1980 K f) (h' : MatrixLinearNs1980 K f') : MatrixLinearNs1980 K fun x => f x + f' x :=
  let ⟨P, a, b⟩ := h
  let ⟨Q, c, d⟩ := h'
  ⟨P + Q, fun m => by simpa using add_mem (a m) (c m), fun x => by rw [map_add, ← b, ← d]⟩
theorem core_arithmetic_prop_lem_12 (h : MatrixLinearNs1980 K f) (h' : MatrixLinearNs1980 K f') : MatrixLinearNs1980 K fun x => f x - f' x := by
  simpa [sub_eq_add_neg] using h.add ((const (neg_mem K.one_mem)).mul h')
theorem core_arithmetic_prop_lem_8 {α : Type} (s : Finset α) {f : α → (ι → ℂ) → ℂ} (h : ∀ a, MatrixLinearNs1980 K (f a)) : MatrixLinearNs1980 K fun x => ∑ a ∈ s, f a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const K.zero_mem
  | insert a s ha ih => simpa only [Finset.sum_insert ha] using (h a).add ih
theorem sum_prod_mem_of_mvpoly_poly_lem {α : Type} (s : Finset α) {f : α → (ι → ℂ) → ℂ} (h : ∀ a, MatrixLinearNs1980 K (f a)) : MatrixLinearNs1980 K fun x => ∏ a ∈ s, f a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const K.one_mem
  | insert a s ha ih => simpa only [Finset.prod_insert ha] using (h a).mul ih
theorem det {n : Type} [Fintype n] [DecidableEq n] {A : (ι → ℂ) → Matrix n n ℂ} (h : ∀ i j, MatrixLinearNs1980 K fun x => A x i j) :
    MatrixLinearNs1980 K fun x => (A x).det := by
  simp only [det_apply']
  exact core_arithmetic_prop_lem_8 _ fun σ => (const (intCast_mem K _)).mul (sum_prod_mem_of_mvpoly_poly_lem _ fun i => h _ _)
theorem ev {σ : Type} {P : MvPolynomial σ ℂ} (hP : Over K P) {e : (ι → ℂ) → σ → ℂ} (h : ∀ k, MatrixLinearNs1980 K fun x => e x k) :
    MatrixLinearNs1980 K fun x => eval (e x) P := by
  choose Q h1 h2 using h
  exact ⟨bind₁ Q P, artin_galois_prop_of_mvpoly_poly_lem_398 hP Q h1, fun x => by rw [matrix_linear_eq_lem_13820]; simp only [← h2]⟩
theorem convexMeasureDef_2 (h : MatrixLinearNs1980 K f) {𝒰 : Ultrafilter ℕ} {x : ℕ → ι → ℂ} {ξ : ι → ℂ} (a : ArtinGaloisNs3122 K 𝒰 x ξ) :
    f ξ = 0 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), f (x m) = 0 := by
  obtain ⟨P, b, c⟩ := h
  simp only [c]; exact a P b
theorem eq (h : MatrixLinearNs1980 K f) (h' : MatrixLinearNs1980 K f') {𝒰 : Ultrafilter ℕ} {x : ℕ → ι → ℂ} {ξ : ι → ℂ} (a : ArtinGaloisNs3122 K 𝒰 x ξ) :
    f ξ = f' ξ ↔ ∀ᶠ m in (𝒰 : Filter ℕ), f (x m) = f' (x m) := by
  simpa only [sub_eq_zero] using (h.core_arithmetic_prop_lem_12 h').convexMeasureDef_2 a
theorem matrix_linear_ne_zero_of_matrix_lem_2 (h : MatrixLinearNs1980 K f) {𝒰 : Ultrafilter ℕ} {x : ℕ → ι → ℂ} {ξ : ι → ℂ} (a : ArtinGaloisNs3122 K 𝒰 x ξ) :
    f ξ ≠ 0 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), f (x m) ≠ 0 := by
  rw [Ne, h.convexMeasureDef_2 a]; exact Ultrafilter.eventually_not.symm
end MatrixLinearNs1980
theorem Over.mono {σ : Type} {K K' : Subfield ℂ} {P : MvPolynomial σ ℂ} (h : Over K P) (e : K ≤ K') : Over K' P :=
  fun m => e (h m)
theorem Over.mvpoly_poly_eq_of_computable_lem {σ : Type} {K : Subfield ℂ} {P : MvPolynomial σ ℂ} (h : Over K P) (k : σ) : Over K (pderiv k P) := by
  obtain ⟨Q, rfl⟩ := schemes_curves_iff_lem.1 h
  exact schemes_curves_iff_lem.2 ⟨MvPolynomial.pderiv k Q, pderiv_map.symm⟩
theorem mvpoly_poly_abs_eq_lem_74 (σ : Type) [Fintype σ] (K : Subfield ℂ) [Countable K] : {P : MvPolynomial σ ℂ | Over K P}.Countable := by
  have : Countable (MvPolynomial σ K) := by
    rw [← Cardinal.mk_le_aleph0_iff]
    exact MvPolynomial.cardinalMk_le_max.trans (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl)
  exact (Set.countable_range (MvPolynomial.map K.subtype)).mono fun P h => schemes_curves_iff_lem.1 h
theorem has_deriv_eq_of_mvpoly_poly_lem_6 {σ : Type} [Fintype σ] {x : ℂ → σ → ℂ} {x' : σ → ℂ} {t : ℂ}
    (h : ∀ k, HasDerivAt (fun s => x s k) (x' k) t) (P : MvPolynomial σ ℂ) :
    HasDerivAt (fun s => eval (x s) P) (∑ k, eval (x t) (pderiv k P) * x' k) t := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const t a
  | add p q hp hq => simpa [add_mul, Finset.sum_add_distrib] using hp.fun_add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    convert hp.fun_mul (h i) using 1
    have : ∀ k, eval (x t) (pderiv k (p * X i)) * x' k =
        eval (x t) (pderiv k p) * x' k * x t i + if k = i then eval (x t) p * x' k else 0 := fun k => by
      rw [pderiv_mul, map_add, map_mul, map_mul, eval_X]
      by_cases e : k = i
      · rw [e, pderiv_X_self, if_pos rfl, map_one]; ring
      · rw [pderiv_X_of_ne (Ne.symm e), if_neg e, map_zero]; ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_mul]
theorem mvpoly_poly_eq_lem_680 {σ E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E → σ → ℂ} {w : E}
    (h : ∀ k, AnalyticAt ℂ (fun s => x s k) w) (P : MvPolynomial σ ℂ) : AnalyticAt ℂ (fun s => eval (x s) P) w := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add p q hp hq => simpa using hp.fun_add hq
  | mul_X p i hp => simpa using hp.fun_mul (h i)
end OptimalSubvarieties
