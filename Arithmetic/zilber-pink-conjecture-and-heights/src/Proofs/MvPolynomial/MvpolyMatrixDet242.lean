import Proofs.Scheme.SchemeMvpolyPolyEq8
import Proofs.MvPolynomial.MvpolyPolyMatrixEq74

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832
open Matrix Complex aux_sym_9078 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

def aux_sym_7729 {ι : Type} (K : Subfield ℂ) (f : (ι → ℂ) → ℂ) : Prop := ∃ P, Over K P ∧ ∀ x, f x = eval x P
namespace aux_sym_7729
variable {ι : Type} {K : Subfield ℂ} {f f' : (ι → ℂ) → ℂ}
theorem aux_sym_353 (i : ι) : aux_sym_7729 K fun x => x i := ⟨X i, mvpoly_complex_of_subfield_lem_2 K i, fun _ => (eval_X _).symm⟩
theorem const {c : ℂ} (h : c ∈ K) : aux_sym_7729 K fun _ : ι → ℂ => c := ⟨C c, mvpoly_complex_of_subfield_lem h, fun _ => (eval_C _).symm⟩
theorem mul (h : aux_sym_7729 K f) (h' : aux_sym_7729 K f') : aux_sym_7729 K fun x => f x * f' x :=
  let ⟨P, a, b⟩ := h
  let ⟨Q, c, d⟩ := h'
  ⟨P * Q, a.mul c, fun x => by rw [map_mul, ← b, ← d]⟩
theorem add (h : aux_sym_7729 K f) (h' : aux_sym_7729 K f') : aux_sym_7729 K fun x => f x + f' x :=
  let ⟨P, a, b⟩ := h
  let ⟨Q, c, d⟩ := h'
  ⟨P + Q, fun m => by simpa using add_mem (a m) (c m), fun x => by rw [map_add, ← b, ← d]⟩
theorem aux_sym_60 (h : aux_sym_7729 K f) (h' : aux_sym_7729 K f') : aux_sym_7729 K fun x => f x - f' x := by
  simpa [sub_eq_add_neg] using h.add ((const (neg_mem K.one_mem)).mul h')
theorem aux_sym_39 {α : Type} (s : Finset α) {f : α → (ι → ℂ) → ℂ} (h : ∀ a, aux_sym_7729 K (f a)) : aux_sym_7729 K fun x => ∑ a ∈ s, f a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const K.zero_mem
  | insert a s ha ih => simpa only [Finset.sum_insert ha] using (h a).add ih
theorem aux_decl_100 {α : Type} (s : Finset α) {f : α → (ι → ℂ) → ℂ} (h : ∀ a, aux_sym_7729 K (f a)) : aux_sym_7729 K fun x => ∏ a ∈ s, f a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const K.one_mem
  | insert a s ha ih => simpa only [Finset.prod_insert ha] using (h a).mul ih
theorem det {n : Type} [Fintype n] [DecidableEq n] {A : (ι → ℂ) → Matrix n n ℂ} (h : ∀ i j, aux_sym_7729 K fun x => A x i j) :
    aux_sym_7729 K fun x => (A x).det := by
  simp only [det_apply']
  exact aux_sym_39 _ fun σ => (const (intCast_mem K _)).mul (aux_decl_100 _ fun i => h _ _)
theorem ev {σ : Type} {P : MvPolynomial σ ℂ} (hP : Over K P) {e : (ι → ℂ) → σ → ℂ} (h : ∀ k, aux_sym_7729 K fun x => e x k) :
    aux_sym_7729 K fun x => eval (e x) P := by
  choose Q h1 h2 using h
  exact ⟨bind₁ Q P, of_mvpoly_subfield_lem_8 hP Q h1, fun x => by rw [eval_eq_lem_132]; simp only [← h2]⟩
theorem aux_decl_25 (h : aux_sym_7729 K f) {𝒰 : Ultrafilter ℕ} {x : ℕ → ι → ℂ} {ξ : ι → ℂ} (a : AuxNs6773 K 𝒰 x ξ) :
    f ξ = 0 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), f (x m) = 0 := by
  obtain ⟨P, b, c⟩ := h
  simp only [c]; exact a P b
theorem eq (h : aux_sym_7729 K f) (h' : aux_sym_7729 K f') {𝒰 : Ultrafilter ℕ} {x : ℕ → ι → ℂ} {ξ : ι → ℂ} (a : AuxNs6773 K 𝒰 x ξ) :
    f ξ = f' ξ ↔ ∀ᶠ m in (𝒰 : Filter ℕ), f (x m) = f' (x m) := by
  simpa only [sub_eq_zero] using (h.aux_sym_60 h').aux_decl_25 a
theorem aux_sym_82 (h : aux_sym_7729 K f) {𝒰 : Ultrafilter ℕ} {x : ℕ → ι → ℂ} {ξ : ι → ℂ} (a : AuxNs6773 K 𝒰 x ξ) :
    f ξ ≠ 0 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), f (x m) ≠ 0 := by
  rw [Ne, h.aux_decl_25 a]; exact Ultrafilter.eventually_not.symm
end aux_sym_7729
theorem Over.mono {σ : Type} {K K' : Subfield ℂ} {P : MvPolynomial σ ℂ} (h : Over K P) (e : K ≤ K') : Over K' P :=
  fun m => e (h m)
theorem Over.aux_decl_121 {σ : Type} {K : Subfield ℂ} {P : MvPolynomial σ ℂ} (h : Over K P) (k : σ) : Over K (pderiv k P) := by
  obtain ⟨Q, rfl⟩ := aux_iff_lem_10.1 h
  exact aux_iff_lem_10.2 ⟨MvPolynomial.pderiv k Q, pderiv_map.symm⟩
theorem mvpoly_complex_of_subfield_lem_3 (σ : Type) [Fintype σ] (K : Subfield ℂ) [Countable K] : {P : MvPolynomial σ ℂ | Over K P}.Countable := by
  have : Countable (MvPolynomial σ K) := by
    rw [← Cardinal.mk_le_aleph0_iff]
    exact MvPolynomial.cardinalMk_le_max.trans (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl)
  exact (Set.countable_range (MvPolynomial.map K.subtype)).mono fun P h => aux_iff_lem_10.1 h
theorem deriv_of_complex_lem_4 {σ : Type} [Fintype σ] {x : ℂ → σ → ℂ} {x' : σ → ℂ} {t : ℂ}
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
theorem complex_analytic_of_mvpoly_lem_9 {σ E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E → σ → ℂ} {w : E}
    (h : ∀ k, AnalyticAt ℂ (fun s => x s k) w) (P : MvPolynomial σ ℂ) : AnalyticAt ℂ (fun s => eval (x s) P) w := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add p q hp hq => simpa using hp.fun_add hq
  | mul_X p i hp => simpa using hp.fun_mul (h i)
end aux_sym_2832
