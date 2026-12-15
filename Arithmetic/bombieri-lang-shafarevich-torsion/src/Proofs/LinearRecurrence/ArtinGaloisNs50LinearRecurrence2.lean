import Proofs.ArtinGalois.CoreArithmeticNs2522ArtinGalois112
import Proofs.ArtinGalois.LinearRecurrenceNs24ArtinGaloisExists

namespace CoreArithmeticNs2522.ArtinGaloisNs50

open CoreArithmeticNs1168.K Matrix SchemesCurvesGaloisNs4 LinearRecurrenceNs142.LinearRecurrenceNatNs8

def linearRecurrenceDef_2 (g r : ℕ) : MatrixLinearNs1568 (Fin g) r ≃ Fin (r ^ g * r ^ g) :=
  (finFunctionFinEquiv.prodCongr finFunctionFinEquiv).trans finProdFinEquiv

def IsCombinatoricsGraphIffPred (r c i : ℕ) : ℕ := c / r ^ i % r

def lift (g r c : ℕ) : (Fin g → ℤ) × (Fin g → ℤ) := (fun i => IsCombinatoricsGraphIffPred r (c / r ^ g) i, fun i => IsCombinatoricsGraphIffPred r (c % r ^ g) i)

theorem linear_recurrence_eq_lem_64 {d m : ℕ} (μ : Fin d → Fin m) (j : Fin d) : IsCombinatoricsGraphIffPred m (finFunctionFinEquiv μ) j = μ j := by
  rw [IsCombinatoricsGraphIffPred, ← finFunctionFinEquiv_symm_apply_val, Equiv.symm_apply_apply]

theorem linear_recurrence_eq_lem_154 {g r : ℕ} (b : MatrixLinearNs1568 (Fin g) r) : PolynomialRingsNs1402.up b = lift g r (linearRecurrenceDef_2 g r b) := by
  have := finProdFinEquiv.symm_apply_apply (finFunctionFinEquiv b.1, finFunctionFinEquiv b.2)
  have u : (linearRecurrenceDef_2 g r b : ℕ) / r ^ g = finFunctionFinEquiv b.1 := congrArg (·.1.1) this
  have v : (linearRecurrenceDef_2 g r b : ℕ) % r ^ g = finFunctionFinEquiv b.2 := congrArg (·.2.1) this
  simp only [lift, u, v, linear_recurrence_eq_lem_64, PolynomialRingsNs1402.up]

variable {ι A : Type} {t : ℕ} (e : ι ≃ Fin t)

theorem linear_recurrence_iff_lem_36 {p : ℕ → Prop} : (∀ b, p (e b)) ↔ ∀ c ∈ List.range t, p c :=
  (e.surjective.forall (p := fun c => p c)).symm.trans (by simp [Fin.forall_iff])

theorem linear_recurrence_iff_lem_8 {p : ℕ → Prop} : (∃ b, p (e b)) ↔ ∃ c ∈ List.range t, p c :=
  (e.surjective.exists (p := fun c => p c)).symm.trans (by simp [Fin.exists_iff])

theorem linear_recurrence_exists_lem_70 (f : ℕ → A) (d : A) (c : Fin t) : ((List.range t).map f).getD c d = f c := by simp

theorem ArtinGaloisStruct498 {B : Type} {l : List A} {ρ : A → B} {w : ι → B} (d : A) (h : ∀ b, ∃ a ∈ l, ρ a = w b) :
    ∃ u ∈ LinearRecurrenceNs142.ArtinGaloisNs1542.IsLinearRecurrenceIffPred l t, (fun b => ρ (u.getD (e b) d)) = w := by
  choose f m o using h
  exact ⟨List.ofFn fun c => f (e.symm c),
    LinearRecurrenceNs142.ArtinGaloisNs1542.linear_recurrence_iff_lem_106.2 ⟨List.length_ofFn, List.forall_mem_ofFn_iff.2 fun _ => m _⟩, funext fun b => by simp [o]⟩

noncomputable def core_arithmetic_eq_lem_110 (w : List AlgebraicNumbers) (b : ι) : AlgebraicNumbers := w.getD (e b) 0

theorem submodule_abs_exists_lem_50 {v : Fin t → AlgebraicNumbers} {S : Set (List AlgebraicNumbers)} :
    v ∘ e ∈ Submodule.span AlgebraicNumbers (core_arithmetic_eq_lem_110 e '' S) ↔ v ∈ Submodule.span AlgebraicNumbers (card_prod_exists_lem t '' S) := by
  rw [← Submodule.apply_mem_span_image_iff_mem_span (f := (LinearEquiv.funCongrLeft AlgebraicNumbers AlgebraicNumbers e).toLinearMap)
    (LinearEquiv.injective _), Set.image_image]
  rfl

theorem submodule_iff_lem_96 [Fintype ι] {L : List (List AlgebraicNumbers)} {S : Set (List AlgebraicNumbers)} :
    (∀ v, (∀ r ∈ L, v ⬝ᵥ core_arithmetic_eq_lem_110 e r = 0) ↔ v ∈ Submodule.span AlgebraicNumbers (core_arithmetic_eq_lem_110 e '' S)) ↔
      ∀ v, (∀ r ∈ L, v ⬝ᵥ card_prod_exists_lem t r = 0) ↔ v ∈ Submodule.span AlgebraicNumbers (card_prod_exists_lem t '' S) :=
  (e.injective.surjective_comp_right).forall.trans (forall_congr' fun v => iff_congr
    (forall₂_congr fun r _ => Eq.congr_left (comp_equiv_dotProduct_comp_equiv v (card_prod_exists_lem t r) e)) (submodule_abs_exists_lem_50 e))

variable {α : Type} [Primcodable α] {g r s x y : α → ℕ}

section
variable {β σ : Type} [Primcodable β] [Primcodable σ] {l : α → List β} {p : α × β → Prop}

theorem computable_mem_lem_2 (hp : ComputablePred p) (hl : Computable l) : ComputablePred fun a => ∀ b ∈ l a, p (a, b) :=
  computable_mem_lem_4 (r := fun a b => p (a, b)) hp hl

theorem computable_eq_lem_272 [DecidablePred p] (hl : Computable l) (hp : ComputablePred p) :
    Computable fun a => (l a).filter fun b => p (a, b) := computable_eq_lem_38 hl (h := fun a b => decide (p (a, b))) hp.decide

theorem computable_eq_lem_996 {f : α × β → σ} (hl : Computable l) (hf : Computable f) :
    Computable fun a => (l a).map fun b => f (a, b) := map hl (h := fun a b => f (a, b)) hf

theorem computable_eq_lem_644 {f : α × β → List σ} (hl : Computable l) (hf : Computable f) :
    Computable fun a => (l a).flatMap fun b => f (a, b) := computable_eq_lem_28 hl (h := fun a b => f (a, b)) hf

end

@[fun_prop] theorem computable_eq_lem_850 (hr : Computable r) (hx : Computable x) (hy : Computable y) :
    Computable fun a => IsCombinatoricsGraphIffPred (r a) (x a) (y a) := computable_eq_lem_4 (core_arithmetic_eq_lem_300 hx (pow hr hy)) hr

theorem computable_eq_lem_194 (hg : Computable g) (hr : Computable r) :
    Computable fun a => List.range (r a ^ g a * r a ^ g a) := computable_eq_lem_14 (mul (pow hr hg) (pow hr hg))

variable (hg : Computable g) (hr : Computable r) (hs : Computable s) (hx : Computable x) (hy : Computable y)
include hg hr hs hx hy

theorem computable_exists_lem_14 {c q : α → ℕ} (hc : Computable c) (hq : Computable q) :
    ComputablePred fun a => ∃ t, lift (g a) (r a) (x a) = c a • (lift (g a) (s a) (y a) + q a • t) := by
  have k {u v : α → ℕ} (hu : Computable u) (core_arithmetic_eq_lem_15176 : Computable v) := computable_mem_lem_4 (r := fun a i => ((c a * q a : ℕ) : ℤ) ∣
    IsCombinatoricsGraphIffPred (r a) (u a) i - c a * IsCombinatoricsGraphIffPred (s a) (v a) i) (computable_dvd_lem (by fun_prop) (by fun_prop)) (computable_eq_lem_14 hg)
  refine (computable_eq_lem_1214 (k (core_arithmetic_eq_lem_300 hx (pow hr hg)) (core_arithmetic_eq_lem_300 hy (pow hs hg))) (k (computable_eq_lem_4 hx (pow hr hg)) (computable_eq_lem_4 hy (pow hs hg)))).of_eq
    fun a => ?_
  simp only [← linear_recurrence_iff_lem_36 (Equiv.refl (Fin (g a)))]
  simp [dvd_def, Classical.skolem, sub_eq_iff_eq_add', lift, Prod.ext_iff, funext_iff, mul_assoc]

theorem computable_eq_lem_1246 : Computable fun a => (lift (g a) (r a) (x a)).1 ⬝ᵥ (lift (g a) (s a) (y a)).2 -
    (lift (g a) (r a) (x a)).2 ⬝ᵥ (lift (g a) (s a) (y a)).1 := by
  have k {u v : α → ℕ} (hu : Computable u) (core_arithmetic_eq_lem_15176 : Computable v) :
      Computable fun a => ∑ i : Fin (g a), (IsCombinatoricsGraphIffPred (r a) (u a) i : ℤ) * IsCombinatoricsGraphIffPred (s a) (v a) i :=
    (computable_eq_lem_1210 (map (computable_eq_lem_14 hg) (h := fun a i => (IsCombinatoricsGraphIffPred (r a) (u a) i : ℤ) * IsCombinatoricsGraphIffPred (s a) (v a) i) (by fun_prop))).of_eq
      fun a => Finset.sum_range _
  exact computable_eq_lem_464 (k (core_arithmetic_eq_lem_300 hx (pow hr hg)) (computable_eq_lem_4 hy (pow hs hg))) (k (computable_eq_lem_4 hx (pow hr hg)) (core_arithmetic_eq_lem_300 hy (pow hs hg)))

end CoreArithmeticNs2522.ArtinGaloisNs50
