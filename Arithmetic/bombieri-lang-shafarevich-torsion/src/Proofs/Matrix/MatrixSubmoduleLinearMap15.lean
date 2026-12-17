import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly11
import Proofs.Galois.GaloisPolyAlgHomEq

namespace AuxNs4304.AuxNs255

open AuxNs2092.K Matrix SchemeGaloisNs aux_sym_9224.aux_sym_7783

def auxDef_227 (g r : ℕ) : aux_sym_6119 (Fin g) r ≃ Fin (r ^ g * r ^ g) :=
  (finFunctionFinEquiv.prodCongr finFunctionFinEquiv).trans finProdFinEquiv

def aux_sym_102 (r c i : ℕ) : ℕ := c / r ^ i % r

def lift (g r c : ℕ) : (Fin g → ℤ) × (Fin g → ℤ) := (fun i => aux_sym_102 r (c / r ^ g) i, fun i => aux_sym_102 r (c % r ^ g) i)

theorem aux_eq_lem_1175 {d m : ℕ} (μ : Fin d → Fin m) (j : Fin d) : aux_sym_102 m (finFunctionFinEquiv μ) j = μ j := by
  rw [aux_sym_102, ← finFunctionFinEquiv_symm_apply_val, Equiv.symm_apply_apply]

theorem aux_sym_1975 {g r : ℕ} (b : aux_sym_6119 (Fin g) r) : aux_sym_6445.up b = lift g r (auxDef_227 g r b) := by
  have := finProdFinEquiv.symm_apply_apply (finFunctionFinEquiv b.1, finFunctionFinEquiv b.2)
  have u : (auxDef_227 g r b : ℕ) / r ^ g = finFunctionFinEquiv b.1 := congrArg (·.1.1) this
  have v : (auxDef_227 g r b : ℕ) % r ^ g = finFunctionFinEquiv b.2 := congrArg (·.2.1) this
  simp only [lift, u, v, aux_eq_lem_1175, aux_sym_6445.up]

variable {ι A : Type} {t : ℕ} (e : ι ≃ Fin t)

theorem list_iff_lem_7 {p : ℕ → Prop} : (∀ b, p (e b)) ↔ ∀ c ∈ List.range t, p c :=
  (e.surjective.forall (p := fun c => p c)).symm.trans (by simp [Fin.forall_iff])

theorem list_iff_lem_3 {p : ℕ → Prop} : (∃ b, p (e b)) ↔ ∃ c ∈ List.range t, p c :=
  (e.surjective.exists (p := fun c => p c)).symm.trans (by simp [Fin.exists_iff])

theorem list_eq_lem_23 (f : ℕ → A) (d : A) (c : Fin t) : ((List.range t).map f).getD c d = f c := by simp

theorem aux_lem_25038 {B : Type} {l : List A} {ρ : A → B} {w : ι → B} (d : A) (h : ∀ b, ∃ a ∈ l, ρ a = w b) :
    ∃ u ∈ aux_sym_9224.AuxNs3469.aux_sym_6779 l t, (fun b => ρ (u.getD (e b) d)) = w := by
  choose f m o using h
  exact ⟨List.ofFn fun c => f (e.symm c),
    aux_sym_9224.AuxNs3469.iff_of_list_lem_9.2 ⟨List.length_ofFn, List.forall_mem_ofFn_iff.2 fun _ => m _⟩, funext fun b => by simp [o]⟩

noncomputable def aux_decl_158 (w : List aux_sym_4014) (b : ι) : aux_sym_4014 := w.getD (e b) 0

theorem submodule_lem_16 {v : Fin t → aux_sym_4014} {S : Set (List aux_sym_4014)} :
    v ∘ e ∈ Submodule.span aux_sym_4014 (aux_decl_158 e '' S) ↔ v ∈ Submodule.span aux_sym_4014 (aux_decl_546 t '' S) := by
  rw [← Submodule.apply_mem_span_image_iff_mem_span (f := (LinearEquiv.funCongrLeft aux_sym_4014 aux_sym_4014 e).toLinearMap)
    (LinearEquiv.injective _), Set.image_image]
  rfl

theorem submodule_iff_of_list_lem [Fintype ι] {L : List (List aux_sym_4014)} {S : Set (List aux_sym_4014)} :
    (∀ v, (∀ r ∈ L, v ⬝ᵥ aux_decl_158 e r = 0) ↔ v ∈ Submodule.span aux_sym_4014 (aux_decl_158 e '' S)) ↔
      ∀ v, (∀ r ∈ L, v ⬝ᵥ aux_decl_546 t r = 0) ↔ v ∈ Submodule.span aux_sym_4014 (aux_decl_546 t '' S) :=
  (e.injective.surjective_comp_right).forall.trans (forall_congr' fun v => iff_congr
    (forall₂_congr fun r _ => Eq.congr_left (comp_equiv_dotProduct_comp_equiv v (aux_decl_546 t r) e)) (submodule_lem_16 e))

variable {α : Type} [Primcodable α] {g r s x y : α → ℕ}

section
variable {β σ : Type} [Primcodable β] [Primcodable σ] {l : α → List β} {p : α × β → Prop}

theorem mem_of_computable_lem (hp : ComputablePred p) (hl : Computable l) : ComputablePred fun a => ∀ b ∈ l a, p (a, b) :=
  mem_of_computable_list_lem (r := fun a b => p (a, b)) hp hl

theorem computable_lem_159 [DecidablePred p] (hl : Computable l) (hp : ComputablePred p) :
    Computable fun a => (l a).filter fun b => p (a, b) := aux_lem_469 hl (h := fun a b => decide (p (a, b))) hp.decide

theorem aux_lem_24640 {f : α × β → σ} (hl : Computable l) (hf : Computable f) :
    Computable fun a => (l a).map fun b => f (a, b) := map hl (h := fun a b => f (a, b)) hf

theorem computable_of_list_lem_22 {f : α × β → List σ} (hl : Computable l) (hf : Computable f) :
    Computable fun a => (l a).flatMap fun b => f (a, b) := computable_of_list_lem hl (h := fun a b => f (a, b)) hf

end

@[fun_prop] theorem computable_lem_545 (hr : Computable r) (hx : Computable x) (hy : Computable y) :
    Computable fun a => aux_sym_102 (r a) (x a) (y a) := aux_lem_87 (aux_decl_448 hx (pow hr hy)) hr

theorem computable_list_lem_3 (hg : Computable g) (hr : Computable r) :
    Computable fun a => List.range (r a ^ g a * r a ^ g a) := aux_lem_230 (mul (pow hr hg) (pow hr hg))

variable (hg : Computable g) (hr : Computable r) (hs : Computable s) (hx : Computable x) (hy : Computable y)
include hg hr hs hx hy

theorem eq_of_computable_lem_4 {c q : α → ℕ} (hc : Computable c) (hq : Computable q) :
    ComputablePred fun a => ∃ t, lift (g a) (r a) (x a) = c a • (lift (g a) (s a) (y a) + q a • t) := by
  have k {u v : α → ℕ} (hu : Computable u) (aux_sym_6589 : Computable v) := mem_of_computable_list_lem (r := fun a i => ((c a * q a : ℕ) : ℤ) ∣
    aux_sym_102 (r a) (u a) i - c a * aux_sym_102 (s a) (v a) i) (of_computable_lem_45 (by fun_prop) (by fun_prop)) (aux_lem_230 hg)
  refine (aux_lem_30575 (k (aux_decl_448 hx (pow hr hg)) (aux_decl_448 hy (pow hs hg))) (k (aux_lem_87 hx (pow hr hg)) (aux_lem_87 hy (pow hs hg)))).of_eq
    fun a => ?_
  simp only [← list_iff_lem_7 (Equiv.refl (Fin (g a)))]
  simp [dvd_def, Classical.skolem, sub_eq_iff_eq_add', lift, Prod.ext_iff, funext_iff, mul_assoc]

theorem computable_lem_821 : Computable fun a => (lift (g a) (r a) (x a)).1 ⬝ᵥ (lift (g a) (s a) (y a)).2 -
    (lift (g a) (r a) (x a)).2 ⬝ᵥ (lift (g a) (s a) (y a)).1 := by
  have k {u v : α → ℕ} (hu : Computable u) (aux_sym_6589 : Computable v) :
      Computable fun a => ∑ i : Fin (g a), (aux_sym_102 (r a) (u a) i : ℤ) * aux_sym_102 (s a) (v a) i :=
    (computable_sum_of_list_lem_3 (map (aux_lem_230 hg) (h := fun a i => (aux_sym_102 (r a) (u a) i : ℤ) * aux_sym_102 (s a) (v a) i) (by fun_prop))).of_eq
      fun a => Finset.sum_range _
  exact aux_decl_640 (k (aux_decl_448 hx (pow hr hg)) (aux_lem_87 hy (pow hs hg))) (k (aux_lem_87 hx (pow hr hg)) (aux_decl_448 hy (pow hs hg)))

end AuxNs4304.AuxNs255
