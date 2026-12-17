module

public import Proofs.Finset.FinsetCardOption30

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs5553
open Finset aux_sym_10366 Classical
open W (F)
open Comp (aux_sym_9419)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w : ℕ} {γ : ℝ} {J AuxStruct224 T T' : Type} [Fintype J] [Fintype AuxStruct224] [Fintype T] [Fintype T']
  {A : AuxNs4452 x w} (aux_sym_9593 : auxDef_8004 J AuxStruct224 T x w) (aux_sym_4369 : AuxStruct224 ↪ T) (em : aux_sym_7954 x ↪ Fin w) (e : (Option (aux_sym_5734 x) ⊕ aux_sym_2821 x) ⊕ T ↪ T')

def auxDef_10737 : Prop := ∀ (κ : Fin (x + 2)) (c : J × (Bool ⊕ AuxStruct224) → F), aux_sym_1152 (fun j k => c (j, k)) →
  ∃ ρ : J × Bool × Bool → F, ∀ z y, aux_sym_9593 κ (Sum.elim (Sum.elim c z) y) * aux_sym_7730 y ≠ 0 →
    ∀ r : J × Bool × Bool, y ((r.1, .inl r.2), .inl (.inl false)) = ρ r

def aux_sym_4593 (m : J → aux_sym_7954 x → F) (θ : J → aux_sym_5734 x × Fin w → F) (σ : J × AuxStruct242 x w → F) (f : Bool × aux_sym_6424 J x → F) : AuxNs76 J x w → F :=
  Sum.elim (fun q => Sum.elim (Sum.elim (m q.1) (θ q.1)) (fun k => σ (q.1, k)) q.2) f
def aux_sym_9385 (Y : aux_sym_2821 x → aux_sym_5465 J T x w → F) (f : Bool × aux_sym_6424 J x → F) : aux_sym_10 J T x w → F := Sum.elim (fun q => Y q.1 q.2) f

lemma sum_eq_lem_566 (G : (AuxNs76 J x w → F) → aux_sym_7418) : ∑ a, G a = ∑ m, ∑ σ, ∑ θ, ∑ f, G (aux_sym_4593 m θ σ f) := by
  rw [aux_sym_10983]
  refine (sum_eq_lem_59 fun v : J → aux_sym_604 x w ⊕ AuxStruct242 x w → F => ∑ f, G (Sum.elim (fun q => v q.1 q.2) f)).trans ?_
  rw [sum_eq_lem_218, sum_eq_lem_218]
  refine sum_congr rfl fun m _ => sum_comm.trans ?_
  exact (sum_eq_lem_59 fun σ : J → AuxStruct242 x w → F => ∑ θ, ∑ f, G (aux_sym_4593 m θ (fun q => σ q.1 q.2) f)).symm
lemma sum_eq_lem_441 (G : (aux_sym_10 J T x w → F) → aux_sym_7418) : ∑ a, G a = ∑ Y, ∑ f, G (aux_sym_9385 Y f) := by
  rw [aux_sym_10983]
  exact sum_eq_lem_59 fun Y : aux_sym_2821 x → aux_sym_5465 J T x w → F => ∑ f, G (aux_sym_9385 Y f)

lemma aux_lem_17448 (h1 : AuxNs2836 A) (z : aux_sym_1357 J AuxStruct224 T x w → F) : aux_sym_2217 A aux_sym_9593 z * aux_sym_7730 (aux_sym_74 aux_sym_4369 em e z) =
    aux_sym_294 ((fun q => z (.inr (.inr q))) = aux_sym_4594 fun κ k => z (.inr (.inl (κ, k)))) *
    (aux_sym_7427 (fun k => z (.inl (.inl k))) (fun k => z (.inl (.inr k))) *
    (aux_sym_294 (aux_sym_1152 (fun j k => z (.inl (.inl (.inl (j, .inl k))))) ∧ ∀ j, (fun k => z (.inl (.inr (.inl (j, .inl k))))) =
        fun k => z (.inl (.inr (.inl (aux_sym_8561 (fun j k => z (.inl (.inl (.inl (j, .inl k))))) j, .inl k))))) *
      AuxNs3026 A (fun j k => z (.inl (.inl (.inl (j, .inl k))))) (fun j k => z (.inl (.inl (.inl (j, .inr k)))))
        (fun j q => z (.inl (.inl (.inr (q.1, j, q.2))))) (fun j k => z (.inl (.inr (.inl (j, .inl k)))))
        (fun j k => z (.inl (.inr (.inl (j, .inr k))))) *
      ∏ κ, aux_sym_79 aux_sym_9593 (fun j k => z (.inl (.inl (.inl (j, .inl k))))) (fun j k => z (.inl (.inr (.inl (j, .inl (.inl k))))))
        (fun j k => z (.inl (.inr (.inl (j, .inr k))))) κ (fun k => z (.inr (.inl (κ, k)))) *
        aux_sym_7730 fun k => z (.inr (.inl (κ, k))))) := by
  rw [aux_sym_2217, aux_eq_lem_8501, mul_assoc, mul_assoc, prod_eq_lem_15 aux_sym_9593 aux_sym_4369 em h1]

structure aux_sym_4546 (c : J → Bool ⊕ AuxStruct224 → F) (m : J → aux_sym_7954 x → F) (Y : aux_sym_2821 x → aux_sym_5465 J T x w → F) (f₁ f₂ : Bool × aux_sym_6424 J x → F) :
    Prop where
  aux_sym_10892 : aux_sym_1152 c
  ok : ∀ j, auxDef_4127 (c j (.inl true)) (m j)
  eq : ∀ j, m j = m (aux_sym_8561 c j)
  one : f₁ = aux_sym_8685 c m
  two : f₂ = aux_sym_4594 Y
  tr : ∃ σ, ∀ κ, aux_sym_79 aux_sym_9593 c m σ κ (Y κ) * aux_sym_7730 (Y κ) ≠ 0

lemma aux_lem_30546 (h1 : AuxNs2836 A) {z : aux_sym_1357 J AuxStruct224 T x w → F} (h : aux_sym_2217 A aux_sym_9593 z * aux_sym_7730 (aux_sym_74 aux_sym_4369 em e z) ≠ 0) :
    aux_sym_4546 aux_sym_9593 (fun j k => z (.inl (.inl (.inl (j, .inl k))))) (fun j k => z (.inl (.inr (.inl (j, .inl (.inl k))))))
      (fun κ k => z (.inr (.inl (κ, k)))) (fun q => z (.inl (.inr (.inr q)))) fun q => z (.inr (.inr q)) := by
  simp only [aux_lem_17448 aux_sym_9593 aux_sym_4369 em e h1, mul_ne_zero_iff] at h
  obtain ⟨a, b, ⟨c, d⟩, f⟩ := h
  exact ⟨(aux_lem_23864 c).1, fun j => (aux_eq_zero_lem_74 h1 d j).1, fun j => funext fun k => congrFun ((aux_lem_23864 c).2 j) (.inl k),
    aux_lem_23864 b, aux_lem_23864 a, _, fun κ => prod_ne_zero_iff.1 f κ (mem_univ _)⟩

lemma aux_sym_4546.aux_eq_lem_1989 (h4 : auxDef_10737 aux_sym_9593) {c : J → Bool ⊕ AuxStruct224 → F} {m : J → aux_sym_7954 x → F} {Y Y' : aux_sym_2821 x → aux_sym_5465 J T x w → F}
    {f₁ f₂} (h : aux_sym_4546 aux_sym_9593 c m Y f₁ f₂) {σ} (h' : ∀ κ, AuxNs5553.aux_sym_79 aux_sym_9593 c m σ κ (Y' κ) * aux_sym_7730 (Y' κ) ≠ 0)
    (a : ∀ κ j, Y' κ (j, .inl (.inl true)) = Y κ (j, .inl (.inl true))) : f₂ = aux_sym_4594 Y' := by
  obtain ⟨σ₀, h₀⟩ := h.tr
  rw [h.two]
  ext ⟨b, j | ⟨κ, j, s⟩⟩
  · rfl
  obtain ⟨ρ, hρ⟩ := h4 κ.2 _ (aux_iff_lem_487 (L := Unit) (aux_lem_11034 c h.aux_sym_10892) h.ok h.eq κ).1
  exact congrArg₂ (· * ·) (a ..).symm ((hρ _ _ (h₀ κ) (j, s, b)).trans (hρ _ _ (h' κ) (j, s, b)).symm)

lemma sum_eq_lem_409 (h1 : AuxNs2836 A) (h4 : auxDef_10737 aux_sym_9593) {z₀ : aux_sym_1357 J AuxStruct224 T x w → F} (h : aux_sym_2217 A aux_sym_9593 z₀ * aux_sym_7730 (aux_sym_74 aux_sym_4369 em e z₀) ≠ 0)
    (z : auxDef_861 J AuxStruct224 x w → F) :
    ∑ a₁, ∑ a₂, aux_sym_294 ((fun q => Sum.elim (Sum.elim z a₁) a₂ (auxDef_2628 q)) = fun q => z₀ (auxDef_2628 q)) *
      (aux_sym_2217 A aux_sym_9593 (Sum.elim (Sum.elim z a₁) a₂) * aux_sym_7730 (aux_sym_74 aux_sym_4369 em e (Sum.elim (Sum.elim z a₁) a₂))) =
    aux_sym_294 ((fun j k => z (.inl (j, .inl k))) = fun j k => z₀ (.inl (.inl (.inl (j, .inl k))))) *
      Core A aux_sym_9593 (fun j k => z₀ (.inl (.inl (.inl (j, .inl k)))))
        (fun j k => z₀ (.inl (.inr (.inl (j, .inl (.inl k))))))
        (fun κ j => z₀ (.inr (.inl (κ, j, .inl (.inl true))))) z := by
  have L := aux_lem_30546 aux_sym_9593 aux_sym_4369 em e h1 h
  have nm : ∀ m θ σ f₁ (Y : aux_sym_2821 x → aux_sym_5465 J T x w → F) f₂,
      ((fun q => Sum.elim (Sum.elim z (aux_sym_4593 m θ σ f₁)) (aux_sym_9385 Y f₂) (auxDef_2628 q)) = fun q => z₀ (auxDef_2628 q)) ↔
      (f₂ = fun q => z₀ (.inr (.inr q))) ∧ (f₁ = fun q => z₀ (.inl (.inr (.inr q)))) ∧
      (m = fun j k => z₀ (.inl (.inr (.inl (j, .inl (.inl k)))))) ∧
      ((fun j k => z (.inl (j, .inl k))) = fun j k => z₀ (.inl (.inl (.inl (j, .inl k))))) ∧
      ∀ κ j, Y κ (j, .inl (.inl true)) = z₀ (.inr (.inl (κ, j, .inl (.inl true)))) := fun m θ σ f₁ Y f₂ => by
    simp only [funext_iff, Sum.forall (α := _ ⊕ J × aux_sym_7954 x), Sum.forall (α := J × _), Sum.forall (α := aux_sym_2821 x × _),
      Sum.forall (α := Bool × aux_sym_6424 J x), Prod.forall (α := J), Prod.forall (α := aux_sym_2821 x), auxDef_2628, aux_sym_4593, aux_sym_9385, Sum.elim_inl,
      Sum.elim_inr]
    tauto
  simp only [sum_eq_lem_566, sum_eq_lem_441, nm]
  simp only [aux_lem_17448 aux_sym_9593 aux_sym_4369 em e h1, Sum.elim_inl, Sum.elim_inr, aux_sym_4593, aux_sym_9385, aux_sym_7427]
  generalize (fun j k => z₀ (.inl (.inl (.inl (j, .inl k))))) = c at L ⊢
  generalize (fun j k => z₀ (.inl (.inr (.inl (j, .inl (.inl k)))))) = m at L ⊢
  generalize (fun q => z₀ (.inl (.inr (.inr q)))) = f₁ at L ⊢
  generalize (fun q => z₀ (.inr (.inr q))) = f₂ at L ⊢
  by_cases hc : (fun j k => z (.inl (j, .inl k))) = c
  swap
  · simp only [hc, false_and, and_false, aux_eq_zero_lem_1899, zero_mul, sum_const_zero]
  simp only [hc, ← aux_eq_lem_2442, mul_assoc, ← mul_sum, sum_eq_lem_921, aux_eq_lem_14101, one_mul, Core]
  refine sum_congr rfl fun σ _ => ?_
  rw [← sum_prod_eq_lem_34, sum_mul_sum]
  refine sum_congr rfl fun θ _ => sum_congr rfl fun Y _ => ?_
  have e1 : (∀ j, Sum.elim (m j) (θ j) = Sum.elim (m (aux_sym_8561 c j)) (θ (aux_sym_8561 c j))) ↔ ∀ j, θ j = θ (aux_sym_8561 c j) :=
    forall_congr' fun j => Sum.elim_eq_iff.trans (and_iff_right (L.eq j))
  rw [prod_mul_distrib (f := fun _ => aux_sym_294 _), prod_eq_lem_128, aux_eq_lem_2840 L.one, aux_eq_lem_2840 L.aux_sym_10892, aux_eq_lem_4920 e1]
  by_cases a : ∀ κ j, Y κ (j, .inl (.inl true)) = z₀ (.inr (.inl (κ, j, .inl (.inl true))))
  swap
  · simp only [aux_sym_7818 a, zero_mul, mul_zero]
  by_cases n : ∏ κ, aux_sym_79 aux_sym_9593 c m (fun j k => σ (j, k)) κ (Y κ) * aux_sym_7730 (Y κ) = 0
  · simp only [n, mul_zero]
  rw [aux_eq_lem_2840 (L.aux_eq_lem_1989 aux_sym_9593 h4 (fun κ => prod_ne_zero_iff.1 n κ (mem_univ _)) a)]
  ring

lemma card_sum_eq_lem_20 (h0 : AuxNs5469 A) (h1 : AuxNs2836 A) (h2 : sumProdDef_12 A) (h3 : sumDef_43 aux_sym_9593 γ) (h4 : auxDef_10737 aux_sym_9593) (ν : AuxStruct196 J AuxStruct224 x → F)
    (h : Bool) : AuxNs200 (Sum.elim (fun _ => false) fun q : Bool × J × aux_sym_5109 x w => q.1 == h)
      (card J * (x * w) + 3 * card J * w + (x + 2) * γ + ∑ κ, aux_sym_5421 x w fun j => ν (.inr (.inl ((h, κ), j))))
      fun z : auxDef_861 J AuxStruct224 x w → F => ∑ a₁, ∑ a₂, aux_sym_294 ((fun q => Sum.elim (Sum.elim z a₁) a₂ (auxDef_2628 q)) = ν) *
        (aux_sym_2217 A aux_sym_9593 (Sum.elim (Sum.elim z a₁) a₂) * aux_sym_7730 (aux_sym_74 aux_sym_4369 em e (Sum.elim (Sum.elim z a₁) a₂))) := by
  by_cases n : ∃ z₀ : aux_sym_1357 J AuxStruct224 T x w → F, (fun q => z₀ (auxDef_2628 q)) = ν ∧ aux_sym_2217 A aux_sym_9593 z₀ * aux_sym_7730 (aux_sym_74 aux_sym_4369 em e z₀) ≠ 0
  swap
  · refine AuxNs200.aux_sym_256.congr fun z => sum_eq_zero fun a₁ _ => sum_eq_zero fun a₂ _ => by_contra fun o => ?_
    exact n ⟨_, aux_lem_23864 (left_ne_zero_of_mul o), right_ne_zero_of_mul o⟩
  obtain ⟨z₀, rfl, n⟩ := n
  have L := aux_lem_30546 aux_sym_9593 aux_sym_4369 em e h1 n
  have loc : AuxNs200 (Sum.elim (fun _ => false) fun q : Bool × J × aux_sym_5109 x w => q.1 == h) 0 fun z : auxDef_861 J AuxStruct224 x w → F =>
      aux_sym_294 ((fun j k => z (.inl (j, .inl k))) = fun j k => z₀ (.inl (.inl (.inl (j, .inl k))))) :=
    AuxNs200.aux_decl_367 false fun y y' o => by simp only [fun i => o (.inl i) rfl]
  exact ((loc.mul (card_sum_lem_11 h0 h2 h3 L.aux_sym_10892 L.ok L.eq (fun κ j => z₀ (.inr (.inl (κ, j, .inl (.inl true))))) h)).mono
    (zero_add _).le).congr (sum_eq_lem_409 aux_sym_9593 aux_sym_4369 em e h1 h4 n)

end
end aux_sym_4249.AuxNs385.AuxNs5553
