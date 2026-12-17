module

public import Proofs.Integration.IntegralLogFinset
import Proofs.Euclidean.EuclideanDistFinset5
import Proofs.Finset.LogFinsetCardEq11

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65
open Flat (aux_sym_9435)
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

section auxDef_8697
variable {A : Type} [Fintype A]

private theorem aux_ne_zero_lem_237 [Nonempty A] {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) :
    auxDef_8697 T A ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hT
  refine Function.ne_iff.2 ⟨fun p => x p.1, ?_⟩
  simpa [LogFinsetNs.aux_eq_lem_309 T (Classical.arbitrary A)] using hx

private theorem aux_eq_lem_7585 [Nonempty A] (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) :
    auxDef_8697 (aux_sym_6806 S T) A = aux_sym_6806 (auxDef_8697 S A) (auxDef_8697 T A) := by
  funext z
  obtain ⟨a₀⟩ := ‹Nonempty A›
  simp only [aux_sym_6806, LogFinsetNs.aux_eq_lem_309 _ a₀]
  split_ifs <;> first | rfl | (simp only [Prod.ext_iff, forall_and] at *; tauto) | simp

private theorem aux_eq_lem_10255 [Nonempty A] (n : ℕ) (T : (∀ v, X v) → ℚ) :
    auxDef_8697 (aux_sym_9569 n T) A = aux_sym_9569 n (auxDef_8697 T A) := by
  funext z
  obtain ⟨a₀⟩ := ‹Nonempty A›
  simp only [aux_sym_9569, LogFinsetNs.aux_eq_lem_309 _ a₀]
  split_ifs with h
  · exact prod_congr rfl fun i _ => (if_pos fun v a => congrFun (h v a) i).symm
  · push_neg at h
    obtain ⟨v, a, hva⟩ := h
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hva
    exact (prod_eq_zero (mem_univ i) (if_neg fun h' => hi (h' v a))).symm

end auxDef_8697

theorem AuxNs3422.aux_sym_6806 {G : Flat} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {y : V → AuxNs119} {c c' : ℝ}
    (hS : S ≠ 0) (hT : T ≠ 0) (h : AuxNs3422 G S y c) (h' : AuxNs3422 G T y c') :
    AuxNs3422 G (aux_sym_6806 S T) y (c + c') := by
  intro A _ _ _ k
  rw [aux_eq_lem_7585, G.mul _ _ _ hS hT, G.mul _ _ _ (aux_ne_zero_lem_237 hS) (aux_ne_zero_lem_237 hT)]
  linarith [h A k, h' A k]

theorem AuxNs3422.aux_sym_9569 {G : Flat} {T : (∀ v, X v) → ℚ} {y : V → AuxNs119} {c : ℝ} (hT : T ≠ 0)
    (h : AuxNs3422 G T y c) (n : ℕ) : AuxNs3422 G (aux_sym_9569 n T) y (n * c) := by
  intro A _ _ _ k
  rw [aux_eq_lem_10255, G.pow, G.pow]
  linarith [mul_le_mul_of_nonneg_left (h A k) (Nat.cast_nonneg (α := ℝ) n)]

theorem log_card_of_finset_lem (G : Flat) {M : Type} [Fintype M] [DecidableEq M] [Nonempty M]
    {S : Finset V} (hS : S.Nonempty) (y : V → AuxNs119) :
    AuxNs3422 G (finset_aux (A := M) S) y ((1 + #Sᶜ) * Real.log (Fintype.card M)) := by
  intro A _ _ _ k
  obtain ⟨a₀⟩ := ‹Nonempty A›
  let D : Option (Sᶜ : Finset V) → Finset V := fun i => i.elim S fun v => {v.1}
  let idx : V → Option (Sᶜ : Finset V) := fun v =>
    if aux_sym_6589 : v ∈ S then none else some ⟨v, mem_compl.2 aux_sym_6589⟩
  have aux_sym_7472 : ∀ v ∈ S, idx v = none := fun v aux_sym_6589 => dif_pos aux_sym_6589
  have hout : ∀ v (aux_sym_6589 : v ∉ S), idx v = some ⟨v, mem_compl.2 aux_sym_6589⟩ := fun v aux_sym_6589 => dif_neg aux_sym_6589
  have hm : ∀ v (a : A), (v, a) ∈ D (idx v) ×ˢ univ := fun v a => mem_product.2 ⟨by
    by_cases aux_sym_6589 : v ∈ S
    · rwa [aux_sym_7472 v aux_sym_6589]
    · rw [hout v aux_sym_6589]; exact mem_singleton_self _, mem_univ _⟩
  have hD : ∀ i, (D i).Nonempty := fun i => i.rec hS fun _ => singleton_nonempty _
  have hres : AuxNs451 (aux_decl_529 fun i => finset_aux (A := M) (D i ×ˢ (univ : Finset A)))
      (auxDef_8697 (finset_aux (A := M) S) A) := by
    refine AuxNs451.sub' (fun p w => w (idx p.1)) fun x => ?_
    rw [aux_decl_529, LogFinsetNs.aux_eq_lem_309 _ a₀]
    simp only [finset_aux]
    split_ifs with hP hQ
    · refine prod_eq_one fun i _ => if_pos ?_
      rcases i with _ | v
      · rintro ⟨u, a⟩ hu ⟨w, b⟩ hw
        have hu' : u ∈ S := (mem_product.1 hu).1
        have hw' : w ∈ S := (mem_product.1 hw).1
        have e := (hP u a).trans ((hQ u hu' w hw').trans (hP w b).symm)
        rwa [aux_sym_7472 u hu', aux_sym_7472 w hw'] at e
      · rintro ⟨u, a⟩ hu ⟨w, b⟩ hw
        obtain rfl : u = v.1 := mem_singleton.1 (mem_product.1 hu).1
        obtain rfl : w = v.1 := mem_singleton.1 (mem_product.1 hw).1
        have e := (hP v.1 a).trans (hP v.1 b).symm
        rwa [hout v.1 (mem_compl.1 v.2)] at e
    · refine prod_eq_zero (mem_univ none) (if_neg fun h => hQ fun u hu w hw => ?_)
      rw [aux_sym_7472 u hu, aux_sym_7472 w hw]
      exact h (u, a₀) (mem_product.2 ⟨hu, mem_univ _⟩) (w, a₀) (mem_product.2 ⟨hw, mem_univ _⟩)
    · push_neg at hP
      obtain ⟨v, a, hva⟩ := hP
      exact prod_eq_zero (mem_univ (idx v)) (if_neg fun h => hva (h _ (hm v a) _ (hm v a₀)))
  have hk : AuxNs439.aux_sym_10069 k (univ : Finset A) = aux_sym_9435 k := by simp [AuxNs439.aux_sym_10069, aux_eq_lem_11216]
  have h_step_8435 : ∀ i, G.val (aux_sym_2072 (finset_aux (A := M) (D i ×ˢ (univ : Finset A)))
      fun p : V × A => y p.1 + k p.2) =
        (AuxNs439.aux_sym_10069 y (D i) + aux_sym_9435 k) * Real.log (Fintype.card M) :=
    fun i => by
      rw [G.log_card_eq_of_finset_lem_3, AuxNs439.eq_of_finset_lem_57 G (fun p : V × A => y p.1 + k p.2)
        ((hD i).product univ_nonempty),
        AuxNs439.eq_of_finset_lem_223 y k (hD i) univ_nonempty, hk]
  have hle := G.aux_sym_81 hres fun p : V × A => y p.1 + k p.2
  rw [G.aux_decl_529 _ (fun i => ne_zero_of_finset_lem_31 _) _, Fintype.sum_option] at hle
  simp only [h_step_8435] at hle
  simp only [D, Option.elim, AuxNs439.aux_sym_10069, coe_singleton, Set.image_singleton, aux_eq_zero_lem_1794,
    zero_add, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul] at hle
  rw [G.log_card_eq_of_finset_lem_3, AuxNs439.eq_of_finset_lem_57 G y hS, AuxNs439.aux_sym_10069]
  linarith

theorem AuxNs3422.aux_sym_383 {G : Flat} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {y : V → AuxNs119} {c : ℝ}
    (e : ∀ v, Y v → X v) (he : ∀ v, Function.Injective (e v))
    (h : ∀ z, S (fun v => e v (z v)) = T z)
    (h0 : ∀ x, S x ≠ 0 → ∀ v, x v ∈ Set.range (e v)) : AuxNs3422 G S y c ↔ AuxNs3422 G T y c := by
  have hE : AuxNs2333 S T := ⟨AuxNs2818.aux_sym_383 e he h h0, AuxNs2818.sub' e fun z => (h z).symm⟩
  have hA : ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A],
      AuxNs2333 (auxDef_8697 S A) (auxDef_8697 T A) := by
    intro A _ _ _
    obtain ⟨a₀⟩ := ‹Nonempty A›
    have h' : ∀ z, auxDef_8697 S A (fun p => e p.1 (z p)) = auxDef_8697 T A z := fun z => by
      rw [LogFinsetNs.aux_eq_lem_309 _ a₀, LogFinsetNs.aux_eq_lem_309 _ a₀, h]
      exact AuxNs439.aux_lem_8135 (forall_congr' fun v => forall_congr' fun _ => (he v).eq_iff)
    have h_step_51736 : ∀ x, auxDef_8697 S A x ≠ 0 → ∀ p, x p ∈ Set.range (e p.1) := by
      rintro x hx ⟨v, a⟩
      rw [LogFinsetNs.aux_eq_lem_309 _ a₀] at hx
      split_ifs at hx with hc
      · exact hc v a ▸ h0 _ hx v
      · exact (hx rfl).elim
    exact ⟨AuxNs2818.aux_sym_383 (fun p => e p.1) (fun p => he p.1) h' h_step_51736,
      AuxNs2818.sub' (fun p => e p.1) fun z => (h' z).symm⟩
  exact forall_congr' fun A => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun k => by rw [G.congr hE, G.congr (hA A)]

section chain
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]
variable {T : (∀ v, X v) → ℚ} {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ]
  {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

theorem AuxNs3525.aux_le_lem_7014 (h : AuxNs3525 T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 1 ≤ L) :
    G.val (aux_sym_2072 T (aux_sym_9918 ξ L)) ≤ (L - 1) * logDef_80 T (.inl true) + logDef_80 T (.inl false) +
      integralISupDef T ξ + logDef_80 T (.inl false) * Y ^ 2 / 4 :=
  AuxNs439.aux_le_lem_4440 h G hL

theorem AuxNs3525.aux_sym_8070 (h : AuxNs3525 T ξ Y Γ ρ) {L D δ Q : ℝ} (hL : 2 ≤ L) (hD : 0 ≤ D)
    (hδ : 0 ≤ δ) (h_step_8510 : logDef_80 T (.inl false) ≤ logDef_80 T (.inl true) + δ)
    (hQ : ∀ s, logDef_80 T (.inl s) * Y ^ 2 ≤ Q) :
    AuxNs5263 T (aux_sym_9918 ξ L) (L * logDef_80 T (.inl true) + integralISupDef T ξ - D)
      (logDef_80 T (.inl true) - 4 * (D + δ + Q) / L) :=
  fun G hf => AuxNs439.aux_lem_22993 h G hL h_step_8510 hQ hf hD hδ
end chain

end aux_sym_4249.AuxNs65
