module

public import Proofs.Integration.IntegralLogFinset
import Proofs.Euclidean.EuclideanDistFinset2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65
open Flat (aux_sym_9435)
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

section auxDef_8697
variable {A : Type} [Fintype A]

open Classical in
private theorem aux_eq_lem_309 (T : (∀ v, X v) → ℚ) (a₀ : A) (z : ∀ p : V × A, X p.1) :
    auxDef_8697 T A z = if ∀ v a, z (v, a) = z (v, a₀) then T fun v => z (v, a₀) else 0 := by
  rw [auxDef_8697, sum_eq_single fun v => z (v, a₀)]
  · exact AuxNs439.aux_lem_8135 Prod.forall
  · exact fun x _ hx => ite_eq_right fun hz => hx (funext fun v => (hz (v, a₀)).symm)
  · simp

private theorem aux_ne_zero_lem_237 [Nonempty A] {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) : auxDef_8697 T A ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hT
  refine Function.ne_iff.2 ⟨fun p => x p.1, ?_⟩
  simpa [aux_eq_lem_309 T (Classical.arbitrary A)] using hx

private theorem aux_eq_lem_7585 [Nonempty A] (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) :
    auxDef_8697 (aux_sym_6806 S T) A = aux_sym_6806 (auxDef_8697 S A) (auxDef_8697 T A) := by
  funext z
  simp only [aux_sym_6806, aux_eq_lem_309 _ (Classical.arbitrary A), ite_zero_mul_ite_zero]
  exact AuxNs439.aux_lem_8135 ⟨fun h => ⟨fun v a => congrArg Prod.fst (h v a), fun v a => congrArg Prod.snd (h v a)⟩,
    fun h v a => Prod.ext (h.1 v a) (h.2 v a)⟩

private theorem aux_eq_lem_10255 [Nonempty A] (n : ℕ) (T : (∀ v, X v) → ℚ) : auxDef_8697 (aux_sym_9569 n T) A = aux_sym_9569 n (auxDef_8697 T A) := by
  funext z
  simp only [aux_sym_9569, aux_eq_lem_309 _ (Classical.arbitrary A), prod_ite_zero]
  exact AuxNs439.aux_lem_8135 ⟨fun h i _ v a => congrFun (h v a) i, fun h v a => funext fun i => h i (mem_univ i) v a⟩

end auxDef_8697

private theorem prod_eq_lem_5 {ι : Type} [Fintype ι] {p : ι → Prop} {_ : DecidablePred p} {q : Prop}
    {_ : Decidable q} (h : (∀ i, p i) ↔ q) : (∏ i, if p i then (1 : ℚ) else 0) = if q then 1 else 0 :=
  Fintype.prod_boole.trans (AuxNs439.aux_lem_8135 h)

theorem AuxNs3422.aux_sym_6806 {G : Flat} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {y : V → AuxNs119} {c c' : ℝ} (hS : S ≠ 0)
    (hT : T ≠ 0) (h : AuxNs3422 G S y c) (h' : AuxNs3422 G T y c') : AuxNs3422 G (aux_sym_6806 S T) y (c + c') := by
  intro A _ _ _ k
  rw [aux_eq_lem_7585, G.mul _ _ _ hS hT, G.mul _ _ _ (aux_ne_zero_lem_237 hS) (aux_ne_zero_lem_237 hT)]
  linarith [h A k, h' A k]

theorem AuxNs3422.aux_sym_9569 {G : Flat} {T : (∀ v, X v) → ℚ} {y : V → AuxNs119} {c : ℝ} (hT : T ≠ 0) (h : AuxNs3422 G T y c)
    (n : ℕ) : AuxNs3422 G (aux_sym_9569 n T) y (n * c) := by
  have _ := hT
  intro A _ _ _ k
  rw [aux_eq_lem_10255, G.pow, G.pow]
  linarith [mul_le_mul_of_nonneg_left (h A k) n.cast_nonneg]

theorem log_card_of_finset_lem (G : Flat) {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] {S : Finset V}
    (hS : S.Nonempty) (y : V → AuxNs119) :
    AuxNs3422 G (finset_aux (A := M) S) y ((1 + #Sᶜ) * Real.log (Fintype.card M)) := by
  intro A _ _ _ k
  let D : Option ↥Sᶜ → Finset V := fun i => i.elim S fun v => {v.1}
  have hD : ∀ i, (D i).Nonempty := by rintro (_ | v); exacts [hS, singleton_nonempty _]
  let idx : V → Option ↥Sᶜ := fun v => if aux_sym_6589 : v ∈ S then none else some ⟨v, mem_compl.2 aux_sym_6589⟩
  have hidx : ∀ i v, v ∈ D i ↔ idx v = i := by
    rintro (_ | u) v <;> by_cases aux_sym_6589 : v ∈ S <;> simp [D, idx, aux_sym_6589, Subtype.ext_iff]
    exact fun h => mem_compl.1 u.2 (h ▸ aux_sym_6589)
  have block : ∀ i, G.val (aux_sym_2072 (finset_aux (A := M) (D i ×ˢ univ)) fun p : V × A => y p.1 + k p.2) =
      (AuxNs439.aux_sym_10069 y (D i) + aux_sym_9435 k) * Real.log (Fintype.card M) := fun i => by
    rw [G.log_card_eq_of_finset_lem_3, AuxNs439.eq_of_finset_lem_57 G (fun p : V × A => y p.1 + k p.2) ((hD i).product univ_nonempty),
      AuxNs439.eq_of_finset_lem_223 y k (hD i) univ_nonempty, aux_eq_lem_11216, ← Set.image_univ, ← coe_univ]
    rfl
  have res : AuxNs451 (aux_decl_529 (X := fun _ _ => M) fun i => finset_aux (A := M) (D i ×ˢ (univ : Finset A)))
      (auxDef_8697 (finset_aux (A := M) S) A) := AuxNs451.sub' (fun p z => z (idx p.1)) fun z => by
    obtain ⟨a₀⟩ := ‹Nonempty A›
    simp only [aux_decl_529, aux_eq_lem_309 _ a₀, finset_aux, ← ite_and]
    refine prod_eq_lem_5 ⟨fun h => ⟨fun v a => ?_, fun u hu v aux_sym_6589 => ?_⟩, fun h i p hp p' hp' => ?_⟩
    · exact h (idx v) _ (by simp [hidx]) _ (by simp [hidx])
    · rw [(hidx none u).1 hu, (hidx none v).1 aux_sym_6589]
      exact h none _ (by simpa) _ (by simpa)
    · have hi := (hidx i _).1 (mem_product.1 hp).1
      have hi' := (hidx i _).1 (mem_product.1 hp').1
      have h1 := h.1 p.1 p.2
      have h2 := h.1 p'.1 p'.2
      rw [hi] at h1
      rw [hi'] at h2
      rw [h1, h2]
      rcases i with _ | u
      · simpa only [hi, hi'] using h.2 _ (mem_product.1 hp).1 _ (mem_product.1 hp').1
      · rw [mem_singleton.1 (mem_product.1 hp).1, mem_singleton.1 (mem_product.1 hp').1]
  refine le_trans (le_of_eq ?_) (G.aux_sym_81 res _)
  have h_step_16316 : ∀ v, AuxNs439.aux_sym_10069 y {v} = 0 := fun v => by rw [AuxNs439.aux_sym_10069, coe_singleton, Set.image_singleton, aux_eq_zero_lem_1794]
  rw [G.aux_decl_529 _ fun i => ne_zero_of_finset_lem_31 _, G.log_card_eq_of_finset_lem_3, AuxNs439.eq_of_finset_lem_57 G y hS, sum_congr rfl fun i _ => block i]
  simp only [Fintype.sum_option, D, Option.elim, h_step_16316, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
  ring

theorem AuxNs3422.aux_sym_383 {G : Flat} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {y : V → AuxNs119} {c : ℝ}
    (e : ∀ v, Y v → X v) (he : ∀ v, Function.Injective (e v)) (h : ∀ z, S (fun v => e v (z v)) = T z)
    (h0 : ∀ x, S x ≠ 0 → ∀ v, x v ∈ Set.range (e v)) : AuxNs3422 G S y c ↔ AuxNs3422 G T y c := by
  classical
  have base := G.congr ⟨AuxNs2818.aux_sym_383 e he h h0, AuxNs2818.sub' e fun z => (h z).symm⟩ y
  refine forall₄_congr fun A _ _ _ => forall_congr' fun k => ?_
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have h' : ∀ z : ∀ p : V × A, Y p.1, auxDef_8697 S A (fun p => e p.1 (z p)) = auxDef_8697 T A z := fun z => by
    simp only [aux_eq_lem_309 _ a₀, h]
    exact AuxNs439.aux_lem_8135 (forall₂_congr fun v _ => (he v).eq_iff)
  have h_step_51736 : ∀ z, auxDef_8697 S A z ≠ 0 → ∀ p, z p ∈ Set.range (e p.1) := fun z hz p => by
    rw [aux_eq_lem_309 _ a₀, ne_eq, ite_eq_right_iff, Classical.not_imp] at hz
    exact (hz.1 p.1 p.2).symm ▸ h0 _ hz.2 p.1
  have aux_sym_8070 : AuxNs2333 (auxDef_8697 S A) (auxDef_8697 T A) := ⟨AuxNs2818.aux_sym_383 (fun p : V × A => e p.1) (fun p => he p.1) h' h_step_51736,
    AuxNs2818.sub' (fun p : V × A => e p.1) fun z => (h' z).symm⟩
  rw [base, G.congr aux_sym_8070]

section chain
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]
variable {T : (∀ v, X v) → ℚ} {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

theorem AuxNs3525.aux_le_lem_7014 (h : AuxNs3525 T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 1 ≤ L) :
    G.val (aux_sym_2072 T (aux_sym_9918 ξ L)) ≤ (L - 1) * logDef_80 T (.inl true) + logDef_80 T (.inl false) + integralISupDef T ξ +
      logDef_80 T (.inl false) * Y ^ 2 / 4 := AuxNs439.aux_le_lem_4440 h G hL

theorem AuxNs3525.aux_sym_8070 (h : AuxNs3525 T ξ Y Γ ρ) {L D δ Q : ℝ} (hL : 2 ≤ L) (hD : 0 ≤ D) (hδ : 0 ≤ δ)
    (h_step_8510 : logDef_80 T (.inl false) ≤ logDef_80 T (.inl true) + δ) (hQ : ∀ s, logDef_80 T (.inl s) * Y ^ 2 ≤ Q) :
    AuxNs5263 T (aux_sym_9918 ξ L) (L * logDef_80 T (.inl true) + integralISupDef T ξ - D)
      (logDef_80 T (.inl true) - 4 * (D + δ + Q) / L) := fun G hf => AuxNs439.aux_lem_22993 h G hL h_step_8510 hQ hf hD hδ
end chain

end aux_sym_4249.AuxNs65
