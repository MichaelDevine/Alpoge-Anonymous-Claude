import Proofs.MvPolynomial.MvpolyMatrixDetDefs10
import Proofs.MvPolynomial.MvpolyMatrixFinset11

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs207
open aux_sym_5167 MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_9190.AuxNs4048
open Fintype (card)

namespace AuxNs658

private theorem aux_sym_6714 (hB : AuxNs3435) {τ : Type} {g g' : ℕ} {P : MvPolynomial τ ℤ}
    (h : g ≤ g')
    (hP : aux_sym_388 g P) : aux_sym_388 g' P :=
  (hB τ τ g g' P P).1 h hP

private theorem mvpoly_lem_226 (hB : AuxNs3435) {τ : Type} (i : τ) :
    aux_sym_388 1 (X i : MvPolynomial τ ℤ) :=
  (hB τ τ 0 0 0 0).2.2.1 i

private theorem aux_sym_413 (hB : AuxNs3435) {τ : Type} (g : ℕ) :
    aux_sym_388 g (1 : MvPolynomial τ ℤ) := by
  have h := (hB τ τ g g 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])
  rwa [C_1] at h

private theorem mvpoly_lem_83 (hB : AuxNs3435) {τ : Type} (g : ℕ) :
    aux_sym_388 g (0 : MvPolynomial τ ℤ) :=
  (hB τ τ g g 0 0).2.1

private theorem aux_eq_lem_4276 {ι S S' : Type} {s s' r' : ℕ} (f : S → S') (z : AuxNs4590 ι s s' r' S)
    (k : auxDef_35 ι s s' r') : aux_sym_2944 (z.map f) k = f (aux_sym_2944 z k) := by
  rcases k with l | ⟨l, a⟩ | ⟨l, a⟩ | ⟨l, a⟩ <;> rfl

private theorem aeval_eq_lem_117 {ι S : Type} [CommRing S] {s s' r' : ℕ} (z : AuxNs4590 ι s s' r' S) :
    (mvpolyDef_43 ι s s' r').map (aeval (R := ℤ) (aux_sym_2944 z)).toRingHom = z := by
  cases z
  simp [AuxNs4590.map, mvpolyDef_43, aux_sym_2944]

private theorem aeval_eq_lem_119 (hN : AuxNs4422) {σ : Type} [Fintype σ] [DecidableEq σ]
    {s s' r r' : ℕ}
    (κ : AuxStruct121 σ s s' r) {R : Type} [CommRing R] (z : AuxNs4590 (σ ⊕ Fin r) s s' r' R) (D W l' : ℕ) :
    (∀ i, κ.auxDef_116 z i = aeval (aux_sym_2944 z) (κ.auxDef_116 (mvpolyDef_43 (σ ⊕ Fin r) s s' r') i)) ∧
      κ.aux_sym_363 z = aeval (aux_sym_2944 z) (κ.aux_sym_363 (mvpolyDef_43 (σ ⊕ Fin r) s s' r')) ∧
      (∀ i, κ.aux_sym_201 z i = Prod.map (aeval (aux_sym_2944 z)) (Prod.map (aeval (aux_sym_2944 z)) id)
        (κ.aux_sym_201 (mvpolyDef_43 (σ ⊕ Fin r) s s' r') i)) ∧
      κ.aux_sym_5421 z D W l' = Prod.map (aeval (aux_sym_2944 z)) (Prod.map (aeval (aux_sym_2944 z)) id)
        (κ.aux_sym_5421 (mvpolyDef_43 (σ ⊕ Fin r) s s' r') D W l') := by
  have h := hN σ s s' r r' D W l' κ _ R (aeval (R := ℤ) (aux_sym_2944 z)).toRingHom
      (mvpolyDef_43 (σ ⊕ Fin r) s s' r')
  rw [aeval_eq_lem_117] at h
  exact h

open scoped Classical in
def mvpolyOptionDef_15 {ι Φ Ξ γ : Type} {s s' r' : ℕ} (name : AuxNs4590 ι s s' r' (Option Φ)) (nm : Ξ → Φ)
    (k : auxDef_35 ι s s' r') : MvPolynomial (γ ⊕ Ξ) ℤ :=
  if h : ∃ p, aux_sym_2944 name k = some (nm p) then X (.inr h.choose) else 0

private theorem of_option_lem_42 (hB : AuxNs3435) {ι Φ Ξ γ : Type} {s s' r' : ℕ}
    (name : AuxNs4590 ι s s' r' (Option Φ)) (nm : Ξ → Φ) (k : auxDef_35 ι s s' r') :
    aux_sym_388 1 (mvpolyOptionDef_15 (γ := γ) name nm k) := by
  unfold mvpolyOptionDef_15
  split_ifs
  exacts [mvpoly_lem_226 hB _, mvpoly_lem_83 hB 1]

private theorem aeval_eq_of_option_lem_2 {ι Φ Ξ γ R : Type} [CommRing R] {s s' r' : ℕ}
    (name : AuxNs4590 ι s s' r' (Option Φ))
    (nm : Ξ → Φ) (h_step_43940 : ∀ k φ, aux_sym_2944 name k = some φ → φ ∈ Set.range nm) (d : γ → R) (u : Φ → R)
    (k : auxDef_35 ι s s' r') :
    aeval (Sum.elim d (u ∘ nm)) (mvpolyOptionDef_15 name nm k) = aux_sym_2944 (name.map fun o => o.elim 0 u) k := by
  rw [aux_eq_lem_4276]
  unfold mvpolyOptionDef_15
  split_ifs with h
  · rw [aeval_X]
    exact (congrArg (fun o => Option.elim o 0 u) h.choose_spec).symm
  · cases hk : aux_sym_2944 name k with
    | none => simp
    | some φ =>
      obtain ⟨p, rfl⟩ := h_step_43940 k φ hk
      exact absurd ⟨p, hk⟩ h

variable {aux_sym_9112 γ Ξ S : Type} [CommRing S]

private theorem aux_sym_2151 {R : Type} [CommRing R] (θ : aux_sym_9112 → MvPolynomial (γ ⊕ Ξ) ℤ)
    (y : γ ⊕ Ξ → R)
    (e : aux_sym_9112 → R) (h : ∀ k, aeval y (θ k) = e k) (P : MvPolynomial aux_sym_9112 ℤ) : aeval y (aeval θ P) =
        aeval e P := by
  rw [show aeval θ P = bind₁ θ P from rfl, aeval_bind₁]
  exact congrArg (aeval · P) (funext h)

private theorem transfer (hB : AuxNs3435) {b G : ℕ} (hG : 2 * b + 2 ≤ G)
    {θ : aux_sym_9112 → MvPolynomial (γ ⊕ Ξ) ℤ}
    (hθ : ∀ k, aux_sym_388 1 (θ k)) {y : γ ⊕ Ξ → ℚ} {w : γ ⊕ Ξ → S} (h_step_33593 : mvpolyAevalDef_59 G y w)
    {aux_sym_5223 : aux_sym_9112 → ℚ}
    {aux_sym_8790 : aux_sym_9112 → S} (hy : ∀ k, aeval y (θ k) = aux_sym_5223 k) (hw : ∀ k, aeval w (θ k) = aux_sym_8790 k)
    {P Q : MvPolynomial aux_sym_9112 ℤ}
    (hP : aux_sym_388 b P) (hQ : aux_sym_388 b Q) (o : Option Ξ)
    (h : aeval aux_sym_5223 Q * o.elim 1 (y ∘ .inr) = aeval aux_sym_5223 P) :
    aeval aux_sym_8790 Q * o.elim 1 (w ∘ .inr) = aeval aux_sym_8790 P := by
  have hP' := (hB aux_sym_9112 (γ ⊕ Ξ) b 1 P P).2.2.2.2.2.2.2.2.2.2.2.1 hP θ hθ
  have hQ' := (hB aux_sym_9112 (γ ⊕ Ξ) b 1 Q Q).2.2.2.2.2.2.2.2.2.2.2.1 hQ θ hθ
  have ho : aux_sym_388 1 (o.elim 1 (X ∘ .inr) : MvPolynomial (γ ⊕ Ξ) ℤ) := by
    cases o
    exacts [aux_sym_413 hB 1, mvpoly_lem_226 hB _]
  have hE : aux_sym_388 G (aeval θ Q * o.elim 1 (X ∘ .inr) + -aeval θ P) := by
    have hm := (hB (γ ⊕ Ξ) (γ ⊕ Ξ) (b + b * 1) 1 (aeval θ Q)
        (o.elim 1 (X ∘ .inr))).2.2.2.2.2.2.1 hQ' ho
    have hn := (hB (γ ⊕ Ξ) (γ ⊕ Ξ) (b + b * 1) 1 (aeval θ P) 0).2.2.2.2.1 hP'
    have hs := (hB (γ ⊕ Ξ) (γ ⊕ Ξ) (b + b * 1 + 1) 1 _ _).2.2.2.2.2.1 hm
      (aux_sym_6714 hB (Nat.le_succ _) hn)
    exact aux_sym_6714 hB (by omega) hs
  have aux_sym_398 : ∀ {R : Type} [CommRing R] (u : γ ⊕ Ξ → R) (e : aux_sym_9112 → R), (∀ k, aeval u (θ k) = e k) →
      aeval u (aeval θ Q * o.elim 1 (X ∘ .inr) + -aeval θ P) =
          aeval e Q * o.elim 1 (u ∘ .inr) - aeval e P := by
    intro R _ u e he
    rw [map_add, map_neg, map_mul, aux_sym_2151 θ u e he, aux_sym_2151 θ u e he, ← sub_eq_add_neg]
    cases o <;> simp
  have h0 := h_step_33593 _ hE (by rw [aux_sym_398 y aux_sym_5223 hy, h, sub_self])
  rwa [aux_sym_398 w aux_sym_8790 hw, sub_eq_zero] at h0

private theorem aeval_of_mvpoly_option_lem (hB : AuxNs3435) {b G : ℕ} (hG : 2 * b + 2 ≤ G)
    {θ : aux_sym_9112 → MvPolynomial (γ ⊕ Ξ) ℤ} (hθ : ∀ k, aux_sym_388 1 (θ k)) {y : γ ⊕ Ξ → ℚ} {w : γ ⊕ Ξ → S}
    (h_step_33593 : mvpolyAevalDef_59 G y w) {aux_sym_5223 : aux_sym_9112 → ℚ} {aux_sym_8790 : aux_sym_9112 → S} (hy : ∀ k, aeval y (θ k) = aux_sym_5223 k)
    (hw : ∀ k, aeval w (θ k) = aux_sym_8790 k) {Φ : Type} {q : Φ → ℚ} {v : Φ → S} {nm : Ξ → Φ}
    (hq : ∀ p, y (.inr p) = q (nm p)) (aux_sym_6589 : ∀ p, w (.inr p) = v (nm p)) (aux_sym_5987 : Bool)
    (μ : Option (Φ × (Bool × Bool → ℤ))) (hμ : ∀ m, μ = some m → m.1 ∈ Set.range nm)
    (Y : MvPolynomial aux_sym_9112 ℤ × MvPolynomial aux_sym_9112 ℤ × ℤ × ℤ) (h₁ : aux_sym_388 b Y.1) (h₂ : aux_sym_388 b Y.2.1)
    (h : AuxNs352 q aux_sym_5987 μ (Prod.map (aeval aux_sym_5223) (Prod.map (aeval aux_sym_5223) id) Y)) :
    AuxNs352 v aux_sym_5987 μ (Prod.map (aeval aux_sym_8790) (Prod.map (aeval aux_sym_8790) id) Y) := by
  cases μ with
  | none =>
    have h' : aeval aux_sym_5223 Y.1 = 0 := h
    have := transfer hB hG hθ h_step_33593 hy hw h₁ (mvpoly_lem_83 hB b) none
        (by rw [map_zero, zero_mul, h'])
    show aeval aux_sym_8790 Y.1 = 0
    rw [← this, map_zero, zero_mul]
  | some m =>
    obtain ⟨p, hp⟩ := hμ m rfl
    obtain ⟨hd, he⟩ := h
    refine ⟨?_, he⟩
    have := transfer hB hG hθ h_step_33593 hy hw h₁ h₂ (some p)
      (by show aeval aux_sym_5223 Y.2.1 * y (.inr p) = _; rw [hq, hp]; exact hd)
    change aeval aux_sym_8790 Y.2.1 * w (.inr p) = aeval aux_sym_8790 Y.1 at this
    rwa [aux_sym_6589, hp] at this

end AuxNs658

open AuxNs658 in
theorem aux_lem_12046 : AuxNs658 := by
  intro hB hN σ Φ ψ Ξ S _ _ _ s r r' δ g W D l' 𝓛 𝒩 x V A ν q nm c v h_step_34073 h_step_33593 hunit z f
  have hs : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  have hl := h_step_34073.fld_2520 f
  obtain ⟨h_step_42657, hbase, h_step_1308, h_step_9445⟩ := aux_lem_30893 hB σ s 𝓛.s r r' D W l' (𝒩.aux_sym_7565 f) hs hl
  have hG : 2 * auxDef_14122 (card σ + r) W D l' + 2 ≤ auxDef_4920 (card σ + r) g W D l' := by
    unfold auxDef_4920
    omega
  have hθ := of_option_lem_42 (γ := 𝓛.γ) hB 𝒩.name nm
  have hy := aeval_eq_of_option_lem_2 𝒩.name nm h_step_34073.named 𝓛.c q
  rw [h_step_34073.names] at hy
  have hw := aeval_eq_of_option_lem_2 𝒩.name nm h_step_34073.named c v
  obtain ⟨h_step_35627, h_step_54527, h_step_53950, h_step_31613⟩ := aeval_eq_lem_119 hN (𝒩.aux_sym_7565 f) (aux_sym_5042 𝒩.ε x V A ν) D W l'
  obtain ⟨h_step_2875, h_step_51912, h_step_34775, h_step_19149⟩ := aeval_eq_lem_119 hN (𝒩.aux_sym_7565 f) z D W l'
  have unit : ∀ P, aux_sym_388 (auxDef_14122 (card σ + r) W D l') P → ∀ p,
      q (nm p) = aeval (aux_sym_2944 (aux_sym_5042 𝒩.ε x V A ν)) P → IsUnit (aeval (aux_sym_2944 z) P) := by
    intro P hP p hp
    have := transfer hB hG hθ h_step_33593 hy hw hP (aux_sym_413 hB _) (some p)
        (by rw [map_one, one_mul]; exact hp)
    rw [map_one, one_mul] at this
    rw [← this]
    exact hunit _
  refine ⟨⟨hl, ?_, fun i => ?_⟩, ?_, fun i => ?_⟩
  · obtain ⟨p, hp⟩ := (h_step_34073.aux_sym_4365 f).1
    rw [h_step_51912]
    exact unit _ hbase p (hp.trans h_step_54527)
  · obtain ⟨p, hp⟩ := (h_step_34073.aux_sym_4365 f).2 i
    rw [h_step_2875]
    exact unit _ (h_step_42657 i) p (hp.trans (h_step_35627 i))
  · have h := (h_step_34073.aux_sym_8965 f).1
    rw [h_step_31613] at h
    rw [h_step_19149]
    exact aeval_of_mvpoly_option_lem hB hG hθ h_step_33593 hy hw (q := q) (v := v) (nm := nm) (fun _ => rfl)
        (fun _ => rfl) _ _
      (fun m hm => by cases hm; exact (h_step_34073.classes f).1) _ h_step_9445.1 h_step_9445.2 h
  · have h := (h_step_34073.aux_sym_8965 f).2 i
    rw [h_step_53950] at h
    rw [h_step_34775]
    exact aeval_of_mvpoly_option_lem hB hG hθ h_step_33593 hy hw (q := q) (v := v) (nm := nm) (fun _ => rfl)
        (fun _ => rfl) _ _
      ((h_step_34073.classes f).2 i) _ (h_step_1308 i).1 (h_step_1308 i).2 h

end aux_sym_4781.aux_sym_9190.AuxNs207
