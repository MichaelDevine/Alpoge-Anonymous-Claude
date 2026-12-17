import Proofs.MvPolynomial.MvpolyComplex
import Proofs.MvPolynomial.MvpolyComplexComputable6

set_option autoImplicit false
noncomputable section
namespace aux_sym_4970.AuxNs2988
open MvPolynomial aux_sym_10601.A aux_sym_4970.AuxStruct245 aux_sym_4970.MvpolyComplexNs9
section
variable (K : AuxStruct41) {Γ Δ Θ : AuxStruct232} {ι κ : Γ.α → Type} [∀ a, aux_decl_845 (ι a)] [∀ a, aux_decl_845 (κ a)] {n : Γ.α → ℕ} {σ : Δ.α → Γ.α}
include K
theorem aux_decl_411 (s : aux_sym_328 Γ Δ σ) {τ : Θ.α → Δ.α} (t : aux_sym_328 Δ Θ τ) : aux_sym_328 Γ Θ fun b => σ (τ b) := aux_sym_9701 K s t
theorem aux_sym_6695 (s : aux_sym_328 Γ Δ σ) {v : ∀ b, ι (σ b)} (h : AuxStruct54 Δ v) : aux_sym_328 (Γ.aux_sym_9982 ι) Δ fun b => ⟨σ b, v b⟩ := ((K.mor Γ ι).2.2.2.2.2 Δ σ s).2.1 v h
theorem aux_sym_4196 (t : aux_sym_6522 Γ ι) (h : aux_sym_4937 Γ n) : aux_sym_6522 Γ fun a => Fin (n a) → Option (ι a) := ((K.aux_sym_7902 Γ _ ι n).2.2.1 ((K.aux_sym_7902 Γ ι ι n).2.2.1 t).1).2.1 h
theorem row {x : ∀ a, κ a × ι a → ℂ} (h : aux_sym_3583 Γ x) : aux_sym_3583 (Γ.aux_sym_9982 κ) fun z i => x z.1 (z.2, i) := by
  have s := aux_lem_409 K (Γ.aux_sym_9982 κ) fun z => ι z.1
  exact (aux_sym_2443 K (aux_decl_411 K (aux_lem_409 K Γ κ) s) h (v := fun b => (b.1.2, b.2)) (aux_sym_2935 K (aux_sym_2382 K s (aux_decl_434 K Γ κ)) (aux_decl_434 K (Γ.aux_sym_9982 κ) fun z => ι z.1) :) :)
variable [∀ a, Fintype (ι a)] [∀ a, Fintype (κ a)] (t : aux_sym_6522 Γ ι) (t' : aux_sym_6522 Γ κ)
include t t'
theorem aux_sym_1389 {P : ∀ a, κ a → aux_sym_360 (ι a)} (p : aux_sym_3715 (Γ.aux_sym_9982 κ) fun z => P z.1 z.2) : AuxStruct23 Γ fun a => {x | ∀ i, eval x (P a i) = 0} := by
  have s := aux_sym_5312 K Γ ι
  have s' := aux_lem_409 K (Γ.aux_sym_5049 ι) fun z => κ z.1
  have q := aux_sym_5409 K (aux_sym_6695 K (aux_decl_411 K s s') (aux_decl_434 K (Γ.aux_sym_5049 ι) fun z => κ z.1)) p
  have x := aux_sym_1632 K s' (aux_decl_40 K Γ ι)
  have y := aux_sym_9633 K (aux_decl_411 K s s') t
  have z := eq K (aux_sym_1783 K y q x) (aux_decl_148 K _)
  exact (aux_lem_13111 K (aux_sym_9633 K s t') z :)
theorem aux_lem_19754 (hn : aux_sym_4937 Γ n) (Φ : ∀ a, (κ a → aux_sym_360 (ι a)) → Prop)
    (h : ∀ Δ σ, aux_sym_328 Γ Δ σ → ∀ P : ∀ b, κ (σ b) → aux_sym_360 (ι (σ b)), (aux_sym_3715 (Δ.aux_sym_9982 fun b => κ (σ b)) fun z => P z.1 z.2) → aux_sym_4950 Δ fun b => Φ (σ b) (P b)) :
    aux_sym_4950 Γ fun a => ∃ P : κ a → aux_sym_360 (ι a), (∀ k, (P k).totalDegree ≤ n a) ∧ Φ a P := by
  have w := ((K.aux_sym_5331 Γ ι t).1 n hn).1
  have s := aux_sym_5312 K Γ fun a => κ a × (Fin (n a) → Option (ι a))
  have s' := aux_decl_411 K s (aux_lem_409 K (Γ.aux_sym_5049 fun a => κ a × (Fin (n a) → Option (ι a))) fun z => κ z.1)
  have x := row K (κ := fun z => κ z.1) (ι := fun z => Fin (n z.1) → Option (ι z.1)) (Γ := Γ.aux_sym_5049 fun a => κ a × (Fin (n a) → Option (ι a))) (aux_decl_40 K Γ _)
  have q := ((K.aux_sym_5331 _ _ (aux_sym_9633 K s' t)).1 _ (aux_sym_2382 K s' hn)).2.1 _ x
  have r := h _ _ s (fun z k => aux_decl_339 fun u => z.2 (k, u)) q
  refine aux_decl_314 (aux_decl_794 K (aux_sym_10172 K t' (aux_sym_4196 K t hn)) r) fun a => ⟨fun ⟨P, d, e⟩ => ?_, fun ⟨c, e⟩ => ⟨_, fun k => (w a _).2 ⟨_, rfl⟩, e⟩⟩
  choose c hc using fun k => (w a (P k)).1 (d k)
  exact ⟨fun q => c q.1 q.2, (congrArg (Φ a) (_root_.funext hc)).mp e⟩
end

theorem aux_lem_306 : AuxNs378.auxDef_5456 := by
  intro K Γ ι _ _ t n hn
  refine ⟨fun Φ h => (K.bdd Γ ι t n hn).1 Φ (h _ _ (aux_lem_409 K Γ fun _ => ℕ) _ (aux_decl_434 K Γ fun _ => ℕ)), fun κ _ _ Φ t' => aux_lem_19754 K t t' hn Φ, fun U Φ u h => ?_⟩
  exact aux_decl_314 (aux_lem_19754 K t (aux_sym_7006 K hn) hn (fun a A => Φ a {x ∈ U a | ∀ i, eval x (A i) = 0}) fun Δ σ s P p =>
    h Δ σ s (fun b => {x ∈ U (σ b) | ∀ i, eval x (P b i) = 0}) (aux_sym_5420 K (pS K s u) (aux_sym_1389 K (aux_sym_9633 K s t) (aux_sym_9633 K s (aux_sym_7006 K hn)) (P := P) p) :)) fun a => ⟨fun ⟨_, ⟨A, d, e⟩, f⟩ => ⟨A, d, e ▸ f⟩, fun ⟨A, d, f⟩ => ⟨_, ⟨A, d, rfl⟩, f⟩⟩
end aux_sym_4970.AuxNs2988
