import Proofs.MvPolynomial.MvpolyComplexComputableDefs
import Proofs.Complex.ComplexComputableFinset2

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace aux_sym_4970.AuxNs6503
open aux_sym_4970.AuxStruct245 aux_sym_4970.AuxStruct245.aux_decl_845

structure K : Prop where
  mor : mvpolyComplexDef_18
  aux_sym_8004 : auxDef_1853
  aux_sym_7902 : auxDef_7525
  num : AuxNs1720
abbrev U (Γ : AuxStruct232) : AuxStruct232 := Γ.aux_sym_5049 fun _ => Unit
abbrev N (Γ : AuxStruct232) : AuxStruct232 := Γ.aux_sym_9982 fun _ => ℕ
variable {Γ Δ Θ : AuxStruct232} {σ : Δ.α → Γ.α} {ι κ : Γ.α → Type} [∀ a, aux_decl_845 (ι a)] [∀ a, aux_decl_845 (κ a)] {P Q : Γ.α → Prop} {F G H : Γ.α → ℂ}
theorem aux_decl_314 (h : aux_sym_4950 Γ P) (e : ∀ a, Q a ↔ P a) : aux_sym_4950 Γ Q := h.imp fun _ h => ⟨h.1, fun a => (e a).trans (h.2 a)⟩
theorem aux_sym_1771 (h : aux_sym_2464 Γ F) (e : ∀ a, G a = F a) : aux_sym_2464 Γ G := by rw [show G = F from funext e]; exact h
theorem aux_lem_15761 {v : ∀ a, ι a} (h : AuxStruct54 Γ v) (v' : ∀ a, κ a) {g : ℕ → ℕ} (hg : Primrec g) (e : ∀ a, cd (v' a) = g (cd (v a))) : AuxStruct54 Γ v' := by
  obtain ⟨f, h1, h2⟩ := h
  exact ⟨fun n => g (f n), hg.comp h1, fun a => (e a).trans (congrArg g (h2 a))⟩
theorem aux_decl_271 (v : ∀ a, ι a) (e : ∀ a, cd (v a) = 0) : AuxStruct54 Γ v := ⟨fun _ => 0, .const 0, e⟩
theorem aux_sym_152 (hL : Δ.L = Γ.L) (h : aux_sym_4950 Γ P) {g : ℕ → ℕ} (hg : Primrec g) :
    ∃ R, aux_sym_4950 Δ R ∧ ∀ a b, g (Δ.enc b) = Γ.enc a → Δ.arr b = Γ.arr a → (P a ↔ R b) := by
  obtain ⟨P', h1, h2⟩ := h
  refine ⟨fun b => P' (g (Δ.enc b)) (Δ.arr b), ⟨fun k t => P' (g k) t, ?_, fun _ => Iff.rfl⟩, fun a b e1 e2 => by simp only [h2, e1, e2]⟩
  rw [hL]
  exact Γ.L.aux_sym_9758 P' g (fun _ n => n) h1 hg Primrec₂.right
theorem eq_of_complex_lem_674 (t u : ℕ → ℂ) (n : ℕ) : aux_sym_4646 t u (2 * n) = t n := by simp [aux_sym_4646]
theorem eq_of_complex_lem_369 (t u : ℕ → ℂ) (n : ℕ) : aux_sym_4646 t u (2 * n + 1) = u n := by
  have : (2 * n + 1) / 2 = n := by omega
  simp [aux_sym_4646, this]
theorem aux_sym_8114 (z : Unit → ℂ) : Function.extend cd z 0 0 = z () := (inj (T := Unit)).extend_apply z 0 ()
theorem aux_sym_8751 (z : Unit → ℂ) : Function.extend cd z 0 1 = 0 := Function.extend_apply' _ _ _ fun ⟨_, h⟩ => Nat.zero_ne_one h

namespace K
variable (k : K)
include k
theorem mid (Γ : AuxStruct232) : aux_sym_328 Γ Γ id := (k.mor Γ fun _ => Unit).1
theorem aux_sym_4537 (Γ : AuxStruct232) (ι : Γ.α → Type) [∀ a, aux_decl_845 (ι a)] : aux_sym_328 Γ (Γ.aux_sym_9982 ι) Sigma.fst := (k.mor Γ ι).2.1
theorem aux_sym_192 (Γ : AuxStruct232) (ι : Γ.α → Type) [∀ a, aux_decl_845 (ι a)] : aux_sym_328 Γ (Γ.aux_sym_5049 ι) Sigma.fst := (k.mor Γ ι).2.2.1
theorem aux_sym_255 (Γ : AuxStruct232) : aux_sym_328 Γ (U Γ) Sigma.fst := k.aux_sym_192 Γ _
theorem aux_sym_4711 (Γ : AuxStruct232) (ι : Γ.α → Type) [∀ a, aux_decl_845 (ι a)] : AuxStruct54 (Γ.aux_sym_9982 ι) fun z => z.2 := (k.mor Γ ι).2.2.2.1
theorem aux_sym_4233 (Γ : AuxStruct232) (ι : Γ.α → Type) [∀ a, aux_decl_845 (ι a)] : aux_sym_3583 (Γ.aux_sym_5049 ι) fun z => z.2 := (k.mor Γ ι).2.2.2.2.1
theorem aux_sym_9701 (h : aux_sym_328 Γ Δ σ) {τ : Θ.α → Δ.α} (h' : aux_sym_328 Δ Θ τ) : aux_sym_328 Γ Θ fun c => σ (τ c) := ((k.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ h).1 Θ τ h'
theorem aux_decl_78 (ι : Γ.α → Type) [∀ a, aux_decl_845 (ι a)] (h : aux_sym_328 Γ Δ σ) {v : ∀ b, ι (σ b)} (aux_sym_6589 : AuxStruct54 Δ v) : aux_sym_328 (Γ.aux_sym_9982 ι) Δ fun b => ⟨σ b, v b⟩ :=
  ((k.mor Γ ι).2.2.2.2.2 Δ σ h).2.1 v aux_sym_6589
theorem aux_sym_2765 (ι : Γ.α → Type) [∀ a, aux_decl_845 (ι a)] (h : aux_sym_328 Γ Δ σ) : aux_sym_328 (Γ.aux_sym_5049 ι) (Δ.aux_sym_5049 fun b => ι (σ b)) fun z => ⟨σ z.1, z.2⟩ :=
  ((k.mor Γ ι).2.2.2.2.2 Δ σ h).2.2.1
theorem aux_sym_6762 (h : aux_sym_328 Γ Δ σ) (hP : aux_sym_4950 Γ P) : aux_sym_4950 Δ fun b => P (σ b) := ((k.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ h).2.2.2.1 P hP
theorem aux_decl_176 (h : aux_sym_328 Γ Δ σ) (hF : aux_sym_2464 Γ F) : aux_sym_2464 Δ fun b => F (σ b) := ((k.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ h).2.2.2.2.1 F hF
theorem aux_decl_309 (h : aux_sym_328 Γ Δ σ) (t : aux_sym_6522 Γ ι) : aux_sym_6522 Δ fun b => ι (σ b) := ((k.mor Γ ι).2.2.2.2.2 Δ σ h).2.2.2.2.2.2.1 t
theorem aux_decl_179 (h : aux_sym_328 Γ Δ σ) {v : ∀ a, ι a} (aux_sym_6589 : AuxStruct54 Γ v) : AuxStruct54 Δ fun b => v (σ b) := ((k.mor Γ ι).2.2.2.2.2 Δ σ h).2.2.2.2.2.2.2.1 v aux_sym_6589
theorem aux_sym_4220 (h : aux_sym_328 Γ Δ σ) (μ : Δ.α → Type) [∀ a, aux_decl_845 (μ a)] : aux_sym_328 Γ (Δ.aux_sym_9982 μ) fun z => σ z.1 := (k.aux_sym_9701 h (k.aux_sym_4537 Δ μ) :)
theorem aux_sym_5312 (h : aux_sym_328 Γ Δ σ) (μ : Δ.α → Type) [∀ a, aux_decl_845 (μ a)] : aux_sym_328 Γ (Δ.aux_sym_5049 μ) fun z => σ z.1 := (k.aux_sym_9701 h (k.aux_sym_192 Δ μ) :)
theorem aux_sym_2072 {X : (Γ.aux_sym_9982 ι).α → ℂ} (hx : aux_sym_2464 (Γ.aux_sym_9982 ι) X) (h : aux_sym_328 Γ Δ σ) {v : ∀ b, ι (σ b)} (aux_sym_6589 : AuxStruct54 Δ v) : aux_sym_2464 Δ fun b => X ⟨σ b, v b⟩ :=
  (k.aux_decl_176 (k.aux_decl_78 ι h aux_sym_6589) hx :)
theorem aux_sym_10539 {X : (Γ.aux_sym_9982 ι).α → ℂ} (hx : aux_sym_2464 (Γ.aux_sym_9982 ι) X) (h : aux_sym_328 Γ Δ σ) : aux_sym_2464 (Δ.aux_sym_9982 fun b => ι (σ b)) fun z => X ⟨σ z.1, z.2⟩ :=
  (k.aux_sym_2072 hx (k.aux_sym_4220 h fun b => ι (σ b)) (k.aux_sym_4711 Δ fun b => ι (σ b)) :)
theorem aux_decl_246 (h : aux_sym_4950 Γ P) : aux_sym_4950 Γ fun a => ¬ P a := (k.aux_sym_8004.1 Γ P P h).1
theorem aux_decl_400 (h : aux_sym_4950 Γ P) (h' : aux_sym_4950 Γ Q) : aux_sym_4950 Γ fun a => P a ∧ Q a := (k.aux_sym_8004.1 Γ P Q h).2 h'
theorem aux_lem_508 (h : aux_sym_4950 Γ P) (h' : aux_sym_4950 Γ Q) : aux_sym_4950 Γ fun a => P a → Q a := aux_decl_314 (k.aux_decl_246 (k.aux_decl_400 h (k.aux_decl_246 h'))) fun _ => by tauto
theorem aux_sym_8755 {R : Γ.α → Prop} (h : aux_sym_4950 Γ P) (h' : aux_sym_4950 Γ Q) (h'' : aux_sym_4950 Γ R) : aux_sym_4950 Γ fun a => (P a → Q a) ∧ (¬ P a → R a) :=
  (k.aux_decl_400 (k.aux_lem_508 h h') (k.aux_lem_508 (k.aux_decl_246 h) h'') :)
theorem aux_sym_297 (h : aux_sym_7730 Γ P) : aux_sym_4950 Γ P := k.aux_sym_8004.2.1 Γ P h
theorem aux_sym_8463 (Γ : AuxStruct232) : aux_sym_6522 Γ fun _ => Unit := (k.aux_sym_7902 Γ (fun _ => Unit) (fun _ => Unit) fun _ => 0).1
theorem aux_sym_6746 {n : Γ.α → ℕ} (hn : aux_sym_4937 Γ n) : aux_sym_6522 Γ fun a => Fin (n a) := (k.aux_sym_7902 Γ (fun _ => Unit) (fun _ => Unit) n).2.1 hn
theorem aux_sym_5862 (t : aux_sym_6522 Γ ι) (t' : aux_sym_6522 Γ κ) : aux_sym_6522 Γ fun a => ι a × κ a := (((k.aux_sym_7902 Γ ι κ fun _ => 0).2.2.1 t).2.2 t').1
theorem aux_sym_352 {v : ∀ a, ι a} {w : ∀ a, κ a} (aux_sym_6589 : AuxStruct54 Γ v) (hw : AuxStruct54 Γ w) : AuxStruct54 Γ fun a => (v a, w a) :=
  ((k.aux_sym_7902 Γ ι κ fun _ => 0).2.2.2.2.1 fun a => (v a, w a)).2 ⟨aux_sym_6589, hw⟩
theorem aux_sym_8899 {v : ∀ a, ι a × κ a} (aux_sym_6589 : AuxStruct54 Γ v) : (AuxStruct54 Γ fun a => (v a).1) ∧ AuxStruct54 Γ fun a => (v a).2 := ((k.aux_sym_7902 Γ ι κ fun _ => 0).2.2.2.2.1 v).1 aux_sym_6589
theorem aux_sym_3261 {v w : ∀ a, ι a} (aux_sym_6589 : AuxStruct54 Γ v) (hw : AuxStruct54 Γ w) : aux_sym_4950 Γ fun a => v a = w a :=
  k.aux_sym_297 (((k.aux_sym_7902 Γ ι ι fun _ => 0).2.2.2.2.2.2.1 v aux_sym_6589).2.2.2.1 w hw)
section
variable [∀ a, Fintype (ι a)] (t : aux_sym_6522 Γ ι)
include t
theorem aux_lem_13968 {R : (Γ.aux_sym_9982 ι).α → Prop} (h : aux_sym_4950 (Γ.aux_sym_9982 ι) R) : aux_sym_4950 Γ fun a => ∀ i, R ⟨a, i⟩ := (k.aux_sym_8004.2.2 Γ ι t).1 (fun a i => R ⟨a, i⟩) h
theorem aux_lem_8766 {R : (Γ.aux_sym_5049 ι).α → Prop} (h : aux_sym_4950 (Γ.aux_sym_5049 ι) R) : aux_sym_4950 Γ fun a => ∀ x, R ⟨a, x⟩ := ((k.aux_sym_8004.2.2 Γ ι t).2 (fun a x => R ⟨a, x⟩) h).1
theorem aux_sym_60 {R : (Γ.aux_sym_5049 ι).α → Prop} (h : aux_sym_4950 (Γ.aux_sym_5049 ι) R) {X : (Γ.aux_sym_9982 ι).α → ℂ} (hx : aux_sym_2464 (Γ.aux_sym_9982 ι) X) : aux_sym_4950 Γ fun a => R ⟨a, fun i => X ⟨a, i⟩⟩ :=
  ((k.aux_sym_8004.2.2 Γ ι t).2 (fun a x => R ⟨a, x⟩) h).2 (fun a i => X ⟨a, i⟩) hx
end
theorem aux_sym_5283 {R : (U Γ).α → Prop} (h : aux_sym_4950 (U Γ) R) (hF : aux_sym_2464 Γ F) : aux_sym_4950 Γ fun a => R ⟨a, fun _ => F a⟩ :=
  (k.aux_sym_60 (k.aux_sym_8463 Γ) h (k.aux_decl_176 (k.aux_sym_4537 Γ fun _ => Unit) hF) :)
theorem aux_sym_353 (Γ : AuxStruct232) : aux_sym_2464 (U Γ) fun z => z.2 () :=
  (k.aux_sym_2072 (k.aux_sym_4233 Γ fun _ => Unit) (k.mid (U Γ)) (aux_decl_271 (Γ := U Γ) (ι := fun _ => Unit) (fun _ => ()) fun _ => rfl) :)
theorem aux_sym_8840 (h : aux_sym_2464 Γ F) : aux_sym_2464 (U Γ) fun z => F z.1 := (k.aux_decl_176 (k.aux_sym_255 Γ) h :)
theorem eq (hF : aux_sym_2464 Γ F) (hG : aux_sym_2464 Γ G) : aux_sym_4950 Γ fun a => F a = G a := (k.aux_sym_5283 (R := fun z => z.2 () = G z.1) hG hF :)
theorem of_complex_lem_787 [∀ a, Fintype (ι a)] (t : aux_sym_6522 Γ ι) {E : (Γ.aux_sym_5049 ι).α → ℂ} (hE : aux_sym_2464 (Γ.aux_sym_5049 ι) E) {X : (Γ.aux_sym_9982 ι).α → ℂ} (hx : aux_sym_2464 (Γ.aux_sym_9982 ι) X) :
    aux_sym_2464 Γ fun a => E ⟨a, fun i => X ⟨a, i⟩⟩ :=
  (k.aux_sym_60 (k.aux_decl_309 (k.aux_sym_255 Γ) t) (k.eq (k.aux_decl_176 (k.aux_sym_192 (U Γ) fun z => ι z.1) (k.aux_sym_353 Γ)) (k.aux_decl_176 (k.aux_sym_2765 ι (k.aux_sym_255 Γ)) hE)) (k.aux_sym_10539 hx (k.aux_sym_255 Γ)) :)
theorem aux_decl_508 (κ : Γ.α → Type) [∀ a, aux_decl_845 (κ a)] [∀ a, Fintype (ι a)] (t : aux_sym_6522 Γ ι) {φ : ((Γ.aux_sym_5049 ι).aux_sym_9982 fun z => κ z.1).α → ℂ}
    (hφ : aux_sym_2464 ((Γ.aux_sym_5049 ι).aux_sym_9982 fun z => κ z.1) φ) (h : aux_sym_328 Γ Δ σ) {Y : (Δ.aux_sym_9982 fun b => ι (σ b)).α → ℂ} (hY : aux_sym_2464 (Δ.aux_sym_9982 fun b => ι (σ b)) Y)
    {i : ∀ b, κ (σ b)} (hi : AuxStruct54 Δ i) : aux_sym_2464 Δ fun b => φ ⟨⟨σ b, fun l => Y ⟨b, l⟩⟩, i b⟩ :=
  (k.of_complex_lem_787 (k.aux_decl_309 h t) (k.aux_sym_2072 hφ (k.aux_sym_2765 ι h) (k.aux_decl_179 (k.aux_sym_192 Δ fun b => ι (σ b)) hi)) hY :)
end K
end aux_sym_4970.AuxNs6503
