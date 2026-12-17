import Proofs.MvPolynomial.MvpolyComplexComputableDefs
import Proofs.Derivation.DerivationMvpolyFinrank2

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace aux_sym_4970.AuxNs1030
open MvPolynomial aux_sym_4970.AuxStruct245 Classical
structure aux_sym_2402 : Prop where
  mor : mvpolyComplexDef_18
  aux_sym_8004 : auxDef_1853
  aux_sym_7902 : auxDef_7525
  num : AuxNs1720
  aux_sym_8752 : complexOptionSumDef_4
theorem aux_lem_20538 {Γ : AuxStruct232} {P Q : Γ.α → Prop} (e : ∀ a, P a ↔ Q a) (h : aux_sym_4950 Γ Q) : aux_sym_4950 Γ P := let ⟨R, g, q⟩ := h; ⟨R, g, fun a => (e a).trans (q a)⟩
theorem aux_lem_32443 {Γ : AuxStruct232} {F G : Γ.α → ℂ} (e : ∀ a, F a = G a) (h : aux_sym_2464 Γ G) : aux_sym_2464 Γ F := (_root_.funext e : F = G) ▸ h
namespace aux_sym_2402
variable (k : aux_sym_2402) {Γ Δ : AuxStruct232} {ι : Γ.α → Type} [∀ a, aux_decl_845 (ι a)] {σ : Δ.α → Γ.α} {N : Γ.α → ℕ}
include k
theorem aux_sym_9982 (ι : Γ.α → Type) [∀ a, aux_decl_845 (ι a)] : aux_sym_328 Γ (Γ.aux_sym_9982 ι) Sigma.fst := (k.mor Γ ι).2.1
theorem aux_sym_5049 (ι : Γ.α → Type) [∀ a, aux_decl_845 (ι a)] : aux_sym_328 Γ (Γ.aux_sym_5049 ι) Sigma.fst := (k.mor Γ ι).2.2.1
theorem aux_decl_271 (ι : Γ.α → Type) [∀ a, aux_decl_845 (ι a)] : AuxStruct54 (Γ.aux_sym_9982 ι) fun z => z.2 := (k.mor Γ ι).2.2.2.1
theorem aux_decl_40 (ι : Γ.α → Type) [∀ a, aux_decl_845 (ι a)] : aux_sym_3583 (Γ.aux_sym_5049 ι) fun z => z.2 := (k.mor Γ ι).2.2.2.2.1
theorem aux_sym_283 (h : aux_sym_328 Γ Δ σ) {F : Γ.α → ℂ} (f : aux_sym_2464 Γ F) : aux_sym_2464 Δ fun b => F (σ b) := ((k.mor Γ fun _ => Unit).2.2.2.2.2 Δ σ h).2.2.2.2.1 F f
theorem aux_sym_10818 (h : aux_sym_328 Γ Δ σ) (t : aux_sym_6522 Γ ι) : aux_sym_6522 Δ fun b => ι (σ b) := ((k.mor Γ ι).2.2.2.2.2 Δ σ h).2.2.2.2.2.2.1 t
theorem aux_decl_266 (h : aux_sym_328 Γ Δ σ) {v : ∀ a, ι a} (d : AuxStruct54 Γ v) : AuxStruct54 Δ fun b => v (σ b) := ((k.mor Γ ι).2.2.2.2.2 Δ σ h).2.2.2.2.2.2.2.1 v d
theorem pp (h : aux_sym_328 Γ Δ σ) {P : ∀ a, MvPolynomial (ι a) ℂ} (p : aux_sym_3715 Γ P) : aux_sym_3715 Δ fun b => P (σ b) := ((k.mor Γ ι).2.2.2.2.2 Δ σ h).2.2.2.2.2.2.2.2 P p
theorem aux_sym_2072 (h : aux_sym_328 Γ Δ σ) {x : ∀ a, ι a → ℂ} (hx : aux_sym_3583 Γ x) {v : ∀ b, ι (σ b)} (d : AuxStruct54 Δ v) : aux_sym_2464 Δ fun b => x (σ b) (v b) :=
  k.aux_sym_283 (((k.mor Γ ι).2.2.2.2.2 Δ σ h).2.1 v d) hx
theorem aux_sym_2167 (h : aux_sym_328 Γ Δ σ) {x : ∀ a, ι a → ℂ} (hx : aux_sym_3583 Γ x) : aux_sym_3583 Δ fun b => x (σ b) :=
  k.aux_sym_2072 (Δ := Δ.aux_sym_9982 fun b => ι (σ b)) (σ := fun z => σ z.1) (((k.mor Γ ι).2.2.2.2.2 Δ σ h).1 _ _ (k.aux_sym_9982 _)) hx (k.aux_decl_271 _)
theorem aux_decl_227 (Γ : AuxStruct232) : aux_sym_2464 (Γ.aux_sym_5049 fun _ => Unit) fun z => z.2 () :=
  k.aux_sym_2072 (σ := id) (k.mor _ fun _ => Unit).1 (k.aux_decl_40 fun _ : Γ.α => Unit) (v := fun _ => ()) ⟨fun _ => 0, Primrec.const _, fun _ => rfl⟩
theorem aux_sym_7755 (Γ : AuxStruct232) (z : ℤ) : aux_sym_2464 Γ fun _ => (z : ℂ) := k.aux_sym_8752.2.1 Γ (fun _ => z) ⟨fun _ => aux_decl_845.cd z, Primrec.const _, fun _ => rfl⟩
theorem aux_sym_65 (Γ : AuxStruct232) : aux_sym_2464 Γ fun _ => 0 := aux_lem_32443 (fun _ => Int.cast_zero.symm) (k.aux_sym_7755 Γ 0)
theorem aux_sym_173 (Γ : AuxStruct232) : aux_sym_2464 Γ fun _ => 1 := aux_lem_32443 (fun _ => Int.cast_one.symm) (k.aux_sym_7755 Γ 1)
theorem aux_lem_440 {P : Γ.α → Prop} (p : aux_sym_4950 Γ P) : aux_sym_4950 Γ fun a => ¬ P a := (k.aux_sym_8004.1 Γ P P p).1
theorem aux_sym_5420 {P Q : Γ.α → Prop} (p : aux_sym_4950 Γ P) (q : aux_sym_4950 Γ Q) : aux_sym_4950 Γ fun a => P a ∧ Q a := (k.aux_sym_8004.1 Γ P Q p).2 q
theorem eq {F G : Γ.α → ℂ} (f : aux_sym_2464 Γ F) (g : aux_sym_2464 Γ G) : aux_sym_4950 Γ fun a => F a = G a := (k.aux_sym_8752.1 Γ F G f g).1
theorem mul {F G : Γ.α → ℂ} (f : aux_sym_2464 Γ F) (g : aux_sym_2464 Γ G) : aux_sym_2464 Γ fun a => F a * G a := (k.aux_sym_8752.1 Γ F G f g).2.2.1
theorem aux_lem_591 {F G : Γ.α → ℂ} {P : Γ.α → Prop} [DecidablePred P] (p : aux_sym_4950 Γ P) (f : aux_sym_2464 Γ F) (g : aux_sym_2464 Γ G) : aux_sym_2464 Γ fun a => if P a then F a else G a :=
  (k.aux_sym_8752.1 Γ F G f g).2.2.2.2.2 P p
theorem aux_decl_190 {v v' : ∀ a, ι a} (d : AuxStruct54 Γ v) (d' : AuxStruct54 Γ v') : aux_sym_4950 Γ fun a => v a = v' a :=
  k.aux_sym_8004.2.1 Γ _ (((k.aux_sym_7902 Γ ι ι Γ.enc).2.2.2.2.2.2.1 v d).2.2.2.1 v' d')
theorem aux_sym_10448 {v : ∀ a, ι a} (d : AuxStruct54 Γ v) : AuxStruct54 Γ fun a => some (v a) := ((k.aux_sym_7902 Γ ι ι Γ.enc).2.2.2.2.2.2.1 v d).1
theorem AuxNs283 {w : ∀ a, Fin (N a) → ι a} {i : ∀ a, Fin (N a)} (d : AuxStruct54 Γ w) (d' : AuxStruct54 Γ i) : AuxStruct54 Γ fun a => w a (i a) := (k.aux_sym_7902 Γ ι ι N).2.2.2.2.2.1 w i d d'
theorem aux_sym_6746 (n : aux_sym_4937 Γ N) : aux_sym_6522 Γ fun a => Fin (N a) := (k.aux_sym_7902 Γ (fun _ => Unit) (fun _ => Unit) N).2.1 n
theorem aux_sym_8248 (t : aux_sym_6522 Γ ι) (n : aux_sym_4937 Γ N) : aux_sym_6522 Γ fun a => Fin (N a) → Option (ι a) :=
  ((k.aux_sym_7902 Γ (fun a => Option (ι a)) ι N).2.2.1 ((k.aux_sym_7902 Γ ι ι N).2.2.1 t).1).2.1 n
variable [∀ a, Fintype (ι a)] (t : aux_sym_6522 Γ ι)
include t
theorem aux_sym_39 {x : ∀ a, ι a → ℂ} (h : aux_sym_3583 Γ x) : aux_sym_2464 Γ fun a => ∑ i, x a i := (k.aux_sym_8752.2.2.2 Γ ι t x h).1
theorem aux_decl_100 {x : ∀ a, ι a → ℂ} (h : aux_sym_3583 Γ x) : aux_sym_2464 Γ fun a => ∏ i, x a i := (k.aux_sym_8752.2.2.2 Γ ι t x h).2.1
theorem aux_sym_5436 {P : ∀ a, ι a → Prop} (h : aux_sym_4950 (Γ.aux_sym_9982 ι) fun z => P z.1 z.2) : aux_sym_4950 Γ fun a => ∀ i, P a i := (k.aux_sym_8004.2.2 Γ ι t).1 P h
theorem aux_sym_7835 {P : ∀ a, (ι a → ℂ) → Prop} (h : aux_sym_4950 (Γ.aux_sym_5049 ι) fun z => P z.1 z.2) : aux_sym_4950 Γ fun a => ∀ x, P a x := ((k.aux_sym_8004.2.2 Γ ι t).2 P h).1
theorem aux_sym_117 {w : ∀ a, Fin (N a) → Option (ι a)} (d : AuxStruct54 Γ w) {x : ∀ a, ι a → ℂ} (h : aux_sym_3583 Γ x) : aux_sym_3583 Γ fun a j => (w a j).elim 1 (x a) :=
  k.aux_sym_2072 (k.aux_sym_9982 fun a => Fin (N a)) (k.aux_sym_8752.2.2.2 Γ ι t x h).2.2.1 (v := fun z => w z.1 z.2) (k.AuxNs283 (k.aux_decl_266 (k.aux_sym_9982 _) d) (k.aux_decl_271 _))
theorem aux_decl_215 {P : ∀ a, MvPolynomial (ι a) ℂ} (p : aux_sym_3715 Γ P) : aux_sym_4950 Γ fun a => IsUnit (P a) :=
  aux_lem_20538 (fun a => aux_iff_lem_1376 (P a)) (k.aux_sym_7835 t (P := fun a x => ¬ eval x (P a) = 0) (k.aux_lem_440 (k.eq p.2 (k.aux_sym_65 _))))
variable (n : aux_sym_4937 Γ N)
include n
theorem aux_sym_176 {w : ∀ a, Fin (N a) → Option (ι a)} (d : AuxStruct54 Γ w) {x : ∀ a, ι a → ℂ} (h : aux_sym_3583 Γ x) : aux_sym_2464 Γ fun a => ∏ j, (w a j).elim 1 (x a) :=
  k.aux_decl_100 (k.aux_sym_6746 n) (k.aux_sym_117 t d h)
theorem ev {c : ∀ a, (Fin (N a) → Option (ι a)) → ℂ} (hc : aux_sym_3583 Γ c) {x : ∀ a, ι a → ℂ} (h : aux_sym_3583 Γ x) : aux_sym_2464 Γ fun a => eval (x a) (aux_sym_251 (c a)) :=
  aux_lem_32443 (fun a => aux_eq_lem_16546 (c a) (x a)) (k.aux_sym_39 (k.aux_sym_8248 t n) (x := fun a w => c a w * ∏ j, (w j).elim 1 (x a))
    (k.mul hc (k.aux_sym_176 (k.aux_sym_10818 (k.aux_sym_9982 _) t) (k.aux_decl_266 (k.aux_sym_9982 _) n) (k.aux_decl_271 _) (k.aux_sym_2167 (k.aux_sym_9982 _) h))))
theorem aux_sym_9569 {c : ∀ a, (Fin (N a) → Option (ι a)) → ℂ} (hc : aux_sym_3583 Γ c) : aux_sym_3715 Γ fun a => aux_sym_251 (c a) :=
  ⟨⟨N, n, fun a => (aux_iff_lem_586 _).2 ⟨c a, rfl⟩⟩, k.ev (k.aux_sym_10818 (k.aux_sym_5049 ι) t) (k.aux_decl_266 (k.aux_sym_5049 ι) n) (k.aux_sym_2167 (k.aux_sym_5049 ι) hc) (k.aux_decl_40 ι)⟩
theorem aux_decl_247 {w : ∀ a, Fin (N a) → Option (ι a)} (d : AuxStruct54 Γ w) {j : ∀ a, Fin (N a)} (aux_sym_8253 : AuxStruct54 Γ j) {i : ∀ a, ι a} (aux_sym_9439 : AuxStruct54 Γ i) {x : ∀ a, ι a → ℂ} (h : aux_sym_3583 Γ x) :
    aux_sym_2464 Γ fun a => ∏ l, if l = j a then (if w a l = some (i a) then 1 else 0) else (w a l).elim 1 (x a) :=
  k.aux_decl_100 (k.aux_sym_6746 n) (x := fun a l => if l = j a then (if w a l = some (i a) then 1 else 0) else (w a l).elim 1 (x a))
    (k.aux_lem_591 (k.aux_decl_190 (k.aux_decl_271 _) (k.aux_decl_266 (k.aux_sym_9982 _) aux_sym_8253)) (k.aux_lem_591 (k.aux_decl_190 (k.AuxNs283 (k.aux_decl_266 (k.aux_sym_9982 _) d) (k.aux_decl_271 _)) (k.aux_decl_266 (k.aux_sym_9982 _) (k.aux_sym_10448 aux_sym_9439))) (k.aux_sym_173 _) (k.aux_sym_65 _)) (k.aux_sym_117 t d h))
theorem aux_decl_328 {w : ∀ a, Fin (N a) → Option (ι a)} (d : AuxStruct54 Γ w) {i : ∀ a, ι a} (aux_sym_9439 : AuxStruct54 Γ i) {x : ∀ a, ι a → ℂ} (h : aux_sym_3583 Γ x) :
    aux_sym_2464 Γ fun a => ∑ j, ∏ l, if l = j then (if w a l = some (i a) then 1 else 0) else (w a l).elim 1 (x a) :=
  k.aux_sym_39 (k.aux_sym_6746 n) (x := fun a j => ∏ l, if l = j then (if w a l = some (i a) then 1 else 0) else (w a l).elim 1 (x a))
    (k.aux_decl_247 (k.aux_sym_10818 (k.aux_sym_9982 _) t) (k.aux_decl_266 (k.aux_sym_9982 _) n) (k.aux_decl_266 (k.aux_sym_9982 _) d) (k.aux_decl_271 _) (k.aux_decl_266 (k.aux_sym_9982 _) aux_sym_9439) (k.aux_sym_2167 (k.aux_sym_9982 _) h))
theorem aux_sym_3308 {c : ∀ a, (Fin (N a) → Option (ι a)) → ℂ} (hc : aux_sym_3583 Γ c) {i : ∀ a, ι a} (aux_sym_9439 : AuxStruct54 Γ i) {x : ∀ a, ι a → ℂ} (h : aux_sym_3583 Γ x) :
    aux_sym_2464 Γ fun a => eval (x a) (pderiv (i a) (aux_sym_251 (c a))) :=
  aux_lem_32443 (fun a => mvpoly_eval_eq_of_complex_lem_6 (c a) (i a) (x a)) (k.aux_sym_39 (k.aux_sym_8248 t n)
    (x := fun a w => c a w * ∑ j, ∏ l, if l = j then (if w l = some (i a) then 1 else 0) else (w l).elim 1 (x a))
    (k.mul hc (k.aux_decl_328 (k.aux_sym_10818 (k.aux_sym_9982 _) t) (k.aux_decl_266 (k.aux_sym_9982 _) n) (k.aux_decl_271 _) (k.aux_decl_266 (k.aux_sym_9982 _) aux_sym_9439) (k.aux_sym_2167 (k.aux_sym_9982 _) h))))
theorem aux_sym_1626 {M : Γ.α → ℕ} (m : aux_sym_4937 Γ M) {w : ∀ a, Fin (N a) → Option (ι a)} (d : AuxStruct54 Γ w) {w' : ∀ a, Fin (M a) → Option (ι a)} (d' : AuxStruct54 Γ w') :
    aux_sym_4950 Γ fun a => ∀ x : ι a → ℂ, ∏ j, (w a j).elim 1 x = ∏ j, (w' a j).elim 1 x :=
  k.aux_sym_7835 t (P := fun a x => ∏ j, (w a j).elim 1 x = ∏ j, (w' a j).elim 1 x) (k.eq (k.aux_sym_176 (k.aux_sym_10818 (k.aux_sym_5049 ι) t) (k.aux_decl_266 (k.aux_sym_5049 ι) n) (k.aux_decl_266 (k.aux_sym_5049 ι) d) (k.aux_decl_40 ι))
    (k.aux_sym_176 (k.aux_sym_10818 (k.aux_sym_5049 ι) t) (k.aux_decl_266 (k.aux_sym_5049 ι) m) (k.aux_decl_266 (k.aux_sym_5049 ι) d') (k.aux_decl_40 ι)))
theorem aux_decl_363 {M : Γ.α → ℕ} (m : aux_sym_4937 Γ M) {c : ∀ a, (Fin (N a) → Option (ι a)) → ℂ} (hc : aux_sym_3583 Γ c) {w : ∀ a, Fin (M a) → Option (ι a)} (d : AuxStruct54 Γ w) :
    aux_sym_2464 Γ fun a => ∑ w', if ∀ x : ι a → ℂ, ∏ j, (w' j).elim 1 x = ∏ j, (w a j).elim 1 x then c a w' else 0 :=
  k.aux_sym_39 (k.aux_sym_8248 t n) (x := fun a w' => if ∀ x : ι a → ℂ, ∏ j, (w' j).elim 1 x = ∏ j, (w a j).elim 1 x then c a w' else 0)
    (k.aux_lem_591 (k.aux_sym_1626 (k.aux_sym_10818 (k.aux_sym_9982 _) t) (k.aux_decl_266 (k.aux_sym_9982 _) n) (k.aux_decl_266 (k.aux_sym_9982 _) m) (k.aux_decl_271 _) (k.aux_decl_266 (k.aux_sym_9982 _) d)) hc (k.aux_sym_65 _))
theorem co {c : ∀ a, (Fin (N a) → Option (ι a)) → ℂ} (hc : aux_sym_3583 Γ c) {u : Γ.α → ℂ} (hu : aux_sym_2464 Γ u) : aux_sym_4950 Γ fun a => ∃ m, (aux_sym_251 (c a)).coeff m = u a :=
  have m : aux_sym_4937 Γ fun a => N a + 1 := (k.num.1 Γ N N n n).1 (fun a _ => a + 1) (Primrec.succ.comp Primrec.fst)
  aux_lem_20538 (fun a => complex_coeff_iff_lem_2 (c a) (u a)) (k.aux_lem_440 (k.aux_sym_5436 (k.aux_sym_8248 t m)
    (P := fun a w => ¬ u a = ∑ w', if ∀ x : ι a → ℂ, ∏ j, (w' j).elim 1 x = ∏ j, (w j).elim 1 x then c a w' else 0)
    (k.aux_lem_440 (k.eq (k.aux_sym_283 (k.aux_sym_9982 _) hu) (k.aux_decl_363 (k.aux_sym_10818 (k.aux_sym_9982 _) t) (k.aux_decl_266 (k.aux_sym_9982 _) n) (k.aux_decl_266 (k.aux_sym_9982 _) m) (k.aux_sym_2167 (k.aux_sym_9982 _) hc) (k.aux_decl_271 _))))))
theorem rep {P : ∀ a, MvPolynomial (ι a) ℂ} (p : aux_sym_3715 Γ P) (d : ∀ a, (P a).totalDegree ≤ N a) {Φ : ∀ a, MvPolynomial (ι a) ℂ → Prop}
    (h : aux_sym_4950 (Γ.aux_sym_5049 fun a => Fin (N a) → Option (ι a)) fun z => Φ z.1 (aux_sym_251 z.2)) : aux_sym_4950 Γ fun a => Φ a (P a) :=
  aux_lem_20538 (fun a => complex_option_iff_of_mvpoly_lem (d a) (Φ a)) (k.aux_sym_7835 (k.aux_sym_8248 t n) (P := fun a c => ¬ ((∀ x, eval x (P a) = eval x (aux_sym_251 c)) ∧ ¬ Φ a (aux_sym_251 c))) (k.aux_lem_440 (k.aux_sym_5420
    (k.aux_sym_7835 (k.aux_sym_10818 (k.aux_sym_5049 fun a => Fin (N a) → Option (ι a)) t) (P := fun z x => eval x (P z.1) = eval x (aux_sym_251 z.2))
      (k.eq (k.pp (k.aux_sym_5049 _) p).2 (k.aux_sym_9569 (k.aux_sym_10818 (k.aux_sym_5049 _) t) (k.aux_decl_266 (k.aux_sym_5049 _) n) (k.aux_decl_40 _)).2)) (k.aux_lem_440 h))))
theorem aux_sym_111 {P Q : ∀ a, MvPolynomial (ι a) ℂ} (p : aux_sym_3715 Γ P) (q : aux_sym_3715 Γ Q) : aux_sym_4950 Γ fun a => ∀ c' : (Fin (N a) → Option (ι a)) → ℂ,
    ¬ ((∀ x, eval x (P a) = eval x (Q a) * eval x (aux_sym_251 c')) ∧ ¬ IsUnit (Q a) ∧ ¬ IsUnit (aux_sym_251 c')) :=
  have t' := k.aux_sym_10818 (k.aux_sym_5049 fun a => Fin (N a) → Option (ι a)) t
  have r := k.aux_sym_9569 t' (k.aux_decl_266 (k.aux_sym_5049 _) n) (k.aux_decl_40 fun a => Fin (N a) → Option (ι a))
  k.aux_sym_7835 (k.aux_sym_8248 t n) (P := fun a c' => ¬ ((∀ x, eval x (P a) = eval x (Q a) * eval x (aux_sym_251 c')) ∧ ¬ IsUnit (Q a) ∧ ¬ IsUnit (aux_sym_251 c'))) (k.aux_lem_440 (k.aux_sym_5420
    (k.aux_sym_7835 t' (P := fun z x => eval x (P z.1) = eval x (Q z.1) * eval x (aux_sym_251 z.2)) (k.eq (k.pp (k.aux_sym_5049 _) p).2 (k.mul (k.pp (k.aux_sym_5049 _) q).2 r.2)))
    (k.aux_sym_5420 (k.aux_lem_440 (k.aux_decl_215 t' (k.pp (k.aux_sym_5049 _) q))) (k.aux_lem_440 (k.aux_decl_215 t' r)))))
theorem aux_sym_1508 {P : ∀ a, MvPolynomial (ι a) ℂ} (p : aux_sym_3715 Γ P) (d : ∀ a, (P a).totalDegree ≤ N a) {i : ∀ a, ι a} (aux_sym_9439 : AuxStruct54 Γ i) {x : ∀ a, ι a → ℂ} (h : aux_sym_3583 Γ x)
    {u : Γ.α → ℂ} (hu : aux_sym_2464 Γ u) : aux_sym_4950 Γ fun a => u a = eval (x a) (pderiv (i a) (P a)) :=
  k.rep t n p d (Φ := fun a R => u a = eval (x a) (pderiv (i a) R))
    (k.eq (k.aux_sym_283 (k.aux_sym_5049 _) hu) (k.aux_sym_3308 (k.aux_sym_10818 (k.aux_sym_5049 _) t) (k.aux_decl_266 (k.aux_sym_5049 _) n) (k.aux_decl_40 _) (k.aux_decl_266 (k.aux_sym_5049 _) aux_sym_9439) (k.aux_sym_2167 (k.aux_sym_5049 _) h)))
theorem aux_sym_56 {P : ∀ a, MvPolynomial (ι a) ℂ} (p : aux_sym_3715 Γ P) (d : ∀ a, (P a).totalDegree ≤ N a) {u : Γ.α → ℂ} (hu : aux_sym_2464 Γ u) : aux_sym_4950 Γ fun a => ∃ m, (P a).coeff m = u a :=
  k.rep t n p d (Φ := fun a R => ∃ m, R.coeff m = u a) (k.co (k.aux_sym_10818 (k.aux_sym_5049 _) t) (k.aux_decl_266 (k.aux_sym_5049 _) n) (k.aux_decl_40 _) (k.aux_sym_283 (k.aux_sym_5049 _) hu))
end aux_sym_2402

theorem aux_sym_5331 (mor : mvpolyComplexDef_18) (aux_sym_8004 : auxDef_1853) (aux_sym_7902 : auxDef_7525) (num : AuxNs1720) (aux_sym_8752 : complexOptionSumDef_4) : auxDef_4762 := by
  intro Γ ι _ _ t
  have k : aux_sym_2402 := ⟨mor, aux_sym_8004, aux_sym_7902, num, aux_sym_8752⟩
  refine ⟨fun N n => ⟨fun a R => aux_iff_lem_586 R, fun c hc => k.aux_sym_9569 t n hc, fun a T h => aux_sym_3750 T h⟩, fun P p => ?_⟩
  obtain ⟨N, n, d⟩ := p.1
  have m := k.aux_sym_5049 (Γ := Γ.aux_sym_5049 ι) fun _ => Unit
  have m' := k.aux_sym_5049 (Γ := Γ) fun _ => Unit
  refine ⟨fun i aux_sym_9439 => ⟨⟨N, n, fun a => (aux_lem_19154 _ _).trans (d a)⟩, ?_⟩, k.aux_sym_56 (k.aux_sym_10818 m' t) (k.aux_decl_266 m' n) (k.pp m' p) (fun z => d z.1) (k.aux_decl_227 Γ), ?_⟩
  · exact k.aux_sym_1508 (k.aux_sym_10818 m (k.aux_sym_10818 (k.aux_sym_5049 ι) t)) (k.aux_decl_266 m (k.aux_decl_266 (k.aux_sym_5049 ι) n)) (k.pp m (k.pp (k.aux_sym_5049 ι) p)) (fun z => d z.1.1) (k.aux_decl_266 m (k.aux_decl_266 (k.aux_sym_5049 ι) aux_sym_9439))
      (k.aux_sym_2167 m (k.aux_decl_40 ι)) (k.aux_decl_227 _)
  · exact aux_lem_20538 (fun a => aux_sym_6406 (d a)) (k.aux_sym_5420 (k.aux_lem_440 (k.aux_decl_215 t p)) (k.aux_sym_7835 (k.aux_sym_8248 t n) (P := fun a c => ∀ c' : (Fin (N a) → Option (ι a)) → ℂ,
      ¬ ((∀ x, eval x (P a) = eval x (aux_sym_251 c) * eval x (aux_sym_251 c')) ∧ ¬ IsUnit (aux_sym_251 c) ∧ ¬ IsUnit (aux_sym_251 c')))
      (k.aux_sym_111 (k.aux_sym_10818 (k.aux_sym_5049 _) t) (k.aux_decl_266 (k.aux_sym_5049 _) n) (k.pp (k.aux_sym_5049 _) p) (k.aux_sym_9569 (k.aux_sym_10818 (k.aux_sym_5049 _) t) (k.aux_decl_266 (k.aux_sym_5049 _) n) (k.aux_decl_40 _)))))

end aux_sym_4970.AuxNs1030
