import Proofs.MvPolynomial.MvpolyComplexFinset3
import Proofs.MvPolynomial.MvpolyMatrixComplexMem

set_option autoImplicit false
noncomputable section
namespace aux_sym_7646.C.aux_sym_5369
open MvPolynomial aux_sym_4970 aux_sym_4970.AuxStruct245 aux_sym_4970.MvpolyComplexNs9 aux_sym_4033.aux_sym_7037.aux_sym_10384 aux_sym_7646.E
attribute [local irreducible] aux_sym_3715 aux_sym_2464 aux_sym_4950 AuxStruct54 aux_sym_6522 aux_sym_328

variable (K : AuxStruct41) {Γ : AuxStruct232} {V A B I : Γ.α → Type} [∀ a, aux_decl_845 (V a)] [∀ a, aux_decl_845 (A a)] [∀ a, aux_decl_845 (B a)] [∀ a, aux_decl_845 (I a)] [∀ a, Fintype (V a)]
  (t : aux_sym_6522 Γ V) {x : ∀ a, V a → ℂ} {E m : Γ.α → ℕ} {S : ∀ a, Set (V a → ℂ)}
include K t

theorem aux_sym_3308 {f : ∀ a, MvPolynomial (V a) ℂ} (hf : aux_sym_3715 Γ f) (hx : aux_sym_3583 Γ x) {w : ∀ a, V a → ℂ} (hw : aux_sym_3583 Γ w) :
    aux_sym_2464 Γ fun a => ∑ i, eval (x a) (pderiv i (f a)) * w a i :=
  aux_sym_8298.aux_decl_436 K t (x := fun a i => eval (x a) (pderiv i (f a)) * w a i) fun _ σ m _ hi =>
    aux_sym_255 K (aux_sym_1783 K (x := fun b => x (σ b)) (aux_sym_9633 K m t) (mvpoly_lem_192 K (aux_sym_9633 K m t) (aux_sym_5409 K m hf) hi) (aux_sym_1632 K m hx)) (aux_sym_2443 K m hw hi)

theorem aux_decl_176 {h : ∀ a, V a × A a → MvPolynomial (V a) ℂ} {M : ∀ a, A a × B a → MvPolynomial (V a) ℂ} (hh : aux_sym_3715 (Γ.aux_sym_9982 fun a => V a × A a) fun z => h z.1 z.2)
    (hM : aux_sym_3715 (Γ.aux_sym_9982 fun a => A a × B a) fun z => M z.1 z.2) (hE : aux_sym_4937 Γ E) (hm : aux_sym_4937 Γ m) (hx : aux_sym_3583 Γ x) {u u' : ∀ a, V a × A a} {κ : ∀ a, B a} (hu : AuxStruct54 Γ u)
    (hu' : AuxStruct54 Γ u') (hκ : AuxStruct54 Γ κ) : aux_sym_2464 Γ fun a => x a (u' a).1 ^ E a * eval (x a) (h a (u a)) * eval (x a) (M a ((u' a).2, κ a)) ^ m a := by
  have a1 := aux_sym_9569 K (aux_sym_2072 K hx (aux_sym_8050 K hu').1) hE
  have a2 := aux_sym_1783 K (x := x) t (aux_sym_3149.aux_sym_3799 K (G := h) hh hu) hx
  have a3 := aux_sym_1783 K (x := x) t (aux_sym_3149.aux_sym_3799 K (G := M) hM (aux_sym_2935 K (aux_sym_8050 K hu').2 hκ)) hx
  exact aux_sym_255 K (aux_sym_255 K a1 a2) (aux_sym_9569 K a3 hm)

variable [∀ a, Fintype (A a)] [∀ a, Fintype (B a)] [∀ a, Fintype (I a)] (aux_sym_6470 : aux_sym_6522 Γ A) (aux_sym_1948 : aux_sym_6522 Γ B) (aux_sym_2576 : aux_sym_6522 Γ I)

include aux_sym_6470 aux_sym_1948 in
theorem aux_sym_8265 (s : AuxStruct23 Γ S) {h : ∀ a, V a × A a → MvPolynomial (V a) ℂ} {M : ∀ a, A a × B a → MvPolynomial (V a) ℂ}
    (hh : aux_sym_3715 (Γ.aux_sym_9982 fun a => V a × A a) fun z => h z.1 z.2) (hM : aux_sym_3715 (Γ.aux_sym_9982 fun a => A a × B a) fun z => M z.1 z.2) (hE : aux_sym_4937 Γ E) (hm : aux_sym_4937 Γ m) {u : ∀ a, V a × A a} (hu : AuxStruct54 Γ u) :
    aux_sym_4950 Γ fun a => ∀ v : (V a × A a) × B a, ∀ x ∈ S a, x v.1.1 ^ E a * eval x (h a (u a)) * eval x (M a (v.1.2, v.2)) ^ m a =
      x (u a).1 ^ E a * eval x (h a v.1) * eval x (M a ((u a).2, v.2)) ^ m a := by
  refine aux_sym_5436 K (aux_sym_10172 K (aux_sym_10172 K t aux_sym_6470) aux_sym_1948) fun Δ σ n v aux_sym_6589 => ?_
  refine aux_sym_3149.aux_sym_6180 K (aux_sym_9633 K n t) (pS K n s) (Φ := fun b x => x (v b).1.1 ^ E (σ b) * eval x (h (σ b) (u (σ b))) * eval x (M (σ b) ((v b).1.2, (v b).2)) ^ m (σ b) =
    x (u (σ b)).1 ^ E (σ b) * eval x (h (σ b) (v b).1) * eval x (M (σ b) ((u (σ b)).2, (v b).2)) ^ m (σ b)) fun Θ τ n' x hx => ?_
  have c := aux_decl_406 K n n'
  have k := fun u u' hu hu' => aux_decl_176 K (aux_sym_9633 K c t) (h := fun b => h (σ (τ b))) (M := fun b => M (σ (τ b))) (aux_sym_3149.aux_sym_1208 K c (G := h) hh) (aux_sym_3149.aux_sym_1208 K c (G := M) hM)
    (aux_sym_4826 K c hE) (aux_sym_4826 K c hm) hx (u := u) (u' := u') hu hu' (aux_sym_2382 K n' (aux_sym_8050 K aux_sym_6589).2 :)
  exact eq K (k _ _ (aux_sym_2382 K c hu :) (aux_sym_2382 K n' (aux_sym_8050 K aux_sym_6589).1 :)) (k _ _ (aux_sym_2382 K n' (aux_sym_8050 K aux_sym_6589).1 :) (aux_sym_2382 K c hu :))

variable {g : ∀ a, I a → MvPolynomial (V a) ℂ} (hg : aux_sym_3715 (Γ.aux_sym_9982 I) fun z => g z.1 z.2) (hx : aux_sym_3583 Γ x) {w : ∀ a, B a → V a → ℂ}
  (hw : aux_sym_3583 Γ fun a (u : B a × V a) => w a u.1 u.2)
include aux_sym_1948 aux_sym_2576 hg hx hw

theorem aux_decl_35 : aux_sym_4950 Γ fun a => ∀ b j, ∑ i, eval (x a) (pderiv i (g a j)) * w a b i = 0 := by
  refine aux_sym_5436 K aux_sym_1948 fun Δ σ n b hb => ?_
  refine aux_sym_5436 K (aux_sym_9633 K n aux_sym_2576) (Φ := fun z j => ∑ i, eval (x (σ z)) (pderiv i (g (σ z) j)) * w (σ z) (b z) i = 0) fun Θ τ n' j hj => ?_
  have c := aux_decl_406 K n n'
  exact eq K (aux_sym_3308 K (aux_sym_9633 K c t) (x := fun z => x (σ (τ z))) (aux_sym_3149.aux_sym_9366 K c (G := g) hg hj) (aux_sym_1632 K c hx) (aux_sym_8298.row K c (g := w) hw (aux_sym_2382 K n' hb :))) (aux_decl_148 K Θ)

theorem aux_sym_332 : aux_sym_4950 Γ fun a => ∀ c : I a → ℂ, ∑ i, c i * eval (x a) (g a i) = 0 →
    (∀ b, ∑ i, c i * ∑ j, eval (x a) (pderiv j (g a i)) * w a b j = 0) → c = 0 := by
  refine aux_sym_7835 K aux_sym_2576 fun Δ σ n c hc => aux_decl_375 K (eq K ?_ (aux_decl_148 K Δ)) (aux_decl_375 K ?_ ?_)
  · refine aux_sym_8298.aux_decl_436 K (aux_sym_9633 K n aux_sym_2576) (x := fun z i => c z i * eval (x (σ z)) (g (σ z) i)) fun Θ τ n' i hi => ?_
    have k := aux_decl_406 K n n'
    exact aux_sym_255 K (aux_sym_2443 K n' hc hi) (aux_sym_1783 K (x := fun z => x (σ (τ z))) (aux_sym_9633 K k t) (aux_sym_3149.aux_sym_9366 K k (G := g) hg hi) (aux_sym_1632 K k hx))
  · refine aux_sym_5436 K (aux_sym_9633 K n aux_sym_1948) (Φ := fun z b => ∑ i, c z i * ∑ j, eval (x (σ z)) (pderiv j (g (σ z) i)) * w (σ z) b j = 0)
      fun Θ τ n' b hb => eq K ?_ (aux_decl_148 K Θ)
    have k := aux_decl_406 K n n'
    refine aux_sym_8298.aux_decl_436 K (aux_sym_9633 K k aux_sym_2576) (x := fun z i => c (τ z) i * ∑ j, eval (x (σ (τ z))) (pderiv j (g (σ (τ z)) i)) * w (σ (τ z)) (b z) j)
      fun Λ ρ n'' i hi => ?_
    have k' := aux_decl_406 K k n''
    exact aux_sym_255 K (aux_sym_2443 K (aux_decl_406 K n' n'') hc hi) (aux_sym_3308 K (aux_sym_9633 K k' t) (x := fun z => x (σ (τ (ρ z)))) (aux_sym_3149.aux_sym_9366 K k' (G := g) hg hi) (aux_sym_1632 K k' hx)
      (aux_sym_8298.row K k' (g := w) hw (aux_sym_2382 K n'' hb :)))
  · exact aux_decl_314 (aux_sym_5436 K (aux_sym_9633 K n aux_sym_2576) (Φ := fun z i => c z i = 0) fun Θ τ n' i hi => eq K (aux_sym_2443 K n' hc hi) (aux_decl_148 K Θ)) fun _ => funext_iff

omit hx hw in
include aux_sym_6470 in
theorem ex (s : AuxStruct23 Γ S) {U : Γ.α → Type} [∀ a, aux_decl_845 (U a)] [∀ a, Fintype (U a)] (h_step_23122 : aux_sym_6522 Γ U) {h : ∀ a, A a × U a → MvPolynomial (V a) ℂ}
    (hh : aux_sym_3715 (Γ.aux_sym_9982 fun a => A a × U a) fun z => h z.1 z.2) : aux_sym_4950 Γ fun a => ∃ (x : V a → ℂ) (u : U a) (w : B a → V a → ℂ), x ∈ S a ∧
      (∀ b j, ∑ i, eval x (pderiv i (g a j)) * w b i = 0) ∧ ∀ c : A a → ℂ, ∑ i, c i * eval x (h a (i, u)) = 0 →
        (∀ b, ∑ i, c i * ∑ j, eval x (pderiv j (h a (i, u))) * w b j = 0) → c = 0 := by
  refine aux_sym_1878 K t fun Δ σ n x hx => ?_
  refine aux_sym_3149.aux_sym_6817 K (aux_sym_9633 K n h_step_23122) (Φ := fun z u => ∃ w : B (σ z) → V (σ z) → ℂ, x z ∈ S (σ z) ∧ (∀ b j, ∑ i, eval (x z) (pderiv i (g (σ z) j)) * w b i = 0) ∧
    ∀ c : A (σ z) → ℂ, ∑ i, c i * eval (x z) (h (σ z) (i, u)) = 0 → (∀ b, ∑ i, c i * ∑ j, eval (x z) (pderiv j (h (σ z) (i, u))) * w b j = 0) → c = 0)
    fun Θ τ n' u hu => ?_
  have k := aux_decl_406 K n n'
  refine aux_sym_8298.aux_sym_8863 K (aux_sym_9633 K k t) (aux_sym_9633 K k aux_sym_1948) (Φ := fun z w => x (τ z) ∈ S (σ (τ z)) ∧ (∀ b j, ∑ i, eval (x (τ z)) (pderiv i (g (σ (τ z)) j)) * w b i = 0) ∧
    ∀ c : A (σ (τ z)) → ℂ, ∑ i, c i * eval (x (τ z)) (h (σ (τ z)) (i, u z)) = 0 →
      (∀ b, ∑ i, c i * ∑ j, eval (x (τ z)) (pderiv j (h (σ (τ z)) (i, u z))) * w b j = 0) → c = 0) fun Λ ρ n'' w hw => ?_
  have k' := aux_decl_406 K k n''
  have aux_sym_10462 : aux_sym_3583 Λ fun z => x (τ (ρ z)) := (aux_sym_1632 K (aux_decl_406 K n' n'') hx :)
  have p := aux_sym_8298.aux_sym_8905 K (Γ := Λ) (G := fun z i => h (σ (τ (ρ z))) (i, u (ρ z))) fun _ _ o _ hi =>
    (aux_sym_3149.aux_sym_9366 K (aux_decl_406 K k' o) (G := h) hh (aux_sym_2935 K hi (aux_sym_2382 K (aux_decl_406 K n'' o) hu :) :) :)
  exact aux_sym_5420 K (aux_sym_208 K (aux_sym_9633 K k' t) (S := fun z => S (σ (τ (ρ z)))) (pS K k' s) aux_sym_10462) (aux_sym_5420 K
    (aux_decl_35 K (aux_sym_9633 K k' t) (aux_sym_9633 K k' aux_sym_1948) (aux_sym_9633 K k' aux_sym_2576) (g := fun z => g (σ (τ (ρ z)))) (aux_sym_3149.aux_sym_1208 K k' (G := g) hg) aux_sym_10462 hw)
    (aux_sym_332 K (aux_sym_9633 K k' t) (aux_sym_9633 K k' aux_sym_1948) (aux_sym_9633 K k' aux_sym_6470) (g := fun z i => h (σ (τ (ρ z))) (i, u (ρ z))) p aux_sym_10462 hw))
end aux_sym_7646.C.aux_sym_5369
