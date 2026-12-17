import Proofs.MvPolynomial.MvpolyComplexOption2

set_option autoImplicit false
noncomputable section
namespace aux_sym_7646.E.aux_sym_8298
open MvPolynomial aux_sym_4970.AuxStruct245 aux_sym_4970.MvpolyComplexNs9 aux_sym_4033.aux_sym_7037.aux_sym_10384

variable (K : AuxStruct41) {Γ Δ : AuxStruct232} {σ : Δ.α → Γ.α} {ι κ : Γ.α → Type} [∀ a, aux_decl_845 (ι a)] [∀ a, aux_decl_845 (κ a)] {Z : Γ.α → Set ℂ}
include K

theorem aux_sym_7331 (m : aux_sym_328 Γ Δ σ) (aux_sym_5944 : AuxStruct23 Γ fun a => {u : Unit → ℂ | u () ∈ Z a}) {F : Δ.α → ℂ} (h : aux_sym_2464 Δ F) :
    aux_sym_4950 Δ fun b => F b ∈ Z (σ b) :=
  ((K.aux_sym_8004.2.2 Δ (fun _ => Unit) (aux_sym_4131 K Δ)).2 (fun b x => x () ∈ Z (σ b)) (pS K m aux_sym_5944 :)).2 (fun b _ => F b)
    (aux_sym_5665 K (aux_lem_409 K Δ fun _ => Unit) h :)

theorem aux_sym_10749 (h : ∀ (Δ : AuxStruct232) (σ : Δ.α → Γ.α), aux_sym_328 Γ Δ σ → ∀ c : Δ.α → ℂ, aux_sym_2464 Δ c → aux_sym_4950 Δ fun b => c b ∈ Z (σ b)) :
    AuxStruct23 Γ fun a => {u : Unit → ℂ | u () ∈ Z a} :=
  h (Γ.aux_sym_5049 fun _ => Unit) Sigma.fst (aux_sym_5312 K Γ fun _ => Unit) (fun z => z.2 ()) (aux_decl_227 K Γ)

theorem aux_sym_8905 {G : ∀ a, κ a → MvPolynomial (ι a) ℂ}
    (h : ∀ (Δ : AuxStruct232) (σ : Δ.α → Γ.α), aux_sym_328 Γ Δ σ → ∀ j : ∀ b, κ (σ b), AuxStruct54 Δ j → aux_sym_3715 Δ fun b => G (σ b) (j b)) :
    aux_sym_3715 (Γ.aux_sym_9982 κ) fun z => G z.1 z.2 := h _ _ (aux_lem_409 K Γ κ) _ (aux_decl_434 K Γ κ)

theorem e2 (m : aux_sym_328 Γ Δ σ) {g : ∀ a, κ a → ι a → ℂ} (hg : aux_sym_3583 Γ fun a (u : κ a × ι a) => g a u.1 u.2) {i : ∀ b, κ (σ b)}
    {j : ∀ b, ι (σ b)} (hi : AuxStruct54 Δ i) (hj : AuxStruct54 Δ j) : aux_sym_2464 Δ fun b => g (σ b) (i b) (j b) := (aux_sym_2443 K m hg (aux_sym_2935 K hi hj :) :)

theorem row (m : aux_sym_328 Γ Δ σ) {g : ∀ a, κ a → ι a → ℂ} (hg : aux_sym_3583 Γ fun a (u : κ a × ι a) => g a u.1 u.2) {i : ∀ b, κ (σ b)}
    (hi : AuxStruct54 Δ i) : aux_sym_3583 Δ fun b => g (σ b) (i b) := (aux_lem_28074 K (aux_sym_1632 K m hg :) hi :)

variable [∀ a, Fintype (ι a)] (t : aux_sym_6522 Γ ι)
include t

theorem aux_decl_436 {x : ∀ a, ι a → ℂ} (h : ∀ (Δ : AuxStruct232) (σ : Δ.α → Γ.α), aux_sym_328 Γ Δ σ → ∀ i : ∀ b, ι (σ b), AuxStruct54 Δ i → aux_sym_2464 Δ fun b => x (σ b) (i b)) :
    aux_sym_2464 Γ fun a => ∑ i, x a i := (K.aux_sym_8752.2.2.2 Γ ι t x (aux_sym_10083 K h)).1

theorem aux_lem_3202 [∀ a, DecidableEq (ι a)] {g g' : ∀ a, Matrix (ι a) (ι a) ℂ} (hg : aux_sym_3583 Γ fun a (u : ι a × ι a) => g a u.1 u.2)
    (hg' : aux_sym_3583 Γ fun a (u : ι a × ι a) => g' a u.1 u.2) : aux_sym_4950 Γ fun a => g a * g' a = 1 := by
  refine aux_decl_314 (P := fun a => ∀ i j, (i = j → ∑ k, g a i k * g' a k j = 1) ∧ (¬ i = j → ∑ k, g a i k * g' a k j = 0))
    (aux_sym_5436 K t fun Δ σ m i hi => aux_sym_5436 K (aux_sym_9633 K m t :) fun Θ τ m' j hj => ?_) fun a => Matrix.ext_iff.symm.trans
      (forall₂_congr fun i j => by rw [Matrix.mul_apply, Matrix.one_apply]; by_cases e : i = j <;> simp [e])
  have M := aux_decl_406 K m m'
  have s : aux_sym_2464 Θ fun c => ∑ k, g (σ (τ c)) (i (τ c)) k * g' (σ (τ c)) k (j c) := aux_decl_436 K (aux_sym_9633 K M t :) fun Ξ ρ m'' k hk =>
    (aux_sym_255 K (e2 K (aux_decl_406 K M m'' :) hg (aux_sym_2382 K (aux_decl_406 K m' m'' :) hi :) hk :) (e2 K (aux_decl_406 K M m'' :) hg' hk (aux_sym_2382 K m'' hj :) :) :)
  have d := aux_sym_6275 K (aux_sym_2382 K m' hi :) hj
  exact (aux_sym_5420 K (aux_decl_375 K d (eq K s (aux_decl_162 K Θ))) (aux_decl_375 K (aux_lem_440 K d) (eq K s (aux_decl_148 K Θ))) :)

variable [∀ a, Fintype (κ a)] (t' : aux_sym_6522 Γ κ) {Φ : ∀ a, (κ a → ι a → ℂ) → Prop}
  (h : ∀ (Δ : AuxStruct232) (σ : Δ.α → Γ.α), aux_sym_328 Γ Δ σ → ∀ x : ∀ b, κ (σ b) → ι (σ b) → ℂ,
    (aux_sym_3583 Δ fun b (u : κ (σ b) × ι (σ b)) => x b u.1 u.2) → aux_sym_4950 Δ fun b => Φ (σ b) (x b))
include t' h

theorem aux_sym_8863 : aux_sym_4950 Γ fun a => ∃ x, Φ a x :=
  aux_decl_314 (aux_sym_1878 K (aux_sym_10172 K t' t) (Φ := fun a x => Φ a fun i j => x (i, j)) fun Δ σ m x hx => h Δ σ m (fun b i j => x b (i, j)) hx)
    fun _ => ⟨fun ⟨x, e⟩ => ⟨fun u => x u.1 u.2, e⟩, fun ⟨_, e⟩ => ⟨_, e⟩⟩

theorem aux_decl_43 : aux_sym_4950 Γ fun a => ∀ x, Φ a x :=
  aux_decl_314 (aux_sym_7835 K (aux_sym_10172 K t' t) (Φ := fun a x => Φ a fun i j => x (i, j)) fun Δ σ m x hx => h Δ σ m (fun b i j => x b (i, j)) hx)
    fun _ => ⟨fun e _ => e _, fun e x => e fun u => x u.1 u.2⟩

end aux_sym_7646.E.aux_sym_8298
