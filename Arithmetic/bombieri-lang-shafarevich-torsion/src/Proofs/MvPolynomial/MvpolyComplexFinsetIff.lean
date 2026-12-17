import Proofs.MvPolynomial.MvpolyComplexOption2

set_option autoImplicit false
noncomputable section
namespace aux_sym_7646.E.aux_sym_5369
open MvPolynomial aux_sym_4970 aux_sym_4970.AuxStruct245 aux_sym_4970.MvpolyComplexNs9 aux_sym_4033.aux_sym_7037.aux_sym_10384

theorem aux_decl_153 {V : Type} [Fintype V] (q : MvPolynomial V ℂ) (b : ℕ) : q.IsHomogeneous b ↔ ∀ x : V → ℂ, ∑ i, x i * eval x (pderiv i q) = b * eval x q := by
  classical
  have e : ∀ (q : MvPolynomial V ℂ) α, (∑ i, X i * pderiv i q).coeff α = (α.degree : ℕ) * q.coeff α := fun q α => by
    induction q using MvPolynomial.induction_on' with
    | monomial m r =>
      rw [Finset.sum_congr rfl fun i _ => X_mul_pderiv_monomial, ← Finset.sum_smul, ← Finsupp.degree_eq_sum, ← map_nsmul, coeff_monomial, coeff_monomial]
      split_ifs with h
      · rw [h, nsmul_eq_mul]
      · rw [mul_zero]
    | add p q a b =>
      have ad : ∀ u v : MvPolynomial V ℂ, (u + v).coeff α = u.coeff α + v.coeff α := fun u v => (lcoeff ℂ α).map_add u v
      simp only [map_add, mul_add, Finset.sum_add_distrib, ad, a, b]
  refine ⟨fun h x => by simpa using congrArg (eval x) h.sum_X_mul_pderiv, fun h => q.as_sum ▸ IsHomogeneous.sum _ _ _ fun α m => isHomogeneous_monomial _ ?_⟩
  have := e q α
  rw [show ∑ i, X i * pderiv i q = C (b : ℂ) * q from MvPolynomial.funext fun x => by simpa using h x, coeff_C_mul] at this
  exact_mod_cast (mul_right_cancel₀ (mem_support_iff.1 m) this).symm

variable (K : AuxStruct41) {Γ Δ : AuxStruct232} {σ : Δ.α → Γ.α} {V J : Γ.α → Type} [∀ a, aux_decl_845 (V a)] [∀ a, aux_decl_845 (J a)] {b : Γ.α → ℕ} {q f : ∀ a, MvPolynomial (V a) ℂ} {Z : Γ.α → Set ℂ}
include K
theorem aux_decl_298 (m : aux_sym_328 Γ Δ σ) {G : ∀ a, J a → MvPolynomial (V a) ℂ} (h : aux_sym_3715 (Γ.aux_sym_9982 J) fun z => G z.1 z.2) {j : ∀ z, J (σ z)} (hj : AuxStruct54 Δ j) : aux_sym_3715 Δ fun z => G (σ z) (j z) :=
  (aux_sym_5409 K (((K.mor Γ J).2.2.2.2.2 Δ σ m).2.1 j hj) h :)
variable [∀ a, Fintype (V a)] (t : aux_sym_6522 Γ V)
include t
theorem aux_sym_6817 {Φ : ∀ a, V a → Prop} (h : ∀ Δ σ, aux_sym_328 Γ Δ σ → ∀ i : ∀ z, V (σ z), AuxStruct54 Δ i → aux_sym_4950 Δ fun z => Φ (σ z) (i z)) : aux_sym_4950 Γ fun a => ∃ i, Φ a i :=
  aux_sym_8502 K t (P := fun z => Φ z.1 z.2) (h _ _ (aux_lem_409 K Γ V) _ (aux_decl_434 K Γ V))
theorem aux_sym_2891 {F : ∀ a, V a → ℂ} (h : ∀ Δ σ, aux_sym_328 Γ Δ σ → ∀ i : ∀ z, V (σ z), AuxStruct54 Δ i → aux_sym_2464 Δ fun z => F (σ z) (i z)) : aux_sym_2464 Γ fun a => ∑ i, F a i :=
  aux_sym_10448 K t (F := fun z => F z.1 z.2) (h _ _ (aux_lem_409 K Γ V) _ (aux_decl_434 K Γ V))
theorem complex_mem_lem_64 {y : ∀ a, V a → ℂ} (h : aux_sym_3583 Γ y) : AuxStruct23 Γ fun a => {u : Unit → ℂ | u () ∈ insert 0 (Set.range (y a))} :=
  aux_lem_6434 K (eq K (aux_decl_227 K Γ) (aux_decl_148 K _)) (aux_sym_6817 K (aux_sym_9633 K (aux_sym_5312 K Γ fun _ => Unit) t) (Φ := fun z i => y z.1 i = z.2 ()) fun _ _ m _ hi =>
    eq K (aux_sym_2443 K (aux_decl_406 K (aux_sym_5312 K Γ fun _ => Unit) m) h hi) (aux_sym_5665 K m (aux_decl_227 K Γ)))
theorem aux_sym_56 (aux_sym_5944 : AuxStruct23 Γ fun a => {u : Unit → ℂ | u () ∈ Z a}) (h : aux_sym_3715 Γ q) : aux_sym_4950 Γ fun a => ∀ α, (q a).coeff α ∈ Z a :=
  aux_decl_314 (of_complex_lem_592 K (aux_sym_4131 K Γ) (aux_decl_375 K ((K.aux_sym_5331 Γ V t).2 q h).2.1 aux_sym_5944)) fun a => ⟨fun p _ ⟨m, e⟩ => (e ▸ p m : _ ∈ Z a), fun p α => p (fun _ => (q a).coeff α) ⟨α, rfl⟩⟩
theorem aux_eq_lem_7371 (h : aux_sym_3715 Γ q) (h' : aux_sym_3715 Γ f) : aux_sym_4950 Γ fun a => q a = f a := aux_decl_314 (of_complex_lem_592 K t (eq K h.2 h'.2)) fun _ => MvPolynomial.funext_iff
theorem aux_sym_1389 (h : aux_sym_3715 Γ q) : aux_sym_4950 Γ fun a => q a = 0 := aux_decl_314 (of_complex_lem_592 K t (eq K h.2 (aux_decl_148 K _))) fun _ => by simp only [MvPolynomial.funext_iff, map_zero]
theorem aux_decl_671 (h : aux_sym_3715 Γ q) (hb : aux_sym_4937 Γ b) : aux_sym_4950 Γ fun a => (q a).totalDegree ≤ b a :=
  aux_decl_314 (aux_sym_1878 K (aux_sym_4196 K (aux_sym_10865 K t) hb) (Φ := fun a c => q a = aux_decl_339 c) fun Δ _ m c hc => aux_eq_lem_7371 K (aux_sym_9633 K m t) (aux_sym_5409 K m h) (((K.aux_sym_5331 Δ _ (aux_sym_9633 K m t)).1 _ (aux_sym_4826 K m hb)).2.1 c hc))
    fun a => ((K.aux_sym_5331 Γ V t).1 b hb).1 a _
theorem hom (h : aux_sym_3715 Γ q) (hb : aux_sym_4937 Γ b) : aux_sym_4950 Γ fun a => (q a).IsHomogeneous (b a) :=
  aux_decl_314 (aux_sym_7835 K t (Φ := fun a x => ∑ i, x i * eval x (pderiv i (q a)) = b a * eval x (q a)) fun _ σ m x hx => eq K
    (aux_sym_2891 K (aux_sym_9633 K m t) (F := fun z i => x z i * eval (x z) (pderiv i (q (σ z)))) fun _ _ m' _ hi => aux_sym_255 K (aux_sym_2443 K m' hx hi)
      (aux_sym_1783 K (aux_sym_9633 K (aux_decl_406 K m m') t) (mvpoly_lem_192 K (aux_sym_9633 K (aux_decl_406 K m m') t) (aux_sym_5409 K (aux_decl_406 K m m') h) hi) (aux_sym_1632 K m' hx)))
    (aux_sym_255 K (aux_sym_5630 K (aux_sym_4826 K m hb)) (aux_sym_1783 K (aux_sym_9633 K m t) (aux_sym_5409 K m h) hx))) fun _ => aux_decl_153 _ _
variable [∀ a, Fintype (J a)] (t' : aux_sym_6522 Γ J) (hb : aux_sym_4937 Γ b)
include t' hb
theorem aux_sym_10624 {P : ∀ a, (J a → MvPolynomial (V a) ℂ) → Prop} (h : ∀ Δ σ (q : ∀ z, J (σ z) → MvPolynomial (V (σ z)) ℂ), aux_sym_328 Γ Δ σ →
    (aux_sym_3715 (Δ.aux_sym_9982 fun z => J (σ z)) fun z => q z.1 z.2) → aux_sym_4950 Δ fun z => P (σ z) (q z)) : aux_sym_4950 Γ fun a => ∃ q, (∀ j, (q j).totalDegree ≤ b a) ∧ P a q := by
  refine aux_decl_314 (aux_sym_1878 K (aux_sym_10172 K t' (aux_sym_4196 K (aux_sym_10865 K t) hb)) (Φ := fun a c => P a fun j => aux_decl_339 fun w => c (j, w)) fun Δ σ m c hc => h Δ σ _ m ?_) fun a => ⟨fun ⟨q, d, p⟩ => ?_,
    fun ⟨c, p⟩ => ⟨_, fun j => (((K.aux_sym_5331 Γ V t).1 b hb).1 a _).2 ⟨_, rfl⟩, p⟩⟩
  · have m' := aux_lem_409 K Δ fun z => J (σ z)
    exact ((K.aux_sym_5331 _ _ (aux_sym_9633 K (aux_decl_406 K m m') t)).1 _ (aux_sym_4826 K (aux_decl_406 K m m') hb)).2.1 (fun z w => c z.1 (z.2, w)) (aux_lem_28074 K (aux_sym_1632 K m' hc) (aux_decl_434 K Δ fun z => J (σ z)))
  · choose c hc using fun j => (((K.aux_sym_5331 Γ V t).1 b hb).1 a _).1 (d j)
    exact ⟨fun u => c u.1 u.2, (funext hc : q = _) ▸ p⟩
theorem aux_sym_4150 {H : ∀ a, J a → MvPolynomial (V a) ℂ} (hH : aux_sym_3715 (Γ.aux_sym_9982 J) fun z => H z.1 z.2) (aux_sym_5944 : AuxStruct23 Γ fun a => {u : Unit → ℂ | u () ∈ Z a}) (hf : aux_sym_3715 Γ f) :
    aux_sym_4950 Γ fun a => ∃ q : J a → MvPolynomial (V a) ℂ, (∀ j, (q j).totalDegree ≤ b a ∧ ∀ α, (q j).coeff α ∈ Z a) ∧ f a = ∑ j, q j * H a j :=
  aux_decl_314 (aux_sym_10624 K t t' hb (P := fun a q => (∀ j α, (q j).coeff α ∈ Z a) ∧ ∀ x, eval x (f a) = ∑ j, eval x (q j) * eval x (H a j)) fun _ σ q m hq => aux_sym_5420 K
    (aux_sym_5436 K (aux_sym_9633 K m t') (Φ := fun z j => ∀ α, (q z j).coeff α ∈ Z (σ z)) fun _ _ m' _ hj => aux_sym_56 K (aux_sym_9633 K (aux_decl_406 K m m') t) (pS K (aux_decl_406 K m m') aux_sym_5944) (aux_decl_298 K m' hq hj))
    (aux_sym_7835 K (aux_sym_9633 K m t) (Φ := fun z x => eval x (f (σ z)) = ∑ j, eval x (q z j) * eval x (H (σ z) j)) fun _ τ m' x hx => eq K (aux_sym_1783 K (aux_sym_9633 K (aux_decl_406 K m m') t) (aux_sym_5409 K (aux_decl_406 K m m') hf) hx)
      (aux_sym_2891 K (aux_sym_9633 K (aux_decl_406 K m m') t') (F := fun z j => eval (x z) (q (τ z) j) * eval (x z) (H (σ (τ z)) j)) fun _ _ m'' _ hj =>
        aux_sym_255 K (aux_sym_1783 K (aux_sym_9633 K (aux_decl_406 K m (aux_decl_406 K m' m'')) t) (aux_decl_298 K (aux_decl_406 K m' m'') hq hj) (aux_sym_1632 K m'' hx)) (aux_sym_1783 K (aux_sym_9633 K (aux_decl_406 K m (aux_decl_406 K m' m'')) t) (aux_decl_298 K (aux_decl_406 K m (aux_decl_406 K m' m'')) hH hj) (aux_sym_1632 K m'' hx)))))
    fun _ => exists_congr fun _ => by simp only [forall_and, and_assoc, MvPolynomial.funext_iff, map_sum, map_mul]

end aux_sym_7646.E.aux_sym_5369
