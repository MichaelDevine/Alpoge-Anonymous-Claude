module
public import Proofs.WittVector.WittNumberFieldPlace2

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_309.AuxNs5257
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243

section Substitution
variable {γ α α' ι S T : Type} [CommRing S] [CommRing T]

theorem aeval_eq_of_mvpoly_lem_64 (k : α → α') (f : ι → MvPolynomial α S) (P : MvPolynomial ι ℤ) :
    rename k (aeval f P) = aeval (rename k ∘ f) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => simp [hP]

theorem eval_eq_of_mvpoly_ring_hom_lem_13 (f : S →+* T) (c : γ → S) (y : α → T) (P : MvPolynomial (γ ⊕ α) ℤ) :
    eval₂ f y (specialize c P) = aux_sym_636 (f ∘ c) y P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [specialize, aux_sym_636]; exact map_intCast (eval₂Hom f y) a
  | add P Q hP hQ => simp_all [specialize, aux_sym_636]
  | mul_X P i hP =>
    rcases i with g | l <;> simp_all [specialize, aux_sym_636]

theorem eval_eq_of_mvpoly_lem_10 (c : γ → S) (y : α → S) (P : MvPolynomial (γ ⊕ α) ℤ) :
    eval y (specialize c P) = aux_sym_636 c y P := by
  exact eval_eq_of_mvpoly_ring_hom_lem_13 (RingHom.id S) c y P

theorem eq_of_mvpoly_ring_hom_lem_28 (f : S →+* T) (c : γ → S) (P : MvPolynomial (γ ⊕ α) ℤ) :
    map f (specialize c P) = specialize (f ∘ c) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [specialize]
  | add P Q hP hQ => simp_all [specialize]
  | mul_X P i hP =>
    rcases i with g | l <;> simp_all [specialize]

theorem of_mvpoly_lem_168 (f : S →+* T) (c : γ → S) (x : α → S) (P : MvPolynomial (γ ⊕ α) ℤ) :
    f (aux_sym_636 c x P) = aux_sym_636 (f ∘ c) (f ∘ x) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [aux_sym_636]
  | add P Q hP hQ => simp_all [aux_sym_636]
  | mul_X P i hP =>
    rcases i with g | l <;> simp_all [aux_sym_636]

theorem eq_of_mvpoly_lem_119 (c : γ → S) (k : α → α') (P : MvPolynomial (γ ⊕ α) ℤ) :
    specialize c (rename (Sum.map id k) P) = rename k (specialize c P) := by
  simp only [specialize, aeval_rename, aeval_eq_of_mvpoly_lem_64]
  refine congrArg (fun f => aeval f P) ?_
  funext x
  rcases x with g | a <;> simp

theorem eq_of_mvpoly_lem_22 {σ : Type} (c : γ → S) (k : σ → α) (Q : MvPolynomial σ ℤ) :
    specialize c (rename (Sum.inr ∘ k) Q) = rename k (map (Int.castRingHom S) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [specialize]
  | add P Q hP hQ => simp_all [specialize]
  | mul_X P i hP => simp_all [specialize]

end Substitution

section AuxNs6835
variable {γ α β σ μ R : Type} [CommRing R]

def mvpolyDef_288 (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (a E : ℕ)
    (mon : μ → σ →₀ ℕ) : β ⊕ Bool ⊕ μ × μ → MvPolynomial (γ ⊕ auxDef_117 α β μ) ℤ
  | .inl l => rename (Sum.map id (Sum.inl ∘ Sum.inl)) den * X (.inr (.inl (.inr l))) -
      rename (Sum.map id (Sum.inl ∘ Sum.inl)) (num l)
  | .inr (.inl false) => X (.inr (.inr (.inl 1))) - X (.inr (.inr (.inl 0))) * rename (Sum.map id (Sum.inl ∘ Sum.inl)) den
  | .inr (.inl true) => X (.inr (.inr (.inl 2))) - X (.inr (.inl (.inl u))) ^ a * X (.inr (.inr (.inl 1))) ^ E
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (.inr (b, i, true))))) -
      (X (.inr (.inr (.inr (.inl b)))) * rename (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e) (monomial (mon i) 1) +
        X (.inr (.inr (.inl 3))) * X (.inr (.inr (.inr (.inr (b, i, false))))))

theorem of_mvpoly_lem_392 (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α)
    (a E : ℕ) (mon : μ → σ →₀ ℕ) (c : γ → R) (q : β ⊕ Bool ⊕ μ × μ) :
    specialize c (mvpolyDef_288 den num e u a E mon q) =
      mvpolyDef_41 (specialize c den) (fun l => specialize c (num l)) e u a E mon q := by
  have hX : ∀ v : auxDef_117 α β μ, specialize c (X (Sum.inr v) : MvPolynomial (γ ⊕ auxDef_117 α β μ) ℤ) = X v := fun v => by
    simp [specialize]
  have hsub : ∀ P Q : MvPolynomial (γ ⊕ auxDef_117 α β μ) ℤ, specialize c (P - Q) = specialize c P - specialize c Q :=
    fun P Q => map_sub _ P Q
  have aux_sym_1264 : ∀ P Q : MvPolynomial (γ ⊕ auxDef_117 α β μ) ℤ, specialize c (P + Q) = specialize c P + specialize c Q :=
    fun P Q => map_add _ P Q
  have hmul : ∀ P Q : MvPolynomial (γ ⊕ auxDef_117 α β μ) ℤ, specialize c (P * Q) = specialize c P * specialize c Q :=
    fun P Q => map_mul _ P Q
  have aux_sym_5406 : ∀ (P : MvPolynomial (γ ⊕ auxDef_117 α β μ) ℤ) (m : ℕ), specialize c (P ^ m) = specialize c P ^ m :=
    fun P m => map_pow _ P m
  rcases q with l | b | ⟨b, i⟩
  · simp only [mvpolyDef_288, mvpolyDef_41, hsub, hmul, hX, eq_of_mvpoly_lem_119]
  · cases b <;> simp only [mvpolyDef_288, mvpolyDef_41, hsub, hmul, aux_sym_5406, hX, eq_of_mvpoly_lem_119]
  · simp only [mvpolyDef_288, mvpolyDef_41, hsub, aux_sym_1264, hmul, hX]
    rw [show (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e : σ → γ ⊕ auxDef_117 α β μ) = Sum.inr ∘ (Sum.inl ∘ Sum.inl ∘ e) from rfl,
      eq_of_mvpoly_lem_22]
    simp

def auxDef_8385 (z : α ⊕ β → R) (ζ G U w : R) (t : μ → R) (v : μ → μ → R) (y : μ → R) : auxDef_117 α β μ → R
  | .inl l => z l
  | .inr (.inl j) => ![ζ, G, U, w] j
  | .inr (.inr (.inl b)) => t b
  | .inr (.inr (.inr (b, i, false))) => v b i
  | .inr (.inr (.inr (b, i, true))) => t b * y i + w * v b i

theorem eval_eq_zero_of_mvpoly_lem_8 (den : MvPolynomial α R) (num : β → MvPolynomial α R) (e : σ → α) (u : α) (a E : ℕ)
    (mon : μ → σ →₀ ℕ) (z : α ⊕ β → R) (ζ w : R) (t : μ → R) (v : μ → μ → R)
    (hrel : ∀ l, eval (z ∘ Sum.inl) den * z (.inr l) = eval (z ∘ Sum.inl) (num l)) (q : β ⊕ Bool ⊕ μ × μ) :
    eval (auxDef_8385 z ζ (ζ * eval (z ∘ Sum.inl) den) (z (.inl u) ^ a * (ζ * eval (z ∘ Sum.inl) den) ^ E) w t v
      (fun i => eval (fun s => z (.inl (e s))) (monomial (mon i) 1))) (mvpolyDef_41 den num e u a E mon q) = 0 := by
  rcases q with l | b | ⟨b, i⟩
  · simp only [mvpolyDef_41, map_sub, map_mul, eval_rename, eval_X]
    rw [sub_eq_zero]
    exact hrel l
  · cases b <;> simp [mvpolyDef_41, eval_rename, auxDef_8385, Function.comp_def]
  · simp [mvpolyDef_41, eval_rename, auxDef_8385, Function.comp_def]

end AuxNs6835

end aux_sym_5167.V.aux_sym_309.AuxNs5257
