module

public import Proofs.Norm.NormFinsetCard

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs429
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace AuxNs2204
variable {H D : Type} [Fintype H] [Fintype D] [AddCommGroup H]

def auxDef_10998 (p : Option (Bool × H)) (b : Bool) : Bool × H ⊕ Bool := p.elim (.inr b) fun s => cond b (.inr s.1) (.inl s)

lemma sum_lt_lem_9 {𝓦 : AuxNs4427} {Λ : Type} {z : ℕ} (cl : Bool → Fin z → Λ) (s : H → ℕ) :
    aux_sym_8586 (11 * ∑ f, s f) auxDef_10998 (fun p => p.elim (∑ f, s f) fun t => s t.2) fun x : Bool × H ⊕ Bool → Λ → 𝓦.W =>
      aux_sym_294 (∀ t : Σ f, {j : Fin z // j < s f},
        x (.inl (false, t.1)) (cl false t.2) = x (.inl (true, t.1)) (cl true t.2)) := by
  have e : card (Σ f, {j : Fin z // j < s f}) ≤ ∑ f, s f := by
    rw [Fintype.card_sigma]; exact sum_le_sum fun _ _ => aux_lem_19702
  have E := fun a b => aux_sym_7879.aux_decl_391 (𝓦 := 𝓦) (J := Σ f, {j : Fin z // j < s f}) (a := a) (b := b) (en := auxDef_10998 (H := H))
  refine (((E _ (fun _ => .inr false) (fun t => some (some (false, t.1))) fun _ =>
    ⟨false, true, rfl, rfl⟩).trans (E _ (fun _ => .inr true) (fun _ => some none) fun _ =>
    ⟨false, true, rfl, rfl⟩)).trans (E _ _ (fun t => some (some (true, t.1))) fun _ =>
    ⟨true, false, rfl, rfl⟩) _ _ _).mono (by omega) ?_
  rintro (_ | ⟨_ | _, u⟩)
  · simpa using e
  all_goals simp only [sum_eq_lem_83, Fintype.sum_sigma]; simpa using aux_lem_19702

variable {X X' : Type} [Fintype X] [Fintype X']

def aux_sym_370 (π' : D → Equiv.Perm X') (s : D × Bool) : Equiv.Perm X' := cond s.2 (π' s.1) 1
def aux_decl_967 (π' : D → Equiv.Perm X') (v : D → X' → H) (o : X') (s : D × Bool) : H := cond s.2 (v s.1 ((π' s.1)⁻¹ o)) 0
def auxDef_412 (π' : D → Equiv.Perm X') (ε : X' × H ≃ X) (v : D → X' → H) (o : X') (p : (D × Bool) × H) : X :=
  ε ((aux_sym_370 π' p.1)⁻¹ o, p.2 - aux_decl_967 π' v o p.1)

lemma sum_eq_lem_855 (π' : D → Equiv.Perm X') (ε : X' × H ≃ X) (v : D → X' → H) (φ : D → X → ℕ) :
    ∑ o, ∑ p : (D × Bool) × H, φ p.1.1 (auxDef_412 π' ε v o p) = 2 * ∑ k, ∑ x, φ k x := by
  have k : ∀ p : D × Bool, ∑ o, ∑ f, φ p.1 (auxDef_412 π' ε v o (p, f)) = ∑ x, φ p.1 x := fun p => by
    rw [← ε.sum_comp, Fintype.sum_prod_type, ← Equiv.sum_comp (aux_sym_370 π' p)⁻¹ fun o => ∑ f, φ p.1 (ε (o, f))]
    exact sum_congr rfl fun o _ => (Equiv.subRight (aux_decl_967 π' v o p)).sum_comp fun f => φ p.1 (ε ((aux_sym_370 π' p)⁻¹ o, f))
  simp only [Fintype.sum_prod_type (α₂ := H)]
  rw [sum_comm]
  simp only [k]
  simp [Fintype.sum_prod_type, mul_sum]

lemma card_sum_lt_lem_4 (port : D × Bool ↪ H) {𝒜 : AuxNs6218} {R Λ : Type} [Fintype R] [Fintype Λ] {π : D → Equiv.Perm X}
    {π' : D → Equiv.Perm X'} {ε : X' × H ≃ X} {v : D → X' → H} (hL : Lift π π' ε v) {c c₁ N B : ℕ}
    {AuxStruct77 : (R → F) → Prop} {V : (R → F) → (𝒜.aux_sym_5128 → 𝒜.W) → aux_sym_7418} {cl : D → Bool → Fin 𝒜.z → Λ}
    {n : D → X → (R → F) → ℕ} (ho : ∀ k o, aux_sym_3631 𝒜.Γ c₁ fun ω f => n k (ε (o, f)) ω)
    (hz : ∀ k o ω, 11 * ∑ f, n k (ε (o, f)) ω ≤ 𝒜.z) (hB : ∀ ω, AuxStruct77 ω → ∑ k, ∑ x, n k x ω ≤ B)
    (h : AuxStruct23 𝒜 c N AuxStruct77 V fun ω a => aux_sym_294 (∀ k x (j : Fin 𝒜.z), j < n k x ω →
      a (aux_sym_9551 π k false x) (cl k false j) = a (aux_sym_9551 π k true x) (cl k true j))) :
    ∃ (Λ' : Type) (_ : Fintype Λ') (ce : D → Bool → Fin 𝒜.z → Λ')
      (ci : X' → (D × Bool) × H → Bool → Fin 𝒜.z → Λ'),
      AuxStruct23 𝒜 (c + c₁ + (card D * (2 * card H + 2) + 2 * card H + 6)) (N + (2 * card H + 2) * (11 * B)) AuxStruct77 V
        fun ω (a : X → Λ' → 𝒜.W) => aux_sym_294 ((∀ k o (j : Fin 𝒜.z), j < ∑ f, n k (ε (o, f)) ω →
          a (ε (o, port (k, false))) (ce k false j) = a (ε (π' k o, port (k, true))) (ce k true j)) ∧
          ∀ o p (j : Fin 𝒜.z), j < n p.1.1 (auxDef_412 π' ε v o p) ω →
            a (ε (o, auxDef_290 port p false)) (ci o p false j) = a (ε (o, auxDef_290 port p true)) (ci o p true j)) := by
  have s := AuxStruct23.rw (N' := 11 * B) (aux_sym_6097 := fun _ _ => 1) (en := auxDef_10998)
    (fun k s o => s.elim (fun s => aux_sym_9551 π k s.1 (ε (o, s.2))) fun b => ε (aux_sym_9551 π' k b o, port (k, b)))
    (by
      rintro k (s | b) o o' h
      exacts [congrArg Prod.fst (ε.injective (aux_injective_lem_229 _ _ _ h)), aux_injective_lem_229 _ _ _ (congrArg Prod.fst (ε.injective h))])
    ho (fun k s x => aux_sym_294 (∀ t : Σ f, {j : Fin 𝒜.z // j < s f},
      x (.inl (false, t.1)) (cl k false t.2) = x (.inl (true, t.1)) (cl k true t.2)))
    (fun k s p => p.elim (∑ f, s f) fun t => s t.2) (fun k s => 11 * ∑ f, s f)
    (fun k o ω => ⟨by
      have := hz k o ω
      rintro (_ | p)
      · exact le_trans (by simp only [Option.elim]; omega) this
      · have k := single_le_sum (f := fun f => n k (ε (o, f)) ω) (fun _ _ => zero_le) (mem_univ p.2)
        exact le_trans (by simp only [Option.elim]; omega) this,
      hz k o ω, sum_lt_lem_9 (𝓦 := 𝒜.auxDef_573) (cl k) _⟩)
    (fun ω hω => by
      have := hB ω hω
      simp only [← ε.sum_comp, Fintype.sum_prod_type] at this
      simp only [← mul_sum]
      omega)
    (h.congr fun ω a => by
      simp only [one_mul, prod_eq_lem_128, Sigma.forall, Subtype.forall, ε.surjective.forall, Prod.forall]
      rfl)
  refine ⟨_, _, fun k b j => .inr ((k, .inr b), .inl (none, j)), fun o p b j => .inr ((p.1.1,
    cond b (.inr p.1.2) (.inl (p.1.2, p.2 - aux_decl_967 π' v o p.1))), .inl (some (p.1.2, p.2 - aux_decl_967 π' v o p.1), j)),
    (s.mono (by simp; omega) (by simp)).congr fun ω a => ?_⟩
  simp only [one_mul, aux_sym_10366.AuxStruct114, Option.forall, forall_and]
  refine aux_eq_lem_4920 (and_congr Iff.rfl ⟨fun H k o ⟨b, f⟩ j => ?_, fun H o ⟨⟨k, b⟩, u⟩ j => ?_⟩)
  · have := H (aux_sym_370 π' (k, b) o) ((k, b), f + aux_decl_967 π' v (aux_sym_370 π' (k, b) o) (k, b)) j
    cases b <;> simpa [auxDef_412, aux_sym_370, aux_decl_967, auxDef_290, auxDef_10998, aux_sym_9551, hL.1] using this
  · have := H k ((aux_sym_370 π' (k, b))⁻¹ o) (b, u - aux_decl_967 π' v o (k, b)) j
    cases b <;> simpa [auxDef_412, aux_sym_370, aux_decl_967, auxDef_290, auxDef_10998, aux_sym_9551, hL.1] using this

end AuxNs2204

end
end aux_sym_4249.AuxNs385.AuxNs429
