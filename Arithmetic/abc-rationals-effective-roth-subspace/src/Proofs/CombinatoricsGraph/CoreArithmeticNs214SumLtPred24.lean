module

public import Proofs.CombinatoricsGraph.CoreArithmeticNs214Mono

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace WalshCayleyExpander
variable {H D : Type} [Fintype H] [Fintype D] [AddCommGroup H]

def IsSumLtPred24 (p : Option (Bool × H)) (b : Bool) : Bool × H ⊕ Bool := p.elim (.inr b) fun s => cond b (.inr s.1) (.inl s)

lemma combinatorics_graph_lt_of_sum_lem_4 {𝓦 : CoreArithmeticNs2594} {Λ : Type} {z : ℕ} (cl : Bool → Fin z → Λ) (s : H → ℕ) :
    CoreArithmeticNs3162 (11 * ∑ f, s f) IsSumLtPred24 (fun p => p.elim (∑ f, s f) fun t => s t.2) fun x : Bool × H ⊕ Bool → Λ → 𝓦.W =>
      propIndicator (∀ t : Σ f, {j : Fin z // j < s f},
        x (.inl (false, t.1)) (cl false t.2) = x (.inl (true, t.1)) (cl true t.2)) := by
  have e : card (Σ f, {j : Fin z // j < s f}) ≤ ∑ f, s f := by
    rw [Fintype.card_sigma]; exact sum_le_sum fun _ _ => card_le_lem_712
  have E := fun a b => CoreArithmeticNs2910.core_arithmetic_eq_lem_258 (𝓦 := 𝓦) (J := Σ f, {j : Fin z // j < s f}) (a := a) (b := b) (en := IsSumLtPred24 (H := H))
  refine (((E _ (fun _ => .inr false) (fun t => some (some (false, t.1))) fun _ =>
    ⟨false, true, rfl, rfl⟩).trans (E _ (fun _ => .inr true) (fun _ => some none) fun _ =>
    ⟨false, true, rfl, rfl⟩)).trans (E _ _ (fun t => some (some (true, t.1))) fun _ =>
    ⟨true, false, rfl, rfl⟩) _ _ _).mono (by omega) ?_
  rintro (_ | ⟨_ | _, u⟩)
  · simpa using e
  all_goals simp only [sum_eq_lem_294, Fintype.sum_sigma]; simpa using card_le_lem_712

variable {X X' : Type} [Fintype X] [Fintype X']

def absDef_30 (π' : D → Equiv.Perm X') (s : D × Bool) : Equiv.Perm X' := cond s.2 (π' s.1) 1
def sum_mem_lem_1990 (π' : D → Equiv.Perm X') (v : D → X' → H) (o : X') (s : D × Bool) : H := cond s.2 (v s.1 ((π' s.1)⁻¹ o)) 0
def sumDef_40 (π' : D → Equiv.Perm X') (ε : X' × H ≃ X) (v : D → X' → H) (o : X') (p : (D × Bool) × H) : X :=
  ε ((absDef_30 π' p.1)⁻¹ o, p.2 - sum_mem_lem_1990 π' v o p.1)

lemma sum_eq_lem_2408 (π' : D → Equiv.Perm X') (ε : X' × H ≃ X) (v : D → X' → H) (φ : D → X → ℕ) :
    ∑ o, ∑ p : (D × Bool) × H, φ p.1.1 (sumDef_40 π' ε v o p) = 2 * ∑ k, ∑ x, φ k x := by
  have k : ∀ p : D × Bool, ∑ o, ∑ f, φ p.1 (sumDef_40 π' ε v o (p, f)) = ∑ x, φ p.1 x := fun p => by
    rw [← ε.sum_comp, Fintype.sum_prod_type, ← Equiv.sum_comp (absDef_30 π' p)⁻¹ fun o => ∑ f, φ p.1 (ε (o, f))]
    exact sum_congr rfl fun o _ => (Equiv.subRight (sum_mem_lem_1990 π' v o p)).sum_comp fun f => φ p.1 (ε ((absDef_30 π' p)⁻¹ o, f))
  simp only [Fintype.sum_prod_type (α₂ := H)]
  rw [sum_comm]
  simp only [k]
  simp [Fintype.sum_prod_type, mul_sum]

lemma combinatorics_graph_prop_of_sum_lem_30 (port : D × Bool ↪ H) {𝒜 : CoreArithmeticNs3622} {R Λ : Type} [Fintype R] [Fintype Λ] {π : D → Equiv.Perm X}
    {π' : D → Equiv.Perm X'} {ε : X' × H ≃ X} {v : D → X' → H} (hL : Lift π π' ε v) {c c₁ N B : ℕ}
    {ArtinGaloisNs636 : (R → F) → Prop} {V : (R → F) → (𝒜.MatrixLinearNs1324 → 𝒜.W) → ConvexMeasureNs1494} {cl : D → Bool → Fin 𝒜.z → Λ}
    {n : D → X → (R → F) → ℕ} (ho : ∀ k o, CoreArithmeticNs1426 𝒜.Γ c₁ fun ω f => n k (ε (o, f)) ω)
    (hz : ∀ k o ω, 11 * ∑ f, n k (ε (o, f)) ω ≤ 𝒜.z) (hB : ∀ ω, ArtinGaloisNs636 ω → ∑ k, ∑ x, n k x ω ≤ B)
    (h : AbelianHeightsNs16 𝒜 c N ArtinGaloisNs636 V fun ω a => propIndicator (∀ k x (j : Fin 𝒜.z), j < n k x ω →
      a (combinatorics_graph_eq_lem_5482 π k false x) (cl k false j) = a (combinatorics_graph_eq_lem_5482 π k true x) (cl k true j))) :
    ∃ (Λ' : Type) (_ : Fintype Λ') (ce : D → Bool → Fin 𝒜.z → Λ')
      (ci : X' → (D × Bool) × H → Bool → Fin 𝒜.z → Λ'),
      AbelianHeightsNs16 𝒜 (c + c₁ + (card D * (2 * card H + 2) + 2 * card H + 6)) (N + (2 * card H + 2) * (11 * B)) ArtinGaloisNs636 V
        fun ω (a : X → Λ' → 𝒜.W) => propIndicator ((∀ k o (j : Fin 𝒜.z), j < ∑ f, n k (ε (o, f)) ω →
          a (ε (o, port (k, false))) (ce k false j) = a (ε (π' k o, port (k, true))) (ce k true j)) ∧
          ∀ o p (j : Fin 𝒜.z), j < n p.1.1 (sumDef_40 π' ε v o p) ω →
            a (ε (o, combinatoricsGraphDef_38 port p false)) (ci o p false j) = a (ε (o, combinatoricsGraphDef_38 port p true)) (ci o p true j)) := by
  have s := AbelianHeightsNs16.rw (N' := 11 * B) (PolynomialRingsNs1332 := fun _ _ => 1) (en := IsSumLtPred24)
    (fun k s o => s.elim (fun s => combinatorics_graph_eq_lem_5482 π k s.1 (ε (o, s.2))) fun b => ε (combinatorics_graph_eq_lem_5482 π' k b o, port (k, b)))
    (by
      rintro k (s | b) o o' h
      exacts [congrArg Prod.fst (ε.injective (inj_eq_lem_318 _ _ _ h)), inj_eq_lem_318 _ _ _ (congrArg Prod.fst (ε.injective h))])
    ho (fun k s x => propIndicator (∀ t : Σ f, {j : Fin 𝒜.z // j < s f},
      x (.inl (false, t.1)) (cl k false t.2) = x (.inl (true, t.1)) (cl k true t.2)))
    (fun k s p => p.elim (∑ f, s f) fun t => s t.2) (fun k s => 11 * ∑ f, s f)
    (fun k o ω => ⟨by
      have := hz k o ω
      rintro (_ | p)
      · exact le_trans (by simp only [Option.elim]; omega) this
      · have k := single_le_sum (f := fun f => n k (ε (o, f)) ω) (fun _ _ => zero_le) (mem_univ p.2)
        exact le_trans (by simp only [Option.elim]; omega) this,
      hz k o ω, combinatorics_graph_lt_of_sum_lem_4 (𝓦 := 𝒜.coreArithmeticDef_174) (cl k) _⟩)
    (fun ω hω => by
      have := hB ω hω
      simp only [← ε.sum_comp, Fintype.sum_prod_type] at this
      simp only [← mul_sum]
      omega)
    (h.congr fun ω a => by
      simp only [one_mul, prod_eq_lem_438, Sigma.forall, Subtype.forall, ε.surjective.forall, Prod.forall]
      rfl)
  refine ⟨_, _, fun k b j => .inr ((k, .inr b), .inl (none, j)), fun o p b j => .inr ((p.1.1,
    cond b (.inr p.1.2) (.inl (p.1.2, p.2 - sum_mem_lem_1990 π' v o p.1))), .inl (some (p.1.2, p.2 - sum_mem_lem_1990 π' v o p.1), j)),
    (s.mono (by simp; omega) (by simp)).congr fun ω a => ?_⟩
  simp only [one_mul, CombinatoricsGraphNs1028.PolynomialRingsNs712, Option.forall, forall_and]
  refine core_arithmetic_eq_lem_7614 (and_congr Iff.rfl ⟨fun H k o ⟨b, f⟩ j => ?_, fun H o ⟨⟨k, b⟩, u⟩ j => ?_⟩)
  · have := H (absDef_30 π' (k, b) o) ((k, b), f + sum_mem_lem_1990 π' v (absDef_30 π' (k, b) o) (k, b)) j
    cases b <;> simpa [sumDef_40, absDef_30, sum_mem_lem_1990, combinatoricsGraphDef_38, IsSumLtPred24, combinatorics_graph_eq_lem_5482, hL.1] using this
  · have := H k ((absDef_30 π' (k, b))⁻¹ o) (b, u - sum_mem_lem_1990 π' v o (k, b)) j
    cases b <;> simpa [sumDef_40, absDef_30, sum_mem_lem_1990, combinatoricsGraphDef_38, IsSumLtPred24, combinatorics_graph_eq_lem_5482, hL.1] using this

end WalshCayleyExpander

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
