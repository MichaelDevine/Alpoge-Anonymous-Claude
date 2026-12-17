module
public import Proofs.Finset.FinsetCardOption73

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace AuxNs3306
open AuxNs429

section vars
variable (Q B R X AuxStruct224 aux_sym_2264 aux_sym_10635 aux_sym_1456 : Type)
abbrev AuxNs27 := Q × R ⊕ Q × (Bool ⊕ AuxStruct224) ⊕ B × (Bool ⊕ AuxStruct224) ⊕ B × (R ⊕ X) ⊕ Q × aux_sym_2264 × aux_sym_1456 ⊕ B × aux_sym_10635 × aux_sym_1456
abbrev aux_sym_384 := Q × X ⊕ AuxNs27 Q B R X AuxStruct224 aux_sym_2264 aux_sym_10635 aux_sym_1456
variable {Q B R X AuxStruct224 aux_sym_2264 aux_sym_10635 aux_sym_1456}
def aux_sym_9334 (q : Q) : R ⊕ X → aux_sym_384 Q B R X AuxStruct224 aux_sym_2264 aux_sym_10635 aux_sym_1456 := Sum.elim (fun r => .inr (.inl (q, r))) fun i => .inl (q, i)
def aux_sym_9098 (q : Q) (t : Bool ⊕ AuxStruct224) : aux_sym_384 Q B R X AuxStruct224 aux_sym_2264 aux_sym_10635 aux_sym_1456 := .inr (.inr (.inl (q, t)))
def auxDef_11010 (b : B) (t : Bool ⊕ AuxStruct224) : aux_sym_384 Q B R X AuxStruct224 aux_sym_2264 aux_sym_10635 aux_sym_1456 := .inr (.inr (.inr (.inl (b, t))))
def aux_sym_3551 (b : B) (i : R ⊕ X) : aux_sym_384 Q B R X AuxStruct224 aux_sym_2264 aux_sym_10635 aux_sym_1456 := .inr (.inr (.inr (.inr (.inl (b, i)))))
def aux_sym_5654 (q : Q) (i : aux_sym_2264 × aux_sym_1456) : aux_sym_384 Q B R X AuxStruct224 aux_sym_2264 aux_sym_10635 aux_sym_1456 := .inr (.inr (.inr (.inr (.inr (.inl (q, i))))))
def auxDef_6665 (b : B) (i : aux_sym_10635 × aux_sym_1456) : aux_sym_384 Q B R X AuxStruct224 aux_sym_2264 aux_sym_10635 aux_sym_1456 := .inr (.inr (.inr (.inr (.inr (.inr (b, i))))))
def aux_sym_3555 {T : ℕ} {I Λ ι : Type} (v : I → Λ → ι) (z : zmodDef T → ι → F) (j : zmodDef T × I) (l : Λ) : F := z j.1 (v j.2 l)
end vars

variable {Q B R X AuxStruct224 aux_sym_2264 aux_sym_10635 aux_sym_1456 N : Type} {T : ℕ}

def aux_sym_3743 (e : R ↪ N) (p : R ⊕ X → F) : N ⊕ X → F :=
  Sum.elim (Function.extend e (fun r => p (.inl r)) 0) fun i => p (.inr i)
lemma aux_injective_lem_280 [Val] (e : R ↪ N) : (aux_sym_3743 (X := X) e).Injective := by
  intro p q h
  funext i
  rcases i with r | i
  · simpa [aux_sym_3743, e.injective.extend_apply] using congrFun h (.inl (e r))
  · simpa [aux_sym_3743] using congrFun h (.inr i)
lemma aux_lem_16557 [Val] {ι : Type} [Nonempty ι] (e : R ↪ N) (v : R ⊕ X → ι) (n : N ⊕ X) :
    aux_sym_9419 fun z : ι → F => aux_sym_3743 e (fun i => z (v i)) n := by
  rcases n with m | i
  · exact aux_lem_2087 e (fun r => v (.inl r)) m
  · exact ⟨v (.inr i), id, fun _ => rfl⟩

def aux_sym_249 (e : R ↪ N) (z : aux_sym_384 Q B R X AuxStruct224 aux_sym_2264 aux_sym_10635 aux_sym_1456 → F) :
    (Q ⊕ B) × ((Bool ⊕ AuxStruct224) ⊕ N ⊕ X) ⊕ (Q × aux_sym_2264 ⊕ B × aux_sym_10635) × aux_sym_1456 → F :=
  Sum.elim (fun p => p.1.elim (fun q => Sum.elim (fun t => z (aux_sym_9098 q t)) (aux_sym_3743 e fun i => z (aux_sym_9334 q i)) p.2)
      fun b => Sum.elim (fun t => z (auxDef_11010 b t)) (aux_sym_3743 e fun i => z (aux_sym_3551 b i)) p.2)
    fun p => p.1.elim (fun q => z (aux_sym_5654 q.1 (q.2, p.2))) fun b => z (auxDef_6665 b.1 (b.2, p.2))
lemma aux_lem_11008 [Val] (e : R ↪ N) (k) : aux_sym_9419 fun z : aux_sym_384 Q B R X AuxStruct224 aux_sym_2264 aux_sym_10635 aux_sym_1456 → F => aux_sym_249 e z k := by
  rcases k with ⟨q | b, (t | n)⟩ | ⟨⟨q, j⟩ | ⟨b, j⟩, w⟩
  · exact ⟨_, id, fun _ => rfl⟩
  · have : Nonempty (aux_sym_384 Q B R X AuxStruct224 aux_sym_2264 aux_sym_10635 aux_sym_1456) := ⟨aux_sym_9098 q (.inl true)⟩
    exact aux_lem_16557 e _ n
  · exact ⟨_, id, fun _ => rfl⟩
  · have : Nonempty (aux_sym_384 Q B R X AuxStruct224 aux_sym_2264 aux_sym_10635 aux_sym_1456) := ⟨auxDef_11010 b (.inl true)⟩
    exact aux_lem_16557 e _ n
  · exact ⟨_, id, fun _ => rfl⟩
  · exact ⟨_, id, fun _ => rfl⟩

variable [Val] [Fintype Q] [Fintype B] [Fintype R] [Fintype X] [Fintype AuxStruct224] [Fintype aux_sym_2264] [Fintype aux_sym_10635] [Fintype aux_sym_1456]

def aux_sym_7302 {aux_sym_2264 : Type} [Fintype aux_sym_2264] (E : (aux_sym_1456 → F) → aux_sym_7418) (w : aux_sym_2264 × aux_sym_1456 → F) : aux_sym_7418 := ∏ j, E fun i => w (j, i)

lemma prod_lem_32 (e : R ↪ N) (E : (aux_sym_1456 → F) → aux_sym_7418) (z : zmodDef T → aux_sym_384 Q B R X AuxStruct224 aux_sym_2264 aux_sym_10635 aux_sym_1456 → F) :
    both auxDef_5452 (prodDef_15 E) (fun g => aux_sym_249 e (z g)) =
      aux_sym_294 (AuxNs6062 (aux_sym_3555 aux_sym_9098 z) (aux_sym_3555 auxDef_11010 z) (fun j => aux_sym_3743 e (aux_sym_3555 aux_sym_9334 z j)) fun j => aux_sym_3743 e (aux_sym_3555 aux_sym_3551 z j)) *
        ((∏ j, aux_sym_7302 E (aux_sym_3555 aux_sym_5654 z j)) * ∏ j, aux_sym_7302 E (aux_sym_3555 auxDef_6665 z j)) := by
  unfold both auxDef_5452 prodDef_15
  rw [aux_lem_780]
  congr 1
  · apply aux_eq_lem_4920
    rw [aux_iff_lem_790 (ι := Unit) (fun _ => (Equiv.prodSumDistrib (zmodDef T) Q B).symm) (fun _ => Equiv.injective _)
      (fun j _ => ⟨(), Equiv.prodSumDistrib _ _ _ j, by simp⟩) (fun _ _ _ _ _ => rfl), forall_const]
    unfold AuxNs6062
    apply iff_of_eq
    congr 1 <;> funext i <;> rcases i with ⟨g, q⟩ | ⟨g, b⟩ <;> rfl
  · simp only [aux_sym_7302, Fintype.prod_sum_type, Fintype.prod_prod_type, prod_mul_distrib]
    rfl

def aux_sym_21 (cd : ℕ → AuxStruct224 → F) (aux_sym_5829 : R → Option (ℕ × Bool)) (σ σ₁ : ℕ) (R₀ : ((R ⊕ X) ⊕ aux_sym_2264 × aux_sym_1456 → F) → aux_sym_7418)
    (R₁ : ((R ⊕ X) ⊕ aux_sym_10635 × aux_sym_1456 → F) → aux_sym_7418) (z : zmodDef T → aux_sym_384 Q B R X AuxStruct224 aux_sym_2264 aux_sym_10635 aux_sym_1456 → F) : aux_sym_7418 :=
  aux_sym_294 (∀ j, ∑ q, aux_sym_4293 aux_sym_5829 (fun r => aux_sym_3555 aux_sym_9334 z q (.inl r)) j ≤ σ) *
    aux_sym_10171 cd R₀ R₁ (fun q => ¬ aux_sym_8606 σ₁ aux_sym_5829 fun r => aux_sym_3555 aux_sym_9334 z q (.inl r)) (aux_sym_3555 aux_sym_9334 z) (aux_sym_3555 aux_sym_9098 z) (aux_sym_3555 auxDef_11010 z) (aux_sym_3555 aux_sym_3551 z)
      (aux_sym_3555 aux_sym_5654 z) (aux_sym_3555 auxDef_6665 z)

variable {cd : ℕ → AuxStruct224 → F} {aux_sym_5829 : R → Option (ℕ × Bool)} {σ σ₁ k i₀ : ℕ} {R₀ : ((R ⊕ X) ⊕ aux_sym_2264 × aux_sym_1456 → F) → aux_sym_7418}
  {R₁ : ((R ⊕ X) ⊕ aux_sym_10635 × aux_sym_1456 → F) → aux_sym_7418}

lemma aux_lem_19749 (h₀ : ∀ x, AuxNs5954 (R₀ x)) (h₁ : ∀ x, AuxNs5954 (R₁ x)) (z : zmodDef T → aux_sym_384 Q B R X AuxStruct224 aux_sym_2264 aux_sym_10635 aux_sym_1456 → F) :
    AuxNs5954 (aux_sym_21 cd aux_sym_5829 σ σ₁ R₀ R₁ z) := by
  unfold aux_sym_21 aux_sym_10171 aux_sym_1607 auxDef_5214
  refine AuxNs5954.mul (AuxNs5954.aux_sym_294 _) (AuxNs5954.mul (AuxNs5954.aux_sym_294 _) (AuxNs5954.mul (AuxNs5954.aux_decl_100 fun j => ?_) (AuxNs5954.aux_decl_100 fun j => ?_)))
  · exact AuxNs5954.mul (AuxNs5954.aux_sym_294 _) (AuxNs5954.aux_lem_591 (AuxNs5954.aux_sym_294 _) (h₀ _))
  · exact AuxNs5954.aux_lem_591 (h₁ _) (AuxNs5954.aux_sym_294 _)

lemma aux_eq_lem_6176 {G S Λ A : Type} [Fintype G] [Fintype S] [Fintype Λ] [Fintype A] (f : (G → S × Λ ⊕ A → F) → aux_sym_7418) :
    ∑ u, f u = ∑ a : G × S → Λ → F, ∑ b : G → A → F, f fun g => Sum.elim (fun l => a (g, l.1) l.2) (b g) := by
  rw [sum_eq_lem_218]
  exact sum_eq_lem_593 (fun a : G → S × Λ → F => ∑ b : G → A → F, f fun g => Sum.elim (a g) (b g))

private def mk (κ : zmodDef T × Q → R → F) (c : zmodDef T × Q → Bool ⊕ AuxStruct224 → F) (c' : zmodDef T × B → Bool ⊕ AuxStruct224 → F)
    (y : zmodDef T × B → R ⊕ X → F) (w : zmodDef T × Q → aux_sym_2264 × aux_sym_1456 → F) (w' : zmodDef T × B → aux_sym_10635 × aux_sym_1456 → F) :
    zmodDef T → AuxNs27 Q B R X AuxStruct224 aux_sym_2264 aux_sym_10635 aux_sym_1456 → F := fun g =>
  Sum.elim (fun l => κ (g, l.1) l.2) <| Sum.elim (fun l => c (g, l.1) l.2) <| Sum.elim (fun l => c' (g, l.1) l.2) <|
    Sum.elim (fun l => y (g, l.1) l.2) <| Sum.elim (fun l => w (g, l.1) l.2) fun l => w' (g, l.1) l.2

private lemma sum_eq_lem_14 (Φ : (zmodDef T → AuxNs27 Q B R X AuxStruct224 aux_sym_2264 aux_sym_10635 aux_sym_1456 → F) → aux_sym_7418) :
    ∑ u, Φ u = ∑ κ, ∑ c, ∑ c', ∑ y, ∑ w, ∑ w', Φ (mk κ c c' y w w') := by
  rw [aux_eq_lem_6176]; refine sum_congr rfl fun κ _ => ?_
  rw [aux_eq_lem_6176]; refine sum_congr rfl fun c _ => ?_
  rw [aux_eq_lem_6176]; refine sum_congr rfl fun c' _ => ?_
  rw [aux_eq_lem_6176]; refine sum_congr rfl fun y _ => ?_
  rw [aux_eq_lem_6176]; refine sum_congr rfl fun w _ => ?_
  exact sum_eq_lem_593 _

theorem sum_prod_le_of_card_lem_3 (hl : ∀ r j, aux_sym_5829 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (hσ : 2 * k * σ ≤ σ₁ * card (zmodDef T × B))
    (hcd : ∀ a < card (zmodDef T × B), ∀ b < card (zmodDef T × B), cd a = cd b → a = b) (e : R ↪ N)
    {E : (aux_sym_1456 → F) → aux_sym_7418} (hE : E 0 = 1) {V : (R → F) → (X → F) → aux_sym_7418}
    (h₀ : ∀ κ, aux_sym_8606 σ₁ aux_sym_5829 κ → ∀ x, V κ x = ∑ w, R₀ (Sum.elim (Sum.elim κ x) w) * aux_sym_7302 E w)
    (h₁ : ∀ κ x, V κ x = ∑ w, R₁ (Sum.elim (Sum.elim κ x) w) * aux_sym_7302 E w) (x : zmodDef T → Q × X → F) :
    ∑ u : zmodDef T → AuxNs27 Q B R X AuxStruct224 aux_sym_2264 aux_sym_10635 aux_sym_1456 → F, aux_sym_21 cd aux_sym_5829 σ σ₁ R₀ R₁ (fun g => Sum.elim (x g) (u g)) *
        both auxDef_5452 (prodDef_15 E) (fun g => aux_sym_249 e (Sum.elim (x g) (u g))) =
      ∑ κ : zmodDef T × Q → R → F, aux_sym_294 (∀ j, ∑ q, aux_sym_4293 aux_sym_5829 (κ q) j ≤ σ) * ∏ q, V (κ q) fun i => x q.1 (q.2, i) := by
  have hw : ∀ (J : Type) [Fintype J], aux_sym_7302 (aux_sym_1456 := aux_sym_1456) (aux_sym_2264 := J) E 0 = 1 := fun J _ => prod_eq_one fun _ _ => hE
  rw [sum_eq_lem_14]
  refine sum_congr rfl fun κ _ => ?_
  have hp : ∀ (c : zmodDef T × Q → Bool ⊕ AuxStruct224 → F) (c' : zmodDef T × B → Bool ⊕ AuxStruct224 → F) (y : zmodDef T × B → R ⊕ X → F)
      (w : zmodDef T × Q → aux_sym_2264 × aux_sym_1456 → F) (w' : zmodDef T × B → aux_sym_10635 × aux_sym_1456 → F), aux_sym_3555 aux_sym_9334 (fun g => Sum.elim (x g) (mk κ c c' y w w' g)) =
      fun j => Sum.elim (κ j) fun i => x j.1 (j.2, i) := by
    intro c c' y w w'; funext j l; rcases l with r | i <;> rfl
  trans aux_sym_294 (∀ j, ∑ q, aux_sym_4293 aux_sym_5829 (κ q) j ≤ σ) * ∑ c, ∑ c' : zmodDef T × B → Bool ⊕ AuxStruct224 → F, ∑ y, ∑ w, ∑ w',
    aux_sym_10171 cd R₀ R₁ (fun q => ¬ aux_sym_8606 σ₁ aux_sym_5829 (κ q)) (fun j => Sum.elim (κ j) fun i => x j.1 (j.2, i)) c c' y w w' *
      (aux_sym_294 (AuxNs6062 c c' (fun j => aux_sym_3743 e (Sum.elim (κ j) fun i => x j.1 (j.2, i))) fun j => aux_sym_3743 e (y j)) *
        ((∏ j, aux_sym_7302 E (w j)) * ∏ j, aux_sym_7302 E (w' j)))
  · simp only [mul_sum]
    refine sum_congr rfl fun c _ => sum_congr rfl fun c' _ => sum_congr rfl fun y _ => sum_congr rfl fun w _ =>
      sum_congr rfl fun w' _ => ?_
    rw [prod_lem_32, aux_sym_21, hp, mul_assoc]
    rfl
  · by_cases hB : ∀ j, ∑ q, aux_sym_4293 aux_sym_5829 (κ q) j ≤ σ
    · rw [sum_prod_of_card_lem_2 (le_of_sum_lem_22 hl hσ hB) hcd R₀ R₁ (hw aux_sym_2264) (hw aux_sym_10635) (aux_injective_lem_280 e)]
      congr 1
      refine prod_congr rfl fun j _ => ?_
      split_ifs with h
      · exact (h₀ _ h _).symm
      · exact (h₁ _ _).symm
    · simp only [aux_sym_7818 hB, zero_mul]

theorem card_lem_65 {w x s₀ s₁ : ℕ} (hl : ∀ r j, aux_sym_5829 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (e : AuxStruct224 ≃ Fin w)
    (h₀ : auxDef_9346 s₀ R₀) (h₁ : auxDef_9346 s₁ R₁) (hT : 10 ^ 8 ≤ T) (hw : w = T + T) (hR : card Q * card R ≤ 2 ^ T)
    (h3 : (card Q + card B + 1) * T ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) :
    auxDef_2463 (10 ^ 5 * (card Q * card R + 2 * k * (T + 1) ^ 2) + (x * T ^ 4 +
      (card Q * (3000 * (card R + (k + 1) * (T + 1 + 1)) + (10 * card (aux_sym_2264 × aux_sym_1456) + 10 * s₀)) +
        card B * (10 * s₁ + 10 * (card (R ⊕ X) + card (aux_sym_10635 × aux_sym_1456)))))) (x * T ^ 2)
      (aux_sym_21 (T := T) (Q := Q) (B := B) (aux_sym_293 e) aux_sym_5829 σ σ₁ R₀ R₁) := by
  subst hw
  have aux_sym_3044 : card (zmodDef T) = 2 ^ T := by simp
  have h_step_12115 : card AuxStruct224 = T + T := by simpa using Fintype.card_congr e
  have h5 : 100 * T ≤ T ^ 5 := by
    have : 100 ≤ T ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hT 4)
    rw [pow_succ]; exact Nat.mul_le_mul_right T this
  have hA : 1 ≤ 2 ^ T := Nat.one_le_two_pow
  have h_step_16276 : card Q + card B + 1 ≤ 2 ^ T :=
    le_trans (Nat.le_mul_of_pos_right _ (by positivity)) (h3.trans h4)
  have lit : ∀ {ι : Type} (i : ι), aux_sym_9419 fun v : ι → F => v i := fun i => ⟨i, id, fun _ => rfl⟩
  have hb := aux_sym_4497.aux_decl_157 (I := Unit) (card_sum_le_lem_61 (σ := σ) hl hR (κ := fun (v : aux_sym_384 Q B R X AuxStruct224 aux_sym_2264 aux_sym_10635 aux_sym_1456 → F) q r => v (aux_sym_9334 q (.inl r)))
    fun q r => lit _)
  have hc : auxDef_2463 (x * T ^ 4) (x * T ^ 2) fun z : zmodDef T → aux_sym_384 Q B R X AuxStruct224 aux_sym_2264 aux_sym_10635 aux_sym_1456 → F =>
      aux_sym_294 (auxDef_9843 (aux_sym_293 e) (aux_sym_3555 aux_sym_9098 z) (aux_sym_3555 auxDef_11010 z)) := by
    refine (aux_sym_4497.aux_decl_189 (I := Unit) (κ := Q × (Bool ⊕ AuxStruct224) ⊕ B × (Bool ⊕ AuxStruct224)) hT
      (f := fun _ y => aux_sym_294 (auxDef_9843 (aux_sym_293 e) (fun (j : zmodDef T × Q) t => y (j.1, .inl (j.2, t)))
        fun (j : zmodDef T × B) t => y (j.1, .inr (j.2, t))))
      (fun _ => ?_) ?_ h4).aux_sym_9758 (Sum.elim (fun p => aux_sym_9098 p.1 p.2) fun p => auxDef_11010 p.1 p.2)
    · rcases isEmpty_or_nonempty (Q ⊕ B) with hE | hE
      · have : IsEmpty Q := ⟨fun q => hE.false (.inl q)⟩
        have : IsEmpty B := ⟨fun b => hE.false (.inr b)⟩
        exact @aux_sym_5976.mono Val.aux_sym_209 _ _ _ _ _ (@aux_lem_2250 Val.aux_sym_209 _ _) le_rfl fun y =>
          (aux_eq_lem_2840 ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩).symm
      · have : Nonempty (zmodDef T × (Q × (Bool ⊕ AuxStruct224) ⊕ B × (Bool ⊕ AuxStruct224))) := by
          obtain ⟨q | b⟩ := hE
          exacts [⟨(0, .inl (q, .inl true))⟩, ⟨(0, .inr (b, .inl true))⟩]
        refine @aux_lem_18852 Val.aux_sym_209 _ _ _ _ (@card_lem_58 Val.aux_sym_209 _ (zmodDef T × Q) (zmodDef T × B) _ _ _ _ _ _ e ?_ ?_ _ _ (fun _ _ => lit _)
          (fun _ _ => lit _)) ?_
        · simp only [Fintype.card_prod, aux_sym_3044, pow_add]
          exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
        · simp only [Fintype.card_prod, aux_sym_3044, pow_add]
          exact Nat.mul_le_mul_left _ (by omega)
        · simp only [Fintype.card_prod, aux_sym_3044]
          calc 10 * (2 ^ T * card Q + 2 ^ T * card B + 1) * (T + T + 1)
              = (2 ^ T * card Q + 2 ^ T * card B + 1) * (10 * (T + T + 1)) := by ring
            _ ≤ 2 ^ T * (card Q + card B + 1) * T ^ 5 := Nat.mul_le_mul (by nlinarith) (by omega)
            _ = 2 ^ T * ((card Q + card B + 1) * T ^ 5) := by ring
            _ ≤ x * 2 ^ T := by rw [mul_comm x]; exact Nat.mul_le_mul_left _ h3
    · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, h_step_12115]
      have : (card Q + card B) * (2 + (T + T)) < (card Q + card B + 1) * T ^ 5 :=
        lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_lt_mul_of_pos_right (by omega) (by positivity))
      nlinarith
  have hq : ∀ q : Q, aux_sym_5976 (3000 * (card R + (k + 1) * (T + 1 + 1)) + (10 * card (aux_sym_2264 × aux_sym_1456) + 10 * s₀))
      fun v : aux_sym_384 Q B R X AuxStruct224 aux_sym_2264 aux_sym_10635 aux_sym_1456 → F => aux_sym_294 (v (aux_sym_9098 q (.inl true)) = 1 ↔ ¬ aux_sym_8606 σ₁ aux_sym_5829 fun r => v (aux_sym_9334 q (.inl r))) *
        aux_sym_1607 R₀ (v (aux_sym_9098 q (.inl true))) (fun i => v (aux_sym_9334 q i)) fun i => v (aux_sym_5654 q i) := by
    intro q
    have : Nonempty (aux_sym_384 Q B R X AuxStruct224 aux_sym_2264 aux_sym_10635 aux_sym_1456) := ⟨aux_sym_9098 q (.inl true)⟩
    have h_step_32443 : card R < 2 ^ (T + 1) := by
      have : 0 < card Q := Fintype.card_pos_iff.mpr ⟨q⟩
      rw [pow_succ]; nlinarith
    exact aux_sym_5976.mul (card_iff_lem_5 (σ := σ₁) hl h_step_32443 (κ := fun v r => v (aux_sym_9334 q (.inl r))) (fun r => lit _) (lit (aux_sym_9098 q (.inl true))))
      (card_lem_31 h₀ (lit (aux_sym_9098 q (.inl true))) (fun i => lit (aux_sym_9334 q i)) fun i => lit (aux_sym_5654 q i))
  have hbq : ∀ b : B, aux_sym_5976 (10 * s₁ + 10 * (card (R ⊕ X) + card (aux_sym_10635 × aux_sym_1456)))
      fun v : aux_sym_384 Q B R X AuxStruct224 aux_sym_2264 aux_sym_10635 aux_sym_1456 → F => auxDef_5214 R₁ (v (auxDef_11010 b (.inl true))) (fun i => v (aux_sym_3551 b i)) fun i => v (auxDef_6665 b i) := by
    intro b
    have : Nonempty (aux_sym_384 Q B R X AuxStruct224 aux_sym_2264 aux_sym_10635 aux_sym_1456) := ⟨auxDef_11010 b (.inl true)⟩
    exact card_lem_158 h₁ (lit (auxDef_11010 b (.inl true))) (fun i => lit (aux_sym_3551 b i)) fun i => lit (auxDef_6665 b i)
  have hf := aux_sym_4497.aux_decl_367 (I := Unit) (T := T) (aux_sym_5976.mul (card_prod_lem_3 hq) (card_prod_lem_3 hbq))
  refine (hb.mul (hc.mul hf)).mono le_rfl (by simp) fun _ z => ?_
  rw [aux_sym_21, aux_sym_10171, Fintype.prod_prod_type, Fintype.prod_prod_type, ← prod_mul_distrib]
  rfl

end AuxNs3306

end
end aux_sym_4249.AuxNs385
