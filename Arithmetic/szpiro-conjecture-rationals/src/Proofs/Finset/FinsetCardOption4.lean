module

public import Proofs.Finset.FinsetCardOption24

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
lemma aux_injective_lem_280 [Val] (e : R ↪ N) : (aux_sym_3743 (X := X) e).Injective := fun p p' h => by
  have h1 := (aux_lem_10008 e (fun r => p (.inl r)) fun r => p' (.inl r)).1 fun n => congrFun h (.inl n)
  funext i
  cases i with
  | inl r => exact h1 r
  | inr i => exact congrFun h (.inr i)
lemma aux_lem_16557 [Val] {ι : Type} [Nonempty ι] (e : R ↪ N) (v : R ⊕ X → ι) (n : N ⊕ X) :
    aux_sym_9419 fun z : ι → F => aux_sym_3743 e (fun i => z (v i)) n := by
  cases n with
  | inl n => exact aux_lem_2087 e (fun r => v (.inl r)) n
  | inr i => exact aux_sym_9419.aux_sym_353 _

def aux_sym_249 (e : R ↪ N) (z : aux_sym_384 Q B R X AuxStruct224 aux_sym_2264 aux_sym_10635 aux_sym_1456 → F) :
    (Q ⊕ B) × ((Bool ⊕ AuxStruct224) ⊕ N ⊕ X) ⊕ (Q × aux_sym_2264 ⊕ B × aux_sym_10635) × aux_sym_1456 → F :=
  Sum.elim (fun p => p.1.elim (fun q => Sum.elim (fun t => z (aux_sym_9098 q t)) (aux_sym_3743 e fun i => z (aux_sym_9334 q i)) p.2)
      fun b => Sum.elim (fun t => z (auxDef_11010 b t)) (aux_sym_3743 e fun i => z (aux_sym_3551 b i)) p.2)
    fun p => p.1.elim (fun q => z (aux_sym_5654 q.1 (q.2, p.2))) fun b => z (auxDef_6665 b.1 (b.2, p.2))
lemma aux_lem_11008 [Val] (e : R ↪ N) (k) : aux_sym_9419 fun z : aux_sym_384 Q B R X AuxStruct224 aux_sym_2264 aux_sym_10635 aux_sym_1456 → F => aux_sym_249 e z k := by
  rcases k with ⟨q | b, t | n⟩ | ⟨q | b, i⟩
  · exact aux_sym_9419.aux_sym_353 _
  · exact haveI : Nonempty (aux_sym_384 Q B R X AuxStruct224 aux_sym_2264 aux_sym_10635 aux_sym_1456) := ⟨aux_sym_9098 q (.inl true)⟩; aux_lem_16557 e (aux_sym_9334 q) n
  · exact aux_sym_9419.aux_sym_353 _
  · exact haveI : Nonempty (aux_sym_384 Q B R X AuxStruct224 aux_sym_2264 aux_sym_10635 aux_sym_1456) := ⟨auxDef_11010 b (.inl true)⟩; aux_lem_16557 e (aux_sym_3551 b) n
  · exact aux_sym_9419.aux_sym_353 _
  · exact aux_sym_9419.aux_sym_353 _

variable [Val] [Fintype Q] [Fintype B] [Fintype R] [Fintype X] [Fintype AuxStruct224] [Fintype aux_sym_2264] [Fintype aux_sym_10635] [Fintype aux_sym_1456]

def aux_sym_7302 {aux_sym_2264 : Type} [Fintype aux_sym_2264] (E : (aux_sym_1456 → F) → aux_sym_7418) (w : aux_sym_2264 × aux_sym_1456 → F) : aux_sym_7418 := ∏ j, E fun i => w (j, i)

lemma prod_lem_32 (e : R ↪ N) (E : (aux_sym_1456 → F) → aux_sym_7418) (z : zmodDef T → aux_sym_384 Q B R X AuxStruct224 aux_sym_2264 aux_sym_10635 aux_sym_1456 → F) :
    both auxDef_5452 (prodDef_15 E) (fun g => aux_sym_249 e (z g)) =
      aux_sym_294 (AuxNs6062 (aux_sym_3555 aux_sym_9098 z) (aux_sym_3555 auxDef_11010 z) (fun j => aux_sym_3743 e (aux_sym_3555 aux_sym_9334 z j)) fun j => aux_sym_3743 e (aux_sym_3555 aux_sym_3551 z j)) *
        ((∏ j, aux_sym_7302 E (aux_sym_3555 aux_sym_5654 z j)) * ∏ j, aux_sym_7302 E (aux_sym_3555 auxDef_6665 z j)) := by
  unfold both
  congr 1
  · let ε := (Equiv.prodSumDistrib (zmodDef T) Q B).symm
    rw [auxDef_5452, aux_lem_780, aux_iff_lem_790 (I := fun _ : Unit => zmodDef T × Q ⊕ zmodDef T × B) (fun _ => ε) (fun _ => ε.injective)
      (fun j _ => ⟨(), ε.surjective j⟩) fun _ _ _ _ _ => rfl, Unique.forall_iff, AuxNs6062]
    congr 2 <;> funext i <;> rcases i with ⟨g, q⟩ | ⟨g, b⟩ <;> rfl
  · simp only [prodDef_15, Fintype.prod_sum_type, Fintype.prod_prod_type, prod_mul_distrib]
    rfl

def aux_sym_21 (cd : ℕ → AuxStruct224 → F) (aux_sym_5829 : R → Option (ℕ × Bool)) (σ σ₁ : ℕ) (R₀ : ((R ⊕ X) ⊕ aux_sym_2264 × aux_sym_1456 → F) → aux_sym_7418)
    (R₁ : ((R ⊕ X) ⊕ aux_sym_10635 × aux_sym_1456 → F) → aux_sym_7418) (z : zmodDef T → aux_sym_384 Q B R X AuxStruct224 aux_sym_2264 aux_sym_10635 aux_sym_1456 → F) : aux_sym_7418 :=
  aux_sym_294 (∀ j, ∑ q, aux_sym_4293 aux_sym_5829 (fun r => aux_sym_3555 aux_sym_9334 z q (.inl r)) j ≤ σ) *
    aux_sym_10171 cd R₀ R₁ (fun q => ¬ aux_sym_8606 σ₁ aux_sym_5829 fun r => aux_sym_3555 aux_sym_9334 z q (.inl r)) (aux_sym_3555 aux_sym_9334 z) (aux_sym_3555 aux_sym_9098 z) (aux_sym_3555 auxDef_11010 z) (aux_sym_3555 aux_sym_3551 z)
      (aux_sym_3555 aux_sym_5654 z) (aux_sym_3555 auxDef_6665 z)

variable {cd : ℕ → AuxStruct224 → F} {aux_sym_5829 : R → Option (ℕ × Bool)} {σ σ₁ k i₀ : ℕ} {R₀ : ((R ⊕ X) ⊕ aux_sym_2264 × aux_sym_1456 → F) → aux_sym_7418}
  {R₁ : ((R ⊕ X) ⊕ aux_sym_10635 × aux_sym_1456 → F) → aux_sym_7418}

lemma aux_lem_19749 (h₀ : ∀ x, AuxNs5954 (R₀ x)) (h₁ : ∀ x, AuxNs5954 (R₁ x)) (z : zmodDef T → aux_sym_384 Q B R X AuxStruct224 aux_sym_2264 aux_sym_10635 aux_sym_1456 → F) :
    AuxNs5954 (aux_sym_21 cd aux_sym_5829 σ σ₁ R₀ R₁ z) :=
  (AuxNs5954.aux_sym_294 _).mul ((AuxNs5954.aux_sym_294 _).mul ((AuxNs5954.aux_decl_100 fun _ => (AuxNs5954.aux_sym_294 _).mul ((AuxNs5954.aux_sym_294 _).aux_lem_591 (h₀ _))).mul
    (AuxNs5954.aux_decl_100 fun _ => (h₁ _).aux_lem_591 (AuxNs5954.aux_sym_294 _))))

lemma aux_eq_lem_6176 {G S Λ A : Type} [Fintype G] [Fintype S] [Fintype Λ] [Fintype A] (f : (G → S × Λ ⊕ A → F) → aux_sym_7418) :
    ∑ u, f u = ∑ a : G × S → Λ → F, ∑ b : G → A → F, f fun g => Sum.elim (fun l => a (g, l.1) l.2) (b g) := by
  rw [sum_eq_lem_218, sum_eq_lem_593]

theorem sum_prod_le_of_card_lem_3 (hl : ∀ r j, aux_sym_5829 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (hσ : 2 * k * σ ≤ σ₁ * card (zmodDef T × B))
    (hcd : ∀ a < card (zmodDef T × B), ∀ b < card (zmodDef T × B), cd a = cd b → a = b) (e : R ↪ N)
    {E : (aux_sym_1456 → F) → aux_sym_7418} (hE : E 0 = 1) {V : (R → F) → (X → F) → aux_sym_7418}
    (h₀ : ∀ κ, aux_sym_8606 σ₁ aux_sym_5829 κ → ∀ x, V κ x = ∑ w, R₀ (Sum.elim (Sum.elim κ x) w) * aux_sym_7302 E w)
    (h₁ : ∀ κ x, V κ x = ∑ w, R₁ (Sum.elim (Sum.elim κ x) w) * aux_sym_7302 E w) (x : zmodDef T → Q × X → F) :
    ∑ u : zmodDef T → AuxNs27 Q B R X AuxStruct224 aux_sym_2264 aux_sym_10635 aux_sym_1456 → F, aux_sym_21 cd aux_sym_5829 σ σ₁ R₀ R₁ (fun g => Sum.elim (x g) (u g)) *
        both auxDef_5452 (prodDef_15 E) (fun g => aux_sym_249 e (Sum.elim (x g) (u g))) =
      ∑ κ : zmodDef T × Q → R → F, aux_sym_294 (∀ j, ∑ q, aux_sym_4293 aux_sym_5829 (κ q) j ≤ σ) * ∏ q, V (κ q) fun i => x q.1 (q.2, i) := by
  have aux_sym_6643 : ∀ (aux_sym_2264 : Type) [Fintype aux_sym_2264], aux_sym_7302 E (0 : aux_sym_2264 × aux_sym_1456 → F) = 1 := fun aux_sym_2264 _ => prod_eq_one fun _ _ => hE
  simp only [prod_lem_32, aux_eq_lem_6176, sum_eq_lem_593 (X := zmodDef T) (S := B) (Λ := aux_sym_10635 × aux_sym_1456)]
  refine sum_congr rfl fun κ _ => ?_
  have hp : ∀ u : zmodDef T → _ → F, aux_sym_3555 aux_sym_9334 (fun g => Sum.elim (x g) (Sum.elim (fun l => κ (g, l.1) l.2) (u g)) :
      zmodDef T → aux_sym_384 Q B R X AuxStruct224 aux_sym_2264 aux_sym_10635 aux_sym_1456 → F) = fun q => Sum.elim (κ q) fun i => x q.1 (q.2, i) := fun u => by
    funext q i
    cases i <;> rfl
  simp only [aux_sym_21, hp, Sum.elim_inl, mul_assoc, ← mul_sum]
  by_cases hκ : ∀ j, ∑ q, aux_sym_4293 aux_sym_5829 (κ q) j ≤ σ
  swap
  · simp only [aux_sym_7818 hκ, zero_mul]
  congr 1
  refine (sum_prod_of_card_lem_2 (le_of_sum_lem_22 hl hσ hκ) hcd R₀ R₁ (aux_sym_6643 aux_sym_2264) (aux_sym_6643 aux_sym_10635) (aux_injective_lem_280 e) _).trans (prod_congr rfl fun q _ => ?_)
  split_ifs with a
  exacts [(h₀ _ a _).symm, (h₁ ..).symm]

theorem card_lem_65 {w x s₀ s₁ : ℕ} (hl : ∀ r j, aux_sym_5829 r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (e : AuxStruct224 ≃ Fin w)
    (h₀ : auxDef_9346 s₀ R₀) (h₁ : auxDef_9346 s₁ R₁) (hT : 10 ^ 8 ≤ T) (hw : w = T + T) (hR : card Q * card R ≤ 2 ^ T)
    (h3 : (card Q + card B + 1) * T ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) :
    auxDef_2463 (10 ^ 5 * (card Q * card R + 2 * k * (T + 1) ^ 2) + (x * T ^ 4 +
      (card Q * (3000 * (card R + (k + 1) * (T + 1 + 1)) + (10 * card (aux_sym_2264 × aux_sym_1456) + 10 * s₀)) +
        card B * (10 * s₁ + 10 * (card (R ⊕ X) + card (aux_sym_10635 × aux_sym_1456)))))) (x * T ^ 2)
      (aux_sym_21 (T := T) (Q := Q) (B := B) (aux_sym_293 e) aux_sym_5829 σ σ₁ R₀ R₁) := by
  have hw' : card AuxStruct224 = T + T := by rw [Fintype.card_congr e, Fintype.card_fin, hw]
  have T5 : 100 * T ≤ T ^ 5 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ ((by omega : 100 ≤ T).trans (Nat.le_self_pow (by simp) T))
  have hx : (card Q + card B + 1) * (100 * T) ≤ x := (Nat.mul_le_mul_left _ T5).trans h3
  have hq : card Q + card B + 1 ≤ 2 ^ T := (Nat.le_mul_of_pos_right _ (by omega)).trans (hx.trans h4)
  have p0 := Nat.two_pow_pos T
  have aux_sym_3044 : ∀ (I : Type) [Fintype I], card (zmodDef T × I) = 2 ^ T * card I := fun I _ => by simp
  have c0 : auxDef_9346 (x * 2 ^ T) fun y : zmodDef T × ((Q ⊕ B) × (Bool ⊕ AuxStruct224)) → F =>
      aux_sym_294 (auxDef_9843 (aux_sym_293 e) (fun (j : zmodDef T × Q) t => y (j.1, .inl j.2, t))
        fun (j : zmodDef T × B) t => y (j.1, .inr j.2, t)) := by
    let := Val.aux_sym_209
    rcases isEmpty_or_nonempty (Q ⊕ B) with h | h
    · have : IsEmpty Q := ⟨fun q => h.elim (.inl q)⟩
      have : IsEmpty B := ⟨fun q => h.elim (.inr q)⟩
      exact aux_lem_33111 aux_lem_2250 fun y => aux_eq_lem_2840 ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    refine aux_lem_18852 (card_lem_58 e ?_ ?_ (fun _ _ => aux_sym_9419.aux_sym_353 _) fun _ _ => aux_sym_9419.aux_sym_353 _) ?_
    · rw [aux_sym_3044, hw, pow_add]
      exact Nat.mul_lt_mul_of_pos_left (by omega) p0
    · rw [aux_sym_3044, hw, pow_add]
      exact Nat.mul_le_mul_left _ (by omega)
    · rw [aux_sym_3044, aux_sym_3044, hw]
      calc _ ≤ 10 * (2 ^ T * (card Q + card B + 1)) * (10 * T) := by gcongr <;> [nlinarith; omega]
        _ = (card Q + card B + 1) * (100 * T) * 2 ^ T := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hx
  have c1 := (aux_sym_4497.aux_decl_189 (I := Unit) hT (fun _ => c0) (by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, hw']
    nlinarith) h4).aux_sym_9758 (κ := aux_sym_384 Q B R X AuxStruct224 aux_sym_2264 aux_sym_10635 aux_sym_1456) fun p => p.1.elim aux_sym_9098 auxDef_11010 p.2
  have c2 : aux_sym_5976 (card Q * (3000 * (card R + (k + 1) * (T + 1 + 1)) + (10 * card (aux_sym_2264 × aux_sym_1456) + 10 * s₀)))
      fun z : aux_sym_384 Q B R X AuxStruct224 aux_sym_2264 aux_sym_10635 aux_sym_1456 → F => ∏ q, aux_sym_294 (z (aux_sym_9098 q (.inl true)) = 1 ↔
        ¬ aux_sym_8606 σ₁ aux_sym_5829 fun r => z (aux_sym_9334 q (.inl r))) *
        aux_sym_1607 R₀ (z (aux_sym_9098 q (.inl true))) (fun i => z (aux_sym_9334 q i)) fun i => z (aux_sym_5654 q i) := card_prod_lem_3 fun q => by
    have : Nonempty (aux_sym_384 Q B R X AuxStruct224 aux_sym_2264 aux_sym_10635 aux_sym_1456) := ⟨aux_sym_9098 q (.inl true)⟩
    have : card R ≤ card Q * card R := Nat.le_mul_of_pos_left _ (Fintype.card_pos_iff.2 ⟨q⟩)
    exact (card_iff_lem_5 hl (by rw [pow_succ]; omega) (fun _ => aux_sym_9419.aux_sym_353 _) (aux_sym_9419.aux_sym_353 _)).mul
      (card_lem_31 h₀ (aux_sym_9419.aux_sym_353 _) (fun _ => aux_sym_9419.aux_sym_353 _) fun _ => aux_sym_9419.aux_sym_353 _)
  have aux_sym_10146 : aux_sym_5976 (card B * (10 * s₁ + 10 * (card (R ⊕ X) + card (aux_sym_10635 × aux_sym_1456))))
      fun z : aux_sym_384 Q B R X AuxStruct224 aux_sym_2264 aux_sym_10635 aux_sym_1456 → F => ∏ b,
        auxDef_5214 R₁ (z (auxDef_11010 b (.inl true))) (fun i => z (aux_sym_3551 b i)) fun i => z (auxDef_6665 b i) := card_prod_lem_3 fun b => by
    have : Nonempty (aux_sym_384 Q B R X AuxStruct224 aux_sym_2264 aux_sym_10635 aux_sym_1456) := ⟨auxDef_11010 b (.inl true)⟩
    exact card_lem_158 h₁ (aux_sym_9419.aux_sym_353 _) (fun _ => aux_sym_9419.aux_sym_353 _) fun _ => aux_sym_9419.aux_sym_353 _
  refine ((aux_sym_4497.aux_decl_157 (card_sum_le_lem_61 (σ := σ) hl hR (κ := fun (z : aux_sym_384 Q B R X AuxStruct224 aux_sym_2264 aux_sym_10635 aux_sym_1456 → F) q r => z (aux_sym_9334 q (.inl r)))
    fun _ _ => aux_sym_9419.aux_sym_353 _)).mul (c1.mul (aux_sym_4497.aux_decl_367 (c2.mul aux_sym_10146)))).mono le_rfl (by simp) fun _ z => ?_
  simp only [aux_sym_21, aux_sym_10171, Fintype.prod_prod_type, prod_mul_distrib (s := (univ : Finset (zmodDef T)))]
  rfl

end AuxNs3306

open AuxNs429 AuxNs3306 in
theorem card_of_option_sum_lem [Val] {P : AuxStruct66} {k σ₁ nR T aux_sym_1473 x : ℕ} {aux_sym_9502 sz : Bool → ℕ} {X aux_sym_1456 Q R : Type} [Fintype X] [Fintype aux_sym_1456]
    [Fintype Q] [Fintype R] {E : (aux_sym_1456 → F) → aux_sym_7418} {f : (X → F) → aux_sym_7418} {aux_sym_5829 : R → Option (ℕ × Bool)}
    {V : (R → F) → (X → F) → aux_sym_7418} (hV : AuxNs62 P k f aux_sym_5829 V) (hR : card R ≤ nR)
    (h : ∀ aux_sym_7269, ∃ aux_sym_3464 : ((R ⊕ X) ⊕ Fin (aux_sym_9502 aux_sym_7269) × aux_sym_1456 → F) → aux_sym_7418, auxDef_9346 (sz aux_sym_7269) aux_sym_3464 ∧ (∀ x, AuxNs5954 (aux_sym_3464 x)) ∧
      ∀ κ, aux_sym_7269 = true ∨ aux_sym_8606 σ₁ aux_sym_5829 κ → ∀ x,
        V κ x = ∑ w, aux_sym_3464 (Sum.elim (Sum.elim κ x) w) * ∏ j, E fun i => w (j, i)) (h0 : E 0 = 1)
    (hT : 10 ^ 8 ≤ T) (h1 : card Q * 2 ^ T ≤ P.Q) (h2 : 2 * k * P.σ ≤ σ₁ * (aux_sym_1473 * 2 ^ T))
    (h3 : (card Q + aux_sym_1473 + 1) * T ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) (h5 : card Q * nR ≤ 2 ^ T) :
    AuxStruct28 P.aux_sym_2504 P.i₀ P.c ⟨k, 0, 10 ^ 6 * (card Q * (sz false + aux_sym_9502 false * card aux_sym_1456 + nR + (k + 1) * T) +
            aux_sym_1473 * (sz true + aux_sym_9502 true * card aux_sym_1456 + nR + card X) + (k + 1) * T ^ 2) + 2 * x * T ^ 4, x * T ^ 2,
            card Q * (nR + aux_sym_9502 false * card aux_sym_1456 + 3 * T) + aux_sym_1473 * (nR + card X + aux_sym_9502 true * card aux_sym_1456 + 3 * T)⟩
      (prodDef_15 (T := T) (J := Q) f) (both (auxDef_5452 (J := Q ⊕ Fin aux_sym_1473) (AuxStruct224 := Fin T ⊕ Fin T) (Kv := Fin nR ⊕ X))
        (prodDef_15 (J := Q × Fin (aux_sym_9502 false) ⊕ Fin aux_sym_1473 × Fin (aux_sym_9502 true)) E)) := by
  obtain ⟨R₀, n₀, s₀, v₀⟩ := h false
  obtain ⟨R₁, n₁, s₁, v₁⟩ := h true
  obtain ⟨e⟩ : Nonempty (R ↪ Fin nR) := Function.Embedding.nonempty_of_card_le (by simpa using hR)
  have hQ := Nat.mul_le_mul_left (card Q) hR
  have hB := Nat.mul_le_mul_left aux_sym_1473 hR
  have aux_sym_3044 : card (zmodDef T × Fin aux_sym_1473) = aux_sym_1473 * 2 ^ T := by simp [mul_comm]
  have hW : aux_sym_1473 ≤ 2 ^ T := by
    have : 0 < T ^ 5 := Nat.pow_pos (by omega)
    nlinarith [Nat.zero_le (card Q * T ^ 5)]
  refine ⟨AuxNs27 Q (Fin aux_sym_1473) R X (Fin T ⊕ Fin T) (Fin (aux_sym_9502 false)) (Fin (aux_sym_9502 true)) aux_sym_1456, inferInstance,
    aux_sym_21 (aux_sym_293 finSumFinEquiv) aux_sym_5829 P.σ σ₁ R₀ R₁, aux_sym_249 e, ?_,
    (card_lem_65 hV.1 finSumFinEquiv n₀ n₁ hT rfl (hQ.trans h5) (by simpa using h3) h4).mono ?_ le_rfl fun _ _ => rfl,
    fun z => ⟨by simpa using (aux_lem_19749 s₀ s₁ z).aux_sym_9458, (aux_lem_19749 s₀ s₁ z).aux_sym_2⟩, aux_lem_11008 e, fun h => ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    nlinarith [Nat.mul_le_mul_left (card Q) (by omega : 2 ≤ T), Nat.mul_le_mul_left aux_sym_1473 (by omega : 2 ≤ T)]
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have a1 : 2 * k * (T + 1) ^ 2 ≤ 10 * ((k + 1) * T ^ 2) := by
      have : (T + 1) ^ 2 ≤ 4 * T ^ 2 := by nlinarith
      nlinarith [Nat.mul_le_mul_left k this]
    have a2 : card Q * ((k + 1) * (T + 1 + 1)) ≤ card Q * (2 * ((k + 1) * T)) :=
      Nat.mul_le_mul_left _ (by nlinarith [Nat.mul_le_mul_left (k + 1) (by omega : 2 ≤ T)])
    generalize (k + 1) * (T + 1 + 1) = a, (k + 1) * T = b, (k + 1) * T ^ 2 = c, 2 * k * (T + 1) ^ 2 = d,
      aux_sym_9502 false * card aux_sym_1456 = u, aux_sym_9502 true * card aux_sym_1456 = v at *
    simp only [mul_add, mul_left_comm (card Q), mul_left_comm aux_sym_1473, mul_assoc 2] at *
    omega
  · refine (hV.rw (h := h) (c := P.c) (m := 0) (Y := Unit) (Q := zmodDef T × Q) (by simpa [mul_comm] using h1)
      (fun (_ : zmodDef T → Q × X → F) (_ _ : Unit) _ => 1) (fun z _ _ _ q i => z q.1 (q.2, i))
      (fun _ _ _ _ => AuxNs5954.aux_sym_62.aux_sym_2) (by simp) le_rfl).congr (fun z _ _ => ?_) fun z _ _ => ?_
    · simp [prodDef_15, Fintype.prod_prod_type]
    · rw [sum_prod_le_of_card_lem_3 hV.1 (aux_sym_3044 ▸ h2) (aux_lem_21362 _ ?_) e h0 (fun κ a => v₀ κ (.inr a)) fun κ => v₁ κ (.inl rfl)]
      · simp
      · rw [aux_sym_3044, pow_add]
        exact Nat.mul_le_mul_right _ hW

end
end aux_sym_4249.AuxNs385
