module

public import Proofs.Finset.FinsetCardSum15

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs5553
open Finset aux_sym_10366 Classical
open W (F)
open Comp (aux_sym_9419)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w D i s u m : ℕ} {p : AuxNs841} {J AuxStruct224 T : Type} [Fintype J] [Fintype AuxStruct224] [Fintype T]
  (A : AuxNs4452 x w) (aux_sym_9593 : auxDef_8004 J AuxStruct224 T x w) (aux_sym_4369 : AuxStruct224 ↪ T) (em : aux_sym_7954 x ↪ Fin w) (c : J → Bool ⊕ AuxStruct224 → F)
  (y : J → aux_sym_5109 x w → F) (t : J → Bool × aux_sym_5109 x w → F)

def AuxNs3026 (u : J → aux_sym_604 x w → F) (σ : J → AuxStruct242 x w → F) : aux_sym_7418 := ∏ j, aux_decl_26 A (c j) (u j) (σ j) (y j) (t j)
def AuxNs160 (u : J → aux_sym_604 x w → F) (σ : J → AuxStruct242 x w → F) (Y : aux_sym_2821 x → aux_sym_5465 J T x w → F) : aux_sym_7418 :=
  AuxNs3026 A c y t u σ * ∏ κ, aux_sym_79 aux_sym_9593 c (fun j k => u j (.inl k)) σ κ (Y κ)
def auxDef_8048 (u : J → aux_sym_604 x w → F) (Y : aux_sym_2821 x → aux_sym_5465 J T x w → F) : aux_sym_7418 := (∏ o, aux_sym_7730 (aux_decl_340 aux_sym_4369 em c u o)) * ∏ κ, aux_sym_7730 (Y κ)
def auxDef_4830 (D i : ℕ) (p : AuxNs841) (u m : ℕ) : Prop := ∀ (κ : Fin (x + 2)) (c : J × (Bool ⊕ AuxStruct224) → F),
  aux_sym_1152 (fun j k => c (j, k)) → AuxNs408 D i p u m
    (fun z : J × aux_sym_5109 κ w → F => aux_sym_294 (∀ a b, auxDef_73 (fun j k => c (j, k)) a b → ∀ k, z (a, k) = z (b, k)))
    (fun z y => aux_sym_9593 κ (Sum.elim (Sum.elim c z) y) * aux_sym_7730 y) fun _ y => aux_decl_947 y

variable {A c y t}
lemma aux_eq_zero_lem_74 (h1 : AuxNs2836 A) {u σ} (h : AuxNs3026 A c y t u σ ≠ 0) (j : J) :
    auxDef_4127 (c j (.inl true)) (fun k => u j (.inl k)) ∧ (∀ r i, u j (.inl (.inl r)) = 0 → u j (.inr (r, i)) = 0) ∧
    ∀ h c i, u j (.inl (.inr (h, c))) = 0 → σ j (h, ⟨c, i⟩) = 0 :=
  aux_decl_429 h1 (prod_ne_zero_iff.1 h j (mem_univ _))

lemma prod_eq_lem_15 (h1 : AuxNs2836 A) (u σ Y) : AuxNs160 A aux_sym_9593 c y t u σ Y * auxDef_8048 aux_sym_4369 em c u Y =
    aux_sym_294 (aux_sym_1152 c ∧ ∀ j, u j = u (aux_sym_8561 c j)) * AuxNs3026 A c y t u σ *
      ∏ κ, aux_sym_79 aux_sym_9593 c (fun j k => u j (.inl k)) σ κ (Y κ) * aux_sym_7730 (Y κ) := by
  by_cases z : AuxNs3026 A c y t u σ = 0
  · simp [AuxNs160, z]
  rw [AuxNs160, auxDef_8048, prod_eq_lem_99 aux_sym_4369 em fun j => ⟨(aux_eq_zero_lem_74 h1 z j).1, (aux_eq_zero_lem_74 h1 z j).2.1⟩, prod_mul_distrib]
  ring

lemma aux_le_lem_1760 {a : aux_sym_7418} {r : ℝ} (h : aux_sym_2804 D a ≤ r) (q : Prop) : aux_sym_2804 D (a * aux_sym_294 q) ≤ r :=
  aux_le_lem_1846.trans ((mul_le_of_le_one_right (aux_sym_6881 ..) (aux_le_lem_3759 q)).trans h)
lemma card_prod_le_lem_7 {I : Type} [Fintype I] {f : I → aux_sym_7418} {n : ℕ} (h : ∀ j, aux_sym_2804 D (f j) ≤ 2 ^ n) :
    aux_sym_2804 D (∏ j, f j) ≤ 2 ^ (card I * n) :=
  (prod_le_of_finset_lem_17 ..).trans ((prod_le_prod₀ (fun _ _ => aux_sym_6881 ..) fun j _ => h j).trans_eq (by
    rw [prod_const, card_univ, ← pow_mul, mul_comm]))

lemma card_le_lem_343 (hA : ∀ b y, AuxNs6840 i (i + 1) (A b y) ∧ aux_sym_2804 D (A b y) ≤ 2 ^ (2 * s)) (u σ) :
    AuxNs6840 i (i + 1) (AuxNs3026 A c y t u σ) ∧ aux_sym_2804 D (AuxNs3026 A c y t u σ) ≤ 2 ^ (card J * (2 * s)) := by
  refine ⟨AuxNs6840.aux_decl_100 fun j _ => ?_, card_prod_le_lem_7 fun j => ?_⟩ <;> unfold aux_decl_26 aux_sym_7938 <;> split_ifs
  exacts [(hA ..).1, (hA ..).1.mul (AuxNs5954.aux_sym_294 _).aux_sym_2, (AuxNs5954.aux_sym_294 _).aux_sym_2.mul (AuxNs5954.aux_sym_294 _).aux_sym_2, (hA ..).2,
    aux_le_lem_1760 (hA ..).2 _, aux_le_lem_1760 ((aux_le_lem_3759 _).trans (one_le_pow₀ one_le_two)) _]

lemma card_sum_eq_lem_18 (h1 : AuxNs2836 A) (hA : ∀ b y, AuxNs6840 i (i + 1) (A b y) ∧ aux_sym_2804 D (A b y) ≤ 2 ^ (2 * s))
    (h3 : auxDef_4830 aux_sym_9593 D (i + 1) p u m) (U : J → aux_sym_604 x w → F) (σ : J → AuxStruct242 x w → F) :
    AuxNs408 D (i + 1) p (card (aux_sym_2821 x) * u) (card J * (2 * s) + card (aux_sym_2821 x) * m)
      (fun _ : Unit => aux_sym_294 (aux_sym_1152 c ∧ ∀ j, U j = U (aux_sym_8561 c j)) * AuxNs3026 A c y t U σ * aux_sym_294 (∀ j, σ j = σ (aux_sym_8561 c j)))
      (fun _ (Y : aux_sym_2821 x → aux_sym_5465 J T x w → F) => aux_sym_294 (aux_sym_1152 c ∧ ∀ j, U j = U (aux_sym_8561 c j)) * AuxNs3026 A c y t U σ *
        ∏ κ, aux_sym_79 aux_sym_9593 c (fun j k => U j (.inl k)) σ κ (Y κ) * aux_sym_7730 (Y κ)) fun _ Y b => ∑ κ, aux_decl_947 (Y κ) b := by
  by_cases z : aux_sym_294 (aux_sym_1152 c ∧ ∀ j, U j = U (aux_sym_8561 c j)) * AuxNs3026 A c y t U σ = 0
  · exact aux_lem_527 (fun _ => by rw [z, zero_mul]) fun _ _ => by rw [z, zero_mul]
  obtain ⟨aux_sym_6589, e⟩ := aux_lem_23864 (left_ne_zero_of_mul z)
  have z := aux_eq_zero_lem_74 h1 (right_ne_zero_of_mul z)
  have h := aux_lem_11034 c aux_sym_6589
  have e' : ∀ j, (fun k => U j (.inl k)) = fun k => U (aux_sym_8561 c j) (.inl k) := fun j => by rw [← e j]
  have k := AuxNs408.aux_decl_100 fun κ : aux_sym_2821 x => aux_lem_32308
    (h3 κ.2 _ (aux_iff_lem_487 (L := Unit) h (fun j => (z j).1) e' κ).1) fun q => σ q.1 (κ.1, ⟨κ.2, q.2⟩)
  refine (aux_lem_274 k (fun _ => aux_sym_294 (aux_sym_1152 c ∧ ∀ j, U j = U (aux_sym_8561 c j)) * AuxNs3026 A c y t U σ)
    (fun _ => (AuxNs5954.aux_sym_294 _).aux_sym_2.mul ((card_le_lem_343 hA U σ).1.mono i.zero_le le_rfl))
    fun _ => mul_comm (AuxNs3026 A c y t U σ) _ ▸ aux_le_lem_1760 (card_le_lem_343 hA U σ).2 _).congr (fun _ => ?_) fun _ _ => rfl
  rw [prod_eq_lem_128, aux_iff_lem_1969 h (fun j => (z j).1) (fun j => (z j).2.2) e']

lemma aux_lem_14521 (h1 : AuxNs2836 A) (hA : ∀ b y, AuxNs6840 i (i + 1) (A b y) ∧ aux_sym_2804 D (A b y) ≤ 2 ^ (2 * s))
    (h3 : auxDef_4830 aux_sym_9593 D (i + 1) p u m) (v : J → aux_sym_604 x w ⊕ AuxStruct242 x w → F) :
    AuxNs408 D (i + 1) p (card (aux_sym_2821 x) * u) (card J * (2 * s) + card (aux_sym_2821 x) * m) (fun _ : Unit => aux_sym_5369 A c y t v)
      (fun _ Y => AuxNs160 A aux_sym_9593 c y t (fun j k => v j (.inl k)) (fun j k => v j (.inr k)) Y *
        auxDef_8048 aux_sym_4369 em c (fun j k => v j (.inl k)) Y) fun _ Y b => ∑ κ, aux_decl_947 (Y κ) b := by
  have e : aux_sym_5369 A c y t v = aux_sym_294 (aux_sym_1152 c ∧ ∀ j, (fun k => v j (.inl k)) = fun k => v (aux_sym_8561 c j) (.inl k)) *
      AuxNs3026 A c y t (fun j k => v j (.inl k)) (fun j k => v j (.inr k)) *
      aux_sym_294 (∀ j, (fun k => v j (.inr k)) = fun k => v (aux_sym_8561 c j) (.inr k)) := by
    rw [mul_right_comm, aux_eq_lem_2442, aux_sym_5369, ← mul_assoc, aux_eq_lem_2442]
    refine congrArg (· * _) (aux_eq_lem_4920 ?_)
    simp only [funext_iff, Sum.forall (α := aux_sym_604 x w), forall_and, and_assoc]
  simp only [e, prod_eq_lem_15 aux_sym_9593 aux_sym_4369 em h1]
  exact card_sum_eq_lem_18 aux_sym_9593 h1 hA h3 (fun j k => v j (.inl k)) fun j k => v j (.inr k)

end
end aux_sym_4249.AuxNs385.AuxNs5553
