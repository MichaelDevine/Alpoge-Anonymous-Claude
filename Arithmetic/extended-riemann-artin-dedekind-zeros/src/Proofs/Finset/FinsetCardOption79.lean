module
public import Proofs.Finset.FinsetCardSum58

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs5553
open Finset aux_sym_10366 Classical
open W (F)
open Comp (aux_sym_9419)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

abbrev aux_sym_6424 (J : Type) (x : ℕ) := J ⊕ aux_sym_2821 x × J × Bool
abbrev AuxNs76 (J : Type) (x w : ℕ) := J × (aux_sym_604 x w ⊕ AuxStruct242 x w) ⊕ Bool × aux_sym_6424 J x
abbrev aux_sym_10 (J T : Type) (x w : ℕ) := aux_sym_2821 x × aux_sym_5465 J T x w ⊕ Bool × aux_sym_6424 J x
abbrev aux_sym_1357 (J AuxStruct224 T : Type) (x w : ℕ) := (auxDef_861 J AuxStruct224 x w ⊕ AuxNs76 J x w) ⊕ aux_sym_10 J T x w
abbrev aux_sym_733 (J : Type) (x : ℕ) := Option (aux_sym_5734 x) × J ⊕ aux_sym_2821 x × J × auxDef_6292 (x + 1)
abbrev AuxStruct196 (J AuxStruct224 : Type) (x : ℕ) :=
  (J × (Bool ⊕ AuxStruct224) ⊕ J × aux_sym_7954 x) ⊕ aux_sym_2821 x × J × auxDef_6292 (x + 1) ⊕ Bool × aux_sym_6424 J x ⊕ Bool × aux_sym_6424 J x

variable {x w D i s u m : ℕ} {p : AuxNs841} {J AuxStruct224 T T' : Type} [Fintype J] [Fintype AuxStruct224] [Fintype T] [Fintype T']
  (A : AuxNs4452 x w) (aux_sym_9593 : auxDef_8004 J AuxStruct224 T x w) (aux_sym_4369 : AuxStruct224 ↪ T) (em : aux_sym_7954 x ↪ Fin w) (e : (Option (aux_sym_5734 x) ⊕ aux_sym_2821 x) ⊕ T ↪ T')

def aux_sym_8685 (c : J → Bool ⊕ AuxStruct224 → F) (m : J → aux_sym_7954 x → F) (q : Bool × aux_sym_6424 J x) : F :=
  q.2.elim (fun j => m j (.inl (.inl q.1)) * c j (.inl false)) fun _ => 0
def aux_sym_4594 (Y : aux_sym_2821 x → aux_sym_5465 J T x w → F) (q : Bool × aux_sym_6424 J x) : F :=
  q.2.elim (fun _ => 0) fun r => Y r.1 ((r.2.1, .inl (r.2.2, q.1)), .inl (.inl true)) *
    Y r.1 ((r.2.1, .inl (r.2.2, q.1)), .inl (.inl false))
def aux_sym_7427 (z : auxDef_861 J AuxStruct224 x w → F) (a : AuxNs76 J x w → F) : aux_sym_7418 :=
  aux_sym_294 ((fun q => a (.inr q)) = aux_sym_8685 (fun j k => z (.inl (j, .inl k))) fun j k => a (.inl (j, .inl (.inl k))))
def aux_sym_9571 (z : auxDef_861 J AuxStruct224 x w → F) (a : AuxNs76 J x w → F) : aux_sym_7418 :=
  aux_sym_7427 z a * aux_sym_5369 A (fun j k => z (.inl (j, .inl k))) (fun j k => z (.inl (j, .inr k)))
    (fun j q => z (.inr (q.1, j, q.2))) fun j k => a (.inl (j, k))
def aux_sym_2217 (z : aux_sym_1357 J AuxStruct224 T x w → F) : aux_sym_7418 :=
  aux_sym_294 ((fun q => z (.inr (.inr q))) = aux_sym_4594 fun κ k => z (.inr (.inl (κ, k)))) *
    (aux_sym_7427 (fun k => z (.inl (.inl k))) (fun k => z (.inl (.inr k))) *
      AuxNs160 A aux_sym_9593 (fun j k => z (.inl (.inl (.inl (j, .inl k))))) (fun j k => z (.inl (.inl (.inl (j, .inr k)))))
        (fun j q => z (.inl (.inl (.inr (q.1, j, q.2))))) (fun j k => z (.inl (.inr (.inl (j, .inl k)))))
        (fun j k => z (.inl (.inr (.inl (j, .inr k))))) fun κ k => z (.inr (.inl (κ, k))))
def aux_sym_9610 (z : aux_sym_1357 J AuxStruct224 T x w → F) (q : aux_sym_733 J x × ((Bool ⊕ T) ⊕ Fin w)) : F :=
  q.1.elim (fun o => aux_decl_340 aux_sym_4369 em (fun j k => z (.inl (.inl (.inl (j, .inl k)))))
    (fun j k => z (.inl (.inr (.inl (j, .inl k))))) o.1 (o.2, q.2)) fun κ => z (.inr (.inl (κ.1, κ.2, q.2)))
def aux_sym_74 (z : aux_sym_1357 J AuxStruct224 T x w → F) : aux_sym_733 J x × ((Bool ⊕ T') ⊕ Fin w) → F :=
  aux_decl_418 e (Sum.map Prod.fst Prod.fst) (aux_sym_9610 aux_sym_4369 em z)
def auxDef_2628 : AuxStruct196 J AuxStruct224 x → aux_sym_1357 J AuxStruct224 T x w :=
  Sum.elim (Sum.elim (fun q => .inl (.inl (.inl (q.1, .inl q.2)))) fun q => .inl (.inr (.inl (q.1, .inl (.inl q.2)))))
    (Sum.elim (fun q => .inr (.inl (q.1, q.2, .inl (.inl true))))
      (Sum.elim (fun q => .inl (.inr (.inr q))) fun q => .inr (.inr q)))

lemma aux_eq_lem_8501 (z : aux_sym_1357 J AuxStruct224 T x w → F) : aux_sym_7730 (aux_sym_74 aux_sym_4369 em e z) = auxDef_8048 aux_sym_4369 em (fun j k => z (.inl (.inl (.inl (j, .inl k)))))
    (fun j k => z (.inl (.inr (.inl (j, .inl k))))) fun κ k => z (.inr (.inl (κ, k))) :=
  prod_lem_107 e (aux_sym_9610 aux_sym_4369 em z)

lemma aux_eq_lem_7033 (c : J → Bool ⊕ AuxStruct224 → F) (m : J → aux_sym_7954 x → F) (b : Bool) :
    wt (fun j => aux_sym_8685 c m (b, j)) = wt fun j => m j (.inl (.inl b)) * c j (.inl false) := by
  rw [aux_lem_13047]
  exact (congrArg _ aux_lem_17237).trans (add_zero _)
private lemma aux_iff_lem_1098 {a b : F} : a * b = 1 ↔ a = 1 ∧ b = 1 := by
  revert a b
  decide

lemma sum_eq_lem_672 (Y : aux_sym_2821 x → aux_sym_5465 J T x w → F) (b : Bool) : wt (fun j => aux_sym_4594 Y (b, j)) = ∑ κ, aux_decl_947 (Y κ) b := by
  rw [aux_lem_13047, show (fun j => aux_sym_4594 Y (b, Sum.inl j)) = fun _ => 0 from rfl, aux_lem_17237, zero_add, aux_sym_3141]
  refine Finset.sum_congr rfl fun κ _ => ?_
  simp only [wt, aux_decl_947, aux_sym_4594, Sum.elim_inr, aux_iff_lem_1098]

variable {A}
lemma card_eq_lem_136 (h0 : AuxNs5469 A) (h1 : AuxNs2836 A) (h2 : sumProdDef_14 A D i p) :
    AuxNs408 D i p (card J) 0 (fun z : auxDef_861 J AuxStruct224 x w → F => aux_sym_7730 (fun j => z (.inl j)) *
      aux_sym_294 (∀ j, z (.inr (false, j)) = z (.inr (true, j)))) (aux_sym_9571 A) fun _ a c => wt fun j => a (.inr (c, j)) := by
  refine aux_eq_lem_5655 (f' := fun (z : auxDef_861 J AuxStruct224 x w → F) (a : J × (aux_sym_604 x w ⊕ AuxStruct242 x w) → F) => aux_sym_5369 A (fun j k => z (.inl (j, .inl k))) (fun j k => z (.inl (j, .inr k)))
    (fun j q => z (.inr (q.1, j, q.2))) fun j k => a (j, k))
    (g := fun (z : auxDef_861 J AuxStruct224 x w → F) (a : J × (aux_sym_604 x w ⊕ AuxStruct242 x w) → F) => aux_sym_8685 (fun j k => z (.inl (j, .inl k))) fun j k => a (j, .inl (.inl k))) ?_
  refine aux_lem_25130 fun z => ?_
  refine (aux_lem_7422 h0 h1 h2 (fun j k => z (.inl (j, .inl k))) (fun j k => z (.inl (j, .inr k)))
    fun j q => z (.inr (q.1, j, q.2))).congr (fun _ => ?_) fun _ k => ?_
  · simp only [aux_sym_7938, prod_eq_lem_128]
    congr 1
    exact aux_eq_lem_4920 ⟨fun h j k => h (j, k), fun h q => h q.1 q.2⟩
  · simp only [aux_eq_lem_7033]
    exact sum_eq_lem_59 fun v => aux_sym_294 ((fun b => wt fun j => v j (aux_sym_140 b) * z (.inl (j, .inl (.inl false)))) = k) *
      aux_sym_5369 A _ _ _ v

lemma card_lem_62 (h1 : AuxNs2836 A) (hA : ∀ b y, AuxNs6840 i (i + 1) (A b y) ∧ aux_sym_2804 D (A b y) ≤ 2 ^ (2 * s))
    (h3 : auxDef_4830 aux_sym_9593 D (i + 1) p u m) :
    AuxNs408 D (i + 1) p (card (aux_sym_2821 x) * u) (card J * (2 * s) + card (aux_sym_2821 x) * m)
      (fun z : (auxDef_861 J AuxStruct224 x w → F) × (AuxNs76 J x w → F) => aux_sym_9571 A z.1 z.2)
      (fun z a => aux_sym_2217 A aux_sym_9593 (Sum.elim (Sum.elim z.1 z.2) a) * aux_sym_7730 (aux_sym_74 aux_sym_4369 em e (Sum.elim (Sum.elim z.1 z.2) a)))
      fun _ a c => wt fun j => a (.inr (c, j)) := by
  simp only [aux_sym_2217, aux_eq_lem_8501, mul_assoc]
  refine aux_eq_lem_5655 (f' := fun (z : (auxDef_861 J AuxStruct224 x w → F) × (AuxNs76 J x w → F)) (a : aux_sym_2821 x × aux_sym_5465 J T x w → F) => aux_sym_7427 z.1 z.2 *
    (AuxNs160 A aux_sym_9593 (fun j k => z.1 (.inl (j, .inl k))) (fun j k => z.1 (.inl (j, .inr k)))
      (fun j q => z.1 (.inr (q.1, j, q.2))) (fun j k => z.2 (.inl (j, .inl k))) (fun j k => z.2 (.inl (j, .inr k)))
      (fun κ k => a (κ, k)) *
      auxDef_8048 aux_sym_4369 em (fun j k => z.1 (.inl (j, .inl k))) (fun j k => z.2 (.inl (j, .inl k))) fun κ k => a (κ, k)))
    (g := fun (_ : (auxDef_861 J AuxStruct224 x w → F) × (AuxNs76 J x w → F)) (a : aux_sym_2821 x × aux_sym_5465 J T x w → F) => aux_sym_4594 fun κ k => a (κ, k)) ?_
  refine aux_lem_25130 fun z => ?_
  have h := aux_lem_274 (m' := 0) (aux_lem_14521 aux_sym_9593 aux_sym_4369 em (c := fun j k => z.1 (.inl (j, .inl k)))
    (y := fun j k => z.1 (.inl (j, .inr k))) (t := fun j q => z.1 (.inr (q.1, j, q.2))) h1 hA h3
    fun j k => z.2 (.inl (j, k))) (fun _ => aux_sym_7427 z.1 z.2) (fun _ => AuxNs5954.aux_sym_2 (AuxNs5954.aux_sym_294 _))
    fun _ => (aux_le_lem_3759 _).trans (by norm_num)
  refine (h.mono le_rfl (zero_add _).le).congr (fun _ => rfl) fun _ k => ?_
  simp only [sum_eq_lem_672]
  exact sum_eq_lem_59 fun Y => aux_sym_294 ((fun b => ∑ κ, aux_decl_947 (Y κ) b) = k) * (aux_sym_7427 z.1 z.2 *
    (AuxNs160 A aux_sym_9593 _ _ _ _ _ Y * auxDef_8048 aux_sym_4369 em _ _ Y))

lemma aux_eq_lem_424 (z z' : aux_sym_1357 J AuxStruct224 T x w → F) (h : (fun q => z (auxDef_2628 q)) = fun q => z' (auxDef_2628 q)) :
    (∀ j, aux_sym_74 aux_sym_4369 em e z (j, .inl (.inl true)) = aux_sym_74 aux_sym_4369 em e z' (j, .inl (.inl true))) ∧
    ∀ c j, z (.inl (.inr (.inr (c, j)))) = z' (.inl (.inr (.inr (c, j)))) ∧
      z (.inr (.inr (c, j))) = z' (.inr (.inr (c, j))) := by
  have H := congrFun h
  refine ⟨fun j => ?_, fun c j => ⟨H (.inr (.inr (.inl (c, j)))), H (.inr (.inr (.inr (c, j))))⟩⟩
  rcases j with ⟨_ | r, j⟩ | κ
  · exact H (.inl (.inl (j, .inl true)))
  · exact H (.inl (.inr (j, .inl r)))
  · exact H (.inr (.inl κ))

end
end aux_sym_4249.AuxNs385.AuxNs5553
