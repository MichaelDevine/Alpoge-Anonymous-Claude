module

public import Proofs.Norm.NormFinsetSum3

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs1448.aux_sym_10453
variable {H : AuxNs3734} {K K' : Type} [Fintype K] [Fintype K']

open Classical in
@[reducible] def aux_sym_3228 (K : Type) [Fintype K] (P : aux_sym_10453 H K') : aux_sym_10453 H K where
  O := P.O
  Z := (P.Z × K') × K
  T a b k x := if b.2 = k then P.T a b.1.1 b.1.2 x else 0
  w := P.w

@[reducible] def aux_sym_60 (Y : aux_sym_10453 H K) {ι : Type} [Fintype ι] (J : ι → Y.O) : aux_sym_10453 H K where
  O := ι
  Z := Y.Z
  T i := Y.T (J i)
  w i := Y.w (J i)

theorem aux_lem_3379 (P P' : aux_sym_10453 H K') : ((P ⊞ P').aux_sym_3228 K).AuxNs451 (P.aux_sym_3228 K ⊞ P'.aux_sym_3228 K) := by
  refine .aux_lem_8390 id (fun ((b, k), k') => b.map (fun z => ((z, k), k')) fun z => ((z, k), k'))
    (fun a b => ?_) fun _ => le_rfl
  rcases a with a | a <;> rcases b with ⟨⟨b | b, _⟩, _⟩ <;> funext k x <;> simp [aux_sym_10453.add]

variable (Y : aux_sym_10453 H K) {ι : Type} [Fintype ι] (J : ι → Y.O)

@[reducible] def aux_sym_9805 : aux_sym_10453 H K where
  O := Y.O ⊕ ι
  Z := Y.Z ⊕ (Y.Z × K) × K
  T | .inl a, .inl b => Y.T a b
    | .inl a, .inr b => (Y.aux_sym_3228 K).T a b
    | .inr _, .inl _ => 0
    | .inr i, .inr b => ((Y.aux_sym_60 J).aux_sym_3228 K).T i b
  w := Sum.elim Y.w (Y.aux_sym_60 J).w

theorem aux_lem_31408 : (aux_sym_9805 Y J).AuxNs451 (Y.aux_sym_3228 K ⊞ Y.aux_sym_60 J) := by
  classical
  refine ⟨Sum.elim (fun a a' => if a' = .inl a then 1 else 0)
      fun i a' => (if a' = .inl (J i) then 1 else 0) - if a' = .inr i then 1 else 0,
    Sum.elim (fun b => Sum.elim (fun c => if c.1.1 = b ∧ c.1.2 = c.2 then 1 else 0)
      fun b' => if b' = b then 1 else 0) fun c => Sum.elim (fun c' => if c' = c then 1 else 0) 0,
    fun a b k x => ?_, fun a a' h => ?_⟩
  · simp only [Fintype.sum_sum_type, mul_assoc, ← mul_sum]
    rcases a with a | i <;> rcases b with b | c <;> simp [aux_sym_9805, aux_sym_10453.add] <;>
      first
      | rw [sum_eq_single c (fun b _ hb => by simp [hb]) (by simp)]; simp
      | rw [sum_eq_single ((b, k), k) (fun ⟨⟨_, _⟩, _⟩ _ _ => by grind) (by simp)]; simp
  · rcases a with a | i <;> rcases a' with a' | a' <;> simp_all [aux_sym_9805, aux_sym_10453.add]

variable {F : Flat} {h s G : ℝ}

theorem aux_lem_24256 (hG : 0 < G) : Le F h s G 1 (Y ⊞ (Y.aux_sym_60 J).aux_sym_3228 K) (aux_sym_9805 Y J) := fun Z => by
  rw [one_mul]
  refine (aux_le_lem_3406 F (aux_sym_9805 Y J ⊞ Z) (Sum.elim (Sum.elim 1 0) 1) (Sum.elim (Sum.elim 0 1) 0) 1
      (fun a b k x hx => ?_) hG).trans'
    (AuxNs451.aux_lem_7908 F (.aux_lem_8390 id id (fun a b => ?_) fun _ => le_rfl) hG) <;>
    rcases a with (a | a) | a <;> rcases b with (b | b) | b <;> (try funext k x) <;>
    simp_all [aux_sym_9805, aux_sym_10453.add]

theorem aux_decl_111 (hG : 0 < G) : Le F h s G 1 (Y ⊞ (Y.aux_sym_60 J).aux_sym_3228 K) (Y.aux_sym_3228 K ⊞ Y.aux_sym_60 J) :=
  (aux_lem_24256 Y J hG).aux_lem_19682 (aux_lem_31408 Y J) zero_le_one hG

end aux_sym_4249.AuxNs65.AuxNs1448.aux_sym_10453
