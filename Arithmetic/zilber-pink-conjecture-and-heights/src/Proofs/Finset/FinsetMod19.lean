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
  refine .aux_lem_8390 id (fun b => b.1.1.map (fun c => ((c, b.1.2), b.2)) fun c => ((c, b.1.2), b.2)) ?_ fun _ => le_rfl
  rintro (a | a) ⟨⟨b | b, k'⟩, k''⟩ <;> funext k x <;> simp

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
  refine ⟨Sum.elim (fun a => Sum.elim (fun a' => if a' = a then 1 else 0) 0)
      fun i => Sum.elim (fun a' => if a' = J i then 1 else 0) fun i' => if i' = i then -1 else 0,
    Sum.elim (fun b => Sum.elim (fun c => if c.1.1 = b then if c.1.2 = c.2 then 1 else 0 else 0)
      fun b' => if b' = b then 1 else 0) fun c => Sum.elim (fun c' => if c' = c then 1 else 0) 0, ?_, ?_⟩
  · intro a b k x
    simp only [Fintype.sum_sum_type]
    rcases a with a | a <;> rcases b with b | b
    · simp [Fintype.sum_prod_type]
    · simp [-mul_ite]
    · simp [Fintype.sum_prod_type]
    · simp [-mul_ite]
  · rintro (a | i) (a' | i') h
    · exact (congrArg Y.w (ite_ne_right_iff.1 h).1).ge
    · exact absurd rfl h
    · exact (congrArg Y.w (ite_ne_right_iff.1 h).1).ge
    · exact (congrArg (Y.aux_sym_60 J).w (ite_ne_right_iff.1 h).1).ge

variable {F : Flat} {h s G : ℝ}

theorem aux_lem_24256 (hG : 0 < G) : Le F h s G 1 (Y ⊞ (Y.aux_sym_60 J).aux_sym_3228 K) (aux_sym_9805 Y J) := by
  intro Z
  let α : (aux_sym_9805 Y J ⊞ Z).O → ℕ := Sum.elim (Sum.elim 1 0) 1
  let β : (aux_sym_9805 Y J ⊞ Z).Z → ℕ := Sum.elim (Sum.elim 0 1) 0
  rw [one_mul]
  refine le_trans (AuxNs451.aux_lem_7908 F ?_ hG) (aux_le_lem_3406 F (aux_sym_9805 Y J ⊞ Z) α β 1 ?_ hG)
  · refine .aux_lem_8390 id id ?_ fun _ => le_rfl
    rintro ((a | a) | a) ((b | b) | b) <;> funext k x <;> simp [α, β]
  · rintro ((a | a) | a) ((b | b) | b) k x hx <;> first | exact absurd rfl hx | simp [α, β]

theorem aux_decl_111 (hG : 0 < G) : Le F h s G 1 (Y ⊞ (Y.aux_sym_60 J).aux_sym_3228 K) (Y.aux_sym_3228 K ⊞ Y.aux_sym_60 J) :=
  (aux_lem_24256 Y J hG).aux_lem_19682 (aux_lem_31408 Y J) zero_le_one hG

end aux_sym_4249.AuxNs65.AuxNs1448.aux_sym_10453
