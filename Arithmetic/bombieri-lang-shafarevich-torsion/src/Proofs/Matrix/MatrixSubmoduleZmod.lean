import Proofs.Matrix.MatrixZmodPrime12
import Proofs.Submodule.SubmoduleAlgHomZmod

open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_4249.aux_sym_1256

namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209.AuxNs2044

section Omega
variable {p m : ℕ} [Fact p.Prime] {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} (X : AuxNs2134 m Ω κ)

abbrev aux_sym_5632 : aux_sym_1256.aux_sym_3096 p Ω :=
  aux_sym_48 p (auxDef_8627 p) (aux_sym_8347 (X.aux_sym_1545 0).up (AuxNs6353.AuxNs3026 X 0 1 1) (X.aux_sym_1545 0).aux_sym_9054)

theorem aux_eq_lem_6962 (s : OnePoint (aux_sym_7932 p)) : (aux_sym_5632 X).aux_sym_347 s = AuxNs6353.aux_sym_8 X 0 1 s := aux_eq_lem_14502 p _ _ s

private theorem card_eq_lem_39 : (auxDef_8627 p).card = 3 := by
  classical
  simp [auxDef_8627]

private theorem sum_eq_lem_241 (f : OnePoint (aux_sym_7932 p) → ℝ) :
    ∑ v ∈ auxDef_8627 p, f v = f ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) + f ((1 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) + f ∞ := by
  classical
  simp [auxDef_8627, Finset.sum_insert, add_assoc]

theorem aux_le_lem_1000 (t : aux_sym_7932 p) (aux_sym_9449 : t ≠ 0) (aux_sym_799 : t ≠ 1) :
    aux_sym_2804 (aux_sym_5632 X) ^ 2 ≤ (aux_sym_5632 X).aux_sym_281 (t : aux_sym_7932 p) ((aux_sym_5632 X).aux_sym_347 (t : aux_sym_7932 p)) := by
  have hs : ((t : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) ∉ auxDef_8627 p := by simp [auxDef_8627, aux_sym_9449, aux_sym_799]
  have := le_of_nnreal_card_lem p (auxDef_8627 p) (aux_sym_8347 (X.aux_sym_1545 0).up (AuxNs6353.AuxNs3026 X 0 1 1) (X.aux_sym_1545 0).aux_sym_9054) (by rw [card_eq_lem_39]; norm_num)
    hs 1 (by rw [card_eq_lem_39]; norm_num) one_ne_zero (aux_sym_5632 X)
  rw [aux_sym_2604, NNReal.coe_one, div_one, inv_one, one_smul, ← aux_eq_lem_14502] at this
  exact this


private theorem aux_lem_23674 :
    (aux_sym_5632 X).aux_sym_281 ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) (X.aux_sym_1545 0).up + (aux_sym_5632 X).aux_sym_281 ((1 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))
        (AuxNs6353.AuxNs3026 X 0 1 1) + (aux_sym_5632 X).aux_sym_281 ∞ (X.aux_sym_1545 0).aux_sym_9054 - (aux_sym_5632 X).aux_sym_92 = aux_sym_2804 (aux_sym_5632 X) ^ 2 := by
  have H := (aux_lem_17755 p (auxDef_8627 p) (aux_sym_8347 (X.aux_sym_1545 0).up (AuxNs6353.AuxNs3026 X 0 1 1) (X.aux_sym_1545 0).aux_sym_9054)).eq
  rw [aux_sym_10033.AuxNs4528.AuxNs6552, sum_eq_lem_241, AuxNs6353.aux_eq_lem_5371, AuxNs6353.aux_eq_lem_7447, AuxNs6353.aux_eq_lem_1041] at H
  exact H

private theorem aux_le_lem_10309 :
    (aux_sym_5632 X).aux_sym_281 ((1 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) (AuxNs6353.AuxNs3026 X 0 1 1) ≤ aux_sym_2804 (aux_sym_5632 X) ^ 2 := by
  have h := aux_sym_10033.AuxNs4528.aux_le_lem_9326 (aux_sym_5632 X) ((1 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) (AuxNs6353.AuxNs3026 X 0 1 1)
  have fib : (aux_sym_5632 X).aux_sym_347 ((1 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) = AuxNs6353.AuxNs3026 X 0 1 1 := by
    rw [aux_eq_lem_6962]; exact AuxNs6353.aux_eq_lem_11583 X zero_ne_one
  have n := aux_sym_10033.AuxNs4528.aux_eq_lem_8989 (aux_sym_5632 X) ((1 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))
  rw [fib] at h n
  rwa [aux_sym_2604, n] at h

theorem aux_le_lem_2988 (hsum : aux_sym_6129 (X.aux_sym_1545 0).up (AuxNs6353.aux_sym_8 X 0 1 ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))) +
      aux_sym_6129 (X.aux_sym_1545 0).aux_sym_9054 (AuxNs6353.aux_sym_8 X 0 1 ∞) ≤ κ) : (aux_sym_5632 X).aux_sym_92 ≤ κ := by
  have e := aux_lem_23674 X
  have h0 := aux_sym_10033.AuxNs4528.aux_le_lem_9326 (aux_sym_5632 X) ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) (X.aux_sym_1545 0).up
  have hinf := aux_sym_10033.AuxNs4528.aux_le_lem_9326 (aux_sym_5632 X) ∞ (X.aux_sym_1545 0).aux_sym_9054
  rw [aux_eq_lem_6962] at h0 hinf
  linarith [aux_le_lem_10309 X]

theorem aux_le_lem_606 (hgen : ∃ a b : aux_sym_7932 p, a ≠ b ∧ a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 ∧ b ≠ 1 ∧
      κ ≤ aux_sym_2804 (aux_sym_5632 X) ^ 2 - aux_sym_6129 (AuxNs6353.aux_sym_8 X 0 1 (a : aux_sym_7932 p)) (AuxNs6353.aux_sym_8 X 0 1 (b : aux_sym_7932 p))) :
    κ ≤ (aux_sym_5632 X).aux_sym_92 := by
  obtain ⟨a, b, hab, ha0, aux_sym_4153, aux_sym_989, hb1, hk⟩ := hgen
  have fin : (aux_sym_5632 X).AuxNs1207 :=
    (aux_lem_17755 p (auxDef_8627 p) (aux_sym_8347 (X.aux_sym_1545 0).up (AuxNs6353.AuxNs3026 X 0 1 1) (X.aux_sym_1545 0).aux_sym_9054)).fin
  rw [← aux_eq_lem_6962, ← aux_eq_lem_6962] at hk
  have aux_sym_5630 := aux_sym_1955 p (a := ((a : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))) (b := ((b : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)))
    (by simpa using hab) ((aux_sym_5632 X).aux_sym_347 (a : aux_sym_7932 p)) ((aux_sym_5632 X).aux_sym_347 (b : aux_sym_7932 p)) fin
  have aux_sym_741 := aux_le_lem_1000 X a ha0 aux_sym_4153
  have aux_sym_3044 := aux_le_lem_1000 X b aux_sym_989 hb1
  have box := aux_sym_10033.AuxNs4528.aux_le_lem_10053 (aux_sym_5632 X) ((a : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) 0
    ((aux_sym_5632 X).aux_sym_347 (a : aux_sym_7932 p) ⊞₂ (aux_sym_5632 X).aux_sym_347 (b : aux_sym_7932 p))
  rw [aux_sym_10033.AuxNs4528.aux_eq_zero_lem_1836, zero_add, aux_sym_7494 0, aux_sym_4274] at box
  have h_step_47729 := aux_sym_10033.AuxNs4528.aux_le_lem_9326 (aux_sym_5632 X) ((a : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))
    ((aux_sym_5632 X).aux_sym_347 (a : aux_sym_7932 p) ⊞₂ (aux_sym_5632 X).aux_sym_347 (b : aux_sym_7932 p))
  have self := AuxNs3948.aux_eq_lem_5545 ((aux_sym_5632 X).aux_sym_347 (a : aux_sym_7932 p)) ((aux_sym_5632 X).aux_sym_347 (b : aux_sym_7932 p))
  have aux_sym_8270 : aux_sym_2804 ((aux_sym_5632 X).aux_sym_347 (a : aux_sym_7932 p)) = aux_sym_2804 (aux_sym_5632 X) := aux_sym_10033.AuxNs4528.aux_eq_lem_8989 _ _
  have c1 := aux_sym_876 (aux_sym_5632 X) (aux_sym_10033.AuxNs4528.aux_sym_2745 (aux_sym_10033.AuxNs1460.aux_decl_111 (aux_sym_7932 p) p)
    ((aux_sym_5632 X).aux_sym_347 (a : aux_sym_7932 p) ⊞₂ (aux_sym_5632 X).aux_sym_347 (b : aux_sym_7932 p)))
  have c2 := aux_sym_876 ((aux_sym_5632 X).aux_sym_347 (a : aux_sym_7932 p) ⊞₂ (aux_sym_5632 X).aux_sym_347 (b : aux_sym_7932 p)) ((aux_sym_5632 X).aux_sym_347 (a : aux_sym_7932 p))
  have h_step_30836 : aux_sym_2804 ((aux_sym_5632 X).aux_sym_347 (a : aux_sym_7932 p)) ^ 2 = aux_sym_2804 (aux_sym_5632 X) ^ 2 := by rw [aux_sym_8270]
  linarith

theorem aux_le_lem_5989 (hsum : aux_sym_6129 (X.aux_sym_1545 0).up (AuxNs6353.aux_sym_8 X 0 1 ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))) +
      aux_sym_6129 (X.aux_sym_1545 0).aux_sym_9054 (AuxNs6353.aux_sym_8 X 0 1 ∞) ≤ κ) (aux_sym_4448 : κ ≤ (aux_sym_5632 X).aux_sym_92) :
    aux_sym_2804 (aux_sym_5632 X) ^ 2 ≤
      (aux_sym_5632 X).aux_sym_281 ((1 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) ((aux_sym_5632 X).aux_sym_347 ((1 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))) := by
  have e := aux_lem_23674 X
  have h0 := aux_sym_10033.AuxNs4528.aux_le_lem_9326 (aux_sym_5632 X) ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) (X.aux_sym_1545 0).up
  have hinf := aux_sym_10033.AuxNs4528.aux_le_lem_9326 (aux_sym_5632 X) ∞ (X.aux_sym_1545 0).aux_sym_9054
  rw [aux_eq_lem_6962] at h0 hinf
  rw [aux_eq_lem_6962, AuxNs6353.aux_eq_lem_11583 X zero_ne_one]
  linarith

open Classical in
private def aux_sym_159 : GL (Fin 2) (aux_sym_7932 p) := Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1, 1; 0, 1] (by simp)

open Classical in
private theorem aux_lem_19431 (t : aux_sym_7932 p) : (aux_sym_159 : GL (Fin 2) (aux_sym_7932 p)) • ((t : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) =
    ((1 - t : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) := by
  simp [aux_sym_159, OnePoint.smul_some_eq_ite, neg_add_eq_sub]

open Classical in
private theorem aux_eq_lem_5055 : (aux_sym_159 : GL (Fin 2) (aux_sym_7932 p)) • (∞ : OnePoint (aux_sym_7932 p)) = ∞ := by
  simp [aux_sym_159, OnePoint.smul_infty_eq_ite]

open Classical in
private theorem aux_lem_6947
    (hinf : X.a (AuxNs6353.auxDef_10022 p m 0 1) • AuxNs6353.aux_sym_8 X 0 1 ∞ = AuxNs6353.aux_sym_8 X 0 1 ∞) :
    (aux_sym_5632 X).aux_sym_1354 aux_sym_159 =
      (aux_sym_5632 X).hom (X.act.hom (AuxNs6353.auxDef_10022 p m 0 1)) (X.act.aux_sym_6360 (AuxNs6353.auxDef_10022 p m 0 1) Unit) := by
  refine aux_sym_10033.AuxNs4528.aux_eq_lem_763 _ _ fun s => ?_
  induction s using OnePoint.rec with
  | infty => rw [aux_sym_10033.AuxNs4528.aux_eq_lem_2935, aux_eq_lem_5055, aux_sym_10033.AuxNs4528.aux_eq_lem_14799, aux_eq_lem_6962]; exact hinf.symm
  | coe t =>
    rw [aux_sym_10033.AuxNs4528.aux_eq_lem_2935, aux_lem_19431, aux_sym_10033.AuxNs4528.aux_eq_lem_14799, aux_eq_lem_6962, aux_eq_lem_6962]
    exact (AuxNs6353.aux_eq_lem_14765 X zero_ne_one t).symm

open Classical in
private theorem aux_lem_31924
    (hinf : X.a (AuxNs6353.auxDef_10022 p m 0 1) • AuxNs6353.aux_sym_8 X 0 1 ∞ = AuxNs6353.aux_sym_8 X 0 1 ∞) :
    (aux_sym_5632 X).aux_sym_281 ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) ((aux_sym_5632 X).aux_sym_347 ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))) =
      (aux_sym_5632 X).aux_sym_281 ((1 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) ((aux_sym_5632 X).aux_sym_347 ((1 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))) := by
  have e := aux_lem_6947 X hinf
  have aux_sym_1305 : (aux_sym_159 (p := p)) • ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) = ((1 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) := by
    rw [aux_lem_19431, sub_zero]
  have ms := (aux_sym_10033.AuxNs4528.aux_eq_lem_14563 (aux_sym_5632 X) (aux_sym_5632 X) ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))
    ((aux_sym_5632 X).aux_sym_347 ((1 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))) (aux_sym_159 (p := p))).2.2
  have fib : (aux_sym_5632 X).aux_sym_347 ((1 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) =
      aux_sym_3844.aux_decl_926 (X.act.hom (AuxNs6353.auxDef_10022 p m 0 1)) (X.act.aux_sym_6360 (AuxNs6353.auxDef_10022 p m 0 1) Unit)
        ((aux_sym_5632 X).aux_sym_347 ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))) := by
    rw [← aux_sym_10033.AuxNs4528.aux_eq_lem_14799, ← e, aux_sym_10033.AuxNs4528.aux_eq_lem_2935, aux_sym_1305]
  rw [aux_sym_1305, e] at ms
  have key : aux_sym_10033.AuxNs4528.aux_sym_281 ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))
      (aux_sym_3844.aux_decl_926 (X.act.hom (AuxNs6353.auxDef_10022 p m 0 1)) (X.act.aux_sym_6360 (AuxNs6353.auxDef_10022 p m 0 1) Unit)
        ((aux_sym_5632 X).aux_sym_347 ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))))
      ((aux_sym_5632 X).hom (X.act.hom (AuxNs6353.auxDef_10022 p m 0 1)) (X.act.aux_sym_6360 (AuxNs6353.auxDef_10022 p m 0 1) Unit)) =
      (aux_sym_5632 X).aux_sym_281 ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) ((aux_sym_5632 X).aux_sym_347 ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))) :=
    aux_sym_10033.AuxNs4528.aux_eq_lem_3652 _ _ _ _ _
  rw [← fib] at key
  exact key.symm.trans ms

omit [Fact p.Prime] in
private theorem zmod_eq_lem_70 : aux_sym_251 (aux_sym_253 1 : aux_sym_7019 p m) ⊓ aux_sym_251 ((p : ZMod (p ^ (m + 1))) • aux_sym_253 0) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  obtain ⟨⟨c, rfl⟩, ⟨d, hd⟩⟩ := And.intro (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).1)
    (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).2)
  have h1 := congrArg (fun v : aux_sym_7019 p m => v 1) hd
  simp at h1
  simp [← h1]

omit [Fact p.Prime] in
private theorem zmod_eq_lem_110 : aux_sym_251 (aux_sym_253 1 : aux_sym_7019 p m) ⊓ aux_sym_251 ((p : ZMod (p ^ (m + 1))) • (aux_sym_253 0 + aux_sym_253 1)) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  obtain ⟨⟨c, rfl⟩, ⟨d, hd⟩⟩ := And.intro (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).1)
    (Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).2)
  have h0 := congrArg (fun v : aux_sym_7019 p m => v 0) hd
  simp at h0
  rw [← hd, smul_smul, h0, zero_smul]

omit [Fact p.Prime] in
private theorem zmod_lem_53 : aux_sym_251 (aux_sym_253 1 : aux_sym_7019 p m) ⊔ aux_sym_251 ((p : ZMod (p ^ (m + 1))) • (aux_sym_253 0 + aux_sym_253 1)) =
    aux_sym_251 (aux_sym_253 1 : aux_sym_7019 p m) ⊔ aux_sym_251 ((p : ZMod (p ^ (m + 1))) • aux_sym_253 0) := by
  refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_) <;>
    refine (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_sup.2 ?_)
  · exact ⟨(p : ZMod (p ^ (m + 1))) • aux_sym_253 1, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
      (p : ZMod (p ^ (m + 1))) • aux_sym_253 0, Submodule.mem_span_singleton_self _, by rw [smul_add, add_comm]⟩
  · exact ⟨-((p : ZMod (p ^ (m + 1))) • aux_sym_253 1), Submodule.neg_mem _ (Submodule.smul_mem _ _
      (Submodule.mem_span_singleton_self _)), (p : ZMod (p ^ (m + 1))) • (aux_sym_253 0 + aux_sym_253 1),
      Submodule.mem_span_singleton_self _, by rw [smul_add]; abel⟩

theorem eq_of_zmod_lem_295
    (hinf : AuxNs6353.aux_sym_8 X 0 1 ∞ = X.ζ (aux_sym_251 (aux_sym_253 1)) ⊞₂ X.ζ (aux_sym_251 ((p : ZMod (p ^ (m + 1))) • aux_sym_253 0))) :
    X.a (AuxNs6353.auxDef_10022 p m 0 1) • AuxNs6353.aux_sym_8 X 0 1 ∞ = AuxNs6353.aux_sym_8 X 0 1 ∞ := by
  have fg := fun v : aux_sym_7019 p m => (Or.inl (Submodule.fg_span_singleton v) : AuxNs3625 (aux_sym_251 v))
  rw [hinf, AuxNs723.aux_sym_7451, X.aux_eq_lem_3935 _ (fg _), X.aux_eq_lem_3935 _ (fg _), aux_eq_lem_11027, aux_eq_lem_11027, map_smul,
    AuxNs6353.aux_eq_lem_5985 zero_ne_one, AuxNs6353.aux_eq_lem_1162 zero_ne_one]
  have neg : aux_sym_251 (-aux_sym_253 1 : aux_sym_7019 p m) = aux_sym_251 (aux_sym_253 1) := by
    rw [← neg_one_smul (ZMod (p ^ (m + 1))) (aux_sym_253 1 : aux_sym_7019 p m)]
    exact Submodule.span_singleton_smul_eq isUnit_one.neg _
  rw [neg, X.aux_sym_8186.mod _ _ (fg _) (fg _), X.aux_sym_8186.mod _ _ (fg _) (fg _), zmod_eq_lem_70, zmod_eq_lem_110, zmod_lem_53]

theorem le_of_zmod_lem_39
    (hinf : AuxNs6353.aux_sym_8 X 0 1 ∞ = X.ζ (aux_sym_251 (aux_sym_253 1)) ⊞₂ X.ζ (aux_sym_251 ((p : ZMod (p ^ (m + 1))) • aux_sym_253 0)))
    (hsum : aux_sym_6129 (X.aux_sym_1545 0).up (AuxNs6353.aux_sym_8 X 0 1 ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))) +
      aux_sym_6129 (X.aux_sym_1545 0).aux_sym_9054 (AuxNs6353.aux_sym_8 X 0 1 ∞) ≤ κ)
    (hgen : ∃ a b : aux_sym_7932 p, a ≠ b ∧ a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 ∧ b ≠ 1 ∧
      κ ≤ aux_sym_2804 (aux_sym_5632 X) ^ 2 - aux_sym_6129 (AuxNs6353.aux_sym_8 X 0 1 (a : aux_sym_7932 p)) (AuxNs6353.aux_sym_8 X 0 1 (b : aux_sym_7932 p))) :
    (aux_sym_5632 X).AuxNs1207 ∧ (aux_sym_5632 X).aux_sym_92 ≤ κ ∧
      ∀ t : aux_sym_7932 p, aux_sym_2804 (aux_sym_5632 X) ^ 2 ≤ (aux_sym_5632 X).aux_sym_281 (t : aux_sym_7932 p) ((aux_sym_5632 X).aux_sym_347 (t : aux_sym_7932 p)) := by
  have aux_sym_4448 := aux_le_lem_606 X hgen
  refine ⟨(aux_lem_17755 p (auxDef_8627 p) (aux_sym_8347 (X.aux_sym_1545 0).up (AuxNs6353.AuxNs3026 X 0 1 1) (X.aux_sym_1545 0).aux_sym_9054)).fin,
    aux_le_lem_2988 X hsum, fun t => ?_⟩
  by_cases h0 : t = 0
  · subst h0
    rw [aux_lem_31924 X (eq_of_zmod_lem_295 X hinf)]
    exact aux_le_lem_5989 X hsum aux_sym_4448
  by_cases h1 : t = 1
  · subst h1
    exact aux_le_lem_5989 X hsum aux_sym_4448
  exact aux_le_lem_1000 X t h0 h1

end Omega
end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209.AuxNs2044
