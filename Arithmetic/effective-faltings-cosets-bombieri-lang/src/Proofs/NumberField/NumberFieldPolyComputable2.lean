module
public import Proofs.NumberField.NumberFieldPolyFinset6

@[expose] public section

noncomputable section

namespace AuxNs3019

open NumberField IsDedekindDomain Real Module Polynomial aux_sym_4157

private theorem computable_lem_609 {σ : Type*} [Primcodable σ] {step : σ → σ} {a : σ → ℕ} {b : σ → ℕ → ℕ}
    {F : ℕ → σ → ℕ} (h0 : ∀ s, F 0 s = a s) (hs : ∀ k s, F (k + 1) s = b s (F k (step s)))
    (aux_sym_5024 : Primrec step) (ha : Primrec a) (hb : Primrec₂ b) : Primrec₂ F := by
  have aux_sym_6565 : Primrec fun p : ℕ × σ => step^[p.1] p.2 :=
    Primrec.nat_iterate Primrec.fst Primrec.snd (aux_sym_5024.comp₂ Primrec₂.right)
  have hg : Primrec₂ fun (p : ℕ × σ) (q : ℕ × ℕ) => b (step^[p.1 - (q.1 + 1)] p.2) q.2 :=
    hb.comp₂ (aux_sym_6565.comp₂ ((Primrec.nat_sub.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))).pair (Primrec.snd.comp Primrec.fst)).to₂)
      (Primrec.snd.comp Primrec.snd).to₂
  have hG := Primrec.nat_rec (ha.comp aux_sym_6565) hg
  have key : ∀ (k : ℕ) (s : σ) (i : ℕ), i ≤ k →
      i.rec (motive := fun _ => ℕ) (a (step^[k] s)) (fun j acc => b (step^[k - (j + 1)] s) acc) =
        F i (step^[k - i] s) := by
    intro k s i
    induction i with
    | zero => intro _; simp [h0]
    | succ i ih =>
      intro hi
      have hki : k - i = (k - (i + 1)) + 1 := by omega
      simp only [ih (by omega), hs, hki, Function.iterate_succ_apply']
  refine (hG.comp (Primrec.fst.pair Primrec.snd) Primrec.fst).of_eq fun p => ?_
  rw [key p.1 p.2 p.1 le_rfl, Nat.sub_self, Function.iterate_zero, id]

attribute [local irreducible] aux_sym_3557 aux_sym_8073 auxDef_5893 auxDef_8460 auxDef_9121 auxDef_2057

private theorem computable_lem_611 : Primrec aux_decl_733 :=
  (computable_lem_668.comp Primrec.fst).pair ((computable_lem_334.comp Primrec.fst
    (Primrec.fst.comp Primrec.snd)).pair (Primrec.nat_mul.comp Primrec.fst
      (Primrec.succ.comp (Primrec.snd.comp Primrec.snd))))

private theorem computable_lem_878 : Primrec₂ aux_sym_4489 :=
  computable_lem_609 (fun _ => rfl) (fun _ _ => rfl) computable_lem_611 computable_lem_367
    (Primrec.nat_max.comp₂ (computable_lem_367.comp₂ Primrec₂.left) Primrec₂.right)

private theorem computable_lem_225 : Primrec₂ auxDef_3162 := by
  have hc : Primrec fun s : ℕ × ℕ × ℕ => auxDef_9121 (auxDef_5893 s.1) (auxDef_8460 s.1 s.2.1) +
      auxDef_2057 (auxDef_5893 s.1) (auxDef_8460 s.1 s.2.1 + s.2.1) := by
    have hd := computable_lem_668.comp (Primrec.fst (α := ℕ) (β := ℕ × ℕ))
    have hC := computable_lem_334.comp (Primrec.fst (α := ℕ) (β := ℕ × ℕ)) (Primrec.fst.comp Primrec.snd)
    exact Primrec.nat_add.comp (computable_lem_232.comp hd hC)
      (computable_lem_290.comp hd (Primrec.nat_add.comp hC (Primrec.fst.comp Primrec.snd)))
  refine computable_lem_609 (b := fun s x => max (aux_sym_8073 s.1 s.2.1 s.2.2) (x +
      (auxDef_9121 (auxDef_5893 s.1) (auxDef_8460 s.1 s.2.1) +
        auxDef_2057 (auxDef_5893 s.1) (auxDef_8460 s.1 s.2.1 + s.2.1))))
    (fun _ => rfl) (fun _ _ => by simp only [auxDef_3162, Nat.add_assoc]) computable_lem_611 computable_lem_339
    (Primrec.nat_max.comp₂ (computable_lem_339.comp₂ Primrec₂.left)
      (Primrec.nat_add.comp₂ Primrec₂.right (hc.comp₂ Primrec₂.left)))

private theorem computable_lem_859 : Primrec fun t : ℕ × ℕ × ℕ => (t.1, t.2.1 + 1, t.2.2) :=
  Primrec.fst.pair ((Primrec.succ.comp (Primrec.fst.comp Primrec.snd)).pair (Primrec.snd.comp Primrec.snd))

theorem computable_lem_667 : Primrec (fun t : ℕ × ℕ × ℕ => auxDef_5491 t.1 t.2.1 t.2.2) :=
  computable_lem_878.comp Primrec.fst computable_lem_859

theorem computable_lem_638 : Primrec (fun t : ℕ × ℕ × ℕ => auxDef_8750 t.1 t.2.1 t.2.2) :=
  computable_lem_225.comp Primrec.fst computable_lem_859

end AuxNs3019
