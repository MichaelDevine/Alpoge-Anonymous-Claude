module
public import Proofs.LinearRecurrence.CorollariesLinearRecurrence98

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement

private theorem core_arithmetic_prop_lem_2776 {σ : Type*} [Primcodable σ] {step : σ → σ} {a : σ → ℕ} {b : σ → ℕ → ℕ}
    {F : ℕ → σ → ℕ} (h0 : ∀ s, F 0 s = a s) (hs : ∀ k s, F (k + 1) s = b s (F k (step s)))
    (core_arithmetic_exists_lem_630 : Primrec step) (ha : Primrec a) (hb : Primrec₂ b) : Primrec₂ F := by
  have core_arithmetic_le_of_exp_norm_lem : Primrec fun p : ℕ × σ => step^[p.1] p.2 :=
    Primrec.nat_iterate Primrec.fst Primrec.snd (core_arithmetic_exists_lem_630.comp₂ Primrec₂.right)
  have hg : Primrec₂ fun (p : ℕ × σ) (q : ℕ × ℕ) => b (step^[p.1 - (q.1 + 1)] p.2) q.2 :=
    hb.comp₂ (core_arithmetic_le_of_exp_norm_lem.comp₂ ((Primrec.nat_sub.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))).pair (Primrec.snd.comp Primrec.fst)).to₂)
      (Primrec.snd.comp Primrec.snd).to₂
  have hG := Primrec.nat_rec (ha.comp core_arithmetic_le_of_exp_norm_lem) hg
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

attribute [local irreducible] abelianHeightsDef_298 abelianHeightsDef_632 combinatoricsGraphDef_294 IsCombinatoricsGraphLePred46 IsAbelianHeightsLePred74 coreArithmeticDef_444

private theorem core_arithmetic_eq_lem_18304 : Primrec sum_exists_lem_172 :=
  (combinatorics_graph_eq_lem_4806.comp Primrec.fst).pair ((combinatorics_graph_eq_lem_2390.comp Primrec.fst
    (Primrec.fst.comp Primrec.snd)).pair (Primrec.nat_mul.comp Primrec.fst
      (Primrec.succ.comp (Primrec.snd.comp Primrec.snd))))

private theorem core_arithmetic_eq_lem_25760 : Primrec₂ separableAbsAbsDef :=
  core_arithmetic_prop_lem_2776 (fun _ => rfl) (fun _ _ => rfl) core_arithmetic_eq_lem_18304 abelian_heights_eq_lem_1452
    (Primrec.nat_max.comp₂ (abelian_heights_eq_lem_1452.comp₂ Primrec₂.left) Primrec₂.right)

private theorem core_arithmetic_eq_lem_6836 : Primrec₂ IsSeparableAbsEqZeroPred := by
  have hc : Primrec fun s : ℕ × ℕ × ℕ => IsAbelianHeightsLePred74 (combinatoricsGraphDef_294 s.1) (IsCombinatoricsGraphLePred46 s.1 s.2.1) +
      coreArithmeticDef_444 (combinatoricsGraphDef_294 s.1) (IsCombinatoricsGraphLePred46 s.1 s.2.1 + s.2.1) := by
    have hd := combinatorics_graph_eq_lem_4806.comp (Primrec.fst (α := ℕ) (β := ℕ × ℕ))
    have hC := combinatorics_graph_eq_lem_2390.comp (Primrec.fst (α := ℕ) (β := ℕ × ℕ)) (Primrec.fst.comp Primrec.snd)
    exact Primrec.nat_add.comp (abelian_heights_eq_lem_900.comp hd hC)
      (abelian_heights_eq_lem_1144.comp hd (Primrec.nat_add.comp hC (Primrec.fst.comp Primrec.snd)))
  refine core_arithmetic_prop_lem_2776 (b := fun s x => max (abelianHeightsDef_632 s.1 s.2.1 s.2.2) (x +
      (IsAbelianHeightsLePred74 (combinatoricsGraphDef_294 s.1) (IsCombinatoricsGraphLePred46 s.1 s.2.1) +
        coreArithmeticDef_444 (combinatoricsGraphDef_294 s.1) (IsCombinatoricsGraphLePred46 s.1 s.2.1 + s.2.1))))
    (fun _ => rfl) (fun _ _ => by simp only [IsSeparableAbsEqZeroPred, Nat.add_assoc]) core_arithmetic_eq_lem_18304 abelian_heights_eq_lem_1294
    (Primrec.nat_max.comp₂ (abelian_heights_eq_lem_1294.comp₂ Primrec₂.left)
      (Primrec.nat_add.comp₂ Primrec₂.right (hc.comp₂ Primrec₂.left)))

private theorem core_arithmetic_eq_lem_25388 : Primrec fun t : ℕ × ℕ × ℕ => (t.1, t.2.1 + 1, t.2.2) :=
  Primrec.fst.pair ((Primrec.succ.comp (Primrec.fst.comp Primrec.snd)).pair (Primrec.snd.comp Primrec.snd))

theorem core_arithmetic_eq_lem_19654 : Primrec (fun t : ℕ × ℕ × ℕ => linearRecurrenceDef_98 t.1 t.2.1 t.2.2) :=
  core_arithmetic_eq_lem_25760.comp Primrec.fst core_arithmetic_eq_lem_25388

theorem core_arithmetic_eq_lem_18888 : Primrec (fun t : ℕ × ℕ × ℕ => linearRecurrenceDef_146 t.1 t.2.1 t.2.2) :=
  core_arithmetic_eq_lem_6836.comp Primrec.fst core_arithmetic_eq_lem_25388

end Corollaries
