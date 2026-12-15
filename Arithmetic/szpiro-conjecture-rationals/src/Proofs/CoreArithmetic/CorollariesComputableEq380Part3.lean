module
public import Proofs.MatrixLinear.CorollariesMatrixLinear880
public import Proofs.CoreArithmetic.CorollariesComputableEq380Part2
public import Proofs.CoreArithmetic.CorollariesComputableEq380

@[expose] public section

namespace Corollaries

variable {α : Type} [Primcodable α]

private theorem computable_eq_lem_380 : Primrec₂ fun a n : ℕ => a ^ n := by
  refine (Primrec.nat_rec (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂).of_eq ?_
  intro a n
  induction n with
  | zero => rfl
  | succ n ih => simp [pow_succ, ih]

private theorem computable_eq_lem_818 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computable_eq_lem_1218 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computable_eq_lem_1184 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  computable_eq_lem_380.to_comp.comp hf hg

private theorem computable_eq_lem_188 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => max (f a) (g a) :=
  Primrec.nat_max.to_comp.comp hf hg

private theorem computable_eq_lem_252 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a - g a :=
  Primrec.nat_sub.to_comp.comp hf hg

private theorem computable_eq_lem_1250 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a / g a :=
  Primrec.nat_div.to_comp.comp hf hg

private theorem core_arithmetic_eq_of_computable_lem_94 {f : α → ℕ} (hf : Computable f) (a b : ℕ) :
    Computable fun x => a * f x + b :=
  computable_eq_lem_818 (computable_eq_lem_1218 (Computable.const a) hf) (Computable.const b)

private theorem computable_eq_lem_970 {f : α → ℕ} (hf : Computable f) :
    Computable fun x => 2 ^ (f x * (f x - 1) / 2) :=
  computable_eq_lem_1184 (Computable.const 2)
    (computable_eq_lem_1250 (computable_eq_lem_1218 hf (computable_eq_lem_252 hf (Computable.const 1)))
      (Computable.const 2))

private theorem computable_prop_lem_64 {K : ℕ → ℕ} (hK : Computable K) :
    Computable (abelianHeightsDef_248 K) :=
  show Computable fun m : ℕ => 3888 * max (K (3 * m + 7)) 1 ^ 2 from
    computable_eq_lem_1218 (Computable.const 3888)
      (computable_eq_lem_1184 (computable_eq_lem_188 (hK.comp (core_arithmetic_eq_of_computable_lem_94 Computable.id 3 7))
        (Computable.const 1)) (Computable.const 2))

private theorem computable_eq_lem_596 (d s : ℕ) : Computable (matrixLinearDef_502 d s) :=
  show Computable fun k : ℕ => 2 ^ (k * (k - 1) / 2) * (d * s) ^ k from
    computable_eq_lem_1218 (computable_eq_lem_970 Computable.id)
      (computable_eq_lem_1184 (Computable.const _) Computable.id)

private theorem core_arithmetic_eq_of_computable_lem_74 {C : ℕ → ℕ → ℕ} {P R : ℕ → ℕ}
    (hC : Computable₂ C) (hP : Computable P) (hR : Computable R) (t : ℕ) :
    Computable fun p : ℕ × ℕ × ℕ => matrixLinearDef_1322 C P R t p.1 p.2.1 p.2.2 := by
  have hm : Computable fun p : ℕ × ℕ × ℕ => 2 * p.2.2 + 1 :=
    core_arithmetic_eq_of_computable_lem_94 (Computable.snd.comp Computable.snd) 2 1
  exact computable_eq_lem_1218 (computable_eq_lem_1218 (computable_eq_lem_1218 (hC.comp Computable.fst hm)
    (Computable.const _)) (hP.comp hm)) (hR.comp (Computable.fst.comp Computable.snd))

private theorem computable_prop_lem_66 (m l : ℕ) {C : ℕ → ℕ → ℕ} {P : ℕ → ℕ}
    (hC : Computable₂ C) (hP : Computable P) : Computable (matrixLinearDef_130 m l C P) := by
  have hm : Computable fun n : ℕ => 4 * n + 3 := core_arithmetic_eq_of_computable_lem_94 Computable.id 4 3
  exact computable_eq_lem_1218 (computable_eq_lem_1218 (computable_eq_lem_1218 (Computable.const _)
    (computable_eq_lem_1184 (computable_eq_lem_818 Computable.id (Computable.const 1)) (Computable.const 2)))
    (hC.comp (Computable.const 0) hm)) (hP.comp hm)

private theorem computable_prop_lem_70 {S : ℕ → ℕ → ℕ → ℕ}
    (hS : Computable fun p : ℕ × ℕ × ℕ => S p.1 p.2.1 p.2.2) (d : ℕ) :
    Computable₂ (matrixLinearDef_690 S d) := by
  have hS' : Computable fun p : ℕ × ℕ => S p.1 0 p.2 :=
    hS.comp (Computable.pair Computable.fst (Computable.pair (Computable.const 0) Computable.snd))
  exact computable_eq_lem_1218 (computable_eq_lem_1218 (computable_eq_lem_970 Computable.fst) hS')
    (computable_eq_lem_1184 (Computable.const _) (computable_eq_lem_252 Computable.fst (Computable.const 1)))

private theorem computable_prop_lem_92 (d : ℕ) :
    Computable (matrixLinearDef_158 d) :=
  computable_eq_lem_1218 (computable_eq_lem_970 Computable.id)
    (computable_eq_lem_1184 (Computable.const _) (computable_eq_lem_252 Computable.id (Computable.const 1)))

private theorem core_arithmetic_eq_of_computable_lem_56 (m l : ℕ) {C : ℕ → ℕ → ℕ} {P R : ℕ → ℕ}
    (hC : Computable₂ C) (hP : Computable P) (hR : Computable R) (t : ℕ) :
    Computable fun p : ℕ × ℕ × ℕ => matrixLinearDef_1436 m l C P R t p.1 p.2.1 p.2.2 :=
  computable_eq_lem_818 (computable_eq_lem_818 (Computable.const 1) (core_arithmetic_eq_of_computable_lem_74 hC hP hR t))
    ((computable_prop_lem_66 m l hC hP).comp (Computable.snd.comp Computable.snd))

private theorem computable_prop_lem_76 {D : ℕ → ℕ} (hD : Computable D) :
    Computable (matrixLinearDef_1250 D) :=
  computable_eq_lem_1218 hD (Computable.const _)

private theorem core_arithmetic_eq_of_computable_lem_118 {S : ℕ → ℕ → ℕ → ℕ}
    (hS : Computable fun p : ℕ × ℕ × ℕ => S p.1 p.2.1 p.2.2) :
    Computable fun p : ℕ × ℕ × ℕ => matrixLinearDef_1574 S p.1 p.2.1 p.2.2 :=
  computable_eq_lem_1218 hS (Computable.const _)

theorem computable_eq_lem_1344 : IsComputableEqPred104 := by
  intro K hK
  have hC : Computable₂ abelianHeightsDef_764 := core_arithmetic_eq_lem_17808.2.1
  have hP := computable_prop_lem_64 hK
  have hR : Computable (matrixLinearDef_356 K) := computable_eq_lem_596 _ _
  have hS : Computable fun p : ℕ × ℕ × ℕ => matrixLinearDef_208 K p.1 p.2.1 p.2.2 :=
    core_arithmetic_eq_of_computable_lem_74 hC hP hR _
  exact ⟨hS, computable_prop_lem_66 _ _ hC hP, computable_prop_lem_70 hS _, hR,
    computable_prop_lem_92 _, core_arithmetic_eq_of_computable_lem_56 _ _ hC hP hR _,
    computable_prop_lem_76 (core_arithmetic_eq_lem_1872.2.2.2 K hK),
    core_arithmetic_eq_of_computable_lem_118 hS⟩

end Corollaries
