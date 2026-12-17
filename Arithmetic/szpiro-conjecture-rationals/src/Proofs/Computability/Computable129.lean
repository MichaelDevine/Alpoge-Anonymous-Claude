module
public import Proofs.Weierstrass.WeierstrassSubmoduleLinIndep2
public import Proofs.Computability.Computable126
public import Proofs.Computability.Computable125

@[expose] public section

namespace AuxNs3019

variable {α : Type} [Primcodable α]

private theorem computable_lem_229 : Primrec₂ fun a n : ℕ => a ^ n := by
  refine (Primrec.nat_rec (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂).of_eq ?_
  intro a n
  induction n with
  | zero => rfl
  | succ n ih => simp [pow_succ, ih]

private theorem computable_lem_529 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computable_lem_807 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computable_lem_787 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  computable_lem_229.to_comp.comp hf hg

private theorem computable_lem_95 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => max (f a) (g a) :=
  Primrec.nat_max.to_comp.comp hf hg

private theorem computable_lem_142 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a - g a :=
  Primrec.nat_sub.to_comp.comp hf hg

private theorem computable_lem_823 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a / g a :=
  Primrec.nat_div.to_comp.comp hf hg

private theorem computable_lem_692 {f : α → ℕ} (hf : Computable f) (a b : ℕ) :
    Computable fun x => a * f x + b :=
  computable_lem_529 (computable_lem_807 (Computable.const a) hf) (Computable.const b)

private theorem computable_lem_619 {f : α → ℕ} (hf : Computable f) :
    Computable fun x => 2 ^ (f x * (f x - 1) / 2) :=
  computable_lem_787 (Computable.const 2)
    (computable_lem_823 (computable_lem_807 hf (computable_lem_142 hf (Computable.const 1)))
      (Computable.const 2))

private theorem computable_lem_285 {K : ℕ → ℕ} (hK : Computable K) :
    Computable (auxDef_3665 K) :=
  show Computable fun m : ℕ => 3888 * max (K (3 * m + 7)) 1 ^ 2 from
    computable_lem_807 (Computable.const 3888)
      (computable_lem_787 (computable_lem_95 (hK.comp (computable_lem_692 Computable.id 3 7))
        (Computable.const 1)) (Computable.const 2))

private theorem computable_lem_375 (d s : ℕ) : Computable (auxDef_4434 d s) :=
  show Computable fun k : ℕ => 2 ^ (k * (k - 1) / 2) * (d * s) ^ k from
    computable_lem_807 (computable_lem_619 Computable.id)
      (computable_lem_787 (Computable.const _) Computable.id)

private theorem computable_lem_564 {C : ℕ → ℕ → ℕ} {P R : ℕ → ℕ}
    (hC : Computable₂ C) (hP : Computable P) (hR : Computable R) (t : ℕ) :
    Computable fun p : ℕ × ℕ × ℕ => aux_sym_8982 C P R t p.1 p.2.1 p.2.2 := by
  have hm : Computable fun p : ℕ × ℕ × ℕ => 2 * p.2.2 + 1 :=
    computable_lem_692 (Computable.snd.comp Computable.snd) 2 1
  exact computable_lem_807 (computable_lem_807 (computable_lem_807 (hC.comp Computable.fst hm)
    (Computable.const _)) (hP.comp hm)) (hR.comp (Computable.fst.comp Computable.snd))

private theorem computable_lem_287 (m l : ℕ) {C : ℕ → ℕ → ℕ} {P : ℕ → ℕ}
    (hC : Computable₂ C) (hP : Computable P) : Computable (aux_sym_917 m l C P) := by
  have hm : Computable fun n : ℕ => 4 * n + 3 := computable_lem_692 Computable.id 4 3
  exact computable_lem_807 (computable_lem_807 (computable_lem_807 (Computable.const _)
    (computable_lem_787 (computable_lem_529 Computable.id (Computable.const 1)) (Computable.const 2)))
    (hC.comp (Computable.const 0) hm)) (hP.comp hm)

private theorem computable_lem_299 {S : ℕ → ℕ → ℕ → ℕ}
    (hS : Computable fun p : ℕ × ℕ × ℕ => S p.1 p.2.1 p.2.2) (d : ℕ) :
    Computable₂ (auxDef_6267 S d) := by
  have hS' : Computable fun p : ℕ × ℕ => S p.1 0 p.2 :=
    hS.comp (Computable.pair Computable.fst (Computable.pair (Computable.const 0) Computable.snd))
  exact computable_lem_807 (computable_lem_807 (computable_lem_619 Computable.fst) hS')
    (computable_lem_787 (Computable.const _) (computable_lem_142 Computable.fst (Computable.const 1)))

private theorem computable_lem_413 (d : ℕ) :
    Computable (auxDef_1246 d) :=
  computable_lem_807 (computable_lem_619 Computable.id)
    (computable_lem_787 (Computable.const _) (computable_lem_142 Computable.id (Computable.const 1)))

private theorem computable_lem_447 (m l : ℕ) {C : ℕ → ℕ → ℕ} {P R : ℕ → ℕ}
    (hC : Computable₂ C) (hP : Computable P) (hR : Computable R) (t : ℕ) :
    Computable fun p : ℕ × ℕ × ℕ => auxDef_12493 m l C P R t p.1 p.2.1 p.2.2 :=
  computable_lem_529 (computable_lem_529 (Computable.const 1) (computable_lem_564 hC hP hR t))
    ((computable_lem_287 m l hC hP).comp (Computable.snd.comp Computable.snd))

private theorem computable_lem_328 {D : ℕ → ℕ} (hD : Computable D) :
    Computable (auxDef_10846 D) :=
  computable_lem_807 hD (Computable.const _)

private theorem computable_lem_835 {S : ℕ → ℕ → ℕ → ℕ}
    (hS : Computable fun p : ℕ × ℕ × ℕ => S p.1 p.2.1 p.2.2) :
    Computable fun p : ℕ × ℕ × ℕ => auxDef_13845 S p.1 p.2.1 p.2.2 :=
  computable_lem_807 hS (Computable.const _)

theorem aux_lem_33409 : computableDef_133 := by
  intro K hK
  have hC : Computable₂ auxDef_12780 := aux_lem_23115.2.1
  have hP := computable_lem_285 hK
  have hR : Computable (auxDef_3004 K) := computable_lem_375 _ _
  have hS : Computable fun p : ℕ × ℕ × ℕ => auxDef_1799 K p.1 p.2.1 p.2.2 :=
    computable_lem_564 hC hP hR _
  exact ⟨hS, computable_lem_287 _ _ hC hP, computable_lem_299 hS _, hR,
    computable_lem_413 _, computable_lem_447 _ _ hC hP hR _,
    computable_lem_328 (aux_lem_2586.2.2.2 K hK),
    computable_lem_835 hS⟩

end AuxNs3019
