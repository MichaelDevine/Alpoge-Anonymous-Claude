import Proofs.Derivation.DerivationMvpolyMatrixEq50

noncomputable section

namespace aux_sym_5167.AuxNs5782.AuxNs2384

open MvPolynomial V.aux_sym_956 V.aux_sym_7037

theorem computable_sum_lem_3 {α β : Type} [Primcodable α] [Primcodable β] {f : α → List β} {g : α → β → ℕ}
    (hf : Primrec f) (hg : Primrec₂ g) : Primrec fun a => ((f a).map (g a)).sum := by
  have hh : Primrec₂ fun (a : α) (p : β × ℕ) => g a p.1 + p.2 :=
    Primrec.nat_add.comp (hg.comp Primrec.fst (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  have h := Primrec.list_foldr hf (Primrec.const 0) hh
  refine h.of_eq fun a => ?_
  induction f a with
  | nil => rfl
  | cons b l ih => simp [ih]

theorem computable_lem_469 : Primrec size :=
  computable_sum_lem_3 Primrec.id
    (Primrec.succ.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)))

def aux_decl_644 (a : List ℕ × AuxNs5881) : ℕ :=
  a.2.2.1.length + a.2.2.2.2.1 + a.1.length + 1 + size a.2.1 + (a.2.2.2.1.map size).sum +
    (a.2.2.2.2.2.1.map fun u => size u.1 + size u.2).sum + a.1.length * a.2.2.2.2.1

theorem computable_lem_123 : Primrec aux_decl_644 := by
  have c1 : Primrec fun a : List ℕ × AuxNs5881 => a.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have c2 : Primrec fun a : List ℕ × AuxNs5881 => a.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have aux_sym_5078 : Primrec fun a : List ℕ × AuxNs5881 => a.2.2.2.1 := Primrec.fst.comp c2
  have cm : Primrec fun a : List ℕ × AuxNs5881 => a.2.2.2.2.1 := Primrec.fst.comp (Primrec.snd.comp c2)
  have cf : Primrec fun a : List ℕ × AuxNs5881 => a.2.2.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp c2))
  have aux_sym_10075 : Primrec fun a : List ℕ × AuxNs5881 => a.1.length := Primrec.list_length.comp Primrec.fst
  have hQ : Primrec fun a : List ℕ × AuxNs5881 => (a.2.2.2.1.map size).sum :=
    computable_sum_lem_3 aux_sym_5078 (computable_lem_469.comp Primrec.snd)
  have hF : Primrec fun a : List ℕ × AuxNs5881 => (a.2.2.2.2.2.1.map fun u => size u.1 + size u.2).sum :=
    computable_sum_lem_3 cf (Primrec.nat_add.comp (computable_lem_469.comp (Primrec.fst.comp Primrec.snd))
      (computable_lem_469.comp (Primrec.snd.comp Primrec.snd)))
  have hD : Primrec fun a : List ℕ × AuxNs5881 => size a.2.1 := computable_lem_469.comp (Primrec.fst.comp Primrec.snd)
  unfold aux_decl_644
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.list_length.comp c1) cm) aux_sym_10075)
      (Primrec.const 1)) hD) hQ) hF) (Primrec.nat_mul.comp aux_sym_10075 cm)

theorem sum_le_of_list_lem_16 {α : Type} (l : List α) (d : α) (f : α → ℕ) (hd : f d = 0) (j : ℕ) :
    f (l.getD j d) ≤ (l.map f).sum := by
  by_cases h : j < l.length
  · rw [List.getD_eq_getElem _ _ h]
    exact List.le_sum_of_mem (List.mem_map.2 ⟨_, List.getElem_mem h, rfl⟩)
  · rw [List.getD_eq_default _ _ (not_lt.1 h), hd]
    exact Nat.zero_le _

section Bounds

variable (hB : AuxNs3435) {σ : Type}
include hB

theorem aux_sym_6714 {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : aux_sym_388 g P) : aux_sym_388 g' P :=
  (hB σ σ g g' P 0).1 h hP

theorem aux_sym_413 (g : ℕ) : aux_sym_388 g (1 : MvPolynomial σ ℤ) := by
  have := (hB σ σ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  simpa using this

theorem aux_lem_8754 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) (hQ : aux_sym_388 g' Q) :
    aux_sym_388 (g + g') (P * Q) :=
  (hB σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem mvpoly_prod_mem_of_finset_lem {ι : Type} (s : Finset ι) (v : ι → σ) (m : ℕ) :
    aux_sym_388 (s.card * m) (∏ i ∈ s, (X (v i) : MvPolynomial σ ℤ) ^ m) := by
  have hX : ∀ i, aux_sym_388 m ((X (v i) : MvPolynomial σ ℤ) ^ m) := fun i => by
    simpa using (hB σ σ 1 1 (X (v i)) 0).2.2.2.2.2.2.2.1 ((hB σ σ 1 1 0 0).2.2.1 (v i)) m
  exact ((hB σ ι m m 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s _ fun i _ => hX i).2

end Bounds

end aux_sym_5167.AuxNs5782.AuxNs2384
