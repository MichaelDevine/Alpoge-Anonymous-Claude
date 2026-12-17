module
public import Proofs.MvPolynomial.MvpolyLogComputableLe2
public import Proofs.Computability.LogComputableLe2

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191

theorem computable_lem_307 {α : Type} [Primcodable α] {n d t : α → ℕ} (hn : Computable n)
    (hd : Computable d) (ht : Computable t) : Computable fun a => auxDef_1964 (n a) (d a) (t a) := by
  have hr : Computable fun a => auxDef_4531 (n a) (d a) (t a) :=
    aux_sym_828 (aux_sym_828 (aux_sym_828 (aux_sym_435 2) hn) (aux_sym_10502 hd (aux_sym_435 1))) (aux_sym_10502 ht (aux_sym_435 1))
  have hν : Computable fun a => auxDef_11119 (d a) (t a) :=
    aux_sym_828 (aux_sym_10502 (aux_sym_828 (aux_sym_435 3) hd) (aux_sym_435 4)) (aux_sym_10502 ht (aux_sym_435 1))
  have aux_sym_4352 : Computable fun a => auxDef_4531 (n a) (d a) (t a) ^ 2 := aux_lem_67 hr (aux_sym_435 2)
  exact aux_sym_10502 (aux_sym_10502 (aux_sym_828 (aux_sym_10502 aux_sym_4352 (aux_sym_435 1))
      (aux_sym_10502 (aux_sym_10502 (computable_lem_337 hn hd ht)
        (aux_lem_67 (aux_sym_10502 (aux_sym_10502 hd (aux_sym_828 (aux_sym_435 2) hν)) (aux_sym_435 2)) (aux_sym_435 8))) (aux_sym_435 1)))
    (aux_sym_828 (aux_sym_435 2) aux_sym_4352)) (aux_sym_435 7)

theorem computable_lem_362 {α : Type} [Primcodable α] {B : ℕ → ℕ} (aux_sym_519 : Computable B)
    {n d t : α → ℕ} (hn : Computable n) (hd : Computable d) (ht : Computable t) :
    Computable fun a => auxDef_8970 B (n a) (d a) (t a) := by
  have hk := computable_lem_307 hn hd ht
  have hB : Computable fun a => B (auxDef_1964 (n a) (d a) (t a)) := aux_sym_519.comp hk
  have hL : Computable fun a =>
      auxDef_4321 (B (auxDef_1964 (n a) (d a) (t a))) (B (auxDef_1964 (n a) (d a) (t a)))
        (auxDef_1964 (n a) (d a) (t a)) :=
    aux_sym_828 (aux_sym_10502 (aux_sym_10502 hB hB) (aux_sym_435 1)) (aux_lem_67 (aux_sym_10502 hk (aux_sym_435 1)) (aux_sym_435 2))
  exact aux_sym_828 (aux_sym_10502 hL (aux_sym_435 1)) (aux_lem_67 (aux_sym_10502 hd (aux_sym_435 2)) (aux_sym_435 2))

theorem aux_lem_28846 : computableDef_178 := by
  intro B aux_sym_519
  have h1 : Computable fun a : ℕ × ℕ × ℕ => a.1 := Computable.fst
  have h2 : Computable fun a : ℕ × ℕ × ℕ => a.2.1 := Computable.fst.comp Computable.snd
  have h3 : Computable fun a : ℕ × ℕ × ℕ => a.2.2 := Computable.snd.comp Computable.snd
  refine ⟨computable_lem_362 aux_sym_519 h1 h2 h3, ?_⟩
  have hd : Computable fun a : ℕ × ℕ => a.1 := Computable.fst
  have ht : Computable fun a : ℕ × ℕ => a.2 := Computable.snd
  have aux_sym_5488 : Computable fun a : ℕ × ℕ => a.1 + 2 := aux_sym_10502 hd (aux_sym_435 2)
  have hN : Computable fun a : ℕ × ℕ => logDef_85 (a.1 + 2) a.2 :=
    aux_sym_10502 (aux_sym_828 (aux_sym_828 (aux_sym_435 12) (aux_sym_10502 (log_computable_lem_3.to_comp.comp aux_sym_5488) (aux_sym_435 1)))
      (aux_lem_67 (aux_sym_10502 ht (aux_sym_435 1)) (aux_sym_435 2))) (aux_sym_435 2)
  have hT : Computable fun a : ℕ × ℕ => auxDef_2416 a.2 := aux_sym_10502 (aux_sym_828 (aux_sym_435 12) ht) (aux_sym_435 11)
  exact aux_sym_10502 (aux_sym_828 (aux_sym_10502 hd (aux_sym_435 6)) (aux_sym_10502 (computable_lem_362 aux_sym_519 hN aux_sym_5488 hT)
      (aux_sym_828 (aux_sym_828 (aux_sym_435 8) (aux_sym_10502 hd (aux_sym_435 4))) (aux_sym_10502 ht (aux_sym_435 1)))))
    (aux_sym_828 (aux_sym_828 (aux_sym_435 6) (aux_sym_10502 ht (aux_sym_435 1))) hN)

end aux_sym_5167.AuxNs191
