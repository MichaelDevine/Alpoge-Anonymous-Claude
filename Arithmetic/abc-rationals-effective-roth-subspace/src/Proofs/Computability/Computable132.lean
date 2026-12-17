import Proofs.MvPolynomial.Mvpoly42
import Proofs.Computability.Computable131
import Proofs.Computability.Computable133
import Proofs.Computability.Computable140
import Proofs.Computability.ExpComputableProd2

namespace aux_sym_4781.AuxNs6255

open aux_sym_5167 aux_sym_5167.D aux_sym_5167.E

section
variable {α : Type} [Primcodable α]

private theorem computable_lem_142 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun x => f x - g x :=
  Primrec.nat_sub.to_comp.comp hf hg

private theorem computable_lem_539 {a N : α → ℕ} (ha : Computable a)
    (hN : Computable N) : Computable fun x => auxDef_9966 (a x) (N x) :=
  aux_sym_10502 (aux_sym_828 (aux_sym_828 (aux_sym_828 (aux_sym_435 8) ha) (aux_lem_67 hN (aux_sym_435 2))) (aux_sym_10502 (aux_sym_828 ha hN) (aux_sym_435 2)))
    (aux_sym_828 (aux_sym_828 (aux_sym_435 2) ha) (computable_lem_142 hN (aux_sym_435 1)))

theorem computable_lem_188 {a N d : α → ℕ} (ha : Computable a) (hN : Computable N)
    (hd : Computable d) :
    Computable fun x => auxDef_3609 (a x) (N x) (d x) :=
  aux_sym_828 (aux_sym_828 (aux_sym_435 2) (aux_sym_10502 hd (aux_sym_435 1))) (aux_sym_10502 (aux_sym_10502 (computable_lem_539 ha hN)
    (aux_sym_828 (aux_sym_828 (aux_sym_435 100) (aux_lem_67 ha (aux_sym_435 2))) (aux_lem_67 hN (aux_sym_435 4)))) (aux_sym_435 5))

theorem computable_lem_825 {B aux_sym_10515 : ℕ → ℕ} {aux_sym_10316 : ℕ → ℕ → ℕ → ℕ}
    (hB : Computable B) (hO : Computable aux_sym_10515)
    (h_step_36264 : Computable (fun q : ℕ × ℕ × ℕ => aux_sym_10316 q.1 q.2.1 q.2.2))
    {a N d : α → ℕ} (ha : Computable a) (hN : Computable N) (hd : Computable d) :
    Computable fun x => auxDef_8372 B aux_sym_10515 aux_sym_10316 (a x) (N x) (d x) := by
  have hs : Computable fun x => aux_sym_10515 (auxDef_3609 (a x) (N x) (d x)) :=
    hO.comp (computable_lem_188 ha hN hd)
  have hb := hB.comp hs
  exact aux_sym_828 (h_step_36264.comp (ha.pair (hN.pair hd)))
    (aux_sym_10502 (aux_sym_10502 hb (aux_sym_828 (aux_sym_10502 hb (aux_sym_435 1)) hs)) (aux_sym_435 1))

private theorem computable_lem_358 {a N d : α → ℕ} (ha : Computable a)
    (hN : Computable N) :
    Computable fun x => auxDef_8448 (a x) (N x) (d x) :=
  aux_sym_828 (aux_sym_828 (aux_sym_435 2) (aux_lem_67 (aux_sym_10502 hN (aux_sym_435 1)) (aux_sym_435 2))) (aux_sym_10502 (aux_sym_10502 (aux_sym_828 ha hN) hN) (aux_sym_435 1))

private theorem computable_lem_629 {a N d : α → ℕ} (ha : Computable a) (hN : Computable N)
    (hd : Computable d) :
    Computable fun x => auxDef_13512 (a x) (N x) (d x) :=
  aux_sym_10502 hd (aux_sym_828 hN (aux_sym_828 ha (computable_lem_142 hN (aux_sym_435 1))))

private theorem computable_lem_687 {a N d : α → ℕ} (ha : Computable a) (hN : Computable N)
    (hd : Computable d) :
    Computable fun x => auxDef_9252 (a x) (N x) (d x) :=
  aux_sym_828 (aux_sym_10502 (aux_sym_828 ha hN) (aux_sym_435 2)) (aux_sym_10502 (aux_sym_10502 (computable_lem_629 ha hN hd) hd) (aux_sym_435 2))

private theorem computable_lem_805 {a N : α → ℕ} (ha : Computable a)
    (hN : Computable N) :
    Computable fun x => auxDef_10432 (a x) (N x) :=
  aux_sym_10502 (aux_sym_828 hN (computable_lem_142 (aux_sym_828 ha hN) (aux_sym_435 1)))
    (aux_sym_828 hN (aux_sym_828 ha (computable_lem_142 hN (aux_sym_435 1))))

private theorem computable_lem_435 {a N d : α → ℕ} (ha : Computable a) (hN : Computable N)
    (hd : Computable d) :
    Computable fun x => auxDef_6623 (a x) (N x) (d x) := by
  have hS : Computable fun x => auxDef_5863 (a x) (N x) :=
    aux_sym_828 (aux_sym_828 (aux_sym_435 64) (aux_lem_67 (aux_sym_10502 hN (aux_sym_435 1)) (aux_sym_435 6)))
      (aux_lem_67 (aux_sym_10502 (aux_sym_828 ha hN) (aux_sym_435 1)) (aux_sym_435 4))
  have hcols (k : ℕ) : Computable fun x => (k * N x + 1) * (k * a x * N x + 1) :=
    aux_sym_828 (aux_sym_10502 (aux_sym_828 (aux_sym_435 k) hN) (aux_sym_435 1)) (aux_sym_10502 (aux_sym_828 (aux_sym_828 (aux_sym_435 k) ha) hN) (aux_sym_435 1))
  have hN1 : Computable fun x => (N x - 1 + 1) * (a x * N x + 1) :=
    aux_sym_828 (aux_sym_10502 (computable_lem_142 hN (aux_sym_435 1)) (aux_sym_435 1)) (aux_sym_10502 (aux_sym_828 ha hN) (aux_sym_435 1))
  have hR : Computable fun x => auxDef_1025 (a x) (N x) := aux_sym_10502 hN1 (hcols 2)
  have hY : Computable fun x => auxDef_12864 (a x) (N x) := aux_sym_10502 hN1 hN1
  exact aux_sym_10502 (aux_sym_828 (aux_sym_828 hd (aux_sym_10502 (hcols 3) hR)) (aux_sym_10502 (aux_sym_10502 (aux_sym_10502 hS (hcols 3)) hR) (aux_sym_435 3)))
    (aux_sym_828 (aux_sym_828 hd (aux_sym_10502 (hcols 2) hY)) (aux_sym_10502 (aux_sym_10502 (aux_sym_10502 hS (hcols 2)) hY) (aux_sym_435 3)))

end

private theorem computable_lem_222 : Computable (fun q : ℕ × ℕ × ℕ => q.1) ∧
    Computable (fun q : ℕ × ℕ × ℕ => q.2.1) ∧
    Computable (fun q : ℕ × ℕ × ℕ => q.2.2) :=
  ⟨.fst, .comp .fst .snd, .comp .snd .snd⟩

theorem computable_lem_131 : Computable auxDef_9532 :=
  computable_lem_538.to_comp

theorem computable_lem_601 (aux_sym_8218 : ℕ → ℕ → ℕ → ℕ)
    (h_step_9736 : Computable fun q : ℕ × ℕ × ℕ => aux_sym_8218 q.1 q.2.1 q.2.2) :
    Computable fun q : ℕ × ℕ × ℕ => auxDef_8212 aux_sym_8218 q.1 q.2.1 q.2.2 := by
  obtain ⟨ha, hN, hd⟩ := computable_lem_222
  have hr := computable_lem_358 (d := fun q : ℕ × ℕ × ℕ => q.2.2) ha hN
  have hm : Computable fun q : ℕ × ℕ × ℕ => auxDef_14258 auxDef_8448 q.1 q.2.1 q.2.2 :=
    aux_sym_10502 (aux_sym_10502 (aux_sym_10502 (aux_sym_828 hr (aux_sym_10502 (aux_sym_10502 (aux_sym_435 1) hN) (computable_lem_687 ha hN hd))) (aux_sym_435 1))
      (computable_lem_629 ha hN hd)) (computable_lem_687 ha hN hd)
  have hs := computable_lem_805 ha hN
  have hg : Computable fun q : ℕ × ℕ × ℕ => auxDef_10309 auxDef_8448 q.1 q.2.1 q.2.2 :=
    aux_sym_828 (aux_sym_828 hd (aux_sym_10502 (aux_sym_828 (aux_sym_435 2) hs) (aux_sym_435 2)))
      (aux_sym_10502 (aux_sym_10502 (aux_sym_828 hr (aux_sym_10502 (aux_sym_10502 (aux_sym_10502 (aux_sym_828 ha hN) hN) ha) (aux_sym_435 6))) (aux_sym_828 (aux_sym_435 2) hs))
        (aux_sym_435 3))
  have hp : Computable fun q : ℕ × ℕ × ℕ => auxDef_10293 auxDef_8448 q.1 q.2.1 q.2.2 :=
    aux_sym_828 hd (aux_sym_10502 (aux_sym_10502 (aux_sym_435 1) (aux_sym_828 (aux_sym_435 4) (aux_sym_828 hN (aux_sym_828 ha (computable_lem_142 hN (aux_sym_435 1))))))
      (aux_sym_828 (aux_sym_435 2) (aux_sym_828 hr (aux_sym_10502 hN (aux_sym_435 1)))))
  exact aux_sym_828 (aux_sym_828 (aux_sym_10502 (aux_sym_10502 hm (aux_sym_828 h_step_9736 (aux_sym_10502 hm (aux_sym_435 1)))) (aux_sym_435 1))
      (aux_sym_10502 (aux_sym_10502 (aux_sym_10502 hg (computable_lem_435 ha hN hd)) hp) (aux_sym_435 1)))
    (aux_sym_10502 (aux_sym_828 (aux_sym_435 4) (computable_lem_539 ha hN)) (aux_sym_435 4))

theorem aux_lem_8382 : computableDef_102 := by
  obtain ⟨ha, hN, hd⟩ := computable_lem_222
  have h_step_9736 : Computable fun q : ℕ × ℕ × ℕ => auxDef_4872 q.1 q.2.1 q.2.2 :=
    aux_sym_828 (aux_sym_435 100) (aux_lem_67 (aux_sym_10502 (aux_sym_10502 (aux_sym_828 ha hN) hd) (aux_sym_435 2)) (aux_sym_435 3))
  exact ⟨auxDef_2584, computable_lem_825 computable_lem_131
    (AuxNs377.aux_lem_6262 AuxNs377.aux_lem_13508 AuxNs377.aux_lem_6421) (computable_lem_601 _ h_step_9736) ha hN hd,
    aux_lem_5653⟩

end aux_sym_4781.AuxNs6255
