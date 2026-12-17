import Proofs.General.AuxLemmas1301
import Proofs.Computability.Computable131
section

noncomputable section
namespace aux_sym_4781.AuxNs4098
open aux_sym_5167 aux_sym_5167.AuxNs191.AuxNs380
section Calculus
variable {α : Type} [Primcodable α]

theorem computable_lem {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a - g a :=
  Primrec.nat_sub.to_comp.comp hf hg

theorem computable_lem_7 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a / g a :=
  Primrec.nat_div.to_comp.comp hf hg

theorem aux_eq_lem_9806 (n : ℕ) :
    n.factorial = Nat.rec (motive := fun _ => ℕ) 1 (fun y IH => (y + 1) * IH) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ih]

theorem computable_lem_847 {f : α → ℕ} (hf : Computable f) : Computable fun a => (f a).factorial :=
  (Computable.nat_rec (σ := ℕ) (h := fun _ p => (p.1 + 1) * p.2) hf (Computable.const 1)
    (aux_sym_828 (aux_sym_10502 (Computable.fst.comp Computable.snd) (aux_sym_435 1))
      (Computable.snd.comp Computable.snd)).to₂).of_eq fun a => (aux_eq_lem_9806 (f a)).symm

theorem finset_sum_lem_6 (F : ℕ → ℕ) (m : ℕ) :
    ∑ k ∈ Finset.range m, F k = Nat.rec (motive := fun _ => ℕ) 0 (fun y IH => IH + F y) m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]

theorem sum_lem_227 {m : α → ℕ} {F : α → ℕ → ℕ} (hm : Computable m) (hF : Computable₂ F) :
    Computable fun a => ∑ k ∈ Finset.range (m a), F a k :=
  (Computable.nat_rec (σ := ℕ) (h := fun a p => p.2 + F a p.1) hm (Computable.const 0)
    (aux_sym_10502 (Computable.snd.comp Computable.snd)
      (hF.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂).of_eq
    fun a => (finset_sum_lem_6 (F a) (m a)).symm

theorem computable_lem_465 {C : ℕ → ℕ → ℕ → ℕ} (hC : Computable fun p : ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2)
    {a b c : α → ℕ} (ha : Computable a) (hb : Computable b) (hc : Computable c) :
    Computable fun x => C (a x) (b x) (c x) :=
  hC.comp (ha.pair (hb.pair hc))

theorem computable_lem_101 {C : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hC : Computable fun p : ℕ × ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2.1 p.2.2.2)
    {a b c e : α → ℕ} (ha : Computable a) (hb : Computable b) (hc : Computable c)
    (he : Computable e) : Computable fun x => C (a x) (b x) (c x) (e x) :=
  hC.comp (ha.pair (hb.pair (hc.pair he)))

theorem computable_lem_633 {C : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hC : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    {a b c e f : α → ℕ} (ha : Computable a) (hb : Computable b) (hc : Computable c)
    (he : Computable e) (hf : Computable f) : Computable fun x => C (a x) (b x) (c x) (e x) (f x) :=
  hC.comp (ha.pair (hb.pair (hc.pair (he.pair hf))))

end Calculus

variable {aux_sym_10419 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ h_step_4249 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {h_step_39155 h_step_40388 : ℕ → ℕ}

theorem computable_lem_104 {α : Type} [Primcodable α]
    (h_step_10372 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => aux_sym_10419 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (h₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (h_step_55515 : Computable fun p : ℕ × ℕ × ℕ => h_step_4249 p.1 p.2.1 p.2.2)
    {n R d s u : α → ℕ} (hn : Computable n) (hR : Computable R) (hd : Computable d)
    (hs : Computable s) (hu : Computable u) :
    Computable fun a => aux_decl_586 aux_sym_10419 C₃ h_step_4249 (n a) (R a) (d a) (s a) (u a) := by
  have hsum : Computable fun a => ∑ k ∈ Finset.range (n a),
      aux_sym_10419 ((n a).choose k) (R a ^ n a) (d a) (2 * (n a + R a + 1) * (s a + 1) - 1) (u a) := by
    have hF : Computable fun p : α × ℕ =>
        aux_sym_10419 ((n p.1).factorial / (p.2.factorial * (n p.1 - p.2).factorial)) (R p.1 ^ n p.1) (d p.1)
          (2 * (n p.1 + R p.1 + 1) * (s p.1 + 1) - 1) (u p.1) :=
      computable_lem_633 h_step_10372
        (computable_lem_7 (computable_lem_847 (hn.comp Computable.fst))
          (aux_sym_828 (computable_lem_847 Computable.snd)
            (computable_lem_847 (computable_lem (hn.comp Computable.fst) Computable.snd))))
        (aux_lem_67 (hR.comp Computable.fst) (hn.comp Computable.fst)) (hd.comp Computable.fst)
        (computable_lem (aux_sym_828 (aux_sym_828 (aux_sym_435 2) (aux_sym_10502 (aux_sym_10502 (hn.comp Computable.fst) (hR.comp
            Computable.fst))
          (aux_sym_435 1))) (aux_sym_10502 (hs.comp Computable.fst) (aux_sym_435 1))) (aux_sym_435 1))
        (hu.comp Computable.fst)
    refine (sum_lem_227 (F := fun a k => aux_sym_10419 ((n a).factorial / (k.factorial * (n a - k).factorial))
      (R a ^ n a) (d a) (2 * (n a + R a + 1) * (s a + 1) - 1) (u a)) hn hF).of_eq fun a => ?_
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Nat.choose_eq_factorial_div_factorial (Nat.le_of_lt (Finset.mem_range.1 hk))]
  unfold aux_decl_586
  exact aux_sym_828 (aux_sym_828 (aux_sym_828 (aux_sym_828 (aux_sym_828 (aux_sym_10502 (aux_sym_10502 (computable_lem_465 h₃ hn hR hd) (computable_lem_465 h_step_55515 hn hR hd))
    (aux_sym_435 1)) (aux_lem_67 (aux_sym_10502 (aux_sym_10502 hn hR) (aux_sym_435 2)) (aux_sym_435 2))) (aux_sym_10502 hd (aux_sym_435 1)))
    (aux_sym_10502 (computable_lem_847 hn) (aux_sym_435 1))) (aux_sym_10502 hs (aux_sym_435 1))) (aux_sym_10502 (aux_sym_435 1) hsum)

theorem computable_lem_490 {α : Type} [Primcodable α]
    (h_step_10372 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => aux_sym_10419 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (h₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (h_step_55515 : Computable fun p : ℕ × ℕ × ℕ => h_step_4249 p.1 p.2.1 p.2.2)
    (h₇ : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (h_step_11322 : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (h_step_25280 : Computable h_step_39155)
    {n R d t : α → ℕ} (hn : Computable n) (hR : Computable R) (hd : Computable d)
    (ht : Computable t) :
    Computable fun a => auxDef_7946 aux_sym_10419 C₃ h_step_4249 C₇ Cₛ h_step_39155 (n a) (R a) (d a) (t a) := by
  unfold auxDef_7946 aux_decl_678
  have hG := computable_lem_104 h_step_10372 h₃ h_step_55515 hn hR hd
    (computable_lem (aux_sym_828 (aux_lem_67 hn (aux_sym_435 2)) (aux_sym_10502 ht (aux_sym_435 1))) (aux_sym_435 1))
    (computable_lem (aux_sym_828 (aux_sym_828 (aux_sym_828 (aux_sym_828 (aux_sym_435 2) (aux_lem_67 hR hn)) (aux_lem_67 hn (aux_sym_435 2)))
      (aux_sym_10502 (aux_sym_10502 hn hR) (aux_sym_435 1))) (aux_sym_10502 ht (aux_sym_435 1))) (aux_sym_435 1))
  exact aux_sym_10502
    (aux_sym_828 (aux_sym_828 (aux_sym_828 (aux_sym_828 (aux_sym_435 8) (aux_lem_67 hn (aux_sym_435 2))) (aux_sym_10502 ht (aux_sym_435 1)))
      (aux_sym_828 (aux_sym_828 (aux_sym_828 (aux_sym_828 (aux_sym_10502 (aux_sym_10502 (aux_sym_10502 (computable_lem_465 h₃ hn hR hd) (computable_lem_465 h₇ hn hR hd))
        (h_step_25280.comp hd)) (aux_sym_435 1)) (aux_sym_10502 (computable_lem_465 h_step_11322 hn hR hd) (aux_sym_435 1)))
        (aux_sym_10502 (aux_sym_10502 hn hR) (aux_sym_435 1))) (aux_sym_10502 hd (aux_sym_435 1))) (aux_sym_10502 (aux_lem_67 hR hn) (aux_sym_435 1))))
      (aux_sym_10502 hG (aux_sym_435 1)))
    (aux_sym_828 (aux_sym_828 (aux_lem_67 (aux_sym_435 4) hn) hn) (aux_sym_10502 (aux_sym_10502 (aux_sym_828 (aux_sym_435 2) (computable_lem_465 h_step_11322 hn hR hd)) hn)
        (aux_sym_435 1)))

theorem computable_lem_473 {α : Type} [Primcodable α]
    (h_step_10372 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => aux_sym_10419 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (h₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (h_step_55515 : Computable fun p : ℕ × ℕ × ℕ => h_step_4249 p.1 p.2.1 p.2.2)
    (h₇ : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (h_step_11322 : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (h_step_25280 : Computable h_step_39155)
    (h_step_48291 : Computable h_step_40388) {n R d t : α → ℕ} (hn : Computable n) (hR : Computable R)
    (hd : Computable d) (ht : Computable t) :
    Computable fun a => auxDef_1348 aux_sym_10419 C₃ h_step_4249 C₇ Cₛ h_step_39155 h_step_40388 (n a) (R a) (d a) (t a) := by
  unfold auxDef_1348 aux_sym_3147
  have hsum : Computable fun a => ∑ e ∈ Finset.range ((d a).factorial + 1),
      auxDef_7946 aux_sym_10419 C₃ h_step_4249 C₇ Cₛ h_step_39155 (n a) (R a * e) e (t a) := by
    have hF : Computable fun p : α × ℕ => auxDef_7946 aux_sym_10419 C₃ h_step_4249 C₇ Cₛ h_step_39155 (n p.1) (R p.1 * p.2) p.2 (t p.1) :=
      computable_lem_490 h_step_10372 h₃ h_step_55515 h₇ h_step_11322 h_step_25280 (hn.comp Computable.fst)
        (aux_sym_828 (hR.comp Computable.fst) Computable.snd) Computable.snd (ht.comp Computable.fst)
    exact sum_lem_227 (F := fun a e => auxDef_7946 aux_sym_10419 C₃ h_step_4249 C₇ Cₛ h_step_39155 (n a) (R a * e) e (t a))
      (aux_sym_10502 (computable_lem_847 hd) (aux_sym_435 1)) hF
  exact aux_sym_10502 (aux_sym_10502 (aux_sym_828 (aux_sym_828 (computable_lem_847 hd) (aux_sym_10502 (h_step_48291.comp hd) (aux_sym_435 1))) hsum)
    (computable_lem_847 hd)) (aux_sym_435 1)

theorem of_computable_lem_37
    (h_step_3533 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => aux_sym_10419 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (c₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (h_step_23942 : Computable fun p : ℕ × ℕ × ℕ => h_step_4249 p.1 p.2.1 p.2.2)
    (h_step_6337 : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (h_step_10889 : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (h_step_28491 : Computable h_step_39155)
    (hH : numberFieldPlaceMatrixDef_5 aux_sym_10419) (h_step_3341 : auxDef_2406) (h_step_46538 : auxDef_5200) (h₁ :
        numberFieldPlaceFinsetDef_2) (h₃ : numberFieldPlaceFinrankDef_75 C₃)
    (h₄ : numberFieldPlaceFinrankDef_39 h_step_4249) (hCB : matrixDef_249) (h_step_39252 : matrixDetProdDef_8) (h_step_36136 :
        matrixDetProdDef_6)
    (h_step_38099 : numberFieldLinIndepFinsetDef) (h₇ : numberFieldPlaceFinrankDef_18 C₇) (h_step_2868 : numberFieldSubmoduleDef_4) (hN :
        numberFieldSubmoduleDef_5) (hS : numberFieldFinrankLogDef_18 Cₛ)
    (hP : numberFieldPlaceFinrankDef_83 h_step_39155) : computableDef_46 :=
  ⟨fun p => auxDef_7946 aux_sym_10419 C₃ h_step_4249 C₇ Cₛ h_step_39155 p.1 p.2.1 p.2.2.1 p.2.2.2,
    computable_lem_490 h_step_3533 c₃ h_step_23942 h_step_6337 h_step_10889 h_step_28491 Computable.fst (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd)),
    aux_lem_17227 hH h_step_3341 h_step_46538 h₁ h₃ h₄ hCB h_step_39252 h_step_36136 h_step_38099 h₇ h_step_2868 hN hS hP⟩

theorem of_computable_lem_53
    (h_step_3533 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => aux_sym_10419 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (c₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (h_step_23942 : Computable fun p : ℕ × ℕ × ℕ => h_step_4249 p.1 p.2.1 p.2.2)
    (h_step_6337 : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (h_step_10889 : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (h_step_28491 : Computable h_step_39155)
    (h_step_11884 : Computable h_step_40388)
    (hH : numberFieldPlaceMatrixDef_5 aux_sym_10419) (h_step_3341 : auxDef_2406) (h_step_46538 : auxDef_5200) (h₁ :
        numberFieldPlaceFinsetDef_2) (h₃ : numberFieldPlaceFinrankDef_75 C₃)
    (h₄ : numberFieldPlaceFinrankDef_39 h_step_4249) (hCB : matrixDef_249) (h_step_39252 : matrixDetProdDef_8) (h_step_36136 :
        matrixDetProdDef_6)
    (h_step_38099 : numberFieldLinIndepFinsetDef) (h₇ : numberFieldPlaceFinrankDef_18 C₇) (h_step_2868 : numberFieldSubmoduleDef_4) (hN :
        numberFieldSubmoduleDef_5) (hS : numberFieldFinrankLogDef_18 Cₛ)
    (hP : numberFieldPlaceFinrankDef_83 h_step_39155) (hQ : auxDef_12148) (hG : galoisNumberFieldFinrankDef_21 h_step_40388) (hB :
        numberFieldRingHomDef_4)
    (hGH : numberFieldRingHomDef_18) (hT : numberFieldFinrankLogDef_7) : computableDef_155 :=
  ⟨fun p => auxDef_1348 aux_sym_10419 C₃ h_step_4249 C₇ Cₛ h_step_39155 h_step_40388 p.1 p.2.1 p.2.2.1 p.2.2.2,
    computable_lem_473 h_step_3533 c₃ h_step_23942 h_step_6337 h_step_10889 h_step_28491 h_step_11884 Computable.fst (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd)),
    aux_lem_32333 hH h_step_3341 h_step_46538 h₁ h₃ h₄ hCB h_step_39252 h_step_36136 h_step_38099 h₇ h_step_2868 hN hS hP hQ hG hB hGH hT⟩

end aux_sym_4781.AuxNs4098
