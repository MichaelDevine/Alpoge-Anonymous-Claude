module
public import Proofs.MvPolynomial.MvpolyIdealPrime

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

namespace MvpolyComputableNs2

open MvPolynomial

def listDef_54 {β : Type} (L : List β) (k : ℕ) : List (List β) :=
  Nat.rec (motive := fun _ => List (List β)) [[]]
    (fun _ acc => L.flatMap fun a => acc.map (List.cons a)) k

theorem list_mem_lem_3 {β : Type} (L : List β) :
    ∀ l : List β, (∀ x ∈ l, x ∈ L) → l ∈ listDef_54 L l.length
  | [], _ => by simp [listDef_54]
  | a :: l, h => by
    change a :: l ∈ L.flatMap fun b => (listDef_54 L l.length).map (List.cons b)
    exact List.mem_flatMap.2 ⟨a, h a (by simp), List.mem_map.2
      ⟨l, list_mem_lem_3 L l (fun x hx => h x (by simp [hx])), rfl⟩⟩

theorem computable_list_lem_22 {β : Type} [Primcodable β] :
    Primrec₂ (listDef_54 : List β → ℕ → List (List β)) :=
  Primrec.nat_rec' (f := fun p : List β × ℕ => p.2) (g := fun _ => ([[]] : List (List β)))
    (h := fun p q => p.1.flatMap fun a => q.2.map (List.cons a)) Primrec.snd (Primrec.const _)
    (Primrec.list_flatMap (Primrec.fst.comp Primrec.fst)
      (Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂)

def auxDef_9396 (s : ℕ) : List ℤ := (List.range (2 * s + 1)).map (Denumerable.ofNat ℤ)

theorem computable_lem_701 : Primrec auxDef_9396 :=
  Primrec.list_map (Primrec.list_range.comp
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)))
    ((Primrec.ofNat ℤ).comp Primrec.snd).to₂

theorem computable_lt_lem {s : ℕ} {a : ℤ} (h : |a| ≤ s) : Encodable.encode a < 2 * s + 1 := by
  have he : ∀ b : ℤ, Encodable.encode b = Equiv.natSumNatEquivNat (Equiv.intEquivNatSumNat b) :=
    fun _ => rfl
  rw [he]
  rcases a with n | n
  · simp only [Equiv.intEquivNatSumNat, Equiv.coe_fn_mk, Equiv.natSumNatEquivNat_apply,
      Sum.elim_inl]
    have : (n : ℤ) ≤ s := by simpa using h
    omega
  · simp only [Equiv.intEquivNatSumNat, Equiv.coe_fn_mk, Equiv.natSumNatEquivNat_apply,
      Sum.elim_inr]
    have h2 : |Int.negSucc n| = (n : ℤ) + 1 := by
      rw [Int.negSucc_eq, abs_neg, abs_of_nonneg (by positivity)]
    have : (n : ℤ) + 1 ≤ s := h2 ▸ h
    omega

theorem aux_mem_lem_2794 {s : ℕ} {a : ℤ} (h : |a| ≤ s) : a ∈ auxDef_9396 s :=
  List.mem_map.2
    ⟨Encodable.encode a, List.mem_range.2 (computable_lt_lem h), Denumerable.ofNat_encode a⟩

def listDef_28 (n s : ℕ) : List (List ℕ) := listDef_54 (List.range (s + 1)) n

def listDef_11 (n s : ℕ) : List (List ℕ × ℤ) :=
  (listDef_28 n s).flatMap fun e => (auxDef_9396 s).map fun a => (e, a)

def listDef_7 (n s : ℕ) : List AuxNs2550 :=
  (List.range ((listDef_28 n s).length + 1)).flatMap (listDef_54 (listDef_11 n s))

def listDef_58 (s : ℕ) : List (ℕ × List AuxNs2550) :=
  (List.range (s + 1)).flatMap fun n =>
    ((List.range (s + 1)).flatMap (listDef_54 (listDef_7 n s))).map fun l => (n, l)

theorem computable_lem_574 : Primrec₂ listDef_28 :=
  computable_list_lem_22.comp (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd)) Primrec.fst

theorem computable_lem_193 : Primrec₂ listDef_11 :=
  Primrec.list_flatMap computable_lem_574
    (Primrec.list_map (computable_lem_701.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂

theorem computable_lem_400 : Primrec₂ listDef_7 :=
  Primrec.list_flatMap
    (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp computable_lem_574)))
    (computable_list_lem_22.comp (computable_lem_193.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.snd.comp Primrec.fst)) Primrec.snd).to₂

theorem computable_lem_677 : Primrec listDef_58 :=
  Primrec.list_flatMap (Primrec.list_range.comp Primrec.succ)
    (Primrec.list_map
      (Primrec.list_flatMap (Primrec.list_range.comp (Primrec.succ.comp Primrec.fst))
        (computable_list_lem_22.comp
          (computable_lem_400.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.fst))
          Primrec.snd).to₂)
      (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂

def mvpolyCoeffListDef {n : ℕ} (p : MvPolynomial (Fin n) ℤ) : AuxNs2550 :=
  p.support.toList.map fun d : Fin n →₀ ℕ => (List.ofFn (d : Fin n → ℕ), p.coeff d)

theorem eq_of_mvpoly_lem_157 {n : ℕ} (p : MvPolynomial (Fin n) ℤ) :
    (mvpolyCoeffListDef p).aux_sym_131 n = p := by
  have h_step_12338 : ∀ d : Fin n →₀ ℕ, C (p.coeff d) * ∏ i : Fin n, X i ^ (List.ofFn d).getD i 0 =
      monomial d (p.coeff d) := by
    intro d
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [List.getD_eq_getElem?_getD]
  unfold AuxNs2550.aux_sym_131 mvpolyCoeffListDef
  rw [List.map_map]
  simp only [Function.comp_def, h_step_12338]
  rw [Finset.sum_map_toList, support_sum_monomial_coeff]

theorem mem_of_mvpoly_coeff_lem_3 {n s : ℕ} (p : MvPolynomial (Fin n) ℤ)
    (h : ∀ d ∈ p.support, (∀ i, d i ≤ s) ∧ |p.coeff d| ≤ s) : mvpolyCoeffListDef p ∈ listDef_7 n s := by
  classical
  have aux_sym_4200 : ∀ d ∈ p.support, List.ofFn (d : Fin n → ℕ) ∈ listDef_28 n s := by
    intro d hd
    have := list_mem_lem_3 (List.range (s + 1)) (List.ofFn (d : Fin n → ℕ)) (by
      intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      exact List.mem_range.2 (Nat.lt_succ_of_le ((h d hd).1 i)))
    simpa [listDef_28] using this
  have hcard : p.support.card ≤ (listDef_28 n s).length := by
    calc p.support.card = (p.support.image fun d : Fin n →₀ ℕ => List.ofFn (d : Fin n → ℕ)).card :=
          (Finset.card_image_of_injective _ fun a b hab =>
            DFunLike.coe_injective (List.ofFn_injective hab)).symm
      _ ≤ (listDef_28 n s).toFinset.card :=
          Finset.card_le_card fun x hx => by
            obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hx
            exact List.mem_toFinset.2 (aux_sym_4200 d hd)
      _ ≤ _ := List.toFinset_card_le _
  refine List.mem_flatMap.2 ⟨(mvpolyCoeffListDef p).length, ?_, list_mem_lem_3 _ _ ?_⟩
  · simpa [mvpolyCoeffListDef, Nat.lt_succ_iff] using hcard
  · intro x hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
    have hd' := Finset.mem_toList.1 hd
    exact List.mem_flatMap.2 ⟨_, aux_sym_4200 d hd', List.mem_map.2 ⟨_, aux_mem_lem_2794 (h d hd').2, rfl⟩⟩

theorem mem_of_list_lem_65 {s n : ℕ} {l : List AuxNs2550} (hn : n ≤ s) (hl : l.length ≤ s)
    (h : ∀ c ∈ l, c ∈ listDef_7 n s) : (n, l) ∈ listDef_58 s :=
  List.mem_flatMap.2 ⟨n, List.mem_range.2 (Nat.lt_succ_of_le hn), List.mem_map.2
    ⟨l, List.mem_flatMap.2 ⟨l.length, List.mem_range.2 (Nat.lt_succ_of_le hl),
      list_mem_lem_3 _ l h⟩, rfl⟩⟩

end MvpolyComputableNs2

end aux_sym_5167.aux_sym_6953
