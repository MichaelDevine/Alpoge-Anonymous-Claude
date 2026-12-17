import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix40
noncomputable section
namespace aux_sym_5167.aux_sym_7037
namespace AuxNs1379
open MvPolynomial V.aux_sym_956 AuxNs5782 Encodable

theorem eq_of_complex_lem_674 (x z : ℕ → ℂ) (k : ℕ) : aux_sym_4646 x z (2 * k) = x k := by
  have h : 2 * k % 2 = 0 := by omega
  unfold aux_sym_4646; simp only [h, ite_true]; congr 1; omega

theorem eq_of_complex_lem_369 (x z : ℕ → ℂ) (k : ℕ) : aux_sym_4646 x z (2 * k + 1) = z k := by
  have h : ¬(2 * k + 1) % 2 = 0 := by omega
  unfold aux_sym_4646; simp only [h, ite_false]; congr 1; omega

theorem eq_of_complex_lem_990 (w : ℕ → ℂ) (j : ℕ) : aux_sym_4646 (fun i => w (2 * i)) (fun i => w (2 * i + 1)) j = w j := by
  by_cases h : j % 2 = 0
  · unfold aux_sym_4646; simp only [h, ite_true]; congr 1; omega
  · unfold aux_sym_4646; simp only [h, ite_false]; congr 1; omega

theorem of_complex_lem_615 {α : Type} [Primcodable α] {R S : α → (ℕ → ℂ) → Prop} (h : AuxNs344 R)
    (e : ∀ a x, S a x ↔ R a x) : AuxNs344 S := by
  obtain ⟨E, hE, h⟩ := h
  exact ⟨E, hE, fun a x => (e a x).trans (h a x)⟩

theorem list_lem_21 : AuxNs344 fun (E : List AuxNs44) x => auxDef_258 E x :=
  ⟨fun E => E, Computable.id, fun _ _ => Iff.rfl⟩

theorem computable_list_iff_lem_8 (C : auxDef_218) :
    ∃ N : List AuxNs44 → List AuxNs44, Computable N ∧ ∀ E x, ¬auxDef_258 E x ↔ auxDef_258 (N E) x := by
  obtain ⟨N, hN, h⟩ := C (List AuxNs44) (fun E x => auxDef_258 E x) list_lem_21
  exact ⟨N, hN, h⟩

theorem mvpoly_computable_iff_lem (T : AuxNs210) : ∃ Z : AuxNs44 → List AuxNs44, Computable Z ∧
    ∀ c x, aeval x (AuxNs44.val (X : ℕ → MvPolynomial ℕ ℤ) c) = 0 ↔ auxDef_258 (Z c) x := by
  obtain ⟨Z, aux_sym_5944, h⟩ := (T.fld_2339.zero (p := fun c : AuxNs44 => AuxNs44.val (X : ℕ → MvPolynomial ℕ ℤ) c)
    ⟨fun c => c, Computable.id, fun _ => rfl⟩).1
  exact ⟨Z, aux_sym_5944, h⟩

def complexListDef (L : List (List AuxNs44)) (x : ℕ → ℂ) : Prop :=
  ∀ k ∈ List.range L.length, auxDef_258 (L.getD k []) fun i => x (Nat.pair k i)

theorem computable_list_iff_lem_3 (T : AuxNs210) :
    ∃ A : List (List AuxNs44) → List AuxNs44, Computable A ∧ ∀ L x, complexListDef L x ↔ auxDef_258 (A L) x := by
  have h1 := T.fld_2339.comp (α := List (List AuxNs44) × ℕ) (β := List AuxNs44) (R := fun E x => auxDef_258 E x)
    (f := fun p => p.1.getD p.2 []) (v := fun q => Nat.pair q.1.2 q.2) list_lem_21
    ((Primrec.list_getD []).to_comp.comp Computable.fst Computable.snd)
    (Primrec₂.natPair.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd)
  obtain ⟨A, hA, h⟩ := T.fld_2339.all (l := fun L : List (List AuxNs44) => List.range L.length) h1
    (Primrec.list_range.comp Primrec.list_length).to_comp
  exact ⟨A, hA, fun L x => h L x⟩

abbrev listOptionDef_2 : Type := List AuxNs44 × List (Option (Bool × ℕ))

def listOptionDef_3 (s : List (Option (Bool × ℕ))) (i : ℕ) : ℕ :=
  (s.getD i none).elim 1 fun t => bif t.1 then 2 * t.2 + 3 else 2 * t.2

def complexListOptionDef (s : List (Option (Bool × ℕ))) (x z : ℕ → ℂ) (i : ℕ) : ℂ :=
  (s.getD i none).elim 0 fun t => bif t.1 then z t.2 else x t.2

def aux_sym_7431 (a : listOptionDef_2) (x : ℕ → ℂ) : Prop := ∃ z, auxDef_258 a.1 fun i => complexListOptionDef a.2 x z i

theorem computable_lem_319 : Primrec fun q : listOptionDef_2 × ℕ => listOptionDef_3 q.1.2 q.2 := by
  have hg : Primrec₂ fun (_ : listOptionDef_2 × ℕ) (t : Bool × ℕ) => bif t.1 then 2 * t.2 + 3 else 2 * t.2 :=
    Primrec.cond (Primrec.fst.comp Primrec.snd)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd))
        (Primrec.const 3))
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd))
  refine (Primrec.option_casesOn ((Primrec.list_getD none).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
    (Primrec.const 1) hg).of_eq fun q => ?_
  unfold listOptionDef_3
  cases q.1.2.getD q.2 none <;> rfl

theorem eq_of_complex_list_lem_4 (s : List (Option (Bool × ℕ))) (x z : ℕ → ℂ) (h0 : z 0 = 0) (i : ℕ) :
    aux_sym_4646 x z (listOptionDef_3 s i) = complexListOptionDef s x (fun k => z (k + 1)) i := by
  unfold listOptionDef_3 complexListOptionDef
  cases s.getD i none with
  | none => simpa using (eq_of_complex_lem_369 x z 0).trans h0
  | some t =>
    obtain ⟨c, k⟩ := t
    cases c
    · exact eq_of_complex_lem_674 x z k
    · simp only [Option.elim, Bool.cond_true]
      rw [show 2 * k + 3 = 2 * (k + 1) + 1 by omega]
      exact eq_of_complex_lem_369 x z (k + 1)

theorem iff_of_complex_lem_18 (a : listOptionDef_2) (x : ℕ → ℂ) :
    aux_sym_7431 a x ↔ ∃ z, (auxDef_258 a.1 fun i => aux_sym_4646 x z (listOptionDef_3 a.2 i)) ∧ z 0 = 0 := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨aux_decl_83 0 z, (congrArg (auxDef_258 a.1) (funext (eq_of_complex_list_lem_4 a.2 x (aux_decl_83 0 z) rfl))).mpr hz, rfl⟩
  · rintro ⟨z, hz, h0⟩
    exact ⟨fun k => z (k + 1), (congrArg (auxDef_258 a.1) (funext (eq_of_complex_list_lem_4 a.2 x z h0))).mp hz⟩

theorem computable_list_iff_lem_4 (T : AuxNs210) : ∃ U : listOptionDef_2 → List AuxNs44, Computable U ∧ ∀ a x, aux_sym_7431 a x ↔ auxDef_258 (U a) x := by
  have h1 : AuxNs344 fun (a : listOptionDef_2) (w : ℕ → ℂ) => auxDef_258 a.1 fun i => w (listOptionDef_3 a.2 i) :=
    T.fld_2339.comp (R := fun E x => auxDef_258 E x) (f := fun a : listOptionDef_2 => a.1)
      (v := fun q : listOptionDef_2 × ℕ => listOptionDef_3 q.1.2 q.2) list_lem_21 Computable.fst computable_lem_319.to_comp
  have h2 : AuxNs344 fun (a : listOptionDef_2) (w : ℕ → ℂ) => w 1 = 0 :=
    of_complex_lem_615 (T.fld_2339.zero (p := fun _ : listOptionDef_2 => (X 1 : MvPolynomial ℕ ℤ))
      (T.fld_1955.var (Computable.const 1))).1 fun a w => by simp
  have h3 := T.fld_2339.ex (R := fun (a : listOptionDef_2) (x z : ℕ → ℂ) => (auxDef_258 a.1 fun i => aux_sym_4646 x z (listOptionDef_3 a.2 i)) ∧ z 0 = 0)
    (of_complex_lem_615 (T.fld_2339.and h1 h2) fun a w => by simp [eq_of_complex_lem_990])
  obtain ⟨U, hU, h⟩ := of_complex_lem_615 h3 (S := aux_sym_7431) fun a x => iff_of_complex_lem_18 a x
  exact ⟨U, hU, h⟩

theorem aux_iff_lem_1611 (S : aux_decl_493) {E : List AuxNs44} {x x' : ℕ → ℂ} (h : ∀ i < encode E, x i = x' i) :
    auxDef_258 E x ↔ auxDef_258 E x' :=
  ⟨S.aux_sym_3679 E x x' h, S.aux_sym_3679 E x' x fun i hi => (h i hi).symm⟩

theorem list_eq_lem_24 {β : Type} {n : ℕ} (f : Fin n → β) (d : β) {k : ℕ} (hk : k < n) :
    (List.ofFn f).getD k d = f ⟨k, hk⟩ := by
  simp [List.getD_eq_getElem?_getD, hk]

theorem le_of_computable_lem_6 {α β : Type} [Encodable α] [Encodable β] (a : α) (b : β) :
    encode (a, b) ≤ (encode a + encode b + 1) ^ 2 := by
  rw [encode_prod_val]
  have h := Nat.pair_lt_max_add_one_sq (encode a) (encode b)
  have : max (encode a) (encode b) + 1 ≤ encode a + encode b + 1 := by
    have := max_le (Nat.le_add_right (encode a) (encode b)) (Nat.le_add_left (encode b) (encode a))
    omega
  exact h.le.trans (Nat.pow_le_pow_left this 2)

theorem aux_le_lem_172 (c : Bool) : encode c ≤ 1 := by
  cases c <;> simp [encode_true, encode_false]

theorem le_of_option_lem_9 (q : Option (Bool × ℕ)) (b : ℕ) (h : ∀ t ∈ q, t.2 ≤ b) : encode q ≤ (b + 2) ^ 2 + 1 := by
  cases q with
  | none => simp
  | some t =>
    rw [encode_some]
    have h1 := le_of_computable_lem_6 t.1 t.2
    have h2 := aux_le_lem_172 t.1
    have h3 : encode t.2 ≤ b := by rw [encode_nat]; exact h t (by simp)
    have h4 : (encode t.1 + encode t.2 + 1) ^ 2 ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have e : encode t = encode (t.1, t.2) := rfl
    omega

def aux_decl_269 {V : Type} (p : MvPolynomial V ℤ) : ℕ := ∑ m ∈ p.support, (p.coeff m).natAbs

theorem coeff_sum_eq_of_mvpoly_lem_75 {V : Type} (r : MvPolynomial V ℤ) {s : Finset (V →₀ ℕ)} (hs : r.support ⊆ s) :
    aux_decl_269 r = ∑ m ∈ s, (r.coeff m).natAbs :=
  Finset.sum_subset hs fun m _ hm => by simp [notMem_support_iff.1 hm]

theorem le_of_mvpoly_lem_88 {V : Type} (p q : MvPolynomial V ℤ) : aux_decl_269 (p + q) ≤ aux_decl_269 p + aux_decl_269 q := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_75 _ support_add, coeff_sum_eq_of_mvpoly_lem_75 p Finset.subset_union_left, coeff_sum_eq_of_mvpoly_lem_75 q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => Int.natAbs_add_le (p.coeff m) (q.coeff m)

theorem aux_lem_2979 {V : Type} (d : V →₀ ℕ) (k : ℤ) : aux_decl_269 (monomial d k) ≤ k.natAbs := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_75 _ support_monomial_subset, Finset.sum_singleton, coeff_monomial]
  simp

theorem le_of_mvpoly_lem_60 {V W : Type} (φ : V → W) (p : MvPolynomial V ℤ) : aux_decl_269 (rename φ p) ≤ aux_decl_269 p := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine (Finset.le_sum_of_subadditive aux_decl_269 (by simp [aux_decl_269]) le_of_mvpoly_lem_88 _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [rename_monomial]
  exact aux_lem_2979 _ _

theorem aux_le_lem_8643 {V : Type} (d : V →₀ ℕ) : d.support.card ≤ d.sum fun _ e => e := by
  rw [Finset.card_eq_sum_ones, Finsupp.sum]
  exact Finset.sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)

theorem card_le_of_mvpoly_lem_11 {V : Type} (p : MvPolynomial V ℤ) : p.support.card ≤ aux_decl_269 p := by
  rw [Finset.card_eq_sum_ones, aux_decl_269]
  exact Finset.sum_le_sum fun m hm => Int.natAbs_pos.2 (mem_support_iff.1 hm)

theorem mvpoly_card_le_lem_7 {V : Type} (p : MvPolynomial V ℤ) : p.vars.card ≤ aux_decl_269 p * p.totalDegree := by
  classical
  rw [vars_eq_support_biUnion_support]
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ d ∈ p.support, d.support.card ≤ ∑ _d ∈ p.support, p.totalDegree :=
        Finset.sum_le_sum fun d hd => (aux_le_lem_8643 d).trans (le_totalDegree hd)
    _ = p.support.card * p.totalDegree := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ aux_decl_269 p * p.totalDegree := Nat.mul_le_mul_right _ (card_le_of_mvpoly_lem_11 p)

end AuxNs1379
end aux_sym_5167.aux_sym_7037
