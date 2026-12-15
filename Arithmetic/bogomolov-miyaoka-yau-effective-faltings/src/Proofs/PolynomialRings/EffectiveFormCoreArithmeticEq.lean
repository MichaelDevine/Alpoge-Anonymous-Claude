import Proofs.ArtinGalois.EffectiveFormArtinGaloisExists
noncomputable section
namespace Arithmetic2.EffectiveForm
namespace PolynomialRingsNs446
open MvPolynomial V.SchemeSetting SearchHeights Encodable

theorem core_arithmetic_eq_lem_16074 (x z : ℕ → ℂ) (k : ℕ) : coreArithmeticDef_1216 x z (2 * k) = x k := by
  have h : 2 * k % 2 = 0 := by omega
  unfold coreArithmeticDef_1216; simp only [h, ite_true]; congr 1; omega

theorem core_arithmetic_eq_zero_lem_388 (x z : ℕ → ℂ) (k : ℕ) : coreArithmeticDef_1216 x z (2 * k + 1) = z k := by
  have h : ¬(2 * k + 1) % 2 = 0 := by omega
  unfold coreArithmeticDef_1216; simp only [h, ite_false]; congr 1; omega

theorem polynomial_rings_iff_lem_500 (w : ℕ → ℂ) (j : ℕ) : coreArithmeticDef_1216 (fun i => w (2 * i)) (fun i => w (2 * i + 1)) j = w j := by
  by_cases h : j % 2 = 0
  · unfold coreArithmeticDef_1216; simp only [h, ite_true]; congr 1; omega
  · unfold coreArithmeticDef_1216; simp only [h, ite_false]; congr 1; omega

theorem polynomial_rings_prop_lem_1352 {α : Type} [Primcodable α] {R S : α → (ℕ → ℂ) → Prop} (h : LinearRecurrenceNs10 R)
    (e : ∀ a x, S a x ↔ R a x) : LinearRecurrenceNs10 S := by
  obtain ⟨E, hE, h⟩ := h
  exact ⟨E, hE, fun a x => (e a x).trans (h a x)⟩

theorem computable_iff_lem_36 : LinearRecurrenceNs10 fun (E : List SearchProcedure) x => IsLinearRecurrenceExistsPred2 E x :=
  ⟨fun E => E, Computable.id, fun _ _ => Iff.rfl⟩

theorem computable_iff_lem_28 (C : MvpolyPolyFinrankStruct) :
    ∃ N : List SearchProcedure → List SearchProcedure, Computable N ∧ ∀ E x, ¬IsLinearRecurrenceExistsPred2 E x ↔ IsLinearRecurrenceExistsPred2 (N E) x := by
  obtain ⟨N, hN, h⟩ := C (List SearchProcedure) (fun E x => IsLinearRecurrenceExistsPred2 E x) computable_iff_lem_36
  exact ⟨N, hN, h⟩

theorem mvpoly_poly_computable_iff_lem (T : PolynomialRingsNs54) : ∃ Z : SearchProcedure → List SearchProcedure, Computable Z ∧
    ∀ c x, aeval x (SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) c) = 0 ↔ IsLinearRecurrenceExistsPred2 (Z c) x := by
  obtain ⟨Z, IsConvexMeasureExistsPred82, h⟩ := (T.val_fld_5320.zero (p := fun c : SearchProcedure => SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) c)
    ⟨fun c => c, Computable.id, fun _ => rfl⟩).1
  exact ⟨Z, IsConvexMeasureExistsPred82, h⟩

def IsComputableIffPred (L : List (List SearchProcedure)) (x : ℕ → ℂ) : Prop :=
  ∀ k ∈ List.range L.length, IsLinearRecurrenceExistsPred2 (L.getD k []) fun i => x (Nat.pair k i)

theorem computable_iff_lem_6 (T : PolynomialRingsNs54) :
    ∃ A : List (List SearchProcedure) → List SearchProcedure, Computable A ∧ ∀ L x, IsComputableIffPred L x ↔ IsLinearRecurrenceExistsPred2 (A L) x := by
  have h1 := T.val_fld_5320.comp (α := List (List SearchProcedure) × ℕ) (β := List SearchProcedure) (R := fun E x => IsLinearRecurrenceExistsPred2 E x)
    (f := fun p => p.1.getD p.2 []) (v := fun q => Nat.pair q.1.2 q.2) computable_iff_lem_36
    ((Primrec.list_getD []).to_comp.comp Computable.fst Computable.snd)
    (Primrec₂.natPair.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd)
  obtain ⟨A, hA, h⟩ := T.val_fld_5320.all (l := fun L : List (List SearchProcedure) => List.range L.length) h1
    (Primrec.list_range.comp Primrec.list_length).to_comp
  exact ⟨A, hA, fun L x => h L x⟩

abbrev PolynomialRingsStruct170 : Type := List SearchProcedure × List (Option (Bool × ℕ))

def polynomialRingsDef_904 (s : List (Option (Bool × ℕ))) (i : ℕ) : ℕ :=
  (s.getD i none).elim 1 fun t => bif t.1 then 2 * t.2 + 3 else 2 * t.2

def polynomialRingsDef_186 (s : List (Option (Bool × ℕ))) (x z : ℕ → ℂ) (i : ℕ) : ℂ :=
  (s.getD i none).elim 0 fun t => bif t.1 then z t.2 else x t.2

def IsPolynomialRingsExistsPred342 (a : PolynomialRingsStruct170) (x : ℕ → ℂ) : Prop := ∃ z, IsLinearRecurrenceExistsPred2 a.1 fun i => polynomialRingsDef_186 a.2 x z i

theorem polynomial_rings_eq_lem_2814 : Primrec fun q : PolynomialRingsStruct170 × ℕ => polynomialRingsDef_904 q.1.2 q.2 := by
  have hg : Primrec₂ fun (_ : PolynomialRingsStruct170 × ℕ) (t : Bool × ℕ) => bif t.1 then 2 * t.2 + 3 else 2 * t.2 :=
    Primrec.cond (Primrec.fst.comp Primrec.snd)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd))
        (Primrec.const 3))
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd))
  refine (Primrec.option_casesOn ((Primrec.list_getD none).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
    (Primrec.const 1) hg).of_eq fun q => ?_
  unfold polynomialRingsDef_904
  cases q.1.2.getD q.2 none <;> rfl

theorem polynomial_rings_eq_lem_5592 (s : List (Option (Bool × ℕ))) (x z : ℕ → ℂ) (h0 : z 0 = 0) (i : ℕ) :
    coreArithmeticDef_1216 x z (polynomialRingsDef_904 s i) = polynomialRingsDef_186 s x (fun k => z (k + 1)) i := by
  unfold polynomialRingsDef_904 polynomialRingsDef_186
  cases s.getD i none with
  | none => simpa using (core_arithmetic_eq_zero_lem_388 x z 0).trans h0
  | some t =>
    obtain ⟨c, k⟩ := t
    cases c
    · exact core_arithmetic_eq_lem_16074 x z k
    · simp only [Option.elim, Bool.cond_true]
      rw [show 2 * k + 3 = 2 * (k + 1) + 1 by omega]
      exact core_arithmetic_eq_zero_lem_388 x z (k + 1)

theorem polynomial_rings_iff_lem_74 (a : PolynomialRingsStruct170) (x : ℕ → ℂ) :
    IsPolynomialRingsExistsPred342 a x ↔ ∃ z, (IsLinearRecurrenceExistsPred2 a.1 fun i => coreArithmeticDef_1216 x z (polynomialRingsDef_904 a.2 i)) ∧ z 0 = 0 := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨computable_eq_lem_6 0 z, (congrArg (IsLinearRecurrenceExistsPred2 a.1) (funext (polynomial_rings_eq_lem_5592 a.2 x (computable_eq_lem_6 0 z) rfl))).mpr hz, rfl⟩
  · rintro ⟨z, hz, h0⟩
    exact ⟨fun k => z (k + 1), (congrArg (IsLinearRecurrenceExistsPred2 a.1) (funext (polynomial_rings_eq_lem_5592 a.2 x z h0))).mp hz⟩

theorem computable_iff_lem_12 (T : PolynomialRingsNs54) : ∃ U : PolynomialRingsStruct170 → List SearchProcedure, Computable U ∧ ∀ a x, IsPolynomialRingsExistsPred342 a x ↔ IsLinearRecurrenceExistsPred2 (U a) x := by
  have h1 : LinearRecurrenceNs10 fun (a : PolynomialRingsStruct170) (w : ℕ → ℂ) => IsLinearRecurrenceExistsPred2 a.1 fun i => w (polynomialRingsDef_904 a.2 i) :=
    T.val_fld_5320.comp (R := fun E x => IsLinearRecurrenceExistsPred2 E x) (f := fun a : PolynomialRingsStruct170 => a.1)
      (v := fun q : PolynomialRingsStruct170 × ℕ => polynomialRingsDef_904 q.1.2 q.2) computable_iff_lem_36 Computable.fst polynomial_rings_eq_lem_2814.to_comp
  have h2 : LinearRecurrenceNs10 fun (a : PolynomialRingsStruct170) (w : ℕ → ℂ) => w 1 = 0 :=
    polynomial_rings_prop_lem_1352 (T.val_fld_5320.zero (p := fun _ : PolynomialRingsStruct170 => (X 1 : MvPolynomial ℕ ℤ))
      (T.val_fld_4446.var (Computable.const 1))).1 fun a w => by simp
  have h3 := T.val_fld_5320.ex (R := fun (a : PolynomialRingsStruct170) (x z : ℕ → ℂ) => (IsLinearRecurrenceExistsPred2 a.1 fun i => coreArithmeticDef_1216 x z (polynomialRingsDef_904 a.2 i)) ∧ z 0 = 0)
    (polynomial_rings_prop_lem_1352 (T.val_fld_5320.and h1 h2) fun a w => by simp [polynomial_rings_iff_lem_500])
  obtain ⟨U, hU, h⟩ := polynomial_rings_prop_lem_1352 h3 (S := IsPolynomialRingsExistsPred342) fun a x => polynomial_rings_iff_lem_74 a x
  exact ⟨U, hU, h⟩

theorem abs_iff_lem_180 (S : IsTendstoCoeffNormIffPred) {E : List SearchProcedure} {x x' : ℕ → ℂ} (h : ∀ i < encode E, x i = x' i) :
    IsLinearRecurrenceExistsPred2 E x ↔ IsLinearRecurrenceExistsPred2 E x' :=
  ⟨S.sum_ne_zero_of_abs_lem E x x' h, S.sum_ne_zero_of_abs_lem E x' x fun i hi => (h i hi).symm⟩

theorem polynomial_rings_eq_lem_3998 {β : Type} {n : ℕ} (f : Fin n → β) (d : β) {k : ℕ} (hk : k < n) :
    (List.ofFn f).getD k d = f ⟨k, hk⟩ := by
  simp [List.getD_eq_getElem?_getD, hk]

theorem polynomial_rings_le_lem_1440 {α β : Type} [Encodable α] [Encodable β] (a : α) (b : β) :
    encode (a, b) ≤ (encode a + encode b + 1) ^ 2 := by
  rw [encode_prod_val]
  have h := Nat.pair_lt_max_add_one_sq (encode a) (encode b)
  have : max (encode a) (encode b) + 1 ≤ encode a + encode b + 1 := by
    have := max_le (Nat.le_add_right (encode a) (encode b)) (Nat.le_add_left (encode b) (encode a))
    omega
  exact h.le.trans (Nat.pow_le_pow_left this 2)

theorem polynomial_rings_le_lem_32 (c : Bool) : encode c ≤ 1 := by
  cases c <;> simp [encode_true, encode_false]

theorem abs_le_lem_1142 (q : Option (Bool × ℕ)) (b : ℕ) (h : ∀ t ∈ q, t.2 ≤ b) : encode q ≤ (b + 2) ^ 2 + 1 := by
  cases q with
  | none => simp
  | some t =>
    rw [encode_some]
    have h1 := polynomial_rings_le_lem_1440 t.1 t.2
    have h2 := polynomial_rings_le_lem_32 t.1
    have h3 : encode t.2 ≤ b := by rw [encode_nat]; exact h t (by simp)
    have h4 : (encode t.1 + encode t.2 + 1) ^ 2 ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have e : encode t = encode (t.1, t.2) := rfl
    omega

def sum_le_lem_8 {V : Type} (p : MvPolynomial V ℤ) : ℕ := ∑ m ∈ p.support, (p.coeff m).natAbs

theorem coeff_sum_mem_of_mvpoly_poly_lem_68 {V : Type} (r : MvPolynomial V ℤ) {s : Finset (V →₀ ℕ)} (hs : r.support ⊆ s) :
    sum_le_lem_8 r = ∑ m ∈ s, (r.coeff m).natAbs :=
  Finset.sum_subset hs fun m _ hm => by simp [notMem_support_iff.1 hm]

theorem supp_coeff_le_of_mvpoly_poly_lem_48 {V : Type} (p q : MvPolynomial V ℤ) : sum_le_lem_8 (p + q) ≤ sum_le_lem_8 p + sum_le_lem_8 q := by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem_68 _ support_add, coeff_sum_mem_of_mvpoly_poly_lem_68 p Finset.subset_union_left, coeff_sum_mem_of_mvpoly_poly_lem_68 q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => Int.natAbs_add_le (p.coeff m) (q.coeff m)

theorem mvpoly_poly_supp_le_lem_18 {V : Type} (d : V →₀ ℕ) (k : ℤ) : sum_le_lem_8 (monomial d k) ≤ k.natAbs := by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem_68 _ support_monomial_subset, Finset.sum_singleton, coeff_monomial]
  simp

theorem card_supp_le_of_mvpoly_poly_lem_6 {V W : Type} (φ : V → W) (p : MvPolynomial V ℤ) : sum_le_lem_8 (rename φ p) ≤ sum_le_lem_8 p := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine (Finset.le_sum_of_subadditive sum_le_lem_8 (by simp [sum_le_lem_8]) supp_coeff_le_of_mvpoly_poly_lem_48 _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [rename_monomial]
  exact mvpoly_poly_supp_le_lem_18 _ _

theorem card_supp_le_of_mvpoly_poly_lem_30 {V : Type} (d : V →₀ ℕ) : d.support.card ≤ d.sum fun _ e => e := by
  rw [Finset.card_eq_sum_ones, Finsupp.sum]
  exact Finset.sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)

theorem mvpoly_poly_card_le_lem_58 {V : Type} (p : MvPolynomial V ℤ) : p.support.card ≤ sum_le_lem_8 p := by
  rw [Finset.card_eq_sum_ones, sum_le_lem_8]
  exact Finset.sum_le_sum fun m hm => Int.natAbs_pos.2 (mem_support_iff.1 hm)

theorem card_supp_le_of_mvpoly_poly_lem_8 {V : Type} (p : MvPolynomial V ℤ) : p.vars.card ≤ sum_le_lem_8 p * p.totalDegree := by
  classical
  rw [vars_eq_support_biUnion_support]
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ d ∈ p.support, d.support.card ≤ ∑ _d ∈ p.support, p.totalDegree :=
        Finset.sum_le_sum fun d hd => (card_supp_le_of_mvpoly_poly_lem_30 d).trans (le_totalDegree hd)
    _ = p.support.card * p.totalDegree := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ sum_le_lem_8 p * p.totalDegree := Nat.mul_le_mul_right _ (mvpoly_poly_card_le_lem_58 p)

end PolynomialRingsNs446
end Arithmetic2.EffectiveForm
