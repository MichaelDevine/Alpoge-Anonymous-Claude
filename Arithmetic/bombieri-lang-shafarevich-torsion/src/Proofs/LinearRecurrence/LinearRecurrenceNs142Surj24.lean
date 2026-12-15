import Proofs.PolynomialRings.LinearRecurrenceNs142MvpolyPolyStruct30

set_option linter.unusedSectionVars false

namespace LinearRecurrenceNs142

open LinearRecurrenceNs142.K MvPolynomial

variable [Primcodable AlgebraicNumbers] [LinearRecurrenceNatNs8.ComputableTypeclass] {R : Type} [CommRing R] [Algebra R AlgebraicNumbers] [ComputableInjTypeclass R]
  {I : Type 1} {Ω : I → Type} [∀ i, Field (Ω i)] {e : ∀ i, R →+* Ω i} {A B ι κ : Type}
  [Primcodable A] [Primcodable B]

open Classical in
noncomputable def surjDef_24 (x : AlgebraicNumbers × List ℤ) : MvpolyPolyStruct30 :=
  if h : IsIntegral ℤ x.1 ∧ x.1 ^ x.2.length + ArtinGaloisNs1542.ev (x.2.map fun n : ℤ => (n : AlgebraicNumbers)) x.1 = 0 then
    ⟨x.1, h.1⟩ else 0

theorem poly_surj_coeff_eq_lem : Function.Surjective surjDef_24 := by
  rintro ⟨z, g, hg, hz⟩
  have e : ArtinGaloisNs1542.matrix_linear_eq_of_mvpoly_poly_lem_274 ((List.range g.natDegree).map g.coeff) + Polynomial.X ^ g.natDegree = g := by
    ext i
    rw [Polynomial.coeff_add, ArtinGaloisNs1542.coeff_nat_deg_le_lem_106, Polynomial.coeff_X_pow]
    rcases lt_trichotomy i g.natDegree with h | rfl | h
    · simp [h, h.ne]
    · simp [hg.coeff_natDegree]
    · simp [h.ne', h.not_gt, Polynomial.coeff_eq_zero_of_natDegree_lt h]
  refine ⟨(z, (List.range g.natDegree).map g.coeff), dif_pos ⟨⟨g, hg, hz⟩, ?_⟩⟩
  rw [← Polynomial.aeval_def, ← e, map_add, ArtinGaloisNs1542.artin_galois_eq_lem_5718, map_pow, Polynomial.aeval_X] at hz
  simpa only [List.length_map, List.length_range, add_comm] using hz

theorem computable_eq_zero_lem_2 : Computable fun x => algebraMap MvpolyPolyStruct30 AlgebraicNumbers (surjDef_24 x) := by
  have t : ComputablePred fun x : AlgebraicNumbers × List ℤ =>
      x.1 ^ x.2.length + ArtinGaloisNs1542.ev (x.2.map fun n : ℤ => (n : AlgebraicNumbers)) x.1 = 0 := by
    unfold ArtinGaloisNs1542.ev
    exact LinearRecurrenceNatNs8.computable_eq_lem_590 (by fun_prop) (by fun_prop)
  obtain ⟨D, t'⟩ := id t
  refine (LinearRecurrenceNatNs8.computable_eq_lem_50 t Computable.fst (Computable.const 0)).of_eq fun x => ?_
  unfold surjDef_24
  split_ifs with h h' h'
  · rfl
  · refine absurd ⟨⟨Polynomial.X ^ x.2.length + ArtinGaloisNs1542.matrix_linear_eq_of_mvpoly_poly_lem_274 x.2, ?_, ?_⟩, h⟩ h'
    · refine Polynomial.monic_X_pow_add ((Polynomial.degree_lt_iff_coeff_zero _ _).2 fun m hm => ?_)
      rw [ArtinGaloisNs1542.coeff_nat_deg_le_lem_106, List.getD_eq_default _ _ hm]
    · rwa [← Polynomial.aeval_def, map_add, ArtinGaloisNs1542.artin_galois_eq_lem_5718, map_pow, Polynomial.aeval_X]
  · exact absurd h'.2 h
  · rfl

noncomputable instance : ComputableInjTypeclass MvpolyPolyStruct30 where
  supp_coeff_eq_lem_16 n := surjDef_24 ((Encodable.decode n).getD (0, []))
  surj x := let ⟨y, h⟩ := poly_surj_coeff_eq_lem x; ⟨Encodable.encode y, by simpa using h⟩
  comp := computable_eq_zero_lem_2.comp (Computable.option_getD Computable.decode (Computable.const _))
  inj := Subtype.val_injective

variable {F G : A → ∀ i, (ℕ → Ω i) → Ω i} {P Q : A → ∀ i, (ℕ → Ω i) → Prop}

theorem SchemesCurvesNs116.polynomialRingsDef_42 {n : A → ℕ} (h : Computable n) : SchemesCurvesNs116 e fun a _ v => v (n a) :=
  ⟨fun a => .var (2 * n a), LinearRecurrenceNatNs8.computable_eq_lem_40 (Computable.const 0) (LinearRecurrenceNatNs8.mul (Computable.const 2) h),
    fun _ _ _ => by simp [LinearRecurrenceNs8.eval, linearRecurrenceDef_4]⟩

theorem SchemesCurvesNs116.core_arithmetic_eq_lem_216 (h : SchemesCurvesNs116 e F) (k : ∀ a i v, F a i v = G a i v) : SchemesCurvesNs116 e G := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨t, ht, fun a i v => (k a i v).symm.trans (h a i v)⟩

theorem SchemesCurvesNs116.comp (h : SchemesCurvesNs116 e F) {g : B → A} (hg : Computable g) : SchemesCurvesNs116 e fun b i v => F (g b) i v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun b => t (g b), ht.comp hg, fun a i v => h _ i v⟩

theorem SchemesCurvesNs116.IsAbelianHeightsLePred24 {c : A → R} (h : Computable fun a => algebraMap R AlgebraicNumbers (c a)) :
    SchemesCurvesNs116 e fun a i (_ : ℕ → Ω i) => e i (c a) := by
  obtain ⟨k, k₁, k₂⟩ := ArtinGaloisNs1542.computable_prop_lem_112
    (r := fun x : A × ℕ => algebraMap R AlgebraicNumbers (supp_coeff_eq_lem_16 x.2) = algebraMap R AlgebraicNumbers (c x.1))
    (LinearRecurrenceNatNs8.computable_eq_lem_590 (ComputableInjTypeclass.comp.comp Computable.snd) (h.comp Computable.fst)).to_re
    fun a => (ComputableInjTypeclass.surj (c a)).imp fun _ q => congrArg _ q
  refine ⟨fun a => .var (2 * k a + 1), LinearRecurrenceNatNs8.computable_eq_lem_40 (Computable.const 0)
    (LinearRecurrenceNatNs8.add (LinearRecurrenceNatNs8.mul (Computable.const 2) k₁) (Computable.const 1)), fun a i v => ?_⟩
  rw [LinearRecurrenceNs8.eval, linearRecurrenceDef_4, if_neg (by omega), show (2 * k a + 1) / 2 = k a by omega, ComputableInjTypeclass.inj (k₂ a)]

theorem SchemesCurvesNs116.polynomial_rings_eq_of_mvpoly_poly_lem_4 {n : A → ℕ} (h : Computable n) : SchemesCurvesNs116 e fun a i (_ : ℕ → Ω i) => (n a : Ω i) :=
  ⟨fun a => .nat (n a), LinearRecurrenceNatNs8.computable_eq_lem_40 (Computable.const 1) h, fun _ _ _ => rfl⟩

theorem SchemesCurvesNs116.mvpoly_poly_eq_lem_20 : SchemesCurvesNs116 e fun (_ : A) i (_ : ℕ → Ω i) => (0 : Ω i) :=
  (SchemesCurvesNs116.polynomial_rings_eq_of_mvpoly_poly_lem_4 (Computable.const 0)).core_arithmetic_eq_lem_216 fun _ _ _ => Nat.cast_zero

theorem SchemesCurvesNs116.mvpoly_poly_eq_lem : SchemesCurvesNs116 e fun (_ : A) i (_ : ℕ → Ω i) => (1 : Ω i) :=
  (SchemesCurvesNs116.polynomial_rings_eq_of_mvpoly_poly_lem_4 (Computable.const 1)).core_arithmetic_eq_lem_216 fun _ _ _ => Nat.cast_one

theorem SchemesCurvesNs116.linear_recurrence_eq_lem_8 (n : ℕ) [n.AtLeastTwo] :
    SchemesCurvesNs116 e fun (_ : A) i (_ : ℕ → Ω i) => (OfNat.ofNat n : Ω i) :=
  (SchemesCurvesNs116.polynomial_rings_eq_of_mvpoly_poly_lem_4 (Computable.const n)).core_arithmetic_eq_lem_216 fun _ _ _ => Nat.cast_ofNat

theorem SchemesCurvesNs116.add (h : SchemesCurvesNs116 e F) (k : SchemesCurvesNs116 e G) : SchemesCurvesNs116 e fun a i v => F a i v + G a i v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, k⟩ := k
  exact ⟨fun a => .add (t a) (s a), LinearRecurrenceNatNs8.computable_eq_lem_40 (Computable.const 2) (LinearRecurrenceNatNs8.computable_eq_lem_40 ht hs),
    fun a i v => by simp only [h, k, LinearRecurrenceNs8.eval]⟩

theorem SchemesCurvesNs116.mul (h : SchemesCurvesNs116 e F) (k : SchemesCurvesNs116 e G) : SchemesCurvesNs116 e fun a i v => F a i v * G a i v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, k⟩ := k
  exact ⟨fun a => .mul (t a) (s a), LinearRecurrenceNatNs8.computable_eq_lem_40 (Computable.const 3) (LinearRecurrenceNatNs8.computable_eq_lem_40 ht hs),
    fun a i v => by simp only [h, k, LinearRecurrenceNs8.eval]⟩

theorem SchemesCurvesNs116.mvpoly_poly_eq_lem_14 (h : SchemesCurvesNs116 e F) : SchemesCurvesNs116 e fun a i v => -F a i v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .neg (t a), LinearRecurrenceNatNs8.computable_eq_lem_40 (Computable.const 4) ht,
    fun a i v => by simp only [h, LinearRecurrenceNs8.eval]⟩

theorem SchemesCurvesNs116.core_arithmetic_eq_lem_90 (h : SchemesCurvesNs116 e F) : SchemesCurvesNs116 e fun a i v => (F a i v)⁻¹ := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .inv (t a), LinearRecurrenceNatNs8.computable_eq_lem_40 (Computable.const 5) ht,
    fun a i v => by simp only [h, LinearRecurrenceNs8.eval]⟩

theorem SchemesCurvesNs116.core_arithmetic_prop_lem_12 (h : SchemesCurvesNs116 e F) (k : SchemesCurvesNs116 e G) : SchemesCurvesNs116 e fun a i v => F a i v - G a i v :=
  (h.add k.mvpoly_poly_eq_lem_14).core_arithmetic_eq_lem_216 fun _ _ _ => (sub_eq_add_neg _ _).symm

theorem SchemesCurvesNs116.core_arithmetic_eq_lem_300 (h : SchemesCurvesNs116 e F) (k : SchemesCurvesNs116 e G) : SchemesCurvesNs116 e fun a i v => F a i v / G a i v :=
  (h.mul k.core_arithmetic_eq_lem_90).core_arithmetic_eq_lem_216 fun _ _ _ => (div_eq_mul_inv _ _).symm

theorem SchemesCurvesNs116.int {n : A → ℤ} (h : Computable n) : SchemesCurvesNs116 e fun a i (_ : ℕ → Ω i) => (n a : Ω i) :=
  ((SchemesCurvesNs116.polynomial_rings_eq_of_mvpoly_poly_lem_4 (LinearRecurrenceNatNs8.computable_eq_lem_8 h)).core_arithmetic_prop_lem_12 (SchemesCurvesNs116.polynomial_rings_eq_of_mvpoly_poly_lem_4 (LinearRecurrenceNatNs8.computable_eq_lem_8 (LinearRecurrenceNatNs8.computable_eq_lem_508 h)))).core_arithmetic_eq_lem_216 fun a i _ => by
    have := congrArg (Int.cast : ℤ → Ω i) (Int.toNat_sub_toNat_neg (n a))
    rwa [Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at this

theorem SchemesCurvesNs116.computable_eq_lem_50 {q : A → Prop} [DecidablePred q] (hq : ComputablePred q) (h : SchemesCurvesNs116 e F) (k : SchemesCurvesNs116 e G) :
    SchemesCurvesNs116 e fun a i v => if q a then F a i v else G a i v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, k⟩ := k
  exact ⟨fun a => if q a then t a else s a, (LinearRecurrenceNatNs8.computable_eq_lem_50 hq ht hs).of_eq fun a => by
    beta_reduce; split_ifs <;> rfl,
    fun a i v => by beta_reduce; split_ifs <;> simp only [h, k]⟩

theorem SchemesCurvesNs116.linear_recurrence_eq_of_computable_lem_2 {F : A × B → ∀ i, (ℕ → Ω i) → Ω i} (h : SchemesCurvesNs116 e F) {l : A → List B}
    (hl : Computable l) : SchemesCurvesNs116 e fun a i v => ((l a).map fun b => F (a, b) i v).sum := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .add (t (a, b)) s) (.nat 0),
    (LinearRecurrenceNatNs8.foldr hl (h := fun a b s => Nat.pair 2 (Nat.pair (t (a, b)).tensorLiouvilleDef_16 s))
      (s := fun _ => (LinearRecurrenceNs8.nat 0).tensorLiouvilleDef_16)
      (LinearRecurrenceNatNs8.computable_eq_lem_40 (Computable.const 2) (LinearRecurrenceNatNs8.computable_eq_lem_40
        (ht.comp (Computable.fst.pair (LinearRecurrenceNatNs8.computable_eq_lem_10 Computable.snd))) (LinearRecurrenceNatNs8.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a i v => ?_⟩
  · beta_reduce
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction l a with
    | nil => simp [LinearRecurrenceNs8.eval]
    | cons b l ih => rw [List.map_cons, List.sum_cons, ih, h]; rfl

theorem SchemesCurvesNs116.linear_recurrence_eq_of_computable_lem_4 {F : A × B → ∀ i, (ℕ → Ω i) → Ω i} (h : SchemesCurvesNs116 e F) {l : A → List B}
    (hl : Computable l) : SchemesCurvesNs116 e fun a i v => ((l a).map fun b => F (a, b) i v).prod := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .mul (t (a, b)) s) (.nat 1),
    (LinearRecurrenceNatNs8.foldr hl (h := fun a b s => Nat.pair 3 (Nat.pair (t (a, b)).tensorLiouvilleDef_16 s))
      (s := fun _ => (LinearRecurrenceNs8.nat 1).tensorLiouvilleDef_16)
      (LinearRecurrenceNatNs8.computable_eq_lem_40 (Computable.const 3) (LinearRecurrenceNatNs8.computable_eq_lem_40
        (ht.comp (Computable.fst.pair (LinearRecurrenceNatNs8.computable_eq_lem_10 Computable.snd))) (LinearRecurrenceNatNs8.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a i v => ?_⟩
  · beta_reduce
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction l a with
    | nil => simp [LinearRecurrenceNs8.eval]
    | cons b l ih => rw [List.map_cons, List.prod_cons, ih, h]; rfl

theorem SchemesCurvesNs116.pow (h : SchemesCurvesNs116 e F) {n : A → ℕ} (hn : Computable n) : SchemesCurvesNs116 e fun a i v => F a i v ^ n a :=
  (SchemesCurvesNs116.linear_recurrence_eq_of_computable_lem_4 (h.comp (Computable.fst (β := ℕ))) (LinearRecurrenceNatNs8.computable_eq_lem_14 hn)).core_arithmetic_eq_lem_216 fun _ _ _ => by simp

theorem SchemesCurvesNs116.sum_mem_of_computable_lem {F : A × ℕ → ∀ i, (ℕ → Ω i) → Ω i} (h : SchemesCurvesNs116 e F) {n : A → ℕ}
    (hn : Computable n) : SchemesCurvesNs116 e fun a i v => ∑ k ∈ Finset.range (n a), F (a, k) i v :=
  (SchemesCurvesNs116.linear_recurrence_eq_of_computable_lem_2 h (LinearRecurrenceNatNs8.computable_eq_lem_14 hn)).core_arithmetic_eq_lem_216 fun _ _ _ => rfl

theorem SchemesCurvesNs116.prod_mem_of_computable_lem {F : A × ℕ → ∀ i, (ℕ → Ω i) → Ω i} (h : SchemesCurvesNs116 e F) {n : A → ℕ}
    (hn : Computable n) : SchemesCurvesNs116 e fun a i v => ∏ k ∈ Finset.range (n a), F (a, k) i v :=
  (SchemesCurvesNs116.linear_recurrence_eq_of_computable_lem_4 h (LinearRecurrenceNatNs8.computable_eq_lem_14 hn)).core_arithmetic_eq_lem_216 fun _ _ _ => rfl

theorem SchemesCurvesNs116.sum_eq_lem_2318 [Fintype κ] {F : κ → A → ∀ i, (ℕ → Ω i) → Ω i} (h : ∀ k, SchemesCurvesNs116 e (F k)) :
    SchemesCurvesNs116 e fun a i v => ∑ k, F k a i v := by
  suffices ∀ s : Finset κ, SchemesCurvesNs116 e fun a i v => ∑ k ∈ s, F k a i v from this _
  intro s
  induction s using Finset.cons_induction with
  | empty => exact SchemesCurvesNs116.mvpoly_poly_eq_lem_20
  | cons k s hk ih => exact ((h k).add ih).core_arithmetic_eq_lem_216 fun _ _ _ => by rw [Finset.sum_cons]

theorem SchemesCurvesNs116.prod_eq_lem_138 [Fintype κ] {F : κ → A → ∀ i, (ℕ → Ω i) → Ω i} (h : ∀ k, SchemesCurvesNs116 e (F k)) :
    SchemesCurvesNs116 e fun a i v => ∏ k, F k a i v := by
  suffices ∀ s : Finset κ, SchemesCurvesNs116 e fun a i v => ∏ k ∈ s, F k a i v from this _
  intro s
  induction s using Finset.cons_induction with
  | empty => exact SchemesCurvesNs116.mvpoly_poly_eq_lem
  | cons k s hk ih => exact ((h k).mul ih).core_arithmetic_eq_lem_216 fun _ _ _ => by rw [Finset.prod_cons]

theorem SchemesCurvesNs116.eq (h : SchemesCurvesNs116 e F) (k : SchemesCurvesNs116 e G) : MatrixLinearNs718 e fun a i v => F a i v = G a i v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, k⟩ := k
  exact ⟨fun a => .eq (t a) (s a), LinearRecurrenceNatNs8.computable_eq_lem_40 (Computable.const 0) (LinearRecurrenceNatNs8.computable_eq_lem_40 ht hs),
    fun a i v => by simp only [h, k, LinearRecurrenceNs106.MatrixLinearNs622]⟩

theorem MatrixLinearNs718.congr (h : MatrixLinearNs718 e P) (k : ∀ a i v, P a i v ↔ Q a i v) : MatrixLinearNs718 e Q := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨t, ht, fun a i v => (k a i v).symm.trans (h a i v)⟩

theorem MatrixLinearNs718.comp (h : MatrixLinearNs718 e P) {g : B → A} (hg : Computable g) : MatrixLinearNs718 e fun b i v => P (g b) i v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun b => t (g b), ht.comp hg, fun a i v => h _ i v⟩

theorem MatrixLinearNs718.abs_eq_lem_28 {q : A → Prop} (hq : ComputablePred q) : MatrixLinearNs718 e fun a i (_ : ℕ → Ω i) => q a := by
  obtain ⟨D, -⟩ := id hq
  exact ((SchemesCurvesNs116.computable_eq_lem_50 hq SchemesCurvesNs116.mvpoly_poly_eq_lem_20 SchemesCurvesNs116.mvpoly_poly_eq_lem).eq SchemesCurvesNs116.mvpoly_poly_eq_lem_20).congr fun a i v => by
    split_ifs with h <;> simp [h]

theorem MatrixLinearNs718.matrix_linear_exists_lem_22 (q : Prop) [Decidable q] : MatrixLinearNs718 e fun (_ : A) i (_ : ℕ → Ω i) => q := by
  rename_i D
  cases D with
  | isTrue h => exact (SchemesCurvesNs116.mvpoly_poly_eq_lem_20.eq SchemesCurvesNs116.mvpoly_poly_eq_lem_20).congr fun _ _ _ => by simp [h]
  | isFalse h => exact (SchemesCurvesNs116.mvpoly_poly_eq_lem.eq SchemesCurvesNs116.mvpoly_poly_eq_lem_20).congr fun _ _ _ => by simp [h]

theorem MatrixLinearNs718.core_arithmetic_eq_lem_174 (h : MatrixLinearNs718 e P) : MatrixLinearNs718 e fun a i v => ¬ P a i v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .not (t a), LinearRecurrenceNatNs8.computable_eq_lem_40 (Computable.const 3) ht,
    fun a i v => by simp only [h, LinearRecurrenceNs106.MatrixLinearNs622]⟩

theorem MatrixLinearNs718.core_arithmetic_eq_lem_264 (h : MatrixLinearNs718 e P) (k : MatrixLinearNs718 e Q) : MatrixLinearNs718 e fun a i v => P a i v ∧ Q a i v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, k⟩ := k
  exact ⟨fun a => .and (t a) (s a), LinearRecurrenceNatNs8.computable_eq_lem_40 (Computable.const 4) (LinearRecurrenceNatNs8.computable_eq_lem_40 ht hs),
    fun a i v => by simp only [h, k, LinearRecurrenceNs106.MatrixLinearNs622]⟩

theorem MatrixLinearNs718.core_arithmetic_eq_lem_128 (h : MatrixLinearNs718 e P) (k : MatrixLinearNs718 e Q) : MatrixLinearNs718 e fun a i v => P a i v ∨ Q a i v :=
  (h.core_arithmetic_eq_lem_174.core_arithmetic_eq_lem_264 k.core_arithmetic_eq_lem_174).core_arithmetic_eq_lem_174.congr fun _ _ _ => by tauto

theorem MatrixLinearNs718.core_arithmetic_eq_lem_240 (h : MatrixLinearNs718 e P) (k : MatrixLinearNs718 e Q) : MatrixLinearNs718 e fun a i v => P a i v → Q a i v :=
  (h.core_arithmetic_eq_lem_264 k.core_arithmetic_eq_lem_174).core_arithmetic_eq_lem_174.congr fun _ _ _ => by tauto

theorem MatrixLinearNs718.iff (h : MatrixLinearNs718 e P) (k : MatrixLinearNs718 e Q) : MatrixLinearNs718 e fun a i v => P a i v ↔ Q a i v :=
  ((h.core_arithmetic_eq_lem_240 k).core_arithmetic_eq_lem_264 (k.core_arithmetic_eq_lem_240 h)).congr fun _ _ _ => by tauto

theorem MatrixLinearNs718.linear_recurrence_mem_of_prime_computable_lem {P : A × B → ∀ i, (ℕ → Ω i) → Prop} (h : MatrixLinearNs718 e P) {l : A → List B}
    (hl : Computable l) : MatrixLinearNs718 e fun a i v => ∀ b ∈ l a, P (a, b) i v := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .and (t (a, b)) s) (.eq (.nat 0) (.nat 0)),
    (LinearRecurrenceNatNs8.foldr hl (h := fun a b s => Nat.pair 4 (Nat.pair (t (a, b)).tensorLiouvilleDef_16 s))
      (s := fun _ => (LinearRecurrenceNs106.eq (.nat 0) (.nat 0)).tensorLiouvilleDef_16)
      (LinearRecurrenceNatNs8.computable_eq_lem_40 (Computable.const 4) (LinearRecurrenceNatNs8.computable_eq_lem_40
        (ht.comp (Computable.fst.pair (LinearRecurrenceNatNs8.computable_eq_lem_10 Computable.snd))) (LinearRecurrenceNatNs8.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a i v => ?_⟩
  · beta_reduce
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction l a with
    | nil => simp [LinearRecurrenceNs106.MatrixLinearNs622]
    | cons b l ih => rw [List.forall_mem_cons, ih, h]; rfl

theorem MatrixLinearNs718.artin_galois_exists_of_computable_lem {P : A × B → ∀ i, (ℕ → Ω i) → Prop} (h : MatrixLinearNs718 e P) {l : A → List B}
    (hl : Computable l) : MatrixLinearNs718 e fun a i v => ∃ b ∈ l a, P (a, b) i v :=
  (h.core_arithmetic_eq_lem_174.linear_recurrence_mem_of_prime_computable_lem hl).core_arithmetic_eq_lem_174.congr fun _ _ _ => by simp

theorem MatrixLinearNs718.core_arithmetic_lt_of_computable_lem {P : A × ℕ → ∀ i, (ℕ → Ω i) → Prop} (h : MatrixLinearNs718 e P) {n : A → ℕ}
    (hn : Computable n) : MatrixLinearNs718 e fun a i v => ∀ k < n a, P (a, k) i v :=
  (h.linear_recurrence_mem_of_prime_computable_lem (LinearRecurrenceNatNs8.computable_eq_lem_14 hn)).congr fun _ _ _ => by simp

theorem MatrixLinearNs718.core_arithmetic_exists_of_computable_lem_4 {P : A × ℕ → ∀ i, (ℕ → Ω i) → Prop} (h : MatrixLinearNs718 e P) {n : A → ℕ}
    (hn : Computable n) : MatrixLinearNs718 e fun a i v => ∃ k < n a, P (a, k) i v :=
  (h.artin_galois_exists_of_computable_lem (LinearRecurrenceNatNs8.computable_eq_lem_14 hn)).congr fun _ _ _ => by simp

theorem MatrixLinearNs718.linear_recurrence_eq_lem_338 [Finite κ] {P : κ → A → ∀ i, (ℕ → Ω i) → Prop} (h : ∀ k, MatrixLinearNs718 e (P k)) :
    MatrixLinearNs718 e fun a i v => ∀ k, P k a i v := by
  have := Fintype.ofFinite κ
  suffices ∀ s : Finset κ, MatrixLinearNs718 e fun a i v => ∀ k ∈ s, P k a i v from
    (this Finset.univ).congr fun _ _ _ => by simp
  intro s
  induction s using Finset.cons_induction with
  | empty => exact (SchemesCurvesNs116.mvpoly_poly_eq_lem_20.eq SchemesCurvesNs116.mvpoly_poly_eq_lem_20).congr fun _ _ _ => by simp
  | cons k s _ ih => exact ((h k).core_arithmetic_eq_lem_264 ih).congr fun _ _ _ => by simp

theorem MatrixLinearNs718.linear_recurrence_exists_lem_28 [Finite κ] {P : κ → A → ∀ i, (ℕ → Ω i) → Prop} (h : ∀ k, MatrixLinearNs718 e (P k)) :
    MatrixLinearNs718 e fun a i v => ∃ k, P k a i v :=
  (MatrixLinearNs718.linear_recurrence_eq_lem_338 fun k => (h k).core_arithmetic_eq_lem_174).core_arithmetic_eq_lem_174.congr fun _ _ _ => by simp

omit [Primcodable AlgebraicNumbers] [LinearRecurrenceNatNs8.ComputableTypeclass] in
theorem computable_iff_lem_22 {φ : A → LinearRecurrenceNs106} (hφ : Computable fun a => (φ a).tensorLiouvilleDef_16) {g : A × ℕ → ℕ}
    (hg : Computable g) : ∃ ψ : A → LinearRecurrenceNs106, Computable (fun a => (ψ a).tensorLiouvilleDef_16) ∧
      ∀ a {K : Type} [Field K] (w : ℕ → K),
        (ψ a).MatrixLinearNs622 ∅ ∅ w ↔ (φ a).MatrixLinearNs622 ∅ ∅ fun j => w (g (a, j)) :=
  ⟨fun a => .core_arithmetic_eq_lem_22754 ((List.range ((φ a).tensorLiouvilleDef_16 + 1)).map fun j => g (a, j)) (φ a),
    LinearRecurrenceNatNs8.computable_eq_lem_40 (Computable.const 6) (LinearRecurrenceNatNs8.computable_eq_lem_40 (LinearRecurrenceNatNs8.computable_eq_lem_12
      (LinearRecurrenceNatNs8.map (LinearRecurrenceNatNs8.computable_eq_lem_14 (LinearRecurrenceNatNs8.computable_eq_lem_30 hφ)) (h := fun a j => g (a, j)) hg)) hφ),
    fun a _ _ w => by
      simp only [LinearRecurrenceNs106.MatrixLinearNs622]
      exact LinearRecurrenceNs84.linear_recurrence_iff_lem_82 _ fun j hj => by simp [Nat.lt_succ_of_le hj]⟩

omit [Primcodable AlgebraicNumbers] [LinearRecurrenceNatNs8.ComputableTypeclass] in
theorem linear_recurrence_eq_lem_618 {K : Type} [Field K] (n : ℕ) (φ : LinearRecurrenceNs106) (v : ℕ → K) :
    (LinearRecurrenceNs106.ex^[n] φ).MatrixLinearNs622 ∅ ∅ v ↔ ∃ w : List K, w.length = n ∧ φ.MatrixLinearNs622 ∅ ∅ (matrix_linear_exists_lem_20 w v) := by
  induction n generalizing φ with
  | zero => simp [abelian_heights_eq_lem_232]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    constructor
    · rintro ⟨w, hw, x, hx⟩
      exact ⟨x :: w, by simp [hw], by rwa [abelian_heights_eq_lem_2944]⟩
    · rintro ⟨_ | ⟨x, w⟩, hw, hx⟩
      · simp at hw
      · exact ⟨w, by simpa using hw, x, by rwa [abelian_heights_eq_lem_2944] at hx⟩

theorem MatrixLinearNs718.ArtinGaloisStruct12 {e : ∀ i, AlgebraicNumbers →+* Ω i} (h : MatrixLinearNs718 (fun i => (e i).comp (algebraMap R AlgebraicNumbers)) P) : MatrixLinearNs718 e P := by
  obtain ⟨φ, hφ, h⟩ := h
  obtain ⟨ψ, h₁, h₂⟩ := computable_iff_lem_22 hφ (g := fun x => if x.2 % 2 = 0 then x.2 else
      2 * Encodable.encode (algebraMap R AlgebraicNumbers (supp_coeff_eq_lem_16 (x.2 / 2))) + 1)
    (LinearRecurrenceNatNs8.computable_eq_lem_50 (LinearRecurrenceNatNs8.computable_eq_lem_590 (by fun_prop) (by fun_prop)) Computable.snd (LinearRecurrenceNatNs8.add (LinearRecurrenceNatNs8.mul (Computable.const 2)
      (LinearRecurrenceNatNs8.computable_eq_lem_12 (ComputableInjTypeclass.comp.comp (by fun_prop)))) (Computable.const 1)))
  refine ⟨ψ, h₁, fun a i v => ?_⟩
  rw [h, h₂]
  refine iff_of_eq (congrArg _ (funext fun j => ?_))
  by_cases c : j % 2 = 0
  · simp only [linearRecurrenceDef_4, c, if_true]
  · simp only [linearRecurrenceDef_4, c, if_false]
    rw [if_neg (by omega), Nat.mul_add_div two_pos]
    simp [supp_coeff_eq_lem_16]

theorem MatrixLinearNs718.pull {J : Type 1} (h : MatrixLinearNs718 e P) (s : J → I) :
    MatrixLinearNs718 (Ω := fun j => Ω (s j)) (fun j => e (s j)) fun a j v => P a (s j) v := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨φ, hφ, fun a j v => h a (s j) v⟩

theorem MatrixLinearNs718.core_arithmetic_eq_lem_22754 (h : MatrixLinearNs718 e P) {g : A × ℕ → ℕ} (hg : Computable g) :
    MatrixLinearNs718 e fun a i v => P a i fun k => v (g (a, k)) := by
  obtain ⟨φ, hφ, h⟩ := h
  obtain ⟨ψ, h₁, h₂⟩ := computable_iff_lem_22 hφ
    (g := fun x => if x.2 % 2 = 0 then 2 * g (x.1, x.2 / 2) else x.2)
    (LinearRecurrenceNatNs8.computable_eq_lem_50 (LinearRecurrenceNatNs8.computable_eq_lem_590 (by fun_prop) (by fun_prop))
      (LinearRecurrenceNatNs8.mul (Computable.const 2) (hg.comp (by fun_prop))) Computable.snd)
  refine ⟨ψ, h₁, fun a i v => ?_⟩
  beta_reduce
  rw [h, h₂]
  refine iff_of_eq (congrArg _ (funext fun j => ?_))
  by_cases c : j % 2 = 0 <;> simp [linearRecurrenceDef_4, c]

theorem MatrixLinearNs718.linear_recurrence_eq_of_computable_lem_22 (h : MatrixLinearNs718 e P) {n : A → ℕ} (hn : Computable n) :
    MatrixLinearNs718 e fun a i v => ∃ w : List (Ω i), w.length = n a ∧ P a i (matrix_linear_exists_lem_20 w v) := by
  obtain ⟨φ, hφ, h⟩ := h
  obtain ⟨ψ, h₁, h₂⟩ := computable_iff_lem_22 hφ (g := fun x => if x.2 % 2 = 0 then
      if x.2 / 2 < n x.1 then x.2 / 2 else n x.1 + 2 * (x.2 / 2 - n x.1) else n x.1 + x.2)
    (LinearRecurrenceNatNs8.computable_eq_lem_50 (LinearRecurrenceNatNs8.computable_eq_lem_590 (by fun_prop) (by fun_prop))
      (LinearRecurrenceNatNs8.computable_eq_lem_50 (LinearRecurrenceNatNs8.computable_lt_lem_8 (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)) (by fun_prop))
  refine ⟨fun a => LinearRecurrenceNs106.ex^[n a] (ψ a), (LinearRecurrenceNatNs8.iterate (h := fun _ c => Nat.pair 5 c)
    (LinearRecurrenceNatNs8.computable_eq_lem_40 (Computable.const 5) Computable.snd) hn h₁).of_eq fun a => ?_, fun a i v => ?_⟩
  · beta_reduce
    induction n a with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', ih, LinearRecurrenceNs106.tensorLiouvilleDef_16]
  · beta_reduce
    rw [linear_recurrence_eq_lem_618]
    refine exists_congr fun w => and_congr_right fun hw => ?_
    rw [h, h₂]
    refine iff_of_eq (congrArg _ (funext fun j => ?_))
    by_cases c : j % 2 = 0
    · by_cases d : j / 2 < n a
      · simp only [c, d, if_true]
        rw [linearRecurrenceDef_4, if_pos c, linear_recurrence_eq_lem_652 _ (hw ▸ d), linear_recurrence_eq_lem_652 _ (hw ▸ d)]
      · simp only [c, d, if_true, if_false]
        rw [abelian_heights_eq_lem_1074 hw, linearRecurrenceDef_4, if_pos c, linearRecurrenceDef_4, if_pos (by omega), Nat.mul_div_cancel_left _ two_pos,
          ← abelian_heights_eq_lem_1074 hw v, Nat.add_sub_cancel' (not_lt.1 d)]
    · simp only [c, if_false]
      rw [abelian_heights_eq_lem_1074 hw, linearRecurrenceDef_4, if_neg c, linearRecurrenceDef_4, if_neg c]

theorem MatrixLinearNs718.artin_galois_eq_of_computable_lem_16 (h : MatrixLinearNs718 e P) {n : A → ℕ} (hn : Computable n) :
    MatrixLinearNs718 e fun a i v => ∀ w : List (Ω i), w.length = n a → P a i (matrix_linear_exists_lem_20 w v) :=
  (h.core_arithmetic_eq_lem_174.linear_recurrence_eq_of_computable_lem_22 hn).core_arithmetic_eq_lem_174.congr fun _ _ _ => by simp

end LinearRecurrenceNs142
