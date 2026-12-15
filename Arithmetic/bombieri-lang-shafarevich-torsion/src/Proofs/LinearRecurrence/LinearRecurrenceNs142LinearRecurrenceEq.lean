import Proofs.LinearRecurrence.LinearRecurrenceNs142PolynomialRings42
import Proofs.PolynomialRings.LinearRecurrenceNs142PolynomialRings1328

set_option linter.unusedSectionVars false

namespace LinearRecurrenceNs142

open LinearRecurrenceNs142.K MvPolynomial

variable [Primcodable AlgebraicNumbers] [LinearRecurrenceNatNs8.ComputableTypeclass] {R : Type} [CommRing R] [Algebra R AlgebraicNumbers] [ComputableInjTypeclass R]
  {I : Type 1} {Ω : I → Type} [∀ i, Field (Ω i)] {e : ∀ i, R →+* Ω i} {A B ι κ : Type}
  [Primcodable A] [Primcodable B]

theorem linear_recurrence_eq_zero_lem_48 (φ : LinearRecurrenceNs106) : PolynomialRingsNs30 (fun _ _ e v => φ.MatrixLinearNs622 ∅ ∅ (linearRecurrenceDef_4 e v) : LinearRecurrenceNs142.K.MatrixLinearNs100 R ℕ) :=
  ((abs_eq_lem_470 φ).subst (Int.castRingHom R)
    fun i => if i % 2 = 0 then X (i / 2) else C (supp_coeff_eq_lem_16 (i / 2))).congr fun _ _ _ e x => iff_of_eq (by
      congr 1
      funext i
      rw [linearRecurrenceDef_4]
      split_ifs <;> simp)

abbrev LinearRecurrenceStruct20 : Type := ℕ × ℕ × ℕ × ℕ × ℕ

def IsLinearRecurrenceEqPred226 {S : Type} [CommRing S] (t : LinearRecurrenceStruct20) (w : ℕ → S) : Prop :=
  w t.1 * w t.2.1 + w t.2.2.1 = w t.2.2.2.1 + t.2.2.2.2

def linearRecurrenceDef_212 (t : LinearRecurrenceStruct20) : LinearRecurrenceNs106 := .eq (.add (.mul (.var (2 * t.1 + 1)) (.var (2 * t.2.1 + 1)))
  (.var (2 * t.2.2.1 + 1))) (.add (.var (2 * t.2.2.2.1 + 1)) (.nat t.2.2.2.2))

def IsLinearRecurrenceIffPred4 (L : List LinearRecurrenceStruct20) (φ : LinearRecurrenceNs106) : LinearRecurrenceNs106 := L.foldr (fun t s => .not (.and (linearRecurrenceDef_212 t) s.not)) φ

theorem linear_recurrence_iff_lem_78 {K : Type} [Field K] (L : List LinearRecurrenceStruct20) (φ : LinearRecurrenceNs106) (v : ℕ → K) : (IsLinearRecurrenceIffPred4 L φ).MatrixLinearNs622 ∅ ∅ v ↔
    ((∀ t ∈ L, IsLinearRecurrenceEqPred226 t fun i => v (2 * i + 1)) → φ.MatrixLinearNs622 ∅ ∅ v) := by
  induction L with
  | nil => simp [IsLinearRecurrenceIffPred4]
  | cons t L ih =>
    rw [List.forall_mem_cons, and_imp, ← ih]
    exact not_and_not_right

theorem linear_recurrence_eq_lem_122 {K : Type} [Field K] {w : ℕ → K} (h : ∀ t, IsLinearRecurrenceEqPred226 t (supp_coeff_eq_lem_16 (R := R)) → IsLinearRecurrenceEqPred226 t w) :
    ∃ e : R →+* K, ∀ i, e (supp_coeff_eq_lem_16 i) = w i := by
  choose g hg using ComputableInjTypeclass.surj (R := R)
  have z : w (g 0) = 0 := by simpa [IsLinearRecurrenceEqPred226] using h (g 0, g 0, g 0, g 0, 0) (by simp [IsLinearRecurrenceEqPred226, hg])
  have o : w (g 1) = 1 := by simpa [IsLinearRecurrenceEqPred226, z] using h (g 0, g 0, g 1, g 0, 1) (by simp [IsLinearRecurrenceEqPred226, hg])
  exact ⟨{ toFun a := w (g a)
           map_one' := o
           map_zero' := z
           map_mul' a b := by
             simpa [IsLinearRecurrenceEqPred226, z, eq_comm] using h (g a, g b, g 0, g (a * b), 0) (by simp [IsLinearRecurrenceEqPred226, hg])
           map_add' a b := by
             simpa [IsLinearRecurrenceEqPred226, o, eq_comm] using h (g 1, g a, g b, g (a + b), 0) (by simp [IsLinearRecurrenceEqPred226, hg]) },
    fun i => by simpa [IsLinearRecurrenceEqPred226, z] using h (g 0, g 0, g (supp_coeff_eq_lem_16 i), i, 0) (by simp [IsLinearRecurrenceEqPred226, hg])⟩

theorem linear_recurrence_mem_lem_92 {φ : LinearRecurrenceNs106} (h : ∀ (c : MatrixLinearNs730 R) v, φ.MatrixLinearNs622 ∅ ∅ (linearRecurrenceDef_4 c.e v)) : ∃ L : List LinearRecurrenceStruct20,
    (∀ t ∈ L, IsLinearRecurrenceEqPred226 t (supp_coeff_eq_lem_16 (R := R))) ∧ ∀ (K : Type) [Field K] [IsAlgClosed K] (v : ℕ → K),
      (IsLinearRecurrenceIffPred4 L φ).MatrixLinearNs622 ∅ ∅ v := by
  obtain ⟨C, h1, h2⟩ := (abs_eq_lem_470 φ).core_arithmetic_eq_lem_174
  let p (t : LinearRecurrenceStruct20) : MvPolynomial ℕ ℤ := X (2 * t.1 + 1) * X (2 * t.2.1 + 1) + X (2 * t.2.2.1 + 1) -
    (X (2 * t.2.2.2.1 + 1) + (t.2.2.2.2 : MvPolynomial ℕ ℤ))
  have hp {K : Type} [Field K] (v : ℕ → K) (t) : p t ∈ RingHom.ker (eval₂Hom (Int.castRingHom K) v) ↔
      IsLinearRecurrenceEqPred226 t fun i => v (2 * i + 1) := by simp [p, IsLinearRecurrenceEqPred226, sub_eq_zero]
  obtain ⟨S, hS⟩ := polynomial_rings_mem_of_prime_lem_8 h1 (α := {t // IsLinearRecurrenceEqPred226 t (supp_coeff_eq_lem_16 (R := R))})
    (U := fun t => PrimeSpectrum.basicOpen (p t.1))
    (fun _ => PrimeSpectrum.isConstructible_basicOpen) fun q hq => by
      obtain ⟨K, _, _, x, e⟩ := IdealMvpolyPolyStruct2 q
      by_contra n
      obtain ⟨f, hf⟩ := linear_recurrence_eq_lem_122 (R := R) (w := fun i => x (2 * i + 1)) fun t ht =>
        (hp x t).1 (by_contra fun m => n (Set.mem_iUnion.2 ⟨⟨t, ht⟩, fun u => m (e.ge u)⟩))
      refine (h2 K (Int.castRingHom K) x).2 (by rwa [show q = ⟨_, _⟩ from PrimeSpectrum.ext e.symm] at hq) ?_
      convert h ⟨K, f⟩ fun i => x (2 * i) using 1
      funext i
      rw [linearRecurrenceDef_4, hf]
      split_ifs <;> congr 1 <;> omega
  refine ⟨S.toList.map Subtype.val, fun t ht => ?_, fun K _ _ v => (linear_recurrence_iff_lem_78 _ _ _).2 fun k =>
    by_contra fun n => ?_⟩
  · obtain ⟨s, -, rfl⟩ := List.mem_map.1 ht
    exact s.2
  · obtain ⟨t, m, u⟩ := Set.mem_iUnion₂.1 (hS ((h2 K (Int.castRingHom K) v).1 n))
    exact u ((hp v _).2 (k _ (List.mem_map_of_mem (Finset.mem_toList.2 m))))

theorem MatrixLinearNs718.valid {P : A → ∀ c : MatrixLinearNs730 R, (ℕ → c.Ω) → Prop} (h : MatrixLinearNs718 MatrixLinearNs730.e P) :
    REPred fun a => ∀ c v, P a c v := by
  obtain ⟨φ, hφ, h⟩ := h
  have d := ComputableInjTypeclass.comp (R := R)
  have h1 : ComputablePred fun t : LinearRecurrenceStruct20 => IsLinearRecurrenceEqPred226 t fun i => algebraMap R AlgebraicNumbers (supp_coeff_eq_lem_16 i) :=
    LinearRecurrenceNatNs8.computable_eq_lem_590 (LinearRecurrenceNatNs8.card_prod_mem_lem_50 (LinearRecurrenceNatNs8.witt_subspace_eq_lem_1118 (d.comp (by fun_prop)) (d.comp (by fun_prop))) (d.comp (by fun_prop)))
      (LinearRecurrenceNatNs8.card_prod_mem_lem_50 (d.comp (by fun_prop)) (LinearRecurrenceNatNs8.computable_eq_lem_1092 (by fun_prop)))
  have v {g : LinearRecurrenceStruct20 → ℕ} (hg : Computable g) : Computable fun t => (LinearRecurrenceNs8.var (2 * g t + 1)).tensorLiouvilleDef_16 :=
    LinearRecurrenceNatNs8.computable_eq_lem_40 (.const 0) (LinearRecurrenceNatNs8.add (LinearRecurrenceNatNs8.mul (.const 2) hg) (.const 1))
  have h2 : Computable fun t : LinearRecurrenceStruct20 => (linearRecurrenceDef_212 t).tensorLiouvilleDef_16 :=
    LinearRecurrenceNatNs8.computable_eq_lem_40 (.const 0) (LinearRecurrenceNatNs8.computable_eq_lem_40 (LinearRecurrenceNatNs8.computable_eq_lem_40 (.const 2) (LinearRecurrenceNatNs8.computable_eq_lem_40 (LinearRecurrenceNatNs8.computable_eq_lem_40 (.const 3)
      (LinearRecurrenceNatNs8.computable_eq_lem_40 (v .fst) (v (LinearRecurrenceNatNs8.computable_eq_lem_10 .snd)))) (v (LinearRecurrenceNatNs8.computable_eq_lem_10 (LinearRecurrenceNatNs8.snd .snd)))))
      (LinearRecurrenceNatNs8.computable_eq_lem_40 (.const 2) (LinearRecurrenceNatNs8.computable_eq_lem_40 (v (LinearRecurrenceNatNs8.computable_eq_lem_10 (LinearRecurrenceNatNs8.snd (LinearRecurrenceNatNs8.snd .snd))))
        (LinearRecurrenceNatNs8.computable_eq_lem_40 (.const 1) (LinearRecurrenceNatNs8.snd (LinearRecurrenceNatNs8.snd (LinearRecurrenceNatNs8.snd .snd)))))))
  have h3 : Computable fun x : A × List LinearRecurrenceStruct20 => (IsLinearRecurrenceIffPred4 x.2 (φ x.1)).tensorLiouvilleDef_16 :=
    (LinearRecurrenceNatNs8.foldr Computable.snd (h := fun _ t s => Nat.pair 3 (Nat.pair 4
      (Nat.pair (linearRecurrenceDef_212 t).tensorLiouvilleDef_16 (Nat.pair 3 s)))) (s := fun x => (φ x.1).tensorLiouvilleDef_16)
      (LinearRecurrenceNatNs8.computable_eq_lem_40 (.const 3) (LinearRecurrenceNatNs8.computable_eq_lem_40 (.const 4) (LinearRecurrenceNatNs8.computable_eq_lem_40 (h2.comp (LinearRecurrenceNatNs8.computable_eq_lem_10 Computable.snd))
        (LinearRecurrenceNatNs8.computable_eq_lem_40 (.const 3) (LinearRecurrenceNatNs8.snd Computable.snd))))) (hφ.comp Computable.fst)).of_eq fun x => by
      rw [IsLinearRecurrenceIffPred4]
      induction x.2 with
      | nil => rfl
      | cons b l ih => rw [List.foldr_cons, ih]; rfl
  have e (t : LinearRecurrenceStruct20) : (IsLinearRecurrenceEqPred226 t fun i => algebraMap R AlgebraicNumbers (supp_coeff_eq_lem_16 i)) ↔ IsLinearRecurrenceEqPred226 t (supp_coeff_eq_lem_16 (R := R)) := by
    rw [IsLinearRecurrenceEqPred226, IsLinearRecurrenceEqPred226, ← (ComputableInjTypeclass.inj (R := R)).eq_iff]
    simp
  refine (ArtinGaloisNs1542.linear_recurrence_exists_lem_22 (ArtinGaloisNs1542.linear_recurrence_eq_lem_754 (LinearRecurrenceNatNs8.computable_mem_lem_4 (r := fun _ t => IsLinearRecurrenceEqPred226 t fun i => algebraMap R AlgebraicNumbers (supp_coeff_eq_lem_16 i))
    (LinearRecurrenceNatNs8.computable_eq_lem_722 h1 Computable.snd) Computable.snd).to_re
    (polynomial_rings_eq_of_computable_lem h3))).of_eq fun a => ⟨?_, fun k => ?_⟩
  · rintro ⟨L, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ c v
    refine (h a c v).2 ((linear_recurrence_iff_lem_78 _ _ _).1 (linear_recurrence_eq_lem_500 c.Ω _) fun t ht => ?_)
    have o (i : ℕ) : linearRecurrenceDef_4 c.e v (2 * i + 1) = c.e (supp_coeff_eq_lem_16 i) := by
      rw [linearRecurrenceDef_4, if_neg (by omega), show (2 * i + 1) / 2 = i by omega]
    simpa [IsLinearRecurrenceEqPred226, o] using congrArg c.e ((e t).1 (linear_recurrence_eq_lem_486 t ht))
  · obtain ⟨L, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := linear_recurrence_mem_lem_92 fun c v => (h a c v).1 (k c v)
    exact ⟨L, fun t ht => (e t).2 (linear_recurrence_eq_lem_486 t ht), linear_recurrence_eq_lem_500⟩

omit [Primcodable AlgebraicNumbers] [LinearRecurrenceNatNs8.ComputableTypeclass] in
theorem linear_recurrence_exists_lem_116 (ι : Type) [Finite ι] : ∃ (n : ι → ℕ) (l : List (Option ι)),
    ∀ k, l.getD (n k) none = some k := by
  obtain ⟨r, ⟨σ⟩⟩ := Finite.exists_equiv_fin ι
  exact ⟨fun k => σ k, List.ofFn fun j => some (σ.symm j), fun k => by simp⟩

theorem WittSubspaceNs1102.valid [Finite ι] {P : A → ∀ c : MatrixLinearNs730 R, (ι → c.Ω) → Prop} (h : WittSubspaceNs1102 MatrixLinearNs730.e P) :
    REPred fun a => ∀ c x, P a c x := by
  obtain ⟨n, l, hn⟩ := linear_recurrence_exists_lem_116 ι
  refine (h n).valid.of_eq fun a => ⟨fun k c x => ?_, fun k c v => k c _⟩
  simpa only [hn, Option.elim] using k c fun i => (l.getD i none).elim 0 x

theorem WittSubspaceNs1102.lift [Finite ι] [∀ i, IsAlgClosed (Ω i)] {P : A → ∀ i, (ι → Ω i) → Prop} (h : WittSubspaceNs1102 e P) :
    ∃ Q : A → LinearRecurrenceNs142.K.MatrixLinearNs100 R ι, WittSubspaceNs1102 MatrixLinearNs730.e (fun a c x => Q a c.Ω c.e x) ∧ (∀ a, PolynomialRingsNs30 (Q a)) ∧
      ∀ a i x, P a i x ↔ Q a (Ω i) (e i) x := by
  obtain ⟨n, l, hn⟩ := linear_recurrence_exists_lem_116 ι
  obtain ⟨φ, hφ, h⟩ := h n
  refine ⟨fun a _ _ e x => (φ a).MatrixLinearNs622 ∅ ∅ (linearRecurrenceDef_4 e fun i => (l.getD i none).elim 0 x), ?_,
    fun a => ?_, fun a i x => ?_⟩
  · have b : MatrixLinearNs718 MatrixLinearNs730.e fun a (c : MatrixLinearNs730 R) v => (φ a).MatrixLinearNs622 ∅ ∅ (linearRecurrenceDef_4 c.e v) := ⟨φ, hφ, fun _ _ _ => .rfl⟩
    have k : WittSubspaceNs1102 MatrixLinearNs730.e fun a (c : MatrixLinearNs730 R) (x : Option ι → c.Ω) =>
        (φ a).MatrixLinearNs622 ∅ ∅ (linearRecurrenceDef_4 c.e fun i => x (l.getD i none)) := fun m =>
      (b.core_arithmetic_eq_lem_22754 (g := fun y => (l.map m).getD y.2 (m none))
        (LinearRecurrenceNatNs8.computable_eq_lem_20 (.const _) Computable.snd (.const _))).congr fun _ _ _ => by
          simp only [List.getD_map]
    exact k.subst (t := fun o _ _ x => o.elim 0 x) fun o => by
      cases o
      exacts [WittSubspaceNs282.mvpoly_poly_eq_lem_20, WittSubspaceNs282.polynomialRingsDef_42 _]
  · refine ((linear_recurrence_eq_zero_lem_48 (φ a)).subst (RingHom.id R) fun i => (l.getD i none).elim 0 X).congr
      fun _ _ _ e x => iff_of_eq ?_
    congr 2
    funext i
    cases l.getD i none <;> simp
  · simpa only [hn, Option.elim] using h a i fun i => (l.getD i none).elim 0 x

theorem WittSubspaceNs1102.def [Finite ι] {P : A → LinearRecurrenceNs142.K.MatrixLinearNs100 R ι} (h : WittSubspaceNs1102 MatrixLinearNs730.e fun a c x => P a c.Ω c.e x) (a : A) :
    PolynomialRingsNs30 (P a) := by
  obtain ⟨Q, -, h2, h3⟩ := h.lift
  exact (h2 a).congr fun K _ _ e x => (h3 a ⟨K, e⟩ x).symm

variable {K K' : Type} [Field K] [IsAlgClosed K] [Field K'] [IsAlgClosed K'] {ε : AlgebraicNumbers →+* K}

theorem WittSubspaceNs1102.decide [Finite ι] {P : A → (ι → K) → Prop}
    (h : WittSubspaceNs1102 (Ω := fun _ => K) (ArtinGaloisNs1958 ε) fun a _ x => P a x) : ComputablePred fun a => ∀ x, P a x := by
  obtain ⟨Q, h1, h2, h3⟩ := h.lift
  have t (a) (c : MatrixLinearNs730 AlgebraicNumbers) : (∀ x, P a x) ↔ ∀ x, Q a c.Ω c.e x :=
    (forall_congr' (h3 a ⟨⟩)).trans (PolynomialRingsNs30.transfer (P := fun Ω _ e => ∀ x, Q a Ω e x)
      (PolynomialRingsNs30.all (P := fun Ω _ e _ x => Q a Ω e x) ((h2 a).tensor_liouville_eq_of_matrix_lem Sum.inr)) fun _ => by simp)
  refine ComputablePred.computable_iff_re_compl_re'.2 ⟨h1.valid.of_eq fun a =>
    ⟨fun k => (t a ⟨K, ε⟩).2 (k _), fun k c => (t a c).1 k⟩,
    (WittSubspaceNs1102.all (ι := Empty) (P := fun a c _ x => Q a c.Ω c.e x)
      (h1.tensor_liouville_eq_of_matrix_lem Sum.inr)).core_arithmetic_eq_lem_174.valid.of_eq fun a =>
    ⟨fun k m => k ⟨K, ε⟩ Empty.elim ((t a _).1 m), fun k c _ m => k ((t a c).2 m)⟩⟩

theorem WittSubspaceNs1102.linear_recurrence_prop_lem_2 {P : A → Prop}
    (h : WittSubspaceNs1102 (Ω := fun _ => K) (ArtinGaloisNs1958 ε) fun a _ (_ : Empty → K) => P a) : ComputablePred P :=
  (WittSubspaceNs1102.decide (P := fun a _ => P a) h).of_eq fun _ => ⟨fun k => k Empty.elim, fun k _ => k⟩

theorem WittSubspaceNs1102.ideal_prime_eq_zero_lem [Finite ι] (f : K →+* K') {P : A → (ι → K') → Prop}
    (h : WittSubspaceNs1102 (Ω := fun _ => K') (ArtinGaloisNs1958 (f.comp ε)) fun a _ x => P a x) :
    WittSubspaceNs1102 (Ω := fun _ => K) (ArtinGaloisNs1958 ε) fun a _ x => P a fun k => f (x k) := by
  obtain ⟨Q, h1, h2, h3⟩ := h.lift
  exact (h1.pull fun _ : PUnit.{2} => ⟨K, ε⟩).congr fun a i x =>
    ((h2 a).map f ε x).symm.trans (h3 a i _).symm

theorem WittSubspaceNs1102.MatrixLinearNs2798 {P : ∀ (L : Type) [Field L], (MvpolyPolyStruct30 →+* L) → Prop}
    (h : WittSubspaceNs1102 MatrixLinearNs730.e fun (_ : Unit) c (_ : Empty → c.Ω) => P c.Ω c.e)
    (k : P K (ε.comp (algebraMap MvpolyPolyStruct30 AlgebraicNumbers))) : PolynomialRingsNs1106 id fun M : ℕ => M ≠ 0 ∧
      ∀ (L : Type) [Field L] [IsAlgClosed L] (e : MvpolyPolyStruct30 →+* L), (M : L) ≠ 0 → P L e := by
  have : CharZero K := charZero_of_injective_ringHom ε.injective
  refine PolynomialRingsNs1106.linear_recurrence_eq_of_computable_lem ((ArtinGaloisNs1542.linear_recurrence_eq_lem_754 (LinearRecurrenceNatNs8.computable_eq_lem_590 Computable.id (.const 0)).not.to_re
    (((WittSubspaceNs282.polynomial_rings_eq_of_mvpoly_poly_lem_4 Computable.id).eq WittSubspaceNs282.mvpoly_poly_eq_lem_20).core_arithmetic_eq_lem_174.core_arithmetic_eq_lem_240 (h.comp (.const ()))).valid).of_eq fun M =>
      and_congr_right' ⟨fun m L _ _ e => m ⟨L, e⟩ Empty.elim, fun m c _ => m c.Ω c.e⟩) ?_
  have : @Algebra.IsAlgebraic ℤ MvpolyPolyStruct30 _ _ (Ring.toIntAlgebra _) :=
    ⟨fun x => (integralClosure.isIntegral x).isAlgebraic⟩
  exact PolynomialRingsNs30.MatrixLinearNs2798 (WittSubspaceNs1102.def (P := fun _ L _ e _ => P L e) h ())
    (ε.injective.comp Subtype.val_injective) k

theorem ArtinGaloisNs78.polynomial_rings_exists_lem [Finite ι] {Z : (ι → K) → Prop} (h : ArtinGaloisNs78 ε Z) : PolynomialRingsNs1106 id fun X : List AlgebraicNumbers =>
    ∀ σ : RingAut K, (∀ x ∈ X, σ (ε x) = ε x) → ∀ y, Z y → Z fun k => σ (y k) := by
  obtain ⟨n, l, hn⟩ := linear_recurrence_exists_lem_116 ι
  obtain ⟨φ, -, h⟩ := h n
  refine PolynomialRingsNs1106.val ((List.range ((φ ()).tensorLiouvilleDef_16 + 1)).map supp_coeff_eq_lem_16) fun σ k y m => ?_
  have a := h () ⟨⟩ fun i => (l.getD i none).elim 0 y
  have b := h () ⟨⟩ fun i => σ ((l.getD i none).elim 0 y)
  simp only [hn, Option.elim_some] at a b
  refine b.2 ((LinearRecurrenceNs84.linear_recurrence_iff_lem_82 _ fun i hi => ?_).1
    (((abs_eq_lem_470 (φ ())).map (σ : K →+* K) (Int.castRingHom K) _).2 (a.1 m)))
  simp only [linearRecurrenceDef_4]
  split_ifs
  · rfl
  · exact k _ (List.mem_map_of_mem (List.mem_range.2 (by omega)))

end LinearRecurrenceNs142
