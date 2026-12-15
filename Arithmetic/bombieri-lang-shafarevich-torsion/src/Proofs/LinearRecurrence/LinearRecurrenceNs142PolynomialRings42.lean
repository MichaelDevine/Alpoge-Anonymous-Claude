import Proofs.LinearRecurrence.LinearRecurrenceNs142Surj24

set_option linter.unusedSectionVars false

namespace LinearRecurrenceNs142

open LinearRecurrenceNs142.K MvPolynomial

variable [Primcodable AlgebraicNumbers] [LinearRecurrenceNatNs8.ComputableTypeclass] {R : Type} [CommRing R] [Algebra R AlgebraicNumbers] [ComputableInjTypeclass R]
  {I : Type 1} {Ω : I → Type} [∀ i, Field (Ω i)] {e : ∀ i, R →+* Ω i} {A B ι κ : Type}
  [Primcodable A] [Primcodable B]

variable {F G : A → ∀ i, (ι → Ω i) → Ω i} {P Q : A → ∀ i, (ι → Ω i) → Prop}

theorem WittSubspaceNs282.polynomialRingsDef_42 (k : ι) : WittSubspaceNs282 e fun (_ : A) _ x => x k :=
  fun n => SchemesCurvesNs116.polynomialRingsDef_42 (Computable.const (n k))

theorem WittSubspaceNs282.core_arithmetic_eq_lem_216 (h : WittSubspaceNs282 e F) (k : ∀ a i v, F a i v = G a i v) : WittSubspaceNs282 e G :=
  fun n => (h n).core_arithmetic_eq_lem_216 fun _ _ _ => k _ _ _

theorem WittSubspaceNs282.comp (h : WittSubspaceNs282 e F) {g : B → A} (hg : Computable g) : WittSubspaceNs282 e fun b i v => F (g b) i v :=
  fun n => (h n).comp hg

theorem WittSubspaceNs282.IsAbelianHeightsLePred24 {c : A → R} (h : Computable fun a => algebraMap R AlgebraicNumbers (c a)) :
    WittSubspaceNs282 e fun a i (_ : ι → Ω i) => e i (c a) :=
  fun _ => SchemesCurvesNs116.IsAbelianHeightsLePred24 h

theorem WittSubspaceNs282.polynomial_rings_eq_of_mvpoly_poly_lem_4 {n : A → ℕ} (h : Computable n) : WittSubspaceNs282 e fun a i (_ : ι → Ω i) => (n a : Ω i) :=
  fun _ => SchemesCurvesNs116.polynomial_rings_eq_of_mvpoly_poly_lem_4 h

theorem WittSubspaceNs282.int {n : A → ℤ} (h : Computable n) : WittSubspaceNs282 e fun a i (_ : ι → Ω i) => (n a : Ω i) :=
  fun _ => SchemesCurvesNs116.int h

theorem WittSubspaceNs282.mvpoly_poly_eq_lem_20 : WittSubspaceNs282 e fun (_ : A) i (_ : ι → Ω i) => (0 : Ω i) :=
  fun _ => SchemesCurvesNs116.mvpoly_poly_eq_lem_20

theorem WittSubspaceNs282.mvpoly_poly_eq_lem : WittSubspaceNs282 e fun (_ : A) i (_ : ι → Ω i) => (1 : Ω i) :=
  fun _ => SchemesCurvesNs116.mvpoly_poly_eq_lem

theorem WittSubspaceNs282.linear_recurrence_eq_lem_8 (n : ℕ) [n.AtLeastTwo] :
    WittSubspaceNs282 e fun (_ : A) i (_ : ι → Ω i) => (OfNat.ofNat n : Ω i) :=
  fun _ => SchemesCurvesNs116.linear_recurrence_eq_lem_8 _

theorem WittSubspaceNs282.add (h : WittSubspaceNs282 e F) (k : WittSubspaceNs282 e G) : WittSubspaceNs282 e fun a i v => F a i v + G a i v :=
  fun n => (h n).add (k n)

theorem WittSubspaceNs282.mul (h : WittSubspaceNs282 e F) (k : WittSubspaceNs282 e G) : WittSubspaceNs282 e fun a i v => F a i v * G a i v :=
  fun n => (h n).mul (k n)

theorem WittSubspaceNs282.core_arithmetic_prop_lem_12 (h : WittSubspaceNs282 e F) (k : WittSubspaceNs282 e G) : WittSubspaceNs282 e fun a i v => F a i v - G a i v :=
  fun n => (h n).core_arithmetic_prop_lem_12 (k n)

theorem WittSubspaceNs282.core_arithmetic_eq_lem_300 (h : WittSubspaceNs282 e F) (k : WittSubspaceNs282 e G) : WittSubspaceNs282 e fun a i v => F a i v / G a i v :=
  fun n => (h n).core_arithmetic_eq_lem_300 (k n)

theorem WittSubspaceNs282.mvpoly_poly_eq_lem_14 (h : WittSubspaceNs282 e F) : WittSubspaceNs282 e fun a i v => -F a i v :=
  fun n => (h n).mvpoly_poly_eq_lem_14

theorem WittSubspaceNs282.core_arithmetic_eq_lem_90 (h : WittSubspaceNs282 e F) : WittSubspaceNs282 e fun a i v => (F a i v)⁻¹ :=
  fun n => (h n).core_arithmetic_eq_lem_90

theorem WittSubspaceNs282.pow (h : WittSubspaceNs282 e F) {n : A → ℕ} (hn : Computable n) : WittSubspaceNs282 e fun a i v => F a i v ^ n a :=
  fun m => (h m).pow hn

theorem WittSubspaceNs282.computable_eq_lem_50 {q : A → Prop} [DecidablePred q] (hq : ComputablePred q) (h : WittSubspaceNs282 e F) (k : WittSubspaceNs282 e G) :
    WittSubspaceNs282 e fun a i v => if q a then F a i v else G a i v :=
  fun n => SchemesCurvesNs116.computable_eq_lem_50 hq (h n) (k n)

theorem WittSubspaceNs282.linear_recurrence_eq_of_computable_lem_2 {F : A × B → ∀ i, (ι → Ω i) → Ω i} (h : WittSubspaceNs282 e F) {l : A → List B}
    (hl : Computable l) : WittSubspaceNs282 e fun a i v => ((l a).map fun b => F (a, b) i v).sum :=
  fun n => (h n).linear_recurrence_eq_of_computable_lem_2 hl

theorem WittSubspaceNs282.linear_recurrence_eq_of_computable_lem_4 {F : A × B → ∀ i, (ι → Ω i) → Ω i} (h : WittSubspaceNs282 e F) {l : A → List B}
    (hl : Computable l) : WittSubspaceNs282 e fun a i v => ((l a).map fun b => F (a, b) i v).prod :=
  fun n => (h n).linear_recurrence_eq_of_computable_lem_4 hl

theorem WittSubspaceNs282.sum_mem_of_computable_lem {F : A × ℕ → ∀ i, (ι → Ω i) → Ω i} (h : WittSubspaceNs282 e F) {n : A → ℕ}
    (hn : Computable n) : WittSubspaceNs282 e fun a i v => ∑ k ∈ Finset.range (n a), F (a, k) i v :=
  fun m => (h m).sum_mem_of_computable_lem hn

theorem WittSubspaceNs282.prod_mem_of_computable_lem {F : A × ℕ → ∀ i, (ι → Ω i) → Ω i} (h : WittSubspaceNs282 e F) {n : A → ℕ}
    (hn : Computable n) : WittSubspaceNs282 e fun a i v => ∏ k ∈ Finset.range (n a), F (a, k) i v :=
  fun m => (h m).prod_mem_of_computable_lem hn

theorem WittSubspaceNs282.sum_eq_lem_2318 [Fintype κ] {F : κ → A → ∀ i, (ι → Ω i) → Ω i} (h : ∀ k, WittSubspaceNs282 e (F k)) :
    WittSubspaceNs282 e fun a i v => ∑ k, F k a i v :=
  fun n => SchemesCurvesNs116.sum_eq_lem_2318 fun k => h k n

theorem WittSubspaceNs282.prod_eq_lem_138 [Fintype κ] {F : κ → A → ∀ i, (ι → Ω i) → Ω i} (h : ∀ k, WittSubspaceNs282 e (F k)) :
    WittSubspaceNs282 e fun a i v => ∏ k, F k a i v :=
  fun n => SchemesCurvesNs116.prod_eq_lem_138 fun k => h k n

theorem WittSubspaceNs282.eq (h : WittSubspaceNs282 e F) (k : WittSubspaceNs282 e G) : WittSubspaceNs1102 e fun a i v => F a i v = G a i v :=
  fun n => (h n).eq (k n)

theorem WittSubspaceNs1102.congr (h : WittSubspaceNs1102 e P) (k : ∀ a i v, P a i v ↔ Q a i v) : WittSubspaceNs1102 e Q :=
  fun n => (h n).congr fun _ _ _ => k _ _ _

theorem WittSubspaceNs1102.comp (h : WittSubspaceNs1102 e P) {g : B → A} (hg : Computable g) : WittSubspaceNs1102 e fun b i v => P (g b) i v :=
  fun n => (h n).comp hg

theorem WittSubspaceNs1102.abs_eq_lem_28 {q : A → Prop} (hq : ComputablePred q) : WittSubspaceNs1102 e fun a i (_ : ι → Ω i) => q a :=
  fun _ => MatrixLinearNs718.abs_eq_lem_28 hq

theorem WittSubspaceNs1102.matrix_linear_exists_lem_22 (q : Prop) [Decidable q] : WittSubspaceNs1102 e fun (_ : A) i (_ : ι → Ω i) => q :=
  fun _ => MatrixLinearNs718.matrix_linear_exists_lem_22 q

theorem WittSubspaceNs1102.core_arithmetic_eq_lem_174 (h : WittSubspaceNs1102 e P) : WittSubspaceNs1102 e fun a i v => ¬ P a i v :=
  fun n => (h n).core_arithmetic_eq_lem_174

theorem WittSubspaceNs1102.core_arithmetic_eq_lem_264 (h : WittSubspaceNs1102 e P) (k : WittSubspaceNs1102 e Q) : WittSubspaceNs1102 e fun a i v => P a i v ∧ Q a i v :=
  fun n => (h n).core_arithmetic_eq_lem_264 (k n)

theorem WittSubspaceNs1102.core_arithmetic_eq_lem_128 (h : WittSubspaceNs1102 e P) (k : WittSubspaceNs1102 e Q) : WittSubspaceNs1102 e fun a i v => P a i v ∨ Q a i v :=
  fun n => (h n).core_arithmetic_eq_lem_128 (k n)

theorem WittSubspaceNs1102.core_arithmetic_eq_lem_240 (h : WittSubspaceNs1102 e P) (k : WittSubspaceNs1102 e Q) : WittSubspaceNs1102 e fun a i v => P a i v → Q a i v :=
  fun n => (h n).core_arithmetic_eq_lem_240 (k n)

theorem WittSubspaceNs1102.iff (h : WittSubspaceNs1102 e P) (k : WittSubspaceNs1102 e Q) : WittSubspaceNs1102 e fun a i v => P a i v ↔ Q a i v :=
  fun n => (h n).iff (k n)

theorem WittSubspaceNs1102.linear_recurrence_mem_of_prime_computable_lem {P : A × B → ∀ i, (ι → Ω i) → Prop} (h : WittSubspaceNs1102 e P) {l : A → List B}
    (hl : Computable l) : WittSubspaceNs1102 e fun a i v => ∀ b ∈ l a, P (a, b) i v :=
  fun n => (h n).linear_recurrence_mem_of_prime_computable_lem hl

theorem WittSubspaceNs1102.artin_galois_exists_of_computable_lem {P : A × B → ∀ i, (ι → Ω i) → Prop} (h : WittSubspaceNs1102 e P) {l : A → List B}
    (hl : Computable l) : WittSubspaceNs1102 e fun a i v => ∃ b ∈ l a, P (a, b) i v :=
  fun n => (h n).artin_galois_exists_of_computable_lem hl

theorem WittSubspaceNs1102.core_arithmetic_lt_of_computable_lem {P : A × ℕ → ∀ i, (ι → Ω i) → Prop} (h : WittSubspaceNs1102 e P) {n : A → ℕ}
    (hn : Computable n) : WittSubspaceNs1102 e fun a i v => ∀ k < n a, P (a, k) i v :=
  fun m => (h m).core_arithmetic_lt_of_computable_lem hn

theorem WittSubspaceNs1102.core_arithmetic_exists_of_computable_lem_4 {P : A × ℕ → ∀ i, (ι → Ω i) → Prop} (h : WittSubspaceNs1102 e P) {n : A → ℕ}
    (hn : Computable n) : WittSubspaceNs1102 e fun a i v => ∃ k < n a, P (a, k) i v :=
  fun m => (h m).core_arithmetic_exists_of_computable_lem_4 hn

theorem WittSubspaceNs1102.linear_recurrence_eq_lem_338 [Finite κ] {P : κ → A → ∀ i, (ι → Ω i) → Prop} (h : ∀ k, WittSubspaceNs1102 e (P k)) :
    WittSubspaceNs1102 e fun a i v => ∀ k, P k a i v :=
  fun n => MatrixLinearNs718.linear_recurrence_eq_lem_338 fun k => h k n

theorem WittSubspaceNs1102.linear_recurrence_exists_lem_28 [Finite κ] {P : κ → A → ∀ i, (ι → Ω i) → Prop} (h : ∀ k, WittSubspaceNs1102 e (P k)) :
    WittSubspaceNs1102 e fun a i v => ∃ k, P k a i v :=
  fun n => MatrixLinearNs718.linear_recurrence_exists_lem_28 fun k => h k n

theorem WittSubspaceNs1102.ArtinGaloisStruct12 {e : ∀ i, AlgebraicNumbers →+* Ω i} (h : WittSubspaceNs1102 (fun i => (e i).comp (algebraMap R AlgebraicNumbers)) P) : WittSubspaceNs1102 e P :=
  fun n => (h n).ArtinGaloisStruct12

theorem WittSubspaceNs1102.pull {J : Type 1} (h : WittSubspaceNs1102 e P) (s : J → I) :
    WittSubspaceNs1102 (Ω := fun j => Ω (s j)) (fun j => e (s j)) fun a j v => P a (s j) v :=
  fun n => (h n).pull s

theorem WittSubspaceNs282.tensor_liouville_eq_of_matrix_lem (h : WittSubspaceNs282 e F) (s : ι → κ) : WittSubspaceNs282 e fun a i x => F a i fun k => x (s k) :=
  fun n => h fun k => n (s k)

theorem WittSubspaceNs1102.tensor_liouville_eq_of_matrix_lem (h : WittSubspaceNs1102 e P) (s : ι → κ) : WittSubspaceNs1102 e fun a i x => P a i fun k => x (s k) :=
  fun n => h fun k => n (s k)

theorem WittSubspaceNs1102.matrix_linear_exists_lem [Finite ι] (h : WittSubspaceNs1102 e P) {n : A → ι → ℕ} (hn : ∀ k, Computable (n · k)) :
    MatrixLinearNs718 e fun a i v => P a i fun k => v (n a k) := by
  obtain ⟨r, ⟨ε⟩⟩ := Finite.exists_equiv_fin ι
  refine ((h fun k => ε k).core_arithmetic_eq_lem_22754 (g := fun x => (List.ofFn fun j => n x.1 (ε.symm j)).getD x.2 0)
    (LinearRecurrenceNatNs8.computable_eq_lem_20 (Computable.list_ofFn fun j => (hn _).comp Computable.fst) Computable.snd
      (Computable.const 0))).congr fun a i v => ?_
  simp

theorem linear_recurrence_exists_lem_84 {r : ℕ} (ε : κ ≃ Fin r) {Q : A → ∀ i, (ℕ → Ω i) → (κ → Ω i) → Prop}
    (h : MatrixLinearNs718 e fun a i V => Q a i (fun j => V (r + j)) fun k => V (ε k)) :
    MatrixLinearNs718 e fun a i v => ∃ y, Q a i v y := by
  refine (h.linear_recurrence_eq_of_computable_lem_22 (Computable.const r)).congr fun a i v => ⟨?_, ?_⟩
  · rintro ⟨w, hw, q⟩
    simp only [abelian_heights_eq_lem_1074 hw] at q
    exact ⟨_, q⟩
  · rintro ⟨y, q⟩
    have hw : (List.ofFn fun j => y (ε.symm j)).length = r := List.length_ofFn
    refine ⟨_, hw, ?_⟩
    simp only [abelian_heights_eq_lem_1074 hw]
    convert q using 2 with k
    rw [linear_recurrence_eq_lem_652 _ (hw.symm ▸ (ε k).2)]
    simp

theorem WittSubspaceNs1102.ex [Finite κ] {P : A → ∀ i, (ι → Ω i) → (κ → Ω i) → Prop}
    (h : WittSubspaceNs1102 e fun a i (x : ι ⊕ κ → Ω i) => P a i (fun k => x (.inl k)) fun k => x (.inr k)) :
    WittSubspaceNs1102 e fun a i x => ∃ y, P a i x y := by
  obtain ⟨r, ⟨ε⟩⟩ := Finite.exists_equiv_fin κ
  exact fun n => linear_recurrence_exists_lem_84 ε (Q := fun a i v y => P a i (fun k => v (n k)) y)
    (h (Sum.elim (fun k => r + n k) fun k => ε k))

theorem WittSubspaceNs1102.all [Finite κ] {P : A → ∀ i, (ι → Ω i) → (κ → Ω i) → Prop}
    (h : WittSubspaceNs1102 e fun a i (x : ι ⊕ κ → Ω i) => P a i (fun k => x (.inl k)) fun k => x (.inr k)) :
    WittSubspaceNs1102 e fun a i x => ∀ y, P a i x y :=
  (WittSubspaceNs1102.ex (P := fun a i x y => ¬ P a i x y) h.core_arithmetic_eq_lem_174).core_arithmetic_eq_lem_174.congr fun _ _ _ => by simp

theorem WittSubspaceNs1102.linear_recurrence_exists_lem_78 {P : A → ∀ i, (ι → Ω i) → Ω i → Prop}
    (h : WittSubspaceNs1102 e fun a i (x : Option ι → Ω i) => P a i (fun k => x (some k)) (x none)) :
    WittSubspaceNs1102 e fun a i x => ∃ y, P a i x y :=
  (WittSubspaceNs1102.ex (κ := Unit) (P := fun a i x y => P a i x (y ()))
    (h.tensor_liouville_eq_of_matrix_lem fun o => (o.elim (.inr ()) .inl : ι ⊕ Unit))).congr fun _ _ _ =>
      ⟨fun ⟨_, q⟩ => ⟨_, q⟩, fun ⟨y, q⟩ => ⟨fun _ => y, q⟩⟩

theorem WittSubspaceNs1102.linear_recurrence_eq_lem_378 {P : A → ∀ i, (ι → Ω i) → Ω i → Prop}
    (h : WittSubspaceNs1102 e fun a i (x : Option ι → Ω i) => P a i (fun k => x (some k)) (x none)) :
    WittSubspaceNs1102 e fun a i x => ∀ y, P a i x y :=
  (WittSubspaceNs1102.linear_recurrence_exists_lem_78 (P := fun a i x y => ¬ P a i x y) h.core_arithmetic_eq_lem_174).core_arithmetic_eq_lem_174.congr fun _ _ _ => by simp

theorem WittSubspaceNs1102.linear_recurrence_exists_lem_38 {κ' : Type} [Finite κ] [Finite κ']
    {P : A → ∀ i, (ι → Ω i) → (κ → κ' → Ω i) → Prop}
    (h : WittSubspaceNs1102 e fun a i (x : ι ⊕ κ × κ' → Ω i) => P a i (fun k => x (.inl k)) fun k l => x (.inr (k, l))) :
    WittSubspaceNs1102 e fun a i x => ∃ y, P a i x y :=
  (WittSubspaceNs1102.ex (κ := κ × κ') (P := fun a i x y => P a i x fun k l => y (k, l)) h).congr fun _ _ _ =>
    ⟨fun ⟨_, q⟩ => ⟨_, q⟩, fun ⟨y, q⟩ => ⟨fun z => y z.1 z.2, q⟩⟩

theorem WittSubspaceNs1102.linear_recurrence_eq_lem_238 {κ' : Type} [Finite κ] [Finite κ']
    {P : A → ∀ i, (ι → Ω i) → (κ → κ' → Ω i) → Prop}
    (h : WittSubspaceNs1102 e fun a i (x : ι ⊕ κ × κ' → Ω i) => P a i (fun k => x (.inl k)) fun k l => x (.inr (k, l))) :
    WittSubspaceNs1102 e fun a i x => ∀ y, P a i x y :=
  (WittSubspaceNs1102.linear_recurrence_exists_lem_38 (P := fun a i x y => ¬ P a i x y) h.core_arithmetic_eq_lem_174).core_arithmetic_eq_lem_174.congr fun _ _ _ => by simp

theorem WittSubspaceNs1102.subst [Finite ι] (h : WittSubspaceNs1102 e P) {t : ι → A → ∀ i, (κ → Ω i) → Ω i} (ht : ∀ k, WittSubspaceNs282 e (t k)) :
    WittSubspaceNs1102 e fun a i x => P a i fun k => t k a i x :=
  (WittSubspaceNs1102.ex (P := fun a i x y => (∀ k, y k = t k a i x) ∧ P a i y)
    ((WittSubspaceNs1102.linear_recurrence_eq_lem_338 fun k => (WittSubspaceNs282.polynomialRingsDef_42 (Sum.inr k : κ ⊕ ι)).eq ((ht k).tensor_liouville_eq_of_matrix_lem Sum.inl)).core_arithmetic_eq_lem_264
      (h.tensor_liouville_eq_of_matrix_lem Sum.inr))).congr fun _ _ _ =>
    ⟨fun ⟨_, q, p⟩ => (funext q : _ = _) ▸ p, fun p => ⟨_, fun _ => rfl, p⟩⟩

theorem WittSubspaceNs1102.fun [Finite κ] {s t : A → ∀ i, (ι → Ω i) → κ → Ω i} (hs : ∀ k, WittSubspaceNs282 e fun a i x => s a i x k)
    (ht : ∀ k, WittSubspaceNs282 e fun a i x => t a i x k) : WittSubspaceNs1102 e fun a i x => s a i x = t a i x :=
  (WittSubspaceNs1102.linear_recurrence_eq_lem_338 fun k => (hs k).eq (ht k)).congr fun _ _ _ => funext_iff.symm

theorem WittSubspaceNs1102.suppCoeffDef [Finite κ] (s t : κ → ι) :
    WittSubspaceNs1102 e fun (_ : A) _ x => (fun k => x (s k)) = fun k => x (t k) :=
  WittSubspaceNs1102.fun (fun k => WittSubspaceNs282.polynomialRingsDef_42 (s k)) fun k => WittSubspaceNs282.polynomialRingsDef_42 (t k)

theorem WittSubspaceNs1102.matrix_linear_iff_lem_12 [Finite κ] (s : κ → ι) : WittSubspaceNs1102 e fun (_ : A) _ x => (fun k => x (s k)) = 0 :=
  WittSubspaceNs1102.fun (t := fun _ _ _ => 0) (fun k => WittSubspaceNs282.polynomialRingsDef_42 (s k)) fun _ => WittSubspaceNs282.mvpoly_poly_eq_lem_20

theorem WittSubspaceNs1102.polynomial_rings_eq_lem_86 [Finite κ] {s t : A → ∀ i, (ι → Ω i) → κ → Ω i}
    (hs : ∀ k, WittSubspaceNs282 e fun a i x => s a i x k) (ht : ∀ k, WittSubspaceNs282 e fun a i x => t a i x k) :
    WittSubspaceNs1102 e fun a i x => ∃ c : Ω i, s a i x = c • t a i x :=
  WittSubspaceNs1102.linear_recurrence_exists_lem_78 (P := fun a i x c => s a i x = c • t a i x)
    (WittSubspaceNs1102.fun (fun k => (hs k).tensor_liouville_eq_of_matrix_lem some) fun k => (WittSubspaceNs282.polynomialRingsDef_42 none).mul ((ht k).tensor_liouville_eq_of_matrix_lem some))

omit [Primcodable AlgebraicNumbers] [LinearRecurrenceNatNs8.ComputableTypeclass] in
theorem linear_recurrence_exists_of_ncard_lem {T : Type} (d : T) (S : Set T) (n : ℕ) :
    S.encard ≤ n ↔ ∃ W : ℕ → T, ∀ y ∈ S, ∃ j < n, y = W j := by
  constructor
  · intro h
    have f := Set.finite_of_encard_le_coe h
    rw [f.encard_eq_coe_toFinset_card, Nat.cast_le, ← Finset.length_toList] at h
    refine ⟨fun j => f.toFinset.toList.getD j d, fun y hy => ?_⟩
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem (Finset.mem_toList.2 (f.mem_toFinset.2 hy))
    exact ⟨j, hj.trans_le h, e.symm.trans (List.getD_eq_getElem _ _ hj).symm⟩
  · rintro ⟨W, h⟩
    refine (Set.encard_le_encard (t := W '' (Finset.range n : Set ℕ)) fun y hy => ?_).trans
      ((Set.encard_image_le _ _).trans (by rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range]))
    obtain ⟨j, hj, e⟩ := h y hy
    exact ⟨j, by simpa using hj, e.symm⟩

theorem WittSubspaceNs1102.card [Finite ι] [Finite κ] {P : A → ∀ i, (ι → Ω i) → (κ → Ω i) → Prop}
    (h : WittSubspaceNs1102 e fun a i (x : ι ⊕ κ → Ω i) => P a i (fun k => x (.inl k)) fun k => x (.inr k))
    {n : A → ℕ} (hn : Computable n) : WittSubspaceNs1102 e fun a i x => {y | P a i x y}.encard ≤ n a := by
  obtain ⟨r, ⟨ε⟩⟩ := Finite.exists_equiv_fin κ
  intro N
  have h1 : MatrixLinearNs718 e fun a i V => P a i (fun k => V (r + (n a * r + N k))) fun k => V (ε k) :=
    h.matrix_linear_exists_lem (n := fun a => Sum.elim (fun k => r + (n a * r + N k)) fun k => ε k) (by
      rintro (k | k)
      · exact LinearRecurrenceNatNs8.add (Computable.const _) (LinearRecurrenceNatNs8.add (LinearRecurrenceNatNs8.mul hn (Computable.const _))
          (Computable.const _))
      · exact Computable.const _)
  have h2 : MatrixLinearNs718 e fun a i V => ∃ j < n a, ∀ k, V (ε k) = V (r + (j * r + ε k)) :=
    MatrixLinearNs718.core_arithmetic_exists_of_computable_lem_4 (P := fun x i V => ∀ k, V (ε k) = V (r + (x.2 * r + ε k)))
      (MatrixLinearNs718.linear_recurrence_eq_lem_338 fun k => (SchemesCurvesNs116.polynomialRingsDef_42 (Computable.const _)).eq (SchemesCurvesNs116.polynomialRingsDef_42 (LinearRecurrenceNatNs8.add (Computable.const _)
        (LinearRecurrenceNatNs8.add (LinearRecurrenceNatNs8.mul Computable.snd (Computable.const _)) (Computable.const _))))) hn
  have h3 := (linear_recurrence_exists_lem_84 ε (Q := fun a i V y => ¬ (P a i (fun k => V (n a * r + N k)) y →
    ∃ j < n a, ∀ k, y k = V (j * r + ε k))) (h1.core_arithmetic_eq_lem_240 h2).core_arithmetic_eq_lem_174).core_arithmetic_eq_lem_174
  refine (h3.linear_recurrence_eq_of_computable_lem_22 (LinearRecurrenceNatNs8.mul hn (Computable.const r))).congr fun a i v => ?_
  refine Iff.trans ?_ (linear_recurrence_exists_of_ncard_lem 0 _ _).symm
  simp only [not_exists, not_not]
  constructor
  · rintro ⟨w, hw, q⟩
    simp only [abelian_heights_eq_lem_1074 hw] at q
    exact ⟨fun j k => matrix_linear_exists_lem_20 w v (j * r + ε k), fun y hy => (q y hy).imp fun j p => ⟨p.1, funext p.2⟩⟩
  · rintro ⟨W, q⟩
    let w := (List.range (n a * r)).map fun m =>
      if c : m % r < r then W (m / r) (ε.symm ⟨_, c⟩) else 0
    have hw : w.length = n a * r := by simp [w]
    refine ⟨w, hw, fun y hy => ?_⟩
    simp only [abelian_heights_eq_lem_1074 hw] at hy
    refine (q y hy).imp fun j p => ⟨p.1, fun k => ?_⟩
    have l := (ε k).2
    have m1 : (j * r + ε k) % r = ε k := by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt l]
    have log_sum_prod_exists_lem : (j * r + ε k) / r = j := by
      rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt l, zero_add]
    rw [p.2, linear_recurrence_eq_lem_652 _ (by rw [hw]; nlinarith [p.1])]
    simp [w, m1, log_sum_prod_exists_lem]

macro "tmn" : tactic => `(tactic| repeat' first
  | assumption | exact WittSubspaceNs282.polynomialRingsDef_42 _ | exact WittSubspaceNs282.mvpoly_poly_eq_lem_20 | exact WittSubspaceNs282.mvpoly_poly_eq_lem | exact WittSubspaceNs282.linear_recurrence_eq_lem_8 _
  | refine WittSubspaceNs282.add ?_ ?_ | refine WittSubspaceNs282.core_arithmetic_prop_lem_12 ?_ ?_ | refine WittSubspaceNs282.mul ?_ ?_ | refine WittSubspaceNs282.core_arithmetic_eq_lem_300 ?_ ?_
  | refine WittSubspaceNs282.mvpoly_poly_eq_lem_14 ?_ | refine WittSubspaceNs282.core_arithmetic_eq_lem_90 ?_ | refine WittSubspaceNs282.pow ?_ (Computable.const _)
  | refine WittSubspaceNs282.sum_eq_lem_2318 fun _ => ?_ | refine WittSubspaceNs282.prod_eq_lem_138 fun _ => ?_)

macro "tac_step_36" : tactic => `(tactic| repeat' first
  | assumption | exact WittSubspaceNs1102.suppCoeffDef _ _ | exact WittSubspaceNs1102.matrix_linear_iff_lem_12 _
  | refine WittSubspaceNs1102.core_arithmetic_eq_lem_174 ?_ | refine WittSubspaceNs1102.core_arithmetic_eq_lem_264 ?_ ?_ | refine WittSubspaceNs1102.core_arithmetic_eq_lem_128 ?_ ?_ | refine WittSubspaceNs1102.iff ?_ ?_
  | refine WittSubspaceNs1102.core_arithmetic_eq_lem_240 ?_ ?_ | refine WittSubspaceNs1102.linear_recurrence_eq_lem_378 ?_ | refine WittSubspaceNs1102.linear_recurrence_exists_lem_78 ?_ | refine WittSubspaceNs1102.linear_recurrence_eq_lem_238 ?_
  | refine WittSubspaceNs1102.linear_recurrence_exists_lem_38 ?_ | refine WittSubspaceNs1102.all ?_ | refine WittSubspaceNs1102.ex ?_
  | refine WittSubspaceNs1102.linear_recurrence_eq_lem_338 fun _ => ?_ | refine WittSubspaceNs1102.linear_recurrence_exists_lem_28 fun _ => ?_ | exact WittSubspaceNs1102.matrix_linear_exists_lem_22 _)

example : WittSubspaceNs1102 e fun (_ : A) i (x : Fin 2 → Ω i) => ∀ y : Fin 2 → Ω i, y ≠ 0 → ∃ z : Fin 2 → Ω i,
    ∀ k : Fin 3, z = y ∨ (fun j => x j) = z ∧ k = 0 := by
  tac_step_36

end LinearRecurrenceNs142
