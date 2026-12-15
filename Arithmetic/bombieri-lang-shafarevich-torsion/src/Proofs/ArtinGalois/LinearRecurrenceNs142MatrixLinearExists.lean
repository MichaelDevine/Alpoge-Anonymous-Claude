import Proofs.LinearRecurrence.LinearRecurrenceNs142Prime58
import Proofs.ArtinGalois.ArtinGaloisNs2374NatDegLe

namespace LinearRecurrenceNs142

variable {A : Type} [Primcodable A]
  {P Q : A → ∀ (p : ℕ) [Fact p.Prime], (ℕ → PadicAlgCl p) → Prop}

def matrix_linear_exists_lem_20 {Ω : Type} (w : List Ω) (v : ℕ → Ω) (i : ℕ) : Ω := w.getD i (v (i - w.length))

theorem abelian_heights_eq_lem_232 {Ω : Type} (v : ℕ → Ω) : matrix_linear_exists_lem_20 [] v = v := by
  funext i; simp [matrix_linear_exists_lem_20]

theorem abelian_heights_eq_lem_2944 {Ω : Type} (x : Ω) (w : List Ω) (v : ℕ → Ω) :
    matrix_linear_exists_lem_20 (x :: w) v = fun i => Nat.casesOn i x (matrix_linear_exists_lem_20 w v) := by
  funext i; cases i <;> simp [matrix_linear_exists_lem_20]

theorem linear_recurrence_eq_lem_652 {Ω : Type} {w : List Ω} (v : ℕ → Ω) {i : ℕ} (h : i < w.length) :
    matrix_linear_exists_lem_20 w v i = w[i] := by
  simp [matrix_linear_exists_lem_20, h]

theorem abelian_heights_eq_lem_1074 {Ω : Type} {w : List Ω} {n : ℕ} (h : w.length = n) (v : ℕ → Ω) (i : ℕ) :
    matrix_linear_exists_lem_20 w v (n + i) = v i := by
  subst h; simp [matrix_linear_exists_lem_20]

theorem LinearRecurrenceNs10.core_arithmetic_eq_lem_15498 (h : LinearRecurrenceNs10 P) (e : ∀ a p [Fact p.Prime] v, P a p v ↔ Q a p v) :
    LinearRecurrenceNs10 Q := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨φ, hφ, fun a p _ v => (e a p v).symm.trans (h a p v)⟩

theorem LinearRecurrenceNs10.core_arithmetic_eq_lem_174 (h : LinearRecurrenceNs10 P) : LinearRecurrenceNs10 fun a p _ v => ¬ P a p v := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨fun a => .not (φ a), LinearRecurrenceNatNs8.computable_eq_lem_40 (Computable.const 3) hφ,
    fun a p _ v => by simp only [h, LinearRecurrenceNs106.IsSaturated]⟩

theorem LinearRecurrenceNs10.core_arithmetic_eq_lem_264 (h : LinearRecurrenceNs10 P) (h' : LinearRecurrenceNs10 Q) :
    LinearRecurrenceNs10 fun a p _ v => P a p v ∧ Q a p v := by
  obtain ⟨φ, hφ, h⟩ := h
  obtain ⟨ψ, hψ, h'⟩ := h'
  exact ⟨fun a => .and (φ a) (ψ a), LinearRecurrenceNatNs8.computable_eq_lem_40 (Computable.const 4) (LinearRecurrenceNatNs8.computable_eq_lem_40 hφ hψ),
    fun a p _ v => by simp only [h, h', LinearRecurrenceNs106.IsSaturated]⟩

theorem LinearRecurrenceNs10.comp {B : Type} [Primcodable B] (h : LinearRecurrenceNs10 P) {g : B → A}
    (hg : Computable g) {l : B → List ℕ} (hl : Computable l) :
    LinearRecurrenceNs10 fun b p _ v => P (g b) p fun i => v ((l b).getD i 0) := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨fun b => .core_arithmetic_eq_lem_22754 (l b) (φ (g b)),
    LinearRecurrenceNatNs8.computable_eq_lem_40 (Computable.const 6) (LinearRecurrenceNatNs8.computable_eq_lem_40 (LinearRecurrenceNatNs8.computable_eq_lem_12 hl) (hφ.comp hg)),
    fun a p _ v => by simp only [h, LinearRecurrenceNs106.IsSaturated]⟩

theorem LinearRecurrenceNs10.index {B : Type} [Primcodable B] (h : LinearRecurrenceNs10 P) {g : B → A}
    (hg : Computable g) : LinearRecurrenceNs10 fun b p _ v => P (g b) p v := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨fun b => φ (g b), hφ.comp hg, fun a p _ v => h _ p v⟩

theorem LinearRecurrenceNs10.const {q : A → Prop} (hq : ComputablePred q) :
    LinearRecurrenceNs10 fun a _ _ _ => q a := by
  classical
  exact ((LinearRecurrenceNs48.computable_eq_lem_50 hq LinearRecurrenceNs48.mvpoly_poly_eq_lem_20 LinearRecurrenceNs48.mvpoly_poly_eq_lem).eq LinearRecurrenceNs48.mvpoly_poly_eq_lem_20).core_arithmetic_eq_lem_15498 fun a p _ v => by
    by_cases h : q a <;> simp [h]

theorem linear_recurrence_eq_of_prime_lem_2 (p : ℕ) [Fact p.Prime] (n : ℕ) (φ : LinearRecurrenceNs106) (v : ℕ → PadicAlgCl p) :
    (LinearRecurrenceNs106.ex^[n] φ).IsSaturated p v ↔ ∃ w : List (PadicAlgCl p), w.length = n ∧ φ.IsSaturated p (matrix_linear_exists_lem_20 w v) := by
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

theorem LinearRecurrenceNs10.linear_recurrence_eq_of_computable_lem_22 (h : LinearRecurrenceNs10 P) {n : A → ℕ} (hn : Computable n) :
    LinearRecurrenceNs10 fun a p _ v => ∃ w : List (PadicAlgCl p), w.length = n a ∧ P a p (matrix_linear_exists_lem_20 w v) := by
  obtain ⟨φ, hφ, h⟩ := h
  refine ⟨fun a => LinearRecurrenceNs106.ex^[n a] (φ a), (LinearRecurrenceNatNs8.iterate (h := fun _ c => Nat.pair 5 c)
    (LinearRecurrenceNatNs8.computable_eq_lem_40 (Computable.const 5) Computable.snd) hn hφ).of_eq fun a => ?_,
    fun a p _ v => by simp only [h, linear_recurrence_eq_of_prime_lem_2]⟩
  beta_reduce
  induction n a with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, LinearRecurrenceNs106.tensorLiouvilleDef_16]

theorem LinearRecurrenceNs10.linear_recurrence_mem_of_prime_computable_lem {B : Type} [Primcodable B]
    {R : A × B → ∀ (p : ℕ) [Fact p.Prime], (ℕ → PadicAlgCl p) → Prop} (h : LinearRecurrenceNs10 R)
    {l : A → List B} (hl : Computable l) :
    LinearRecurrenceNs10 fun a p _ v => ∀ b ∈ l a, R (a, b) p v := by
  obtain ⟨φ, hφ, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .and (φ (a, b)) s) (.eq (.nat 0) (.nat 0)),
    (LinearRecurrenceNatNs8.foldr hl (h := fun a b s => Nat.pair 4 (Nat.pair (φ (a, b)).tensorLiouvilleDef_16 s))
      (s := fun _ => (LinearRecurrenceNs106.eq (.nat 0) (.nat 0)).tensorLiouvilleDef_16)
      (LinearRecurrenceNatNs8.computable_eq_lem_40 (Computable.const 4) (LinearRecurrenceNatNs8.computable_eq_lem_40
        (hφ.comp (Computable.fst.pair (LinearRecurrenceNatNs8.computable_eq_lem_10 Computable.snd))) (LinearRecurrenceNatNs8.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a p _ v => ?_⟩
  · beta_reduce
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction l a with
    | nil => simp [LinearRecurrenceNs106.IsSaturated]
    | cons b l ih => rw [List.forall_mem_cons, ih, h]; rfl

theorem LinearRecurrenceNs10.core_arithmetic_eq_lem_128 (h : LinearRecurrenceNs10 P) (h' : LinearRecurrenceNs10 Q) :
    LinearRecurrenceNs10 fun a p _ v => P a p v ∨ Q a p v :=
  (h.core_arithmetic_eq_lem_174.core_arithmetic_eq_lem_264 h'.core_arithmetic_eq_lem_174).core_arithmetic_eq_lem_174.core_arithmetic_eq_lem_15498 fun _ _ _ _ => by tauto

theorem LinearRecurrenceNs10.core_arithmetic_eq_lem_240 (h : LinearRecurrenceNs10 P) (h' : LinearRecurrenceNs10 Q) :
    LinearRecurrenceNs10 fun a p _ v => P a p v → Q a p v :=
  (h.core_arithmetic_eq_lem_264 h'.core_arithmetic_eq_lem_174).core_arithmetic_eq_lem_174.core_arithmetic_eq_lem_15498 fun _ _ _ _ => by tauto

theorem LinearRecurrenceNs10.iff (h : LinearRecurrenceNs10 P) (h' : LinearRecurrenceNs10 Q) :
    LinearRecurrenceNs10 fun a p _ v => P a p v ↔ Q a p v :=
  ((h.core_arithmetic_eq_lem_240 h').core_arithmetic_eq_lem_264 (h'.core_arithmetic_eq_lem_240 h)).core_arithmetic_eq_lem_15498 fun _ _ _ _ => by tauto

theorem LinearRecurrenceNs10.artin_galois_eq_of_computable_lem_16 (h : LinearRecurrenceNs10 P) {n : A → ℕ} (hn : Computable n) :
    LinearRecurrenceNs10 fun a p _ v => ∀ w : List (PadicAlgCl p), w.length = n a → P a p (matrix_linear_exists_lem_20 w v) :=
  (h.core_arithmetic_eq_lem_174.linear_recurrence_eq_of_computable_lem_22 hn).core_arithmetic_eq_lem_174.core_arithmetic_eq_lem_15498 fun _ _ _ _ => by simp

theorem LinearRecurrenceNs10.artin_galois_exists_of_computable_lem {B : Type} [Primcodable B] {R : primeDef_58 (A × B)} (h : LinearRecurrenceNs10 R)
    {l : A → List B} (hl : Computable l) : LinearRecurrenceNs10 fun a p _ v => ∃ b ∈ l a, R (a, b) p v :=
  (h.core_arithmetic_eq_lem_174.linear_recurrence_mem_of_prime_computable_lem hl).core_arithmetic_eq_lem_174.core_arithmetic_eq_lem_15498 fun _ _ _ _ => by simp

theorem LinearRecurrenceNs10.core_arithmetic_lt_of_computable_lem {R : primeDef_58 (A × ℕ)} (h : LinearRecurrenceNs10 R) {n : A → ℕ} (hn : Computable n) :
    LinearRecurrenceNs10 fun a p _ v => ∀ i < n a, R (a, i) p v :=
  (h.linear_recurrence_mem_of_prime_computable_lem (LinearRecurrenceNatNs8.computable_eq_lem_14 hn)).core_arithmetic_eq_lem_15498 fun _ _ _ _ => by simp

theorem LinearRecurrenceNs10.core_arithmetic_exists_of_computable_lem_4 {R : primeDef_58 (A × ℕ)} (h : LinearRecurrenceNs10 R) {n : A → ℕ} (hn : Computable n) :
    LinearRecurrenceNs10 fun a p _ v => ∃ i < n a, R (a, i) p v :=
  (h.artin_galois_exists_of_computable_lem (LinearRecurrenceNatNs8.computable_eq_lem_14 hn)).core_arithmetic_eq_lem_15498 fun _ _ _ _ => by simp

theorem LinearRecurrenceNs10.core_arithmetic_eq_lem_23606 {ι : Type} [Finite ι] {R : ι → primeDef_58 A} (h : ∀ i, LinearRecurrenceNs10 (R i)) :
    LinearRecurrenceNs10 fun a p _ v => ∀ i, R i a p v := by
  classical
  have := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, LinearRecurrenceNs10 fun a p _ v => ∀ i ∈ s, R i a p v from
    (this Finset.univ).core_arithmetic_eq_lem_15498 fun _ _ _ _ => by simp
  intro s
  induction s using Finset.induction_on with
  | empty => exact (LinearRecurrenceNs48.mvpoly_poly_eq_lem_20.eq LinearRecurrenceNs48.mvpoly_poly_eq_lem_20).core_arithmetic_eq_lem_15498 fun _ _ _ _ => by simp
  | insert i s _ ih => exact ((h i).core_arithmetic_eq_lem_264 ih).core_arithmetic_eq_lem_15498 fun _ _ _ _ => by simp

theorem LinearRecurrenceNs10.artin_galois_exists_lem_496 {ι : Type} [Finite ι] {R : ι → primeDef_58 A} (h : ∀ i, LinearRecurrenceNs10 (R i)) :
    LinearRecurrenceNs10 fun a p _ v => ∃ i, R i a p v :=
  (LinearRecurrenceNs10.core_arithmetic_eq_lem_23606 fun i => (h i).core_arithmetic_eq_lem_174).core_arithmetic_eq_lem_174.core_arithmetic_eq_lem_15498 fun _ _ _ _ => by simp

section
open Polynomial

noncomputable def IsCoeffDegSumLtPred {Ω : Type} [Field Ω] (n : ℕ) (u : ℕ → Ω) (z : Ω) : Ω :=
  ∑ i ∈ Finset.range n, u i * z ^ i

theorem artin_galois_eq_of_coeff_deg_lem {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] {n : ℕ} {u : ℕ → Ω} {g : F[X]}
    (hg : g.degree < n) (h : ∀ i < n, u i = algebraMap F Ω (g.coeff i)) :
    IsCoeffDegSumLtPred n u = fun z => aeval z g := by
  funext z
  by_cases matrixLinearDef_936 : g = 0
  · subst matrixLinearDef_936
    exact (Finset.sum_eq_zero fun i hi => by simp [h i (Finset.mem_range.1 hi)]).trans
      (map_zero _).symm
  rw [aeval_eq_sum_range' ((natDegree_lt_iff_degree_lt matrixLinearDef_936).2 hg)]
  exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.1 hi), Algebra.smul_def]

theorem LinearRecurrenceNs48.IsCoeffDegSumLtPred {F : LogPlacedTensorCost A} (h : LinearRecurrenceNs48 F) {n : A → ℕ} (hn : Computable n) :
    LinearRecurrenceNs48 fun a p _ v => IsCoeffDegSumLtPred (n a) v (F a p v) :=
  LinearRecurrenceNs48.sum_mem_of_computable_lem ((LinearRecurrenceNs48.polynomialRingsDef_42 Computable.snd).mul ((h.comp Computable.fst).pow Computable.snd)) hn

theorem LinearRecurrenceNs10.deg_lt_of_prime_computable_lem_2 {n : A → ℕ} (hn : Computable n)
    {C : A → ∀ (p : ℕ) [Fact p.Prime], ℕ → PadicAlgCl p → Prop}
    {R : A → ∀ (p : ℕ) [Fact p.Prime], (PadicAlgCl p → PadicAlgCl p) → (ℕ → PadicAlgCl p) → Prop}
    (hC : LinearRecurrenceNs10 fun (x : A × ℕ) p _ v => C x.1 p x.2 (v x.2))
    (hR : LinearRecurrenceNs10 fun a p _ v => R a p (IsCoeffDegSumLtPred (n a) v) fun i => v (n a + i)) :
    LinearRecurrenceNs10 fun a p _ v => ∃ g : ℚ_[p][X], g.degree < n a ∧
      (∀ i < n a, C a p i (algebraMap ℚ_[p] (PadicAlgCl p) (g.coeff i))) ∧
      R a p (fun z => aeval z g) v := by
  refine (((((LinearRecurrenceNs48.polynomialRingsDef_42 Computable.snd).ArtinGaloisStruct12.core_arithmetic_eq_lem_264 hC).core_arithmetic_lt_of_computable_lem hn).core_arithmetic_eq_lem_264 hR).linear_recurrence_eq_of_computable_lem_22 hn).core_arithmetic_eq_lem_15498
    fun a p _ v => ⟨?_, ?_⟩
  · rintro ⟨w, hw, h1, h2⟩
    choose! c hc using fun i hi => (h1 i hi).1
    have matrix_linear_eq_lem_10524 : ∀ i < n a, matrix_linear_exists_lem_20 w v i = algebraMap ℚ_[p] (PadicAlgCl p)
        ((∑ i ∈ Finset.range (n a), monomial i (c i)).coeff i) := fun i hi => by
      simp [coeff_monomial, hi, hc i hi]
    have hd : (∑ i ∈ Finset.range (n a), monomial i (c i)).degree < n a :=
      (degree_lt_iff_coeff_zero _ _).2 fun m hm => by
        simp [coeff_monomial, hm]
    refine ⟨_, hd, fun i hi => matrix_linear_eq_lem_10524 i hi ▸ (h1 i hi).2, ?_⟩
    simpa only [artin_galois_eq_of_coeff_deg_lem hd matrix_linear_eq_lem_10524, abelian_heights_eq_lem_1074 hw] using h2
  · rintro ⟨g, hg, h1, h2⟩
    have hw : ((List.range (n a)).map fun i =>
      algebraMap ℚ_[p] (PadicAlgCl p) (g.coeff i)).length = n a := by simp
    have matrix_linear_eq_lem_10524 : ∀ i < n a, matrix_linear_exists_lem_20 ((List.range (n a)).map fun i =>
        algebraMap ℚ_[p] (PadicAlgCl p) (g.coeff i)) v i =
        algebraMap ℚ_[p] (PadicAlgCl p) (g.coeff i) := fun i hi => by
      rw [linear_recurrence_eq_lem_652 _ (hw.symm ▸ hi)]; simp
    refine ⟨_, hw, fun i hi => ⟨⟨_, (matrix_linear_eq_lem_10524 i hi).symm⟩, (matrix_linear_eq_lem_10524 i hi).symm ▸ h1 i hi⟩, ?_⟩
    simpa only [artin_galois_eq_of_coeff_deg_lem hg matrix_linear_eq_lem_10524, abelian_heights_eq_lem_1074 hw] using h2

theorem LinearRecurrenceNs10.deg_lt_of_prime_computable_lem {n : A → ℕ} (hn : Computable n)
    {R : A → ∀ (p : ℕ) [Fact p.Prime], (PadicAlgCl p → PadicAlgCl p) → (ℕ → PadicAlgCl p) → Prop}
    (hR : LinearRecurrenceNs10 fun a p _ v => R a p (IsCoeffDegSumLtPred (n a) v) fun i => v (n a + i)) :
    LinearRecurrenceNs10 fun a p _ v => ∃ g : ℚ_[p][X], g.degree < n a ∧ R a p (fun z => aeval z g) v :=
  (LinearRecurrenceNs10.deg_lt_of_prime_computable_lem_2 hn (C := fun _ _ _ _ z => z = z)
    ((LinearRecurrenceNs48.polynomialRingsDef_42 Computable.snd).eq (LinearRecurrenceNs48.polynomialRingsDef_42 Computable.snd)) hR).core_arithmetic_eq_lem_15498 fun _ _ _ _ => by simp

end

theorem finrank_abs_exists_lem_2 :
    LinearRecurrenceNs10 fun (a : ℕ × List (ℕ × ℕ)) p _ v =>
      Module.finrank ℚ_[p] (IntermediateField.adjoin ℚ_[p] {z | ∃ x ∈ a.2, z = v x.1}) ≤ a.1 ∧
      ∃ γ ∈ ConvexMeasureConeNs2 (Set.range (algebraMap ℚ_[p] (PadicAlgCl p))), ∀ x ∈ a.2, γ (v x.1) = v x.2 := by
  have h1 := LinearRecurrenceNs10.deg_lt_of_prime_computable_lem (A := ℕ × List (ℕ × ℕ)) Computable.fst
    (R := fun a _ _ f v => f (v 0) = v 0 ^ a.1)
    (((LinearRecurrenceNs48.polynomialRingsDef_42 (by fun_prop)).IsCoeffDegSumLtPred Computable.fst).eq
      ((LinearRecurrenceNs48.polynomialRingsDef_42 (by fun_prop)).pow Computable.fst))
  have h2 := LinearRecurrenceNs10.deg_lt_of_prime_computable_lem (A := ℕ × List (ℕ × ℕ)) (n := fun a => a.1 + 1) (by fun_prop)
    (R := fun a _ _ f v => f (v 0) = 0 ∧ f (v 1) ≠ 0)
    ((((LinearRecurrenceNs48.polynomialRingsDef_42 (by fun_prop)).IsCoeffDegSumLtPred (by fun_prop)).eq LinearRecurrenceNs48.mvpoly_poly_eq_lem_20).core_arithmetic_eq_lem_264
      (((LinearRecurrenceNs48.polynomialRingsDef_42 (by fun_prop)).IsCoeffDegSumLtPred (by fun_prop)).eq LinearRecurrenceNs48.mvpoly_poly_eq_lem_20).core_arithmetic_eq_lem_174)
  have hn : Computable fun a : (ℕ × List (ℕ × ℕ)) × ℕ × ℕ => a.1.1 := LinearRecurrenceNatNs8.computable_eq_lem_10 Computable.fst
  have h3 := LinearRecurrenceNs10.deg_lt_of_prime_computable_lem hn
    (R := fun a _ _ f v => f (v 0) = v (2 + a.2.1) ∧ f (v 1) = v (2 + a.2.2))
    ((((LinearRecurrenceNs48.polynomialRingsDef_42 (LinearRecurrenceNatNs8.add hn (Computable.const 0))).IsCoeffDegSumLtPred hn).eq
        (LinearRecurrenceNs48.polynomialRingsDef_42 (LinearRecurrenceNatNs8.add hn (LinearRecurrenceNatNs8.add (Computable.const 2) (LinearRecurrenceNatNs8.computable_eq_lem_10 Computable.snd))))).core_arithmetic_eq_lem_264
      (((LinearRecurrenceNs48.polynomialRingsDef_42 (LinearRecurrenceNatNs8.add hn (Computable.const 1))).IsCoeffDegSumLtPred hn).eq
        (LinearRecurrenceNs48.polynomialRingsDef_42 (LinearRecurrenceNatNs8.add hn (LinearRecurrenceNatNs8.add (Computable.const 2) (LinearRecurrenceNatNs8.snd Computable.snd))))))
  refine ((h1.core_arithmetic_eq_lem_264 (h2.core_arithmetic_eq_lem_174.core_arithmetic_eq_lem_264 (h3.linear_recurrence_mem_of_prime_computable_lem Computable.snd))).linear_recurrence_eq_of_computable_lem_22 (Computable.const 2)).core_arithmetic_eq_lem_15498
    fun a p _ v => ?_
  rw [ArtinGaloisNs2374.deg_lt_of_finrank_lem a.2 (fun x => v x.1) (fun x => v x.2) a.1]
  constructor
  · rintro ⟨w, hw, h⟩
    exact ⟨matrix_linear_exists_lem_20 w v 0, matrix_linear_exists_lem_20 w v 1, by simpa only [abelian_heights_eq_lem_1074 hw] using h⟩
  · rintro ⟨θ, θ', h⟩
    exact ⟨[θ, θ'], rfl, by simp only [abelian_heights_eq_lem_1074 (w := [θ, θ']) (n := 2) rfl]; exact h⟩

theorem nat_deg_norm_le_lem :
    LinearRecurrenceNs10 fun (a : ℕ × ℕ) p _ v =>
      (minpoly ℚ_[p] (v 0)).natDegree ≤ a.1 ∧ ‖v 0‖ < ‖(2 : PadicAlgCl p)‖ ^ a.2 := by
  have h1 := LinearRecurrenceNs10.deg_lt_of_prime_computable_lem_2 (A := (ℕ × ℕ) × ℕ) Computable.snd
    (C := fun a p _ i c => c = 0 ∨ ¬ ∃ z : ℤ_[p], algebraMap ℚ_[p] (PadicAlgCl p) z =
      2 ^ (a.1.2 * (a.2 - i)) / c)
    (R := fun a _ _ f v => f (v 0) = v 0 ^ a.2)
    (((LinearRecurrenceNs48.polynomialRingsDef_42 Computable.snd).eq LinearRecurrenceNs48.mvpoly_poly_eq_lem_20).core_arithmetic_eq_lem_128
      (((LinearRecurrenceNs48.linear_recurrence_eq_lem_8 2).pow (LinearRecurrenceNatNs8.mul (LinearRecurrenceNatNs8.snd (LinearRecurrenceNatNs8.computable_eq_lem_10 Computable.fst))
        (LinearRecurrenceNatNs8.core_arithmetic_prop_lem_12 (LinearRecurrenceNatNs8.snd Computable.fst) Computable.snd))).core_arithmetic_eq_lem_300 (LinearRecurrenceNs48.polynomialRingsDef_42 Computable.snd)).linear_recurrence_eq_lem_4.core_arithmetic_eq_lem_174)
    (((LinearRecurrenceNs48.polynomialRingsDef_42 (LinearRecurrenceNatNs8.add Computable.snd (Computable.const 0))).IsCoeffDegSumLtPred Computable.snd).eq
      ((LinearRecurrenceNs48.polynomialRingsDef_42 (LinearRecurrenceNatNs8.add Computable.snd (Computable.const 0))).pow Computable.snd))
  refine (h1.core_arithmetic_exists_of_computable_lem_4 (n := fun a => a.1 + 1) (by fun_prop)).core_arithmetic_eq_lem_15498 fun a p _ v => ?_
  rw [ArtinGaloisNs2374.coeff_deg_lt_of_nat_deg_lem _ _ (pow_pos (norm_pos_iff.2 two_ne_zero) _)]
  simp only [ArtinGaloisNs2374.norm_iff_lem_10, ← pow_mul]

theorem LinearRecurrenceNs10.prime_eq_of_computable_lem [Primcodable AlgebraicNumbers] {e : WittSubspaceNs360} (he : EffectiveForm e) (h : LinearRecurrenceNs10 P) :
    ComputablePred fun x : A × ℕ × List AlgebraicNumbers =>
      ∃ _ : Fact x.2.1.Prime, P x.1 x.2.1 fun i => e x.2.1 (x.2.2.getD i 0) := by
  obtain ⟨φ, hφ, h⟩ := h
  refine (LinearRecurrenceNatNs8.computable_eq_lem_722 he.sat (g := fun x : A × ℕ × List AlgebraicNumbers => ((x.2.1, (φ x.1).tensorLiouvilleDef_16), x.2.2))
    (((LinearRecurrenceNatNs8.computable_eq_lem_10 Computable.snd).pair (hφ.comp Computable.fst)).pair (LinearRecurrenceNatNs8.snd Computable.snd))).of_eq
    fun x => ⟨?_, ?_⟩
  · rintro ⟨hp, ψ, e, hs⟩
    exact ⟨hp, (h _ _ _).2 (LinearRecurrenceNs106.abs_lt_lem_328 e ▸ hs)⟩
  · rintro ⟨hp, hs⟩
    exact ⟨hp, _, rfl, (h _ _ _).1 hs⟩

end LinearRecurrenceNs142
