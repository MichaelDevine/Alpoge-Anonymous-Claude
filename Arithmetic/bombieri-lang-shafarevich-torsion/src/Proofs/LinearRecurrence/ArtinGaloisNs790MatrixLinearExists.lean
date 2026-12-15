import Proofs.LinearRecurrence.LinearRecurrenceNatNs8CoreArithmeticExists
import Proofs.CoreArithmetic.CoreArithmeticUnitPart43
import Proofs.PolynomialRings.PolynomialRingsNs410MatrixLinearGen
import Proofs.CoreArithmetic.KCombinatoricsGraphNs470
import Proofs.SchemesCurves.TMatrixLinear666
import Proofs.CoreArithmetic.ArtinGaloisNs790NormEqPred2
import Proofs.CoreArithmetic.CoreArithmeticNs2384PrimeNormExists
import Proofs.PolynomialRings.KPolynomialRingsMem
import Proofs.CombinatoricsGraph.CoreArithmeticNs2794ZmodPrime10
import Proofs.SchemesCurves.TSchemesCurves650
import Proofs.SchemesCurves.SchemesCurvesNs36SuppCoeff
import Proofs.CombinatoricsGraph.KCombinatoricsGraphMem
import Proofs.LinearRecurrence.ArtinGaloisNs790Prime58

namespace ArtinGaloisNs790

variable {A : Type} [Primcodable A] {P Q : A → ∀ (p : ℕ) [Fact p.Prime], (ℕ → PadicAlgCl p) → Prop}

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

theorem LinearRecurrenceNs10.prime_eq_of_computable_lem [Primcodable AlgebraicNumbers] {e : WittSubspaceNs360} (he : LinearRecurrenceNs26 e) (h : LinearRecurrenceNs10 P) :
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

end ArtinGaloisNs790
