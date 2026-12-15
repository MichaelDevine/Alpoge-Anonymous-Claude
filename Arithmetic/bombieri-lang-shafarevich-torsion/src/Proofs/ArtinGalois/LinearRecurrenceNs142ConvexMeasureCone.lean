import Proofs.LinearRecurrence.ArtinGaloisNs1542ComputableIff18

namespace LinearRecurrenceNs142

open Height Polynomial

section
variable {Ω : Type} [Field Ω]

def ConvexMeasureConeNs2 (S : Set Ω) : Subgroup (RingAut Ω) where
  carrier := {g | ∀ z ∈ S, g z = z}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb z hz := by
    show a (b z) = z
    rw [hb z hz, ha z hz]
  inv_mem' {a} ha z hz := by
    show a.symm z = z
    rw [RingEquiv.symm_apply_eq, ha z hz]

end

abbrev AlgebraicNumbers := AlgebraicClosure ℚ

abbrev AlgClosureLoc10 := IntermediateField ℚ AlgebraicNumbers

noncomputable abbrev CoreArithmeticNs92 (k : AlgClosureLoc10) := ConvexMeasureConeNs2 (k : Set AlgebraicNumbers)

def IsNormAbsPrimeLePred {p : ℕ} [Fact p.Prime] (e : AlgebraicNumbers →+* PadicAlgCl p) (q : ℕ) (g : RingAut AlgebraicNumbers) : Prop :=
  ∀ z, ‖e z‖ ≤ 1 → ‖e (g z - z ^ q)‖ < 1

inductive LinearRecurrenceNs8
  | var (i : ℕ)
  | nat (n : ℕ)
  | add (a b : LinearRecurrenceNs8)
  | mul (a b : LinearRecurrenceNs8)
  | neg (a : LinearRecurrenceNs8)
  | inv (a : LinearRecurrenceNs8)

inductive LinearRecurrenceNs106
  | eq (a b : LinearRecurrenceNs8)
  | base (a : LinearRecurrenceNs8)
  | int (a : LinearRecurrenceNs8)
  | not (φ : LinearRecurrenceNs106)
  | and (φ ψ : LinearRecurrenceNs106)
  | ex (φ : LinearRecurrenceNs106)
  | core_arithmetic_eq_lem_22754 (l : List ℕ) (φ : LinearRecurrenceNs106)

def LinearRecurrenceNs8.tensorLiouvilleDef_16 : LinearRecurrenceNs8 → ℕ
  | var i => Nat.pair 0 i
  | nat n => Nat.pair 1 n
  | add a b => Nat.pair 2 (Nat.pair a.tensorLiouvilleDef_16 b.tensorLiouvilleDef_16)
  | mul a b => Nat.pair 3 (Nat.pair a.tensorLiouvilleDef_16 b.tensorLiouvilleDef_16)
  | neg a => Nat.pair 4 a.tensorLiouvilleDef_16
  | inv a => Nat.pair 5 a.tensorLiouvilleDef_16

def LinearRecurrenceNs106.tensorLiouvilleDef_16 : LinearRecurrenceNs106 → ℕ
  | eq a b => Nat.pair 0 (Nat.pair a.tensorLiouvilleDef_16 b.tensorLiouvilleDef_16)
  | base a => Nat.pair 1 a.tensorLiouvilleDef_16
  | int a => Nat.pair 2 a.tensorLiouvilleDef_16
  | not φ => Nat.pair 3 φ.tensorLiouvilleDef_16
  | and φ ψ => Nat.pair 4 (Nat.pair φ.tensorLiouvilleDef_16 ψ.tensorLiouvilleDef_16)
  | ex φ => Nat.pair 5 φ.tensorLiouvilleDef_16
  | core_arithmetic_eq_lem_22754 l φ => Nat.pair 6 (Nat.pair (Encodable.encode l) φ.tensorLiouvilleDef_16)

def LinearRecurrenceNs8.eval {Ω : Type} [Field Ω] (v : ℕ → Ω) : LinearRecurrenceNs8 → Ω
  | var i => v i
  | nat n => n
  | add a b => a.eval v + b.eval v
  | mul a b => a.eval v * b.eval v
  | neg a => -a.eval v
  | inv a => (a.eval v)⁻¹

def LinearRecurrenceNs106.IsSaturated (p : ℕ) [Fact p.Prime] : LinearRecurrenceNs106 → (ℕ → PadicAlgCl p) → Prop
  | eq a b, v => a.eval v = b.eval v
  | base a, v => ∃ x : ℚ_[p], algebraMap ℚ_[p] (PadicAlgCl p) x = a.eval v
  | int a, v => ∃ x : ℤ_[p], algebraMap ℚ_[p] (PadicAlgCl p) x = a.eval v
  | not φ, v => ¬ φ.IsSaturated p v
  | and φ ψ, v => φ.IsSaturated p v ∧ ψ.IsSaturated p v
  | ex φ, v => ∃ x, φ.IsSaturated p fun i => Nat.casesOn i x v
  | core_arithmetic_eq_lem_22754 l φ, v => φ.IsSaturated p fun i => v (l.getD i 0)

abbrev WittSubspaceNs360 := ∀ (p : ℕ) [Fact p.Prime], AlgebraicNumbers →+* PadicAlgCl p

structure EffectiveForm [Primcodable AlgebraicNumbers] (e : WittSubspaceNs360) : Prop where
  add : Computable₂ fun a b : AlgebraicNumbers => a + b
  mul : Computable₂ fun a b : AlgebraicNumbers => a * b
  conj : ComputablePred fun x : List AlgebraicNumbers × List AlgebraicNumbers => ∃ g : RingAut AlgebraicNumbers, x.1.map g = x.2
  sat : ComputablePred fun x : (ℕ × ℕ) × List AlgebraicNumbers => ∃ (_ : Fact x.1.1.Prime) (φ : LinearRecurrenceNs106),
    φ.tensorLiouvilleDef_16 = x.1.2 ∧ φ.IsSaturated x.1.1 fun i => e x.1.1 (x.2.getD i 0)

def CoreArithmeticNs1004 (b : ℕ) : Set AlgebraicNumbers :=
  {z | ∃ g : ℤ[X], g ≠ 0 ∧ g.natDegree ≤ b ∧ (∀ i, (g.coeff i).natAbs ≤ b) ∧ aeval z g = 0}

noncomputable abbrev gen (α : AlgebraicNumbers) : AlgClosureLoc10 := IntermediateField.adjoin ℚ {α}

instance (α : AlgebraicNumbers) : NumberField (gen α) where
  to_finiteDimensional :=
    IntermediateField.adjoin.finiteDimensional ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic α).isIntegral

def LinearRecurrenceNs10 {A : Type} [Primcodable A]
    (P : A → ∀ (p : ℕ) [Fact p.Prime], (ℕ → PadicAlgCl p) → Prop) : Prop :=
  ∃ φ : A → LinearRecurrenceNs106, Computable (fun a => (φ a).tensorLiouvilleDef_16) ∧
    ∀ (a : A) (p : ℕ) [Fact p.Prime] (v : ℕ → PadicAlgCl p), P a p v ↔ (φ a).IsSaturated p v

end LinearRecurrenceNs142

namespace LinearRecurrenceNs142.LinearRecurrenceNatNs8

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem core_arithmetic_exists_lem_312 {r : α → β → Prop} (hr : ComputablePred fun x : α × β => r x.1 x.2)
    (h : ∀ a, ∃ b, r a b) : ∃ f : α → β, Computable f ∧ ∀ a, r a (f a) := by
  classical
  let P : α → ℕ → Prop := fun a n => ∃ b ∈ (Encodable.decode n : Option β).toList, r a b
  have hP : ComputablePred fun x : α × ℕ => P x.1 x.2 :=
    computable_exists_lem_16 (r := fun (x : α × ℕ) b => r x.1 b) (computable_eq_lem_722 hr (g := fun y : (α × ℕ) × β => (y.1.1, y.2))
      (by fun_prop))
      (Primrec.optionToList.to_comp.comp (Computable.decode.comp Computable.snd))
  have ex : ∀ a, ∃ n, P a n := fun a => by
    obtain ⟨b, hb⟩ := h a
    exact ⟨Encodable.encode b, b, by simp, hb⟩
  choose f h1 h2 using fun a => Nat.find_spec (ex a)
  refine ⟨f, Computable.option_some_iff.1
    ((Computable.decode.comp (Computable.find hP ex)).of_eq fun a => ?_), h2⟩
  simpa using h1 a

class ComputableTypeclass [Primcodable AlgebraicNumbers] : Prop where
  add : Computable₂ fun a b : AlgebraicNumbers => a + b
  mul : Computable₂ fun a b : AlgebraicNumbers => a * b

variable [Primcodable AlgebraicNumbers]

theorem _root_.LinearRecurrenceNs142.EffectiveForm.computable_eq_lem_950 {e : WittSubspaceNs360} (he : EffectiveForm e) : ComputableTypeclass := ⟨he.add, he.mul⟩

variable [ComputableTypeclass] {f g : α → AlgebraicNumbers}

@[fun_prop] theorem card_prod_mem_lem_50 (hf : Computable f) (hg : Computable g) : Computable fun a => f a + g a :=
  ComputableTypeclass.add.comp hf hg

@[fun_prop] theorem witt_subspace_eq_lem_1118 (hf : Computable f) (hg : Computable g) : Computable fun a => f a * g a :=
  ComputableTypeclass.mul.comp hf hg

@[fun_prop] theorem witt_subspace_eq_lem_3452 (hf : Computable f) : Computable fun a => -f a :=
  (witt_subspace_eq_lem_1118 (const (-1)) hf).of_eq fun _ => by simp

@[fun_prop] theorem computable_eq_lem_650 (hf : Computable f) (hg : Computable g) : Computable fun a => f a - g a :=
  (card_prod_mem_lem_50 hf (witt_subspace_eq_lem_3452 hg)).of_eq fun _ => by ring

@[fun_prop] theorem abs_eq_lem_636 (hf : Computable f) : Computable fun a => (f a)⁻¹ := by
  obtain ⟨i, h1, h2⟩ := core_arithmetic_exists_lem_312 (r := fun a b : AlgebraicNumbers => a * b = 1 ∨ a = 0 ∧ b = 0)
    (computable_eq_lem_870 (computable_eq_lem_590 (by fun_prop) (by fun_prop))
      (computable_eq_lem_1214 (computable_eq_lem_590 (by fun_prop) (by fun_prop)) (computable_eq_lem_590 (by fun_prop) (by fun_prop))))
    fun a => ⟨a⁻¹, by by_cases h : a = 0 <;> simp [h]⟩
  refine (h1.comp hf).of_eq fun a => ?_
  rcases h2 (f a) with h | h
  · exact eq_inv_of_mul_eq_one_right h
  · rw [h.2, h.1, inv_zero]

@[fun_prop] theorem computable_eq_lem_942 (hf : Computable f) (hg : Computable g) : Computable fun a => f a / g a :=
  (witt_subspace_eq_lem_1118 hf (abs_eq_lem_636 hg)).of_eq fun _ => (div_eq_mul_inv _ _).symm

@[fun_prop] theorem card_sum_mem_lem_40 (hf : Computable f) {n : α → ℕ} (hn : Computable n) :
    Computable fun a => f a ^ n a :=
  (iterate (h := fun a x => f a * x) (by fun_prop) hn (const 1)).of_eq fun a => by simp

@[fun_prop] theorem computable_eq_lem_1092 {n : α → ℕ} (hn : Computable n) : Computable fun a => (n a : AlgebraicNumbers) :=
  (iterate (h := fun _ (x : AlgebraicNumbers) => 1 + x) (by fun_prop) hn (const 0)).of_eq fun a => by simp

@[fun_prop] theorem computable_eq_lem_70 {n : α → ℤ} (hn : Computable n) : Computable fun a => (n a : AlgebraicNumbers) :=
  (computable_eq_lem_650 (computable_eq_lem_1092 (computable_eq_lem_8 hn)) (computable_eq_lem_1092 (computable_eq_lem_8 (computable_eq_lem_508 hn)))).of_eq fun a => by
    have := congrArg (Int.cast : ℤ → AlgebraicNumbers) (Int.toNat_sub_toNat_neg (n a))
    rwa [Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at this

@[fun_prop] theorem matrix_det_card_mem_lem_4 {l : α → List AlgebraicNumbers} (hl : Computable l) : Computable fun a => (l a).sum :=
  (foldr hl (h := fun _ b s => b + s) (s := fun _ => 0) (by fun_prop) (by fun_prop)).of_eq
    fun a => by induction l a <;> simp [*]

@[fun_prop] theorem card_abs_prod_mem_lem {l : α → List AlgebraicNumbers} (hl : Computable l) : Computable fun a => (l a).prod :=
  (foldr hl (h := fun _ b s => b * s) (s := fun _ => 1) (by fun_prop) (by fun_prop)).of_eq
    fun a => by induction l a <;> simp [*]

open Classical in
noncomputable def tensor_liouville_prop_lem_132 (IsSchemesCurvesNeZeroPred10 ws : List AlgebraicNumbers) (z : AlgebraicNumbers) : AlgebraicNumbers := ws.getD (IsSchemesCurvesNeZeroPred10.idxOf z) 0

omit [ComputableTypeclass] in
@[fun_prop] theorem computable_eq_lem_1134 {IsSchemesCurvesNeZeroPred10 ws : α → List AlgebraicNumbers} (hz : Computable IsSchemesCurvesNeZeroPred10) (hw : Computable ws)
    (hf : Computable f) : Computable fun a => tensor_liouville_prop_lem_132 (IsSchemesCurvesNeZeroPred10 a) (ws a) (f a) := by
  classical
  exact computable_eq_lem_20 hw (by convert computable_eq_lem_32 hz hf) (const 0)

omit [Primcodable AlgebraicNumbers] [ComputableTypeclass] in
theorem artin_galois_eq_lem_2212 {IsSchemesCurvesNeZeroPred10 : List AlgebraicNumbers} (σ : AlgebraicNumbers → AlgebraicNumbers) {z : AlgebraicNumbers} (h : z ∈ IsSchemesCurvesNeZeroPred10) :
    tensor_liouville_prop_lem_132 IsSchemesCurvesNeZeroPred10 (IsSchemesCurvesNeZeroPred10.map σ) z = σ z := by
  classical
  have := List.idxOf_lt_length_iff.2 h
  unfold tensor_liouville_prop_lem_132
  rw [List.getD_eq_getElem _ _ (by simpa using this)]
  simp

omit [Primcodable AlgebraicNumbers] [ComputableTypeclass] in
theorem polynomial_rings_eq_lem_1838 {p : ℕ} [Fact p.Prime] (e e' : AlgebraicNumbers →+* PadicAlgCl p) :
    ∃ σ : RingAut AlgebraicNumbers, e' = e.comp (σ : AlgebraicNumbers →+* AlgebraicNumbers) := by
  have : IsAlgClosure ℚ AlgebraicNumbers := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ AlgebraicNumbers := IsAlgClosure.isGalois ℚ AlgebraicNumbers
  let _ : Algebra AlgebraicNumbers (PadicAlgCl p) := e.toAlgebra
  have : IsScalarTower ℚ AlgebraicNumbers (PadicAlgCl p) :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let φ : AlgebraicNumbers →ₐ[ℚ] PadicAlgCl p := e'.toRatAlgHom
  exact ⟨(φ.restrictNormal' AlgebraicNumbers).toRingEquiv, RingHom.ext fun z =>
    (φ.restrictNormal_commutes AlgebraicNumbers z).symm⟩

omit [Primcodable AlgebraicNumbers] [ComputableTypeclass] in
theorem abs_iff_lem_164 {α : AlgebraicNumbers} {g : RingAut AlgebraicNumbers} : g ∈ CoreArithmeticNs92 (gen α) ↔ g α = α := by
  refine ⟨fun h => h α (IntermediateField.mem_adjoin_simple_self ℚ α), fun h z hz => ?_⟩
  induction hz using IntermediateField.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.1 hx, h]
  | algebraMap x => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

omit [Primcodable AlgebraicNumbers] [ComputableTypeclass] in
theorem artin_galois_mem_lem_1138 {a b : ℕ} (h : a ≤ b) : CoreArithmeticNs1004 a ⊆ CoreArithmeticNs1004 b :=
  fun _ ⟨g, h0, h1, h2, h3⟩ => ⟨g, h0, h1.trans h, fun i => (h2 i).trans h, h3⟩

omit [Primcodable AlgebraicNumbers] [ComputableTypeclass] in
theorem artin_galois_mem_lem_904 {b : ℕ} {z : AlgebraicNumbers} (σ : RingAut AlgebraicNumbers) (h : z ∈ CoreArithmeticNs1004 b) : σ z ∈ CoreArithmeticNs1004 b := by
  obtain ⟨g, h0, h1, h2, h3⟩ := h
  refine ⟨g, h0, h1, h2, ?_⟩
  have := Polynomial.hom_eval₂ g (algebraMap ℤ AlgebraicNumbers) (σ : AlgebraicNumbers →+* AlgebraicNumbers) z
  rw [← Polynomial.aeval_def, h3, map_zero, RingHom.ext_int (RingHom.comp _ _) (algebraMap ℤ AlgebraicNumbers)]
    at this
  exact this.symm

omit [Primcodable AlgebraicNumbers] [ComputableTypeclass] in
theorem nat_deg_le_of_prime_lem {b p : ℕ} [Fact p.Prime] (e : AlgebraicNumbers →+* PadicAlgCl p) {z : AlgebraicNumbers}
    (h : z ∈ CoreArithmeticNs1004 b) : (minpoly ℚ_[p] (e z)).natDegree ≤ b := by
  obtain ⟨g, h0, h1, -, h3⟩ := h
  have h4 : g.map (algebraMap ℤ ℚ_[p]) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ_[p]).injective_int).2 h0
  have h5 : Polynomial.aeval (e z) (g.map (algebraMap ℤ ℚ_[p])) = 0 := by
    have := Polynomial.hom_eval₂ g (algebraMap ℤ AlgebraicNumbers) e z
    rw [← Polynomial.aeval_def, h3, map_zero] at this
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, this]
    congr 1
    exact RingHom.ext_int _ _
  exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ h5) h4).trans
    (Polynomial.natDegree_map_le.trans h1)

end LinearRecurrenceNs142.LinearRecurrenceNatNs8

namespace LinearRecurrenceNs142

def IsPrimeComputableExistsPred : Prop :=
  ComputablePred fun x : ℕ × ℕ => ∃ (_ : Fact x.1.Prime) (φ : LinearRecurrenceNs106),
    φ.tensorLiouvilleDef_16 = x.2 ∧ φ.IsSaturated x.1 fun _ => 0

def IsComputableExistsPred4 [Primcodable AlgebraicNumbers] : Prop :=
  ComputablePred fun x : List AlgebraicNumbers × List AlgebraicNumbers => ∃ g : RingAut AlgebraicNumbers, x.1.map g = x.2

def IsPrimeComputableExistsPred4 [Primcodable AlgebraicNumbers] (e : WittSubspaceNs360) : Prop :=
  ComputablePred fun x : (ℕ × ℕ) × List AlgebraicNumbers => ∃ (_ : Fact x.1.1.Prime) (φ : LinearRecurrenceNs106),
    φ.tensorLiouvilleDef_16 = x.1.2 ∧ φ.IsSaturated x.1.1 fun i => e x.1.1 (x.2.getD i 0)

def IsPolyPrimeComputableExistsPred [Primcodable AlgebraicNumbers] (e : WittSubspaceNs360) : Prop :=
  ComputablePred fun x : (ℕ × ℕ) × List AlgebraicNumbers × List AlgebraicNumbers => ∃ (_ : Fact x.1.1.Prime)
    (g : RingAut AlgebraicNumbers), IsNormAbsPrimeLePred (e x.1.1) x.1.2 g ∧ x.2.1.map g = x.2.2

end LinearRecurrenceNs142

namespace LinearRecurrenceNs142

open Polynomial

def LinearRecurrenceNs106.MatrixLinearNs622 {Ω : Type} [Field Ω] (P O : Set Ω) : LinearRecurrenceNs106 → (ℕ → Ω) → Prop
  | eq a b, v => a.eval v = b.eval v
  | base a, v => a.eval v ∈ P
  | int a, v => a.eval v ∈ O
  | not φ, v => ¬ φ.MatrixLinearNs622 P O v
  | and φ ψ, v => φ.MatrixLinearNs622 P O v ∧ ψ.MatrixLinearNs622 P O v
  | ex φ, v => ∃ x, φ.MatrixLinearNs622 P O fun i => Nat.casesOn i x v
  | core_arithmetic_eq_lem_22754 l φ, v => φ.MatrixLinearNs622 P O fun i => v (l.getD i 0)

section
variable {K K' : Type} [Field K] [Field K']

structure CoeffValStruct2 (p : ℕ) (O : ValuationSubring K) : Prop where
  char : CharZero K
  proper : (p : K)⁻¹ ∉ O
  residue : ∀ x ∈ O, ∃ a : ℕ, a < p ∧ ∃ y ∈ O, x = (a : K) + p * y
  group : ∀ n : ℕ, ∀ x : K, ∃ i ≤ n, ∃ y : K,
    O.valuation x = O.valuation ((p : K) ^ i * y ^ (n + 1))
  root : ∀ f : K[X], (∀ i, f.coeff i ∈ O) → O.valuation (f.coeff 0) < 1 →
    O.valuation (f.coeff 1) = 1 → ∃ b, O.valuation b < 1 ∧ f.eval b = 0

def CombinatoricsGraphNs340 (O : ValuationSubring K) : Prop :=
  ∀ (g h : ℕ → K[X]) (n : ℕ → ℕ) (c : ℕ → K),
    (∀ m, ∃ x, ∀ i < m, O.valuation ((g i).eval x) < O.valuation ((h i).eval x) ∧
      ∃ y, y ^ n i = c i * x) →
    ∃ x, ∀ i, O.valuation ((g i).eval x) < O.valuation ((h i).eval x) ∧ ∃ y, y ^ n i = c i * x

structure ComplexAnalyticAnalysisNs (O : ValuationSubring K) (O' : ValuationSubring K') {k : Type} [Field k]
    (f : k →+* K) (f' : k →+* K') : Prop where
  int : ∀ x, f x ∈ O ↔ f' x ∈ O'
  pow : ∀ (n : ℕ) x, (∃ y, y ^ n = f x) ↔ ∃ y, y ^ n = f' x

end

variable {Ω : Type} [Field Ω]

def IsModel (p : ℕ) (P O : Set Ω) : Prop :=
  IsAlgClosed Ω ∧ ∃ (P' : Subfield Ω) (O' : ValuationSubring P'),
    P = P' ∧ O = Subtype.val '' (O' : Set P') ∧ CoeffValStruct2 p O'

def IsMatrixExpNormExistsPred10 (p : ℕ) (P O : Set Ω) : Prop :=
  IsAlgClosed Ω ∧ ∃ (P' : Subfield Ω) (O' : ValuationSubring P'),
    P = P' ∧ O = Subtype.val '' (O' : Set P') ∧ CoeffValStruct2 p O' ∧ CombinatoricsGraphNs340 O' ∧
      ∀ a : ℕ → Ω, ∃ x : Ω, Transcendental (Subfield.closure (P ∪ Set.range a)) x

end LinearRecurrenceNs142

namespace LinearRecurrenceNs142.ArtinGaloisNs1542

open LinearRecurrenceNatNs8

macro "tac_step_14" : tactic => `(tactic| repeat' first
  | (with_reducible show Computable _); fun_prop
  | with_reducible first
    | assumption
    | refine computable_eq_lem_1214 ?_ ?_ | refine computable_eq_lem_870 ?_ ?_ | refine computable_iff_lem_34 ?_ ?_ | refine computable_mem_lem_4 ?_ ?_
    | refine computable_exists_lem_16 ?_ ?_ | refine ComputablePred.not ?_ | refine computable_iff_lem_10 ?_ ?_ | refine computable_mem_lem ?_ ?_
    | refine computable_le_lem_16 ?_ ?_ | refine computable_lt_lem_8 ?_ ?_ | refine computable_dvd_lem_2 ?_ ?_ | refine computable_dvd_lem ?_ ?_
    | refine prime_computable_eq_lem ?_ | refine computable_eq_lem_590 ?_ ?_ | refine computable_eq_lem_264 fun _ => ?_)

end LinearRecurrenceNs142.ArtinGaloisNs1542
