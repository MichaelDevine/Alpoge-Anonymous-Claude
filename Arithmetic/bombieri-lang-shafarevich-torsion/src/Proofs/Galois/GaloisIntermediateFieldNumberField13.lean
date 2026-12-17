import Proofs.Computability.ComputableFinsetListIff2

namespace aux_sym_9224

open Height Polynomial

section
variable {Ω : Type} [Field Ω]

def aux_sym_34 (S : Set Ω) : Subgroup (RingAut Ω) where
  carrier := {g | ∀ z ∈ S, g z = z}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb z hz := by
    show a (b z) = z
    rw [hb z hz, ha z hz]
  inv_mem' {a} ha z hz := by
    show a.symm z = z
    rw [RingEquiv.symm_apply_eq, ha z hz]

end

abbrev aux_sym_4014 := AlgebraicClosure ℚ

abbrev AuxStruct297 := IntermediateField ℚ aux_sym_4014

noncomputable abbrev AuxNs181 (k : AuxStruct297) := aux_sym_34 (k : Set aux_sym_4014)

def ringHomPrimeNormDef_7 {p : ℕ} [Fact p.Prime] (e : aux_sym_4014 →+* PadicAlgCl p) (q : ℕ) (g : RingAut aux_sym_4014) : Prop :=
  ∀ z, ‖e z‖ ≤ 1 → ‖e (g z - z ^ q)‖ < 1

inductive aux_sym_170
  | var (i : ℕ)
  | nat (n : ℕ)
  | add (a b : aux_sym_170)
  | mul (a b : aux_sym_170)
  | neg (a : aux_sym_170)
  | inv (a : aux_sym_170)

inductive aux_sym_7387
  | eq (a b : aux_sym_170)
  | base (a : aux_sym_170)
  | int (a : aux_sym_170)
  | not (φ : aux_sym_7387)
  | and (φ ψ : aux_sym_7387)
  | ex (φ : aux_sym_7387)
  | aux_sym_9758 (l : List ℕ) (φ : aux_sym_7387)

def aux_sym_170.aux_sym_293 : aux_sym_170 → ℕ
  | var i => Nat.pair 0 i
  | nat n => Nat.pair 1 n
  | add a b => Nat.pair 2 (Nat.pair a.aux_sym_293 b.aux_sym_293)
  | mul a b => Nat.pair 3 (Nat.pair a.aux_sym_293 b.aux_sym_293)
  | neg a => Nat.pair 4 a.aux_sym_293
  | inv a => Nat.pair 5 a.aux_sym_293

def aux_sym_7387.aux_sym_293 : aux_sym_7387 → ℕ
  | eq a b => Nat.pair 0 (Nat.pair a.aux_sym_293 b.aux_sym_293)
  | base a => Nat.pair 1 a.aux_sym_293
  | int a => Nat.pair 2 a.aux_sym_293
  | not φ => Nat.pair 3 φ.aux_sym_293
  | and φ ψ => Nat.pair 4 (Nat.pair φ.aux_sym_293 ψ.aux_sym_293)
  | ex φ => Nat.pair 5 φ.aux_sym_293
  | aux_sym_9758 l φ => Nat.pair 6 (Nat.pair (Encodable.encode l) φ.aux_sym_293)

def aux_sym_170.eval {Ω : Type} [Field Ω] (v : ℕ → Ω) : aux_sym_170 → Ω
  | var i => v i
  | nat n => n
  | add a b => a.eval v + b.eval v
  | mul a b => a.eval v * b.eval v
  | neg a => -a.eval v
  | inv a => (a.eval v)⁻¹

def aux_sym_7387.aux_sym_305 (p : ℕ) [Fact p.Prime] : aux_sym_7387 → (ℕ → PadicAlgCl p) → Prop
  | eq a b, v => a.eval v = b.eval v
  | base a, v => ∃ x : ℚ_[p], algebraMap ℚ_[p] (PadicAlgCl p) x = a.eval v
  | int a, v => ∃ x : ℤ_[p], algebraMap ℚ_[p] (PadicAlgCl p) x = a.eval v
  | not φ, v => ¬ φ.aux_sym_305 p v
  | and φ ψ, v => φ.aux_sym_305 p v ∧ ψ.aux_sym_305 p v
  | ex φ, v => ∃ x, φ.aux_sym_305 p fun i => Nat.casesOn i x v
  | aux_sym_9758 l φ, v => φ.aux_sym_305 p fun i => v (l.getD i 0)

abbrev AuxNs2209 := ∀ (p : ℕ) [Fact p.Prime], aux_sym_4014 →+* PadicAlgCl p

structure aux_sym_7037 [Primcodable aux_sym_4014] (e : AuxNs2209) : Prop where
  add : Computable₂ fun a b : aux_sym_4014 => a + b
  mul : Computable₂ fun a b : aux_sym_4014 => a * b
  conj : ComputablePred fun x : List aux_sym_4014 × List aux_sym_4014 => ∃ g : RingAut aux_sym_4014, x.1.map g = x.2
  sat : ComputablePred fun x : (ℕ × ℕ) × List aux_sym_4014 => ∃ (_ : Fact x.1.1.Prime) (φ : aux_sym_7387),
    φ.aux_sym_293 = x.1.2 ∧ φ.aux_sym_305 x.1.1 fun i => e x.1.1 (x.2.getD i 0)

def AuxNs1833 (b : ℕ) : Set aux_sym_4014 :=
  {z | ∃ g : ℤ[X], g ≠ 0 ∧ g.natDegree ≤ b ∧ (∀ i, (g.coeff i).natAbs ≤ b) ∧ aeval z g = 0}

noncomputable abbrev gen (α : aux_sym_4014) : AuxStruct297 := IntermediateField.adjoin ℚ {α}

instance (α : aux_sym_4014) : NumberField (gen α) where
  to_finiteDimensional :=
    IntermediateField.adjoin.finiteDimensional ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic α).isIntegral

def AuxNs344 {A : Type} [Primcodable A]
    (P : A → ∀ (p : ℕ) [Fact p.Prime], (ℕ → PadicAlgCl p) → Prop) : Prop :=
  ∃ φ : A → aux_sym_7387, Computable (fun a => (φ a).aux_sym_293) ∧
    ∀ (a : A) (p : ℕ) [Fact p.Prime] (v : ℕ → PadicAlgCl p), P a p v ↔ (φ a).aux_sym_305 p v

end aux_sym_9224

namespace aux_sym_9224.aux_sym_7783

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem aux_lem_6996 {r : α → β → Prop} (hr : ComputablePred fun x : α × β => r x.1 x.2)
    (h : ∀ a, ∃ b, r a b) : ∃ f : α → β, Computable f ∧ ∀ a, r a (f a) := by
  classical
  let P : α → ℕ → Prop := fun a n => ∃ b ∈ (Encodable.decode n : Option β).toList, r a b
  have hP : ComputablePred fun x : α × ℕ => P x.1 x.2 :=
    aux_lem_10112 (r := fun (x : α × ℕ) b => r x.1 b) (aux_lem_18339 hr (g := fun y : (α × ℕ) × β => (y.1.1, y.2))
      (by fun_prop))
      (Primrec.optionToList.to_comp.comp (Computable.decode.comp Computable.snd))
  have ex : ∀ a, ∃ n, P a n := fun a => by
    obtain ⟨b, hb⟩ := h a
    exact ⟨Encodable.encode b, b, by simp, hb⟩
  choose f h1 h2 using fun a => Nat.find_spec (ex a)
  refine ⟨f, Computable.option_some_iff.1
    ((Computable.decode.comp (Computable.find hP ex)).of_eq fun a => ?_), h2⟩
  simpa using h1 a

class ComputableClass [Primcodable aux_sym_4014] : Prop where
  add : Computable₂ fun a b : aux_sym_4014 => a + b
  mul : Computable₂ fun a b : aux_sym_4014 => a * b

variable [Primcodable aux_sym_4014]

theorem _root_.aux_sym_9224.aux_sym_7037.aux_lem_23497 {e : AuxNs2209} (he : aux_sym_7037 e) : ComputableClass := ⟨he.add, he.mul⟩

variable [ComputableClass] {f g : α → aux_sym_4014}

@[fun_prop] theorem aux_lem_29324 (hf : Computable f) (hg : Computable g) : Computable fun a => f a + g a :=
  ComputableClass.add.comp hf hg

@[fun_prop] theorem aux_sym_3692 (hf : Computable f) (hg : Computable g) : Computable fun a => f a * g a :=
  ComputableClass.mul.comp hf hg

@[fun_prop] theorem aux_lem_32247 (hf : Computable f) : Computable fun a => -f a :=
  (aux_sym_3692 (const (-1)) hf).of_eq fun _ => by simp

@[fun_prop] theorem computable_lem_420 (hf : Computable f) (hg : Computable g) : Computable fun a => f a - g a :=
  (aux_lem_29324 hf (aux_lem_32247 hg)).of_eq fun _ => by ring

@[fun_prop] theorem aux_sym_4614 (hf : Computable f) : Computable fun a => (f a)⁻¹ := by
  obtain ⟨i, h1, h2⟩ := aux_lem_6996 (r := fun a b : aux_sym_4014 => a * b = 1 ∨ a = 0 ∧ b = 0)
    (aux_lem_21777 (aux_eq_lem_7371 (by fun_prop) (by fun_prop))
      (aux_lem_30575 (aux_eq_lem_7371 (by fun_prop) (by fun_prop)) (aux_eq_lem_7371 (by fun_prop) (by fun_prop))))
    fun a => ⟨a⁻¹, by by_cases h : a = 0 <;> simp [h]⟩
  refine (h1.comp hf).of_eq fun a => ?_
  rcases h2 (f a) with h | h
  · exact eq_inv_of_mul_eq_one_right h
  · rw [h.2, h.1, inv_zero]

@[fun_prop] theorem computable_lem_602 (hf : Computable f) (hg : Computable g) : Computable fun a => f a / g a :=
  (aux_sym_3692 hf (aux_sym_4614 hg)).of_eq fun _ => (div_eq_mul_inv _ _).symm

@[fun_prop] theorem aux_lem_15354 (hf : Computable f) {n : α → ℕ} (hn : Computable n) :
    Computable fun a => f a ^ n a :=
  (iterate (h := fun a x => f a * x) (by fun_prop) hn (const 1)).of_eq fun a => by simp

@[fun_prop] theorem computable_lem_715 {n : α → ℕ} (hn : Computable n) : Computable fun a => (n a : aux_sym_4014) :=
  (iterate (h := fun _ (x : aux_sym_4014) => 1 + x) (by fun_prop) hn (const 0)).of_eq fun a => by simp

@[fun_prop] theorem aux_lem_1116 {n : α → ℤ} (hn : Computable n) : Computable fun a => (n a : aux_sym_4014) :=
  (computable_lem_420 (computable_lem_715 (aux_decl_85 hn)) (computable_lem_715 (aux_decl_85 (computable_lem_314 hn)))).of_eq fun a => by
    have := congrArg (Int.cast : ℤ → aux_sym_4014) (Int.toNat_sub_toNat_neg (n a))
    rwa [Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at this

@[fun_prop] theorem aux_sym_4824 {l : α → List aux_sym_4014} (hl : Computable l) : Computable fun a => (l a).sum :=
  (foldr hl (h := fun _ b s => b + s) (s := fun _ => 0) (by fun_prop) (by fun_prop)).of_eq
    fun a => by induction l a <;> simp [*]

@[fun_prop] theorem prod_lem_3 {l : α → List aux_sym_4014} (hl : Computable l) : Computable fun a => (l a).prod :=
  (foldr hl (h := fun _ b s => b * s) (s := fun _ => 1) (by fun_prop) (by fun_prop)).of_eq
    fun a => by induction l a <;> simp [*]

open Classical in
noncomputable def aux_sym_5799 (aux_sym_9445 ws : List aux_sym_4014) (z : aux_sym_4014) : aux_sym_4014 := ws.getD (aux_sym_9445.idxOf z) 0

omit [ComputableClass] in
@[fun_prop] theorem computable_of_list_lem_29 {aux_sym_9445 ws : α → List aux_sym_4014} (hz : Computable aux_sym_9445) (hw : Computable ws)
    (hf : Computable f) : Computable fun a => aux_sym_5799 (aux_sym_9445 a) (ws a) (f a) := by
  classical
  exact computable_lem_2 hw (by convert computable_lem_4 hz hf) (const 0)

omit [Primcodable aux_sym_4014] [ComputableClass] in
theorem eq_of_list_lem_37 {aux_sym_9445 : List aux_sym_4014} (σ : aux_sym_4014 → aux_sym_4014) {z : aux_sym_4014} (h : z ∈ aux_sym_9445) :
    aux_sym_5799 aux_sym_9445 (aux_sym_9445.map σ) z = σ z := by
  classical
  have := List.idxOf_lt_length_iff.2 h
  unfold aux_sym_5799
  rw [List.getD_eq_getElem _ _ (by simpa using this)]
  simp

omit [Primcodable aux_sym_4014] [ComputableClass] in
theorem aux_eq_lem_4319 {p : ℕ} [Fact p.Prime] (e e' : aux_sym_4014 →+* PadicAlgCl p) :
    ∃ σ : RingAut aux_sym_4014, e' = e.comp (σ : aux_sym_4014 →+* aux_sym_4014) := by
  have : IsAlgClosure ℚ aux_sym_4014 := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ aux_sym_4014 := IsAlgClosure.isGalois ℚ aux_sym_4014
  let _ : Algebra aux_sym_4014 (PadicAlgCl p) := e.toAlgebra
  have : IsScalarTower ℚ aux_sym_4014 (PadicAlgCl p) :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let φ : aux_sym_4014 →ₐ[ℚ] PadicAlgCl p := e'.toRatAlgHom
  exact ⟨(φ.restrictNormal' aux_sym_4014).toRingEquiv, RingHom.ext fun z =>
    (φ.restrictNormal_commutes aux_sym_4014 z).symm⟩

omit [Primcodable aux_sym_4014] [ComputableClass] in
theorem aux_iff_lem_1544 {α : aux_sym_4014} {g : RingAut aux_sym_4014} : g ∈ AuxNs181 (gen α) ↔ g α = α := by
  refine ⟨fun h => h α (IntermediateField.mem_adjoin_simple_self ℚ α), fun h z hz => ?_⟩
  induction hz using IntermediateField.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.1 hx, h]
  | algebraMap x => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

omit [Primcodable aux_sym_4014] [ComputableClass] in
theorem aux_subset_lem_188 {a b : ℕ} (h : a ≤ b) : AuxNs1833 a ⊆ AuxNs1833 b :=
  fun _ ⟨g, h0, h1, h2, h3⟩ => ⟨g, h0, h1.trans h, fun i => (h2 i).trans h, h3⟩

omit [Primcodable aux_sym_4014] [ComputableClass] in
theorem aux_mem_lem_1816 {b : ℕ} {z : aux_sym_4014} (σ : RingAut aux_sym_4014) (h : z ∈ AuxNs1833 b) : σ z ∈ AuxNs1833 b := by
  obtain ⟨g, h0, h1, h2, h3⟩ := h
  refine ⟨g, h0, h1, h2, ?_⟩
  have := Polynomial.hom_eval₂ g (algebraMap ℤ aux_sym_4014) (σ : aux_sym_4014 →+* aux_sym_4014) z
  rw [← Polynomial.aeval_def, h3, map_zero, RingHom.ext_int (RingHom.comp _ _) (algebraMap ℤ aux_sym_4014)]
    at this
  exact this.symm

omit [Primcodable aux_sym_4014] [ComputableClass] in
theorem poly_le_of_ring_hom_prime_lem {b p : ℕ} [Fact p.Prime] (e : aux_sym_4014 →+* PadicAlgCl p) {z : aux_sym_4014}
    (h : z ∈ AuxNs1833 b) : (minpoly ℚ_[p] (e z)).natDegree ≤ b := by
  obtain ⟨g, h0, h1, -, h3⟩ := h
  have h4 : g.map (algebraMap ℤ ℚ_[p]) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ_[p]).injective_int).2 h0
  have h5 : Polynomial.aeval (e z) (g.map (algebraMap ℤ ℚ_[p])) = 0 := by
    have := Polynomial.hom_eval₂ g (algebraMap ℤ aux_sym_4014) e z
    rw [← Polynomial.aeval_def, h3, map_zero] at this
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, this]
    congr 1
    exact RingHom.ext_int _ _
  exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ h5) h4).trans
    (Polynomial.natDegree_map_le.trans h1)

end aux_sym_9224.aux_sym_7783

namespace aux_sym_9224

def primeDef_19 : Prop :=
  ComputablePred fun x : ℕ × ℕ => ∃ (_ : Fact x.1.Prime) (φ : aux_sym_7387),
    φ.aux_sym_293 = x.2 ∧ φ.aux_sym_305 x.1 fun _ => 0

def listDef_9 [Primcodable aux_sym_4014] : Prop :=
  ComputablePred fun x : List aux_sym_4014 × List aux_sym_4014 => ∃ g : RingAut aux_sym_4014, x.1.map g = x.2

def primeListDef_5 [Primcodable aux_sym_4014] (e : AuxNs2209) : Prop :=
  ComputablePred fun x : (ℕ × ℕ) × List aux_sym_4014 => ∃ (_ : Fact x.1.1.Prime) (φ : aux_sym_7387),
    φ.aux_sym_293 = x.1.2 ∧ φ.aux_sym_305 x.1.1 fun i => e x.1.1 (x.2.getD i 0)

def primeListDef_3 [Primcodable aux_sym_4014] (e : AuxNs2209) : Prop :=
  ComputablePred fun x : (ℕ × ℕ) × List aux_sym_4014 × List aux_sym_4014 => ∃ (_ : Fact x.1.1.Prime)
    (g : RingAut aux_sym_4014), ringHomPrimeNormDef_7 (e x.1.1) x.1.2 g ∧ x.2.1.map g = x.2.2

end aux_sym_9224

namespace aux_sym_9224

open Polynomial

def aux_sym_7387.AuxNs1608 {Ω : Type} [Field Ω] (P O : Set Ω) : aux_sym_7387 → (ℕ → Ω) → Prop
  | eq a b, v => a.eval v = b.eval v
  | base a, v => a.eval v ∈ P
  | int a, v => a.eval v ∈ O
  | not φ, v => ¬ φ.AuxNs1608 P O v
  | and φ ψ, v => φ.AuxNs1608 P O v ∧ ψ.AuxNs1608 P O v
  | ex φ, v => ∃ x, φ.AuxNs1608 P O fun i => Nat.casesOn i x v
  | aux_sym_9758 l φ, v => φ.AuxNs1608 P O fun i => v (l.getD i 0)

section
variable {K K' : Type} [Field K] [Field K']

structure PolyCoeffEvalStruct (p : ℕ) (O : ValuationSubring K) : Prop where
  char : CharZero K
  proper : (p : K)⁻¹ ∉ O
  residue : ∀ x ∈ O, ∃ a : ℕ, a < p ∧ ∃ y ∈ O, x = (a : K) + p * y
  group : ∀ n : ℕ, ∀ x : K, ∃ i ≤ n, ∃ y : K,
    O.valuation x = O.valuation ((p : K) ^ i * y ^ (n + 1))
  root : ∀ f : K[X], (∀ i, f.coeff i ∈ O) → O.valuation (f.coeff 0) < 1 →
    O.valuation (f.coeff 1) = 1 → ∃ b, O.valuation b < 1 ∧ f.eval b = 0

def AuxNs2334 (O : ValuationSubring K) : Prop :=
  ∀ (g h : ℕ → K[X]) (n : ℕ → ℕ) (c : ℕ → K),
    (∀ m, ∃ x, ∀ i < m, O.valuation ((g i).eval x) < O.valuation ((h i).eval x) ∧
      ∃ y, y ^ n i = c i * x) →
    ∃ x, ∀ i, O.valuation ((g i).eval x) < O.valuation ((h i).eval x) ∧ ∃ y, y ^ n i = c i * x

structure AuxNs394 (O : ValuationSubring K) (O' : ValuationSubring K') {k : Type} [Field k]
    (f : k →+* K) (f' : k →+* K') : Prop where
  int : ∀ x, f x ∈ O ↔ f' x ∈ O'
  pow : ∀ (n : ℕ) x, (∃ y, y ^ n = f x) ↔ ∃ y, y ^ n = f' x

end

variable {Ω : Type} [Field Ω]

def AuxNs6188 (p : ℕ) (P O : Set Ω) : Prop :=
  IsAlgClosed Ω ∧ ∃ (P' : Subfield Ω) (O' : ValuationSubring P'),
    P = P' ∧ O = Subtype.val '' (O' : Set P') ∧ PolyCoeffEvalStruct p O'

def aux_decl_998 (p : ℕ) (P O : Set Ω) : Prop :=
  IsAlgClosed Ω ∧ ∃ (P' : Subfield Ω) (O' : ValuationSubring P'),
    P = P' ∧ O = Subtype.val '' (O' : Set P') ∧ PolyCoeffEvalStruct p O' ∧ AuxNs2334 O' ∧
      ∀ a : ℕ → Ω, ∃ x : Ω, Transcendental (Subfield.closure (P ∪ Set.range a)) x

end aux_sym_9224

namespace aux_sym_9224.AuxNs3469

open aux_sym_7783

macro "w462320" : tactic => `(tactic| repeat' first
  | (with_reducible show Computable _); fun_prop
  | with_reducible first
    | assumption
    | refine aux_lem_30575 ?_ ?_ | refine aux_lem_21777 ?_ ?_ | refine aux_iff_lem_1852 ?_ ?_ | refine mem_of_computable_list_lem ?_ ?_
    | refine aux_lem_10112 ?_ ?_ | refine ComputablePred.not ?_ | refine aux_lem_13042 ?_ ?_ | refine aux_mem_lem_410 ?_ ?_
    | refine aux_sym_5684 ?_ ?_ | refine aux_lem_30804 ?_ ?_ | refine aux_lem_25522 ?_ ?_ | refine of_computable_lem_45 ?_ ?_
    | refine prime_of_computable_lem ?_ | refine aux_eq_lem_7371 ?_ ?_ | refine aux_sym_2125 fun _ => ?_)

end aux_sym_9224.AuxNs3469
