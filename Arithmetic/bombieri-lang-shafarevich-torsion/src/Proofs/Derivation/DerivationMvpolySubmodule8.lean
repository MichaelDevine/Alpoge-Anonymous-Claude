module
public import Proofs.MvPolynomial.MvpolyPolySubmoduleDefs

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs4078
open MvPolynomial

variable {p : ℕ} {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {A : Type} [CommRing A]

def aux_sym_353 (l : ι) (k : ℕ) (h : k < dep l) : aux_sym_384 dep := ⟨(l, k), h⟩

theorem aux_lem_9788 : aux_sym_8248 p (0 : aux_sym_87 dep) = 0 := funext fun _ => map_zero _

theorem aux_eq_lem_7971 (I J : aux_sym_87 dep) : aux_sym_8248 p (I + J) = aux_sym_8248 p I + aux_sym_8248 p J := funext fun _ => map_add _ _ _

theorem aux_eq_lem_1820 (n : ℕ) (I : aux_sym_87 dep) : aux_sym_8248 p (n • I) = n • aux_sym_8248 p I := funext fun _ => map_nsmul _ _ _

theorem finsupp_eq_lem_24 (v : aux_sym_384 dep) (s : ℕ) : aux_sym_8248 p (Finsupp.single v s) = Pi.single v.1.1 (s * p ^ v.1.2) := by
  funext l
  rw [aux_sym_8248, Finsupp.weight_single, Pi.single_apply]
  by_cases h : v.1.1 = l
  · simp [h]
  · simp [h, Ne.symm h]

theorem finsupp_eq_lem_52 (l : ι) (k : ℕ) (h : k < dep l) (s : ℕ) :
    aux_sym_8248 p (Finsupp.single (aux_sym_353 l k h) s) = Pi.single l (s * p ^ k) :=
  finsupp_eq_lem_24 _ _

theorem aux_le_lem_7927 (hp : 0 < p) {I : aux_sym_87 dep} (hI : I ≠ 0) : ∃ l, 1 ≤ aux_sym_8248 p I l := by
  obtain ⟨v, aux_sym_6589⟩ := Finsupp.ne_iff.1 hI
  have e : I - Finsupp.single v 1 + Finsupp.single v 1 = I :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 aux_sym_6589))
  refine ⟨v.1.1, ?_⟩
  rw [← e, aux_eq_lem_7971, finsupp_eq_lem_24, Pi.add_apply, Pi.single_eq_same, one_mul]
  exact le_add_left (Nat.pow_pos hp)

section iso
variable {σ : Type} [SetLike σ A] [AddSubmonoidClass σ A]

variable (p dep) in
def AuxNs199 (Φ : (ι → ℕ) → σ) [SetLike.GradedMonoid Φ] : Subsemiring (AuxStruct4 A dep) where
  carrier := {P | ∀ I, P.coeff I ∈ Φ (aux_sym_8248 p I)}
  zero_mem' := fun _ => zero_mem _
  add_mem' := fun hP hQ I => add_mem (hP I) (hQ I)
  one_mem' := fun I => by
    rw [coeff_one]
    split_ifs with h
    · rw [← h, aux_lem_9788]; exact SetLike.one_mem_graded Φ
    · exact zero_mem _
  mul_mem' := fun hP hQ I => by
    rw [coeff_mul]
    refine sum_mem fun q hq => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hq, aux_eq_lem_7971]
    exact SetLike.mul_mem_graded (hP _) (hQ _)

variable {Φ : (ι → ℕ) → σ} [SetLike.GradedMonoid Φ]

theorem aux_mem_lem_1820 {J : aux_sym_87 dep} {a : A} (ha : a ∈ Φ (aux_sym_8248 p J)) : monomial J a ∈ AuxNs199 p dep Φ := fun I => by
  rw [coeff_monomial]
  split_ifs with h
  · exact h ▸ ha
  · exact zero_mem _

end iso

def auxDef_9027 (w₀ : ι → ℕ) (ν : A) (w : ι → ℕ) : AddSubmonoid A :=
  AddSubmonoid.closure {x | ∃ s : ℕ, w = s • w₀ ∧ x = ν ^ s}

omit [DecidableEq ι] in
theorem aux_lem_26618 (w₀ : ι → ℕ) (ν : A) : SetLike.GradedMonoid (auxDef_9027 w₀ ν) where
  one_mem := AddSubmonoid.subset_closure ⟨0, by simp, by simp⟩
  mul_mem := fun w w' x y hx hy => by
    have := AddSubmonoid.mul_mem_mul hx hy
    rw [auxDef_9027, auxDef_9027, AddSubmonoid.closure_mul_closure] at this
    refine AddSubmonoid.closure_mono ?_ this
    rintro _ ⟨_, ⟨s, rfl, rfl⟩, _, ⟨t, rfl, rfl⟩, rfl⟩
    exact ⟨s + t, (add_smul _ _ _).symm, (pow_add _ _ _).symm⟩

instance (w₀ : ι → ℕ) (ν : A) : SetLike.GradedMonoid (auxDef_9027 w₀ ν) := aux_lem_26618 w₀ ν

omit [DecidableEq ι] in
theorem aux_eq_lem_9357 {w₀ w : ι → ℕ} (h₀ : w₀ ≠ 0) {ν x : A} (hx : x ∈ auxDef_9027 w₀ ν w) (h0 : x ≠ 0) :
    ∃ s z : ℕ, w = s • w₀ ∧ x = z * ν ^ s := by
  by_cases h : ∃ s : ℕ, w = s • w₀
  · obtain ⟨s, rfl⟩ := h
    have : auxDef_9027 w₀ ν (s • w₀) ≤ AddSubmonoid.closure {ν ^ s} := by
      refine AddSubmonoid.closure_mono ?_
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨l, hl⟩ := Function.ne_iff.1 h₀
      rw [Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hl) (congrFun ht l), Set.mem_singleton_iff]
    obtain ⟨z, rfl⟩ := AddSubmonoid.mem_closure_singleton.1 (this hx)
    exact ⟨s, z, rfl, nsmul_eq_mul _ _⟩
  · have : auxDef_9027 w₀ ν w ≤ ⊥ := AddSubmonoid.closure_le.2 fun _ ⟨s, hs, _⟩ => absurd ⟨s, hs⟩ h
    exact absurd (AddSubmonoid.mem_bot.1 (this hx)) h0

omit [DecidableEq ι] in
theorem coeff_finsupp_lem (v : aux_sym_384 dep) (P Q : AuxStruct4 A dep) :
    (P * Q).coeff (Finsupp.single v 1) =
      P.coeff (Finsupp.single v 1) * constantCoeff Q + constantCoeff P * Q.coeff (Finsupp.single v 1) := by
  have key : ∀ R : AuxStruct4 A dep, R.coeff (Finsupp.single v 1) = constantCoeff (pderiv v R) := fun R => by
    rw [constantCoeff_eq, coeff_pderiv]; simp
  rw [key, key, key, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
  ring

omit [DecidableEq ι] in
theorem coeff_finsupp_eq_of_finset_lem {β : Type} (v : aux_sym_384 dep) (s : Finset β) {f : β → AuxStruct4 A dep}
    (hf : ∀ b ∈ s, constantCoeff (f b) = 1) :
    (∏ b ∈ s, f b).coeff (Finsupp.single v 1) = ∑ b ∈ s, (f b).coeff (Finsupp.single v 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeff_one, (Finsupp.single_ne_zero.2 one_ne_zero).symm]
  | insert b s hb ih =>
    have hs : ∀ b ∈ s, constantCoeff (f b) = 1 := fun b h => hf b (Finset.mem_insert_of_mem h)
    rw [Finset.prod_insert hb, Finset.sum_insert hb, coeff_finsupp_lem, ih hs, map_prod,
      Finset.prod_eq_one hs, hf b (Finset.mem_insert_self _ _), mul_one, one_mul]

variable [Fact p.Prime] [Fintype ι]

variable (p dep A) in
def aux_decl_572 : Submonoid (AuxStruct4 A dep) where
  carrier := {T | AuxNs1793 p T}
  one_mem' := ⟨map_one _, fun _ _ _ _ _ => by simp⟩
  mul_mem' := fun hP hQ =>
    ⟨by rw [map_mul, hP.zero, hQ.zero, mul_one], fun S _ _ x y => by
      rw [map_mul, map_mul, map_mul, hP.add, hQ.add]; ring⟩

omit [DecidableEq ι] [Fintype ι] in
theorem aux_iff_lem_867 {T : AuxStruct4 A dep} : T ∈ aux_decl_572 p dep A ↔ AuxNs1793 p T := Iff.rfl

variable (K : Type) [CommRing K] [Algebra K A] {T : AuxStruct4 A dep}

omit [Fact p.Prime] [Fintype ι] in
theorem coeff_mem_lem_14 (T : AuxStruct4 A dep) (I : aux_sym_87 dep) : T.coeff I ∈ submoduleCoeffDef p K T (aux_sym_8248 p I) :=
  Submodule.subset_span ⟨I, rfl, rfl⟩

theorem aux_lem_23944 (h : AuxNs1793 p T) : SetLike.GradedMonoid (submoduleCoeffDef p K T) where
  one_mem := by
    have := coeff_mem_lem_14 (p := p) K T 0
    rwa [aux_lem_9788, ← constantCoeff_eq, h.zero] at this
  mul_mem := fun _ _ _ _ hx hy => h.aux_mem_lem_20 K hx hy

theorem coeff_finsupp_eq_lem_20 (hp : (p : A) = 0) (h : AuxNs1793 p T) (l : ι) (h0 : 0 < dep l) (k : ℕ) (hk : k < dep l) :
    T.coeff (Finsupp.single (aux_sym_353 l k hk) 1) = T.coeff (Finsupp.single (aux_sym_353 l 0 h0) 1) ^ p ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ← ih (by omega)]
    exact (h.coeff_lem_3 hp l k 1 hk).symm

theorem coeff_finsupp_eq_zero_lem (hp : (p : A) = 0) (h : AuxNs1793 p T) (l : ι) (h0 : 0 < dep l) :
    T.coeff (Finsupp.single (aux_sym_353 l 0 h0) 1) ^ p ^ dep l = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, dep l = k + 1 := ⟨dep l - 1, by omega⟩
  have := h.coeff_finsupp_eq_zero_lem_3 hp (aux_sym_353 l k (by omega)) hk.symm one_ne_zero
  rw [coeff_finsupp_eq_lem_20 hp h l h0, ← pow_mul, ← pow_succ, ← hk] at this
  exact this

end aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs4078
