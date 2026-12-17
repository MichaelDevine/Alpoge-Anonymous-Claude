module
public import Proofs.MvPolynomial.MvpolyPolySubmoduleDefs3
public import Proofs.WittVector.WittPadicMvpoly2
import Proofs.WittVector.WittMvpolyRingHomEq24
import Proofs.Derivation.DerivationMvpolySubmodule19

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450
open MvPolynomial AuxNs4078

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

variable (p dep) in
def aux_sym_111 (c : ℕ → ℕ) {A : Type} [CommRing A] (l : ι) (i : ℕ) (ν : A) : AuxStruct4 A dep :=
  wittFinsetCoeffDef_4 c (dep l) (aux_sym_3628.aux_decl_111 (fun _ => i) (aux_sym_3790 p dep A) l) (C ν)

section wittFinsetCoeffDef_4
variable {c : ℕ → ℕ} {n : ℕ} {S : Type} [CommRing S] {ξ η : WittVector p S} {ν : S}

omit [Fact p.Prime] in
private theorem eq_of_coeff_lem_11 (h : ∀ k < n, ξ.coeff k = η.coeff k) : wittFinsetCoeffDef_4 c n ξ ν = wittFinsetCoeffDef_4 c n η ν :=
  Finset.prod_congr rfl fun k hk => by rw [h k (Finset.mem_range.1 hk)]

private theorem eq_of_coeff_lem_10 (hc : c 0 = 1) (h : ∀ k, ξ.coeff k * ν ^ p ^ k = 0) :
    wittFinsetCoeffDef_4 c n ξ ν = 1 := by
  refine Finset.prod_eq_one fun k _ => ?_
  rw [h k, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 (pow_pos (Fact.out : p.Prime).pos n))]
  · simp [hc]
  · intro i _ hi
    rw [zero_pow hi, mul_zero]

private theorem aux_eq_lem_10652 (hc : c 0 = 1) (hp : (p : S) = 0) (hν : ν ^ p ^ n = 0) :
    wittFinsetCoeffDef_4 c n ξ ν ^ p ^ n = 1 := by
  nontriviality S
  have : CharP S p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp
  have : ExpChar S p := ExpChar.prime Fact.out
  have e := witt_eq_of_ring_hom_lem_11 c n (iterateFrobenius S p n) ξ ν
  rw [iterateFrobenius_def, iterateFrobenius_def, hν] at e
  rw [e]
  exact eq_of_coeff_lem_10 hc fun k => by simp [(Fact.out : p.Prime).ne_zero]

end wittFinsetCoeffDef_4

section fac
variable {c : ℕ → ℕ} {A : Type} [CommRing A]

omit [Fintype ι] [DecidableEq ι] in
private theorem coeff_eq_lem_35 (hp : (p : A) = 0) (l : ι) (i k : ℕ) (h : k < dep l) :
    (aux_sym_3628.aux_decl_111 (fun _ => i) (aux_sym_3790 p dep A) l).coeff k = X (aux_sym_353 l k h) ^ p ^ i := by
  rw [coeff_eq_lem_150 (aux_eq_zero_lem_16 hp _), coeff_lem_44 (p := p) ⟨(l, k), h⟩]
  rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem alg_hom_lem_123 (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A) {S : Type} [CommRing S]
    [Algebra A S] (z : aux_sym_3628 p ι S) :
    ev A dep z (aux_sym_111 p dep c l i ν) =
      wittFinsetCoeffDef_4 c (dep l) (aux_sym_3628.aux_decl_111 (fun _ => i) z l) (algebraMap A S ν) := by
  refine (witt_eq_of_ring_hom_lem_11 c (dep l) (ev A dep z : AuxStruct4 A dep →+* S) _ (C ν)).trans ?_
  rw [RingHom.coe_coe, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  refine eq_of_coeff_lem_11 fun k hk => ?_
  rw [WittVector.map_coeff, coeff_eq_lem_35 hp l i k hk, coeff_eq_lem_150 (aux_eq_zero_lem_16 hp S), map_pow,
    RingHom.coe_coe, aux_lem_23598]
  rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem aux_lem_9011 (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A) :
    aux_sym_111 p dep c l i ν = ∏ k : Fin (dep l), ∑ j ∈ Finset.range (p ^ dep l),
      monomial (Finsupp.single (aux_sym_353 l k k.2) (p ^ i * j)) (c j * (ν ^ p ^ (k : ℕ)) ^ j) := by
  rw [aux_sym_111, wittFinsetCoeffDef_4, Finset.prod_range]
  refine Finset.prod_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_eq_lem_35 hp l i k k.2, monomial_eq, Finsupp.prod_single_index (by simp)]
  simp only [map_mul, map_pow, map_natCast]
  ring

omit [Fintype ι] in
private theorem aux_mem_lem_1696 {σ : Type} [SetLike σ A] [AddSubmonoidClass σ A] {Φ : (ι → ℕ) → σ}
    [SetLike.GradedMonoid Φ] (hp : (p : A) = 0) {l : ι} {i : ℕ} {ν : A}
    (hν : ν ∈ Φ (Pi.single l (p ^ i))) : aux_sym_111 p dep c l i ν ∈ AuxNs4078.AuxNs199 p dep Φ := by
  rw [aux_lem_9011 hp]
  refine prod_mem fun k _ => sum_mem fun j _ => aux_mem_lem_1820 ?_
  rw [finsupp_eq_lem_52, ← nsmul_eq_mul, ← pow_mul]
  convert nsmul_mem (SetLike.pow_mem_graded (p ^ (k : ℕ) * j) hν) (c j) using 2
  rw [← Pi.single_smul', smul_eq_mul]
  ring_nf

omit [Fintype ι] [DecidableEq ι] in
private theorem aux_eq_lem_3906 (hc : c 0 = 1) (hp : (p : A) = 0) (l : ι) (i : ℕ) {ν : A}
    (hν : ν ^ p ^ dep l = 0) : aux_sym_111 p dep c l i ν ^ p ^ dep l = 1 :=
  aux_eq_lem_10652 hc (aux_eq_zero_lem_16 hp _) (by rw [← map_pow, hν, map_zero])

omit [Fintype ι] [DecidableEq ι] in
private theorem aux_eq_lem_1343 (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A) :
    expand p (aux_sym_111 p dep c l i ν) = aux_sym_111 p dep c l (i + 1) ν := by
  refine (witt_eq_of_ring_hom_lem_11 c (dep l) (expand p : AuxStruct4 A dep →ₐ[A] AuxStruct4 A dep).toRingHom _ (C ν)).trans ?_
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, expand_C]
  refine eq_of_coeff_lem_11 fun k hk => ?_
  rw [WittVector.map_coeff, coeff_eq_lem_35 hp l i k hk, coeff_eq_lem_35 hp l (i + 1) k hk,
    RingHom.coe_coe, map_pow, expand_X]
  ring

omit [Fintype ι] in
private theorem coeff_finsupp_eq_lem_18 (hc : WittStruct2 p c) (hp : (p : A) = 0) (l : ι) (ν : A) (v : aux_sym_384 dep) :
    (aux_sym_111 p dep c l 0 ν).coeff (Finsupp.single v 1) = if v.1.1 = l then ν ^ p ^ v.1.2 else 0 := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  rw [aux_lem_9011 hp, coeff_finsupp_eq_of_finset_lem]
  · have key : ∀ k : Fin (dep l), (∑ j ∈ Finset.range (p ^ dep l),
        monomial (Finsupp.single (aux_sym_353 l k k.2) (p ^ 0 * j)) ((c j : A) * (ν ^ p ^ (k : ℕ)) ^ j) :
          AuxStruct4 A dep).coeff (Finsupp.single v 1) = if aux_sym_353 l k k.2 = v then ν ^ p ^ (k : ℕ) else 0 :=
      fun k => by
      rw [coeff_sum, Finset.sum_eq_single_of_mem 1]
      · by_cases aux_sym_6589 : aux_sym_353 l k k.2 = v
        · subst aux_sym_6589
          simp [hc.one]
        · rw [if_neg aux_sym_6589, coeff_monomial, if_neg]
          rwa [pow_zero, one_mul, Finsupp.single_left_inj one_ne_zero]
      · exact Finset.mem_range.2 (one_lt_pow₀ hp1 (by have := k.2; omega))
      · intro j _ hj
        rw [coeff_monomial, if_neg]
        rw [pow_zero, one_mul, Finsupp.single_eq_single_iff]
        rintro (⟨-, h⟩ | ⟨-, h⟩) <;> omega
    simp only [key]
    split_ifs with h
    · rw [Fintype.sum_eq_single ⟨v.1.2, h ▸ v.2⟩, if_pos]
      · exact Subtype.ext (Prod.ext h.symm rfl)
      · intro k hk
        rw [if_neg]
        rintro rfl
        exact hk rfl
    · refine Finset.sum_eq_zero fun k _ => if_neg ?_
      rintro rfl
      exact h rfl
  · intro k _
    rw [map_sum, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 (pow_pos (by omega) _))]
    · simp [hc.zero]
    · intro j _ hj
      rw [constantCoeff_monomial, if_neg]
      simpa using hj

end fac

theorem aux_lem_4025 {c : ℕ → ℕ} (hc : WittStruct2 p c) {A : Type} [CommRing A] (hp : (p : A) = 0) (l : ι)
    (i : ℕ) {ν : A} (hν : ν ^ p ^ dep l = 0) : AuxNs1793 p (aux_sym_111 p dep c l i ν) where
  zero := by
    rw [← aux_lem_19101 (p := p), alg_hom_lem_123 hp]
    refine eq_of_coeff_lem_10 hc.zero fun k => ?_
    simp [coeff_eq_lem_150 hp, (Fact.out : p.Prime).ne_zero]
  add S _ _ x y := by
    rw [alg_hom_lem_123 hp, alg_hom_lem_123 hp, alg_hom_lem_123 hp, aux_eq_lem_6676]
    exact hc.add S (aux_eq_zero_lem_16 hp S) (dep l) _ (by rw [← map_pow, hν, map_zero]) _ _

theorem coeff_eq_lem_182 (c : ℕ → ℕ) {A : Type} [CommRing A] (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A)
    (I : aux_sym_87 dep) (hI : (aux_sym_111 p dep c l i ν).coeff I ≠ 0) :
    ∃ s z : ℕ, aux_sym_8248 p I = Pi.single l (p ^ i * s) ∧ (aux_sym_111 p dep c l i ν).coeff I = z * ν ^ s := by
  have h₀ : (Pi.single l (p ^ i) : ι → ℕ) ≠ 0 := fun h =>
    pow_ne_zero i (Fact.out : p.Prime).ne_zero (by simpa using congrFun h l)
  have hν : ν ∈ auxDef_9027 (Pi.single l (p ^ i)) ν (Pi.single l (p ^ i)) :=
    AddSubmonoid.subset_closure ⟨1, (one_smul _ _).symm, (pow_one ν).symm⟩
  obtain ⟨s, z, hs, hz⟩ := aux_eq_lem_9357 h₀ (aux_mem_lem_1696 (c := c) hp hν I) hI
  exact ⟨s, z, by rw [hs, ← Pi.single_smul', smul_eq_mul, mul_comm], hz⟩

theorem AuxNs1793.aux_eq_lem_12038 {A : Type} [CommRing A] (hp : (p : A) = 0) {T : AuxStruct4 A dep} (h : AuxNs1793 p T)
    (h1 : ∀ v, T.coeff (Finsupp.single v 1) = 0) : ∃ T' : AuxStruct4 A dep, AuxNs1793 p T' ∧ expand p T' = T :=
  AuxNs4078.aux_eq_lem_12038 hp h h1

private theorem AuxNs1793.coeff_prod_eq_zero_lem {c : ℕ → ℕ} (hc : WittStruct2 p c) (K : Type) [CommRing K] {A : Type}
    [CommRing A] [Algebra K A] (hp : (p : A) = 0) {T : AuxStruct4 A dep} (h : AuxNs1793 p T) :
    ∃ (ν : ι → A) (T' : AuxStruct4 A dep), (∀ l, ν l ∈ submoduleCoeffDef p K T (Pi.single l (p ^ 0))) ∧
      (∀ l, ν l ^ p ^ dep l = 0) ∧ AuxNs1793 p T' ∧ (∀ I, T'.coeff I ∈ submoduleCoeffDef p K T (p • aux_sym_8248 p I)) ∧
      T = expand p T' * ∏ l, aux_sym_111 p dep c l 0 (ν l) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have := aux_lem_23944 (p := p) K h
  set ν : ι → A := fun l => if h0 : 0 < dep l then T.coeff (Finsupp.single (aux_sym_353 l 0 h0) 1) else 0
    with hν
  have h_step_31800 : ∀ l, ν l ∈ submoduleCoeffDef p K T (Pi.single l (p ^ 0)) := fun l => by
    by_cases h0 : 0 < dep l
    · have hm := coeff_mem_lem_14 (p := p) K T (Finsupp.single (aux_sym_353 l 0 h0) 1)
      rw [finsupp_eq_lem_52, one_mul] at hm
      simpa only [hν, dif_pos h0] using hm
    · simpa only [hν, dif_neg h0] using zero_mem _
  have h_step_38248 : ∀ l, ν l ^ p ^ dep l = 0 := fun l => by
    by_cases h0 : 0 < dep l
    · simpa only [hν, dif_pos h0] using coeff_finsupp_eq_zero_lem hp h l h0
    · simp [hν, dif_neg h0, hp0]
  set F := ∏ l, aux_sym_111 p dep c l 0 (ν l) with h_step_23018
  have hfac : ∀ l, AuxNs1793 p (aux_sym_111 p dep c l 0 (ν l)) := fun l => aux_lem_4025 hc hp l 0 (h_step_38248 l)
  have hF : AuxNs1793 p F := (aux_iff_lem_867).1 (prod_mem fun l _ => (aux_iff_lem_867).2 (hfac l))
  set e := p ^ ∑ l, dep l
  have h_step_46593 : F ^ e = 1 := by
    rw [h_step_23018, ← Finset.prod_pow]
    refine Finset.prod_eq_one fun l _ => ?_
    obtain ⟨m, hm⟩ : p ^ dep l ∣ e :=
      pow_dvd_pow p (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
    rw [hm, pow_mul, aux_eq_lem_3906 hc.zero hp l 0 (h_step_38248 l), one_pow]
  set U := T * F ^ (e - 1) with h_step_35600
  have hU : AuxNs1793 p U :=
    (aux_iff_lem_867).1 (MulMemClass.mul_mem ((aux_iff_lem_867).2 h) (pow_mem ((aux_iff_lem_867).2 hF) _))
  have h_step_41299 : U * F = T := by
    rw [h_step_35600, mul_assoc, ← pow_succ,
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ hp0)), h_step_46593, mul_one]
  have aux_sym_8118 : ∀ v, U.coeff (Finsupp.single v 1) = 0 := fun v => by
    have h0 : 0 < dep v.1.1 := by have := v.2; omega
    have aux_sym_6589 := congrArg (fun Q => Q.coeff (Finsupp.single v 1)) h_step_41299
    rw [coeff_finsupp_lem, hF.zero, hU.zero, mul_one, one_mul, h_step_23018,
      coeff_finsupp_eq_of_finset_lem v _ fun l _ => (hfac l).zero] at aux_sym_6589
    simp only [coeff_finsupp_eq_lem_18 hc hp, Finset.sum_ite_eq, Finset.mem_univ, if_true, hν, dif_pos h0,
      ← coeff_finsupp_eq_lem_20 hp h v.1.1 h0 v.1.2 v.2] at aux_sym_6589
    change U.coeff (Finsupp.single v 1) + T.coeff (Finsupp.single v 1) = _ at aux_sym_6589
    linear_combination aux_sym_6589
  obtain ⟨T', hT', aux_sym_4200⟩ := AuxNs4078.aux_eq_lem_12038 hp hU aux_sym_8118
  have h_step_44436 : T ∈ AuxNs199 p dep (submoduleCoeffDef p K T) := fun I => coeff_mem_lem_14 K T I
  have h_step_19659 : F ∈ AuxNs199 p dep (submoduleCoeffDef p K T) := prod_mem fun l _ => aux_mem_lem_1696 hp (h_step_31800 l)
  refine ⟨ν, T', h_step_31800, h_step_38248, hT', fun I => ?_, by rw [aux_sym_4200, h_step_41299]⟩
  rw [← coeff_expand_smul (p := p) (hp := hp0), aux_sym_4200, ← aux_eq_lem_1820]
  exact MulMemClass.mul_mem h_step_44436 (pow_mem h_step_19659 _) (p • I)

theorem AuxNs1793.aux_lem_7490 {c : ℕ → ℕ} (hc : WittStruct2 p c) (K : Type) [Field K] [CharP K p] {A : Type}
    [CommRing A] [Algebra K A] {T : AuxStruct4 A dep} (h : AuxNs1793 p T) (M : ℕ)
    (hM : ∀ I l, p ^ M ≤ aux_sym_8248 p I l → T.coeff I = 0) :
    ∃ ν : ι → ℕ → A, (∀ l i, ν l i ∈ submoduleCoeffDef p K T (Pi.single l (p ^ i))) ∧
      (∀ l i, ν l i ^ p ^ dep l = 0) ∧ T = ∏ l, ∏ i ∈ Finset.range M, aux_sym_111 p dep c l i (ν l i) := by
  have hp : (p : A) = 0 := by rw [← map_natCast (algebraMap K A), CharP.cast_eq_zero, map_zero]
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  induction M generalizing T with
  | zero =>
    refine ⟨fun _ _ => 0, fun _ _ => zero_mem _, fun _ _ => zero_pow (pow_ne_zero _ hp0), ?_⟩
    simp only [Finset.range_zero, Finset.prod_empty, Finset.prod_const_one]
    ext I
    rw [coeff_one]
    split_ifs with hI
    · exact hI ▸ h.zero
    · obtain ⟨l, hl⟩ := aux_le_lem_7927 (Fact.out : p.Prime).pos (Ne.symm hI)
      exact hM I l (by rwa [pow_zero])
  | succ M ih =>
    obtain ⟨h_step_20693, T', h_step_24295, h_step_27045, hT', hcoeff, h_step_54640⟩ := h.coeff_prod_eq_zero_lem hc K hp
    have hcp : ∀ w, submoduleCoeffDef p K T' w ≤ submoduleCoeffDef p K T (p • w) := fun w =>
      Submodule.span_le.2 fun x ⟨I, hI, hx⟩ => hx ▸ hI ▸ hcoeff I
    have hM' : ∀ I l, p ^ M ≤ aux_sym_8248 p I l → T'.coeff I = 0 := fun I l hl => by
      have hbot : submoduleCoeffDef p K T (p • aux_sym_8248 p I) = ⊥ := by
        refine Submodule.span_eq_bot.2 ?_
        rintro _ ⟨J, aux_sym_5952, rfl⟩
        refine hM J l ?_
        rw [aux_sym_5952, Pi.smul_apply, smul_eq_mul, pow_succ, mul_comm]
        exact Nat.mul_le_mul_left p hl
      exact (Submodule.mem_bot K).1 (hbot ▸ hcoeff I)
    obtain ⟨ν', hν', h_step_9237, h_step_7221⟩ := ih hT' hM'
    refine ⟨fun l i => Nat.casesOn (motive := fun _ => A) i (h_step_20693 l) (ν' l), fun l i => ?_,
      fun l i => ?_, ?_⟩
    · cases i with
      | zero => exact h_step_24295 l
      | succ i =>
        have hm := hcp _ (hν' l i)
        rwa [← Pi.single_smul', smul_eq_mul, ← pow_succ'] at hm
    · cases i with
      | zero => exact h_step_27045 l
      | succ i => exact h_step_9237 l i
    · rw [h_step_54640, h_step_7221, map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [map_prod, Finset.prod_range_succ']
      simp only [aux_eq_lem_1343 hp]
      rfl

variable (p dep) in
def prodDef_70 (c : ℕ → ℕ) (K : Type) [CommRing K] (z : ι → ℤ) : AuxStruct4 K dep :=
  ∏ β : aux_sym_384 dep, wittFinsetCoeffDef_4 c (dep β.1.1) (wittDef_21 p (AuxStruct4 K dep) z β.1.1) (X β)

end aux_sym_4249.AuxNs4096.aux_sym_9450
