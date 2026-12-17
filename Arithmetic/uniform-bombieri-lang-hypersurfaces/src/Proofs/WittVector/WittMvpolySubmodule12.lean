module
public import Proofs.MvPolynomial.MvpolyPolySubmoduleDefs
public import Proofs.WittVector.WittPadicMvpoly
import Proofs.WittVector.WittMvpolyRingHomEq6
import Proofs.Derivation.DerivationMvpolySubmodule8

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

variable (p dep) in
def aux_sym_111 (c : ℕ → ℕ) {A : Type} [CommRing A] (l : ι) (i : ℕ) (ν : A) : AuxStruct4 A dep :=
  wittFinsetCoeffDef_4 c (dep l) (aux_sym_3628.aux_decl_111 (fun _ => i) (aux_sym_3790 p dep A) l) (C ν)

section wittFinsetCoeffDef_4
variable {c : ℕ → ℕ} {n : ℕ} {S : Type} [CommRing S] {ξ η : WittVector p S} {ν : S}

omit [Fact p.Prime] in
private theorem eq_of_coeff_lem_11 (h : ∀ k < n, ξ.coeff k = η.coeff k) : wittFinsetCoeffDef_4 c n ξ ν = wittFinsetCoeffDef_4 c n η ν :=
  Finset.prod_congr rfl fun k hk => by rw [h k (Finset.mem_range.1 hk)]

private theorem finset_sum_eq_lem_5 (hc : c 0 = 1) (n : ℕ) : ∑ i ∈ Finset.range (p ^ n), (c i : S) * 0 ^ i = 1 := by
  rw [Finset.sum_eq_single 0 (fun i _ hi => by rw [zero_pow hi, mul_zero])
    fun h => absurd (Finset.mem_range.2 (Nat.pow_pos (Fact.out : p.Prime).pos)) h, hc]
  simp

private theorem eq_of_coeff_lem_10 (hc : c 0 = 1) (h : ∀ k, ξ.coeff k * ν ^ p ^ k = 0) : wittFinsetCoeffDef_4 c n ξ ν = 1 :=
  Finset.prod_eq_one fun k _ => by rw [h k, finset_sum_eq_lem_5 hc]

private theorem aux_eq_lem_10652 (hc : c 0 = 1) (hp : (p : S) = 0) (hν : ν ^ p ^ n = 0) : wittFinsetCoeffDef_4 c n ξ ν ^ p ^ n = 1 := by
  have h : ν ∣ wittFinsetCoeffDef_4 c n ξ ν - 1 := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, witt_eq_of_ring_hom_lem_11,
      eq_of_coeff_lem_10 hc, sub_self]
    intro k
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self ν),
      zero_pow (Nat.pow_pos (Fact.out : p.Prime).pos).ne', mul_zero]
  obtain ⟨u, hu⟩ := h
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq (Fact.out : p.Prime) 1 (ν * u) n
  rw [eq_add_of_sub_eq' hu, hr, mul_pow, hν, hp]
  simp

end wittFinsetCoeffDef_4

section fac
variable {c : ℕ → ℕ} {A : Type} [CommRing A]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem coeff_eq_lem_104 (l : ι) (k : ℕ) (h : k < dep l) : (aux_sym_3790 p dep A l).coeff k = X (AuxNs4078.aux_sym_353 l k h) :=
  AuxNs4078.coeff_lem_44 (AuxNs4078.aux_sym_353 l k h)

omit [Fintype ι] [DecidableEq ι] in
private theorem alg_hom_lem_123 (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A) {S : Type} [CommRing S] [Algebra A S]
    (z : aux_sym_3628 p ι S) :
    ev A dep z (aux_sym_111 p dep c l i ν) = wittFinsetCoeffDef_4 c (dep l) (aux_sym_3628.aux_decl_111 (fun _ => i) z l) (algebraMap A S ν) := by
  have h := witt_eq_of_ring_hom_lem_11 c (dep l) (ev A dep z : AuxStruct4 A dep →+* S) (aux_sym_3628.aux_decl_111 (fun _ => i) (aux_sym_3790 p dep A) l) (C ν)
  have hC : (ev A dep z : AuxStruct4 A dep →+* S) (C ν) = algebraMap A S ν := (ev A dep z).commutes ν
  rw [hC] at h
  refine h.trans (eq_of_coeff_lem_11 fun k hk => ?_)
  rw [WittVector.map_coeff, AuxNs4078.coeff_eq_lem_150 (AuxNs4078.aux_eq_zero_lem_16 hp _), AuxNs4078.coeff_eq_lem_150 (AuxNs4078.aux_eq_zero_lem_16 hp _),
    map_pow, coeff_eq_lem_104 l k hk, RingHom.coe_coe, aux_lem_23598]
  rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem aux_lem_9011 (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A) :
    aux_sym_111 p dep c l i ν = ∏ k : Fin (dep l), ∑ j ∈ Finset.range (p ^ dep l),
      monomial (Finsupp.single (AuxNs4078.aux_sym_353 l k k.2) (p ^ i * j)) (c j * (ν ^ p ^ (k : ℕ)) ^ j) := by
  rw [aux_sym_111, wittFinsetCoeffDef_4, Finset.prod_range]
  refine Finset.prod_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  rw [AuxNs4078.coeff_eq_lem_150 (AuxNs4078.aux_eq_zero_lem_16 hp _), coeff_eq_lem_104 l k k.2, ← C_mul_X_pow_eq_monomial]
  simp only [map_mul, map_pow, map_natCast]
  ring

omit [Fintype ι] in
private theorem aux_mem_lem_1696 {σ : Type} [SetLike σ A] [AddSubmonoidClass σ A] {Φ : (ι → ℕ) → σ}
    [SetLike.GradedMonoid Φ] (hp : (p : A) = 0) {l : ι} {i : ℕ} {ν : A} (hν : ν ∈ Φ (Pi.single l (p ^ i))) :
    aux_sym_111 p dep c l i ν ∈ AuxNs4078.AuxNs199 p dep Φ := by
  rw [aux_lem_9011 hp]
  refine prod_mem fun k _ => sum_mem fun j _ => AuxNs4078.aux_mem_lem_1820 ?_
  have e : aux_sym_8248 p (Finsupp.single (AuxNs4078.aux_sym_353 l k k.2) (p ^ i * j)) =
      (p ^ (k : ℕ) * j) • (Pi.single l (p ^ i) : ι → ℕ) := by
    rw [AuxNs4078.finsupp_eq_lem_52, ← Pi.single_smul, smul_eq_mul]
    congr 1
    ring
  rw [e, ← nsmul_eq_mul, ← pow_mul]
  exact nsmul_mem (SetLike.pow_mem_graded _ hν) _

omit [Fintype ι] [DecidableEq ι] in
private theorem aux_eq_lem_3906 (hc : c 0 = 1) (hp : (p : A) = 0) (l : ι) (i : ℕ) {ν : A} (hν : ν ^ p ^ dep l = 0) :
    aux_sym_111 p dep c l i ν ^ p ^ dep l = 1 :=
  aux_eq_lem_10652 hc (AuxNs4078.aux_eq_zero_lem_16 hp _) (by rw [← map_pow, hν, map_zero])

omit [Fintype ι] [DecidableEq ι] in
private theorem aux_eq_lem_1343 (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A) :
    expand p (aux_sym_111 p dep c l i ν) = aux_sym_111 p dep c l (i + 1) ν := by
  rw [← aux_eq_lem_5603 (p := p) (expand p _), ← AuxNs4078.aux_eq_lem_6201 hp, alg_hom_lem_123 hp]
  rfl

omit [Fintype ι] in
private theorem coeff_finsupp_eq_lem_18 (hc : WittStruct2 p c) (hp : (p : A) = 0) (l : ι) (ν : A) (v : aux_sym_384 dep) :
    (aux_sym_111 p dep c l 0 ν).coeff (Finsupp.single v 1) = if v.1.1 = l then ν ^ p ^ v.1.2 else 0 := by
  have hconst : ∀ k : Fin (dep l), constantCoeff (∑ j ∈ Finset.range (p ^ dep l),
      monomial (Finsupp.single (AuxNs4078.aux_sym_353 l k k.2) (p ^ 0 * j)) (c j * (ν ^ p ^ (k : ℕ)) ^ j)) = 1 := fun k => by
    rw [map_sum, ← finset_sum_eq_lem_5 (p := p) hc.zero (dep l)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases eq_or_ne j 0 with rfl | hj
    · simp
    · simp [constantCoeff_monomial, hj]
  have aux_sym_8385 : ∀ k : Fin (dep l), (∑ j ∈ Finset.range (p ^ dep l),
      monomial (Finsupp.single (AuxNs4078.aux_sym_353 l k k.2) (p ^ 0 * j)) (c j * (ν ^ p ^ (k : ℕ)) ^ j) : AuxStruct4 A dep).coeff
        (Finsupp.single v 1) = if AuxNs4078.aux_sym_353 l k k.2 = v then ν ^ p ^ (k : ℕ) else 0 := fun k => by
    have h1 : 1 ∈ Finset.range (p ^ dep l) :=
      Finset.mem_range.2 (Nat.one_lt_pow k.pos.ne' (Fact.out : p.Prime).one_lt)
    rw [coeff_sum, Finset.sum_eq_single_of_mem 1 h1]
    · simp [coeff_monomial, hc.one, Finsupp.single_left_inj]
    · intro j _ hj
      simp [coeff_monomial, Finsupp.single_eq_single_iff, hj]
  rw [aux_lem_9011 hp, AuxNs4078.coeff_finsupp_eq_of_finset_lem v _ fun k _ => hconst k, Finset.sum_congr rfl fun k _ => aux_sym_8385 k]
  obtain ⟨⟨l', k'⟩, aux_sym_6589⟩ := v
  split_ifs with h
  · obtain rfl : l' = l := h
    rw [Finset.sum_eq_single_of_mem ⟨k', aux_sym_6589⟩ (Finset.mem_univ _)]
    · exact ite_eq_left rfl
    · exact fun k _ hk => ite_eq_right fun e => hk (Fin.ext (congrArg (fun u : aux_sym_384 dep => u.1.2) e))
  · exact Finset.sum_eq_zero fun k _ => ite_eq_right fun e => h (congrArg (fun u : aux_sym_384 dep => u.1.1) e).symm

end fac

theorem aux_lem_4025 {c : ℕ → ℕ} (hc : WittStruct2 p c) {A : Type} [CommRing A] (hp : (p : A) = 0) (l : ι) (i : ℕ) {ν : A}
    (hν : ν ^ p ^ dep l = 0) : AuxNs1793 p (aux_sym_111 p dep c l i ν) := by
  refine ⟨?_, fun S _ _ x y => ?_⟩
  · rw [← aux_lem_19101 (p := p), alg_hom_lem_123 hp]
    refine eq_of_coeff_lem_10 hc.zero fun k => ?_
    rw [AuxNs4078.coeff_eq_lem_150 hp, Pi.zero_apply, WittVector.zero_coeff,
      zero_pow (Nat.pow_pos (Fact.out : p.Prime).pos).ne', zero_mul]
  · rw [alg_hom_lem_123 hp, alg_hom_lem_123 hp, alg_hom_lem_123 hp, AuxNs4078.aux_eq_lem_6676, Pi.add_apply]
    exact hc.add S (AuxNs4078.aux_eq_zero_lem_16 hp S) _ _ (by rw [← map_pow, hν, map_zero]) _ _

theorem coeff_eq_lem_182 (c : ℕ → ℕ) {A : Type} [CommRing A] (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A) (I : aux_sym_87 dep)
    (hI : (aux_sym_111 p dep c l i ν).coeff I ≠ 0) :
    ∃ s z : ℕ, aux_sym_8248 p I = Pi.single l (p ^ i * s) ∧ (aux_sym_111 p dep c l i ν).coeff I = z * ν ^ s := by
  have hν : ν ∈ AuxNs4078.auxDef_9027 (Pi.single l (p ^ i)) ν (Pi.single l (p ^ i)) :=
    AddSubmonoid.subset_closure ⟨1, (one_smul _ _).symm, (pow_one _).symm⟩
  have h0 : (Pi.single l (p ^ i) : ι → ℕ) ≠ 0 :=
    Pi.single_ne_zero_iff.2 (Nat.pow_pos (Fact.out : p.Prime).pos).ne'
  obtain ⟨s, z, hs, hz⟩ := AuxNs4078.aux_eq_lem_9357 h0 (aux_mem_lem_1696 hp hν I) hI
  exact ⟨s, z, by rw [hs, ← Pi.single_smul, smul_eq_mul, mul_comm], hz⟩

theorem AuxNs1793.aux_eq_lem_12038 {A : Type} [CommRing A] (hp : (p : A) = 0) {T : AuxStruct4 A dep} (h : AuxNs1793 p T)
    (h1 : ∀ v, T.coeff (Finsupp.single v 1) = 0) : ∃ T' : AuxStruct4 A dep, AuxNs1793 p T' ∧ expand p T' = T :=
  AuxNs4078.aux_eq_lem_12038 hp h h1

private theorem AuxNs1793.coeff_prod_eq_zero_lem {c : ℕ → ℕ} (hc : WittStruct2 p c) (K : Type) [CommRing K] {A : Type} [CommRing A]
    [Algebra K A] (hp : (p : A) = 0) {T : AuxStruct4 A dep} (h : AuxNs1793 p T) :
    ∃ (ν : ι → A) (T' : AuxStruct4 A dep), (∀ l, ν l ∈ submoduleCoeffDef p K T (Pi.single l (p ^ 0))) ∧ (∀ l, ν l ^ p ^ dep l = 0) ∧
      AuxNs1793 p T' ∧ (∀ I, T'.coeff I ∈ submoduleCoeffDef p K T (p • aux_sym_8248 p I)) ∧
      T = expand p T' * ∏ l, aux_sym_111 p dep c l 0 (ν l) := by
  have := AuxNs4078.aux_lem_23944 K h
  let ν : ι → A := fun l => if h0 : 0 < dep l then T.coeff (Finsupp.single (AuxNs4078.aux_sym_353 l 0 h0) 1) else 0
  have hmem : ∀ l, ν l ∈ submoduleCoeffDef p K T (Pi.single l (p ^ 0)) := fun l => by
    simp only [ν]
    split_ifs with h0
    · have := AuxNs4078.coeff_mem_lem_14 (p := p) K T (Finsupp.single (AuxNs4078.aux_sym_353 l 0 h0) 1)
      rwa [AuxNs4078.finsupp_eq_lem_52, one_mul] at this
    · exact zero_mem _
  have hnil : ∀ l, ν l ^ p ^ dep l = 0 := fun l => by
    simp only [ν]
    split_ifs with h0
    · exact AuxNs4078.coeff_finsupp_eq_zero_lem hp h l h0
    · exact zero_pow (Nat.pow_pos (Fact.out : p.Prime).pos).ne'
  have hfac : ∀ l, AuxNs1793 p (aux_sym_111 p dep c l 0 (ν l)) := fun l => aux_lem_4025 hc hp l 0 (hnil l)
  set G : AuxStruct4 A dep := ∏ l, aux_sym_111 p dep c l 0 (ν l) with hG
  have h_step_2531 : ∀ v, G.coeff (Finsupp.single v 1) = T.coeff (Finsupp.single v 1) := fun v => by
    have h0 : 0 < dep v.1.1 := Nat.zero_lt_of_lt v.2
    rw [hG, AuxNs4078.coeff_finsupp_eq_of_finset_lem v _ fun l _ => (hfac l).zero,
      Finset.sum_congr rfl fun l _ => coeff_finsupp_eq_lem_18 hc hp l (ν l) v, Finset.sum_ite_eq,
      ite_eq_left (Finset.mem_univ _)]
    simp only [ν, dite_eq_left h0]
    exact (AuxNs4078.coeff_finsupp_eq_lem_20 hp h v.1.1 h0 v.1.2 v.2).symm
  have aux_sym_4939 : constantCoeff G = 1 := by rw [hG, map_prod, Finset.prod_eq_one fun l _ => (hfac l).zero]
  let H : AuxStruct4 A dep := ∏ l, aux_sym_111 p dep c l 0 (ν l) ^ (p ^ dep l - 1)
  have hHG : H * G = 1 := by
    rw [hG, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun l _ => ?_
    rw [← pow_succ, Nat.sub_add_cancel (Nat.pow_pos (Fact.out : p.Prime).pos), aux_eq_lem_3906 hc.zero hp l 0 (hnil l)]
  have hT : T * H * G = T := by rw [mul_assoc, hHG, mul_one]
  have h_step_32104 : AuxNs1793 p (T * H) :=
    (AuxNs4078.aux_decl_572 p dep A).mul_mem h (prod_mem fun l _ => pow_mem (AuxNs4078.aux_iff_lem_867.2 (hfac l)) _)
  have hiso : T * H ∈ AuxNs4078.AuxNs199 p dep (submoduleCoeffDef p K T) :=
    (AuxNs4078.AuxNs199 p dep _).mul_mem (AuxNs4078.coeff_mem_lem_14 K T) (prod_mem fun l _ => pow_mem (aux_mem_lem_1696 hp (hmem l)) _)
  have aux_sym_8385 : ∀ v, (T * H).coeff (Finsupp.single v 1) = 0 := fun v => by
    have := AuxNs4078.coeff_finsupp_lem v (T * H) G
    rw [hT, aux_sym_4939, h_step_32104.zero, mul_one, one_mul, h_step_2531] at this
    exact left_eq_add.1 (this.trans (add_comm _ _))
  obtain ⟨T', hT', e⟩ := h_step_32104.aux_eq_lem_12038 hp aux_sym_8385
  refine ⟨ν, T', hmem, hnil, hT', fun I => ?_, by rw [e, hT]⟩
  rw [← coeff_expand_smul p (Fact.out : p.Prime).ne_zero, e, ← AuxNs4078.aux_eq_lem_1820]
  exact hiso _

theorem AuxNs1793.aux_lem_7490 {c : ℕ → ℕ} (hc : WittStruct2 p c) (K : Type) [Field K] [CharP K p] {A : Type} [CommRing A]
    [Algebra K A] {T : AuxStruct4 A dep} (h : AuxNs1793 p T) (M : ℕ) (hM : ∀ I l, p ^ M ≤ aux_sym_8248 p I l → T.coeff I = 0) :
    ∃ ν : ι → ℕ → A, (∀ l i, ν l i ∈ submoduleCoeffDef p K T (Pi.single l (p ^ i))) ∧ (∀ l i, ν l i ^ p ^ dep l = 0) ∧
      T = ∏ l, ∏ i ∈ Finset.range M, aux_sym_111 p dep c l i (ν l i) := by
  have hp : (p : A) = 0 := AuxNs4078.aux_eq_zero_lem_16 (CharP.cast_eq_zero K p) A
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  induction M generalizing T with
  | zero =>
    refine ⟨0, fun _ _ => zero_mem _, fun l _ => zero_pow (Nat.pow_pos hp0).ne', ?_⟩
    simp only [Finset.range_zero, Finset.prod_empty, Finset.prod_const_one]
    ext I
    rw [coeff_one]
    split_ifs with hI
    · exact hI ▸ h.zero
    · obtain ⟨l, hl⟩ := AuxNs4078.aux_le_lem_7927 hp0 (Ne.symm hI)
      exact hM I l (by rwa [pow_zero])
  | succ M ih =>
    obtain ⟨h_step_20693, T', hmem, hnil, hT', hcoeff, e⟩ := h.coeff_prod_eq_zero_lem hc K hp
    have hle : ∀ w, submoduleCoeffDef p K T' w ≤ submoduleCoeffDef p K T (p • w) := fun w => Submodule.span_le.2 <| by
      rintro _ ⟨I, rfl, rfl⟩
      exact hcoeff I
    have hM' : ∀ I l, p ^ M ≤ aux_sym_8248 p I l → T'.coeff I = 0 := fun I l hl => by
      have : submoduleCoeffDef p K T (p • aux_sym_8248 p I) ≤ ⊥ := Submodule.span_le.2 <| by
        rintro _ ⟨J, aux_sym_5952, rfl⟩
        refine hM J l ?_
        rw [aux_sym_5952, pow_succ', Pi.smul_apply, smul_eq_mul]
        exact Nat.mul_le_mul_left p hl
      exact this (hcoeff I)
    obtain ⟨ν, hν, h_step_2457, e'⟩ := ih hT' hM'
    refine ⟨fun l i => Nat.casesOn i (h_step_20693 l) (ν l), fun l i => ?_, fun l i => ?_, ?_⟩
    · cases i with
      | zero => exact hmem l
      | succ i =>
        have := hle _ (hν l i)
        rwa [← Pi.single_smul, smul_eq_mul, ← pow_succ'] at this
    · cases i with
      | zero => exact hnil l
      | succ i => exact h_step_2457 l i
    · rw [e, e', map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [Finset.prod_range_succ', map_prod, Finset.prod_congr rfl fun i _ => aux_eq_lem_1343 hp l i (ν l i)]
      rfl

variable (p dep) in
def prodDef_70 (c : ℕ → ℕ) (K : Type) [CommRing K] (z : ι → ℤ) : AuxStruct4 K dep :=
  ∏ β : aux_sym_384 dep, wittFinsetCoeffDef_4 c (dep β.1.1) (wittDef_21 p (AuxStruct4 K dep) z β.1.1) (X β)

end aux_sym_4249.AuxNs4096.aux_sym_9450
