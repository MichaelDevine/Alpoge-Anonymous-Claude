module
public import Proofs.WittVector.WittMvpolySubmodule123
public import Proofs.MvPolynomial.MvpolyFinrankSubmodule18

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs944
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type}
  [Field K] {A : Type} [CommRing A] [Algebra K A] {T : AuxStruct4 A dep} {ν : ι → ℕ → A} {c : ℕ → ℕ}

variable (K dep) in
def gen (ν : ι → ℕ → A) : AuxStruct4 K dep →ₐ[K] A := aeval fun β => ν β.1.1 (aux_decl_442 β).1.2

omit [Fintype ι] [DecidableEq ι] in
theorem aux_eq_lem_12299 (β : aux_sym_384 dep) : gen dep K ν (X β) = ν β.1.1 (aux_decl_442 β).1.2 := by
  rw [gen, aeval_X]

omit [Fintype ι] in
theorem aux_mem_lem_1706 (h : AuxNs1793 p T) : (1 : A) ∈ submoduleCoeffDef p K T 0 := by
  rw [← h.zero]
  exact Submodule.subset_span ⟨0, aux_lem_9788, rfl⟩

theorem aux_mem_lem_2767 (h : AuxNs1793 p T) {x : A} {w : ι → ℕ} (hx : x ∈ submoduleCoeffDef p K T w) (s : ℕ) :
    x ^ s ∈ submoduleCoeffDef p K T (s • w) := by
  induction s with
  | zero => rw [pow_zero, zero_smul]; exact aux_mem_lem_1706 h
  | succ s ih => simpa only [pow_succ, succ_nsmul] using h.aux_mem_lem_20 K ih hx

theorem aux_mem_lem_92 (h : AuxNs1793 p T) (hν : ∀ l i, ν l i ∈ submoduleCoeffDef p K T (Pi.single l (p ^ i)))
    (a : aux_sym_87 dep) : gen dep K ν (monomial a 1) ∈ submoduleCoeffDef p K T (aux_decl_893 p a) := by
  induction a using Finsupp.induction with
  | zero => simpa only [aux_eq_zero_lem_1271, monomial_zero', map_one] using aux_mem_lem_1706 h
  | single_add v s a _ _ ih =>
    rw [monomial_single_add, map_mul, map_pow, aux_eq_lem_12299, aux_eq_lem_14611, finsupp_eq_lem_99, mul_comm _ s,
      ← smul_eq_mul s, Pi.single_smul]
    exact h.aux_mem_lem_20 K (aux_mem_lem_2767 h (hν _ _) s) ih

variable (p K dep ν) in
def hom (w : ι → ℕ) : Submodule K A :=
  (restrictSupport K {a : aux_sym_87 dep | aux_decl_893 p a = w}).map (gen dep K ν).toLinearMap

omit [Fact p.Prime] [Fintype ι] in
theorem aux_mem_lem_2312 (a : aux_sym_87 dep) : gen dep K ν (monomial a 1) ∈ hom p dep K ν (aux_decl_893 p a) :=
  Submodule.mem_map_of_mem ((monomial_mem_restrictSupport K).2 (Or.inl rfl))

omit [Fact p.Prime] [Fintype ι] in
theorem aux_mem_lem_731 : (1 : A) ∈ hom p dep K ν 0 := by
  simpa only [aux_eq_zero_lem_1271, monomial_zero', map_one] using
    aux_mem_lem_2312 (p := p) (K := K) (ν := ν) (0 : aux_sym_87 dep)

omit [Fact p.Prime] [Fintype ι] in
theorem aux_mem_lem_1503 {w w' : ι → ℕ} {x y : A} (hx : x ∈ hom p dep K ν w)
    (hy : y ∈ hom p dep K ν w') : x * y ∈ hom p dep K ν (w + w') := by
  rcases hx with ⟨Q, hQ, rfl⟩
  rcases hy with ⟨R, hR, rfl⟩
  refine ⟨Q * R, fun a ha => ?_, map_mul (gen dep K ν) Q R⟩
  obtain ⟨b, hb, b', hb', rfl⟩ := aux_eq_lem_6317 ha
  exact (aux_eq_lem_14611 b b').trans (congrArg₂ (· + ·) (hQ hb) (hR hb'))

omit [Fact p.Prime] [Fintype ι] in
theorem aux_mem_lem_1458 (hν : ∀ l i, dep l ≤ i → ν l i = 0) (l : ι) (i s : ℕ) :
    ν l i ^ s ∈ hom p dep K ν (Pi.single l (p ^ i * s)) := by
  rcases lt_or_ge i (dep l) with hi | hi
  · obtain ⟨v, aux_sym_6589⟩ : ∃ v : aux_sym_384 dep, v.1 = (l, i) := ⟨⟨(l, i), hi⟩, rfl⟩
    have := aux_mem_lem_2312 (p := p) (K := K) (ν := ν) (Finsupp.single (aux_decl_442 v) s)
    rw [finsupp_eq_lem_99, aux_eq_lem_37, ← X_pow_eq_monomial, map_pow, aux_eq_lem_12299, aux_eq_lem_37] at this
    rwa [show (aux_decl_442 v).1.1 = l from congrArg Prod.fst aux_sym_6589,
      show v.1.2 = i from congrArg Prod.snd aux_sym_6589] at this
  · cases s with
    | zero => simpa using aux_mem_lem_731
    | succ s => simp [hν l i hi]

variable (p K ν) in
def AuxNs427 (P : AuxStruct4 A dep) : Prop := ∀ I, P.coeff I ∈ hom p dep K ν (aux_sym_8248 p I)

omit [Fact p.Prime] [Fintype ι] in
theorem aux_lem_20515 : AuxNs427 p K ν (1 : AuxStruct4 A dep) := fun I => by
  rcases eq_or_ne I 0 with rfl | hI
  · simpa [aux_lem_9788] using aux_mem_lem_731
  · simp [coeff_one, Ne.symm hI]

omit [Fact p.Prime] [Fintype ι] in
theorem AuxNs427.mul {P R : AuxStruct4 A dep} (hP : AuxNs427 p K ν P) (hR : AuxNs427 p K ν R) :
    AuxNs427 p K ν (P * R) := fun I => by
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun q hq => ?_
  have := aux_mem_lem_1503 (hP q.1) (hR q.2)
  rwa [← aux_eq_lem_7971, Finset.HasAntidiagonal.mem_antidiagonal.1 hq] at this

theorem aux_lem_24785 (hp : (p : A) = 0) (hν : ∀ l i, dep l ≤ i → ν l i = 0) (l : ι) (i : ℕ) :
    AuxNs427 p K ν (aux_sym_111 p dep c l i (ν l i)) := fun I => by
  rcases eq_or_ne ((aux_sym_111 p dep c l i (ν l i)).coeff I) 0 with hI | hI
  · simp only [hI, Submodule.zero_mem]
  obtain ⟨s, z, hs, hz⟩ := coeff_eq_lem_182 c hp l i _ I hI
  simpa only [hs, hz, ← nsmul_eq_mul] using nsmul_mem (aux_mem_lem_1458 hν l i s) z

theorem prod_mem_lem_15 (hp : (p : A) = 0) (hν : ∀ l i, dep l ≤ i → ν l i = 0) (M : ℕ) :
    AuxNs427 p K ν (∏ l, ∏ i ∈ Finset.range M, aux_sym_111 p dep c l i (ν l i)) := by
  refine Finset.prod_induction _ (AuxNs427 p K ν) (fun _ _ => AuxNs427.mul) aux_lem_20515 fun l _ => ?_
  exact Finset.prod_induction _ _ (fun _ _ => AuxNs427.mul) aux_lem_20515 fun i _ => aux_lem_24785 hp hν l i

theorem eq_of_witt_lem_19 (hc : c 0 = 1) (n : ℕ) {S : Type} [CommRing S] (ξ : WittVector p S) :
    wittFinsetCoeffDef_4 c n ξ 0 = 1 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  refine Finset.prod_eq_one fun k _ => ?_
  rw [zero_pow (pow_pos hp k).ne', mul_zero, Finset.sum_eq_single_of_mem 0
    (Finset.mem_range.2 (pow_pos hp n)) fun i _ hi => by rw [zero_pow hi, mul_zero]]
  simp [hc]

omit [Fact p.Prime] in
theorem eq_of_coeff_lem_11 {n : ℕ} {S : Type} [CommRing S] {ξ η : WittVector p S}
    (h : ∀ k < n, ξ.coeff k = η.coeff k) (x : S) : wittFinsetCoeffDef_4 c n ξ x = wittFinsetCoeffDef_4 c n η x :=
  Finset.prod_congr rfl fun k hk => by rw [h k (Finset.mem_range.1 hk)]

theorem witt_coeff_eq_lem_16 {S : Type} [CommRing S] [CharP S p] (i : ℕ) (ξ : WittVector p S)
    (k : ℕ) :
    ((⇑(WittVector.frobenius (p := p) (R := S)))^[i] ξ).coeff k = ξ.coeff k ^ p ^ i := by
  induction i generalizing ξ with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply, ih, WittVector.coeff_frobenius_charP, ← pow_mul, pow_succ']

omit [Fintype ι] [DecidableEq ι] in
theorem aux_eq_lem_2618 [CharP A p] (z : ι → ℤ) (l : ι) (i : ℕ) (x : A) :
    ev A dep (wittDef_21 p A z) (aux_sym_111 p dep c l i x) = wittFinsetCoeffDef_4 c (dep l) (wittDef_21 p A z l) x := by
  have hfix (k : ℕ) : (wittDef_21 p A z l).coeff k ^ p ^ i = (wittDef_21 p A z l).coeff k := by
    rw [← witt_coeff_eq_lem_16, show (⇑(WittVector.frobenius (p := p) (R := A)))^[i] (wittDef_21 p A z l)
      = wittDef_21 p A z l from Function.iterate_fixed (map_intCast _ _) i]
  have hC : (ev A dep (wittDef_21 p A z) : AuxStruct4 A dep →+* A) (C x) = x := (ev A dep (wittDef_21 p A z)).commutes x
  refine (witt_eq_of_ring_hom_lem_11 c _ (ev A dep (wittDef_21 p A z) : AuxStruct4 A dep →+* A) _ _).trans ?_
  rw [hC]
  refine eq_of_coeff_lem_11 (fun k hk => ?_) x
  have hX : (ev A dep (wittDef_21 p A z) : AuxStruct4 A dep →+* A) (X ⟨(l, k), hk⟩) = (wittDef_21 p A z l).coeff k :=
    aux_lem_23598 _ _
  rw [WittVector.map_coeff, aux_sym_3628.aux_decl_111, witt_coeff_eq_lem_16, map_pow, aux_sym_3790, WittVector.coeff_mk,
    dite_eq_left hk, hX, hfix]

omit [DecidableEq ι] in
theorem finset_prod_eq_lem_13 {R : Type} [CommMonoid R] (g : ι → ℕ → R) (hg : ∀ l i, dep l ≤ i → g l i = 1)
    {M : ℕ} (hM : ∀ l, dep l ≤ M) :
    ∏ β : aux_sym_384 dep, g β.1.1 (aux_decl_442 β).1.2 = ∏ l, ∏ i ∈ Finset.range M, g l i := by
  calc ∏ β : aux_sym_384 dep, g β.1.1 (aux_decl_442 β).1.2 = ∏ β : aux_sym_384 dep, g β.1.1 β.1.2 :=
        Fintype.prod_equiv (Function.Involutive.toPerm aux_decl_442 aux_eq_lem_37) _ _ fun _ => rfl
    _ = ∏ v ∈ (Finset.univ ×ˢ Finset.range M).filter (fun v : ι × ℕ => v.2 < dep v.1), g v.1 v.2 :=
        (Finset.prod_subtype (F := (inferInstance : Fintype (aux_sym_384 dep))) _
          (fun v => by simpa using fun h => h.trans_le (hM v.1)) fun v : ι × ℕ => g v.1 v.2).symm
    _ = ∏ l, ∏ i ∈ Finset.range M, g l i := by
        rw [Finset.prod_filter_of_ne (f := fun v : ι × ℕ => g v.1 v.2)
          fun v _ aux_sym_6589 => not_le.1 fun h => aux_sym_6589 (hg _ _ h), Finset.prod_product']

omit [DecidableEq ι] in
theorem finset_prod_mem_lem [CharP K p] (hc : c 0 = 1) (hν : ∀ l i, dep l ≤ i → ν l i = 0) {M : ℕ}
    (hM : ∀ l, dep l ≤ M) (z : ι → ℤ) : gen dep K ν (prodDef_70 p dep c K z) =
      ev A dep (wittDef_21 p A z) (∏ l, ∏ i ∈ Finset.range M, aux_sym_111 p dep c l i (ν l i)) := by
  nontriviality A
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  simp only [map_prod, aux_eq_lem_2618]
  refine Eq.trans ?_ (finset_prod_eq_lem_13 (fun l i => wittFinsetCoeffDef_4 c (dep l) (wittDef_21 p A z l) (ν l i))
    (fun l i hi => by rw [hν l i hi, eq_of_witt_lem_19 hc]) hM)
  rw [prodDef_70, map_prod]
  refine Finset.prod_congr rfl fun β _ => (witt_eq_of_ring_hom_lem_11 c _ (gen dep K ν : AuxStruct4 K dep →+* A) _ _).trans ?_
  have aux_sym_2202 := congrFun (aux_sym_3628.eq_of_ring_hom_lem_69 (p := p) (gen dep K ν : AuxStruct4 K dep →+* A) z) β.1.1
  rw [RingHom.coe_coe, aux_eq_lem_12299]
  exact congrArg (fun ξ => wittFinsetCoeffDef_4 c (dep β.1.1) ξ (ν β.1.1 (aux_decl_442 β).1.2)) aux_sym_2202

omit [DecidableEq ι] in
theorem aux_eq_lem_7473 (hc : c 0 = 1) (z : ι → ℤ) : constantCoeff (prodDef_70 p dep c K z) = 1 := by
  simp only [prodDef_70, map_prod, witt_eq_of_ring_hom_lem_11, constantCoeff_X, eq_of_witt_lem_19 hc, Finset.prod_const_one]

end aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs944
