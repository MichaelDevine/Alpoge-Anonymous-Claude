module
public import Proofs.WittVector.WittMvpolySubmodule12
public import Proofs.MvPolynomial.MvpolyFinrankSubmodule5

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs944
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]
  {A : Type} [CommRing A] [Algebra K A] {T : AuxStruct4 A dep} {ν : ι → ℕ → A} {c : ℕ → ℕ}

variable (K dep) in
def gen (ν : ι → ℕ → A) : AuxStruct4 K dep →ₐ[K] A := aeval fun β => ν β.1.1 (aux_decl_442 β).1.2

omit [Fintype ι] [DecidableEq ι] in
theorem aux_eq_lem_12299 (β : aux_sym_384 dep) : gen dep K ν (X β) = ν β.1.1 (aux_decl_442 β).1.2 := aeval_X _ _

omit [Fintype ι] in
theorem aux_mem_lem_1706 (h : AuxNs1793 p T) : (1 : A) ∈ submoduleCoeffDef p K T 0 :=
  Submodule.subset_span ⟨0, aux_lem_9788, h.zero.symm⟩

theorem aux_mem_lem_2767 (h : AuxNs1793 p T) {x : A} {w : ι → ℕ} (hx : x ∈ submoduleCoeffDef p K T w) (s : ℕ) :
    x ^ s ∈ submoduleCoeffDef p K T (s • w) := by
  induction s with
  | zero => simpa using aux_mem_lem_1706 h
  | succ s ih => rw [pow_succ, succ_nsmul]; exact h.aux_mem_lem_20 K ih hx

theorem aux_mem_lem_92 (h : AuxNs1793 p T) (hν : ∀ l i, ν l i ∈ submoduleCoeffDef p K T (Pi.single l (p ^ i))) (a : aux_sym_87 dep) :
    gen dep K ν (monomial a 1) ∈ submoduleCoeffDef p K T (aux_decl_893 p a) := by
  induction a using Finsupp.induction_linear with
  | zero =>
    rw [aux_eq_zero_lem_1271, monomial_zero', map_one, map_one]
    exact aux_mem_lem_1706 h
  | add a b ha hb =>
    rw [aux_eq_lem_14611, ← one_mul (1 : K), ← monomial_mul_monomial, map_mul]
    exact h.aux_mem_lem_20 K ha hb
  | single v s =>
    rw [finsupp_eq_lem_99, ← X_pow_eq_monomial, map_pow, aux_eq_lem_12299, mul_comm, ← smul_eq_mul, Pi.single_smul]
    exact aux_mem_lem_2767 h (hν _ _) s

variable (p K dep ν) in
def hom (w : ι → ℕ) : Submodule K A := (restrictSupport K {a : aux_sym_87 dep | aux_decl_893 p a = w}).map (gen dep K ν).toLinearMap

omit [Fact p.Prime] [Fintype ι] in
theorem aux_mem_lem_2312 (a : aux_sym_87 dep) : gen dep K ν (monomial a 1) ∈ hom p dep K ν (aux_decl_893 p a) :=
  ⟨monomial a 1, (monomial_mem_restrictSupport K).2 (Or.inl rfl), rfl⟩

omit [Fact p.Prime] [Fintype ι] in
theorem aux_mem_lem_731 : (1 : A) ∈ hom p dep K ν 0 := by
  have := aux_mem_lem_2312 (p := p) (K := K) (ν := ν) (0 : aux_sym_87 dep)
  rwa [aux_eq_zero_lem_1271, monomial_zero', map_one, map_one] at this

omit [Fact p.Prime] [Fintype ι] in
theorem aux_mem_lem_1503 {w w' : ι → ℕ} {x y : A} (hx : x ∈ hom p dep K ν w) (hy : y ∈ hom p dep K ν w') :
    x * y ∈ hom p dep K ν (w + w') := by
  obtain ⟨Q, hQ, rfl⟩ := hx
  obtain ⟨R, hR, rfl⟩ := hy
  refine ⟨Q * R, fun a ha => ?_, map_mul (gen dep K ν) Q R⟩
  obtain ⟨b, hb, b', hb', rfl⟩ := aux_eq_lem_6317 ha
  rw [Set.mem_ofPred_eq, aux_eq_lem_14611, show aux_decl_893 p b = w from hQ hb, show aux_decl_893 p b' = w' from hR hb']

omit [Fact p.Prime] [Fintype ι] in
theorem aux_mem_lem_1458 (hν : ∀ l i, dep l ≤ i → ν l i = 0) (l : ι) (i s : ℕ) :
    ν l i ^ s ∈ hom p dep K ν (Pi.single l (p ^ i * s)) := by
  by_cases hi : i < dep l
  · have key : ∀ v : aux_sym_384 dep, ν v.1.1 v.1.2 ^ s ∈ hom p dep K ν (Pi.single v.1.1 (p ^ v.1.2 * s)) := fun v => by
      have := aux_mem_lem_2312 (p := p) (K := K) (ν := ν) (Finsupp.single (aux_decl_442 v) s)
      rwa [finsupp_eq_lem_99, ← X_pow_eq_monomial, map_pow, aux_eq_lem_12299, aux_eq_lem_37] at this
    exact key ⟨(l, i), hi⟩
  · rcases Nat.eq_zero_or_pos s with rfl | hs
    · simpa using aux_mem_lem_731
    · rw [hν l i (not_lt.1 hi), zero_pow hs.ne']
      exact Submodule.zero_mem _

variable (p K ν) in
def AuxNs427 (P : AuxStruct4 A dep) : Prop := ∀ I, P.coeff I ∈ hom p dep K ν (aux_sym_8248 p I)

omit [Fact p.Prime] [Fintype ι] in
theorem aux_lem_20515 : AuxNs427 p K ν (1 : AuxStruct4 A dep) := by
  intro I
  rw [coeff_one]
  split_ifs with h
  · rw [← h, aux_lem_9788]
    exact aux_mem_lem_731
  · exact Submodule.zero_mem _

omit [Fact p.Prime] [Fintype ι] in
theorem AuxNs427.mul {P R : AuxStruct4 A dep} (hP : AuxNs427 p K ν P) (hR : AuxNs427 p K ν R) : AuxNs427 p K ν (P * R) := by
  intro I
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun q hq => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hq, aux_eq_lem_7971]
  exact aux_mem_lem_1503 (hP _) (hR _)

theorem aux_lem_24785 (hp : (p : A) = 0) (hν : ∀ l i, dep l ≤ i → ν l i = 0) (l : ι) (i : ℕ) :
    AuxNs427 p K ν (aux_sym_111 p dep c l i (ν l i)) := by
  intro I
  by_cases hI : (aux_sym_111 p dep c l i (ν l i)).coeff I = 0
  · rw [hI]
    exact Submodule.zero_mem _
  · obtain ⟨s, z, hs, hz⟩ := coeff_eq_lem_182 c hp l i _ I hI
    rw [hs, hz, ← nsmul_eq_mul]
    exact nsmul_mem (aux_mem_lem_1458 hν l i s) z

theorem prod_mem_lem_15 (hp : (p : A) = 0) (hν : ∀ l i, dep l ≤ i → ν l i = 0) (M : ℕ) :
    AuxNs427 p K ν (∏ l, ∏ i ∈ Finset.range M, aux_sym_111 p dep c l i (ν l i)) :=
  Finset.prod_induction _ _ (fun _ _ => AuxNs427.mul) aux_lem_20515 fun l _ =>
    Finset.prod_induction _ _ (fun _ _ => AuxNs427.mul) aux_lem_20515 fun i _ => aux_lem_24785 hp hν l i

theorem eq_of_witt_lem_19 (hc : c 0 = 1) (n : ℕ) {S : Type} [CommRing S] (ξ : WittVector p S) : wittFinsetCoeffDef_4 c n ξ 0 = 1 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  refine Finset.prod_eq_one fun k _ => ?_
  rw [zero_pow (pow_pos hp k).ne', mul_zero, Finset.sum_eq_single 0]
  · simp [hc]
  · intro i _ hi
    rw [zero_pow hi, mul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 (pow_pos hp n)) h

omit [Fact p.Prime] in
theorem eq_of_coeff_lem_11 {n : ℕ} {S : Type} [CommRing S] {ξ η : WittVector p S} (h : ∀ k < n, ξ.coeff k = η.coeff k)
    (x : S) : wittFinsetCoeffDef_4 c n ξ x = wittFinsetCoeffDef_4 c n η x :=
  Finset.prod_congr rfl fun k hk => by rw [h k (Finset.mem_range.1 hk)]

theorem witt_coeff_eq_lem_16 {S : Type} [CommRing S] [CharP S p] (i : ℕ) (ξ : WittVector p S) (k : ℕ) :
    ((⇑(WittVector.frobenius (p := p) (R := S)))^[i] ξ).coeff k = ξ.coeff k ^ p ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

omit [Fintype ι] [DecidableEq ι] in
theorem aux_eq_lem_2618 [CharP A p] (z : ι → ℤ) (l : ι) (i : ℕ) (x : A) :
    ev A dep (wittDef_21 p A z) (aux_sym_111 p dep c l i x) = wittFinsetCoeffDef_4 c (dep l) (wittDef_21 p A z l) x := by
  have hx : (ev A dep (wittDef_21 p A z) : AuxStruct4 A dep →+* A) (C x) = x := (ev A dep (wittDef_21 p A z)).commutes x
  refine (witt_eq_of_ring_hom_lem_11 c _ (ev A dep (wittDef_21 p A z) : AuxStruct4 A dep →+* A) _ _).trans ?_
  rw [hx]
  refine eq_of_coeff_lem_11 (fun k hk => ?_) x
  have hz : (⇑(WittVector.frobenius (p := p) (R := A)))^[i] (wittDef_21 p A z l) = wittDef_21 p A z l :=
    Function.iterate_fixed (map_intCast _ _) i
  rw [WittVector.map_coeff, aux_sym_3628.aux_decl_111, witt_coeff_eq_lem_16, map_pow, ← hz, witt_coeff_eq_lem_16]
  congr 1
  rw [aux_sym_3790, WittVector.coeff_mk, dite_eq_left hk]
  exact aux_lem_23598 _ _

omit [DecidableEq ι] in
theorem finset_prod_eq_lem_13 {R : Type} [CommMonoid R] (g : ι → ℕ → R) (hg : ∀ l i, dep l ≤ i → g l i = 1) {M : ℕ}
    (hM : ∀ l, dep l ≤ M) : ∏ β : aux_sym_384 dep, g β.1.1 (aux_decl_442 β).1.2 = ∏ l, ∏ i ∈ Finset.range M, g l i := by
  classical
  have h1 : ∏ β : aux_sym_384 dep, g β.1.1 (aux_decl_442 β).1.2 = ∏ β : aux_sym_384 dep, g β.1.1 β.1.2 :=
    Fintype.prod_equiv (Function.Involutive.toPerm aux_decl_442 aux_eq_lem_37) _ _ fun _ => rfl
  rw [h1, ← Finset.prod_product', ← Finset.prod_image (s := Finset.univ) (g := fun β : aux_sym_384 dep => β.1)
    (f := fun v : ι × ℕ => g v.1 v.2) fun _ _ _ _ h => Subtype.ext h]
  refine Finset.prod_subset (fun v aux_sym_6589 => ?_) fun v _ aux_sym_6589 => hg _ _ (not_lt.1 fun h => aux_sym_6589 ?_)
  · obtain ⟨β, -, rfl⟩ := Finset.mem_image.1 aux_sym_6589
    exact Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 (β.2.trans_le (hM _))⟩
  · exact Finset.mem_image.2 ⟨⟨v, h⟩, Finset.mem_univ _, rfl⟩

omit [DecidableEq ι] in
theorem finset_prod_mem_lem [CharP K p] (hc : c 0 = 1) (hν : ∀ l i, dep l ≤ i → ν l i = 0) {M : ℕ} (hM : ∀ l, dep l ≤ M)
    (z : ι → ℤ) : gen dep K ν (prodDef_70 p dep c K z) =
      ev A dep (wittDef_21 p A z) (∏ l, ∏ i ∈ Finset.range M, aux_sym_111 p dep c l i (ν l i)) := by
  rcases subsingleton_or_nontrivial A with _ | _
  · exact Subsingleton.elim _ _
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  simp only [map_prod, aux_eq_lem_2618]
  rw [← finset_prod_eq_lem_13 (fun l i => wittFinsetCoeffDef_4 c (dep l) (wittDef_21 p A z l) (ν l i)) (fun l i hi => by rw [hν l i hi, eq_of_witt_lem_19 hc]) hM,
    prodDef_70, map_prod]
  refine Finset.prod_congr rfl fun β _ => (witt_eq_of_ring_hom_lem_11 c _ (gen dep K ν : AuxStruct4 K dep →+* A) _ _).trans ?_
  rw [RingHom.coe_coe, aux_eq_lem_12299, ← aux_sym_3628.eq_of_ring_hom_lem_69 (gen dep K ν : AuxStruct4 K dep →+* A)]
  rfl

omit [DecidableEq ι] in
theorem aux_eq_lem_7473 (hc : c 0 = 1) (z : ι → ℤ) : constantCoeff (prodDef_70 p dep c K z) = 1 := by
  rw [prodDef_70, map_prod]
  exact Finset.prod_eq_one fun β _ => by rw [witt_eq_of_ring_hom_lem_11, constantCoeff_X, eq_of_witt_lem_19 hc]

end aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs944
