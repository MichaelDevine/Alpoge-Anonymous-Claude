module
public import Proofs.WittSubspace.WittSubspaceNs1048FacComputableAbsExists
public import Proofs.MatrixLinear.WittSubspaceNs148CoeffEq6

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs148
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]
  {A : Type} [CommRing A] [Algebra K A] {T : CoreArithmeticNs16 A dep} {ν : ι → ℕ → A} {c : ℕ → ℕ}

variable (K dep) in
def gen (ν : ι → ℕ → A) : CoreArithmeticNs16 K dep →ₐ[K] A := aeval fun β => ν β.1.1 (matrixLinearDef_60 β).1.2

omit [Fintype ι] [DecidableEq ι] in
theorem witt_subspace_mem_lem_484 (β : ConvexMeasureNs106 dep) : gen dep K ν (X β) = ν β.1.1 (matrixLinearDef_60 β).1.2 := aeval_X _ _

omit [Fintype ι] in
theorem submodule_mem_lem_282 (h : WittSubspaceFacNs p T) : (1 : A) ∈ IsSubmoduleCoeffAbsExistsPred2 p K T 0 :=
  Submodule.subset_span ⟨0, witt_subspace_eq_zero_lem_90, h.zero.symm⟩

theorem witt_subspace_mem_lem_658 (h : WittSubspaceFacNs p T) {x : A} {w : ι → ℕ} (hx : x ∈ IsSubmoduleCoeffAbsExistsPred2 p K T w) (s : ℕ) :
    x ^ s ∈ IsSubmoduleCoeffAbsExistsPred2 p K T (s • w) := by
  induction s with
  | zero => simpa using submodule_mem_lem_282 h
  | succ s ih => rw [pow_succ, succ_nsmul]; exact h.matrix_linear_mem_lem_20 K ih hx

theorem witt_subspace_mem_lem_8 (h : WittSubspaceFacNs p T) (hν : ∀ l i, ν l i ∈ IsSubmoduleCoeffAbsExistsPred2 p K T (Pi.single l (p ^ i))) (a : CombinatoricsGraphNs4 dep) :
    gen dep K ν (monomial a 1) ∈ IsSubmoduleCoeffAbsExistsPred2 p K T (matrixLinearDef_1284 p a) := by
  induction a using Finsupp.induction_linear with
  | zero =>
    rw [prime_eq_zero_lem_32, monomial_zero', map_one, map_one]
    exact submodule_mem_lem_282 h
  | add a b ha hb =>
    rw [prime_eq_zero_lem_54, ← one_mul (1 : K), ← monomial_mul_monomial, map_mul]
    exact h.matrix_linear_mem_lem_20 K ha hb
  | single v s =>
    rw [matrix_linear_eq_lem_8364, ← X_pow_eq_monomial, map_pow, witt_subspace_mem_lem_484, mul_comm, ← smul_eq_mul, Pi.single_smul]
    exact witt_subspace_mem_lem_658 h (hν _ _) s

variable (p K dep ν) in
def hom (w : ι → ℕ) : Submodule K A := (restrictSupport K {a : CombinatoricsGraphNs4 dep | matrixLinearDef_1284 p a = w}).map (gen dep K ν).toLinearMap

omit [Fact p.Prime] [Fintype ι] in
theorem prime_mem_lem_42 (a : CombinatoricsGraphNs4 dep) : gen dep K ν (monomial a 1) ∈ hom p dep K ν (matrixLinearDef_1284 p a) :=
  ⟨monomial a 1, (monomial_mem_restrictSupport K).2 (Or.inl rfl), rfl⟩

omit [Fact p.Prime] [Fintype ι] in
theorem witt_subspace_mem_lem_146 : (1 : A) ∈ hom p dep K ν 0 := by
  have := prime_mem_lem_42 (p := p) (K := K) (ν := ν) (0 : CombinatoricsGraphNs4 dep)
  rwa [prime_eq_zero_lem_32, monomial_zero', map_one, map_one] at this

omit [Fact p.Prime] [Fintype ι] in
theorem witt_subspace_mem_lem_356 {w w' : ι → ℕ} {x y : A} (hx : x ∈ hom p dep K ν w) (hy : y ∈ hom p dep K ν w') :
    x * y ∈ hom p dep K ν (w + w') := by
  obtain ⟨Q, hQ, rfl⟩ := hx
  obtain ⟨R, hR, rfl⟩ := hy
  refine ⟨Q * R, fun a ha => ?_, map_mul (gen dep K ν) Q R⟩
  obtain ⟨b, hb, b', hb', rfl⟩ := supp_exists_lem_20 ha
  rw [Set.mem_ofPred_eq, prime_eq_zero_lem_54, show matrixLinearDef_1284 p b = w from hQ hb, show matrixLinearDef_1284 p b' = w' from hR hb']

omit [Fact p.Prime] [Fintype ι] in
theorem witt_subspace_mem_lem_336 (hν : ∀ l i, dep l ≤ i → ν l i = 0) (l : ι) (i s : ℕ) :
    ν l i ^ s ∈ hom p dep K ν (Pi.single l (p ^ i * s)) := by
  by_cases hi : i < dep l
  · have key : ∀ v : ConvexMeasureNs106 dep, ν v.1.1 v.1.2 ^ s ∈ hom p dep K ν (Pi.single v.1.1 (p ^ v.1.2 * s)) := fun v => by
      have := prime_mem_lem_42 (p := p) (K := K) (ν := ν) (Finsupp.single (matrixLinearDef_60 v) s)
      rwa [matrix_linear_eq_lem_8364, ← X_pow_eq_monomial, map_pow, witt_subspace_mem_lem_484, matrix_linear_eq_lem_30] at this
    exact key ⟨(l, i), hi⟩
  · rcases Nat.eq_zero_or_pos s with rfl | hs
    · simpa using witt_subspace_mem_lem_146
    · rw [hν l i (not_lt.1 hi), zero_pow hs.ne']
      exact Submodule.zero_mem _

variable (p K ν) in
def MatrixLinearNs130 (P : CoreArithmeticNs16 A dep) : Prop := ∀ I, P.coeff I ∈ hom p dep K ν (absDef_436 p I)

omit [Fact p.Prime] [Fintype ι] in
theorem submodule_prime_coeff_eq_lem : MatrixLinearNs130 p K ν (1 : CoreArithmeticNs16 A dep) := by
  intro I
  rw [coeff_one]
  split_ifs with h
  · rw [← h, witt_subspace_eq_zero_lem_90]
    exact witt_subspace_mem_lem_146
  · exact Submodule.zero_mem _

omit [Fact p.Prime] [Fintype ι] in
theorem MatrixLinearNs130.mul {P R : CoreArithmeticNs16 A dep} (hP : MatrixLinearNs130 p K ν P) (hR : MatrixLinearNs130 p K ν R) : MatrixLinearNs130 p K ν (P * R) := by
  intro I
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun q hq => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hq, witt_subspace_eq_lem_1726]
  exact witt_subspace_mem_lem_356 (hP _) (hR _)

theorem witt_subspace_prop_lem_744 (hp : (p : A) = 0) (hν : ∀ l i, dep l ≤ i → ν l i = 0) (l : ι) (i : ℕ) :
    MatrixLinearNs130 p K ν (computable_abs_exists_lem p dep c l i (ν l i)) := by
  intro I
  by_cases hI : (computable_abs_exists_lem p dep c l i (ν l i)).coeff I = 0
  · rw [hI]
    exact Submodule.zero_mem _
  · obtain ⟨s, z, hs, hz⟩ := coeff_eq_lem_940 c hp l i _ I hI
    rw [hs, hz, ← nsmul_eq_mul]
    exact nsmul_mem (witt_subspace_mem_lem_336 hν l i s) z

theorem prod_mem_lem_140 (hp : (p : A) = 0) (hν : ∀ l i, dep l ≤ i → ν l i = 0) (M : ℕ) :
    MatrixLinearNs130 p K ν (∏ l, ∏ i ∈ Finset.range M, computable_abs_exists_lem p dep c l i (ν l i)) :=
  Finset.prod_induction _ _ (fun _ _ => MatrixLinearNs130.mul) submodule_prime_coeff_eq_lem fun l _ =>
    Finset.prod_induction _ _ (fun _ _ => MatrixLinearNs130.mul) submodule_prime_coeff_eq_lem fun i _ => witt_subspace_prop_lem_744 hp hν l i

theorem witt_subspace_lt_of_witt_lem (hc : c 0 = 1) (n : ℕ) {S : Type} [CommRing S] (ξ : WittVector p S) : coeffSumProdDef c n ξ 0 = 1 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  refine Finset.prod_eq_one fun k _ => ?_
  rw [zero_pow (pow_pos hp k).ne', mul_zero, Finset.sum_eq_single 0]
  · simp [hc]
  · intro i _ hi
    rw [zero_pow hi, mul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 (pow_pos hp n)) h

omit [Fact p.Prime] in
theorem witt_subspace_eq_of_witt_coeff_lem_6 {n : ℕ} {S : Type} [CommRing S] {ξ η : WittVector p S} (h : ∀ k < n, ξ.coeff k = η.coeff k)
    (x : S) : coeffSumProdDef c n ξ x = coeffSumProdDef c n η x :=
  Finset.prod_congr rfl fun k hk => by rw [h k (Finset.mem_range.1 hk)]

theorem witt_prop_lem_20 {S : Type} [CommRing S] [CharP S p] (i : ℕ) (ξ : WittVector p S) (k : ℕ) :
    ((⇑(WittVector.frobenius (p := p) (R := S)))^[i] ξ).coeff k = ξ.coeff k ^ p ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

omit [Fintype ι] [DecidableEq ι] in
theorem witt_subspace_eq_lem_496 [CharP A p] (z : ι → ℤ) (l : ι) (i : ℕ) (x : A) :
    ev A dep (wittDef_82 p A z) (computable_abs_exists_lem p dep c l i x) = coeffSumProdDef c (dep l) (wittDef_82 p A z l) x := by
  have hx : (ev A dep (wittDef_82 p A z) : CoreArithmeticNs16 A dep →+* A) (C x) = x := (ev A dep (wittDef_82 p A z)).commutes x
  refine (witt_eq_lem_118 c _ (ev A dep (wittDef_82 p A z) : CoreArithmeticNs16 A dep →+* A) _ _).trans ?_
  rw [hx]
  refine witt_subspace_eq_of_witt_coeff_lem_6 (fun k hk => ?_) x
  have hz : (⇑(WittVector.frobenius (p := p) (R := A)))^[i] (wittDef_82 p A z l) = wittDef_82 p A z l :=
    Function.iterate_fixed (map_intCast _ _) i
  rw [WittVector.map_coeff, ArtinGaloisNs1088.convexMeasureDef_12, witt_prop_lem_20, map_pow, ← hz, witt_prop_lem_20]
  congr 1
  rw [threeSiteGhzOrWittVar, WittVector.coeff_mk, dite_eq_left hk]
  exact ideal_eq_lem_354 _ _

omit [DecidableEq ι] in
theorem prod_mem_lem_230 {R : Type} [CommMonoid R] (g : ι → ℕ → R) (hg : ∀ l i, dep l ≤ i → g l i = 1) {M : ℕ}
    (hM : ∀ l, dep l ≤ M) : ∏ β : ConvexMeasureNs106 dep, g β.1.1 (matrixLinearDef_60 β).1.2 = ∏ l, ∏ i ∈ Finset.range M, g l i := by
  classical
  have h1 : ∏ β : ConvexMeasureNs106 dep, g β.1.1 (matrixLinearDef_60 β).1.2 = ∏ β : ConvexMeasureNs106 dep, g β.1.1 β.1.2 :=
    Fintype.prod_equiv (Function.Involutive.toPerm matrixLinearDef_60 matrix_linear_eq_lem_30) _ _ fun _ => rfl
  rw [h1, ← Finset.prod_product', ← Finset.prod_image (s := Finset.univ) (g := fun β : ConvexMeasureNs106 dep => β.1)
    (f := fun v : ι × ℕ => g v.1 v.2) fun _ _ _ _ h => Subtype.ext h]
  refine Finset.prod_subset (fun v core_arithmetic_eq_lem_15176 => ?_) fun v _ core_arithmetic_eq_lem_15176 => hg _ _ (not_lt.1 fun h => core_arithmetic_eq_lem_15176 ?_)
  · obtain ⟨β, -, rfl⟩ := Finset.mem_image.1 core_arithmetic_eq_lem_15176
    exact Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 (β.2.trans_le (hM _))⟩
  · exact Finset.mem_image.2 ⟨⟨v, h⟩, Finset.mem_univ _, rfl⟩

omit [DecidableEq ι] in
theorem prod_mem_lem_24 [CharP K p] (hc : c 0 = 1) (hν : ∀ l i, dep l ≤ i → ν l i = 0) {M : ℕ} (hM : ∀ l, dep l ≤ M)
    (z : ι → ℤ) : gen dep K ν (prodDef_148 p dep c K z) =
      ev A dep (wittDef_82 p A z) (∏ l, ∏ i ∈ Finset.range M, computable_abs_exists_lem p dep c l i (ν l i)) := by
  rcases subsingleton_or_nontrivial A with _ | _
  · exact Subsingleton.elim _ _
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  simp only [map_prod, witt_subspace_eq_lem_496]
  rw [← prod_mem_lem_230 (fun l i => coeffSumProdDef c (dep l) (wittDef_82 p A z l) (ν l i)) (fun l i hi => by rw [hν l i hi, witt_subspace_lt_of_witt_lem hc]) hM,
    prodDef_148, map_prod]
  refine Finset.prod_congr rfl fun β _ => (witt_eq_lem_118 c _ (gen dep K ν : CoreArithmeticNs16 K dep →+* A) _ _).trans ?_
  rw [RingHom.coe_coe, witt_subspace_mem_lem_484, ← ArtinGaloisNs1088.witt_eq_lem_34 (gen dep K ν : CoreArithmeticNs16 K dep →+* A)]
  rfl

omit [DecidableEq ι] in
theorem witt_subspace_eq_lem_1602 (hc : c 0 = 1) (z : ι → ℤ) : constantCoeff (prodDef_148 p dep c K z) = 1 := by
  rw [prodDef_148, map_prod]
  exact Finset.prod_eq_one fun β _ => by rw [witt_eq_lem_118, constantCoeff_X, witt_subspace_lt_of_witt_lem hc]

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs148
