module
public import Proofs.ArtinGalois.WittSubspaceNs1048FacComputableAbsExists
public import Proofs.MatrixLinear.WittSubspaceNs148CoeffEq6Part2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs148
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type}
  [Field K] {A : Type} [CommRing A] [Algebra K A] {T : CoreArithmeticNs16 A dep} {ν : ι → ℕ → A} {c : ℕ → ℕ}

variable (K dep) in
def gen (ν : ι → ℕ → A) : CoreArithmeticNs16 K dep →ₐ[K] A := aeval fun β => ν β.1.1 (matrixLinearDef_60 β).1.2

omit [Fintype ι] [DecidableEq ι] in
theorem witt_subspace_mem_lem_484 (β : ConvexMeasureNs106 dep) : gen dep K ν (X β) = ν β.1.1 (matrixLinearDef_60 β).1.2 := by
  rw [gen, aeval_X]

omit [Fintype ι] in
theorem submodule_mem_lem_282 (h : WittSubspaceFacNs p T) : (1 : A) ∈ IsSubmoduleCoeffAbsExistsPred2 p K T 0 := by
  rw [← h.zero]
  exact Submodule.subset_span ⟨0, witt_subspace_eq_zero_lem_90, rfl⟩

theorem witt_subspace_mem_lem_658 (h : WittSubspaceFacNs p T) {x : A} {w : ι → ℕ} (hx : x ∈ IsSubmoduleCoeffAbsExistsPred2 p K T w) (s : ℕ) :
    x ^ s ∈ IsSubmoduleCoeffAbsExistsPred2 p K T (s • w) := by
  induction s with
  | zero => rw [pow_zero, zero_smul]; exact submodule_mem_lem_282 h
  | succ s ih => simpa only [pow_succ, succ_nsmul] using h.matrix_linear_mem_lem_20 K ih hx

theorem witt_subspace_mem_lem_8 (h : WittSubspaceFacNs p T) (hν : ∀ l i, ν l i ∈ IsSubmoduleCoeffAbsExistsPred2 p K T (Pi.single l (p ^ i)))
    (a : CombinatoricsGraphNs4 dep) : gen dep K ν (monomial a 1) ∈ IsSubmoduleCoeffAbsExistsPred2 p K T (matrixLinearDef_1284 p a) := by
  induction a using Finsupp.induction with
  | zero => simpa only [prime_eq_zero_lem_32, monomial_zero', map_one] using submodule_mem_lem_282 h
  | single_add v s a _ _ ih =>
    rw [monomial_single_add, map_mul, map_pow, witt_subspace_mem_lem_484, prime_eq_zero_lem_54, matrix_linear_eq_lem_8364, mul_comm _ s,
      ← smul_eq_mul s, Pi.single_smul]
    exact h.matrix_linear_mem_lem_20 K (witt_subspace_mem_lem_658 h (hν _ _) s) ih

variable (p K dep ν) in
def hom (w : ι → ℕ) : Submodule K A :=
  (restrictSupport K {a : CombinatoricsGraphNs4 dep | matrixLinearDef_1284 p a = w}).map (gen dep K ν).toLinearMap

omit [Fact p.Prime] [Fintype ι] in
theorem prime_mem_lem_42 (a : CombinatoricsGraphNs4 dep) : gen dep K ν (monomial a 1) ∈ hom p dep K ν (matrixLinearDef_1284 p a) :=
  Submodule.mem_map_of_mem ((monomial_mem_restrictSupport K).2 (Or.inl rfl))

omit [Fact p.Prime] [Fintype ι] in
theorem witt_subspace_mem_lem_146 : (1 : A) ∈ hom p dep K ν 0 := by
  simpa only [prime_eq_zero_lem_32, monomial_zero', map_one] using
    prime_mem_lem_42 (p := p) (K := K) (ν := ν) (0 : CombinatoricsGraphNs4 dep)

omit [Fact p.Prime] [Fintype ι] in
theorem witt_subspace_mem_lem_356 {w w' : ι → ℕ} {x y : A} (hx : x ∈ hom p dep K ν w)
    (hy : y ∈ hom p dep K ν w') : x * y ∈ hom p dep K ν (w + w') := by
  rcases hx with ⟨Q, hQ, rfl⟩
  rcases hy with ⟨R, hR, rfl⟩
  refine ⟨Q * R, fun a ha => ?_, map_mul (gen dep K ν) Q R⟩
  obtain ⟨b, hb, b', hb', rfl⟩ := supp_exists_lem_20 ha
  exact (prime_eq_zero_lem_54 b b').trans (congrArg₂ (· + ·) (hQ hb) (hR hb'))

omit [Fact p.Prime] [Fintype ι] in
theorem witt_subspace_mem_lem_336 (hν : ∀ l i, dep l ≤ i → ν l i = 0) (l : ι) (i s : ℕ) :
    ν l i ^ s ∈ hom p dep K ν (Pi.single l (p ^ i * s)) := by
  rcases lt_or_ge i (dep l) with hi | hi
  · obtain ⟨v, core_arithmetic_eq_lem_15176⟩ : ∃ v : ConvexMeasureNs106 dep, v.1 = (l, i) := ⟨⟨(l, i), hi⟩, rfl⟩
    have := prime_mem_lem_42 (p := p) (K := K) (ν := ν) (Finsupp.single (matrixLinearDef_60 v) s)
    rw [matrix_linear_eq_lem_8364, matrix_linear_eq_lem_30, ← X_pow_eq_monomial, map_pow, witt_subspace_mem_lem_484, matrix_linear_eq_lem_30] at this
    rwa [show (matrixLinearDef_60 v).1.1 = l from congrArg Prod.fst core_arithmetic_eq_lem_15176,
      show v.1.2 = i from congrArg Prod.snd core_arithmetic_eq_lem_15176] at this
  · cases s with
    | zero => simpa using witt_subspace_mem_lem_146
    | succ s => simp [hν l i hi]

variable (p K ν) in
def MatrixLinearNs130 (P : CoreArithmeticNs16 A dep) : Prop := ∀ I, P.coeff I ∈ hom p dep K ν (absDef_436 p I)

omit [Fact p.Prime] [Fintype ι] in
theorem submodule_prime_coeff_eq_lem : MatrixLinearNs130 p K ν (1 : CoreArithmeticNs16 A dep) := fun I => by
  rcases eq_or_ne I 0 with rfl | hI
  · simpa [witt_subspace_eq_zero_lem_90] using witt_subspace_mem_lem_146
  · simp [coeff_one, Ne.symm hI]

omit [Fact p.Prime] [Fintype ι] in
theorem MatrixLinearNs130.mul {P R : CoreArithmeticNs16 A dep} (hP : MatrixLinearNs130 p K ν P) (hR : MatrixLinearNs130 p K ν R) :
    MatrixLinearNs130 p K ν (P * R) := fun I => by
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun q hq => ?_
  have := witt_subspace_mem_lem_356 (hP q.1) (hR q.2)
  rwa [← witt_subspace_eq_lem_1726, Finset.HasAntidiagonal.mem_antidiagonal.1 hq] at this

theorem witt_subspace_prop_lem_744 (hp : (p : A) = 0) (hν : ∀ l i, dep l ≤ i → ν l i = 0) (l : ι) (i : ℕ) :
    MatrixLinearNs130 p K ν (computable_abs_exists_lem p dep c l i (ν l i)) := fun I => by
  rcases eq_or_ne ((computable_abs_exists_lem p dep c l i (ν l i)).coeff I) 0 with hI | hI
  · simp only [hI, Submodule.zero_mem]
  obtain ⟨s, z, hs, hz⟩ := coeff_eq_lem_940 c hp l i _ I hI
  simpa only [hs, hz, ← nsmul_eq_mul] using nsmul_mem (witt_subspace_mem_lem_336 hν l i s) z

theorem prod_mem_lem_140 (hp : (p : A) = 0) (hν : ∀ l i, dep l ≤ i → ν l i = 0) (M : ℕ) :
    MatrixLinearNs130 p K ν (∏ l, ∏ i ∈ Finset.range M, computable_abs_exists_lem p dep c l i (ν l i)) := by
  refine Finset.prod_induction _ (MatrixLinearNs130 p K ν) (fun _ _ => MatrixLinearNs130.mul) submodule_prime_coeff_eq_lem fun l _ => ?_
  exact Finset.prod_induction _ _ (fun _ _ => MatrixLinearNs130.mul) submodule_prime_coeff_eq_lem fun i _ => witt_subspace_prop_lem_744 hp hν l i

theorem witt_subspace_lt_of_witt_lem (hc : c 0 = 1) (n : ℕ) {S : Type} [CommRing S] (ξ : WittVector p S) :
    coeffSumProdDef c n ξ 0 = 1 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  refine Finset.prod_eq_one fun k _ => ?_
  rw [zero_pow (pow_pos hp k).ne', mul_zero, Finset.sum_eq_single_of_mem 0
    (Finset.mem_range.2 (pow_pos hp n)) fun i _ hi => by rw [zero_pow hi, mul_zero]]
  simp [hc]

omit [Fact p.Prime] in
theorem witt_subspace_eq_of_witt_coeff_lem_6 {n : ℕ} {S : Type} [CommRing S] {ξ η : WittVector p S}
    (h : ∀ k < n, ξ.coeff k = η.coeff k) (x : S) : coeffSumProdDef c n ξ x = coeffSumProdDef c n η x :=
  Finset.prod_congr rfl fun k hk => by rw [h k (Finset.mem_range.1 hk)]

theorem witt_prop_lem_20 {S : Type} [CommRing S] [CharP S p] (i : ℕ) (ξ : WittVector p S)
    (k : ℕ) :
    ((⇑(WittVector.frobenius (p := p) (R := S)))^[i] ξ).coeff k = ξ.coeff k ^ p ^ i := by
  induction i generalizing ξ with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply, ih, WittVector.coeff_frobenius_charP, ← pow_mul, pow_succ']

omit [Fintype ι] [DecidableEq ι] in
theorem witt_subspace_eq_lem_496 [CharP A p] (z : ι → ℤ) (l : ι) (i : ℕ) (x : A) :
    ev A dep (wittDef_82 p A z) (computable_abs_exists_lem p dep c l i x) = coeffSumProdDef c (dep l) (wittDef_82 p A z l) x := by
  have hfix (k : ℕ) : (wittDef_82 p A z l).coeff k ^ p ^ i = (wittDef_82 p A z l).coeff k := by
    rw [← witt_prop_lem_20, show (⇑(WittVector.frobenius (p := p) (R := A)))^[i] (wittDef_82 p A z l)
      = wittDef_82 p A z l from Function.iterate_fixed (map_intCast _ _) i]
  have hC : (ev A dep (wittDef_82 p A z) : CoreArithmeticNs16 A dep →+* A) (C x) = x := (ev A dep (wittDef_82 p A z)).commutes x
  refine (witt_eq_lem_118 c _ (ev A dep (wittDef_82 p A z) : CoreArithmeticNs16 A dep →+* A) _ _).trans ?_
  rw [hC]
  refine witt_subspace_eq_of_witt_coeff_lem_6 (fun k hk => ?_) x
  have hX : (ev A dep (wittDef_82 p A z) : CoreArithmeticNs16 A dep →+* A) (X ⟨(l, k), hk⟩) = (wittDef_82 p A z l).coeff k :=
    ideal_eq_lem_354 _ _
  rw [WittVector.map_coeff, ArtinGaloisNs1088.convexMeasureDef_12, witt_prop_lem_20, map_pow, threeSiteGhzOrWittVar, WittVector.coeff_mk,
    dite_eq_left hk, hX, hfix]

omit [DecidableEq ι] in
theorem prod_mem_lem_230 {R : Type} [CommMonoid R] (g : ι → ℕ → R) (hg : ∀ l i, dep l ≤ i → g l i = 1)
    {M : ℕ} (hM : ∀ l, dep l ≤ M) :
    ∏ β : ConvexMeasureNs106 dep, g β.1.1 (matrixLinearDef_60 β).1.2 = ∏ l, ∏ i ∈ Finset.range M, g l i := by
  calc ∏ β : ConvexMeasureNs106 dep, g β.1.1 (matrixLinearDef_60 β).1.2 = ∏ β : ConvexMeasureNs106 dep, g β.1.1 β.1.2 :=
        Fintype.prod_equiv (Function.Involutive.toPerm matrixLinearDef_60 matrix_linear_eq_lem_30) _ _ fun _ => rfl
    _ = ∏ v ∈ (Finset.univ ×ˢ Finset.range M).filter (fun v : ι × ℕ => v.2 < dep v.1), g v.1 v.2 :=
        (Finset.prod_subtype (F := (inferInstance : Fintype (ConvexMeasureNs106 dep))) _
          (fun v => by simpa using fun h => h.trans_le (hM v.1)) fun v : ι × ℕ => g v.1 v.2).symm
    _ = ∏ l, ∏ i ∈ Finset.range M, g l i := by
        rw [Finset.prod_filter_of_ne (f := fun v : ι × ℕ => g v.1 v.2)
          fun v _ core_arithmetic_eq_lem_15176 => not_le.1 fun h => core_arithmetic_eq_lem_15176 (hg _ _ h), Finset.prod_product']

omit [DecidableEq ι] in
theorem prod_mem_lem_24 [CharP K p] (hc : c 0 = 1) (hν : ∀ l i, dep l ≤ i → ν l i = 0) {M : ℕ}
    (hM : ∀ l, dep l ≤ M) (z : ι → ℤ) : gen dep K ν (prodDef_148 p dep c K z) =
      ev A dep (wittDef_82 p A z) (∏ l, ∏ i ∈ Finset.range M, computable_abs_exists_lem p dep c l i (ν l i)) := by
  nontriviality A
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  simp only [map_prod, witt_subspace_eq_lem_496]
  refine Eq.trans ?_ (prod_mem_lem_230 (fun l i => coeffSumProdDef c (dep l) (wittDef_82 p A z l) (ν l i))
    (fun l i hi => by rw [hν l i hi, witt_subspace_lt_of_witt_lem hc]) hM)
  rw [prodDef_148, map_prod]
  refine Finset.prod_congr rfl fun β _ => (witt_eq_lem_118 c _ (gen dep K ν : CoreArithmeticNs16 K dep →+* A) _ _).trans ?_
  have matrix_linear_exists_lem_288 := congrFun (ArtinGaloisNs1088.witt_eq_lem_34 (p := p) (gen dep K ν : CoreArithmeticNs16 K dep →+* A) z) β.1.1
  rw [RingHom.coe_coe, witt_subspace_mem_lem_484]
  exact congrArg (fun ξ => coeffSumProdDef c (dep β.1.1) ξ (ν β.1.1 (matrixLinearDef_60 β).1.2)) matrix_linear_exists_lem_288

omit [DecidableEq ι] in
theorem witt_subspace_eq_lem_1602 (hc : c 0 = 1) (z : ι → ℤ) : constantCoeff (prodDef_148 p dep c K z) = 1 := by
  simp only [prodDef_148, map_prod, witt_eq_lem_118, constantCoeff_X, witt_subspace_lt_of_witt_lem hc, Finset.prod_const_one]

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs148
