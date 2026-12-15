module
public import Proofs.WittSubspace.WittSubspaceNs1048RingConvexMeasureLtPart2
public import Proofs.MatrixLinear.WittSubspaceNs1048ConvexMeasure112
import Proofs.WittSubspace.MatrixLinearNs2256ConvexMeasure898Part2
import Proofs.WittSubspace.MatrixLinearNs2256RepMvpolyPolyEqPart2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

variable (p) in
structure WittSubspaceFacNs {A : Type} [CommRing A] (T : CoreArithmeticNs16 A dep) : Prop where
  zero : constantCoeff T = 1
  add : ∀ (S : Type) [CommRing S] [Algebra A S] (x y : ArtinGaloisNs1088 p ι S),
    ev A dep (x + y) T = ev A dep x T * ev A dep y T

variable (p) in
def IsSubmoduleCoeffAbsExistsPred2 (K : Type) [CommRing K] {A : Type} [CommRing A] [Algebra K A] (T : CoreArithmeticNs16 A dep) (w : ι → ℕ) :
    Submodule K A :=
  Submodule.span K {x | ∃ I, absDef_436 p I = w ∧ x = T.coeff I}

section comm
variable {A : Type} [CommRing A] {T : CoreArithmeticNs16 A dep}

theorem WittSubspaceFacNs.artin_galois_eq_lem_4724 (h : WittSubspaceFacNs p T) (I : CombinatoricsGraphNs4 dep) : D p A I T = C (T.coeff I) * T :=
  MatrixLinearNs2256.coeff_eq_lem_996 (h.add _) I

theorem WittSubspaceFacNs.matrix_linear_mem_lem_20 (K : Type) [CommRing K] [Algebra K A] (h : WittSubspaceFacNs p T) {w w' : ι → ℕ} {x y : A}
    (hx : x ∈ IsSubmoduleCoeffAbsExistsPred2 p K T w) (hy : y ∈ IsSubmoduleCoeffAbsExistsPred2 p K T w') : x * y ∈ IsSubmoduleCoeffAbsExistsPred2 p K T (w + w') := by
  refine MatrixLinearNs2256.submodule_mem_lem_218 ?_ hx hy
  rintro _ ⟨I, rfl, rfl⟩ _ ⟨J, rfl, rfl⟩
  rw [mul_comm, ← coeff_C_mul, ← h.artin_galois_eq_lem_4724, MatrixLinearNs2256.coeff_sum_mem_of_supp_lem_2 I J T subset_rfl]
  exact MatrixLinearNs2256.sum_mem_of_submodule_lem_4 I J _ fun L hL => Submodule.subset_span ⟨L, hL, rfl⟩

theorem WittSubspaceFacNs.coeff_eq_lem_20 (hp : (p : A) = 0) (h : WittSubspaceFacNs p T) (l : ι) (i s : ℕ) (hi : i + 1 < dep l) :
    T.coeff (Finsupp.single ⟨(l, i), by dsimp only; omega⟩ s) ^ p =
      T.coeff (Finsupp.single ⟨(l, i + 1), hi⟩ s) := by
  nontriviality A
  haveI : CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp
  rw [← MatrixLinearNs2256.poly_coeff_eq_lem_24 h.zero (h.add _) ⟨(l, i), by dsimp only; omega⟩ s]
  exact (congrArg (Polynomial.coeff · (s * p)) (MatrixLinearNs2256.poly_eq_lem_14 (p := p) ⟨(l, i + 1), hi⟩ p T)).trans
    ((Polynomial.coeff_expand_mul (Fact.out : p.Prime).pos _ s).trans (MatrixLinearNs2256.mvpoly_poly_coeff_eq_lem_126 _ T s))

theorem WittSubspaceFacNs.coeff_eq_zero_lem_302 (hp : (p : A) = 0) (h : WittSubspaceFacNs p T) (v : ConvexMeasureNs106 dep)
    (core_arithmetic_eq_lem_15176 : v.1.2 + 1 = dep v.1.1) {s : ℕ} (hs : s ≠ 0) : T.coeff (Finsupp.single v s) ^ p = 0 := by
  nontriviality A
  haveI : CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp
  rw [← MatrixLinearNs2256.poly_coeff_eq_lem_24 h.zero (h.add _), core_arithmetic_eq_lem_15176, MatrixLinearNs2256.witt_subspace_eq_lem_2056]
  simp [Polynomial.algebraMap_apply, Polynomial.coeff_C, hs, (Fact.out : p.Prime).ne_zero]
end comm

variable {K : Type} [Field K] [Infinite K] {E : Type} [Ring E] [Algebra K E] {t : CombinatoricsGraphNs4 dep →₀ E}

theorem MatrixLinearCommNs.witt_subspace_prop_lem_6 (h : MatrixLinearCommNs p K t) (I J : CombinatoricsGraphNs4 dep) : Commute (t I) (t J) := by
  simp only [Commute, SemiconjBy, MatrixLinearNs2256.supp_sum_mem_lem_2 h, MatrixLinearNs2256.matrix_linear_eq_lem_10580 I J]

theorem MatrixLinearCommNs.matrix_linear_mem_lem_20 (h : MatrixLinearCommNs p K t) {S S' S'' : (ι → ℕ) → Prop}
    (hS : ∀ w w', S w → S' w' → S'' (w + w'))
    {x y : E} (hx : x ∈ abs_exists_lem_108 p K t S) (hy : y ∈ abs_exists_lem_108 p K t S') : x * y ∈ abs_exists_lem_108 p K t S'' := by
  refine MatrixLinearNs2256.submodule_mem_lem_218 ?_ hx hy
  rintro _ ⟨I, a, rfl⟩ _ ⟨J, b, rfl⟩
  rw [MatrixLinearNs2256.supp_sum_mem_lem_2 h]
  exact MatrixLinearNs2256.sum_mem_of_submodule_lem_4 I J _ fun L hL => Submodule.subset_span ⟨L, hL ▸ hS _ _ a b, rfl⟩

theorem MatrixLinearCommNs.matrix_linear_eq_of_inj_coeff_lem (h : MatrixLinearCommNs p K t) : ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A)
    (f : A →ₐ[K] E) (T : CoreArithmeticNs16 A dep), Function.Injective f ∧ WittSubspaceFacNs p T ∧ (∀ I, f (T.coeff I) = t I) ∧
      ∀ y : ArtinGaloisNs1088 p ι K, f (ev A dep (ArtinGaloisNs1088.map (algebraMap K A) y) T) = val t y := by
  have hc : IsMulCommutative (Algebra.adjoin K (Set.range t)) :=
    Algebra.isMulCommutative_adjoin K (by rintro _ ⟨I, rfl⟩ _ ⟨J, rfl⟩ -; exact h.witt_subspace_prop_lem_6 I J)
  letI : CommRing (Algebra.adjoin K (Set.range t)) :=
    { (inferInstance : Ring (Algebra.adjoin K (Set.range t))) with mul_comm := hc.is_comm.comm }
  let f := (Algebra.adjoin K (Set.range t)).val
  have hf : Function.Injective f := Subtype.val_injective
  obtain ⟨T, hs, hT⟩ := MatrixLinearNs2256.convex_measure_prop_lem_20 t f.toRingHom hf
    fun I => ⟨⟨t I, Algebra.subset_adjoin ⟨I, rfl⟩⟩, rfl⟩
  have hT' : ∀ I, f (T.coeff I) = t I := hT
  refine ⟨_, inferInstance, inferInstance, f, T, hf,
    ⟨hf ((hT' 0).trans (h.zero.trans (map_one f).symm)),
      fun S _ _ => MatrixLinearNs2256.matrix_linear_eq_of_coeff_lem_18 fun J => ?_⟩,
    hT', fun y => ?_⟩
  · refine MvPolynomial.ext _ _ fun I => hf ?_
    simp only [MatrixLinearNs2256.coeff_sum_mem_of_supp_lem_2 I J T hs, coeff_C_mul, map_sum, map_mul, map_zsmul, hT',
      MatrixLinearNs2256.supp_sum_mem_lem_2 h, MatrixLinearNs2256.matrix_linear_eq_lem_10580 I J]
  · simp only [MatrixLinearNs2256.supp_coeff_mem_of_witt_lem _ T hs, map_sum, val, Finsupp.sum, MatrixLinearNs2256.matrix_linear_eq_lem_12108,
      smul_eq_mul, map_mul, hT', AlgHom.commutes, Algebra.smul_def (A := E), Algebra.commutes]

theorem witt_subspace_prop_of_mvpoly_poly_lem_60 (N : ℝ) : ∃ t : CombinatoricsGraphNs4 dep →₀ Module.End K (submoduleDef_258 p dep K N), MatrixLinearCommNs p K t ∧
    (∀ I Q, (t I Q : CoreArithmeticNs16 K dep) = D p K I Q) ∧
      ∀ (y : ArtinGaloisNs1088 p ι K) Q, (val t y Q : CoreArithmeticNs16 K dep) = mvpoly_poly_eq_lem_4 dep K y Q :=
  ⟨_, MatrixLinearNs2256.witt_subspace_prop_lem_204 N, MatrixLinearNs2256.witt_subspace_eq_lem_1750, MatrixLinearNs2256.witt_subspace_eq_lem_3506⟩

theorem matrix_linear_eq_lem_7084 [CharP K p] (l : ι) (i s : ℕ) (hi : i + 1 < dep l) :
    D p K (Finsupp.single (⟨(l, i), by dsimp only; omega⟩ : ConvexMeasureNs106 dep) s) ^ p =
      D p K (Finsupp.single (⟨(l, i + 1), hi⟩ : ConvexMeasureNs106 dep) s) := by
  refine LinearMap.ext fun Q => ?_
  obtain ⟨N, hN⟩ := MatrixLinearNs2256.witt_subspace_mem_lem_108 (p := p) Q
  obtain ⟨A, _, _, f, T, -, hT, hf, -⟩ :=
    (MatrixLinearNs2256.witt_subspace_prop_lem_204 (p := p) (dep := dep) (K := K) N).matrix_linear_eq_of_inj_coeff_lem
  have key := congrArg f (hT.coeff_eq_lem_20 (by simp [← map_natCast (algebraMap K A)]) l i s hi)
  rw [map_pow, hf, hf] at key
  exact (MatrixLinearNs2256.witt_subspace_eq_lem_2280 _ p ⟨Q, hN⟩).symm.trans (by rw [key, MatrixLinearNs2256.witt_subspace_eq_lem_1750])

theorem submodule_le_lem_118 (I : CombinatoricsGraphNs4 dep) (k : ℕ) :
    D p K I ^ k ∈ Submodule.span K {x | ∃ J : CombinatoricsGraphNs4 dep, absDef_436 p J = k • absDef_436 p I ∧ x = D p K J} := by
  induction k with
  | zero => exact Submodule.subset_span ⟨0, by ext; simp [absDef_436], by rw [pow_zero, witt_subspace_eq_lem_1384]⟩
  | succ k ih =>
    rw [pow_succ']
    refine MatrixLinearNs2256.submodule_mem_lem_218 (s := {D p K I}) ?_ (Submodule.subset_span rfl) ih
    rintro _ rfl _ ⟨J, matrix_eq_zero_lem_168, rfl⟩
    rw [sum_mem_lem_2046]
    refine Submodule.sum_mem _ fun L hL => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨L, by rw [succ_nsmul', ← matrix_eq_zero_lem_168]; simpa using hL, rfl⟩)

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
