module
public import Proofs.WittSubspace.WittSubspaceNs1048RingConvexMeasureLt
public import Proofs.MatrixLinear.WittSubspaceNs1048ConvexMeasure112
import Proofs.WittSubspace.MatrixLinearNs2256ConvexMeasure898
import Proofs.WittSubspace.MatrixLinearNs2256RepMvpolyPolyEq

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

variable (p) in
structure WittSubspaceFacNs {A : Type} [CommRing A] (T : CoreArithmeticNs16 A dep) : Prop where
  zero : constantCoeff T = 1
  add : ∀ (S : Type) [CommRing S] [Algebra A S] (x y : ArtinGaloisNs1088 p ι S), ev A dep (x + y) T = ev A dep x T * ev A dep y T

variable (p) in
def IsSubmoduleCoeffAbsExistsPred2 (K : Type) [CommRing K] {A : Type} [CommRing A] [Algebra K A] (T : CoreArithmeticNs16 A dep) (w : ι → ℕ) : Submodule K A :=
  Submodule.span K {x | ∃ I, absDef_436 p I = w ∧ x = T.coeff I}

section comm
variable {A : Type} [CommRing A] {T : CoreArithmeticNs16 A dep}

theorem WittSubspaceFacNs.artin_galois_eq_lem_4724 (h : WittSubspaceFacNs p T) (I : CombinatoricsGraphNs4 dep) : D p A I T = C (T.coeff I) * T := by
  exact MatrixLinearNs2256.coeff_eq_lem_996 (h.add _) I

theorem WittSubspaceFacNs.matrix_linear_mem_lem_20 (K : Type) [CommRing K] [Algebra K A] (h : WittSubspaceFacNs p T) {w w' : ι → ℕ} {x y : A}
    (hx : x ∈ IsSubmoduleCoeffAbsExistsPred2 p K T w) (hy : y ∈ IsSubmoduleCoeffAbsExistsPred2 p K T w') : x * y ∈ IsSubmoduleCoeffAbsExistsPred2 p K T (w + w') := by
  refine MatrixLinearNs2256.submodule_mem_lem_218 ?_ hx hy
  rintro _ ⟨I, rfl, rfl⟩ _ ⟨J, rfl, rfl⟩
  have hc := MatrixLinearNs2256.coeff_sum_mem_of_supp_lem_2 (p := p) I J T (Finset.Subset.refl _)
  rw [h.artin_galois_eq_lem_4724, coeff_C_mul, mul_comm] at hc
  rw [hc]
  exact MatrixLinearNs2256.sum_mem_of_submodule_lem_4 I J _ fun L hL => Submodule.subset_span ⟨L, hL, rfl⟩

theorem WittSubspaceFacNs.coeff_eq_lem_20 (hp : (p : A) = 0) (h : WittSubspaceFacNs p T) (l : ι) (i s : ℕ) (hi : i + 1 < dep l) :
    T.coeff (Finsupp.single ⟨(l, i), by dsimp only; omega⟩ s) ^ p = T.coeff (Finsupp.single ⟨(l, i + 1), hi⟩ s) := by
  nontriviality A
  have : CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp
  have h1 := MatrixLinearNs2256.poly_coeff_eq_lem_24 h.zero (h.add _) ⟨(l, i), Nat.lt_of_succ_lt hi⟩ s
  have h2 := congrArg (Polynomial.coeff · (s * p)) (MatrixLinearNs2256.poly_eq_lem_14 (p := p) ⟨(l, i + 1), hi⟩ p T)
  simp only [Polynomial.coeff_expand_mul (Fact.out : p.Prime).pos] at h2
  exact h1.symm.trans (h2.trans (MatrixLinearNs2256.mvpoly_poly_coeff_eq_lem_126 ⟨(l, i + 1), hi⟩ T s))

theorem WittSubspaceFacNs.coeff_eq_zero_lem_302 (hp : (p : A) = 0) (h : WittSubspaceFacNs p T) (v : ConvexMeasureNs106 dep) (core_arithmetic_eq_lem_15176 : v.1.2 + 1 = dep v.1.1) {s : ℕ}
    (hs : s ≠ 0) : T.coeff (Finsupp.single v s) ^ p = 0 := by
  nontriviality A
  have : CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp
  rw [← MatrixLinearNs2256.poly_coeff_eq_lem_24 h.zero (h.add _), core_arithmetic_eq_lem_15176, MatrixLinearNs2256.witt_subspace_eq_lem_2056, Polynomial.algebraMap_apply,
    Polynomial.coeff_C_of_ne_zero (mul_ne_zero hs (Fact.out : p.Prime).ne_zero)]
end comm

variable {K : Type} [Field K] [Infinite K] {E : Type} [Ring E] [Algebra K E] {t : CombinatoricsGraphNs4 dep →₀ E}

theorem MatrixLinearCommNs.witt_subspace_prop_lem_6 (h : MatrixLinearCommNs p K t) (I J : CombinatoricsGraphNs4 dep) : Commute (t I) (t J) := by
  rw [Commute, SemiconjBy, MatrixLinearNs2256.supp_sum_mem_lem_2 h, MatrixLinearNs2256.supp_sum_mem_lem_2 h]
  exact Finset.sum_congr rfl fun L _ => by rw [MatrixLinearNs2256.matrix_linear_eq_lem_10580]

theorem MatrixLinearCommNs.matrix_linear_mem_lem_20 (h : MatrixLinearCommNs p K t) {S S' S'' : (ι → ℕ) → Prop} (hS : ∀ w w', S w → S' w' → S'' (w + w'))
    {x y : E} (hx : x ∈ abs_exists_lem_108 p K t S) (hy : y ∈ abs_exists_lem_108 p K t S') : x * y ∈ abs_exists_lem_108 p K t S'' := by
  refine MatrixLinearNs2256.submodule_mem_lem_218 ?_ hx hy
  rintro _ ⟨I, hI, rfl⟩ _ ⟨J, matrix_eq_zero_lem_168, rfl⟩
  rw [MatrixLinearNs2256.supp_sum_mem_lem_2 h]
  exact MatrixLinearNs2256.sum_mem_of_submodule_lem_4 I J _ fun L hL => Submodule.subset_span ⟨L, hL ▸ hS _ _ hI matrix_eq_zero_lem_168, rfl⟩

theorem MatrixLinearCommNs.matrix_linear_eq_of_inj_coeff_lem (h : MatrixLinearCommNs p K t) : ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A) (f : A →ₐ[K] E)
    (T : CoreArithmeticNs16 A dep), Function.Injective f ∧ WittSubspaceFacNs p T ∧ (∀ I, f (T.coeff I) = t I) ∧
      ∀ y : ArtinGaloisNs1088 p ι K, f (ev A dep (ArtinGaloisNs1088.map (algebraMap K A) y) T) = val t y := by
  have hcomm : IsMulCommutative (Algebra.adjoin K (Set.range t)) := by
    refine Algebra.isMulCommutative_adjoin K ?_
    rintro _ ⟨I, rfl⟩ _ ⟨J, rfl⟩ _
    exact h.witt_subspace_prop_lem_6 I J
  let A : Type := Algebra.adjoin K (Set.range t)
  let _ : CommRing A := { (inferInstance : Ring A) with mul_comm := hcomm.is_comm.comm }
  let f : A →ₐ[K] E := (Algebra.adjoin K (Set.range t)).val
  have hf : Function.Injective f := Subtype.val_injective
  obtain ⟨T, hs, hT⟩ := MatrixLinearNs2256.convex_measure_prop_lem_20 t (f : A →+* E) hf fun I => ⟨⟨t I, Algebra.subset_adjoin ⟨I, rfl⟩⟩, rfl⟩
  replace hT : ∀ I, f (T.coeff I) = t I := hT
  refine ⟨A, inferInstance, inferInstance, f, T, hf, ⟨hf ?_, fun S _ _ => MatrixLinearNs2256.matrix_linear_eq_of_coeff_lem_18 fun J => ?_⟩, hT, fun y => ?_⟩
  · rw [constantCoeff_eq, hT, h.zero, map_one]
  · refine MvPolynomial.ext _ _ fun I => hf ?_
    rw [MatrixLinearNs2256.coeff_sum_mem_of_supp_lem_2 I J T hs, coeff_C_mul, mul_comm, map_mul, hT, hT, MatrixLinearNs2256.supp_sum_mem_lem_2 h, map_sum]
    exact Finset.sum_congr rfl fun L _ => by rw [map_zsmul, hT]
  · rw [MatrixLinearNs2256.supp_coeff_mem_of_witt_lem _ T hs, map_sum, val, Finsupp.sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [MatrixLinearNs2256.matrix_linear_eq_lem_12108, smul_eq_mul, mul_comm, map_mul, hT, AlgHom.commutes, Algebra.smul_def]

theorem witt_subspace_prop_of_mvpoly_poly_lem_60 (N : ℝ) : ∃ t : CombinatoricsGraphNs4 dep →₀ Module.End K (submoduleDef_258 p dep K N), MatrixLinearCommNs p K t ∧
    (∀ I Q, (t I Q : CoreArithmeticNs16 K dep) = D p K I Q) ∧ ∀ (y : ArtinGaloisNs1088 p ι K) Q, (val t y Q : CoreArithmeticNs16 K dep) = mvpoly_poly_eq_lem_4 dep K y Q := by
  exact ⟨MatrixLinearNs2256.matrixDef_8 p dep K N, MatrixLinearNs2256.witt_subspace_prop_lem_204 N, MatrixLinearNs2256.witt_subspace_eq_lem_1750, MatrixLinearNs2256.witt_subspace_eq_lem_3506⟩

theorem matrix_linear_eq_lem_7084 [CharP K p] (l : ι) (i s : ℕ) (hi : i + 1 < dep l) :
    D p K (Finsupp.single (⟨(l, i), by dsimp only; omega⟩ : ConvexMeasureNs106 dep) s) ^ p =
      D p K (Finsupp.single (⟨(l, i + 1), hi⟩ : ConvexMeasureNs106 dep) s) := by
  refine LinearMap.ext fun Q => ?_
  obtain ⟨N, hN⟩ := MatrixLinearNs2256.witt_subspace_mem_lem_108 (p := p) Q
  obtain ⟨A, _, _, f, T, -, hT, hf, -⟩ := (MatrixLinearNs2256.witt_subspace_prop_lem_204 (p := p) (dep := dep) (K := K) N).matrix_linear_eq_of_inj_coeff_lem
  have hp : (p : A) = 0 := by rw [← map_natCast (algebraMap K A), CharP.cast_eq_zero, map_zero]
  have deriv_coeff_nat_deg_le_lem_6 := congrArg f (hT.coeff_eq_lem_20 hp l i s hi)
  rw [map_pow, hf, hf] at deriv_coeff_nat_deg_le_lem_6
  exact (MatrixLinearNs2256.witt_subspace_eq_lem_2280 _ p ⟨Q, hN⟩).symm.trans (by rw [deriv_coeff_nat_deg_le_lem_6, MatrixLinearNs2256.witt_subspace_eq_lem_1750])

theorem submodule_le_lem_118 (I : CombinatoricsGraphNs4 dep) (k : ℕ) :
    D p K I ^ k ∈ Submodule.span K {x | ∃ J : CombinatoricsGraphNs4 dep, absDef_436 p J = k • absDef_436 p I ∧ x = D p K J} := by
  induction k with
  | zero => exact Submodule.subset_span ⟨0, by funext l; simp [absDef_436], by rw [pow_zero, witt_subspace_eq_lem_1384]⟩
  | succ k ih =>
    rw [pow_succ]
    refine MatrixLinearNs2256.submodule_mem_lem_218 (s' := {D p K I}) ?_ ih (Submodule.subset_span rfl)
    rintro _ ⟨J, matrix_eq_zero_lem_168, rfl⟩ _ rfl
    rw [sum_mem_lem_2046]
    refine Submodule.sum_mem _ fun L hL => Submodule.smul_mem _ _ (Submodule.subset_span ⟨L, ?_, rfl⟩)
    rw [succ_nsmul, ← matrix_eq_zero_lem_168]
    simpa using hL

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
