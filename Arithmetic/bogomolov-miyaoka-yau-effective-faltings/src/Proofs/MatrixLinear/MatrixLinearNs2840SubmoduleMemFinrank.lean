import Proofs.CoreArithmetic.CoreArithmeticNs50CoreArithmeticStruct452

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2840
open ArtinGaloisNs1868.V Module
open scoped Classical

theorem submodule_mem_of_finrank_lin_indep_lem {k A I : Type} [Field k] [AddCommGroup A] [Module k A] [FiniteDimensional k A] [Fintype I]
    (δ : A →ₗ[k] (I → k)) (hδ : Function.Surjective δ) {n : ℕ} (r : Fin n → A) (hr : LinearIndependent k r)
    (h0 : ∀ i, δ (r i) = 0) (hn : finrank k A ≤ n + Fintype.card I) {y : A} (hy : δ y = 0) :
    y ∈ Submodule.span k (Set.range r) := by
  have le : Submodule.span k (Set.range r) ≤ LinearMap.ker δ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact h0 i
  have e1 := LinearMap.finrank_range_add_finrank_ker δ
  rw [LinearMap.range_eq_top.2 hδ, finrank_top, finrank_fintype_fun_eq_card] at e1
  have e2 := finrank_span_eq_card hr
  rw [Fintype.card_fin] at e2
  rw [Submodule.eq_of_le_of_finrank_le le (by omega)]
  exact hy

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [CoreArithmeticNs2252 k F]

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
theorem combinatorics_graph_le_lem_12 {D : CoreArithmeticNs1746 k F} {P : CoreArithmeticNs226 k F} {t y : F} (ht : t ≠ 0) (hD : D P = -P.nat_deg_exists_lem t) (hy : y ∈ matrixDef_200 D) :
    P.1 (y / t) ≤ 1 := by
  rw [map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 ht), P.sum_eq_zero_lem_206 ht, ← hD]
  exact hy P

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
theorem matrix_linear_lt_lem_412 {P : CoreArithmeticNs226 k F} {t y : F} {n : ℤ} (ht : t ≠ 0) (hD : n < -P.nat_deg_exists_lem t) (hy : P.1 y ≤ WithZero.exp n) :
    P.1 (y / t) < 1 := by
  rw [map_div₀, div_lt_one₀ ((Valuation.pos_iff _).2 ht), P.sum_eq_zero_lem_206 ht]
  exact hy.trans_lt (WithZero.exp_lt_exp.2 hD)

def value_2 (D : CoreArithmeticNs1746 k F) (P : CoreArithmeticNs226 k F) (t : F) (ht : t ≠ 0) (hD : D P = -P.nat_deg_exists_lem t) : matrixDef_200 D →ₗ[k] k where
  toFun y := P.ev (y / t)
  map_add' y z := by
    rw [Submodule.coe_add, add_div, P.matrix_linear_eq_lem_3936 (combinatorics_graph_le_lem_12 ht hD y.2) (combinatorics_graph_le_lem_12 ht hD z.2)]
  map_smul' a y := by
    rw [Submodule.coe_smul, Algebra.smul_def, mul_div_assoc, P.matrix_linear_prop_lem_644 (abs_le_lem_1042 P a) (combinatorics_graph_le_lem_12 ht hD y.2),
      P.mvpoly_poly_eq_lem_994 (a := a) (by simp)]
    rfl

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
theorem card_deg_sum_mem_lem (A : Finset (CoreArithmeticNs226 k F)) (P : CoreArithmeticNs226 k F) : (∑ R ∈ A, IsConvexMeasureExistsPred2 R) P = if P ∈ A then 1 else 0 := by
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
theorem card_deg_sum_exists_lem (A : Finset (CoreArithmeticNs226 k F)) : (∑ R ∈ A, IsConvexMeasureExistsPred2 R).degree = A.card := by
  simp [map_sum]

theorem sum_mem_lem_1314 [CharZero k] (matrix_eq_zero_lem_168 : ConvexMeasureNs280) (D : CoreArithmeticNs1746 k F) (A : Finset (CoreArithmeticNs226 k F)) (t : CoreArithmeticNs226 k F → F)
    (ht : ∀ P, t P ≠ 0) (hD : ∀ P, D P = -P.nat_deg_exists_lem (t P)) (hd : 2 * (genus k F : ℤ) - 1 + A.card ≤ D.degree)
    (w : CoreArithmeticNs226 k F → k) : ∃ y ∈ matrixDef_200 D, ∀ P ∈ A, P.ev (y / t P) = w P := by
  obtain ⟨y, hy, h⟩ := (matrix_eq_zero_lem_168 k F).2 D (D - ∑ R ∈ A, IsConvexMeasureExistsPred2 R) (fun P => by
      rw [Finsupp.sub_apply, card_deg_sum_mem_lem]; split_ifs <;> omega) (by rw [map_sub, card_deg_sum_exists_lem]; omega)
    (fun P => algebraMap k F (w P) * t P) (fun P => by
      rw [map_mul, P.sum_eq_zero_lem_206 (ht P), ← hD]
      exact mul_le_of_le_one_left' (abs_le_lem_1042 P _))
  refine ⟨y, hy, fun P hP => P.mvpoly_poly_eq_lem_994 ?_⟩
  have := matrix_linear_lt_lem_412 (P := P) (ht P) (n := (D - ∑ R ∈ A, IsConvexMeasureExistsPred2 R) P) (by
    rw [Finsupp.sub_apply, card_deg_sum_mem_lem, ite_eq_left hP, hD]; omega) (h P)
  rw [Valuation.map_sub_swap]
  simpa [sub_div, ht P] using this

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K}

theorem inj_eq_lem_2 (V : Comp2 L W) : Function.Injective fun P => (⟨V, P⟩ : MatrixLinearNs118 L W) := fun _ _ e =>
  eq_of_heq (Sigma.mk.inj e).2

def abs_le_lem_6 (N : Finset (MatrixLinearNs118 L W)) (V : Comp2 L W) : Finset (CoreArithmeticNs226 (IsLocalRing.ResidueField W) V.PolynomialRingsStruct14) :=
  N.preimage (fun P => ⟨V, P⟩) (inj_eq_lem_2 V).injOn

theorem sum_iff_lem_32 {N : Finset (MatrixLinearNs118 L W)} {V : Comp2 L W} {P} : P ∈ abs_le_lem_6 N V ↔ ⟨V, P⟩ ∈ N := Finset.mem_preimage

theorem card_eq_of_prime_lem_4 {f : L} {m : ℕ} {Q : Fin m → CoreArithmeticNs226 K L} (ν : ArtinGaloisNs3152 W f Q) (V : Comp2 L W) :
    ((abs_le_lem_6 ν.N V).card : ℤ) ≤ ν.convexMeasureDef_14 V :=
  Int.ofNat_le.2 (Finset.card_le_card_of_injOn (fun P => (⟨V, P⟩ : MatrixLinearNs118 L W))
    (fun P hP => by simpa using sum_iff_lem_32.1 hP) (inj_eq_lem_2 V).injOn)

theorem sum_eq_lem_1344 (V : Comp2 L W) {n : ℕ} (e : Fin n → L) (he : ∀ i, e i ∈ V.V) (a : Fin n → W) :
    (∑ i, (a i : K) • e i) ∈ V.V ∧
      V.zmodZmodDef (∑ i, (a i : K) • e i) = ∑ i, IsLocalRing.residue W (a i) • V.zmodZmodDef (e i) := by
  have e1 : (∑ i, (a i : K) • e i) = ((∑ i, V.IsTensorLiouvilleEqPred10 (a i) * ⟨e i, he i⟩ : V.V) : L) := by
    rw [AddSubmonoidClass.coe_finsetSum]
    exact Finset.sum_congr rfl fun i _ => Algebra.smul_def _ _
  rw [e1, V.core_arithmetic_eq_zero_lem_1006, map_sum]
  refine ⟨Subtype.property _, Finset.sum_congr rfl fun i _ => ?_⟩
  rw [map_mul, V.core_arithmetic_eq_zero_lem_240 (he i), Algebra.smul_def]
  rfl

end Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2840
