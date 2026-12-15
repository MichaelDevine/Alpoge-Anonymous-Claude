import Proofs.MatrixLinear.E7AbsExists148

set_option autoImplicit false
noncomputable section
namespace PureShimura.E7
open Matrix Complex PureShimura.L PureShimura.LT PureShimura.PolynomialRingsNs606 PureShimura.E PureShimura.E.MatrixLinearNs1048 PureShimura.Top.U Module PureShimura.MatrixLinearNs806 PureShimura.PolynomialRingsNs606.R
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
open NormedSpace (exp)
section
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {e A X : CoreArithmeticNs1920 n ℂ} {W C : Submodule ℂ (IsPolynomialRingsEqPred490 n ℂ)}
theorem matrix_linear_exists_of_finrank_lem_2 (a : ∀ v, A *ᵥ A *ᵥ A *ᵥ v = A *ᵥ v) (c : ∀ v, e *ᵥ A *ᵥ v = A *ᵥ e *ᵥ v) (k : ∀ v ∈ W, A *ᵥ v ∈ W)
    (p : ∀ v ∈ W, v - e *ᵥ v ∈ C) (q : ∀ b, ∃ v ∈ W, e *ᵥ v = e *ᵥ b) (d : finrank ℂ ↥(C ⊓ End.eigenspace A.mulVecLin 1) <
      finrank ℂ ↥(LinearMap.range e.mulVecLin ⊓ End.eigenspace A.mulVecLin 1)) : ∃ x ∈ W, e *ᵥ x = x ∧ x ≠ 0 := by
  have w : ∀ v, v ∈ End.eigenspace A.mulVecLin 1 ↔ A *ᵥ v = v := fun v => End.mem_eigenspace_iff.trans (by rw [one_smul, mulVecLin_apply])
  by_contra! z
  refine d.not_ge (((Submodule.finrank_mono (t := (W ⊓ End.eigenspace A.mulVecLin 1).map e.mulVecLin) ?_).trans
    (Submodule.finrank_map_le _ _)).trans (LinearMap.finrank_le_finrank_of_injective (f := (LinearMap.id - e.mulVecLin).restrict
      fun v u => ⟨p v u.1, (w _).2 (show A *ᵥ (v - e *ᵥ v) = v - e *ᵥ v by rw [mulVec_sub, ← c, (w v).1 u.2])⟩)
      ((injective_iff_map_eq_zero _).2 fun v u => Subtype.ext (z v.1 v.2.1 (sub_eq_zero.1 (congrArg Subtype.val u)).symm))))
  rintro _ ⟨⟨b, rfl⟩, u⟩
  obtain ⟨v, m, r⟩ := q b
  refine ⟨(2 : ℂ)⁻¹ • (A *ᵥ A *ᵥ v + A *ᵥ v), Submodule.smul_mem _ _ ⟨add_mem (k _ (k v m)) (k v m), (w _).2 (by
    rw [mulVec_add, a, add_comm])⟩, ?_⟩
  have := (w _).1 u
  rw [mulVecLin_apply] at this
  rw [mulVecLin_apply, mulVecLin_apply, mulVec_smul, mulVec_add, c, c, r, this, this, ← two_smul ℂ, inv_smul_smul₀ two_ne_zero]
theorem norm_exists_lem_106 {B : CoreArithmeticNs1920 n ℝ} (h : X * B.map ofReal = B.map ofReal * X) : X * (exp B).map ofReal = (exp B).map ofReal * X := by
  have q : ∀ φ : ℂ →ₗ[ℝ] ℝ, (X * (exp B).map ofReal).map φ = ((exp B).map ofReal * X).map φ := fun φ =>
    (matrix_eq_lem_1770 φ X _).trans ((artin_galois_eq_of_matrix_lem_90 ((matrix_eq_lem_1770 φ X B).symm.trans ((congrArg (·.map φ) h).trans (matrix_eq_lem_744 φ B X)))).trans (matrix_eq_lem_744 φ _ X).symm)
  exact Matrix.ext fun i j => Complex.ext (congrFun₂ (q reLm) i j) (congrFun₂ (q imLm) i j)
theorem matrix_linear_exists_lem_1424 {K : Type} [Field K] [CharZero K] (φ : K →ₗ[ℚ] ℚ) (a : IsPolynomialRingsEqPred490 n K) (t : IsPolynomialRingsEqPred490 n ℚ) :
    φ ∘ (ad L K (polynomialRingsDef_1212 K t) *ᵥ a) = ad L ℚ t *ᵥ (φ ∘ a) := by
  rw [matrix_eq_lem_2538]
  exact matrix_linear_eq_zero_lem_1356 φ _ a
theorem submodule_mem_lem_22 {K K' : Type} [Field K] [CharZero K] [Field K'] [CharZero K'] (f : K →+* K') {U : MatrixLinearNs1520 n} {a : IsPolynomialRingsEqPred490 n K}
    (h : a ∈ Submodule.span K (polynomialRingsDef_1212 K '' (U : Set _))) : f ∘ a ∈ Submodule.span K' (polynomialRingsDef_1212 K' '' (U : Set _)) :=
  matrix_linear_mem_of_submodule_lem_112.2 fun ψ => matrix_linear_mem_of_submodule_lem_112.1 h (ψ ∘ₗ f.toRatAlgHom.toLinearMap)
theorem matrix_linear_eq_zero_lem_650 {K : Type} [Field K] [CharZero K] {M : CoreArithmeticNs1920 n ℚ} {w : IsPolynomialRingsEqPred490 n K} (h : mvpolyPolyMvpolyDef_106 K M *ᵥ w = 0) (φ : K →ₗ[ℚ] ℚ) : M *ᵥ (φ ∘ w) = 0 :=
  (matrix_linear_eq_zero_lem_1356 φ M w).symm.trans ((congrArg (φ ∘ ·) h).trans (funext fun _ => φ.map_zero))
theorem submodule_prime_mem_lem_2 (a : IsPolynomialRingsEqPred490 n ℚ) : matrixLinearDef_828 n a = polynomialRingsDef_1212 ℂ a := (matrix_linear_eq_lem_13572 a).trans (funext fun _ => ofReal_ratCast _)
end
variable {l : ℕ} [Fact l.Prime] {S : WittSubspaceNs1120} {D D₁ : PolynomialRingsNs280} {k : AlgClosureLoc10} {y : IsPolynomialRingsEqPred490 D.n ℝ} {U : MatrixLinearNs1520 D.n} {g : CoreArithmeticNs1920 D.n ℚ_[l]} {a : IsPolynomialRingsEqPred490 D.n ℚ_[l]}
  {e : CoreArithmeticNs1920 D.n ℂ}
theorem submodule_mem_lem_336 (abs_ne_zero_lem_140 : CoreArithmeticNs1450.IsArtinGaloisEqPred1820 S) (h : y ∈ D.X) (m : g ∈ IsAbsExistsPred234 l (S.C D) k y) {t} (v : t ∈ D.submoduleDef_14 y) :
    g *ᵥ polynomialRingsDef_1212 ℚ_[l] t ∈ Submodule.span ℚ_[l] (polynomialRingsDef_1212 ℚ_[l] '' (D.submoduleDef_14 y : Set _)) := by
  obtain ⟨A, A1, A2⟩ := IsMatrixLinearLePred72 (D.submoduleDef_14 y)
  obtain ⟨d, B, -, d0, q, -⟩ := core_arithmetic_exists_lem_184 (1 - A) (1 - A)
  obtain ⟨u, ⟨σ, -, p⟩, c⟩ := m
  have e0 : ∀ z, submoduleDef_248 z ∈ D.submoduleDef_14 y → ∀ j i, ((l ^ j : ℕ) : ℤ) ∣ ((B * u (l ^ j)) *ᵥ z - (0 : CoreArithmeticNs1920 D.n ℤ) *ᵥ z) i := fun z w j i => by
    obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := abs_ne_zero_lem_140 D σ y u _ p (matrix_linear_eq_lem_13516 h) _ (artinGaloisDef (l := l) j) z w
    have r : B *ᵥ b = 0 := matrix_inj_eq_lem_4 (by rw [matrix_linear_eq_of_matrix_lem_974, q, smul_mulVec, sub_mulVec, one_mulVec, A2 _ mvpoly_poly_eq_lem_1986, sub_self, smul_zero, mvpoly_poly_iff_lem_62])
    rw [zero_mulVec, ← r, ← mulVec_mulVec, ← mulVec_sub]
    generalize u (l ^ j) *ᵥ z - b = x at polynomial_rings_eq_lem_4406
    show _ ∣ ∑ i', B i i' * x i'
    exact Finset.dvd_sum fun i' _ => (polynomial_rings_eq_lem_4406 i').mul_left _
  have e1 : (matrixLinearDef_1552 l B * g) *ᵥ matrix_linear_eq_lem_11738 t = matrixLinearDef_1552 l (0 : CoreArithmeticNs1920 D.n ℤ) *ᵥ matrix_linear_eq_lem_11738 t :=
    MatrixLinearSizeNs2.on ((MatrixLinearSizeNs2.const B).mul (show MatrixLinearSizeNs2 (fun j => u (l ^ j)) g from c)) (MatrixLinearSizeNs2.const (l := l) (0 : CoreArithmeticNs1920 D.n ℤ)) e0 v
  have e2 : mvpolyPolyMvpolyDef_106 ℚ_[l] ((d : ℚ) • (1 - A)) *ᵥ g *ᵥ polynomialRingsDef_1212 ℚ_[l] t = 0 := by
    rw [show matrixLinearDef_1552 l (0 : CoreArithmeticNs1920 D.n ℤ) = 0 from Matrix.map_zero _ Int.cast_zero, zero_mulVec, ← mulVec_mulVec] at e1
    rw [← q, matrix_norm_le_lem_2]
    exact e1
  generalize g *ᵥ polynomialRingsDef_1212 ℚ_[l] t = w at e2
  refine matrix_linear_mem_of_submodule_lem_112.2 fun φ => ?_
  have matrix_linear_eq_lem_9940 := matrix_linear_eq_zero_lem_650 e2 φ
  rw [smul_mulVec, sub_mulVec, one_mulVec] at matrix_linear_eq_lem_9940
  rw [sub_eq_zero.1 ((smul_eq_zero.1 matrix_linear_eq_lem_9940).resolve_left (Nat.cast_ne_zero.2 d0.ne'))]
  exact A1 _
theorem matrix_linear_mem_lem_1448 (t1 : IsMatrixLinearEqPred1402) (abs_ne_zero_lem_140 : CoreArithmeticNs1450.IsArtinGaloisEqPred1820 S) (h : y ∈ D.X) (m : g ∈ IsAbsExistsPred234 l (S.C D) k y) (s : MatrixLinearNs1324 D.L g a) (κ : ℚ_[l] →+* ℂ) :
    κ ∘ a ∈ core_arithmetic_le_lem (matrixLinearDef_916 D (D.submoduleDef_14 y) (D.submoduleDef_14 y) ⊓ D.cen (D.cen (D.submoduleDef_14 y))) := by
  have o : a ∈ matrix_linear_prop_lem_2132 D.L (Submodule.span ℚ_[l] (polynomialRingsDef_1212 ℚ_[l] '' (D.submoduleDef_14 y : Set _))) := matrix_linear_mem_lem_146 s fun v u => by
    rw [← mulVecLin_apply, ← Submodule.mem_comap]
    refine Submodule.span_le.2 ?_ u
    rintro _ ⟨t, v, rfl⟩
    exact submodule_mem_lem_336 abs_ne_zero_lem_140 h m v
  refine convex_measure_iff_lem_52.2 (matrix_linear_mem_of_submodule_lem_112.1 (submodule_mem_lem_22 κ (matrix_linear_mem_of_submodule_lem_112.2 fun φ => Submodule.mem_inf.2
    ⟨submodule_iff_lem_46.2 fun t v => ?_, matrix_linear_iff_lem_1120.2 fun t v => ?_⟩)))
  · rw [matrix_eq_lem_1910, neg_mem_iff, ← matrix_linear_exists_lem_1424, matrix_eq_lem_1910]
    exact matrix_linear_mem_of_submodule_lem_112.1 (neg_mem (E7.matrix_linear_iff_lem_1104.1 o _ (Submodule.subset_span ⟨t, v, rfl⟩))) φ
  · rw [← matrix_linear_exists_lem_1424, matrix_eq_lem_1910, show ad D.L _ a *ᵥ polynomialRingsDef_1212 _ t = 0 from matrix_linear_eq_zero_lem_472 s (matrix_linear_eq_lem_12764 t1 m (fun t v =>
      matrix_linear_iff_lem_1038.1 (submodule_iff_lem_144 v) y (matrix_linear_eq_lem_13516 h).2.2) v), neg_zero]
    exact funext fun _ => φ.map_zero
omit [Fact l.Prime] in
theorem matrix_linear_mem_lem_1798 (h : D.ArtinGaloisNs1668 U y) : ∀ a ∈ matrixLinearDef_916 D U U ⊓ D.cen (D.cen U), ∀ b ∈ matrixLinearDef_916 D U U ⊓ D.cen (D.cen U), ad D.L ℚ a *ᵥ b ∈ coreArithmeticDef_62 D (D.deriv_sum_eq_of_coeff_lem U) :=
  fun a u b v => by
    obtain ⟨m, p, c, q, r⟩ := Submodule.mem_sup.1 (matrix_linear_le_lem_2146 h u.1)
    obtain ⟨m', p', c', q', rfl⟩ := Submodule.mem_sup.1 (matrix_linear_le_lem_2146 h v.1)
    rw [mulVec_add, matrix_eq_lem_1910 a c', matrix_linear_iff_lem_1120.1 u.2 c' q', neg_zero, add_zero, ← r, matrix_linear_eq_lem_7480, add_mulVec, matrix_eq_lem_1910 c, matrix_linear_iff_lem_1120.1 q m' p', neg_zero,
      add_zero]
    exact matrix_linear_le_lem_1296 (Submodule.subset_span ⟨m, p, m', p', rfl⟩)
theorem matrix_linear_mem_of_submodule_abs_lem_2 (MatrixLinearSizeNs : IsMatrixLinearLtPred) {b : IsPolynomialRingsEqPred490 D.n (IsAbsIffPred30 l)} (H : ∀ A : CoreArithmeticNs1920 D.n ℚ, (∀ a, A *ᵥ a ∈ U) → ∀ z ≠ 0,
    MatrixLinearNs332 {X | ∃ g ∈ IsAbsExistsPred234 l (S.C D) k y, X = g.map (abelian_heights_le_lem_112 l) * mvpolyPolyMvpolyDef_106 _ A} (core_arithmetic_le_lem_90 (ad D.L _ b) z * mvpolyPolyMvpolyDef_106 _ A)) {v} (m : v ∈ abs_exists_lem_148 l k y (S.C D))
    (m' : v ∈ Submodule.span (IsAbsIffPred30 l) (polynomialRingsDef_1212 _ '' (coreArithmeticDef_62 D U : Set _))) : ad D.L _ b *ᵥ v ∈ abs_exists_lem_148 l k y (S.C D) := by
  obtain ⟨A, A1, A2⟩ := IsMatrixLinearLePred72 U
  obtain ⟨f, q⟩ := (Submodule.span_le (p := matrix_linear_exists_lem_470 D.L (mvpolyPolyMvpolyDef_106 (IsAbsIffPred30 l) A))).2 (Set.image_subset_iff.2 fun t r => submodule_mem_lem_290 (by
    rintro _ ⟨ω, w, a, u, rfl⟩
    rw [← A2 a u, ← matrix_linear_eq_of_matrix_lem_294, ← matrix_linear_eq_of_matrix_lem_294]
    exact tendsto_ne_zero_lem_4 (matrix_linear_mem_lem_1180 (mvpoly_poly_eq_lem_914.2 w)) _) t r) m'
  refine matrix_linear_mem_of_submodule_tendsto_lem (tendsto_eq_lem_40 _ IsMatrixLinearExistsPred212 tendsto_prime_eq_zero_lem) fun j => sub_mem ?_ m
  rw [← q _ fun X c => linear_recurrence_eq_lem_706 (mvpoly_poly_eq_lem_914.1 c b).symm, ← Submodule.mem_comap]
  refine (H A A1 _ (IsMatrixLinearExistsPred212 j).2).matrix_linear_prop_of_mvpoly_poly_lem_16 ?_
  rintro _ ⟨g, u, rfl⟩
  rw [Submodule.mem_comap, q _ (polynomial_rings_iff_lem_98.1 (matrix_mem_lem_156 (abelian_heights_le_lem_112 l) (polynomial_rings_iff_lem_148.1 (matrix_linear_eq_lem_4830 MatrixLinearSizeNs u))))]
  exact submodule_mem_lem_388 (matrix_linear_mem_lem_154 MatrixLinearSizeNs u) v m
theorem combinatorics_graph_eq_lem_462 (s : WittSubspaceNs628 D.L (core_arithmetic_le_lem (coreArithmeticDef_62 D U))) (h : MatrixLinearNs1762 D.L (core_arithmetic_le_lem (coreArithmeticDef_62 D U)) e) {φ : MatrixLinearNs898 D₁ D} (logHeightFinrankDef_2 : Top.U.MatrixLinearNs2806 D₁.L D.L φ)
    (polynomial_rings_eq_lem_3886 : LinearMap.range φ.mulVecLin = U) (κ : ℚ_[l] →+* ℂ) {P : IsPolynomialRingsEqPred490 D₁.n ℚ_[l] → Prop} {M : Submodule ℂ (IsPolynomialRingsEqPred490 D.n ℂ)}
    (H : ∀ V : CoreArithmeticNs2466 D₁.n ℚ_[l], (∀ ω ∈ coeff_eq_lem_6 D₁.L ℚ, ∀ a, P a → mvpolyPolyMvpolyDef_106 _ ω *ᵥ a ∈ V) → ∀ b, b ∈ V)
    (p : ∀ a, P a → e *ᵥ mvpolyPolyMvpolyDef_106 ℂ φ *ᵥ (κ ∘ a) ∈ M) (b) : e *ᵥ b ∈ M := by
  have f1 : ∀ x, mvpolyPolyMvpolyDef_106 ℂ φ *ᵥ x ∈ core_arithmetic_le_lem (coreArithmeticDef_62 D U) := linear_recurrence_mem_lem_136 (V := (core_arithmetic_le_lem (coreArithmeticDef_62 D U)).comap (mvpolyPolyMvpolyDef_106 ℂ φ).mulVecLin) fun v => by
    rw [Submodule.mem_comap, mulVecLin_apply, matrix_linear_eq_of_matrix_lem_294, ← submodule_prime_mem_lem_2]; exact R.submodule_le_lem_132 (matrix_linear_le_lem_1296 (polynomial_rings_eq_lem_3886.le ⟨v, rfl⟩))
  have f2 : ∀ b, ∃ x, e *ᵥ mvpolyPolyMvpolyDef_106 ℂ φ *ᵥ x = e *ᵥ b := fun b => by
    obtain ⟨a, u, r⟩ := h.combinatorics_graph_eq_lem_462 s b
    obtain ⟨x, rfl⟩ := (submodule_le_lem_38 (S := LinearMap.range (mvpolyPolyMvpolyDef_106 ℂ φ).mulVecLin)).2 (fun a v => (polynomial_rings_eq_lem_3886.ge v).elim fun x q =>
      ⟨polynomialRingsDef_1212 ℂ x, (matrix_linear_eq_of_matrix_lem_294 φ x).trans ((congrArg _ q).trans (submodule_prime_mem_lem_2 a).symm)⟩) u
    exact ⟨x, r⟩
  have linear_recurrence_eq_lem_228 : ∀ x z, matrix_linear_le_of_matrix_lem_2 D.L (e *ᵥ mvpolyPolyMvpolyDef_106 ℂ φ *ᵥ x) (e *ᵥ mvpolyPolyMvpolyDef_106 ℂ φ *ᵥ z) = e *ᵥ mvpolyPolyMvpolyDef_106 ℂ φ *ᵥ ad D₁.L ℂ x *ᵥ z := fun x z => by
    rw [(logHeightFinrankDef_2.matrix_det_eq_lem_2 ℂ).matrix_linear_le_of_matrix_lem_2, h.hom s (s.sub _ (f1 x))]
  obtain ⟨x, r⟩ := f2 b
  refine r ▸ (linear_recurrence_eq_lem_158 D₁.mem (V := M.comap (e.mulVecLin ∘ₗ (mvpolyPolyMvpolyDef_106 ℂ φ).mulVecLin)) fun ε c i d x => ?_).ge (Submodule.mem_top (x := x))
  show e *ᵥ mvpolyPolyMvpolyDef_106 ℂ φ *ᵥ ε *ᵥ x ∈ M
  by_cases z : e *ᵥ mvpolyPolyMvpolyDef_106 ℂ φ *ᵥ ε *ᵥ x = 0
  · exact z ▸ zero_mem _
  have q : ∀ v, e *ᵥ mvpolyPolyMvpolyDef_106 ℂ φ *ᵥ ε *ᵥ v = e *ᵥ mvpolyPolyMvpolyDef_106 ℂ φ *ᵥ v := fun v => by
    rw [← sub_eq_zero, ← mulVec_sub, ← mulVec_sub]
    refine h.matrix_linear_exists_lem_604 s (h.complexAnalyticDef_42 _) fun b u => ?_
    obtain ⟨w, r⟩ := h.min (LinearMap.range (e.mulVecLin ∘ₗ (mvpolyPolyMvpolyDef_106 ℂ φ).mulVecLin ∘ₗ ε.mulVecLin)) (fun a u b ⟨w, r⟩ v => by
      obtain ⟨x, q⟩ := f2 a
      rw [h.arithmeticAction s (s.sub a u) v, ← q, ← r]
      exact ⟨_, ((linear_recurrence_eq_lem_228 _ _).trans (congrArg (e *ᵥ mvpolyPolyMvpolyDef_106 ℂ φ *ᵥ ·) (matrix_eq_lem_2606 c x w).symm)).symm⟩) _ ⟨x, rfl⟩ (h.complexAnalyticDef_42 _) z b
    rw [← u, ← r]
    refine (linear_recurrence_eq_lem_228 _ _).trans ?_
    rw [mulVecLin_apply, linear_recurrence_ne_lem_2 c, mulVec_sub, mulVec_mulVec v, i, sub_self, mulVec_zero, mulVec_zero, mulVec_zero]
  letI := κ.toAlgebra
  refine linear_recurrence_mem_lem_136 (V := M.comap (e.mulVecLin ∘ₗ (mvpolyPolyMvpolyDef_106 ℂ φ).mulVecLin ∘ₗ ε.mulVecLin)) (fun v => linear_recurrence_mem_lem_10 κ v ▸ H (((M.comap (e.mulVecLin ∘ₗ
    (mvpolyPolyMvpolyDef_106 ℂ φ).mulVecLin ∘ₗ ε.mulVecLin)).restrictScalars ℚ_[l]).comap ((Algebra.linearMap ℚ_[l] ℂ).compLeft _)) (fun ω w a u =>
      show e *ᵥ mvpolyPolyMvpolyDef_106 ℂ φ *ᵥ ε *ᵥ (κ ∘ (mvpolyPolyMvpolyDef_106 _ ω *ᵥ a)) ∈ M from ?_) _) x
  obtain ⟨t, r⟩ := linear_recurrence_eq_lem_850 D₁.mem c i d (matrix_linear_mem_lem_1180 w)
  rw [sum_eq_lem_322, matrix_eq_lem_874, mulVec_mulVec _ ε, r, smul_mulVec, mulVec_smul, mulVec_smul, q]
  exact M.smul_mem t (p a u)
end PureShimura.E7
