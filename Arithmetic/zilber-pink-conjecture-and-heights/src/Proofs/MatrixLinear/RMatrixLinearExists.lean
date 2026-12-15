import Proofs.MatrixLinear.RWittSubspaceNs114

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs606.R
open Matrix Complex Module PureShimura.L PureShimura.MatrixLinearNs806 PureShimura.E PureShimura.LT PureShimura.E.MatrixLinearNs1048
open LieAlgebra (IsSimple)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
open Submodule (map comap)

section
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤] [IsSimple ℂ 𝔤] {H : LieSubalgebra ℂ 𝔤}
theorem matrix_linear_exists_lem_1214 (_ : H.IsCartanSubalgebra) : ∃ r, Nonempty (LieAlgebra.Basis (Fin r) H) := by
  classical
  have : IsAddTorsionFree 𝔤 := .of_isTorsionFree ℂ 𝔤
  obtain ⟨ι, _, ⟨b⟩⟩ : ∃ (ι : Type) (_ : Fintype ι), Nonempty (LieAlgebra.Basis ι H) := ⟨_, inferInstance,
    (LieAlgebra.exists_basis_of_base (LieAlgebra.IsKilling.rootSystem H).nonempty_base.some).nonempty⟩
  have g := (Fintype.equivFin ι).symm
  exact ⟨_, ⟨⟨b.A.submatrix g g, b.h ∘ g, b.e ∘ g, b.f ∘ g, by rw [g.surjective.range_comp]; exact b.5, by
    rw [g.surjective.range_comp, g.surjective.range_comp]; exact b.6, b.7.comp g g.injective, nondegenerate_of_det_ne_zero (by
      rw [det_submatrix_equiv_self]; exact b.8.det_ne_zero), fun _ => b.9 _, fun _ _ => b.10 _ _, fun _ _ => b.11 _ _,
    fun _ _ => b.12 _ _, fun _ _ d => b.13 _ _ (g.injective.ne d)⟩⟩⟩
theorem matrix_linear_eq_of_mvpoly_poly_lem (a : ∀ x ∈ H, ∀ y ∈ H, ⁅x, y⁆ = 0) (a' : ∀ y, (∀ x ∈ H, ⁅x, ⁅x, y⁆⁆ = 0) → y ∈ H) :
    ∃ r, Nonempty (LieAlgebra.Basis (Fin r) H) :=
  have : IsLieAbelian H := ⟨fun x y => Subtype.ext (a _ x.2 _ y.2)⟩
  matrix_linear_exists_lem_1214 ⟨inferInstance, le_antisymm (fun y m => a' y fun x k =>
    a x k _ ((LieSubalgebra.mem_normalizer_iff' H y).1 m x k)) H.le_normalizer⟩
theorem matrix_linear_exists_lem_10 {r : ℕ} (b : LieAlgebra.Basis (Fin r) H) (s : b.A.IsSymm) {x y : 𝔤} (h : ∀ t : H, (∃ z : ℂ, ⁅t.1, x⁆ = z • x) ∧
    ∃ z : ℂ, ⁅t.1, y⁆ = z • y) (u : x ∉ H) (v : ⁅x, y⁆ ∉ H) : ⁅x, ⁅x, y⁆⁆ = 0 := by_contra fun d => by
  obtain ⟨J, _, B, w, W⟩ := MatrixLinearStruct62 b
  obtain ⟨N, tensorLiouvilleDef_126⟩ := core_arithmetic_exists_lem_578 (matrix_linear_eq_lem_4722 b) s
  let P := fun (y : 𝔤) (v : Fin r → ℤ) => ∀ t : H, ⁅t.1, y⁆ = (∑ k, v k * b.baseSupp k t) • y
  have ex : ∀ y ≠ 0, ∃ j, B.repr y j ≠ 0 := fun y n => Finsupp.ne_iff.1 ((map_ne_zero_iff _ B.repr.injective).2 n)
  have p0 : ∀ y ≠ 0, (∀ t : H, ∃ z : ℂ, ⁅t.1, y⁆ = z • y) → ∃ v, P y v := fun y n k => (ex y n).elim fun j m =>
    ⟨w j, fun t => (k t).elim fun z e => W.abs_eq_lem_14 e m ▸ e⟩
  have p1 : ∀ {y y' v v'}, P y v → P y' v' → P ⁅y, y'⁆ (v + v') := fun a a' t => by
    simp only [leibniz_lie t.1, a t, a' t, smul_lie, lie_smul, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib, add_smul]
  have p2 : ∀ {y v}, P y v → y ≠ 0 → v ⬝ᵥ b.A *ᵥ v ≤ 2 ∧ (y ∉ H → v ⬝ᵥ b.A *ᵥ v = 2) := fun {y v} a n => by
    obtain ⟨j, m⟩ := ex y n
    by_cases z : v = 0
    · exact ⟨by simp [z], fun k => absurd (coeff_mem_of_mvpoly_poly_lem (W := H.toSubmodule) B fun j m => W.tor j ((W.wt a m).trans z)) k⟩
    · exact have := tensorLiouvilleDef_126.core_arithmetic_lt_lem_548 (W.wt a m ▸ W.IsMvpolyPolyCoeffNeZeroPred j (W.wt a m ▸ z) :); ⟨this.le, fun _ => this⟩
  have n1 : x ≠ 0 := fun e => u (e ▸ zero_mem H)
  have polynomial_rings_not_lem_24 : y ≠ 0 := fun e => d (by simp [e])
  obtain ⟨p, a⟩ := p0 x n1 fun t => (h t).1
  obtain ⟨q, a'⟩ := p0 y polynomial_rings_not_lem_24 fun t => (h t).2
  have witt_subspace_eq_lem_336 := (p2 a n1).2 u
  have core_arithmetic_exists_lem_182 := (p2 a' polynomial_rings_not_lem_24).1
  have matrix_linear_ne_zero_lem_334 := (p2 (p1 a a') fun e => v (e ▸ zero_mem H)).2 v
  have core_arithmetic_exists_lem_1208 := (p2 (p1 a (p1 a a')) d).1
  simp only [mulVec_add, add_dotProduct, dotProduct_add] at matrix_linear_ne_zero_lem_334 core_arithmetic_exists_lem_1208
  omega
end

variable {n : ℕ} {L : MatrixMatrixSumStruct n} {S T T₀ : Submodule ℂ (IsPolynomialRingsEqPred490 n ℂ)} {e ε : CoreArithmeticNs1920 n ℂ}
theorem WittSubspaceNs628.top (s : WittSubspaceNs628 L S) : WittSubspaceNs628 L ⊤ := ⟨fun _ _ _ _ => trivial, fun x k a _ => by
  rw [matrixLinearDef_2, matrix_linear_eq_lem_12614, show ad L ℂ x = 0 from ext_iff_mulVec.2 fun b => by
    rw [matrix_eq_lem_1910, show _ *ᵥ x = 0 from k b trivial, neg_zero, zero_mulVec], zero_mul, trace_zero],
  s.inv.imp fun _ h => ⟨h.1, fun _ _ => trivial, h.2.2⟩⟩
theorem MatrixLinearNs1762.sum_eq_lem_6 (h : MatrixLinearNs1762 L S e) (s : WittSubspaceNs628 L S) : ∃ (𝔤 : Type) (_ : LieRing 𝔤) (_ : LieAlgebra ℂ 𝔤) (_ : FiniteDimensional ℂ 𝔤)
    (_ : IsSimple ℂ 𝔤) (j : 𝔤 →ₗ[ℂ] IsPolynomialRingsEqPred490 n ℂ) (p : IsPolynomialRingsEqPred490 n ℂ →ₗ[ℂ] 𝔤), (∀ x, p (j x) = x) ∧ (∀ a, j (p a) = e *ᵥ a) ∧
      ∀ x y, j ⁅x, y⁆ = matrix_linear_le_of_matrix_lem_2 L (j x) (j y) := by
  letI := primeDef_224 L ℂ
  letI := la L ℂ
  let K : LieSubalgebra ℂ (IsPolynomialRingsEqPred490 n ℂ) := { LinearMap.eqLocus e.mulVecLin LinearMap.id with
    lie_mem' := fun {a b} (u : e *ᵥ a = a) v => h.polyIdealPrimeDef a (u ▸ h.le a) b v }
  obtain ⟨x, x1, core_arithmetic_le_lem_5742⟩ := h.ex
  refine ⟨K, _, _, inferInstance, ⟨fun I => or_iff_not_imp_left.2 fun d => eq_top_iff.2 fun b _ => ?_, fun a => core_arithmetic_le_lem_5742 (h.matrix_linear_exists_lem_604 s x1
    fun b u => congrArg Subtype.val (a.trivial ⟨b, u⟩ ⟨x, x1⟩))⟩, K.incl.toLinearMap, e.mulVecLin.codRestrict K.toSubmodule h.complexAnalyticDef_42,
    fun x => Subtype.ext x.2, fun _ => rfl, fun _ _ => rfl⟩
  obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := (Submodule.ne_bot_iff I.toSubmodule).1 (mt (LieSubmodule.toSubmodule_eq_bot I).1 d)
  obtain ⟨c, c1, c2⟩ := h.min (I.toSubmodule.map K.incl.toLinearMap) (fun a u _ ⟨c, v, w⟩ t => ⟨⁅(⟨_, h.complexAnalyticDef_42 a⟩ : K), c⁆,
    I.lie_mem v, (congrArg (matrix_linear_le_of_matrix_lem_2 L _) w).trans (h.arithmeticAction s (s.sub a u) t).symm⟩) z ⟨z, matrix_linear_mem_lem_1776, rfl⟩ z.2 (fun d => matrix_linear_ne_zero_lem_38 (Subtype.ext d)) b
  exact (Subtype.ext (c2.trans b.2) : c = b) ▸ c1
variable (L S T) in
def CoreArithmeticNs3552 : Prop := (∀ t ∈ T, (∀ b ∈ S, matrix_linear_le_of_matrix_lem_2 L t b ∈ S) ∧ ∀ t' ∈ T, matrix_linear_le_of_matrix_lem_2 L t t' = 0) ∧ ∀ z ∈ S, (∀ t ∈ T, matrix_linear_le_of_matrix_lem_2 L t (matrix_linear_le_of_matrix_lem_2 L t z) = 0) → z ∈ T
theorem MatrixLinearNs1762.tor (h : MatrixLinearNs1762 L S e) (s : WittSubspaceNs628 L S) (c : CoreArithmeticNs3552 L S T) : ∀ t ∈ T, e *ᵥ t ∈ T := fun t u => c.2 _ (h.le t) fun a v => by
  rw [← h.matrix_linear_mem_lem_14 s (c.1 a v).1, (c.1 a v).2 t u, mulVec_zero, matrix_linear_le_of_matrix_lem_2, mulVec_zero]
theorem MatrixLinearNs1762.matrix_linear_eq_of_mvpoly_poly_lem (h : MatrixLinearNs1762 L S e) (s : WittSubspaceNs628 L S) (c : CoreArithmeticNs3552 L S T) : ∃ (𝔤 : Type) (_ : LieRing 𝔤) (_ : LieAlgebra ℂ 𝔤)
    (_ : FiniteDimensional ℂ 𝔤) (_ : IsSimple ℂ 𝔤) (j : 𝔤 →ₗ[ℂ] IsPolynomialRingsEqPred490 n ℂ) (p : IsPolynomialRingsEqPred490 n ℂ →ₗ[ℂ] 𝔤) (H : LieSubalgebra ℂ 𝔤) (r : ℕ)
    (_ : LieAlgebra.Basis (Fin r) H), (∀ x, p (j x) = x) ∧ (∀ a, j (p a) = e *ᵥ a) ∧ (∀ x, e *ᵥ j x = j x) ∧
      (∀ x, x ∈ H ↔ j x ∈ T) ∧ ∀ a, (∀ b ∈ S, matrix_linear_le_of_matrix_lem_2 L a b ∈ S) → ∀ y, j ⁅p a, y⁆ = matrix_linear_le_of_matrix_lem_2 L a (j y) := by
  obtain ⟨𝔤, _, _, _, _, j, p, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68⟩ := h.sum_eq_lem_6 s
  have prop_fld_1064 : ∀ x, e *ᵥ j x = j x := fun x => by rw [← core_arithmetic_eq_lem_9840, mvpolyPolyDef_950]
  have h_eq_hyp_8928 : ∀ a, (∀ b ∈ S, matrix_linear_le_of_matrix_lem_2 L a b ∈ S) → ∀ y, j ⁅p a, y⁆ = matrix_linear_le_of_matrix_lem_2 L a (j y) := fun a u y => by rw [prop_fld_68, core_arithmetic_eq_lem_9840, ← h.arithmeticAction s u (prop_fld_1064 y)]
  have h_eq_hyp_8372 : ∀ x y, j x ∈ T → j y ∈ T → ⁅x, y⁆ = 0 := fun x y u v => by rw [← mvpolyPolyDef_950 ⁅x, y⁆, prop_fld_68, (c.1 _ u).2 _ v, map_zero]
  obtain ⟨r, ⟨b⟩⟩ := R.matrix_linear_eq_of_mvpoly_poly_lem (H := ⟨T.comap j, fun u v => Set.mem_of_eq_of_mem (h_eq_hyp_8372 _ _ u v) (zero_mem (T.comap j))⟩)
    (fun x u y v => h_eq_hyp_8372 x y u v) fun y k => c.2 _ (prop_fld_1064 y ▸ h.le _) fun t u => by
      rw [← h_eq_hyp_8928 t (c.1 t u).1, ← h_eq_hyp_8928 t (c.1 t u).1, k _ (show j (p t) ∈ T from core_arithmetic_eq_lem_9840 t ▸ h.tor s c t u), map_zero]
  exact ⟨𝔤, _, _, ‹_›, ‹_›, j, p, _, r, b, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_1064, fun _ => Iff.rfl, h_eq_hyp_8928⟩
variable (L) in
abbrev primeSpectrumIdealPrimeSpectrumDef_10 (a : IsPolynomialRingsEqPred490 n ℂ) (z : ℂ) := Module.End.eigenspace (ad L ℂ a).mulVecLin z
variable (L e) in
abbrev combinatoricsGraphDef_36 := ⨅ a ∈ LinearMap.range e.mulVecLin, LinearMap.ker (ad L ℂ a).mulVecLin
theorem matrix_iff_lem_68 {a y : IsPolynomialRingsEqPred490 n ℂ} {z : ℂ} : y ∈ primeSpectrumIdealPrimeSpectrumDef_10 L a z ↔ matrix_linear_le_of_matrix_lem_2 L a y = z • y := Module.End.mem_eigenspace_iff

theorem matrix_linear_prop_of_matrix_lem_296 (ty : IsPolynomialRingsIffPred30) (finrankDef_12 : Lie.ArtinGaloisStruct8) (s : WittSubspaceNs628 L S) (h : MatrixLinearNs1762 L S e) (h₀ : MatrixLinearNs1762 L ⊤ ε) (complexAnalyticDef_42 : ε * e = e) (c : CoreArithmeticNs3552 L ⊤ T) (c₀ : CoreArithmeticNs3552 L S T₀)
    (l : T₀ ≤ T) {m : (ℂ ≃+* ℂ) → IsPolynomialRingsEqPred490 n ℂ} (m1 : ∀ σ, m σ ∈ T₀ ∧ ∀ y, matrix_linear_le_of_matrix_lem_2 L (m σ) (matrix_linear_le_of_matrix_lem_2 L (m σ) (matrix_linear_le_of_matrix_lem_2 L (m σ) y)) = matrix_linear_le_of_matrix_lem_2 L (m σ) y)
    (sum_le_lem_288 : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R : IsPolynomialRingsEqPred490 n ℂ →ₗ[ℂ] Matrix ι ι ℂ), (∀ a, R (e *ᵥ a) = R a) →
      (∀ a, (∀ b ∈ S, matrix_linear_le_of_matrix_lem_2 L a b ∈ S) → ∀ b, R (matrix_linear_le_of_matrix_lem_2 L a b) = R a * R b - R b * R a) →
      (∀ σ, ∃ X, X * X = -1 ∧ ∀ b, X * R b - R b * X = (2 * I) • R (matrix_linear_le_of_matrix_lem_2 L (m σ) b)) → R = 0) :
    (∀ y, (∀ t ∈ T₀, e *ᵥ t = t → matrix_linear_le_of_matrix_lem_2 L t y = 0) → y ∈ LinearMap.range e.mulVecLin ⊔ combinatoricsGraphDef_36 L e) ∧
    4 ≤ finrank ℂ ↥(LinearMap.range e.mulVecLin ⊓ T₀) ∧ ∃ σ ν, (∀ a b c, ε *ᵥ a = a → (∀ s ∈ T, (∃ z, a ∈ primeSpectrumIdealPrimeSpectrumDef_10 L s z) ∧
      ∃ z, b ∈ primeSpectrumIdealPrimeSpectrumDef_10 L s z) → a ∉ T → c = matrix_linear_le_of_matrix_lem_2 L a b → c ∉ T → matrix_linear_le_of_matrix_lem_2 L a c = 0) ∧ ν ∈ T ∧ ε *ᵥ ν = ν ∧ ⨆ i : ℤ, primeSpectrumIdealPrimeSpectrumDef_10 L ν i = ⊤ ∧
      finrank ℂ ↥(combinatoricsGraphDef_36 L e ⊓ primeSpectrumIdealPrimeSpectrumDef_10 L (ε *ᵥ m σ) 1) < finrank ℂ ↥(LinearMap.range e.mulVecLin ⊓ primeSpectrumIdealPrimeSpectrumDef_10 L (ε *ᵥ m σ) 1) ∧
      ((ε *ᵥ m σ ∈ LinearMap.range e.mulVecLin ∧ ⨆ i : ℤ, primeSpectrumIdealPrimeSpectrumDef_10 L ν (2 * i) = LinearMap.range e.mulVecLin ⊔ combinatoricsGraphDef_36 L e) ∨
        ((primeSpectrumIdealPrimeSpectrumDef_10 L ν 0).map ε.mulVecLin = LinearMap.range e.mulVecLin ⊔ T.map ε.mulVecLin ∧ finrank ℂ (T.map ε.mulVecLin) ≤ 7)) := by
  obtain ⟨𝔤, _, _, _, _, j, p, H, r, b, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68, prop_fld_1064, h_eq_hyp_8928⟩ := h₀.matrix_linear_eq_of_mvpoly_poly_lem s.top c
  obtain ⟨𝔰, _, _, _, _, i, q, H', r', b', core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670, core_arithmetic_le_lem_3792, core_arithmetic_le_lem_5312⟩ := h.matrix_linear_eq_of_mvpoly_poly_lem s c₀
  replace h_eq_hyp_8928 := fun a => h_eq_hyp_8928 a fun _ _ => trivial
  have matrix_eq_lem_2552 : Function.Injective j := Function.LeftInverse.injective mvpolyPolyDef_950
  have ii : Function.Injective i := Function.LeftInverse.injective core_arithmetic_le_lem_4728
  have h_eq_hyp_8372 : ∀ x y, matrix_linear_le_of_matrix_lem_2 L (j x) y = j ⁅x, p y⁆ := fun x y => by rw [← lie_skew, map_neg, h_eq_hyp_8928, matrix_linear_le_of_matrix_lem_2, matrix_eq_lem_1910]
  have core_arithmetic_le_lem_5848 : ∀ a, (∀ b ∈ S, matrix_linear_le_of_matrix_lem_2 L a b ∈ S) → ∀ y, q (matrix_linear_le_of_matrix_lem_2 L a y) = ⁅q a, q y⁆ := fun a u y => ii (by rw [core_arithmetic_le_lem_5312 a u, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_2850, h.matrix_linear_mem_lem_14 s u])
  have linear_recurrence_eq_lem_96 : ∀ z, j (p (i z)) = i z := fun z => by rw [core_arithmetic_eq_lem_9840, ← core_arithmetic_le_lem_3670, mulVec_mulVec, complexAnalyticDef_42]
  obtain ⟨f, f1⟩ : ∃ f : 𝔰 →ₗ⁅ℂ⁆ 𝔤, ∀ z, j (f z) = i z := ⟨⟨p.comp i, fun {x y} => matrix_eq_lem_2552 (show j (p (i _)) = j ⁅p (i x), p (i y)⁆ by
    rw [linear_recurrence_eq_lem_96, h_eq_hyp_8928, linear_recurrence_eq_lem_96, ← core_arithmetic_le_lem_5312 _ (s.sub _ (core_arithmetic_le_lem_3670 x ▸ h.le _)), core_arithmetic_le_lem_4728])⟩, linear_recurrence_eq_lem_96⟩
  have artin_galois_mem_lem_526 : Function.Injective f := fun x y u => ii (by rw [← f1, u, f1])
  have ac : ∀ σ, MatrixLinearNs2194 f (p (m σ)) (⟨q (m σ), (core_arithmetic_le_lem_3792 _).2 (core_arithmetic_le_lem_2850 _ ▸ h.tor s c₀ _ (m1 σ).1)⟩ : H') := fun σ y =>
    matrix_eq_lem_2552 (by rw [h_eq_hyp_8928, f1, f1, core_arithmetic_le_lem_5312 _ (c₀.1 _ (m1 σ).1).1])
  have matrix_linear_eq_lem_2250 : ∀ σ, LieAlgebra.ad ℂ 𝔤 (p (m σ)) ^ 3 = LieAlgebra.ad ℂ 𝔤 (p (m σ)) := fun σ => LinearMap.ext fun y =>
    matrix_eq_lem_2552 (show j ⁅_, ⁅_, ⁅_, y⁆⁆⁆ = j ⁅_, y⁆ by simp only [h_eq_hyp_8928, (m1 σ).2])
  have linear_recurrence_eq_lem_486 : combinatoricsGraphDef_36 L e = (matrix_mem_lem_14 f).comap p := Submodule.ext fun y => by
    simp only [matrix_mem_lem_14, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.mem_ker, LieAlgebra.ad_apply, ← map_eq_zero_iff j matrix_eq_lem_2552,
      ← h_eq_hyp_8372, f1]
    exact ⟨fun k z => k _ ⟨_, core_arithmetic_le_lem_3670 z⟩, fun k _ ⟨a, u⟩ => ((core_arithmetic_le_lem_2850 a).trans u) ▸ k (q a)⟩
  have linear_recurrence_eq_lem_500 : LinearMap.range e.mulVecLin = f.range.toSubmodule.map j := le_antisymm (fun _ ⟨a, u⟩ =>
    ⟨_, ⟨q a, rfl⟩, (f1 _).trans ((core_arithmetic_le_lem_2850 a).trans u)⟩) fun _ ⟨_, ⟨z, u⟩, v⟩ => ⟨i z, (core_arithmetic_le_lem_3670 z).trans ((f1 z).symm.trans ((congrArg j u).trans v))⟩
  have linear_recurrence_eq_lem_320 : ∀ A B : Submodule ℂ 𝔤, A.map j ⊔ B.comap p = (A ⊔ B).comap p := fun A B => le_antisymm (sup_le (fun _ ⟨a, u, v⟩ =>
    v ▸ Submodule.mem_comap.2 ((mvpolyPolyDef_950 a).symm ▸ Submodule.mem_sup_left u)) (Submodule.comap_mono le_sup_right)) fun y u => by
      obtain ⟨a, v, d, w, t⟩ := Submodule.mem_sup.1 (Submodule.mem_comap.1 u)
      exact Submodule.mem_sup.2 ⟨_, ⟨a, v, rfl⟩, y - j a, Submodule.mem_comap.2 (by
        rwa [map_sub, mvpolyPolyDef_950, ← t, add_sub_cancel_left]), add_sub_cancel _ _⟩
  have linear_recurrence_eq_lem_844 : ∀ x z, (Module.End.eigenspace (LieAlgebra.ad ℂ 𝔤 x) z).map j ≤ primeSpectrumIdealPrimeSpectrumDef_10 L (j x) z ∧
      primeSpectrumIdealPrimeSpectrumDef_10 L (j x) z ≤ (Module.End.eigenspace (LieAlgebra.ad ℂ 𝔤 x) z).comap p := fun x z =>
    ⟨fun _ ⟨y, u, v⟩ => v ▸ matrix_iff_lem_68.2 (by rw [h_eq_hyp_8372, mvpolyPolyDef_950, ← map_smul]; exact congrArg j (Module.End.mem_eigenspace_iff.1 u)),
      fun y u => Module.End.mem_eigenspace_iff.2 (by rw [← map_smul, ← matrix_iff_lem_68.1 u, h_eq_hyp_8372, mvpolyPolyDef_950]; rfl)⟩
  have linear_recurrence_eq_lem_372 : ∀ x, ⨆ k : ℤ, primeSpectrumIdealPrimeSpectrumDef_10 L (j x) k = (Lie.polynomial_rings_exists_lem x).comap p := fun x => le_antisymm
    (iSup_le fun k => (linear_recurrence_eq_lem_844 x k).2.trans (Submodule.comap_mono (le_iSup (fun k : ℤ => Module.End.eigenspace _ (k : ℂ)) k))) (by
      rw [← sup_bot_eq (Lie.polynomial_rings_exists_lem x), ← linear_recurrence_eq_lem_320, Lie.polynomial_rings_exists_lem, Submodule.map_iSup]
      exact sup_le (iSup_mono fun k => (linear_recurrence_eq_lem_844 x k).1) (le_iSup_of_le 0 fun y (u : p y = 0) => matrix_iff_lem_68.2 (by simp [h_eq_hyp_8372, u])))
  have core_arithmetic_le_of_matrix_zmod_lem : ∀ x, primeSpectrumIdealPrimeSpectrumDef_10 L (j x) 1 = (Module.End.eigenspace (LieAlgebra.ad ℂ 𝔤 x) 1).map j := fun x => le_antisymm (fun y u =>
    ⟨_, (linear_recurrence_eq_lem_844 x 1).2 u, by rw [← one_smul ℂ y, ← matrix_iff_lem_68.1 u, h_eq_hyp_8372, mvpolyPolyDef_950]⟩) (linear_recurrence_eq_lem_844 x 1).1
  have core_arithmetic_eq_lem_21820 : ∀ A B : Submodule ℂ 𝔤, A.comap p ⊓ B.map j = (A ⊓ B).map j := fun A B => Submodule.ext fun y =>
    ⟨fun ⟨u, z, v, w⟩ => ⟨z, ⟨mvpolyPolyDef_950 z ▸ w ▸ Submodule.mem_comap.1 u, v⟩, w⟩, fun ⟨z, v, w⟩ =>
      ⟨w ▸ Submodule.mem_comap.2 ((mvpolyPolyDef_950 z).symm ▸ v.1), z, v.2, w⟩⟩
  have core_arithmetic_eq_lem_17608 : ∀ A : Submodule ℂ 𝔤, finrank ℂ (A.map j) = finrank ℂ A := fun A => (Submodule.equivMapOfInjective j matrix_eq_lem_2552 A).finrank_eq.symm
  have core_arithmetic_eq_lem_2572 : T.map ε.mulVecLin = H.toSubmodule.map j := le_antisymm (fun _ ⟨t, u, v⟩ => ⟨p t, (prop_fld_1064 _).2 (core_arithmetic_eq_lem_9840 t ▸ h₀.tor s.top c t u),
    (core_arithmetic_eq_lem_9840 t).trans v⟩) fun _ ⟨x, u, v⟩ => ⟨j x, (prop_fld_1064 x).1 u, (prop_fld_68 x).trans v⟩
  have n1 : ∃ x ∈ Set.range fun σ => p (m σ), x ∉ matrix_mem_lem_14 f := by
    by_contra! k
    obtain ⟨x, x1, core_arithmetic_le_lem_5742⟩ := h.ex
    have := LinearMap.congr_fun (sum_le_lem_288 _ ((matrixDef_478 L ℂ).comp e.mulVecLin) (fun a => congrArg (ad L ℂ) (h.complexAnalyticDef_42 a)) (fun a u y =>
      (congrArg (ad L ℂ) (h.hom s u y)).trans (matrix_linear_eq_lem_4996 _ _)) fun σ => ⟨I • 1, by simp [smul_smul], fun y => by
        rw [LinearMap.comp_apply _ _ (matrix_linear_le_of_matrix_lem_2 L _ _), mulVecLin_apply, h.matrix_linear_mem_lem_14 s (c₀.1 _ (m1 σ).1).1, ← core_arithmetic_le_lem_2850, ← f1, ← h_eq_hyp_8928,
          LT.matrix_linear_iff_lem_1120.1 (k _ ⟨σ, rfl⟩)]
        simp⟩) x
    exact core_arithmetic_le_lem_5742 (h.matrix_linear_exists_lem_604 s x1 fun y _ => by rw [matrix_linear_le_of_matrix_lem_2, matrix_eq_lem_1910, ← x1, show ad L ℂ (e *ᵥ x) = 0 from this, zero_mulVec, neg_zero])
  have polynomial_rings_not_lem_24 : ¬ Lie.Ab b'.A (val_prod_le_lem (fun i => f (b'.e i)) (Set.range fun σ => p (m σ))) := fun a => by
    obtain ⟨t, ρ, abelianHeightsDef_526, r1, r2⟩ := matrix_linear_exists_of_matrix_lem_24 finrankDef_12 b' a
    refine abelianHeightsDef_526 (LinearMap.ext fun z => core_arithmetic_le_lem_4728 z ▸ LinearMap.congr_fun (sum_le_lem_288 t (ρ.comp q) (fun a => congrArg ρ (by rw [← core_arithmetic_le_lem_2850, core_arithmetic_le_lem_4728]))
      (fun a u y => (congrArg ρ (core_arithmetic_le_lem_5848 a u y)).trans (r1 _ _)) fun σ => ?_) (i z))
    obtain ⟨μ, v, -⟩ := (ac σ).min (b' := b') artin_galois_mem_lem_526 (matrix_linear_eq_lem_2250 σ)
    exact (r2 _ μ ⟨_, ⟨σ, rfl⟩, fun k => ((ac σ).coreArithmeticDef_570 k).1.trans (by rw [v, Int.cast_smul_eq_zsmul])⟩ v).imp fun X k =>
      ⟨k.1, fun y => (k.2 _).trans (congrArg (fun z => (2 * I) • ρ z) (core_arithmetic_le_lem_5848 _ (c₀.1 _ (m1 σ).1).1 y).symm)⟩
  obtain ⟨t1, t2, -, matrix_linear_le_lem_2088, _, ⟨σ, rfl⟩, ν, matrix_linear_lt_lem_352, matrix_linear_eq_lem_12402, matrix_linear_prop_lem_1706, matrix_linear_eq_lem_1684⟩ := ty 𝔤 H r b 𝔰 H' r' b' f _
    (fun z => n1.elim fun x u => u.2 (LT.matrix_linear_iff_lem_1120.2 fun y => by simp [z]))
    (fun _ ⟨z, u, v⟩ => (prop_fld_1064 _).2 (((congrArg j v).symm.trans (f1 z)) ▸ l ((core_arithmetic_le_lem_3792 z).1 u))) (Set.forall_mem_range.2 fun σ =>
      ⟨(prop_fld_1064 _).2 (core_arithmetic_eq_lem_9840 _ ▸ h₀.tor s.top c _ (l (m1 σ).1)), matrix_linear_eq_lem_2250 σ, (LieSubalgebra.mem_normalizer_iff _ _).2 fun _ ⟨z, u⟩ =>
        ⟨_, (ac σ z).symm.trans (congrArg _ u)⟩⟩) n1 polynomial_rings_not_lem_24
  refine ⟨fun y k => ?_, t2.trans ((Submodule.equivMapOfInjective i ii H'.toSubmodule).finrank_eq.trans_le (Submodule.finrank_mono
    fun _ ⟨z, u, v⟩ => v ▸ ⟨⟨_, core_arithmetic_le_lem_3670 z⟩, (core_arithmetic_le_lem_3792 z).1 u⟩)), σ, j ν, fun a y d u v w e' w' => ?_, (prop_fld_1064 ν).1 matrix_linear_lt_lem_352, prop_fld_68 ν, ?_, ?_,
    matrix_linear_eq_lem_1684.imp (fun t => ⟨linear_recurrence_eq_lem_500.ge ⟨_, t.1, core_arithmetic_eq_lem_9840 _⟩, ?_⟩) fun t => ⟨?_, core_arithmetic_eq_lem_2572 ▸ (core_arithmetic_eq_lem_17608 _).trans_le t.2⟩⟩
  · rw [linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320]
    exact matrix_linear_le_lem_2088 _ fun x u => matrix_eq_lem_2552 (by rw [← h_eq_hyp_8372, f1, k _ ((core_arithmetic_le_lem_3792 x).1 u) (core_arithmetic_le_lem_3670 x), map_zero])
  · obtain ⟨a, rfl⟩ : ∃ x, j x = a := ⟨p a, (core_arithmetic_eq_lem_9840 a).trans u⟩
    rw [h_eq_hyp_8372] at e'
    subst e'
    rw [h_eq_hyp_8372, mvpolyPolyDef_950, matrix_linear_exists_lem_10 b t1 (fun t => (v _ ((prop_fld_1064 _).1 t.2)).imp (Exists.imp fun z k => mvpolyPolyDef_950 a ▸ Module.End.mem_eigenspace_iff.1
      ((linear_recurrence_eq_lem_844 _ z).2 k)) (Exists.imp fun z k => Module.End.mem_eigenspace_iff.1 ((linear_recurrence_eq_lem_844 _ z).2 k))) (mt (prop_fld_1064 _).1 w) (mt (prop_fld_1064 _).1 w'),
      map_zero]
  · rw [linear_recurrence_eq_lem_372, matrix_linear_eq_lem_12402, Submodule.comap_top]
  · rwa [← core_arithmetic_eq_lem_9840, core_arithmetic_le_of_matrix_zmod_lem, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, core_arithmetic_eq_lem_21820, ← Submodule.map_inf _ matrix_eq_lem_2552, core_arithmetic_eq_lem_17608, core_arithmetic_eq_lem_17608]
  · rw [linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, ← t.2, ← linear_recurrence_eq_lem_372]
    refine iSup_congr fun k => Submodule.ext fun y => ?_
    rw [matrix_iff_lem_68, matrix_iff_lem_68, map_smul, matrix_linear_le_of_matrix_lem_2, matrix_linear_le_of_matrix_lem_2, matrix_linear_eq_zero_lem_1314, smul_mulVec, inv_smul_eq_iff₀ two_ne_zero, smul_smul]
  · rw [linear_recurrence_eq_lem_500, core_arithmetic_eq_lem_2572, ← Submodule.map_sup, ← t.1, ← Module.End.eigenspace_zero]
    exact le_antisymm (fun _ ⟨y, u, v⟩ => ⟨_, (linear_recurrence_eq_lem_844 ν 0).2 u, (core_arithmetic_eq_lem_9840 y).trans v⟩) fun _ ⟨y, u, v⟩ =>
      ⟨_, (linear_recurrence_eq_lem_844 ν 0).1 ⟨y, u, rfl⟩, (prop_fld_68 y).trans v⟩

end PureShimura.PolynomialRingsNs606.R
