import Proofs.ComplexAnalytic.GCoreArithmeticNs1836
import Proofs.ArtinGalois.GArtinGaloisNs1688
import Proofs.MatrixLinear.PureShimuraCoreArithmeticEq
import Proofs.MatrixLinear.MatrixLinearNs1470CombinatoricsGraphNs1064

set_option autoImplicit false
noncomputable section
namespace PureShimura.G
open Matrix MvPolynomial Filter Topology Set PureShimura.ComplexAnalyticNs6 PureShimura.WittSubspaceNs26
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218 linear_recurrence_le_lem mvpolyPolyIdealDef_66 IsAbsMvpolyPolyEqZeroPred)
open MatrixLinearNs642.MatrixLinearNs1470 (CombinatoricsGraphNs1064)

theorem hom {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ} (h : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) :
    eval (s • x) P = s ^ k * eval x P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d u => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← h.degree_eq_sum_deg_support u]
  ring
theorem matrix_linear_eq_lem_7162 {A κ : Type} (θ : A → κ → ℂ) (c₀ : κ) (y : A) : linear_recurrence_le_lem θ c₀ y = (θ y c₀)⁻¹ • θ y :=
  funext fun _ => div_eq_inv_mul _ _
theorem tensor_liouville_eq_lem_738 {n m : ℕ} (H : CoreArithmeticNs1920 n ℂ) (l : Option (Fin m) × Option (Fin m) → CoreArithmeticNs1920 n ℂ) (η : Fin m → ℂ) :
    core_arithmetic_eq_lem_23704 (fun a => H * l a) η = H * core_arithmetic_eq_lem_23704 l η := by simp only [core_arithmetic_eq_lem_23704, Finset.mul_sum, mul_smul_comm]

abbrev MatrixLinearNs1282 (κ : Type) (n m : ℕ) := (Option κ ⊕ (Option (Fin m) × Option (Fin m)) × Fin n × Fin n) ⊕ Fin m ⊕ Fin n × Fin n
def matrixMatrixDef_106 {κ R : Type} [CommRing R] {n m : ℕ} (z : MatrixLinearNs1282 κ n m → R) : CoreArithmeticNs1920 n R :=
  ∑ a : Option (Fin m) × Option (Fin m), ((a.1.elim 1 fun i => z (.inr (.inl i))) * a.2.elim 1 fun i => z (.inr (.inl i))) •
    of fun p q => z (.inl (.inr (a, p, q)))
def complexAnalyticDef_22 {κ : Type} {n : ℕ} (m : ℕ) (I : Ideal (MvPolynomial κ ℂ)) (π : CoreArithmeticNs1920 n ℂ) : Set (MatrixLinearNs1282 κ n m → ℂ) :=
  {z | z ∘ Sum.inl ∘ Sum.inl ∘ some ∈ zeroLocus ℂ I ∧ (1 - π) * matrixMatrixDef_106 z = 0 ∧ matrixMatrixDef_106 z * (of fun p q => z (.inr (.inr (p, q)))) = π}
theorem mvpoly_poly_iff_lem_126 {κ : Type} {n : ℕ} (m : ℕ) (I : Ideal (MvPolynomial κ ℂ)) (π : CoreArithmeticNs1920 n ℂ) :
    ∃ 𝓔 : Set (MvPolynomial (MatrixLinearNs1282 κ n m) ℂ), ∀ z, (∀ f ∈ 𝓔, eval z f = 0) ↔ z ∈ complexAnalyticDef_22 m I π := by
  refine ⟨rename (Sum.inl ∘ Sum.inl ∘ some) '' I ∪ ((range fun p : Fin n × Fin n => ((1 - π).map C * matrixMatrixDef_106 X : CoreArithmeticNs1920 n (MvPolynomial (MatrixLinearNs1282 κ n m) ℂ)) p.1 p.2) ∪
    range fun p : Fin n × Fin n => (matrixMatrixDef_106 X * (of fun p q => X (.inr (.inr (p, q)))) - π.map C : CoreArithmeticNs1920 n (MvPolynomial (MatrixLinearNs1282 κ n m) ℂ)) p.1 p.2), fun z => ?_⟩
  have e : ∀ p q, eval z (matrixMatrixDef_106 X p q) = matrixMatrixDef_106 z p q := fun p q => by
    simp only [matrixMatrixDef_106, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, of_apply, eval_X]
    exact Finset.sum_congr rfl fun ⟨a, a'⟩ _ => by cases a <;> cases a' <;> simp
  simp only [mem_union, or_imp, forall_and, forall_mem_image, forall_mem_range, Prod.forall, eval_rename, Matrix.sub_apply π,
    Matrix.mul_apply, Matrix.sub_apply (matrixMatrixDef_106 X * _), map_sub, map_sum, map_mul, e, map_apply, eval_C, of_apply, eval_X, sub_eq_zero]
  exact and_congr Iff.rfl (and_congr Matrix.ext_iff Matrix.ext_iff)

theorem poly_eq_of_mvpoly_lem_20 {σ τ : Type} (x : σ → ℂ) (y : τ → ℂ) (f : MvPolynomial σ ℂ) : eval (Sum.elim x y) (rename Sum.inl f) = eval x f :=
  eval_rename _ _ _
theorem cont_eventually_lem_4 {σ τ : Type} (x : σ → ℂ) (y : τ → ℂ) (f : MvPolynomial τ ℂ) : eval (Sum.elim x y) (rename Sum.inr f) = eval y f :=
  eval_rename _ _ _
def absDef_232 {κ ν : Type} {n : ℕ} (x : κ → ℂ) (H : CoreArithmeticNs1920 n ℂ) (l : ν → CoreArithmeticNs1920 n ℂ) : κ ⊕ ν × Fin n × Fin n → ℂ :=
  Sum.elim x fun p => (H * l p.1) p.2.1 p.2.2
theorem tensor_liouville_iff_of_mvpoly_poly_lem_2 {κ : Type} {n m : ℕ} {I : Ideal (MvPolynomial κ ℂ)} {π H : CoreArithmeticNs1920 n ℂ} {x : Option κ → ℂ} {l}
    {r : Fin m ⊕ Fin n × Fin n → ℂ} : Sum.elim (absDef_232 x H l) r ∈ complexAnalyticDef_22 m I π ↔ x ∘ some ∈ zeroLocus ℂ I ∧
      (1 - π) * (H * core_arithmetic_eq_lem_23704 l fun i => r (.inl i)) = 0 ∧ (H * core_arithmetic_eq_lem_23704 l fun i => r (.inl i)) * (of fun p q => r (.inr (p, q))) = π := by
  rw [← tensor_liouville_eq_lem_738]; rfl
theorem IsMatrixLinearLePred76 {n : ℕ} {H π p : CoreArithmeticNs1920 n ℂ} (d : H.det ≠ 0) (core_arithmetic_le_lem_5742 : π * H * p = H * p) (core_arithmetic_le_lem_5916 : p * H⁻¹ * π = H⁻¹ * π) (Q u : CoreArithmeticNs1920 n ℂ) :
    ((1 - π) * (H * Q) = 0 ∧ H * Q * u = π → (1 - p) * Q = 0 ∧ ∃ u, Q * u = p) ∧
      ((1 - p) * Q = 0 ∧ Q * u * p = p → (1 - π) * (H * Q) = 0 ∧ H * Q * (u * H⁻¹ * π) = π) := by
  have cn := fun A : CoreArithmeticNs1920 n ℂ => nonsing_inv_mul_cancel_left H A d.isUnit
  simp only [sub_mul, one_mul, sub_eq_zero]
  refine ⟨fun ⟨matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ => ⟨?_, u * (H * p), (cn _).symm.trans ?_⟩, fun ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ => ⟨?_, ?_⟩⟩
  · have e : Q = H⁻¹ * π * (H * Q) := by rw [mul_assoc, ← matrix_linear_ne_zero_lem_38, cn]
    calc Q = H⁻¹ * π * (H * Q) := e
      _ = p * (H⁻¹ * π * (H * Q)) := by rw [← mul_assoc p, ← mul_assoc p, core_arithmetic_le_lem_5916]
      _ = p * Q := by rw [← e]
  · rw [show H * (Q * (u * (H * p))) = H * Q * u * H * p by simp only [mul_assoc], matrix_linear_mem_lem_616, core_arithmetic_le_lem_5742, cn]
  · calc H * Q = H * p * Q := by rw [mul_assoc, ← witt_subspace_eq_lem_336]
      _ = π * H * p * Q := by rw [core_arithmetic_le_lem_5742]
      _ = π * (H * Q) := by rw [mul_assoc, ← witt_subspace_eq_lem_336, mul_assoc]
  · calc H * Q * (u * H⁻¹ * π) = H * Q * (u * (p * H⁻¹ * π)) := by rw [core_arithmetic_le_lem_5916, mul_assoc u]
      _ = H * (Q * u * p * H⁻¹ * π) := by simp only [mul_assoc]
      _ = π := by rw [core_arithmetic_exists_lem_182, core_arithmetic_le_lem_5916, mul_nonsing_inv_cancel_left _ _ d.isUnit]

theorem tensor_liouville_prop_of_mvpoly_poly_lem_10 {ι κ μ : Type} (ν : Type) [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] {n : ℕ} {Ω : Set (ι → ℂ)}
    {x : (ι → ℂ) → κ → ℂ} {H : (ι → ℂ) → CoreArithmeticNs1920 n ℂ} {absDef_552 : μ → (ι → ℂ) → ι → ℂ} {a : μ → κ → MvPolynomial κ ℂ}
    {B : μ → CoreArithmeticNs1920 n (MvPolynomial κ ℂ)} (op : IsOpen Ω)
    (on : ∀ z, (∀ f, (∀ v ∈ Ω, eval (x v) f = 0) → eval z f = 0) → ∃ v ∈ Ω, x v = z)
    (g : ∀ v ∈ Ω, (∀ o, AnalyticAt ℂ (fun v => x v o) v) ∧ (H v).det ≠ 0 ∧ (∀ p q, AnalyticAt ℂ (fun v => H v p q) v) ∧
      (∀ z, ∃ r : μ → ℂ, z = ∑ k, r k • absDef_552 k v) ∧ ∀ k, AnalyticAt ℂ (absDef_552 k) v ∧
        (∀ o, fderiv ℂ (fun v => x v o) v (absDef_552 k v) = eval (x v) (a k o)) ∧
        ∀ p q, fderiv ℂ (fun v => H v p q) v (absDef_552 k v) = ((B k).map (eval (x v)) * H v) p q) :
    ∃ a', ArtinGaloisNs1688 Ω (fun (l : ν → CoreArithmeticNs1920 n ℂ) v => absDef_232 (x v) (H v) l) absDef_552 a' := by
  have matrix_linear_eq_lem_6810 : ∀ l : ν → CoreArithmeticNs1920 n ℂ, ∀ v ∈ Ω, ∀ i, AnalyticAt ℂ (fun v => absDef_232 (x v) (H v) l i) v := fun l v u => by
    rintro (o | p)
    exacts [(g v u).1 o, CombinatoricsGraphNs1064.mul (g v u).2.2.1 (CombinatoricsGraphNs1064.const _) _ _]
  refine ⟨fun k => Sum.elim (fun o => rename Sum.inl (a k o)) fun p => ∑ r, rename Sum.inl (B k p.2.1 r) * X (.inr (p.1, r, p.2.2)),
    op, ⟨fun l v u => analyticAt_pi_iff.2 (matrix_linear_eq_lem_6810 l v u), fun k v u => ((g v u).2.2.2.2 k).1⟩, fun v u => (g v u).2.2.2.1,
    fun l k v u => ?_, fun z u => ?_⟩
  · obtain ⟨-, -, x1, -, core_arithmetic_le_lem_5742⟩ := g v u
    rw [fderiv_pi fun i => (matrix_linear_eq_lem_6810 l v u i).differentiableAt]
    funext i
    rcases i with o | p
    · exact ((core_arithmetic_le_lem_5742 k).2.1 o).trans (poly_eq_of_mvpoly_lem_20 _ _ _).symm
    · refine (DFunLike.congr_fun (HasFDerivAt.fun_sum (u := Finset.univ) fun r _ =>
        (x1 p.2.1 r).differentiableAt.hasFDerivAt.mul_const (l p.1 r p.2.2)).fderiv (absDef_552 k v)).trans ?_
      simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, (core_arithmetic_le_lem_5742 k).2.2, Sum.elim_inr,
        map_sum, map_mul, absDef_232, poly_eq_of_mvpoly_lem_20, eval_X, mul_comm (l p.1 _ _)]
      exact congrFun (congrFun (Matrix.mul_assoc ((B k).map (eval (x v))) (H v) (l p.1)) p.2.1) p.2.2
  · obtain ⟨v, core_arithmetic_le_lem_1694, h_val_hyp_172⟩ := on (z ∘ Sum.inl) fun f y => (eval_rename Sum.inl z f).symm.trans (u (rename Sum.inl f)
      fun l v m => (poly_eq_of_mvpoly_lem_20 _ _ _).trans (y v m))
    refine ⟨fun a => (H v)⁻¹ * of fun p q => z (.inr (a, p, q)), v, core_arithmetic_le_lem_1694, funext ?_⟩
    rintro (o | p)
    exacts [congrFun h_val_hyp_172 o, congrFun (congrFun (mul_nonsing_inv_cancel_left _ _ (g v core_arithmetic_le_lem_1694).2.1.isUnit) _) _]

set_option maxHeartbeats 800000 in
theorem polynomial_rings_eq_lem_2166 (linear_recurrence_eq_lem_486 : MatrixLinearNs2372.F.CoreArithmeticNs124) (linear_recurrence_eq_lem_500 : MatrixLinearNs2372.F.CoreArithmeticNs234) (tensorKronecker : MatrixLinearNs2372.F.ArtinGaloisStruct496) (n1 : MatrixLinearNs2372.F.WittSubspaceWeightNs10) (t1 : MatrixLinearNs2372.MvpolyPolyStruct106) : IsPolynomialRingsEqPred1378 := by
  intro mvpoly_poly_ideal_eq_lem_148 norm_exists_lem_134 artinGaloisDef_1108 sec artin_galois_iff_lem_284 matrix_linear_eq_lem_818 rel matrix_linear_eq_lem_10468 as alg lv complex_analytic_eq_lem_634 D M κ _ θ 𝒯 m0 abelian_heights_eq_lem_2914 bs V hV
  classical
  obtain ⟨c, -⟩ := norm_exists_lem_134 D
  obtain ⟨hN, tensorKronecker⟩ := tensorKronecker _ _ _ _ _ bs.model
  obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670, core_arithmetic_le_lem_3792, core_arithmetic_le_lem_5312⟩ := n1 _ _ _ hN
  obtain ⟨s0, polynomial_rings_iff_lem_290⟩ := matrix_linear_eq_lem_10468 D M κ θ 𝒯 m0 abelian_heights_eq_lem_2914 bs
  replace alg := alg D M κ θ 𝒯 m0 abelian_heights_eq_lem_2914 bs
  choose 𝓡 mU r1 r2 using rel D M κ θ 𝒯 m0 abelian_heights_eq_lem_2914 bs
  have matrixLinearDef_1608 : ∀ {Z}, MatrixLinearNs2372.F.Closed2 D.X (polynomial_rings_iff_lem_218 θ) Z → Z ⊆ D.X := fun ⟨_, _, e⟩ _ u => (e.subset u).1
  have schemesCurvesDef_654 : ∀ {k} {P : MvPolynomial κ ℂ}, P.IsHomogeneous k → MatrixLinearNs2372.F.Closed2 D.X (polynomial_rings_iff_lem_218 θ) {y ∈ D.X | eval (θ y) P = 0} :=
    fun {k P} h => ⟨{fun y => eval (θ y) P}, singleton_subset_iff.2 ⟨k, P, h, fun _ => trivial, rfl⟩, by simp⟩
  have polynomial_rings_prop_lem_664 : ∀ {W S}, IsLeast {S | CoreArithmeticNs3754 D M S ∧ W ⊆ S} S → MatrixLinearNs2372.F.defect D.X (polynomial_rings_iff_lem_218 θ) (CoreArithmeticNs3754 D M) W =
      (MatrixLinearNs2372.F.dim D.X (polynomial_rings_iff_lem_218 θ) S : ℤ) - MatrixLinearNs2372.F.dim D.X (polynomial_rings_iff_lem_218 θ) W := fun {W S} h => congrArg (fun k : ℕ => (k : ℤ) - MatrixLinearNs2372.F.dim D.X (polynomial_rings_iff_lem_218 θ) W)
    (IsLeast.csInf_eq ⟨⟨S, h.1.1, h.1.2, rfl⟩, by rintro _ ⟨T, u, v, rfl⟩; exact core_arithmetic_le_lem_3792 _ _ (h.2 ⟨u, v⟩)⟩)
  have dl : ∀ {W S}, CoreArithmeticNs3754 D M S → W ⊆ S → MatrixLinearNs2372.F.defect D.X (polynomial_rings_iff_lem_218 θ) (CoreArithmeticNs3754 D M) W ≤
      (MatrixLinearNs2372.F.dim D.X (polynomial_rings_iff_lem_218 θ) S : ℤ) - MatrixLinearNs2372.F.dim D.X (polynomial_rings_iff_lem_218 θ) W := fun {W S} u v =>
    sub_le_sub_right (Int.ofNat_le.2 (Nat.sInf_le (by exact ⟨S, u, v, rfl⟩))) _
  have h_step_hyp_7860 : ∀ {W S}, MatrixLinearNs2372.F.Subvariety D.X (polynomial_rings_iff_lem_218 θ) W → MatrixLinearNs2372.F.Subvariety D.X (polynomial_rings_iff_lem_218 θ) S → W ⊆ S →
      MatrixLinearNs2372.F.dim D.X (polynomial_rings_iff_lem_218 θ) S ≤ MatrixLinearNs2372.F.dim D.X (polynomial_rings_iff_lem_218 θ) W → W = S := fun {W S} u v x y =>
    by_contra fun n => ((core_arithmetic_le_lem_5312 W u).2 S v (x.ssubset_of_ne n)).not_ge y
  have : Countable (MatrixLinearNs1520 D.n) := Function.Surjective.countable (f := fun s : Finset (IsPolynomialRingsEqPred490 D.n ℚ) => Submodule.span ℚ (s : Set (IsPolynomialRingsEqPred490 D.n ℚ)))
    fun U => IsNoetherian.noetherian U
  obtain ⟨en, abs_exists_lem_488⟩ := exists_surjective_nat (MatrixLinearNs1520 D.n)
  by_contra con
  choose W hW using fun n => not_forall.1 fun u => con ⟨en '' Iic n, (finite_Iic n).image en, u⟩
  have op := fun n => (Classical.not_imp.1 (hW n)).1
  choose S hS using fun n => s0.2 _ (op n).1
  suffices ∃ U, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∃ y, D.ArtinGaloisNs1668 U y ∧ S n = abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) (D.submoduleAbsDef U y) by
    obtain ⟨U, h⟩ := this
    obtain ⟨k, rfl⟩ := abs_exists_lem_488 U
    obtain ⟨n, ⟨y, u, v⟩, x⟩ := (h.and ((eventually_ge_atTop k).filter_mono Nat.hyperfilter_le_atTop)).exists
    exact hW n fun _ => ⟨_, ⟨k, x, rfl⟩, y, u, v ▸ hS n⟩
  generalize hyperfilter ℕ = 𝒰
  clear hW con
  obtain ⟨w, hw⟩ := artin_galois_eventually_lem_114 𝒰 (fun n => MatrixLinearNs2372.F.dim D.X (polynomial_rings_iff_lem_218 θ) (W n)) (finite_Iic _) fun n => core_arithmetic_le_lem_3792 _ _ (op n).2.1
  obtain ⟨m, hm⟩ := artin_galois_eventually_lem_114 𝒰 (fun n => MatrixLinearNs2372.F.dim D.X (polynomial_rings_iff_lem_218 θ) (S n)) (finite_Iic _) fun n => core_arithmetic_le_lem_3792 _ _ (matrixLinearDef_1608 (s0.1 _ (hS n).1.1).1)
  rcases w with _ | w
  · refine ⟨⊥, hw.mono fun n u => ?_⟩
    obtain ⟨y, hy⟩ := (op n).1.2.1
    have o := submodule_eq_zero_lem_40 (matrixLinearDef_1608 (op n).1.1 hy)
    have e := h_step_hyp_7860 (alg ⊥ y o).1 (op n).1 (by
      rintro _ ⟨γ, g1, x, x1, rfl⟩
      obtain rfl : x = y := sub_eq_zero.1 (submodule_mem_lem_98 LinearMap.id ⊥ (fun a v => by
        rw [(Submodule.mem_bot ℚ).1 v]; exact funext fun _ => Rat.cast_zero) x1.2)
      have IsMatrixLinearLePred76 := mvpoly_poly_val_exists_lem_10 (((lv D M).1 γ).1 g1).1 x1.1
      obtain ⟨r, -, e⟩ := (bs.sep x x1.1 _ IsMatrixLinearLePred76).2 ⟨γ, g1, rfl⟩
      obtain ⟨T, t1, t2⟩ := (op n).1.1
      refine t2.superset ⟨IsMatrixLinearLePred76, fun f v => ?_⟩
      have z := (t2.subset hy).2 f v
      obtain ⟨k, P, p1, -, rfl⟩ := t1 v
      exact (congrArg (eval · P) e).trans ((hom p1 _ _).trans (mul_eq_zero_of_right _ z))) (u.le.trans (Nat.zero_le _))
    exact ⟨y, o, ((hS n).2 ⟨⟨⊥, y, o, rfl⟩, e.superset⟩).antisymm (e.subset.trans (hS n).1.2)⟩
  obtain ⟨Z₁, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := hN.wf {Z | MatrixLinearNs2372.F.Closed2 D.X (polynomial_rings_iff_lem_218 θ) Z ∧ ∀ᶠ n in (𝒰 : Filter ℕ), W n ⊆ Z}
    ⟨V, hV.1, .of_forall fun n => (op n).2.1⟩ fun _ u => u.1
  obtain ⟨y₁, hy₁⟩ : Z₁.Nonempty := matrix_linear_mem_lem_1776.2.exists.elim fun n u => (op n).1.2.1.mono u
  obtain ⟨c₀, k, h, H, absDef_552, a, B, g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278, artin_galois_eq_lem_1364⟩ := artinGaloisDef_1108 D M κ θ 𝒯 m0 abelian_heights_eq_lem_2914 bs c y₁ (matrixLinearDef_1608 matrix_linear_mem_lem_1776.1 hy₁)
  have hh : ∀ᶠ n in (𝒰 : Filter ℕ), ¬ W n ⊆ {y ∈ D.X | eval (θ y) h = 0} := Ultrafilter.eventually_not.2 fun u =>
    g2 (matrix_linear_ne_zero_lem_38 ⟨core_arithmetic_le_lem_4728 _ _ matrix_linear_mem_lem_1776.1 (schemesCurvesDef_654 g1), (matrix_linear_mem_lem_1776.2.and u).mono fun _ v => subset_inter v.1 v.2⟩ inter_subset_left hy₁).2.2
  have h0 : ∀ y ∈ D.X, eval (θ y) h ≠ 0 → θ y c₀ ≠ 0 := fun y u v => by
    have := artin_galois_eq_lem_1364 _ (c.bij.2 y u).1
    rw [(c.bij.2 y u).2.1] at this
    exact (this v).1
  have val_lt_lem_294 : ∀ {Z}, MatrixLinearNs2372.F.Closed2 D.X (polynomial_rings_iff_lem_218 θ) Z → ∀ v ∈ c.Ω, c.pt v ∉ Z → ∀ᶠ v' in 𝓝 v, v' ∈ c.Ω ∧ c.pt v' ∉ Z :=
    fun ⟨T, t1, t2⟩ v u x => by
      obtain ⟨f, f1, f2⟩ : ∃ f ∈ T, f (c.pt v) ≠ 0 := by_contra fun n => x (t2.superset ⟨(c.bij.1 v u).1, fun f y =>
        by_contra fun z => n ⟨f, y, z⟩⟩)
      obtain ⟨k, P, -, -, rfl⟩ := t1 f1
      exact Eventually.and (c.op.1.mem_nhds u) (((mvpoly_poly_analytic_eq_lem (γ := fun v => θ (c.pt v)) (fun i => coreArithmeticDef_2204 i v u) P).continuousAt.eventually_ne
        f2).mono fun v' y z => y ((t2.subset z).2 _ f1))
  let φ := fun (l : Option (Fin m) × Option (Fin m) → CoreArithmeticNs1920 D.n ℂ) (v : Fin c.N → ℂ) => absDef_232 (schemesCurvesDef_798 θ c₀ h (c.pt v)) (H v) l
  obtain ⟨a', F⟩ : ∃ a', ArtinGaloisNs1688 {v ∈ c.Ω | eval (θ (c.pt v)) h ≠ 0} φ absDef_552 a' := tensor_liouville_prop_of_mvpoly_poly_lem_10 _ (a := a) (B := B)
    (isOpen_iff_mem_nhds.2 fun v u => (val_lt_lem_294 (schemesCurvesDef_654 g1) v u.1 fun x => u.2 x.2).mono fun v' x =>
      ⟨x.1, fun y => x.2 ⟨(c.bij.1 _ x.1).1, y⟩⟩) (fun z u => by
      obtain ⟨y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := artin_galois_eq_lem_10278 z fun f x => u f fun v m => x _ (c.bij.1 v m.1).1 m.2
      rw [← (c.bij.2 y core_arithmetic_le_lem_1694).2.1] at y2 h_val_hyp_172
      exact ⟨_, ⟨(c.bij.2 y core_arithmetic_le_lem_1694).1, y2⟩, h_val_hyp_172⟩) fun v u => by
    obtain ⟨x0, x1, core_arithmetic_le_lem_5742, -, -, core_arithmetic_le_lem_5916⟩ := artin_galois_eq_lem_1364 v u.1 u.2
    have r := fun i => (coreArithmeticDef_2204 i v u.1).div (coreArithmeticDef_2204 c₀ v u.1) x0
    refine ⟨?_, x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916⟩
    rintro (_ | i)
    · exact (mvpoly_poly_analytic_eq_lem (γ := fun v => linear_recurrence_le_lem θ c₀ (c.pt v)) r h).inv (show eval _ h ≠ 0 by
        rw [matrix_linear_eq_lem_7162, hom g1]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero x0)) u.2)
    · exact r i
  replace F := F.ext (ρ := Fin m ⊕ Fin D.n × Fin D.n)
  have matrix_linear_eq_zero_lem_172 : ∃ y ∈ V, θ y c₀ ≠ 0 := hh.exists.elim fun n u => (not_subset.1 u).elim fun y v =>
    ⟨y, (op n).2.1 v.1, h0 y (matrixLinearDef_1608 (op n).1.1 v.1) fun x => v.2 ⟨matrixLinearDef_1608 (op n).1.1 v.1, x⟩⟩
  replace linear_recurrence_eq_lem_500 := (linear_recurrence_eq_lem_500 _ _ _ _ _ bs.model).2 c₀
  have matrix_linear_iff_lem_784 : ∀ y ∈ D.X, θ y c₀ ≠ 0 → linear_recurrence_le_lem θ c₀ y ∈ zeroLocus ℂ (mvpolyPolyIdealDef_66 θ c₀ V) → y ∈ V := fun y u v x =>
    (linear_recurrence_eq_lem_500.1 V hV matrix_linear_eq_zero_lem_172).2.1.subset ⟨u, fun Q q k e => (mul_eq_zero.1 ((hom e _ _).symm.trans ((congrArg (eval · Q)
      (matrix_linear_eq_lem_7162 θ c₀ y).symm).trans (x Q q)))).resolve_left (pow_ne_zero _ (inv_ne_zero v))⟩
  have zc : ∀ l (v : Fin c.N ⊕ Fin m ⊕ Fin D.n × Fin D.n → ℂ), v ∘ Sum.inl ∈ c.Ω → eval (θ (c.pt (v ∘ Sum.inl))) h ≠ 0 →
      Sum.elim (φ l (v ∘ Sum.inl)) (v ∘ Sum.inr) ∈ complexAnalyticDef_22 m (mvpolyPolyIdealDef_66 θ c₀ V) (D.mvpoly_poly_coeff_ne_zero_lem D.y₀) →
      c.pt (v ∘ Sum.inl) ∈ V ∧ CoreArithmeticNs1836 D (c.pt (v ∘ Sum.inl)) (core_arithmetic_eq_lem_23704 l fun i => v (.inr (.inl i))) := fun l v u x z => by
    obtain ⟨x0, x1, -, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916, -⟩ := artin_galois_eq_lem_1364 _ u x
    exact (tensor_liouville_iff_of_mvpoly_poly_lem_2.1 z).imp (matrix_linear_iff_lem_784 _ (c.bij.1 _ u).1 x0) (IsMatrixLinearLePred76 x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916 _ _).1
  have G : ∀ n, MatrixLinearNs2372.F.dim D.X (polynomial_rings_iff_lem_218 θ) (W n) = w + 1 ∧ MatrixLinearNs2372.F.dim D.X (polynomial_rings_iff_lem_218 θ) (S n) = m ∧
      ¬ W n ⊆ {y ∈ D.X | eval (θ y) h = 0} → ∃ (l : Option (Fin m) × Option (Fin m) → CoreArithmeticNs1920 D.n ℂ) (j : Fin (w + 1) → κ)
      (s : (Fin (w + 1) → ℂ) → Fin c.N ⊕ Fin m ⊕ Fin D.n × Fin D.n → ℂ) (W' : Set (IsPolynomialRingsEqPred490 D.n ℝ)), MatrixLinearNs2372.F.Closed2 D.X (polynomial_rings_iff_lem_218 θ) W' ∧
      {y ∈ D.X | eval (θ y) h = 0} ⊆ W' ∧ (∀ y ∈ V, y ∉ W' → ∀ z, CoreArithmeticNs1836 D y (core_arithmetic_eq_lem_23704 l z) → y ∈ W n) ∧ AnalyticAt ℂ s 0 ∧
      ∀ᶠ τ in 𝓝 0, (s τ ∘ Sum.inl ∈ c.Ω ∧ c.pt (s τ ∘ Sum.inl) ∉ W') ∧
        Sum.elim (φ l (s τ ∘ Sum.inl)) (s τ ∘ Sum.inr) ∈ complexAnalyticDef_22 m (mvpolyPolyIdealDef_66 θ c₀ V) (D.mvpoly_poly_coeff_ne_zero_lem D.y₀) ∧
        ∀ i, linear_recurrence_le_lem θ c₀ (c.pt (s τ ∘ Sum.inl)) (j i) = linear_recurrence_le_lem θ c₀ (c.pt (s 0 ∘ Sum.inl)) (j i) + τ i := fun n ⟨e1, e2, matrix_linear_eq_lem_9940⟩ => by
    obtain ⟨⟨U, y, o, coreArithmeticDef_1410⟩, sub⟩ := (hS n).1
    obtain ⟨f1, f2⟩ := core_arithmetic_le_lem_2850 _ (core_arithmetic_le_lem_4728 _ _ hV.1 (s0.1 _ (hS n).1.1).1)
    obtain ⟨linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836⟩ := core_arithmetic_le_lem_3670 _ ((f1.diff (t := {W n})).insert {y ∈ D.X | eval (θ y) h = 0}) (by
      rintro _ (rfl | u); exacts [schemesCurvesDef_654 g1, u.1.1.1.1])
    have artin_galois_le_lem_2234 := subset_sUnion_of_mem (mem_insert {y ∈ D.X | eval (θ y) h = 0}
      ({Y | Maximal (fun Y => MatrixLinearNs2372.F.Subvariety D.X (polynomial_rings_iff_lem_218 θ) Y ∧ Y ⊆ V ∩ S n) Y} \ {W n}))
    have sc := sec D M κ θ 𝒯 m0 abelian_heights_eq_lem_2914 bs c (W n) _ c₀ U y (op n).1 linear_recurrence_eq_lem_228 (fun u => by
      obtain ⟨Y, rfl | ⟨core_arithmetic_le_lem_1694, y2⟩, v⟩ := linear_recurrence_eq_lem_836 _ (op n).1 u
      · exact matrix_linear_eq_lem_9940 v
      have x := v.ssubset_of_ne (Ne.symm y2)
      have x1 := ((op n).2.2 Y core_arithmetic_le_lem_1694.1.1 x (core_arithmetic_le_lem_1694.1.2.trans inter_subset_left)).trans_le (dl (hS n).1.1 (core_arithmetic_le_lem_1694.1.2.trans inter_subset_right))
      have core_arithmetic_le_lem_5742 := (core_arithmetic_le_lem_5312 _ (op n).1).2 Y core_arithmetic_le_lem_1694.1.1 x
      rw [polynomial_rings_prop_lem_664 (hS n)] at x1
      omega) (fun x u v => h0 x u fun z => v (artin_galois_le_lem_2234 ⟨u, z⟩)) o (coreArithmeticDef_1410 ▸ sub)
    rw [e1] at sc
    obtain ⟨γ, h_mem_hyp_2934, j, s, a1, a2, a3, polynomial_rings_le_lem_1128⟩ := sc
    obtain ⟨o', matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308, -⟩ := complex_analytic_eq_lem_634 D D _ U y ((lv D M).2 γ (((lv D M).1 γ).1 h_mem_hyp_2934).1) o
    have ch := artin_galois_iff_lem_284 D c _ _ o'
    rw [matrix_linear_eq_lem_8308, ← (alg U y o).2, ← coreArithmeticDef_1410, e2, ← matrix_linear_eq_lem_662, matrix_linear_eq_lem_8040] at ch
    obtain ⟨l, η, R, c1, c2⟩ := ch
    have polynomial_rings_le_lem_1056 := a1.continuousAt.eventually (val_lt_lem_294 linear_recurrence_eq_lem_228 _ a2 a3)
    have nz := fun v (u : v ∈ c.Ω) => mt fun z : eval (θ (c.pt v)) h = 0 => @artin_galois_le_lem_2234 (c.pt v) ⟨(c.bij.1 v u).1, z⟩
    refine ⟨l, j, fun τ => Sum.elim (s τ) (Sum.elim (η (s τ)) fun p => (R (s τ) * (H (s τ))⁻¹ * D.mvpoly_poly_coeff_ne_zero_lem D.y₀) p.1 p.2), _, linear_recurrence_eq_lem_228, artin_galois_le_lem_2234,
      fun x u v z q => ?_, analyticAt_pi_iff.2 ?_, (polynomial_rings_le_lem_1056.and polynomial_rings_le_lem_1128).mono fun τ u => ⟨u.1, ?_, u.2.2⟩⟩
    · obtain ⟨x', witt_subspace_eq_lem_336, rfl⟩ := c1 x (matrixLinearDef_1608 hV.1 u) z q
      obtain ⟨Y, core_arithmetic_le_lem_1694, y2⟩ := f2.subset ⟨u, coreArithmeticDef_1410.superset ⟨γ, h_mem_hyp_2934, x', witt_subspace_eq_lem_336, rfl⟩⟩
      exact by_contra fun nn => v ⟨Y, Or.inr ⟨core_arithmetic_le_lem_1694, fun e => nn (e.subset y2)⟩, y2⟩
    · have x := artin_galois_eq_lem_1364 _ a2 (nz _ a2 a3)
      rintro (i | i | p)
      exacts [analyticAt_pi_iff.1 a1 i, analyticAt_pi_iff.1 ((c2 _ a2).1.comp a1) i,
        (((CombinatoricsGraphNs1064.mul (c2 _ a2).2.1 (CombinatoricsGraphNs1064.core_arithmetic_eq_lem_90 x.2.2.1 x.2.1)).mul (CombinatoricsGraphNs1064.const _)) p.1 p.2).comp a1]
    obtain ⟨x0, x1, -, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916, -⟩ := artin_galois_eq_lem_1364 _ u.1.1 (nz _ u.1.1 u.1.2)
    exact tensor_liouville_iff_of_mvpoly_poly_lem_2.2 ⟨fun f v => v _ ⟨_, ⟨(op n).2.1 u.2.1.1, x0⟩, rfl⟩, (IsMatrixLinearLePred76 x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916 _ _).2 ((c2 _ u.1.1).2.2 u.2.1.2)⟩
  have : Nonempty κ := ⟨c₀⟩
  choose! l j s W' CoreArithmeticNs3954 G2 ArtinGaloisNs2546 ArtinGaloisNs678 CoreArithmeticNs2394 using G
  obtain ⟨j₀, hj⟩ := artin_galois_eventually_lem_114 𝒰 j finite_univ fun _ => trivial
  obtain ⟨A, hA⟩ := core_arithmetic_exists_lem_676 (mvpolyPolyIdealDef_66 θ c₀ V : Set (MvPolynomial κ ℂ))
  have P := hw.and (hm.and hh)
  obtain ⟨l₀, β, t₀, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, b, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402⟩ := artin_galois_exists_of_mvpoly_poly_lem_22 mvpoly_poly_ideal_eq_lem_148 F (Sum.inl ∘ Sum.inl ∘ some) j₀ 𝒰 l s (mvpoly_poly_iff_lem_126 m (mvpolyPolyIdealDef_66 θ c₀ V) (D.mvpoly_poly_coeff_ne_zero_lem D.y₀))
    ((countable_iUnion fun U => (𝓡 U).countable_toSet).union (A.countable_toSet.image (rename Sum.inr)))
    ((P.and hj).mono fun n u => ⟨ArtinGaloisNs678 n u.1, ⟨(CoreArithmeticNs2394 n u.1).self_of_nhds.1.1, fun z => (CoreArithmeticNs2394 n u.1).self_of_nhds.1.2
      (G2 n u.1 ⟨(c.bij.1 _ (CoreArithmeticNs2394 n u.1).self_of_nhds.1.1).1, z⟩)⟩, (CoreArithmeticNs2394 n u.1).mono fun τ v => ⟨v.2.1, u.2 ▸ v.2.2⟩⟩)
  have hβ : MatrixLinearNs2372.ComplexAnalyticNs154 β := differentiableOn_pi.1 mvpoly_poly_eq_lem_1986.differentiableOn
  have abs_ne_zero_of_mvpoly_poly_lem_22 : D.ArtinGaloisNs2220 fun t => c.pt (β t ∘ Sum.inl) := ⟨fun i => (DifferentiableOn.fun_sum (u := Finset.univ) fun r _ =>
    (hβ (.inl r)).const_mul (c.B i r)).congr fun t u =>
      (congrFun (c.bij.2 _ (c.bij.1 _ (polynomial_rings_eq_lem_3516 t u).1.1).1).2.2 i).symm.trans (by rw [(c.bij.1 _ (polynomial_rings_eq_lem_3516 t u).1.1).2]; rfl),
    fun t u => (c.bij.1 _ (polynomial_rings_eq_lem_3516 t u).1.1).1, t₀, matrix_linear_eq_lem_4104, fun e => polynomial_rings_eq_lem_4406 (congrArg (linear_recurrence_le_lem θ c₀) e)⟩
  have core_arithmetic_exists_lem_50 := fun t u => (artin_galois_eq_lem_1364 _ (polynomial_rings_eq_lem_3516 t u).1.1 (polynomial_rings_eq_lem_3516 t u).1.2).1
  obtain ⟨U, o, u1, core_arithmetic_eq_lem_20322⟩ := as D M κ θ 𝒯 m0 abelian_heights_eq_lem_2914 bs _ c₀ abs_ne_zero_of_mvpoly_poly_lem_22 core_arithmetic_exists_lem_50
  have polynomialRingsDef_1072 : ∀ p : Fin D.n × Fin D.n, ∃ f : MvPolynomial (Fin m) ℂ, ∀ z, eval z f = core_arithmetic_eq_lem_23704 l₀ z p.1 p.2 := fun p =>
    ⟨∑ a : Option (Fin m) × Option (Fin m), a.1.elim 1 X * a.2.elim 1 X * C (l₀ a p.1 p.2), fun z => by
      simp only [core_arithmetic_eq_lem_23704, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, eval_C]
      exact Finset.sum_congr rfl fun ⟨a, a'⟩ _ => by cases a <;> cases a' <;> simp⟩
  have hq : MatrixLinearNs2372.ComplexAnalyticNs154 (MatrixLinearNs2372.artinGaloisDef_934 fun t => core_arithmetic_eq_lem_23704 l₀ fun i => β t (.inr (.inl i))) := fun p => (polynomialRingsDef_1072 p).elim fun f e =>
    DifferentiableOn.congr (fun t u => (mvpoly_poly_analytic_eq_lem (γ := fun t i => β t (.inr (.inl i)))
      (fun i => analyticAt_pi_iff.1 (mvpoly_poly_eq_lem_1986 t u) _) f).differentiableAt.differentiableWithinAt) fun t _ => (e _).symm
  have core_arithmetic_le_lem_226 := core_arithmetic_eq_lem_20322 _ b (matrix_linear_eq_lem_818 D _ _ _ abs_ne_zero_of_mvpoly_poly_lem_22 hq (fun t u => (zc l₀ _ (polynomial_rings_eq_lem_3516 t u).1.1 (polynomial_rings_eq_lem_3516 t u).1.2 (polynomial_rings_eq_lem_3516 t u).2).2)
    ((t1 _ _ _ (fun t i => β t (.inr (.inl i))) _ (fun i => hβ _) hq (card_ncard_iff_lem _)).2 fun p => (polynomialRingsDef_1072 p).elim fun f e =>
      ⟨Polynomial.X - Polynomial.C f, ⟨0, Metric.mem_ball_self one_pos, ((Polynomial.monic_X_sub_C f).map _).ne_zero⟩,
        fun t _ => by simp [e, MatrixLinearNs2372.artinGaloisDef_934]⟩)) polynomial_rings_exists_lem_690
  rw [Fintype.card_fin, r1 U _ o] at core_arithmetic_le_lem_226
  have z0 := Metric.mem_ball_self (x := (0 : ℂ)) one_pos
  have matrix_linear_le_lem_238 : ∀ p ∈ D.X, ∀ q ∈ D.X, θ p c₀ ≠ 0 → θ q c₀ ≠ 0 → ((∀ f ∈ 𝓡 U, eval (Sum.elim (linear_recurrence_le_lem θ c₀ p) (linear_recurrence_le_lem θ c₀ q)) f = 0) ↔
      ∃ y, D.ArtinGaloisNs1668 U y ∧ p ∈ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) {y} ∧ q ∈ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) (D.submoduleAbsDef U y)) :=
    fun p u q v x y => by rw [matrix_linear_eq_lem_7162, matrix_linear_eq_lem_7162]; exact r2 U p u q v _ _ (inv_ne_zero x) (inv_ne_zero y)
  refine ⟨U, (P.and core_arithmetic_le_lem_4402).mono fun n u => ?_⟩
  obtain ⟨τ, ⟨Y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩, v⟩ := (u.2.and_eventually (CoreArithmeticNs2394 n u.1)).exists
  have mvpolyPolyIdealDef_20 := (c.bij.1 _ v.1.1).1
  have h_mem_hyp_2468 : ∀ q ∈ Y, q ∈ zeroLocus ℂ (mvpolyPolyIdealDef_66 θ c₀ V) := fun q x => (hA q).1 fun f y => (cont_eventually_lem_4 _ q f).symm.trans
    ((y2 q x).1 _ (Or.inr ⟨f, y, rfl⟩) ((cont_eventually_lem_4 _ _ f).trans ((hA _).2 (polynomial_rings_eq_lem_3516 t₀ matrix_linear_eq_lem_4104).2.1 f y)))
  have CoreArithmeticNs2152 : ∃ y ∈ W n, θ y c₀ ≠ 0 := (not_subset.1 u.1.2.2).imp fun y v =>
    ⟨v.1, h0 y (matrixLinearDef_1608 (op n).1.1 v.1) fun x => v.2 ⟨matrixLinearDef_1608 (op n).1.1 v.1, x⟩⟩
  have h_ideal_le_hyp_10 : vanishingIdeal ℂ Y ≤ mvpolyPolyIdealDef_66 θ c₀ (W n) := by_contra fun nn => by
    obtain ⟨g, matrixLinearDef_936, artinGaloisDef_1108⟩ := mvpoly_poly_ne_zero_lem_156 linear_recurrence_eq_lem_486 (linear_recurrence_eq_lem_500.1 _ (op n).1 CoreArithmeticNs2152).1 (left_lt_sup.2 nn) ((tensorKronecker _ c₀ (op n).1 CoreArithmeticNs2152).symm.trans u.1.1).le j₀
    refine matrixLinearDef_936 (h_val_hyp_172 _ ((continuous_pi fun i => continuous_apply (Sum.inl i)).continuousAt.eventually
      (val_lt_lem_294 (CoreArithmeticNs3954 n u.1) _ v.1.1 v.1.2)) g fun x matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 core_arithmetic_le_lem_1400 => (eval_rename j₀ (linear_recurrence_le_lem θ c₀ (c.pt (x ∘ Sum.inl))) g).symm.trans ?_)
    have nz : eval (θ (c.pt (x ∘ Sum.inl))) h ≠ 0 := fun z => matrix_linear_le_lem_2040.2 (G2 n u.1 ⟨(c.bij.1 _ matrix_linear_le_lem_2040.1).1, z⟩)
    have z := zc _ x matrix_linear_le_lem_2040.1 nz polynomial_rings_le_lem_1078
    exact (show mvpolyPolyIdealDef_66 θ c₀ (W n) ⊔ vanishingIdeal ℂ Y ≤ RingHom.ker (eval (linear_recurrence_le_lem θ c₀ (c.pt (x ∘ Sum.inl)))) from sup_le
      (fun f y => y _ ⟨_, ⟨ArtinGaloisNs2546 n u.1 _ z.1 matrix_linear_le_lem_2040.2 _ z.2, (artin_galois_eq_lem_1364 _ matrix_linear_le_lem_2040.1 nz).1⟩, rfl⟩) fun f y => y _ core_arithmetic_le_lem_1400) artinGaloisDef_1108
  generalize hp : c.pt (s n τ ∘ Sum.inl) = p at mvpolyPolyIdealDef_20
  let 𝒞 := ⋃ y ∈ {y | D.ArtinGaloisNs1668 U y ∧ p ∈ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) {y}},
    {Y | Maximal (fun Y => MatrixLinearNs2372.F.Subvariety D.X (polynomial_rings_iff_lem_218 θ) Y ∧ Y ⊆ V ∩ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) (D.submoduleAbsDef U y)) Y}
  have : Countable (CoreArithmeticNs1920 D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  have : Countable (matrixLinearDef_768 D.n) := Units.val_injective.countable
  have mvpoly_poly_coeff_le_lem_92 : 𝒞.Countable := Countable.biUnion ((countable_range fun γ : matrixLinearDef_768 D.n => arithmeticAction γ p).mono fun y ⟨_, γ, _, _, e, e'⟩ =>
    mem_range.2 ⟨γ⁻¹, by rw [e', e]; exact (core_arithmetic_eq_lem_24950 _ _ _).symm.trans (by rw [inv_mul_cancel, core_arithmetic_eq_lem_248])⟩)
    fun y x => (core_arithmetic_le_lem_2850 _ (core_arithmetic_le_lem_4728 _ _ hV.1 (alg U y x.1).1.1)).1.countable
  have IsNormLePred22 : ∀ E, MatrixLinearNs2372.F.Subvariety D.X (polynomial_rings_iff_lem_218 θ) E → (∃ y ∈ E, θ y c₀ ≠ 0) → ∀ 𝒟 ⊆ 𝒞, (∀ y ∈ E, θ y c₀ ≠ 0 → y ∈ ⋃₀ 𝒟) →
      ∃ C ∈ 𝒟, E ⊆ C := fun E e1 ⟨y, e2, matrix_linear_eq_lem_9940⟩ 𝒟 matrix_linear_eq_lem_662 matrix_linear_eq_lem_8308 => by
    obtain ⟨C, rfl | x, x'⟩ := polynomial_rings_iff_lem_290 E _ e1 ((mvpoly_poly_coeff_le_lem_92.mono matrix_linear_eq_lem_662).insert {y ∈ D.X | eval (θ y) (X c₀) = 0}) (by
      rintro _ (rfl | x)
      exacts [schemesCurvesDef_654 (isHomogeneous_X ℂ c₀), (mem_iUnion₂.1 (matrix_linear_eq_lem_662 x)).elim fun _ z => z.2.1.1.1]) fun y x => by
        rw [sUnion_insert]
        exact or_iff_not_imp_left.2 fun z => matrix_linear_eq_lem_8308 y x fun z' => z ⟨matrixLinearDef_1608 e1.1 x, (eval_X _).trans z'⟩
    exacts [absurd ((eval_X _).symm.trans (x' e2).2) matrix_linear_eq_lem_9940, ⟨C, x, x'⟩]
  obtain ⟨C, ⟨c1, c2⟩, matrix_linear_eq_lem_12938⟩ := IsNormLePred22 _ (op n).1 CoreArithmeticNs2152 {C ∈ 𝒞 | b + w ≤ MatrixLinearNs2372.F.dim D.X (polynomial_rings_iff_lem_218 θ) C} (sep_subset _ _) fun x x1 core_arithmetic_le_lem_5742 => by
    have coreArithmeticDef_942 := matrixLinearDef_1608 (op n).1.1 x1
    obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208⟩ := (y2 (linear_recurrence_le_lem θ c₀ x) (core_arithmetic_le_lem_1694.subset fun f y => h_ideal_le_hyp_10 y _ ⟨x, ⟨x1, core_arithmetic_le_lem_5742⟩, rfl⟩)).2
    obtain ⟨e1, e2⟩ := (linear_recurrence_eq_lem_500.2 Q ((show mvpolyPolyIdealDef_66 θ c₀ D.X ≤ mvpolyPolyIdealDef_66 θ c₀ V from vanishingIdeal_anti_mono (image_mono fun _ z =>
      ⟨matrixLinearDef_1608 hV.1 z.1, z.2⟩)).trans (le_trans (b := vanishingIdeal ℂ (zeroLocus ℂ Q)) (fun f y z z' => h_mem_hyp_2468 z (core_arithmetic_exists_lem_1208 z') f y) (IsPrime.vanishingIdeal_zeroLocus (K := ℂ) Q).le))).2 witt_subspace_eq_lem_336
      ((bs.model.polynomial_rings_prop_of_mvpoly_poly_lem_412 x coreArithmeticDef_942).imp fun T t => ⟨t.1, fun y => t.2 (by
        simpa [linear_recurrence_le_lem, Finset.prod_eq_zero_iff, core_arithmetic_le_lem_5742] using matrix_linear_ne_zero_lem_334 _ y)⟩)
    have h_step_hyp_17430 : x ∈ IsAbsMvpolyPolyEqZeroPred D.X θ Q := ⟨coreArithmeticDef_942, fun f y k e => (mul_eq_zero.1 ((hom e _ _).symm.trans ((congrArg (eval · f)
      (matrix_linear_eq_lem_7162 θ c₀ x).symm).trans (matrix_linear_ne_zero_lem_334 f y)))).resolve_left (pow_ne_zero _ (inv_ne_zero core_arithmetic_le_lem_5742))⟩
    obtain ⟨C, c1, c2⟩ := IsNormLePred22 _ e1 ⟨x, h_step_hyp_17430, core_arithmetic_le_lem_5742⟩ 𝒞 subset_rfl fun q matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 => by
      have sumDef_106 := core_arithmetic_exists_lem_1208 (a := linear_recurrence_le_lem θ c₀ q) fun f y => e2.ge y _ ⟨q, ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩, rfl⟩
      obtain ⟨y, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400⟩ := (matrix_linear_le_lem_238 p mvpolyPolyIdealDef_20 q matrix_linear_mem_lem_1776.1 (hp ▸ h0 _ (hp ▸ mvpolyPolyIdealDef_20) fun z => v.1.2 (G2 n u.1 ⟨hp ▸ mvpolyPolyIdealDef_20, z⟩)) matrix_linear_ne_zero_lem_38).1 fun f y =>
        hp ▸ (y2 _ sumDef_106).1 f (Or.inl (mem_iUnion.2 ⟨U, y⟩)) ((matrix_linear_le_lem_238 _ (abs_ne_zero_of_mvpoly_poly_lem_22.2.1 0 z0) _ (abs_ne_zero_of_mvpoly_poly_lem_22.2.1 t₀ matrix_linear_eq_lem_4104) (core_arithmetic_exists_lem_50 0 z0) (core_arithmetic_exists_lem_50 t₀ matrix_linear_eq_lem_4104)).2
          ⟨_, o, polynomial_rings_mem_lem_546 _ _ rfl, polynomial_rings_mem_lem_546 _ _ (u1 t₀ matrix_linear_eq_lem_4104)⟩ f y)
      obtain ⟨C, c1, c2⟩ := (core_arithmetic_le_lem_2850 _ (core_arithmetic_le_lem_4728 _ _ hV.1 (alg U y matrix_linear_le_lem_2040).1.1)).2.subset ⟨matrix_linear_iff_lem_784 q matrix_linear_mem_lem_1776.1 matrix_linear_ne_zero_lem_38 (h_mem_hyp_2468 _ sumDef_106), core_arithmetic_le_lem_1400⟩
      exact ⟨C, mem_iUnion₂.2 ⟨y, ⟨matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩, c1⟩, c2⟩
    exact ⟨C, ⟨c1, (core_arithmetic_exists_lem_182.trans ((tensorKronecker _ c₀ e1 ⟨x, h_step_hyp_17430, core_arithmetic_le_lem_5742⟩).trans (congrArg _ e2)).ge).trans (core_arithmetic_le_lem_3792 _ _ c2)⟩, c2 h_step_hyp_17430⟩
  obtain ⟨y, ⟨matrix_linear_le_lem_2040, -⟩, combinatoricsGraphDef_634⟩ := mem_iUnion₂.1 c1
  have d1 := dl ⟨U, y, matrix_linear_le_lem_2040, rfl⟩ (combinatoricsGraphDef_634.1.2.trans inter_subset_right)
  have d2 := ((alg U y matrix_linear_le_lem_2040).2.trans (r1 U y matrix_linear_le_lem_2040))
  have d3 := u.1.1
  have core_arithmetic_le_lem_3474 := u.1.2.1
  obtain rfl : W n = C := by_contra fun nn => by
    have := (op n).2.2 C combinatoricsGraphDef_634.1.1 (matrix_linear_eq_lem_12938.ssubset_of_ne nn) (combinatoricsGraphDef_634.1.2.trans inter_subset_left)
    rw [polynomial_rings_prop_lem_664 (hS n)] at this
    omega
  exact ⟨y, matrix_linear_le_lem_2040, h_step_hyp_7860 (s0.1 _ (hS n).1.1) (alg U y matrix_linear_le_lem_2040).1 ((hS n).2 ⟨⟨U, y, matrix_linear_le_lem_2040, rfl⟩, combinatoricsGraphDef_634.1.2.trans inter_subset_right⟩) (by omega)⟩

end PureShimura.G
