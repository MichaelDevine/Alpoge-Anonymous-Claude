import Proofs.LinearRecurrence.LinearRecurrenceNs164DetMem
import Proofs.ArtinGalois.CoreArithmeticNs3762CoreArithmeticNs226

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.LinearRecurrenceNs164
open Matrix Module Complex PureShimura.L PureShimura.Top.U PureShimura.H.MatrixLinearNs1606 PureShimura.MatrixLinearNs806.LinearRecurrenceNs98 PureShimura.Top.ArtinGaloisNs3056
open TensorLiouvilleNs180 (LinearRecurrenceNs94 IsMvpolyPolyCoeffNeZeroPred)
open PolynomialRingsNs1684 (ArtinGaloisNs2550)
open H (core_arithmetic_le_lem_90)
open CoreArithmeticNs3762 (ArtinGaloisNs3002)
variable {n : ℕ} {D : PolynomialRingsNs280} {x y : IsPolynomialRingsEqPred490 D.n ℝ} {α β : CoreArithmeticNs1920 D.n ℚ} {d d' : ℕ}

theorem artin_galois_exists_of_galois_lem (c : D.CombinatoricsGraphNs366 y) (K : Top.CoreArithmeticNs2402) [FiniteDimensional ℚ K] [IsGalois ℚ K] (matrix_eq_lem_622 : I ∈ K) (matrix_linear_eventually_of_submodule_lem_4 : ∀ i, mvpoly_poly_eq_lem_10 y i ∈ K) :
    ∃ s : (K ≃ₐ[ℚ] K) → LinearRecurrenceNs94, (∀ τ (a : K), s τ a = τ a) ∧ ∀ a ∈ K, a ≠ 0 → ∃ g, D.MatrixLinearNs62 D g ∧ submoduleMatrixMatrixDef_2 g *ᵥ y = y ∧
      g.map Rat.cast = ((Finset.univ.toList.map s).map fun σ : ℂ ≃+* ℂ => (core_arithmetic_le_lem_90 D y a).map σ).prod := by
  classical
  let ι : CoreArithmeticNs1920 D.n K →+* CoreArithmeticNs1920 D.n ℂ := (algebraMap K ℂ).mapMatrix
  have inj : Function.Injective ι := map_injective (algebraMap K ℂ).injective
  have matrix_linear_le_lem_2338 : ∀ a ∈ K, ∀ M ∈ ι.range, a • M ∈ ι.range := fun a h _ ⟨M, e⟩ => e ▸ ⟨(⟨a, h⟩ : K) • M, rfl⟩
  have abelianHeightsDef_526 : D.artinGaloisDef_152 y ∈ ι.range := ⟨ad D.L K fun i => ⟨_, matrix_linear_eventually_of_submodule_lem_4 i⟩, matrix_sum_eq_lem_132 _ _⟩
  have linear_recurrence_eq_lem_500 : (2 : ℂ)⁻¹ ∈ K := inv_mem (ofNat_mem K 2)
  have r1 : D.mvpoly_poly_coeff_ne_zero_lem y ∈ ι.range := neg_mem (matrix_linear_le_lem_2338 _ linear_recurrence_eq_lem_500 _ (add_mem (matrix_linear_le_lem_2338 _ matrix_eq_lem_622 _ abelianHeightsDef_526) (pow_mem abelianHeightsDef_526 2)))
  have r2 : D.pm y ∈ ι.range := matrix_linear_le_lem_2338 _ linear_recurrence_eq_lem_500 _ (sub_mem (matrix_linear_le_lem_2338 _ matrix_eq_lem_622 _ abelianHeightsDef_526) (pow_mem abelianHeightsDef_526 2))
  choose s hs using fun τ : K ≃ₐ[ℚ] K => (MatrixLinearNs2372.F.polynomial_rings_eq_lem_770 K.toSubfield (Finsupp.Countable.of_moduleFinite (R := ℚ) (M := K))).1
    ((algebraMap K ℂ).comp (τ : K →+* K))
  replace hs : ∀ (τ : K ≃ₐ[ℚ] K) (a : K), s τ a = τ a := hs
  have cm : ∀ (σ : ℂ ≃+* ℂ) a b, Commute ((core_arithmetic_le_lem_90 D y a).map σ) (core_arithmetic_le_lem_90 D y b) := fun σ a b => by
    have k : Commute (σ.symm.mapMatrix (D.artinGaloisDef_152 y)) (D.artinGaloisDef_152 y) := by
      have := matrix_linear_eq_lem_4996 (L := D.L) (mvpoly_poly_eq_lem_10 y) (σ.symm ∘ mvpoly_poly_eq_lem_10 y)
      rw [show ad D.L ℂ (mvpoly_poly_eq_lem_10 y) *ᵥ _ = 0 from artin_galois_eq_zero_lem_166 c _, sum_eq_zero_lem_176] at this
      exact (congrArg (Commute · _) (matrix_sum_eq_lem_132 σ.symm.toRingHom (mvpoly_poly_eq_lem_10 y))).mpr (sub_eq_zero.1 this.symm).symm
    exact artin_galois_eq_lem_8594 b ((congrArg (Commute _) (σ.mapMatrix.apply_symm_apply _)).mp ((artin_galois_eq_lem_8594 a k).map σ.mapMatrix).symm)
  refine ⟨s, hs, fun a matrixLinearDef_800 a0 => ?_⟩
  have l1 := Finset.nodup_toList (Finset.univ : Finset (K ≃ₐ[ℚ] K))
  have sqrtNormIntegralDef := fun τ : K ≃ₐ[ℚ] K => Finset.mem_toList.2 (Finset.mem_univ τ)
  generalize (Finset.univ : Finset (K ≃ₐ[ℚ] K)).toList = l at l1 sqrtNormIntegralDef ⊢
  obtain ⟨m, hm⟩ : core_arithmetic_le_lem_90 D y a ∈ ι.range := add_mem (add_mem (matrix_linear_le_lem_2338 _ matrixLinearDef_800 _ r1) (matrix_linear_le_lem_2338 _ (inv_mem matrixLinearDef_800) _ r2))
    (sub_mem (sub_mem (one_mem _) r1) r2)
  have e : ∀ τ : K ≃ₐ[ℚ] K, (core_arithmetic_le_lem_90 D y a).map (s τ) = ι (m.map τ) := fun τ => hm ▸ Matrix.ext fun i j => hs τ _
  have mp : ∀ ρ τ : K ≃ₐ[ℚ] K, (ρ : K →+* K).mapMatrix (m.map τ) = m.map (ρ * τ) := fun _ _ => rfl
  have c2 : ∀ ρ τ : K ≃ₐ[ℚ] K, Commute (m.map ρ) (m.map τ) := fun ρ τ => by
    have := Commute.map (Commute.of_map inj (x := m.map (τ⁻¹ * ρ)) (y := m) (by
      rw [← e, hm]; exact cm _ a a)) (τ : K →+* K).mapMatrix
    rwa [mp, mul_inv_cancel_left] at this
  choose g hg using fun i j => (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ)
    ((l.map fun τ : K ≃ₐ[ℚ] K => m.map τ).prod i j)).2 fun ρ => congrFun (congrFun ((map_list_prod
      (ρ : K →+* K).mapMatrix _).trans (List.Perm.prod_eq' (by
        rw [List.map_map, show _ ∘ _ = (fun τ : K ≃ₐ[ℚ] K => m.map τ) ∘ (ρ * ·) from funext (mp ρ), ← List.map_map]
        exact ((List.perm_ext_iff_of_nodup l1 (l1.map (mul_right_injective ρ))).2 fun τ => iff_of_true (sqrtNormIntegralDef τ)
          (List.mem_map.2 ⟨ρ⁻¹ * τ, sqrtNormIntegralDef _, mul_inv_cancel_left _ _⟩)).map _)
        (List.pairwise_map.2 (List.pairwise_of_forall c2))).symm) i) j
  have eg : (of g).map (Rat.cast : ℚ → ℂ) = ((l.map s).map fun σ : ℂ ≃+* ℂ => (core_arithmetic_le_lem_90 D y a).map σ).prod := by
    rw [List.map_map, show (fun σ : ℂ ≃+* ℂ => (core_arithmetic_le_lem_90 D y a).map σ) ∘ s = ι ∘ fun τ : K ≃ₐ[ℚ] K => m.map τ from funext e,
      ← List.map_map, ← map_list_prod]
    exact Matrix.ext fun i j => (map_ratCast (algebraMap K ℂ) _).symm.trans (congrArg (algebraMap K ℂ) (hg i j))
  obtain ⟨g1, g2, coreArithmeticDef_2204⟩ : MatrixLinearNs2814 D.L ((of g).map (Rat.cast : ℚ → ℂ)) ∧ IsUnit ((of g).map (Rat.cast : ℚ → ℂ)) ∧
      (of g).map (Rat.cast : ℚ → ℂ) *ᵥ mvpoly_poly_eq_lem_10 y = mvpoly_poly_eq_lem_10 y := by
    rw [eg]
    refine List.prod_induction (fun M => MatrixLinearNs2814 D.L M ∧ IsUnit M ∧ M *ᵥ mvpoly_poly_eq_lem_10 y = mvpoly_poly_eq_lem_10 y) (fun M M' p q => ⟨p.1.mul q.1,
      p.2.1.mul q.2.1, by rw [← mulVec_mulVec, q.2.2, p.2.2]⟩) ⟨fun x => by rw [one_mul, mul_one, one_mulVec], isUnit_one,
        one_mulVec _⟩ fun M k => ?_
    obtain ⟨σ, -, rfl⟩ := List.mem_map.1 k
    obtain ⟨h1, h2⟩ := linear_recurrence_eq_lem_222 c.1 a0
    have z : core_arithmetic_le_lem_90 D y a *ᵥ (σ.symm ∘ mvpoly_poly_eq_lem_10 y) = σ.symm ∘ mvpoly_poly_eq_lem_10 y := by
      rw [artin_galois_eq_lem_2280 a (s := 0) (by rw [IsPolyCoeffNatDegNeZeroPred, smul_mulVec, show ad D.L ℂ (mvpoly_poly_eq_lem_10 y) *ᵥ _ = 0 from artin_galois_eq_zero_lem_166 c _, smul_zero, zero_smul])]
      simp [complex_analytic_eq_lem_4]
    refine ⟨artin_galois_eq_lem_9362 σ.symm.toRingHom ((congrArg _ (σ.mapMatrix.symm_apply_apply _)).mpr h1),
      (IsUnit.of_mul_eq_one _ h2).map σ.mapMatrix, funext fun i => ?_⟩
    have := σ.toRingHom.map_mulVec (core_arithmetic_le_lem_90 D y a) (σ.symm ∘ mvpoly_poly_eq_lem_10 y) i
    rw [z, show σ.toRingHom ∘ σ.symm ∘ mvpoly_poly_eq_lem_10 y = mvpoly_poly_eq_lem_10 y from funext fun j => σ.apply_symm_apply _] at this
    exact this.symm.trans (σ.apply_symm_apply _)
  have fx : submoduleMatrixMatrixDef_2 (of g) *ᵥ y = y := funext fun i => ofReal_injective (congrFun ((matrix_linear_eq_of_matrix_lem_1158 _ y).trans ((congrArg (· *ᵥ mvpoly_poly_eq_lem_10 y)
    (Matrix.ext fun i j => ofReal_ratCast _)).trans coreArithmeticDef_2204)) i)
  exact ⟨of g, ideal_prop_lem_46 c.1 g1 g2 fx, fx, eg⟩

theorem artin_galois_iff_lem_806 {A : CoreArithmeticNs1920 n ℚ} : (∀ i j, (d * A i j).den = 1) ↔ ∃ B : CoreArithmeticNs1920 n ℤ, B.map (Int.castRingHom ℚ) = (d : ℚ) • A :=
  ⟨fun h => ⟨of fun i j => (d * A i j).num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (h i j)⟩,
    fun ⟨B, e⟩ i j => (congrArg Rat.den (congrFun₂ e i j)).symm.trans (Rat.den_intCast _)⟩
theorem core_arithmetic_le_lem_102 {A B : CoreArithmeticNs1920 n ℚ} (h : ∀ i j, (d * A i j).den = 1) (h' : ∀ i j, (d' * B i j).den = 1) :
    ∀ i j, ((d * d' : ℕ) * (A * B) i j).den = 1 :=
  let ⟨a, e⟩ := artin_galois_iff_lem_806.1 h; let ⟨b, e'⟩ := artin_galois_iff_lem_806.1 h'
  artin_galois_iff_lem_806.2 ⟨a * b, by rw [Matrix.map_mul, e, e', smul_mul_smul_comm, Nat.cast_mul]⟩
theorem sum_mem_lem_286 (h : D.Hom D α) (h' : D.Hom D β) : D.Hom D (α * β) := ⟨MatrixLinearNs2806.mul h'.1 h.1, fun y a => by
  change submoduleMatrixMatrixDef_2 (α * β) *ᵥ y ∈ _
  rw [matrix_eq_lem_2850, ← mulVec_mulVec]
  exact h.2 _ (h'.2 y a)⟩
theorem complex_analytic_prop_lem_10 (h : ArtinGaloisNs3002 D D d α) (h' : ArtinGaloisNs3002 D D d' β) : ArtinGaloisNs3002 D D (d * d') (α * β) :=
  let ⟨a, b, γ, e, f, g, i⟩ := h; let ⟨a', b', γ', e', f', g', i'⟩ := h'
  ⟨mul_pos a a', sum_mem_lem_286 b b', γ' * γ, sum_mem_lem_286 e' e, by rw [mul_assoc, ← mul_assoc γ, f, one_mul, f'],
    by rw [mul_assoc, ← mul_assoc β, g', one_mul, g], fun k l => ⟨core_arithmetic_le_lem_102 (fun k l => (i k l).1) (fun k l => (i' k l).1) k l,
      mul_comm d' d ▸ core_arithmetic_le_lem_102 (fun k l => (i' l k).2) (fun k l => (i l k).2) l k⟩⟩
theorem core_arithmetic_eq_lem_25606 (h : ArtinGaloisNs3002 D D d α) : ∃ β, ArtinGaloisNs3002 D D d β ∧ β * α = 1 :=
  let ⟨a, b, γ, e, f, g, i⟩ := h; ⟨γ, ⟨a, e, α, b, g, f, fun k l => (i l k).symm⟩, f⟩
theorem artin_galois_eq_lem_4926 (lv : F.CanonicalHeights) {γ} (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) : ArtinGaloisNs3002 D D 1 (submoduleDef_162 γ) :=
  have k := fun γ (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) => ((lv D 3).2 γ (((lv D 3).1 γ).1 h).1).2.2
  ⟨one_pos, k γ h, submoduleDef_162 γ⁻¹, k _ (inv_mem h), (matrix_linear_eq_lem_8980 γ).2, (matrix_linear_eq_lem_8980 γ).1, fun i j => by simp [submoduleDef_162]⟩
theorem matrix_mem_lem_48 (h : D.Hom D α) (e : submoduleMatrixMatrixDef_2 α *ᵥ x = x) (σ : LinearRecurrenceNs94) : ad D.L ℂ (complexAnalyticDef_2 x σ) * mvpolyPolyMvpolyDef_106 ℂ α = mvpolyPolyMvpolyDef_106 ℂ α * ad D.L ℂ (complexAnalyticDef_2 x σ) := by
  rw [MatrixLinearNs2806.matrix_det_eq_lem_2 ℂ h.1, complexAnalyticDef_2, ← sumDef_8, mulVec_smul, show mvpolyPolyMvpolyDef_106 ℂ α *ᵥ mvpoly_poly_eq_lem_10 x = mvpoly_poly_eq_lem_10 x from (congrArg (· *ᵥ mvpoly_poly_eq_lem_10 x)
    (Matrix.ext fun i j => (ofReal_ratCast _).symm)).trans ((matrix_linear_eq_of_matrix_lem_1158 _ x).symm.trans (congrArg mvpoly_poly_eq_lem_10 e))]
theorem polynomial_rings_exists_of_coprime_lem {p : ℕ} (v : ArtinGaloisNs2550 p) (hx : x ∈ D.X) (h : D.MatrixLinearNs62 D α) (e : submoduleMatrixMatrixDef_2 α *ᵥ x = x) (a : mvpolyPolyMvpolyDef_106 ℂ α ∈ (ArtinGaloisNs2186 v.sum_le_lem_288).matrix) {M}
    (b : M ∈ (ArtinGaloisNs2186 v.sum_le_lem_288).matrix) (i : mvpolyPolyMvpolyDef_106 ℂ α * M = 1) : ∃ d, d.Coprime p ∧ ArtinGaloisNs3002 D D d α := by
  have u : IsUnit α.det := Ne.isUnit fun z => by
    have := congrArg det i
    rw [det_mul, mvpolyPolyMvpolyDef_106, ← Rat.cast_det, z, Rat.cast_zero, zero_mul, det_one] at this
    exact zero_ne_one this
  have f := nonsing_inv_mul α u
  obtain rfl : mvpolyPolyMvpolyDef_106 ℂ α⁻¹ = M := by rw [← mul_one (mvpolyPolyMvpolyDef_106 ℂ α⁻¹), ← i, ← mul_assoc, ← matrix_eq_lem_2100, f, matrix_eq_lem_1778, one_mul]
  have k : ∀ (t : ℚ) (d : ℕ), t.den ∣ d → (d * t).den = 1 := by
    rintro t _ ⟨s, rfl⟩
    rw [Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, ← Int.cast_natCast, ← Int.cast_mul, Rat.den_intCast]
  refine ⟨∏ q : _ × _, (α q.1 q.2).den * (α⁻¹ q.2 q.1).den, Nat.Coprime.prod_left fun q _ =>
    (prime_coprime_eq_lem_6 v (a _ _)).mul_left (prime_coprime_eq_lem_6 v (b _ _)), Finset.prod_pos fun q _ => mul_pos (Rat.den_pos _) (Rat.den_pos _), h.2.2, α⁻¹,
    (ideal_prop_lem_46 hx (MatrixLinearNs2814.core_arithmetic_eq_lem_90 (MatrixLinearNs2806.matrix_det_eq_lem_2 ℂ h.2.2.1) i) (IsUnit.of_mul_eq_one_right _ i) (by
      rw [← congrArg (submoduleMatrixMatrixDef_2 α⁻¹ *ᵥ ·) e, mulVec_mulVec, ← matrix_eq_lem_2850, f, matrix_eq_lem_870, one_mulVec])).2.2, f, mul_nonsing_inv α u, fun i j => ?_⟩
  have := Finset.dvd_prod_of_mem (fun q : _ × _ => (α q.1 q.2).den * (α⁻¹ q.2 q.1).den) (Finset.mem_univ (i, j))
  exact ⟨k _ _ ((dvd_mul_right _ _).trans this), k _ _ ((dvd_mul_left _ _).trans this)⟩
theorem core_arithmetic_prop_lem_900 (a : ℂ) (σ : LinearRecurrenceNs94) : (core_arithmetic_le_lem_90 D x a).map σ = σ a • coreArithmeticDef_2384 (ad D.L ℂ (complexAnalyticDef_2 x σ)) + (σ a)⁻¹ • coreArithmeticDef_1290 (ad D.L ℂ (complexAnalyticDef_2 x σ)) +
    (1 - coreArithmeticDef_2384 (ad D.L ℂ (complexAnalyticDef_2 x σ)) - coreArithmeticDef_1290 (ad D.L ℂ (complexAnalyticDef_2 x σ))) := by
  have s : ∀ (c : ℂ) (M : CoreArithmeticNs1920 D.n ℂ), σ.toRingHom.mapMatrix (c • M) = σ c • σ.toRingHom.mapMatrix M := fun c M =>
    Matrix.ext fun i j => map_mul σ _ _
  change σ.toRingHom.mapMatrix _ = _
  simp only [matrix_mem_lem_38, core_arithmetic_le_lem_90, core_arithmetic_iff_lem_1020, core_arithmetic_eq_lem_25652, coreArithmeticDef_2384, coreArithmeticDef_1290, map_add, map_sub, map_mul, map_one, s, map_inv₀, map_ofNat]
theorem artin_galois_mem_lem_1178 (a : ℂ) (σ : LinearRecurrenceNs94) {s : ℂ} {z} (e : ad D.L ℂ (complexAnalyticDef_2 x σ) *ᵥ z = s • z) : (core_arithmetic_le_lem_90 D x a).map σ *ᵥ z = complex_analytic_eq_lem_4 (σ a) s • z := by
  simp only [core_arithmetic_prop_lem_900, coreArithmeticDef_2384, coreArithmeticDef_1290, add_mulVec, sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, e, mulVec_smul, complex_analytic_eq_lem_4]
  module
theorem abs_exists_lem_206 {R : Subring ℂ} {a : ℂ} {σ : LinearRecurrenceNs94} (t : (2 : ℂ)⁻¹ ∈ R) (h : ∀ i, complexAnalyticDef_2 x σ i ∈ R) (a1 : σ a ∈ R) (a2 : (σ a)⁻¹ ∈ R) :
    (core_arithmetic_le_lem_90 D x a).map σ ∈ R.matrix := by
  have s : ∀ c ∈ R, ∀ M : CoreArithmeticNs1920 D.n ℂ, M ∈ R.matrix → c • M ∈ R.matrix := fun c u M w i j => R.mul_mem u (w i j)
  have k : ad D.L ℂ (complexAnalyticDef_2 x σ) ∈ R.matrix := sum_mem fun i _ => s _ (h i) _ fun _ _ => intCast_mem R _
  have linear_recurrence_eq_lem_486 : coreArithmeticDef_2384 _ ∈ R.matrix := s _ t _ (sub_mem (mul_mem k k) k)
  have linear_recurrence_eq_lem_500 : coreArithmeticDef_1290 _ ∈ R.matrix := s _ t _ (add_mem k (mul_mem k k))
  exact core_arithmetic_prop_lem_900 a σ ▸ add_mem (add_mem (s _ a1 _ linear_recurrence_eq_lem_486) (s _ a2 _ linear_recurrence_eq_lem_500)) (sub_mem (sub_mem (one_mem _) linear_recurrence_eq_lem_486) linear_recurrence_eq_lem_500)
theorem artin_galois_eq_lem_10184 {ι : Type} {M : ι → CoreArithmeticNs1920 n ℂ} {f : ι → ℂ} {z} (h : ∀ i, M i *ᵥ z = f i • z) (l : List ι) :
    (l.map M).prod *ᵥ z = (l.map f).prod • z := by
  induction l with
  | nil => simp
  | cons i l ih => rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ← mulVec_mulVec, ih, mulVec_smul, h, smul_smul,
      mul_comm]
def absDef_436 (k : ℤ) : ℤ := if k = 0 then 2 else if k = 1 then 4 else 1
theorem matrix_linear_eq_lem_12938 {k : ℤ} (h : |k| ≤ 1) : k = 0 ∨ k = 1 ∨ k = -1 := by have := abs_le.1 h; omega
section
variable {p : ℕ} (v : ArtinGaloisNs2550 p) {a b : ℂ} {k k' : ℤ}
theorem matrix_linear_le_lem_1422 (h : IsIntegral ℤ a) : v.ν a ≤ 1 := matrix_linear_mem_lem_264 { ArtinGaloisNs2186 v.sum_le_lem_288 with
  mem_or_inv_mem' := fun x => (le_total (v.ν x) 1).imp id fun l => (map_inv₀ v.ν x).trans_le (inv_le_one_of_one_le₀ l) } h
theorem artin_galois_lt_lem_230 (h : v.ν (a - 1) < 1) : v.ν a = 1 := by simpa using det_ne_zero_lem v.sum_le_lem_288 h
theorem abs_le_lem_1456 (h : v.ν (a - 1) < 1) (h' : v.ν (b - 1) < 1) : v.ν (a * b - 1) < 1 := by
  rw [show a * b - 1 = a * (b - 1) + (a - 1) by ring]
  exact artin_galois_lt_lem_38 v.sum_le_lem_288 (by rwa [map_mul, artin_galois_lt_lem_230 v h, one_mul]) h
theorem artin_galois_ne_zero_of_abs_lem (h : v.ν (a - 1) < 1) (l : |k| ≤ 1) : v.ν (complex_analytic_eq_lem_4 a k - 1) < 1 ∧ complex_analytic_eq_lem_4 (2 * a) k * absDef_436 k = 2 * complex_analytic_eq_lem_4 a k := by
  have a0 : a ≠ 0 := v.ν.pos_iff.1 (one_pos.trans_eq (artin_galois_lt_lem_230 v h).symm)
  obtain rfl | rfl | rfl := matrix_linear_eq_lem_12938 l
  · simp [complex_analytic_eq_lem_4, absDef_436]
  · refine ⟨?_, by simp [complex_analytic_eq_lem_4, absDef_436]; ring⟩
    rwa [show complex_analytic_eq_lem_4 a (1 : ℤ) - 1 = -a⁻¹ * (a - 1) by simp [complex_analytic_eq_lem_4]; field_simp; ring, map_mul, v.ν.map_neg, map_inv₀, artin_galois_lt_lem_230 v h,
      inv_one, one_mul]
  · exact ⟨by simpa [complex_analytic_eq_lem_4] using h, by simp [complex_analytic_eq_lem_4, absDef_436]⟩
theorem artin_galois_eq_of_abs_lem_14 (matrix_linear_eq_lem_10522 : ¬ p ∣ 6) (l : |k| ≤ 1) (l' : |k'| ≤ 1) (h : v.ν (a * absDef_436 k / 2 - 1) < 1) (h' : v.ν (b * absDef_436 k' / 2 - 1) < 1)
    (e : v.ν (a - b) < 1) : k = k' := by_contra fun z => by
  have u : ∀ t : ℤ, t ∣ 6 ^ 2 → v.ν t = 1 := fun t w => tensor_liouville_prop_lem_2 v.sum_le_lem_288 v.hp.1 (TensorLiouvilleNs180.val_le_of_mvpoly_poly_lem v) fun q =>
    matrix_linear_eq_lem_10522 (v.hp.1.dvd_of_dvd_pow (n := 2) (by exact_mod_cast q.trans w))
  have t : absDef_436 k ∣ 6 ^ 2 ∧ absDef_436 k' ∣ 6 ^ 2 ∧ absDef_436 k - absDef_436 k' ∣ 6 ^ 2 := by
    revert z
    obtain rfl | rfl | rfl := matrix_linear_eq_lem_12938 l <;> obtain rfl | rfl | rfl := matrix_linear_eq_lem_12938 l' <;> decide
  have core_arithmetic_eq_lem_20322 : v.ν 2 = 1 := by simpa using u 2 (by decide)
  have mvpoly_poly_eq_lem_1986 := artin_galois_lt_lem_230 v h'
  rw [map_div₀, map_mul, u _ t.2.1, core_arithmetic_eq_lem_20322, mul_one, div_one] at mvpoly_poly_eq_lem_1986
  have := artin_galois_le_lem_652 v.sum_le_lem_288 (artin_galois_le_lem_652 v.sum_le_lem_288 h h') (show v.ν ((a - b) * absDef_436 k / 2) < 1 by rwa [map_div₀, map_mul, u _ t.1, core_arithmetic_eq_lem_20322, mul_one, div_one])
  rw [show _ - _ - (a - b) * absDef_436 k / 2 = b * (absDef_436 k - absDef_436 k' : ℤ) / 2 by push_cast; ring, map_div₀, map_mul, u _ t.2.2, core_arithmetic_eq_lem_20322, mvpoly_poly_eq_lem_1986] at this
  simp at this
end

def PolynomialRingsNs1660 (D : PolynomialRingsNs280) {p : ℕ} (v : ArtinGaloisNs2550 p) (x : IsPolynomialRingsEqPred490 D.n ℝ) (δ : CoreArithmeticNs1920 D.n ℚ) : Prop := (∃ d, d.Coprime p ∧ ArtinGaloisNs3002 D D d δ) ∧ CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 δ x = x ∧
  ∃ wt : ℂ → ℤ, (∀ z b, CoreArithmeticNs3762.coeff_deg_sum_mem_lem δ *ᵥ z = b • z → ad D.L ℂ (I • mvpoly_poly_eq_lem_10 x) *ᵥ z = (wt b : ℂ) • z) ∧
    ∀ b ∈ IsMvpolyPolyCoeffNeZeroPred δ, (∀ ε : ℝ, 0 < ε → ∃ q : ℚ, v.ν (b - q) < ε) ∧ ∀ b' ∈ IsMvpolyPolyCoeffNeZeroPred δ, v.ν (b - b') < 1 → wt b = wt b'
theorem matrixDef_8 (c : D.CombinatoricsGraphNs366 x) {N p : ℕ} (deriv_norm_integral_le_lem_2 : D.SchemesCurvesNs30 (D.submoduleDef_14 x) N) (v : ArtinGaloisNs2550 p) (matrix_linear_eq_lem_10522 : ¬ p ∣ 6) (matrix_linear_eq_lem_1198 : ¬ (p : ℤ) ∣ N * (matrix_linear_mem_lem_2370 D.L ℤ).det)
    (K : Top.CoreArithmeticNs2402) [FiniteDimensional ℚ K] [IsGalois ℚ K] (matrix_eq_lem_622 : I ∈ K) (card_le_lem_444 : ∀ i, mvpoly_poly_eq_lem_10 x i ∈ K) (o : TensorLiouvilleNs180.One v K) :
    ∃ δ, PolynomialRingsNs1660 D v x δ := by
  classical
  obtain ⟨s, hs, t⟩ := artin_galois_exists_of_galois_lem c K matrix_eq_lem_622 card_le_lem_444
  obtain ⟨a, a1, a2⟩ := core_arithmetic_eq_lem_20546 v.sum_le_lem_288 v.hp.1.ne_zero (TensorLiouvilleNs180.val_le_of_mvpoly_poly_lem v) o.2
  have core_arithmetic_eq_lem_20322 : v.ν 2 = 1 := by
    simpa using tensor_liouville_prop_lem_2 v.sum_le_lem_288 v.hp.1 (TensorLiouvilleNs180.val_le_of_mvpoly_poly_lem v) (t := 2) fun q => matrix_linear_eq_lem_10522 ((Int.natCast_dvd.1 q).trans (by decide))
  replace a1 : v.ν (a / 2 - 1) < 1 := by rwa [show (a : ℂ) / 2 - 1 = (a - 2) / 2 by ring, map_div₀, core_arithmetic_eq_lem_20322, div_one]
  have a3 : ∀ τ, v.ν (s τ a) = 1 := fun τ => by
    rw [hs]
    obtain rfl | e := eq_or_ne τ 1
    · simpa [core_arithmetic_eq_lem_20322] using artin_galois_lt_lem_230 v a1
    · exact artin_galois_lt_lem_230 v (a2 τ e)
  have a0 : (a : ℂ) ≠ 0 := fun z => by simpa [z] using a3 1
  obtain ⟨g, g1, g2, coreArithmeticDef_2204⟩ := t a a.2 a0
  rw [List.map_map] at coreArithmeticDef_2204
  have hi : ∀ σ i, complexAnalyticDef_2 x σ i ∈ ArtinGaloisNs2186 v.sum_le_lem_288 := fun σ i => by
    have := matrix_linear_le_lem_1422 v (det_eq_lem_50 c deriv_norm_integral_le_lem_2 σ i)
    rwa [← Int.cast_natCast, ← Int.cast_mul, map_mul, tensor_liouville_prop_lem_2 v.sum_le_lem_288 v.hp.1 (TensorLiouvilleNs180.val_le_of_mvpoly_poly_lem v) matrix_linear_eq_lem_1198, one_mul] at this
  have t2 : (2 : ℂ)⁻¹ ∈ ArtinGaloisNs2186 v.sum_le_lem_288 := (map_inv₀ v.ν 2).trans_le (by rw [core_arithmetic_eq_lem_20322, inv_one])
  have polynomial_rings_le_lem_1128 : ∀ τ, (s τ a)⁻¹ ∈ ArtinGaloisNs2186 v.sum_le_lem_288 := fun τ => (map_inv₀ v.ν _).trans_le (by rw [a3, inv_one])
  obtain ⟨m1, M, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩ : mvpolyPolyMvpolyDef_106 ℂ g ∈ (ArtinGaloisNs2186 v.sum_le_lem_288).matrix ∧ ∃ M ∈ (ArtinGaloisNs2186 v.sum_le_lem_288).matrix, mvpolyPolyMvpolyDef_106 ℂ g * M = 1 := by
    rw [mvpolyPolyMvpolyDef_106, coreArithmeticDef_2204]
    refine List.prod_induction (fun A : CoreArithmeticNs1920 D.n ℂ => A ∈ (ArtinGaloisNs2186 v.sum_le_lem_288).matrix ∧ ∃ M ∈ (ArtinGaloisNs2186 v.sum_le_lem_288).matrix, A * M = 1)
      (fun A B ⟨p1, M, p2, core_arithmetic_ne_zero_lem_70⟩ ⟨witt_subspace_eq_lem_336, M', core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ => ⟨mul_mem p1 witt_subspace_eq_lem_336, M' * M, mul_mem core_arithmetic_exists_lem_182 p2, by
        rw [mul_assoc, ← mul_assoc B, matrix_linear_ne_zero_lem_334, one_mul, core_arithmetic_ne_zero_lem_70]⟩) ⟨one_mem _, 1, one_mem _, one_mul _⟩ (List.forall_mem_map.2 fun τ _ =>
      ⟨abs_exists_lem_206 t2 (hi _) (a3 τ).le (polynomial_rings_le_lem_1128 τ), _, abs_exists_lem_206 (a := (a : ℂ)⁻¹) t2 (hi (s τ)) (by rw [map_inv₀]; exact polynomial_rings_le_lem_1128 τ)
        (by rw [map_inv₀, inv_inv]; exact (a3 τ).le), ?_⟩)
    exact (map_mul (s τ).mapMatrix _ _).symm.trans (by rw [(linear_recurrence_eq_lem_222 c.1 a0).2, map_one])
  have key : ∀ b z (k : ℤ), z ≠ 0 → |k| ≤ 1 → mvpolyPolyMvpolyDef_106 ℂ g *ᵥ z = b • z → ad D.L ℂ (complexAnalyticDef_2 x (.refl ℂ)) *ᵥ z = (k : ℂ) • z →
      b ∈ K ∧ v.ν (b * absDef_436 k / 2 - 1) < 1 := fun b z k z0 linear_recurrence_eq_lem_486 e1 e2 => by
    obtain ⟨u, ⟨u1 : mvpolyPolyMvpolyDef_106 ℂ g *ᵥ u = b • u, wittMvpolyPolyDef_84 : _ *ᵥ u = (k : ℂ) • u⟩, u0, f⟩ := matrix_det_prod_ne_zero_lem (F := fun τ => ad D.L ℂ (complexAnalyticDef_2 x (s τ)))
      (fun τ => linear_recurrence_mem_lem_48 c.1 _) (fun _ _ => submodule_mem_lem_414 c (artinGaloisDef_8 c _) (artinGaloisDef_8 c _)) Finset.univ.toList
      (V := sum_eq_lem_1098 (mvpolyPolyMvpolyDef_106 ℂ g) b ⊓ sum_eq_lem_1098 (ad D.L ℂ (complexAnalyticDef_2 x (.refl ℂ))) k) (fun τ w m => ⟨submodule_abs_exists_lem_74 (matrix_mem_lem_48 g1.2.2 g2 _) _ w m.1,
        submodule_abs_exists_lem_74 (submodule_mem_lem_414 c (artinGaloisDef_8 c _) (artinGaloisDef_8 c _)) _ w m.2⟩) ⟨e1, e2⟩ z0
    choose κ h_mem_hyp_2270 h_le_hyp_9606 using fun τ => f τ (Finset.mem_toList.2 (Finset.mem_univ τ))
    rw [mvpolyPolyMvpolyDef_106, coreArithmeticDef_2204, Function.comp_def, artin_galois_eq_lem_10184 fun τ => artin_galois_mem_lem_1178 a (s τ) (h_le_hyp_9606 τ), Finset.prod_map_toList] at u1
    obtain rfl := smul_left_injective ℂ u0 u1
    rw [← show complexAnalyticDef_2 x (s 1) = complexAnalyticDef_2 x (.refl ℂ) from funext fun i => hs 1 ⟨_, mul_mem matrix_eq_lem_622 (card_le_lem_444 i)⟩, h_le_hyp_9606] at wittMvpolyPolyDef_84
    obtain rfl := Int.cast_injective (smul_left_injective ℂ u0 wittMvpolyPolyDef_84)
    simp only [hs]
    refine ⟨prod_mem fun τ _ => ?_, ?_⟩
    · have := (τ a).2
      obtain e | e | e := matrix_linear_eq_lem_12938 (h_mem_hyp_2270 τ) <;> simp [complex_analytic_eq_lem_4, e]
    · rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ 1), mul_assoc, show (((1 : K ≃ₐ[ℚ] K) a : K) : ℂ) = 2 * (a / 2) by
        simp; ring, (artin_galois_ne_zero_of_abs_lem v a1 linear_recurrence_eq_lem_486).2, mul_left_comm, mul_div_cancel_left₀ _ two_ne_zero]
      exact abs_le_lem_1456 v (Finset.prod_induction _ (fun w => v.ν (w - 1) < 1) (fun _ _ => abs_le_lem_1456 v) (by simp) fun τ m =>
        (artin_galois_ne_zero_of_abs_lem v (a2 τ (Finset.ne_of_mem_erase m)) (h_mem_hyp_2270 τ)).1) (artin_galois_ne_zero_of_abs_lem v a1 linear_recurrence_eq_lem_486).1
  have ex : ∀ b ∈ IsMvpolyPolyCoeffNeZeroPred g, b ∈ K ∧ ∃ k, |k| ≤ 1 ∧ v.ν (b * absDef_436 k / 2 - 1) < 1 := fun b m =>
    let ⟨_, z0, e⟩ := poly_iff_lem_26.1 m
    let ⟨u, u1, u0, k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := submodule_abs_le_lem (linear_recurrence_mem_lem_48 c.1 _) (submodule_abs_exists_lem_74 (matrix_mem_lem_48 g1.2.2 g2 (.refl ℂ)) b) e z0
    (key b u k u0 linear_recurrence_eq_lem_486 u1 linear_recurrence_eq_lem_500).imp_right fun w => ⟨k, linear_recurrence_eq_lem_486, w⟩
  refine ⟨g, polynomial_rings_exists_of_coprime_lem v c.1 g1 g2 m1 log_sum_prod_exists_lem abelian_heights_eq_lem_2914, g2,
    fun b => Classical.epsilon fun k => |k| ≤ 1 ∧ v.ν (b * absDef_436 k / 2 - 1) < 1, fun z b => wt (linear_recurrence_mem_lem_48 c.1 (.refl ℂ))
      (matrix_mem_lem_48 g1.2.2 g2 _) fun u k u0 linear_recurrence_eq_lem_486 e1 e2 => ?_, fun b m => ⟨o.2 b (ex b m).1, fun b' m' => ?_⟩⟩
  · have := Classical.epsilon_spec (ex b (poly_iff_lem_26.2 ⟨u, u0, e1⟩)).2
    exact artin_galois_eq_of_abs_lem_14 v matrix_linear_eq_lem_10522 linear_recurrence_eq_lem_486 this.1 (key b u k u0 linear_recurrence_eq_lem_486 e1 e2).2 this.2 (by simp)
  · have := Classical.epsilon_spec (ex b m).2
    have t' := Classical.epsilon_spec (ex b' m').2
    exact artin_galois_eq_of_abs_lem_14 v matrix_linear_eq_lem_10522 this.1 t'.1 this.2 t'.2
end PureShimura.LinearRecurrenceNs164
