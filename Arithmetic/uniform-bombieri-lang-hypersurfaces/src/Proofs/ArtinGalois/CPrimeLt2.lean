import Proofs.PolynomialRings.CSubmoduleAbs18
import Proofs.MatrixLinear.MatrixLinearNs1374MatrixLinearIff
import Proofs.MatrixLinear.CMatrixLinearIffPart3

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.MatrixLinearNs2494.C
open IntermediateField Set Submodule MatrixLinearNs2160.MatrixLinearNs718.J UniformBounds.MatrixLinearResNs UniformBounds.MatrixLinearNs1374
open UniformBounds (ArtinGaloisNs1316 ArtinGaloisNs ArtinGaloisNs1958 MatrixLinearRingNs4 Box MatrixLinearNs1050 CoreArithmeticNs184 ht tensor_liouville_le_lem_2 submoduleDef_248 artin_galois_prop_lem_1352)
open UniformPoints2.C (CoreArithmeticAttributeNs submoduleAbsDef_18 MatrixLinearNs2194 IsValLePred12 IsNcardAbsEqZeroPred pull matrix_det_prod_eq_lem_42)
open DynamicalSetting (ArtinGaloisStruct462)
theorem prime_val_lt_lem_2 (core_arithmetic_eq_lem_9736 : UniformBounds.IsPolynomialRingsExistsPred90) (abelian_heights_prop_lem_224 : UniformPoints2.C.IsLogHeightFinrankLogExistsPred) (abelian_heights_ne_zero_lem_392 : UniformPoints2.C.IsValIffPred24) (matrix_linear_exists_lem_760 : UniformPoints2.C.IsSubmoduleValAbsExistsPred) (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (matrix_linear_iff_lem_120 : UniformBounds.MvpolyPolyStruct108) (val_abs_ne_zero_lem_4 : UniformBounds.IsMatrixLinearExistsPred558) {k K M F σ β κ : Type} [Field k] [CharZero k] [Field K] [Field M] [Field F]
    [Algebra k K] [Algebra K M] [Algebra k M] [IsScalarTower k K M] [Algebra k F] [Algebra F M] [IsScalarTower k F M] [Algebra ArtinGaloisStruct462 k] [Algebra ArtinGaloisStruct462 F] [IsScalarTower ArtinGaloisStruct462 k F]
    [Fintype σ] [DecidableEq σ] [Fintype β] [DecidableEq β] [Fintype κ] [DecidableEq κ] {z : σ → K} {D : σ → Derivation k K K} {y : M} {E : Option σ → Derivation k M M} (f : ArtinGaloisNs1316 z D)
    (top : adjoin K {y} = ⊤) (artinGaloisDef_1418 : ArtinGaloisNs1316 (Option.elim · y (algebraMap K M ∘ z)) E) (matrix_linear_le_lem_842 : ArtinGaloisNs ArtinGaloisStruct462 k) (ge : CoreArithmeticNs184 k K) {μ : ValuationSubring K → ℕ} (artin_galois_mem_lem_526 : IsNcardAbsEqZeroPred k μ) {n N : ℕ}
    (artin_galois_eq_lem_2998 : Box k F (CoreArithmeticAttributeNs D μ y n : Set M) N) {s : β → F} {v : κ → M} {CoreArithmeticNs1746 : κ → Derivation F M M} (core_arithmetic_eq_lem_17954 : IsTranscendenceBasis ArtinGaloisStruct462 s) (integralDef_28 : ArtinGaloisNs1316 v CoreArithmeticNs1746) :
    ∃ (S τ : Type) (_ : Field S) (_ : Fintype τ) (_ : DecidableEq τ) (_ : Algebra M S) (_ : Algebra F S) (_ : Algebra ArtinGaloisStruct462 S) (_ : IsScalarTower F M S) (_ : IsScalarTower ArtinGaloisStruct462 F S)
      (ξ : τ → S) (Δ : β ⊕ τ ⊕ κ → Derivation ArtinGaloisStruct462 S S) (a c : M), ArtinGaloisNs1316 (Sum.elim (algebraMap F S ∘ s) (Sum.elim ξ (algebraMap M S ∘ v))) Δ ∧ a ≠ 0 ∧ (y ^ 2)⁻¹ * c ≠ 0 ∧
      (∀ O, MatrixLinearRingNs4 F O → ∀ m g, ArtinGaloisNs1958 E O m g 1 → ArtinGaloisNs1958 CoreArithmeticNs1746 O m (g * c ^ m) 1) ∧ ∀ p (x : Fin p → M), ∃ Ψ : ℕ → ℕ → Submodule F S,
        MatrixLinearNs2194 Δ (algebraMap M S ((y ^ 2)⁻¹ * c)) (algebraMap M S ∘ x) Ψ ∧ MatrixLinearNs1050 (Ψ n 0) (algebraMap M S a) ξ N ∧ (∀ w, ∀ g ∈ CoreArithmeticAttributeNs D μ y w, algebraMap M S g ∈ Ψ w 0) ∧
        (IsEmpty κ → ∀ w, (∀ i, ξ i ∈ Ψ w 0) → Algebra.IsAlgebraic (adjoin k (CoreArithmeticAttributeNs D μ y w : Set M)) M) ∧
        ∀ w, ∀ q ∈ CoreArithmeticAttributeNs D μ y w, (∀ i, q * x i ∈ CoreArithmeticAttributeNs D μ y w) → ∀ w' d g, algebraMap M S g ∈ Ψ w' d → q ^ d * g ∈ span F (CoreArithmeticAttributeNs D μ y (w' + w * d) : Set M) := by
  obtain ⟨Ω, L, S, τ, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, O, φ, t, z', ξ, val_fld_48, j, a, fr, MatrixLinearSizeNs, hξ, polynomial_rings_eq_lem_5232, tt, artin_galois_exists_lem_586, un, mvpoly_poly_ideal_mem_lem_34, lo, hc, hs, hx, hj, hF, polynomial_rings_eq_lem_3548, hV, a0, hγ⟩ :=
    core_arithmetic_eq_lem_9736 k F M matrix_linear_le_lem_842 artinGaloisDef_1418.fg (polynomial_rings_eq_lem_2166 f.tb ge top artinGaloisDef_1418.tb) _ N artin_galois_eq_lem_2998 β κ s v core_arithmetic_eq_lem_17954 integralDef_28.tb
  have := submoduleDef_248 k Ω
  obtain ⟨IsIdealExistsPred70, mvpolyPolyDef_420, -⟩ := (matrixLinearDef_1116 ArtinGaloisStruct462 L polynomial_rings_eq_lem_5232 _ _ artin_galois_exists_lem_586.1).1
  obtain ⟨c, E', c0, g', tr, tg⟩ := mvpoly_poly_iff_of_prime_lem matrixLinearDef_1116 matrix_linear_iff_lem_120 artinGaloisDef_1418 MatrixLinearSizeNs integralDef_28 fr tt hξ mvpolyPolyDef_420
  obtain ⟨K', j', fr', h_step_hyp_54296, hj', top'⟩ := core_arithmetic_prop_lem_12 j f.tb top fr.1 (g'.tb.1.comp some (Option.some_injective σ))
  obtain ⟨D', f', -⟩ := (matrixLinearDef_1116 Ω K' (artin_galois_eq_lem_10114 j' f.fg fr'.1) _ _ h_step_hyp_54296).1
  obtain ⟨𝒱, I, matrix_linear_eq_lem_8260, h_step_hyp_29036, mU⟩ := abelian_heights_ne_zero_lem_392 Ω K' L σ _ D' (j y) E' f' top' (by rw [opt j j' hj' y z]; exact g') (pull μ j'.toRingHom)
  have R : ∀ w, CoreArithmeticAttributeNs D' (pull μ j'.toRingHom) (j y) w = span Ω (j '' CoreArithmeticAttributeNs D μ y w) := cone_2 j hj' (fun m => (abelian_heights_prop_lem_224 k Ω K' K j' ge fr' σ z D D' f f').1 μ m artin_galois_mem_lem_526) y
  simp only [R] at mU
  have h_ne_zero_hyp_1596 : (y ^ 2)⁻¹ * c ≠ 0 := mul_ne_zero (inv_ne_zero (pow_ne_zero 2 (artinGaloisDef_1418.tb.1.ne_zero none))) c0
  have hY : ∀ i, ∃ h, φ ⟨Sum.elim ξ (j ∘ v) i, h⟩ = Sum.elim val_fld_48 (algebraMap M S ∘ v) i := by
    rintro (i | i)
    exacts [hx i, hj _]
  obtain ⟨artin_galois_eq_lem_2464, h_step_hyp_54890⟩ := absDef_256 val_abs_ne_zero_lem_4 polynomial_rings_eq_lem_5232 artin_galois_exists_lem_586 mvpoly_poly_ideal_mem_lem_34 lo hc (s := algebraMap F S ∘ s) hs hY
  obtain ⟨Δ, h_finite_hyp_72, -⟩ := (matrixLinearDef_1116 ArtinGaloisStruct462 S artin_galois_eq_lem_2464 _ _ h_step_hyp_54890).1
  refine ⟨S, τ, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, val_fld_48, Δ, a, c, h_finite_hyp_72, a0, h_ne_zero_hyp_1596, tr, fun p x => ?_⟩
  obtain ⟨ε, hε⟩ := matrix_linear_exists_lem_146 (u := algebraMap Ω L ∘ t) (s := algebraMap F S ∘ s) hs hY
  have gj : ∀ g, (j g, algebraMap M S g) ∈ matrixLinearDef_1292 φ := fun g => matrix_linear_iff_lem_474.2 (hj g)
  obtain ⟨hΘ, h_step_hyp_55546⟩ : ∃ h, φ ⟨algebraMap Ω L (t none) * ((algebraMap Ω L (t none))⁻¹ * j ((y ^ 2)⁻¹ * c)), h⟩ = algebraMap M S ((y ^ 2)⁻¹ * c) :=
    matrix_linear_iff_lem_474.1 (by rw [mul_inv_cancel_left₀ un.1]; exact gj _)
  obtain ⟨Ψ, matrixLinearDef_184, hΨ⟩ := matrix_linear_exists_lem_760 L S (Option β ⊕ τ ⊕ κ) (β ⊕ τ ⊕ κ) O φ (Sum.elim (algebraMap Ω L ∘ t) (Sum.elim ξ (j ∘ v))) (Sum.inl none) IsIdealExistsPred70 ε _ Δ mvpoly_poly_ideal_mem_lem_34 lo hc mvpolyPolyDef_420 artin_galois_exists_lem_586 un hε h_finite_hyp_72 𝒱 I ((algebraMap Ω L (t none))⁻¹ * j ((y ^ 2)⁻¹ * c)) (j y) hΘ F (Fin p)
    (fun i => ⟨j (x i), (hj (x i)).1⟩) (fun U m => ⟨UniformBounds.MatrixLinearRingNs4.ideal_prime_eq_zero_lem (matrix_linear_eq_lem_8260 U m).1, tg U y _ (tt.1.ne_zero none) (matrix_linear_eq_lem_8260 U m).1 (matrix_linear_eq_lem_8260 U m).2⟩) h_step_hyp_29036 (h_step_hyp_55546.trans_ne ((map_ne_zero _).2 h_ne_zero_hyp_1596))
    (hF.le.trans (image_mono fun g q U m => by
      obtain ⟨r, q⟩ := q
      rw [← q]
      exact (matrix_linear_eq_lem_8260 U m).1.2 r))
  have ex : (φ ∘ fun i => (⟨j (x i), (hj (x i)).1⟩ : O)) = algebraMap M S ∘ x := funext fun i => (hj (x i)).2
  replace matrixLinearDef_184 : MatrixLinearNs2194 Δ (algebraMap M S ((y ^ 2)⁻¹ * c)) (algebraMap M S ∘ x) Ψ := by rw [← ex, ← h_step_hyp_55546]; exact matrixLinearDef_184
  have h_iff_hyp_28 : ∀ w d b, b ∈ Ψ w d ↔ ∃ g, ((∀ U ∈ 𝒱, U.valuation g ≤ ht (j ∘ x) U ^ d) ∧ I.valuation g ≤ I.valuation (j y) ^ w * ht (j ∘ x) I ^ d) ∧ (g, b) ∈ matrixLinearDef_1292 φ := fun w d b => by
    rw [← SetLike.mem_coe, hΨ, matrix_linear_iff_lem_996]
    rfl
  have m0 : ∀ w b, b ∈ Ψ w 0 ↔ ∃ g ∈ span Ω (j '' CoreArithmeticAttributeNs D μ y w), (g, b) ∈ matrixLinearDef_1292 φ := fun w b => by
    simp only [h_iff_hyp_28, pow_zero, mul_one, mU, ValuationSubring.valuation_le_one_iff]
  refine ⟨Ψ, matrixLinearDef_184, ⟨(map_ne_zero _).2 a0, fun γ l => (m0 _ _).2 (matrix_linear_iff_lem_996.1 (hγ γ l))⟩, fun w g m => (m0 _ _).2 ⟨j g, subset_span ⟨g, m, rfl⟩, gj g⟩, fun _ w h => ?_, fun w q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 w' d g h => ?_⟩
  · choose G m e' using fun i => (m0 _ _).1 (h i)
    refine matrix_linear_prop_of_card_lem_18 j _ (artin_galois_prop_lem_1352 MatrixLinearSizeNs integralDef_28.tb) (up (φ := φ) (E := M) (fun c b h => ?_) e' polynomial_rings_eq_lem_3548) (fun i => core_arithmetic_prop_lem_1410 (m i)) (by simp)
    obtain ⟨d, rfl⟩ := hF.ge (matrix_linear_iff_lem_996.2 ⟨_, ⟨c, rfl⟩, h⟩)
    exact ⟨_, (IsScalarTower.algebraMap_apply F M S d).symm⟩
  · obtain ⟨G, ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩, e'⟩ := (h_iff_hyp_28 _ _ _).1 h
    have p1 := (mU w _).1 (subset_span ⟨q, witt_subspace_eq_lem_336, rfl⟩)
    have p2 := fun i => (mU w (j q * (j ∘ x) i)).1 (subset_span ⟨_, core_arithmetic_exists_lem_182 i, map_mul _ _ _⟩)
    refine finrank_exists_of_card_abs_lem polynomial_rings_eq_lem_3548 (hV _ (matrix_linear_iff_lem_996.2 ⟨j q ^ d * G, (mU _ _).2 ⟨fun U m => (U.valuation_le_one_iff _).1 ?_, ?_⟩, ?_⟩))
    · exact (matrix_linear_mem_lem_2370 ((U.valuation_le_one_iff _).2 (p1.1 U m)) (fun i => (U.valuation_le_one_iff _).2 ((p2 i).1 U m)) ((mvpoly_poly_eq_lem_1986 U m).trans_eq (one_mul _).symm)).trans_eq (by rw [one_pow, one_mul])
    · rw [pow_add, pow_mul]
      exact matrix_linear_mem_lem_2370 p1.2 (fun i => (p2 i).2) polynomial_rings_eq_lem_4406
    · rw [map_mul, ← map_pow]
      exact mul_mem (gj (q ^ d)) e'
theorem artin_galois_prop_lem_2672 (core_arithmetic_eq_lem_9736 : UniformBounds.IsPolynomialRingsExistsPred90) (abelian_heights_prop_lem_224 : UniformPoints2.C.IsLogHeightFinrankLogExistsPred) (abelian_heights_ne_zero_lem_392 : UniformPoints2.C.IsValIffPred24) (matrix_linear_exists_lem_760 : UniformPoints2.C.IsSubmoduleValAbsExistsPred) (matrix_linear_le_lem_224 : UniformPoints2.C.IsSubmoduleExistsPred114) (artin_galois_eq_lem_5994 : UniformPoints2.C.IsPolynomialRingsNeZeroPred40) (artin_galois_eq_lem_2904 : UniformPoints2.C.IsPolynomialRingsExistsPred360) (convex_measure_eq_lem_7024 : UniformPoints2.C.IsConvexMeasureExistsPred56) (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (matrix_linear_iff_lem_120 : UniformBounds.MvpolyPolyStruct108)
    (val_abs_ne_zero_lem_4 : UniformBounds.IsMatrixLinearExistsPred558) : UniformPoints2.C.IsSurjExistsPred4 := by
  intro k K M _ _ _ _ _ _ _ _ σ _ _ z D y E f top artinGaloisDef_1418 _ μ l F _ _ _ _ matrix_linear_le_lem_842 ge _ artin_galois_mem_lem_526 lw lam W CoreArithmeticNs2152 artin_galois_eq_lem_2998
  classical
  have := submoduleDef_248 k F
  let _ : Algebra ArtinGaloisStruct462 F := ((algebraMap k F).comp (algebraMap ArtinGaloisStruct462 k)).toAlgebra
  have : IsScalarTower ArtinGaloisStruct462 k F := .of_algebraMap_eq fun _ => rfl
  have IsArtinGaloisExistsPred252 : ArtinGaloisNs k F := by
    obtain ⟨_, _, _, _, _, _, _, _, T, -⟩ := artin_galois_eq_lem_2998
    exact T.fg
  have combinatoricsGraphDef_404 := UniformBounds.ArtinGaloisNs.top F artinGaloisDef_1418.fg
  obtain ⟨β, _, s, core_arithmetic_eq_lem_17954⟩ := UniformBounds.CoreArithmeticNs3646.PolynomialRingsStruct100 (matrix_linear_le_lem_842.trans IsArtinGaloisExistsPred252)
  have := Fintype.ofFinite β
  refine ⟨fun mvpoly_poly_ideal_mem_lem_34 => ?_, fun ι κ _ _ b g w m m0 hb hh => ?_⟩
  · let v : Empty → M := Empty.elim
    have : Algebra.IsAlgebraic (Algebra.adjoin F (range v)) M := ⟨fun a => by
      obtain ⟨c, rfl⟩ := mvpoly_poly_ideal_mem_lem_34 a
      exact isAlgebraic_algebraMap (algebraMap F (Algebra.adjoin F (range v)) c)⟩
    obtain ⟨CoreArithmeticNs1746, integralDef_28, -⟩ := (matrixLinearDef_1116 F M combinatoricsGraphDef_404 _ _ (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite F v (by simp))).1
    obtain ⟨S, τ, _, _, _, _, _, _, _, _, ξ, Δ, a, c, h_finite_hyp_72, a0, h_ne_zero_hyp_1596, -, H⟩ := prime_val_lt_lem_2 core_arithmetic_eq_lem_9736 abelian_heights_prop_lem_224 abelian_heights_ne_zero_lem_392 matrix_linear_exists_lem_760 matrixLinearDef_1116 matrix_linear_iff_lem_120 val_abs_ne_zero_lem_4 f top artinGaloisDef_1418 matrix_linear_le_lem_842 ge artin_galois_mem_lem_526 artin_galois_eq_lem_2998 core_arithmetic_eq_lem_17954 integralDef_28
    obtain ⟨Ψ, matrixLinearDef_184, matrixDef_896, -, H, -⟩ := H 0 Fin.elim0
    refine H inferInstance _ fun i => ?_
    obtain ⟨g, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208⟩ := polynomial_rings_nonempty_lem rfl h_finite_hyp_72 mvpoly_poly_ideal_mem_lem_34 h_ne_zero_hyp_1596 CoreArithmeticNs2152 matrixDef_896.1 matrixDef_896.2 i
    exact core_arithmetic_exists_lem_1208 _ (matrixLinearDef_184.ext _ 1 g W 1 lam (lam * W) 0 witt_subspace_eq_lem_336 CoreArithmeticNs2152 rfl 0 (by simp) (by rwa [mul_comm W lam, mul_zero]) matrix_linear_ne_zero_lem_334)
  · obtain ⟨κ', _, v, absMeasurableDef⟩ := UniformBounds.CoreArithmeticNs3646.PolynomialRingsStruct100 combinatoricsGraphDef_404
    have := Fintype.ofFinite κ'
    obtain ⟨CoreArithmeticNs1746, integralDef_28, -⟩ := (matrixLinearDef_1116 F M combinatoricsGraphDef_404 _ _ absMeasurableDef).1
    obtain ⟨S, τ, _, _, _, _, _, _, _, _, ξ, Δ, a, c, h_finite_hyp_72, a0, h_ne_zero_hyp_1596, tr, H⟩ := prime_val_lt_lem_2 core_arithmetic_eq_lem_9736 abelian_heights_prop_lem_224 abelian_heights_ne_zero_lem_392 matrix_linear_exists_lem_760 matrixLinearDef_1116 matrix_linear_iff_lem_120 val_abs_ne_zero_lem_4 f top artinGaloisDef_1418 matrix_linear_le_lem_842 ge artin_galois_mem_lem_526 artin_galois_eq_lem_2998 core_arithmetic_eq_lem_17954 integralDef_28
    obtain ⟨N, x, h_step_hyp_5690⟩ := artin_galois_eq_lem_2904 F M combinatoricsGraphDef_404 κ' v CoreArithmeticNs1746 integralDef_28 ι κ _ b g m (artin_galois_eq_lem_5994 F M combinatoricsGraphDef_404 κ' v CoreArithmeticNs1746 integralDef_28 ι κ _ b g m m0 h_ne_zero_hyp_1596 fun O d j h => ⟨fun π u => by
      rw [mul_pow, ← mul_assoc, mul_right_comm]
      exact tr O d _ _ ((hh O d j h).1 π u), fun q => by
      rw [mul_pow, ← mul_assoc]
      exact tr O d _ _ ((hh O d j h).2 q)⟩)
    obtain ⟨Ψ, matrixLinearDef_184, matrixDef_896, mem, -, H⟩ := H N x
    obtain ⟨d, hd⟩ := matrix_linear_le_lem_224 F M S β τ κ' s ξ v CoreArithmeticNs1746 Δ core_arithmetic_eq_lem_17954 integralDef_28 h_finite_hyp_72 N x Ψ ι κ _ a b g m w lam W matrixLinearDef_184 h_ne_zero_hyp_1596 h_step_hyp_5690 (fun i => mem _ _ (hb i)) ⟨matrixDef_896.1, fun γ h => matrixDef_896.2 γ fun i => (h i).trans (by omega)⟩
    obtain ⟨v1, J₀, -, v2, -⟩ := convex_measure_eq_lem_7024 k K M σ z D y E f top artinGaloisDef_1418 μ l artin_galois_mem_lem_526 lw
    obtain ⟨w₀, q, q0, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := den (U := CoreArithmeticAttributeNs D μ y) (subset_span ⟨0, le_rfl, 1, subset_span fun O _ π _ => UniformBounds.core_arithmetic_eq_zero_lem_680.2 (by simp), by simp⟩) (fun c c' => (v1 c c').2) v2 x Finset.univ
    refine ⟨w₀ * d, fun J => ⟨q ^ d * a ^ (m * J), mul_ne_zero (pow_ne_zero _ q0) (pow_ne_zero _ a0), fun u h => ?_⟩⟩
    rw [mul_assoc (q ^ d)]
    exact H w₀ q witt_subspace_eq_lem_336 (fun i => core_arithmetic_exists_lem_182 i (Finset.mem_univ i)) _ d _ (hd J u h)
end UniformPoints2.MatrixLinearNs2494.C
