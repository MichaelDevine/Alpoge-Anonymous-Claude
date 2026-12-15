import Proofs.CoreArithmetic.CoreArithmeticNs1734Mul

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.A
open Matrix PolynomialRingsNs280 PureShimura.L
variable {D : PolynomialRingsNs280} {p : ℕ} {U : MatrixLinearNs1520 D.n}
theorem matrix_linear_mem_lem_2176 {v : IsPolynomialRingsEqPred490 D.n (PolynomialRingsNs402 p)} (h : ∀ q : primeDef_186 p, (fun i => v i q) ∈ convexMeasureDef_686 ℚ_[q.1.1] U) : v ∈ submoduleDef_112 p U := by
  obtain ⟨f, hf⟩ := LinearMap.exists_leftInverse_of_injective U.subtype U.ker_subtype
  have k : ∀ x, LinearMap.toMatrix' (U.subtype ∘ₗ f) *ᵥ x = f x := fun x => LinearMap.toMatrix'_mulVec _ x
  generalize LinearMap.toMatrix' (U.subtype ∘ₗ f) = π at k
  have e : matrix_linear_prop_lem_860 p π *ᵥ v = v := funext fun i => funext fun q => by
    have := submodule_mem_lem_36 (W := ⊥) (π.map Rat.cast - 1) (fun x m => by
      rw [sub_mulVec, matrix_linear_eq_lem_9230, one_mulVec, k, show f x = ⟨x, m⟩ from LinearMap.congr_fun hf ⟨x, m⟩, sub_self]
      exact zero_mem _) _ (h q)
    rw [Submodule.mem_bot, sub_mulVec, one_mulVec, sub_eq_zero] at this
    exact congrFun ((matrix_linear_iff_lem_1164 q (matrix_linear_prop_lem_860 p π) v).trans this) i
  rw [← e, show matrix_linear_prop_lem_860 p π *ᵥ v = ∑ j, v j • coreArithmeticDef_2748 p (π *ᵥ Pi.single j 1) from funext fun i => by
    simp only [mulVec_single_one, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact (dotProduct_comm _ _).trans rfl]
  exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, Set.mem_of_eq_of_mem (k _) (f _).2, rfl⟩)
theorem matrix_linear_mem_lem_1778 {F : Type} [Field F] [CharZero F] (h : D.Sub U) {x : IsPolynomialRingsEqPred490 D.n F} (m : x ∈ convexMeasureDef_686 F U) : ∀ y ∈ convexMeasureDef_686 F U, ad D.L F x *ᵥ y ∈ convexMeasureDef_686 F U :=
  submodule_mem_lem_36 _ fun y u => matrix_eq_lem_1910 (L := D.L) x _ ▸ neg_mem (submodule_mem_lem_36 _ (fun z v => by rw [matrix_eq_lem_1722, matrix_linear_eq_lem_9230]; exact submodule_mem_lem_30 (h y u z v)) x m)
theorem matrix_linear_mem_of_submodule_lem_32 {n : ℕ} {F : Type} [Field F] {A : CoreArithmeticNs1920 n F} {W : Submodule F (IsPolynomialRingsEqPred490 n F)} (h : ∀ x ∈ W, A *ᵥ x ∈ W) (k : ℕ) :
    ∀ x ∈ W, A ^ k *ᵥ x ∈ W := abs_mem_lem_300 h (pow_mem (Algebra.self_mem_adjoin_singleton F A) k)
theorem IsMatrixLinearExistsPred212 (grp : IsMatrixLinearExistsPred648) (sum_eq_lem_2258 : IsCoprimeMemPred4) (wr : IsFinrankNatDegExistsPred4) (submoduleDef_184 : IsSchemesCurvesExistsPred72) (matrix_linear_exists_lem_686 : IsMatrixLinearExistsPred564) (keep : IsMatrixLinearEqPred856) (sum_iff_lem_44 : IsMatrixLinearEqPred1402) (h_step_hyp_21122 : TensorLiouvilleNs180.IsDetSeparableNormNeZeroPred2) : core_arithmetic_le_lem_1384 :=
    fun D C g IsCoreArithmeticExistsPred526 => by
  obtain ⟨c1, -, grp⟩ := grp D C g IsCoreArithmeticExistsPred526
  obtain ⟨c2, -, sum_eq_lem_2258⟩ := sum_eq_lem_2258 D C g IsCoreArithmeticExistsPred526
  refine ⟨c1 + c2 + 3, by omega, fun p hp e eg hc r₀ U t y u γ θ N a 𝔱 x δ f pr h2 ne gen mk IsSubmoduleAbsExistsPred58 cg polynomial_rings_eq_lem_3886 mvpolyPolyDef_720 matrixLinearDef_800 mt tγ linear_recurrence_eq_lem_96 h_step_hyp_32790 h_step_hyp_21206
    ⟨m, θ', m0, h_step_hyp_37228, val_fld_4770⟩ => ?_⟩
  obtain ⟨CoreArithmeticNs3954, G2, -, ArtinGaloisNs678, -⟩ := grp p e eg (by omega)
  obtain ⟨h_mem_hyp_2600, core_arithmetic_eq_lem_20892⟩ := sum_eq_lem_2258 p e eg (by omega)
  have h3 : 3 < p := by omega
  have I := (CoreArithmeticNs3954 e.IsAbsExistsPred234 (.inl (.inr rfl))).2
  have artinGaloisDef_260 := fun g (m : g ∈ MatrixLinearNs806 D p) => (core_arithmetic_eq_lem_20892 g m).1
  obtain ⟨γ', h_step_hyp_50836, l'⟩ := ArtinGaloisNs678 _ _ _ mk
  obtain rfl : γ = γ' := matrix_eq_of_prime_lem_26 hp.out h3 fun M l => norm_le_lem_270.2 fun q =>
    (norm_le_lem_270.1 (IsSubmoduleAbsExistsPred58 M l.1 l.2.2) q).symm.trans (norm_le_lem_270.1 (l' M l.1 l.2.2) q)
  have convex_measure_eq_lem_4552 := matrix_linear_eq_lem_8956 gen.1.2.2 fun a h => matrix_linear_eq_zero_lem_782 (gen.2.2.1 a h)
  have h_eq_hyp_4460 : Commute γ (matrix_linear_prop_lem_860 p θ) := matrix_linear_eq_lem_12422 mvpolyPolyDef_720.2.1 (artinGaloisDef_260 _ h_step_hyp_50836.1) (matrix_linear_eq_of_prime_lem_2 hp.out h3 IsSubmoduleAbsExistsPred58 (sum_iff_lem_44 D C _ y u mk t convex_measure_eq_lem_4552))
  have r := K.core_arithmetic_mem_lem_406 h3 matrixLinearDef_800.1
  have l := K.core_arithmetic_mem_lem_1310 h3 matrixLinearDef_800.1
  have polynomial_rings_eq_lem_3548 := (K.coprime_exists_lem_14 h3 matrixLinearDef_800).1
  let φ := val_lt_lem_128 r l
  have h_inj_hyp_290 : Function.Injective φ := fun z z' h => ((artinGaloisDef_260 a matrixLinearDef_800.1).1.mul_left_cancel ((artinGaloisDef_260 _ polynomial_rings_eq_lem_3548).1.mul_right_cancel h))
  have ta : ∀ g, combinatoricsGraphDef_604 a 𝔱 g ↔ ∀ q, ∀ z ∈ 𝔱, polynomial_rings_prop_lem_284 q (φ g) *ᵥ artinGaloisDef_34 _ z = artinGaloisDef_34 _ z := fun g =>
    ⟨fun h q z m => combinatorics_graph_iff_lem_428.1 ((mulVec_mulVec _ _ _).symm.trans (h z m)) q,
      fun h z m => (mulVec_mulVec _ _ _).trans (combinatorics_graph_iff_lem_428.2 fun q => h q z m)⟩
  have h_mvpoly_poly_hyp_90 : ∀ α g, matrix_linear_prop_lem_860 p α * a = a * g → φ g = matrix_linear_prop_lem_860 p α := fun α g h => (congrArg (· * a⁻¹) h.symm).trans (by
    rw [mul_assoc, r, mul_one])
  have h_step_hyp_28198 : ∀ g ∈ MatrixLinearNs806 D p, φ g ∈ MatrixLinearNs806 D p := fun g m => K.core_arithmetic_mem_lem_1212 (K.core_arithmetic_mem_lem_1212 matrixLinearDef_800.1 m) polynomial_rings_eq_lem_3548
  have φv : ∀ q g v, polynomial_rings_prop_lem_284 q g *ᵥ polynomial_rings_prop_lem_284 q a⁻¹ *ᵥ v = polynomial_rings_prop_lem_284 q a⁻¹ *ᵥ polynomial_rings_prop_lem_284 q (φ g) *ᵥ v := fun q g v => by
    rw [mulVec_mulVec, mulVec_mulVec, ← map_mul, ← map_mul, show φ g = a * g * a⁻¹ from rfl, ← mul_assoc, ← mul_assoc, l, one_mul]
  have lv : ∀ q v, polynomial_rings_prop_lem_284 q a⁻¹ *ᵥ polynomial_rings_prop_lem_284 q a *ᵥ v = v := fun q v => by rw [mulVec_mulVec, ← map_mul, l, map_one, one_mulVec]
  obtain ⟨q₀, rfl⟩ : ∃ q₀ : primeDef_186 p, q₀.1.1 = r₀ := ⟨⟨⟨r₀, pr⟩, ne⟩, rfl⟩
  obtain ⟨i, -, hi⟩ := mvpolyPolyDef_720.mvpoly_poly_eq_lem_28 h_step_hyp_21122 gen.1.1 convex_measure_eq_lem_4552 m0 (A := polynomial_rings_prop_lem_284 q₀ γ ^ f) ((h_eq_hyp_4460.map (polynomial_rings_prop_lem_284 q₀)).pow_left f)
  have h_step_hyp_9316 := h_step_hyp_32790.mul (h_step_hyp_37228.pow i)
  have h_eq_hyp_9594 : φ (γ ^ f * matrix_linear_prop_lem_860 p θ ^ (m * i)) = matrix_linear_prop_lem_860 p (δ * θ' ^ i) := by
    rw [map_mul, pow_mul, map_pow φ _ i, h_mvpoly_poly_hyp_90 _ _ h_step_hyp_21206, h_mvpoly_poly_hyp_90 _ _ val_fld_4770, matrix_eq_lem_1392, matrix_eq_lem_2774]
  generalize δ * θ' ^ i = ρ at h_step_hyp_9316 h_eq_hyp_9594
  have fx : ∀ k, 0 < k → ∀ z, ρ ^ k *ᵥ z = z → ad D.L _ (artinGaloisDef_34 _ (submoduleDef_248 t)) *ᵥ polynomial_rings_prop_lem_284 q₀ a⁻¹ *ᵥ artinGaloisDef_34 _ z = 0 ∧
      polynomial_rings_prop_lem_284 q₀ γ *ᵥ polynomial_rings_prop_lem_284 q₀ a⁻¹ *ᵥ artinGaloisDef_34 _ z = polynomial_rings_prop_lem_284 q₀ a⁻¹ *ᵥ artinGaloisDef_34 _ z := fun k linear_recurrence_eq_lem_476 z h => (hi k linear_recurrence_eq_lem_476 _ (by
    have := φv q₀ ((γ ^ f * matrix_linear_prop_lem_860 p θ ^ (m * i)) ^ k) (artinGaloisDef_34 _ z)
    rw [map_pow φ, h_eq_hyp_9594, ← matrix_eq_lem_2774 ρ, combinatorics_graph_iff_lem_428.1 ((core_arithmetic_eq_lem_22026 _ z).trans (congrArg _ h)) q₀, map_pow, map_mul, map_pow, map_pow] at this
    exact this)).imp_right fun w => card_abs_le_lem_32 h2 (mul_pos linear_recurrence_eq_lem_96 linear_recurrence_eq_lem_476) (core_arithmetic_iff_lem_728 IsSubmoduleAbsExistsPred58 q₀ cg) (by rwa [pow_mul])
  have reg : ∀ k, 0 < k → ∀ z, ρ ^ k *ᵥ z = z → z ∈ 𝔱 := fun k linear_recurrence_eq_lem_476 z h => (mt.2 z).2 fun w v => by
    have s := fx k linear_recurrence_eq_lem_476 w ((h_step_hyp_9316.pow k).2.2 w v)
    have := matrix_linear_eq_zero_of_prime_lem_6 q₀ IsSubmoduleAbsExistsPred58 polynomial_rings_eq_lem_3886 s.1 (fx k linear_recurrence_eq_lem_476 z h).1 s.2 (fx k linear_recurrence_eq_lem_476 z h).2
    rw [← MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 (core_arithmetic_eq_lem_16864 (artinGaloisDef_260 _ polynomial_rings_eq_lem_3548) q₀).2, matrix_eq_lem_1722, matrix_linear_eq_lem_9230, ← mulVec_zero (polynomial_rings_prop_lem_284 q₀ a⁻¹), ← matrix_linear_eq_zero_lem_1692] at this
    exact matrix_linear_eq_zero_lem_578 (mulVec_injective_of_isUnit (core_arithmetic_eq_lem_16864 (artinGaloisDef_260 _ polynomial_rings_eq_lem_3548) q₀).1 this)
  obtain ⟨t₀, m₀, submoduleDef_184⟩ := submoduleDef_184 D 𝔱 x mt
  have core_arithmetic_eq_lem_16174 := fun g (m : g ∈ MatrixLinearNs806 D p) (h : combinatoricsGraphDef_604 a 𝔱 g) q => submoduleDef_184 _ _ (core_arithmetic_eq_lem_16864 (artinGaloisDef_260 _ (h_step_hyp_28198 g m)) q) ((ta g).1 h q)
  have cm : ∀ g ∈ MatrixLinearNs806 D p, ∀ g' ∈ MatrixLinearNs806 D p, combinatoricsGraphDef_604 a 𝔱 g → combinatoricsGraphDef_604 a 𝔱 g' → g * g' = g' * g := fun g m g' m' h h' => h_inj_hyp_290 (polynomial_rings_eq_of_mvpoly_poly_lem_898 fun q => by
    rw [map_mul, map_mul, map_mul, map_mul]
    exact Algebra.commute_of_mem_adjoin_singleton_of_commute (core_arithmetic_eq_lem_16174 g' m' h' q)
      (Algebra.commute_of_mem_adjoin_singleton_of_commute (core_arithmetic_eq_lem_16174 g m h q) (Commute.refl _)).symm)
  have scheme_eq_lem_284 : ∀ g ∈ MatrixLinearNs806 D p, combinatoricsGraphDef_604 a 𝔱 g → g *ᵥ coreArithmeticDef_2748 p (submoduleDef_248 t) = coreArithmeticDef_2748 p (submoduleDef_248 t) := fun g m h => combinatorics_graph_iff_lem_428.2 fun q =>
    mvpolyPolyDef_720.polynomial_rings_exists_lem (core_arithmetic_eq_lem_16864 (artinGaloisDef_260 g m) q) m0 (by
      have := congrArg (polynomial_rings_prop_lem_284 q) (cm g m _ (abs_exists_lem_514 (K.prime_mem_lem_40 mvpolyPolyDef_720.1) _) h ((ta _).2 fun q z v => by
        rw [h_mvpoly_poly_hyp_90 _ _ val_fld_4770]; exact (matrix_linear_eq_lem_9230 _ z).trans (congrArg _ (h_step_hyp_37228.2.2 z v))))
      rwa [map_mul, map_mul, map_pow] at this)
  have core_arithmetic_eq_lem_19620 : ∀ q, ∀ z ∈ 𝔱, polynomial_rings_prop_lem_284 q a⁻¹ *ᵥ artinGaloisDef_34 _ z ∈ convexMeasureDef_686 _ U := fun q z v => by
    rw [← inv_eq_right_inv (A := polynomial_rings_prop_lem_284 q a) (B := polynomial_rings_prop_lem_284 q a⁻¹) (by rw [← map_mul, r, map_one])]
    refine matrix_linear_exists_lem_686 D U y 𝔱 x ρ gen.1 gen.2.2.2.2 mt h_step_hyp_9316 reg _ _ (polynomial_rings_prop_lem_284 q (γ ^ f * matrix_linear_prop_lem_860 p θ ^ (m * i))) (core_arithmetic_eq_lem_16864 (artinGaloisDef_260 a matrixLinearDef_800.1) q) ?_
      (fun z v => ?_) z v
    · rw [← map_mul, show ρ.map Rat.cast = polynomial_rings_prop_lem_284 q (matrix_linear_prop_lem_860 p ρ) from rfl, ← map_mul, ← h_eq_hyp_9594, show φ _ = a * _ * a⁻¹ from rfl, mul_assoc, l,
        mul_one]
    · rw [map_mul, map_pow, map_pow, ← mulVec_mulVec, artin_galois_eq_lem_246 (show polynomial_rings_prop_lem_284 q (matrix_linear_prop_lem_860 p θ) *ᵥ artinGaloisDef_34 _ z = artinGaloisDef_34 _ z from (matrix_linear_eq_lem_9230 θ z).trans
        (congrArg _ (pow_one θ ▸ ((mvpolyPolyDef_720.2.2 1 one_pos).2 z).2 (gen.2.2.1 z v))))]
      exact matrix_linear_mem_of_submodule_lem_32 (matrix_linear_mem_lem_1958 (keep D C _ y u U mk gen.1) IsSubmoduleAbsExistsPred58 q) f _ (submodule_mem_lem_30 v)
  refine ⟨⟨matrixLinearDef_800, ⟨x, mt⟩, fun g n => ⟨⟨fun h => (ta g).2 fun q => (wr D 𝔱 x mt).1 ρ h_step_hyp_9316 reg _ _
    (h_mem_hyp_2600 _ ((I _ ((I _ (matrix_mem_lem_252 matrixLinearDef_800)).2.2 g n)).2.2 _ (matrix_mem_lem_252 (K.coprime_exists_lem_14 h3 matrixLinearDef_800))) q) ?_, fun h => ⟨cm g (G2 n) γ h_step_hyp_50836.1 h tγ,
      matrix_linear_eq_lem_12422 mvpolyPolyDef_720.2.1 (artinGaloisDef_260 g (G2 n)) (scheme_eq_lem_284 g (G2 n) h)⟩⟩, fun g' m' => cm g (G2 n) g' (G2 m')⟩⟩,
    fun z v => matrix_linear_mem_lem_2176 fun q => matrix_linear_iff_lem_1164 q _ _ ▸ core_arithmetic_eq_lem_19620 q z v, fun g m h => ⟨scheme_eq_lem_284 g (G2 m) h, fun z v => matrix_linear_mem_lem_2176 fun q => ?_⟩⟩
  · have := (((Commute.pow_right h.1 f).mul_right (Commute.pow_right h.2 (m * i))).map φ).map (polynomial_rings_prop_lem_284 q)
    rwa [h_eq_hyp_9594] at this
  rw [matrix_linear_iff_lem_1164, ← lv q fun i => coreArithmeticDef_2748 p z i q, φv]
  exact abs_mem_lem_300 (W := (convexMeasureDef_686 _ U).comap (polynomial_rings_prop_lem_284 q a⁻¹).mulVecLin) (fun x w => show polynomial_rings_prop_lem_284 q a⁻¹ *ᵥ _ ∈ convexMeasureDef_686 _ U by
    rw [MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 (core_arithmetic_eq_lem_16864 (artinGaloisDef_260 _ polynomial_rings_eq_lem_3548) q).2]; exact matrix_linear_mem_lem_1778 gen.1.2.1 (core_arithmetic_eq_lem_19620 q t₀ m₀) _ w) (core_arithmetic_eq_lem_16174 g (G2 m) h q) _
      (show polynomial_rings_prop_lem_284 q a⁻¹ *ᵥ _ ∈ convexMeasureDef_686 _ U by rw [lv]; exact submodule_mem_lem_30 v)

end PureShimura.CoreArithmeticNs1734.A
