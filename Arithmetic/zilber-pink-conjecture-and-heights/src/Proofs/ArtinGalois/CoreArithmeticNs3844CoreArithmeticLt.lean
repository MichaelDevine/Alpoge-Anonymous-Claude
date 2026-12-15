import Proofs.PolynomialRings.ComplexAnalyticNs108PolynomialRingsStruct336
import Proofs.PolynomialRings.MatrixLinearNs2372MatrixLinearExists
import Proofs.CoreArithmetic.CoreArithmeticInjNsValAbsNeZero
import Proofs.ArtinGalois.CurveReductionValIff282
import Proofs.ComplexAnalytic.CoreArithmeticNs4000ArtinGaloisEq
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.CoreArithmeticNs3844
open Matrix Complex MatrixLinearNs2372.ComplexAnalyticNs108 MatrixLinearNs2372.CoreArithmeticInjNs MatrixLinearNs2372.CurveReduction
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

section
variable {L Γ : Type} [Field L] [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) {ζ : ℤ → L} {u : ArtinGaloisFramesNs g → L}

theorem core_arithmetic_lt_lem_76 (l : ℕ) (hl : Odd l) (S : WittSubspaceNs1120 (2 * l) ζ u) (H : PolynomialRingsNs300 (2 * l) u) (normDef_18 : ∀ n : ℕ, n ≠ 0 → v n = 1) (P : MatrixLinearNs120 l ζ)
    (G : CoreArithmeticNs3170 v l u) {A : AbelianHeightsNs14 g ℤ} (hA : TensorLiouvilleNs68 32 A 1) {κ : L} {n : ℕ} (n0 : n ≠ 0) (hκ : κ ^ n = 1)
    (e : ∀ a, v (κ * u (A *ᵥ a) - u a) < 1) (a : ArtinGaloisFramesNs g) : κ * u (A *ᵥ a) = u a := by
  have h2 : v 2 = 1 := by simpa using normDef_18 2 two_ne_zero
  have convexMeasureDef_642 : l ≠ 0 := hl.pos.ne'
  have c := polynomial_rings_prop_lem_1586 v l hl S H h2 (normDef_18 l convexMeasureDef_642) P G (PolynomialRingsNs244.polynomial_rings_eq_lem_5264 32 1) hA (core_arithmetic_eq_lem_18904 v n0 hκ).le fun a => by
    rw [one_mulVec, v.map_sub_swap]; exact e a
  have core_arithmetic_eq_of_prime_lem_4 : IsCoprime ((32 : ℕ) : ℤ) (l : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_two_left.2 hl).pow_left 5)
  choose B hB using fun i j => core_arithmetic_eq_of_prime_lem_4.mul_dvd (hA i j) (PolynomialRingsNs244.polynomial_rings_eq_lem_6244 c i j)
  have b : (4 * (2 * l) * 4 : ℤ) • of B = A - 1 := Matrix.ext fun i j => by
    rw [hB, Matrix.smul_apply, of_apply, smul_eq_mul]; push_cast; ring
  have p : ∀ a, u (A *ᵥ a) = ζ (32 * l * coreArithmeticDef_62 (of B *ᵥ a) a) * u a := fun a => by
    have : A *ᵥ a = a + (4 * (2 * l) : ℤ) • (4 : ℤ) • of B *ᵥ a := by
      rw [smul_smul, ← smul_mulVec, b, sub_mulVec, one_mulVec]; abel
    rw [this, core_arithmetic_eq_lem_23608 S, coreArithmeticDef_62, coreArithmeticDef_62, smul_dotProduct, smul_eq_mul]
    congr 2; ring
  obtain ⟨-, m, hm⟩ := abelian_heights_prop_of_norm_lem v S H (Int.natCast_ne_zero.2 convexMeasureDef_642) h2 G a
  have x := e (a + (2 * l : ℤ) • m)
  rw [p, ← mul_assoc, ← sub_one_mul, map_mul, hm, mul_one, matrix_linear_eq_lem_12598 S (b := 32 * l * coreArithmeticDef_62 (of B *ᵥ a) a)
    (2 * coreArithmeticDef_62 (of B *ᵥ a) m + 2 * coreArithmeticDef_62 (of B *ᵥ m) a + 4 * l * coreArithmeticDef_62 (of B *ᵥ m) m) (by
      simp only [coreArithmeticDef_62, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring)] at x
  rw [p, ← mul_assoc, core_arithmetic_ne_zero_lem_206 v (normDef_18 (n * (8 * (2 * l : ℤ).natAbs ^ 2))
    (mul_ne_zero n0 (mul_ne_zero (by norm_num) (pow_ne_zero 2 (by omega)))))
    (by rw [mul_pow, pow_mul, hκ, one_pow, pow_mul', core_arithmetic_ne_zero_lem_2 S, one_pow, one_mul]) x, one_mul]

theorem artin_galois_ne_zero_lem_688 {a b : L} (ha : v a ≤ 1) (hb : v b ≤ 1) (h : v (a * b) = 1) : v a = 1 :=
  le_antisymm ha (h.ge.trans ((map_mul v a b).trans_le (mul_le_of_le_one_right' hb)))

theorem artin_galois_prop_lem_2178 (artin_galois_eq_lem_6502 : IsPolynomialRingsExistsPred170) (sys : IsCoreArithmeticLtPred76) {M l : ℕ} (lv : ConvexMeasureSitesNs g M) (hl : Odd l) (normDef_18 : ∀ n : ℕ, n ≠ 0 → v n = 1) (j : L →+* ℂ)
    {c₀ : MatrixLinearNs1568 g M} {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) (h0 : matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀ ≠ 0) (hζ : ∀ k, j (ζ k) = coreArithmeticDef_2886 (2 * l) k)
    (hu : ∀ a, j (u a) = subsetEqualIndicator l c₀ τ a) {x : MatrixLinearNs1568 g M → L} (hx : ∀ c, j (x c) = artin_galois_eq_lem_56 M c₀ τ c) {ω : L}
    (hω : j ω = ex (1 / (8 * M ^ 2))) {σ : L → L} {s : ℂ ≃+* ℂ} (hs : ∀ a, s (j a) = j (σ a)) (f1 : σ ω = ω)
    (f2 : ∀ c, σ (x c) = x c) (b : ∀ a, v (u a) ≤ 1) {T : Finset (MatrixLinearNs1568 g M)} (q : IsCardExistsPred94 T) (t : ∀ c ∈ T, v (x c) = 1)
    (e : ∀ a, v (σ (u a) - u a) < 1) (a : ArtinGaloisFramesNs g) : σ (u a) = u a := by
  have convexMeasureDef_642 := hl.pos
  have M0 : 0 < M := lv.2.1.elim fun _ h => h.1.1
  have lc : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 convexMeasureDef_642.ne'
  have abelianHeightsDef_240 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  obtain ⟨A, mk, c, k, hk⟩ := artin_galois_eq_lem_6502 g M lv s c₀ τ hτ τ hτ h0 (by rw [← hω, hs, f1]) fun c => by rw [← hx, hs, f2]
  have MatrixLinearNs996 : 0 < 32 * l ^ 2 * (2 * M) := by positivity
  have r : ∀ a, σ (u a) = ω ^ k * u (A (32 * l ^ 2 * (2 * M)) *ᵥ a) := fun a => j.injective (by
    rw [← hs, map_mul, map_pow, hu, hu, hω, hk l _ MatrixLinearNs996 (dvd_mul_right _ _)])
  have S := sys g (2 * l) (by omega) τ hτ
  rw [Nat.cast_mul, Nat.cast_ofNat] at S
  simp only [r] at e ⊢
  refine core_arithmetic_lt_lem_76 (ζ := ζ) v l hl (matrix_linear_prop_of_inj_lem_34 j j.injective ?_) (fun a => (S.2 a).imp fun m h z => ?_) normDef_18 (fun n h => ?_)
    (fun c => ⟨b _, ?_⟩) (PolynomialRingsNs244.matrix_linear_eq_lem_9064 (mul_dvd_mul_left 2 lv.1)
      (PolynomialRingsNs244.polynomial_rings_dvd_lem_58 (PolynomialRingsNs244.polynomial_rings_eq_lem_6244 (mk.core_arithmetic_ne_zero_lem_468 _ _ MatrixLinearNs996 (dvd_mul_left _ _))) c)) (n := 8 * M ^ 2) (by positivity)
    (j.injective ?_) e a
  · simpa only [hζ, hu, subsetEqualIndicator, div_eq_inv_mul] using matrix_linear_eq_lem_6698 S.1 (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀)⁻¹
  · exact div_ne_zero h h0 ((hu _).symm.trans ((congrArg j z).trans j.map_zero))
  · obtain ⟨r, hr⟩ := CoreArithmeticNs4000.complex_analytic_eq_lem_138 ((hζ _).symm.trans ((congrArg j h).trans j.map_one))
    refine ⟨r, Int.cast_injective (α := ℂ) (mul_left_cancel₀ lc ?_)⟩
    push_cast at hr ⊢
    rw [div_eq_iff (by simpa using lc)] at hr
    linear_combination hr / 32
  · obtain ⟨c', h, cl⟩ := q.2 c
    choose m hm using cl
    refine ⟨m, (congrArg v (j.injective ?_)).trans (t c' h)⟩
    rw [hu, hx, subsetEqualIndicator, artin_galois_eq_lem_56, coreArithmeticDef_854, matrix_linear_eq_zero_of_mvpoly_poly_lem_124]
    congr 2
    funext i
    have := congrArg (Int.cast : ℤ → ℚ) (hm i)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast at this ⊢
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-(l : ℚ)) * this
  · rw [← pow_mul, map_pow, hω, map_one, ← zpow_natCast, ← CoreArithmeticNs4000.polynomial_rings_eq_lem_1718]
    exact (congrArg ex (by push_cast; field_simp)).trans (CoreArithmeticNs4000.artin_galois_ne_zero_lem_124 k)
end

theorem artin_galois_lt_lem_580 (artin_galois_eq_lem_6502 : IsPolynomialRingsExistsPred170) (sys : IsCoreArithmeticLtPred76) (artin_galois_eq_lem_9628 : IsPolynomialRingsExistsPred418) (aut : F.IsArtinGaloisExistsPred448) : IsMvpolyPolyPrimeEqPred2 := by
  intro g M m n lv L _ _ _ I c₀ t τ τ' S X Z T ξ ev N Y J 𝒮 Γ ρ l G D C _ hl ok O matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 core_arithmetic_le_lem_1400 ι ι' ne
  have M0 : 0 < M := lv.2.1.elim fun _ h => h.1.1
  obtain ⟨c, artin_galois_eq_lem_9628⟩ := artin_galois_eq_lem_9628 g M m n lv.1 M0
  obtain ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, -⟩ := artin_galois_eq_lem_9628 L I c₀ S X Z T ξ ev N l G D.mod D.two hl ok
  have al : Algebra.IsAlgebraic (CoreArithmeticNs98 T) L := D.mod.basis.isAlgebraic_field
  have : IsAlgClosure (CoreArithmeticNs98 T) L := ⟨inferInstance, al⟩
  have ext : ∀ ι : G.K T ξ →ₐ[CoreArithmeticNs98 T] L, ∃ σ : L ≃ₐ[CoreArithmeticNs98 T] L, ∀ b : G.K T ξ, σ b = ι b := fun ι =>
    ⟨.ofBijective (ι.liftNormal L) (Algebra.IsAlgebraic.algHom_bijective _), ι.liftNormal_commutes L⟩
  obtain ⟨σ₁, h1⟩ := ext ι
  obtain ⟨σ₂, h2⟩ := ext ι'
  have matrix_linear_ne_zero_lem_350 : ∀ i, T i ∈ CoreArithmeticNs98 T := fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  have fx : ∀ σ : L ≃ₐ[CoreArithmeticNs98 T] L, ∀ a ∈ CoreArithmeticNs98 T, σ a = a := fun σ a h => σ.commutes ⟨a, h⟩
  have mvpolyPolyMvpolyDef_106 : ∀ σ : L ≃ₐ[CoreArithmeticNs98 T] L, ∀ a ∈ mvpolyPolyDef_588 T, σ a ∈ mvpolyPolyDef_588 T := fun σ a => abs_lt_lem_94 (σ : L →+* L) fun i => fx σ _ (matrix_linear_ne_zero_lem_350 i)
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ : ∃ v : Valuation L O.ValueGroup, ∀ a, v a = O.valuation (σ₂ a) := ⟨O.valuation.comap (σ₂ : L →+* L), fun _ => rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : L ≃ₐ[CoreArithmeticNs98 T] L, ∀ a, σ₂ (σ a) = σ₁ a := ⟨σ₁.trans σ₂.symm, fun a => σ₂.apply_symm_apply _⟩
  have le : ∀ a ∈ mvpolyPolyDef_588 T, v a ≤ 1 := fun a h => (core_arithmetic_eq_lem_15176 a).trans_le ((O.valuation_le_one_iff _).2 (artin_galois_mem_lem_256.1 (mvpolyPolyMvpolyDef_106 σ₂ a h) O matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078))
  have val_iff_lem_160 : ∀ (k : ℕ) (a : L), k ≠ 0 → k * a ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T → a ∈ mvpolyPolyDef_588 T := fun k a linear_recurrence_eq_lem_476 h => by
    have := mul_mem (mvpoly_poly_mem_lem_24 T (k : ℚ)⁻¹) (artin_galois_mem_lem_1018 h)
    rwa [Rat.cast_inv, Rat.cast_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 linear_recurrence_eq_lem_476)] at this
  have normDef_18 : ∀ k : ℕ, k ≠ 0 → v k = 1 := fun k linear_recurrence_eq_lem_476 => artin_galois_ne_zero_lem_688 v (abs_ne_zero_lem_220 v k) (le _ (mvpoly_poly_mem_lem_24 T (k : ℚ)⁻¹)) (by
    rw [Rat.cast_inv, Rat.cast_natCast, mul_inv_cancel₀ (Nat.cast_ne_zero.2 linear_recurrence_eq_lem_476), map_one])
  have h_mem_hyp_1798 : ∀ i, ξ i ∈ mvpolyPolyDef_588 T := fun i => val_iff_lem_160 N _ D.mod.pos.ne' (D.mod.hs i).1
  have linear_recurrence_eq_lem_476 : 2 ^ g * N ≠ 0 := mul_ne_zero (by positivity) D.mod.pos.ne'
  have core_arithmetic_ne_zero_lem_572 : ∀ a, G.U a ∈ mvpolyPolyDef_588 T ∧ G.U' a ∈ mvpolyPolyDef_588 T := fun a =>
    ⟨val_iff_lem_160 _ _ linear_recurrence_eq_lem_476 (by push_cast; exact (matrix_linear_ne_zero_lem_38 a).1), val_iff_lem_160 _ _ linear_recurrence_eq_lem_476 (by push_cast; exact (matrix_linear_ne_zero_lem_38 a).2)⟩
  have w : v (T 0 * mvpolyPolyDef_146 T J) = 1 := (core_arithmetic_eq_lem_15176 _).trans ((congrArg _ (fx _ _ (mul_mem (matrix_linear_ne_zero_lem_350 0) (artin_galois_mem_of_mvpoly_poly_lem_90 (CoreArithmeticNs98 T) matrix_linear_ne_zero_lem_350 J)))).trans core_arithmetic_le_lem_1400)
  by_contra! H
  have lt : ∀ a ∈ Set.range ξ ∪ Set.range G.ζ ∪ Set.range G.U ∪ Set.range G.U', a ∈ mvpolyPolyDef_588 T → v (σ a - a) < 1 := fun a h b =>
    (le _ (sub_mem (mvpolyPolyMvpolyDef_106 σ a b) b)).lt_of_ne fun e => H ⟨a, IntermediateField.subset_adjoin _ _ h⟩ b (by
      rw [← h1, ← h2, ← hσ, ← map_sub, ← core_arithmetic_eq_lem_15176]; exact e)
  have h_step_hyp_50782 : ∀ i, σ (ξ i) = ξ i := fun i => by_contra fun e => by
    obtain ⟨b, mvpoly_poly_eq_lem_1986, k, polynomial_rings_eq_lem_4406⟩ := C.sep σ i e
    have x := lt _ (.inl (.inl (.inl ⟨i, rfl⟩))) (h_mem_hyp_1798 i)
    exact x.ne (artin_galois_ne_zero_lem_688 v x.le (le b mvpoly_poly_eq_lem_1986) (by rw [polynomial_rings_eq_lem_4406, map_pow, w, one_pow]))
  have IsTensorLiouvilleLePred : Countable (CoreArithmeticNs98 T) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans
    (sup_le (sup_le Cardinal.mk_le_aleph0 (Set.countable_range T).le_aleph0) le_rfl))
  have artinGaloisDef_1328 : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (CoreArithmeticNs98 T) L).trans
    (max_le Cardinal.mk_le_aleph0 le_rfl))
  obtain ⟨s, hs⟩ := (aut G.j.fieldRange G.j.rangeRestrictFieldEquiv.symm.injective.countable).1
    (G.j.comp ((σ : L →+* L).comp G.j.rangeRestrictFieldEquiv.symm.toRingHom))
  replace hs : ∀ a, s (G.j a) = G.j (σ a) := fun a => (hs (G.j.rangeRestrictFieldEquiv a)).trans
    (congrArg (fun x => G.j (σ x)) (G.j.rangeRestrictFieldEquiv.symm_apply_apply a))
  obtain ⟨Q, q, u1, core_arithmetic_eq_lem_20322⟩ : ∃ Q, IsCardExistsPred94 Q ∧ (∀ c ∈ Q, v (ξ (I.u c)) = 1) ∧ ∀ c ∈ Q, v (ξ (I.u' c)) = 1 := by
    classical
    have ty := D.ty
    rcases t with ⟨Q, c₁⟩ | ⟨W, a, c₁⟩
    · have : ∀ (χ : Fin m) (y : MatrixLinearNs1568 g M → Fin m), ξ χ * ∏ c ∈ Q, ξ (y c) = 1 → ∀ c ∈ Q, v (ξ (y c)) = 1 := fun χ y e c h =>
        artin_galois_ne_zero_lem_688 v (le _ (h_mem_hyp_1798 _)) (le _ (mul_mem (h_mem_hyp_1798 χ) (prod_mem (t := Q.erase c) fun c _ => h_mem_hyp_1798 (y c)))) (by
          rw [mul_left_comm, Finset.mul_prod_erase Q (fun c => ξ (y c)) h, e, map_one])
      exact ⟨Q, ty.1, this _ _ ty.2.1, this _ _ ty.2.2.1⟩
    · obtain ⟨-, a0, -, -, e, -, r, ⟨Q, q, d⟩, -⟩ := ty
      obtain ⟨P, -, hP⟩ := D.div
      have z : v (ξ I.z) = 1 := artin_galois_ne_zero_lem_688 v (le _ (h_mem_hyp_1798 _)) (le _ (artin_galois_mem_of_mvpoly_poly_lem_90 (mvpolyPolyDef_588 T) h_mem_hyp_1798 P))
        (hP ▸ artin_galois_ne_zero_lem_688 v (le _ (artin_galois_mem_lem_198 T 0)) (le _ (artin_galois_mem_of_mvpoly_poly_lem_90 (mvpolyPolyDef_588 T) (artin_galois_mem_lem_198 T) J)) w)
      have : ∀ c ∈ Q, v (ξ (I.u c)) = 1 := fun c h => (pow_eq_one_iff_of_nonneg zero_le' a0.ne').1 (by
        have r := r c (Finset.disjoint_left.1 d h)
        rw [← map_pow, r.1, map_mul, map_pow, z, one_pow, one_mul]
        exact artin_galois_ne_zero_lem_688 v (le _ (h_mem_hyp_1798 _)) (le _ (h_mem_hyp_1798 _)) ((congrArg v r.2).trans v.map_one))
      exact ⟨Q, q, this, fun c h => (congrArg v (e c)).trans (this c h)⟩
  obtain ⟨a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148⟩ := ok.loc
  refine ne (IntermediateField.adjoin_algHom_ext _ fun a h => (h1 _).symm.trans (((hσ a).symm.trans (congrArg σ₂ ?_)).trans (h2 _)))
  rcases h with ((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, rfl⟩) | ⟨a, rfl⟩
  · exact h_step_hyp_50782 i
  · have lc : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hl.pos.ne'
    have n0 : 32 * l ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hl.pos.ne')
    have r : G.ζ k ^ (32 * l ^ 2) = 1 := G.j.injective (by
      rw [map_pow, ok.root, map_one, coreArithmeticDef_2886, ← zpow_natCast, ← CoreArithmeticNs4000.polynomial_rings_eq_lem_1718, ← CoreArithmeticNs4000.artin_galois_ne_zero_lem_124 k]
      congr 1; push_cast; field_simp; ring)
    have r1 := core_arithmetic_eq_lem_18904 v n0 r
    have abelianHeightsDef_526 : G.ζ k ≠ 0 := fun e => by simp [e] at r1
    refine (div_eq_one_iff_eq abelianHeightsDef_526).1 (core_arithmetic_ne_zero_lem_206 v (normDef_18 _ n0) (by rw [div_pow, ← map_pow, r, map_one, div_one]) ?_)
    rw [div_sub_one abelianHeightsDef_526, map_div₀, r1, div_one]
    exact lt _ (.inl (.inl (.inr ⟨k, rfl⟩))) (artin_galois_mem_lem_1018 (matrix_linear_mem_lem_1776 k))
  · exact artin_galois_prop_lem_2178 v artin_galois_eq_lem_6502 sys lv hl normDef_18 G.j a1 a3 ok.root (fun a => (ok.sys a).1) (fun c => (polynomial_rings_exists_lem_148 c).1) polynomial_rings_le_lem_1056 hs (h_step_hyp_50782 _) (fun _ => h_step_hyp_50782 _)
      (fun a => le _ (core_arithmetic_ne_zero_lem_572 a).1) q u1 (fun a => lt _ (.inl (.inr ⟨a, rfl⟩)) (core_arithmetic_ne_zero_lem_572 a).1) a
  · exact artin_galois_prop_lem_2178 v artin_galois_eq_lem_6502 sys lv hl normDef_18 G.j a2 polynomial_rings_le_lem_1128 ok.root (fun a => (ok.sys a).2) (fun c => (polynomial_rings_exists_lem_148 c).2) polynomial_rings_le_lem_1056 hs (h_step_hyp_50782 _) (fun _ => h_step_hyp_50782 _)
      (fun a => le _ (core_arithmetic_ne_zero_lem_572 a).2) q core_arithmetic_eq_lem_20322 (fun a => lt _ (.inr ⟨a, rfl⟩) (core_arithmetic_ne_zero_lem_572 a).2) a

end MatrixLinearNs2372.CoreArithmeticNs3844
