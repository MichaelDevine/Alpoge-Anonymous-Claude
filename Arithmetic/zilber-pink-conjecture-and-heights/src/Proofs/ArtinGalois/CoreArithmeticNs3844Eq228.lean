import Proofs.CoreArithmetic.CoreArithmeticNs3844MatrixLinearEq
import Proofs.ArtinGalois.CoreArithmeticNs3844CoreArithmeticLt
set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.CoreArithmeticNs3844
open Matrix Complex MatrixLinearNs2372 MatrixLinearNs2372.CoreArithmeticInjNs MatrixLinearNs2372.CurveReduction OptimalSubvarieties.MatrixLinearNs1842
open MatrixLinearNs2372.ComplexAnalyticNs108 (ArtinGaloisFramesNs coreArithmeticDef_2886)
open MatrixLinearNs2372.CoreArithmeticNs3844 (artin_galois_ne_zero_lem_688)
variable {g r M : ℕ}

section
variable {L Γ : Type} [Field L] [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ)
theorem val_eq_lem_228 (j : L →+* ℂ) : ∃ O : ValuationSubring ℂ, ∀ a, v a ≤ 1 → j a ∈ O ∧ (O.valuation (j a) = 1 ↔ v a = 1) := by
  obtain ⟨O, h, loc⟩ := IsLocalRing.exists_factor_valuationRing (j.comp v.valuationSubring.subtype)
  exact ⟨O, fun a b => ⟨h ⟨a, b⟩, (O.valuation_eq_one_iff ⟨_, h ⟨a, b⟩⟩).symm.trans
    ((isUnit_map_iff ((j.comp v.valuationSubring.subtype).codRestrict O.toSubring h) ⟨a, b⟩).trans
      ((v.valuationSubring.valuation_eq_one_iff ⟨a, b⟩).trans v.isEquiv_valuation_valuationSubring.eq_one_iff_eq_one.symm))⟩⟩

theorem artin_galois_eq_lem_8198 (l : ℕ) : MatrixLinearNs16 l (1 : AbelianHeightsNs14 (g + r) ℤ) :=
  ⟨(submatrix_one _ inj_ne_lem).symm.subst
    (motive := (TensorLiouvilleNs68 32 · 1)) (PolynomialRingsNs244.polynomial_rings_eq_lem_5264 _ _), by rw [transpose_one, one_mul, mul_one]; exact PolynomialRingsNs244.polynomial_rings_eq_lem_5264 _ _,
    fun j => ⟨funext fun i => by simp [Matrix.one_apply, Pi.single_apply, eq_comm], fun i =>
      ⟨0, one_apply_ne ((matrix_linear_eq_lem_9940 g r).injective.ne (a₂ := .inr (.inr j)) (by simp))⟩⟩⟩

theorem artin_galois_prop_lem_2178 (artin_galois_eq_lem_6502 : IsArtinGaloisExistsPred458) (deriv_eq_of_has_deriv_lem : IsValExistsPred10) {l : ℕ} (lw : Lw g M) (M0 : 0 < M) (hl : Odd l) (normDef_18 : ∀ n : ℕ, n ≠ 0 → v n = 1)
    (j : L →+* ℂ) {c₀ : MatrixLinearNs1568 g M} {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) (h0 : OptimalSubvarieties.co M T (none, c₀) ≠ 0) {u : ArtinGaloisFramesNs (g + r) → L}
    (hu : ∀ a, j (u a) = matrix_linear_le_lem_562 l c₀ T a) {x : tensorLiouvilleDef_74 g r M → L} (hx : ∀ c, j (x c) = F.linear_recurrence_le_lem (OptimalSubvarieties.co M) (none, c₀) T c) {σ : L → L}
    {s : ℂ ≃+* ℂ} (hs : ∀ a, s (j a) = j (σ a)) (s1 : s (MatrixLinearNs1842.hasDerivDef_8 M) = MatrixLinearNs1842.hasDerivDef_8 M) (s2 : s (coreArithmeticDef_2886 (2 * l) 1) = coreArithmeticDef_2886 (2 * l) 1)
    (f : ∀ c, σ (x c) = x c) (b : ∀ c, v (x c) ≤ 1) {Q : Finset (tensorLiouvilleDef_74 g r M)} (q : IsAbsProdExistsPred Q) (t : ∀ c ∈ Q, v (x c) = 1)
    (e : ∀ a, MatrixLinearNs2108 l a → v (σ (u a) - u a) < 1) (a : ArtinGaloisFramesNs (g + r)) (ha : MatrixLinearNs2108 l a) : σ (u a) = u a := by
  have convexMeasureDef_642 := hl.pos
  obtain ⟨O, hO⟩ := val_eq_lem_228 v j
  obtain ⟨A, -, k, hk⟩ := artin_galois_eq_lem_6502 g r M lw s c₀ T hT T hT h0 s1 fun c => by rw [← hx, hs, f]
  obtain ⟨p, hk⟩ := hk l _ (by positivity) dvd_rfl
  obtain ⟨d, hd⟩ := lw.1
  have z : (MatrixLinearNs1842.hasDerivDef_8 M ^ k) ^ (M * l) ^ 3 = 1 := by
    have : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [← pow_mul, MatrixLinearNs1842.hasDerivDef_8, core_arithmetic_exists_lem_816, hd]
    exact (congrArg ex (by push_cast; field_simp; ring)).trans (CoreArithmeticNs4000.artin_galois_ne_zero_lem_124 (8 * k * d * l ^ 3))
  have y := normDef_18 (M * l) (by positivity)
  have := (deriv_eq_of_has_deriv_lem g r M l c₀ lw.1 hl T hT _ O 1 _ (by simpa using (hO _ y.le).2.2 y) (core_arithmetic_eq_lem_18904 _ (by positivity) z)
    ⟨fun c => hx c ▸ (hO _ (b c)).1, Q, q, fun c h => hx c ▸ (hO _ (b c)).2.2 (t c h)⟩ (artin_galois_eq_lem_8198 l) (p s2) fun a h => by
      have := hO _ (e a h).le
      rw [one_mulVec, ← hk, ← hu, hs, Valuation.map_sub_swap, ← map_sub]
      exact ((O.valuation_le_one_iff _).2 this.1).lt_of_ne fun x => (e a h).ne (this.2.1 x)).2 ⟨3, z⟩ a ha
  rw [one_mulVec, ← hk, ← hu, hs] at this
  exact (j.injective this).symm
end

theorem artin_galois_lt_lem_108 (artin_galois_eq_lem_6502 : IsArtinGaloisExistsPred458) (deriv_eq_of_has_deriv_lem : IsValExistsPred10) (artin_galois_eq_lem_9628 : IsFinrankExistsPred162) (aut : F.IsArtinGaloisExistsPred448) : IsMvpolyPolyEqPred38 := by
  intro g r M m n lw L _ _ _ I c₀ _ t S X Z T ξ ev N _ Y J 𝒮 Γ ρ G l D C hl ok O matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 core_arithmetic_le_lem_1400 ι ι' ne
  have M0 : 0 < M := (lw.2.1 g (.inl rfl)).elim fun _ h => h.elim fun _ h => h.1.polynomial_rings_prop_lem_952.1
  obtain ⟨c, artin_galois_eq_lem_9628⟩ := artin_galois_eq_lem_9628 g r M m n lw
  obtain ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, -⟩ := artin_galois_eq_lem_9628 L I c₀ _ t S X Z T ξ ev N G l D hl ok
  have al : Algebra.IsAlgebraic (CoreArithmeticNs98 T) L := D.mod.basis.isAlgebraic_field
  have : IsAlgClosure (CoreArithmeticNs98 T) L := ⟨inferInstance, al⟩
  have ext : ∀ ι : G.K l T ξ →ₐ[CoreArithmeticNs98 T] L, ∃ σ : L ≃ₐ[CoreArithmeticNs98 T] L, ∀ b : G.K l T ξ, σ b = ι b := fun ι =>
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
  have linear_recurrence_eq_lem_476 : (2 * N) ^ X ^ c ≠ 0 := pow_ne_zero _ (mul_ne_zero two_ne_zero D.mod.pos.ne')
  have core_arithmetic_ne_zero_lem_572 : ∀ a, MatrixLinearNs2108 l a → T 0 ^ X ^ c * G.U l a ∈ mvpolyPolyDef_588 T ∧ T 0 ^ X ^ c * G.U' l a ∈ mvpolyPolyDef_588 T := fun a h =>
    ⟨val_iff_lem_160 _ _ linear_recurrence_eq_lem_476 (by rw [← mul_assoc]; push_cast; exact (matrix_linear_ne_zero_lem_38 a h _ (.inr le_rfl)).1),
      val_iff_lem_160 _ _ linear_recurrence_eq_lem_476 (by rw [← mul_assoc]; push_cast; exact (matrix_linear_ne_zero_lem_38 a h _ (.inr le_rfl)).2)⟩
  have w : v (T 0 * mvpolyPolyDef_146 T J) = 1 := (core_arithmetic_eq_lem_15176 _).trans ((congrArg _ (fx _ _ (mul_mem (matrix_linear_ne_zero_lem_350 0) (artin_galois_mem_of_mvpoly_poly_lem_90 (CoreArithmeticNs98 T) matrix_linear_ne_zero_lem_350 J)))).trans core_arithmetic_le_lem_1400)
  have polynomial_rings_lt_lem_158 := artin_galois_ne_zero_lem_688 v (le _ (artin_galois_mem_lem_198 T 0)) (le _ (artin_galois_mem_of_mvpoly_poly_lem_90 (mvpolyPolyDef_588 T) (artin_galois_mem_lem_198 T) J)) w
  by_contra! H
  have lt : ∀ e : ℕ, ∀ a ∈ Set.range ξ ∪ Set.range (G.ζ l) ∪ G.U l '' {a | MatrixLinearNs2108 l a} ∪ G.U' l '' {a | MatrixLinearNs2108 l a},
      T 0 ^ e * a ∈ mvpolyPolyDef_588 T → v (σ a - a) < 1 := fun e a h b => by
    have := (le _ (sub_mem (mvpolyPolyMvpolyDef_106 σ _ b) b)).lt_of_ne fun x => H ⟨T 0 ^ e * a, mul_mem (pow_mem
      (IntermediateField.algebraMap_mem _ (⟨T 0, matrix_linear_ne_zero_lem_350 0⟩ : CoreArithmeticNs98 T)) e) (IntermediateField.subset_adjoin _ _ h)⟩ b (by
        rw [← h1, ← h2, ← hσ, ← map_sub, ← core_arithmetic_eq_lem_15176]; exact x)
    rwa [map_mul, map_pow, fx σ _ (matrix_linear_ne_zero_lem_350 0), ← mul_sub, map_mul, map_pow, polynomial_rings_lt_lem_158, one_pow, one_mul] at this
  have h_step_hyp_50782 : ∀ i, σ (ξ i) = ξ i := fun i => by_contra fun e => by
    obtain ⟨b, mvpoly_poly_eq_lem_1986, k, polynomial_rings_eq_lem_4406⟩ := C.sep σ i e
    have x := lt 0 _ (.inl (.inl (.inl ⟨i, rfl⟩))) (mul_mem (pow_mem (artin_galois_mem_lem_198 T 0) 0) (h_mem_hyp_1798 i))
    exact x.ne (artin_galois_ne_zero_lem_688 v x.le (le b mvpoly_poly_eq_lem_1986) (by rw [polynomial_rings_eq_lem_4406, map_pow, w, one_pow]))
  have IsTensorLiouvilleLePred : Countable (CoreArithmeticNs98 T) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans
    (sup_le (sup_le Cardinal.mk_le_aleph0 (Set.countable_range T).le_aleph0) le_rfl))
  have artinGaloisDef_1328 : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (CoreArithmeticNs98 T) L).trans
    (max_le Cardinal.mk_le_aleph0 le_rfl))
  obtain ⟨s, hs⟩ := (aut G.j.fieldRange G.j.rangeRestrictFieldEquiv.symm.injective.countable).1
    (G.j.comp ((σ : L →+* L).comp G.j.rangeRestrictFieldEquiv.symm.toRingHom))
  replace hs : ∀ a, s (G.j a) = G.j (σ a) := fun a => (hs (G.j.rangeRestrictFieldEquiv a)).trans
    (congrArg (fun x => G.j (σ x)) (G.j.rangeRestrictFieldEquiv.symm_apply_apply a))
  obtain ⟨Q, q, u1, core_arithmetic_eq_lem_20322⟩ : ∃ Q, IsAbsProdExistsPred Q ∧ (∀ c ∈ Q, v (ξ (I.u c)) = 1) ∧ ∀ c ∈ Q, v (ξ (I.u' c)) = 1 := by
    classical
    have ty := D.ty
    rcases t with ⟨Q, c₁⟩ | ⟨W, a, c₁⟩
    · have : ∀ (χ : Fin m) (y : tensorLiouvilleDef_74 g r M → Fin m), ξ χ * ∏ c ∈ Q, ξ (y c) = 1 → ∀ c ∈ Q, v (ξ (y c)) = 1 := fun χ y e c h =>
        artin_galois_ne_zero_lem_688 v (le _ (h_mem_hyp_1798 _)) (le _ (mul_mem (h_mem_hyp_1798 χ) (prod_mem (t := Q.erase c) fun c _ => h_mem_hyp_1798 (y c)))) (by
          rw [mul_left_comm, Finset.mul_prod_erase Q (fun c => ξ (y c)) h, e, map_one])
      exact ⟨Q, ty.1, this _ _ ty.2.1, this _ _ ty.2.2.1⟩
    · obtain ⟨-, a0, -, -, e, -, r, ⟨Q, q, d⟩, -⟩ := ty
      obtain ⟨P, -, hP⟩ := D.div
      have z : v (ξ I.z) = 1 := artin_galois_ne_zero_lem_688 v (le _ (h_mem_hyp_1798 _)) (le _ (artin_galois_mem_of_mvpoly_poly_lem_90 (mvpolyPolyDef_588 T) h_mem_hyp_1798 P)) (hP ▸ polynomial_rings_lt_lem_158)
      have : ∀ c ∈ Q, v (ξ (I.u c)) = 1 := fun c h => (pow_eq_one_iff_of_nonneg zero_le' a0.ne').1 (by
        have r := r c (Finset.disjoint_left.1 d h)
        rw [← map_pow, r.1, map_mul, map_pow, z, one_pow, one_mul]
        exact artin_galois_ne_zero_lem_688 v (le _ (h_mem_hyp_1798 _)) (le _ (h_mem_hyp_1798 _)) ((congrArg v r.2).trans v.map_one))
      exact ⟨Q, q, this, fun c h => (congrArg v (e c)).trans (this c h)⟩
  obtain ⟨⟨a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148⟩, ok⟩ := ok
  obtain ⟨IsMvpolyPolyCoeffNeZeroPred, IsMatrixSumEqPred2⟩ := ok l hl
  have h_prime_eq_hyp_10 : ∀ k, σ (G.ζ l k) = G.ζ l k := fun k => by
    have lc : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hl.pos.ne'
    have n0 : 32 * l ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hl.pos.ne')
    have r : G.ζ l k ^ (32 * l ^ 2) = 1 := G.j.injective (by
      rw [map_pow, IsMvpolyPolyCoeffNeZeroPred, map_one, coreArithmeticDef_2886, ← zpow_natCast, ← CoreArithmeticNs4000.polynomial_rings_eq_lem_1718, ← CoreArithmeticNs4000.artin_galois_ne_zero_lem_124 k]
      congr 1; push_cast; field_simp; ring)
    have r1 := core_arithmetic_eq_lem_18904 v n0 r
    have abelianHeightsDef_526 : G.ζ l k ≠ 0 := fun e => by simp [e] at r1
    refine (div_eq_one_iff_eq abelianHeightsDef_526).1 (core_arithmetic_ne_zero_lem_206 v (normDef_18 _ n0) (by rw [div_pow, ← map_pow, r, map_one, div_one]) ?_)
    rw [div_sub_one abelianHeightsDef_526, map_div₀, r1, div_one]
    exact lt 0 _ (.inl (.inl (.inr ⟨k, rfl⟩))) (mul_mem (pow_mem (artin_galois_mem_lem_198 T 0) 0) (artin_galois_mem_lem_1018 (matrix_linear_mem_lem_1776 k)))
  have s1 : s (MatrixLinearNs1842.hasDerivDef_8 M) = MatrixLinearNs1842.hasDerivDef_8 M := polynomial_rings_le_lem_1056 ▸ (hs _).trans (congrArg G.j (h_step_hyp_50782 _))
  have s2 : s (coreArithmeticDef_2886 (2 * l) 1) = coreArithmeticDef_2886 (2 * l) 1 := IsMvpolyPolyCoeffNeZeroPred 1 ▸ (hs _).trans (congrArg G.j (h_prime_eq_hyp_10 1))
  refine ne (IntermediateField.adjoin_algHom_ext _ fun a h => (h1 _).symm.trans (((hσ a).symm.trans (congrArg σ₂ ?_)).trans (h2 _)))
  rcases h with ((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, h, rfl⟩) | ⟨a, h, rfl⟩
  exacts [h_step_hyp_50782 i, h_prime_eq_hyp_10 k, artin_galois_prop_lem_2178 v artin_galois_eq_lem_6502 deriv_eq_of_has_deriv_lem lw M0 hl normDef_18 G.j a1 a3 (fun a => (IsMatrixSumEqPred2 a).1) (fun c => (polynomial_rings_exists_lem_148 c).1) hs s1 s2 (fun _ => h_step_hyp_50782 _)
      (fun _ => le _ (h_mem_hyp_1798 _)) q u1 (fun a h => lt _ _ (.inl (.inr ⟨a, h, rfl⟩)) (core_arithmetic_ne_zero_lem_572 a h).1) a h,
    artin_galois_prop_lem_2178 v artin_galois_eq_lem_6502 deriv_eq_of_has_deriv_lem lw M0 hl normDef_18 G.j a2 polynomial_rings_le_lem_1128 (fun a => (IsMatrixSumEqPred2 a).2) (fun c => (polynomial_rings_exists_lem_148 c).2) hs s1 s2 (fun _ => h_step_hyp_50782 _)
      (fun _ => le _ (h_mem_hyp_1798 _)) q core_arithmetic_eq_lem_20322 (fun a h => lt _ _ (.inr ⟨a, h, rfl⟩) (core_arithmetic_ne_zero_lem_572 a h).2) a h]

end OptimalSubvarieties.CoreArithmeticNs3844
