import Proofs.CombinatoricsGraph.ArtinGaloisNs210CombinatoricsGraphEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.E.ArtinGaloisNs210
open Polynomial NumberField Module
open W (CombinatoricsGraphNs186)

theorem matrix_linear_exists_lem_750 {x : ℂ} (h : IsAlgebraic ℚ x) : ∃ (m : ℤ) (c : ℕ), m ≠ 0 ∧ CombinatoricsGraphNs186 c (m * x) := by
  obtain ⟨m, m0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h).exists_integral_multiple
  rw [zsmul_eq_mul] at i
  obtain ⟨C, hC⟩ := (((minpoly ℤ (m * x)).rootSet_finite ℂ).image norm).bddAbove
  refine ⟨m, ⌈C⌉₊, m0, i, fun σ => (hC ⟨_, (mem_rootSet_of_ne (minpoly.ne_zero i)).2 ?_, rfl⟩).trans ?_⟩
  · exact (aeval_algHom_apply σ.toRingHom.toIntAlgHom _ _).trans (by rw [minpoly.aeval, map_zero])
  · linarith [Nat.le_ceil C, Real.add_one_le_exp (⌈C⌉₊ : ℝ)]

theorem submodule_mem_lem_2 {G : Set ℂ} {B : ℝ} (constantZero : 0 ≤ B) (h : ∀ x ∈ G, CombinatoricsGraphNs186 B x) [FiniteDimensional ℚ (IntermediateField.adjoin ℚ G)] :
    Submodule.span ℚ {x : IntermediateField.adjoin ℚ G | CombinatoricsGraphNs186 (finrank ℚ (IntermediateField.adjoin ℚ G) * B) x} = ⊤ := by
  obtain ⟨V, hV⟩ : ∃ V : ℕ → Submodule ℚ (IntermediateField.adjoin ℚ G), ∀ j, V j = Submodule.span ℚ {x | CombinatoricsGraphNs186 (j * B) x.1} :=
    ⟨_, fun _ => rfl⟩
  have mvpolyPolyDef_182 : Monotone V := fun i j l => by
    rw [hV, hV]
    exact Submodule.span_mono fun x a => W.MatrixLinearNs852.mono a (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) constantZero)
  obtain ⟨j, hj, e⟩ : ∃ j ≤ finrank ℚ (IntermediateField.adjoin ℚ G), V (j + 1) ≤ V j := by
    by_contra n
    push Not at n
    have k : ∀ j ≤ finrank ℚ (IntermediateField.adjoin ℚ G) + 1, j ≤ finrank ℚ (V j) := fun j => by
      induction j with
      | zero => exact fun _ => Nat.zero_le _
      | succ j ih => exact fun l => (ih (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt
          (lt_of_le_not_ge (mvpolyPolyDef_182 j.le_succ) (n j (by omega))))
    exact absurd ((k _ le_rfl).trans (Submodule.finrank_le _)) (by omega)
  let A : Subalgebra ℚ (IntermediateField.adjoin ℚ G) :=
    { carrier := {a | ∀ v ∈ V j, a * v ∈ V j}
      mul_mem' := fun a b v m => (mul_assoc _ _ v).symm ▸ a _ (b v m)
      add_mem' := fun a b v m => (add_mul _ _ v).symm ▸ add_mem (a v m) (b v m)
      algebraMap_mem' := fun r v m => Algebra.smul_def r v ▸ (V j).smul_mem r m }
  have k : ∀ x (m : x ∈ IntermediateField.adjoin ℚ G), (⟨x, m⟩ : IntermediateField.adjoin ℚ G) ∈ A := fun x m => by
    induction m using IntermediateField.adjoin_induction with
    | mem x hx =>
      intro v m
      rw [hV] at m
      refine e ((Submodule.span_le (p := (V (j + 1)).comap (LinearMap.mulLeft ℚ _))).2 (fun w a => ?_) m)
      rw [hV]
      exact Submodule.subset_span (W.MatrixLinearNs852.mono (W.MatrixLinearNs852.mul (h x hx) a) (by push_cast; linarith))
    | algebraMap x => exact A.algebraMap_mem x
    | add x y _ _ a b => exact A.add_mem a b
    | inv x hx a => exact A.inv_mem_of_algebraic (x := ⟨_, a⟩) (IsAlgebraic.of_finite ℚ _)
    | mul x y _ _ a b => exact A.mul_mem a b
  rw [← hV]
  refine eq_top_iff.2 fun x _ => mvpolyPolyDef_182 hj ?_
  have := k x.1 x.2 1 (by rw [hV]; exact Submodule.subset_span (W.MatrixLinearNs852.mono W.MatrixLinearNs852.mvpoly_poly_eq_lem (by positivity)))
  rwa [mul_one] at this

theorem discr_finrank_le_of_submodule_abs_lem {k : AlgClosureLoc10} [NumberField k] {B : ℝ} (h : Submodule.span ℚ {x : k | CombinatoricsGraphNs186 B x} = ⊤) :
    Real.log |(discr k : ℝ)| ≤ 2 * (finrank ℚ k * (B + finrank ℚ k)) := by
  classical
  obtain ⟨t, core_arithmetic_eq_lem_17954, sp, li⟩ := exists_linearIndependent ℚ {x : k | CombinatoricsGraphNs186 B x}
  let b₀ := Basis.mk li (by rw [Subtype.range_coe, sp, h])
  obtain ⟨b, hb⟩ : ∃ b : Basis (Free.ChooseBasisIndex ℤ (𝓞 k)) ℚ k, ∀ i, CombinatoricsGraphNs186 B (b i) :=
    ⟨b₀.reindex (b₀.indexEquiv (integralBasis k)), fun i => by rw [Basis.reindex_apply, Basis.mk_apply]; exact core_arithmetic_eq_lem_17954 (Subtype.prop _)⟩
  have c := finrank_eq_card_basis b
  obtain ⟨e⟩ : Nonempty (Free.ChooseBasisIndex ℤ (𝓞 k) ≃ (k →ₐ[ℚ] ℂ)) := Fintype.card_eq.1 (by rw [AlgHom.card, c])
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 (IsIntegral.det (R := ℤ) (M := (integralBasis k).toMatrix b) fun i j => by
    have := integralBasis_repr_apply k ⟨b j, (isIntegral_algebraMap_iff (R := ℤ) (A := k) (B := ℂ)).1 (hb j).1⟩ i
    exact (show (integralBasis k).toMatrix b i j = _ from this).symm ▸ isIntegral_algebraMap)
  have e1 := Algebra.discr_of_matrix_vecMul (integralBasis k) ((integralBasis k).toMatrix b)
  rw [Basis.toMatrix_map_vecMul, ← coe_discr, ← hz] at e1
  have z0 : z ≠ 0 := by
    rintro rfl
    exact Algebra.discr_not_zero_of_basis ℚ b (by simpa using e1)
  have e2 := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ b e
  have f := (Fintype.equivFinOfCardEq c.symm).symm
  have h2 := (W.MatrixLinearNs852.pow (W.MatrixLinearNs852.det ((Algebra.embeddingsMatrixReindex ℚ ℂ b e).submatrix f f) fun i j =>
    combinatorics_graph_eq_lem_2900 (b (f i)).2 (hb _) (e (f j)).toRingHom) 2).2 (RingEquiv.refl ℂ)
  rw [Matrix.det_submatrix_equiv_self, ← e2, e1] at h2
  refine (Real.log_le_iff_le_exp (abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero k)))).2 (le_trans ?_ h2)
  have : (1 : ℝ) ≤ (z : ℝ) ^ 2 := by exact_mod_cast (one_le_sq_iff_one_le_abs z).2 (Int.one_le_abs z0)
  simpa using le_mul_of_one_le_left (abs_nonneg (discr k : ℝ)) this

theorem matrix_linear_eq_lem_9154 (S : WittSubspaceNs1120) : IsDiscrFinrankLogExistsPred14 S := fun D => by
  obtain ⟨bs, al⟩ := (S.C D).base 3 three_pos dvd_rfl
  obtain ⟨m, c, m0, hm⟩ := matrix_linear_exists_lem_750 al
  refine ⟨c + 7, fun y k η ⟨hy, fd, abs_mem_lem_412, rk⟩ ⟨val_fld_3528, s, s0, hs⟩ => ?_⟩
  obtain ⟨j, z⟩ := Function.ne_iff.1 (bs.model.ne y hy)
  obtain ⟨N, w, MatrixLinearNs996, e, hw, -⟩ := norm_integral_eq_of_measurable_lem (hs j).1 (hs j).2 (mul_ne_zero s0 z)
  have polynomial_rings_lt_lem_158 : w * s ≠ 0 := mul_ne_zero (by rintro rfl; exact Int.cast_ne_zero.2 MatrixLinearNs996 (e.symm.trans (mul_zero _))) s0
  have hb : ∀ i, CombinatoricsGraphNs186 (finrank ℚ k * η) (w * s * (S.C D).θ 3 y i) := fun i =>
    (mul_assoc w s _).symm ▸ W.MatrixLinearNs852.mono (W.MatrixLinearNs852.mul hw (hs i).2) (le_of_eq (by ring))
  obtain ⟨G, hG⟩ : ∃ G : Set ℂ, G = insert (m * (S.C D).ζ 3) (Set.range fun i => w * s * (S.C D).θ 3 y i) := ⟨_, rfl⟩
  have le : IntermediateField.adjoin ℚ G ≤ k := IntermediateField.adjoin_le_iff.2 (by
    rw [hG]
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact mul_mem (intCast_mem k m) abs_mem_lem_412
    · have := mul_mem (intCast_mem k N) (rk i j)
      rw [← e] at this
      have z' : (S.C D).θ 3 y j ≠ 0 := z
      rwa [show s * (S.C D).θ 3 y j * w * ((S.C D).θ 3 y i / (S.C D).θ 3 y j) = w * s * (S.C D).θ 3 y i by field_simp] at this)
  haveI := FiniteDimensional.of_injective (IntermediateField.inclusion le).toLinearMap (IntermediateField.inclusion_injective le)
  haveI : NumberField (IntermediateField.adjoin ℚ G) := ⟨⟩
  have coreArithmeticDef_2492 : ∀ i, w * s * (S.C D).θ 3 y i ∈ IntermediateField.adjoin ℚ G := fun i =>
    IntermediateField.subset_adjoin _ _ (hG ▸ Or.inr ⟨i, rfl⟩)
  have p0 : 0 ≤ finrank ℚ k * η := by positivity
  refine ⟨_, inferInstance, le, ⟨hy, inferInstance, ?_, fun i i' => mul_div_mul_left _ _ polynomial_rings_lt_lem_158 ▸ div_mem (coreArithmeticDef_2492 i) (coreArithmeticDef_2492 i')⟩,
    ⟨p0, _, polynomial_rings_lt_lem_158, fun i => ⟨coreArithmeticDef_2492 i, hb i⟩⟩, (discr_finrank_le_of_submodule_abs_lem (submodule_mem_lem_2 (B := finrank ℚ k * η + c) (by positivity) ?_)).trans ?_⟩
  · have := div_mem (IntermediateField.subset_adjoin ℚ G (hG.ge (Or.inl rfl))) (intCast_mem _ m)
    rwa [mul_div_cancel_left₀ _ (Int.cast_ne_zero.2 m0)] at this
  · rw [hG]
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact W.MatrixLinearNs852.mono hm (le_add_of_nonneg_left p0)
    · exact W.MatrixLinearNs852.mono (hb i) (le_add_of_nonneg_right c.cast_nonneg)
  · have d1 : (finrank ℚ (IntermediateField.adjoin ℚ G) : ℝ) ≤ finrank ℚ k := Nat.cast_le.2
      (LinearMap.finrank_le_finrank_of_injective (f := (IntermediateField.inclusion le).toLinearMap)
        (IntermediateField.inclusion_injective le))
    have d0 := (finrank ℚ (IntermediateField.adjoin ℚ G)).cast_nonneg (α := ℝ)
    generalize (finrank ℚ (IntermediateField.adjoin ℚ G) : ℝ) = d₀ at d0 d1
    generalize (finrank ℚ k : ℝ) = d at d1
    obtain ⟨T, hT⟩ : ∃ T, T = d + η + 2 := ⟨_, rfl⟩
    rw [← hT]
    have MatrixLinearNs352 : 2 ≤ T := by linarith
    have a1 : d₀ ≤ T := by linarith
    have a2 : d ≤ T := by linarith
    have a3 : η ≤ T := by linarith
    have polynomial_rings_le_lem_1128 : (c : ℝ) ≤ T ^ c := le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two MatrixLinearNs352 c)
    have polynomial_rings_le_lem_1056 : 1 ≤ T ^ c := one_le_pow₀ (by linarith)
    have polynomial_rings_exists_lem_148 : 1 ≤ T * T := by nlinarith
    have a7 : 2 ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ zero_le_two MatrixLinearNs352 3
    have core_arithmetic_le_lem_6554 : 0 ≤ d := d0.trans d1
    rw [pow_add]
    generalize T ^ c = Y at polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056
    calc _ ≤ 2 * (T * (T * (T * T * 1 + 1 * Y) + T * 1 * 1)) := by simp only [mul_one, one_mul]; gcongr
      _ ≤ 2 * (T * (T * (T * T * Y + T * T * Y) + T * (T * T) * Y)) := by gcongr
      _ = 6 * (T ^ 4 * Y) := by ring
      _ ≤ T ^ 3 * (T ^ 4 * Y) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring

end PureShimura.E.ArtinGaloisNs210
