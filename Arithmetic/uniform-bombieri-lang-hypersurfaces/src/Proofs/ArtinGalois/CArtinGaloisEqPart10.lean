import Proofs.PolynomialRings.CSubmoduleAbs18
import Proofs.MatrixLinear.CoreArithmeticNs2768FinrankExistsCard
import Proofs.PolynomialRings.MatrixLinearNs176ExistsMvpolyPoly
import Proofs.MatrixLinear.CNormLePred22
set_option autoImplicit false

namespace UniformPoints2.ArtinGaloisNs2916.C
open Set Submodule IntermediateField UniformBounds UniformPoints2.C MatrixLinearNs2160.MatrixLinearNs718.J

variable {k F L K σ : Type} [Field k] [Field F] [Field L] [Field K] [Algebra F L] [Algebra k K] {μ : ValuationSubring K → ℕ}
omit [Algebra F L] in
theorem pp (φ : K →+* L) (ψ : L →+* F) : pull (pull μ φ) ψ = pull μ (ψ.comp φ) := funext fun O => by
  by_cases h : ∀ a, ψ a ∈ O
  · exact (if_pos h).trans (if_pos fun a => h (φ a)).symm
  · exact if_neg h
section
variable (φ : K →+* L) (hc : ∀ c, ∃ c', φ (algebraMap k K c) = algebraMap F L c')
include hc
theorem artin_galois_eq_lem_4548 {O : ValuationSubring L} (IsConvexMeasureLePred102 : MatrixLinearRingNs4 F O) (n : ¬ ∀ a, φ a ∈ O) : MatrixLinearRingNs4 k (O.comap φ) :=
  have := IsConvexMeasureLePred102.1
  ⟨(CoreArithmeticNs2768.IsCombinatoricsGraphLtPred14 φ O).resolve_left n, fun c => (hc c).elim fun c' e => show φ _ ∈ O from e ▸ IsConvexMeasureLePred102.2 c'⟩
theorem artin_galois_mem_lem_526 (h : IsNcardAbsEqZeroPred k μ) : IsNcardAbsEqZeroPred F (pull μ φ) := h.elim fun T h => ⟨T.map ⟨φ, φ.injective⟩, fun O IsConvexMeasureLePred102 q => by
  by_cases t : ∀ a, φ a ∈ O
  · exact if_pos t
  · exact (if_neg t).trans (h _ (artin_galois_eq_lem_4548 φ hc IsConvexMeasureLePred102 t) fun a m => q _ (Finset.mem_map_of_mem _ m))⟩
end

variable [CharZero k] [CharZero F] [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K} {D' : σ → Derivation F L L} {m : ℕ}
  (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (val_iff_lem_404 : UniformBounds.IsMatrixLinearExistsPred654) (val_abs_ne_zero_lem_4 : UniformBounds.IsMatrixLinearExistsPred558)
include matrixLinearDef_1116 val_iff_lem_404 val_abs_ne_zero_lem_4 in
theorem artin_galois_mem_lem_752 (val_exists_lem_172 : UniformBounds.IsCardValIffPred) (matrix_linear_iff_lem_1256 : IsAbsIffPred34) {z' : σ → L} (f : ArtinGaloisNs1316 z D) (f' : ArtinGaloisNs1316 z' D') (φ : K →+* L)
    (hc : ∀ c, ∃ c', φ (algebraMap k K c) = algebraMap F L c') (cm : ∀ a x, D' a (φ x) = φ (D a x)) {g : K} (h : g ∈ submoduleAbsDef_18 D μ m) :
    φ g ∈ submoduleAbsDef_18 D' (pull μ φ) m := subset_span fun O IsConvexMeasureLePred102 π un => by
  by_cases t : ∀ a, φ a ∈ O
  · exact triv f φ (CoreArithmeticNs2768.matrix_linear_ne_zero_lem_760 φ cm) t un.2.1 g _
  · rw [show pull μ φ O = μ (O.comap φ) from if_neg t]
    exact up matrixLinearDef_1116 val_iff_lem_404 val_abs_ne_zero_lem_4 val_exists_lem_172 f f' φ (CoreArithmeticNs2768.matrix_linear_ne_zero_lem_760 φ cm) IsConvexMeasureLePred102 un (artin_galois_eq_lem_4548 φ hc IsConvexMeasureLePred102 t) le_rfl (core_arithmetic_eq_lem_154 _ _)
      ((((matrix_linear_iff_lem_1256 k K f.fg σ z D f).1 μ m).1 g).1 h _ (artin_galois_eq_lem_4548 φ hc IsConvexMeasureLePred102 t))

variable [Algebra k F] [Algebra k L] [IsScalarTower k F L] {j : K →ₐ[k] L} (matrix_linear_le_lem_368 : CoreArithmeticNs2768.IsMatrixLinearEqPred1664) (sum_iff_lem_44 : UniformBounds.MatrixLinearStruct144) (ge : CoreArithmeticNs184 k K)
  (fr : WittSubspaceNs64 F j) (f : ArtinGaloisNs1316 z D) (f' : ArtinGaloisNs1316 (j ∘ z) D')
include matrix_linear_le_lem_368 sum_iff_lem_44 ge fr f f'
omit [CharZero F] in
theorem submodule_mem_lem_6 [IsAlgClosed F] {V : Submodule F L} (polynomial_rings_eq_lem_1896 : V.FG) (hV : ∀ α : L →+* L, (∀ a, α (j a) = j a) →
    (∀ c, ∃ c', α (algebraMap F L c) = algebraMap F L c') → (∀ b x, D' b (α x) = α (D' b x)) → ∀ w ∈ V, α w ∈ V) {g : L} (h : g ∈ V) :
    g ∈ span F (j '' {a | j a ∈ V}) := by
  have cF := submoduleDef_248 k F
  obtain ⟨-, -, ex⟩ := sum_iff_lem_44.1 k F L K j f.fg ge fr
  have cm := (matrix_linear_le_lem_368 k F L K j σ z f.tb).2 D D' f f'
  choose α a1 a2 using fun s : F ≃ₐ[k] F => ex F L j s fr
  have ind : ∀ p : L → Prop, (∀ a, p (j a)) → (∀ c, p (algebraMap F L c)) → (∀ x y, p x → p y → p (x + y) ∧ p (x * y) ∧ p x⁻¹) → ∀ x, p x := fun p a b c x =>
    adjoin_induction F (s := range j) (p := fun x _ => p x) (fun _ ⟨y, e⟩ => e ▸ a y) b (fun x y _ _ q r => (c x y q r).1) (fun x _ q => (c x x q q).2.2) (fun x y _ _ q r => (c x y q r).2.1)
      (fr.1.ge (IntermediateField.mem_top (x := x)))
  have st : ∀ s, ∀ w ∈ V, α s w ∈ V := fun s => hV (α s : L →+* L) (a1 s) (fun c => ⟨_, a2 s c⟩) fun b =>
    ind (fun x => D' b (α s x) = α s (D' b x)) (fun a => by rw [cm, a1, a1, cm]) (fun c => by simp [a2]) fun x y p q => by
      simp [p, q, Derivation.leibniz_inv]
  have core_arithmetic_iff_lem_206 : ∀ s x, α s (α s.symm x) = x := fun s => ind _ (fun a => by rw [a1, a1]) (fun c => by simp [a2]) fun x y p q => by simp [p, q]
  have coreArithmeticDef_2880 : ∀ s, ∀ x ∈ Algebra.adjoin F (range j), α s x ∈ Algebra.adjoin F (range j) := fun s x q => by
    induction q using Algebra.adjoin_induction with
    | mem _ q => exact q.elim fun a e => Algebra.subset_adjoin ⟨a, by rw [← e, a1]⟩
    | algebraMap c => rw [a2]; exact Subalgebra.algebraMap_mem _ _
    | add _ _ _ _ p q => rw [map_add]; exact add_mem p q
    | mul _ _ _ _ p q => rw [map_mul]; exact mul_mem p q
  have core_arithmetic_eq_lem_10620 : ∀ U : Submodule F L, (∀ s, ∀ u ∈ U, α s u ∈ U) → ∀ u ∈ U, u ∈ Algebra.adjoin F (range j) → u ∈ span F (j '' {a | j a ∈ U}) := fun U H u p q =>
    CoreArithmeticNs2768.finrank_exists_of_card_abs_lem j U (fun c n => (CoreArithmeticNs2768.polynomial_rings_eq_lem_90 c n).elim fun s e => ⟨s, α s, e, fun c a => by
      show α s (c • j a) = s c • j a
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, a1, a2]
      rfl, H s⟩) p (by
      rw [← image_univ] at q ⊢
      exact CoreArithmeticNs2768.matrix_linear_eventually_lem_2 j ⊤ q)
  have den : ∀ S : Finset L, ∃ r ∈ Algebra.adjoin F (range j), r ≠ 0 ∧ ∀ x ∈ S, r * x ∈ Algebra.adjoin F (range j) := fun S => by
    classical
    induction S using Finset.induction_on with
    | empty => exact ⟨1, one_mem _, one_ne_zero, by simp⟩
    | insert x S _ ih =>
      obtain ⟨r, p, n, q⟩ := ih
      obtain ⟨a, pa, b, pb, rfl⟩ := mem_adjoin_iff_div.1 (fr.1.ge (IntermediateField.mem_top (x := x)))
      by_cases z : b = 0
      · exact ⟨r, p, n, (Finset.forall_mem_insert _ _ _).2 ⟨by simp [z], q⟩⟩
      · exact ⟨r * b, mul_mem p pb, mul_ne_zero n z, (Finset.forall_mem_insert _ _ _).2 ⟨by rw [mul_assoc, mul_div_cancel₀ _ z]; exact mul_mem p pa,
          fun y w => mul_right_comm r y b ▸ mul_mem (q y w) pb⟩⟩
  obtain ⟨S, e⟩ := polynomial_rings_eq_lem_1896
  obtain ⟨r, p, n, q⟩ := den S
  have := core_arithmetic_eq_lem_10620 ((Algebra.adjoin F (range j)).toSubmodule / V) (fun s u t => mem_div_iff_forall_mul_mem.2 fun w v => by
    rw [← core_arithmetic_iff_lem_206 s w, ← map_mul]
    exact coreArithmeticDef_2880 s _ (mem_div_iff_forall_mul_mem.1 t _ (st _ w v))) r (mem_div_iff_forall_mul_mem.2 fun w v =>
      (span_le (p := (Algebra.adjoin F (range j)).toSubmodule.comap (LinearMap.mulLeft F r))).2 q (e.ge v)) p
  obtain ⟨x, hx⟩ := not_forall.1 fun t => n ((span_eq_bot.2 t).le this)
  obtain ⟨⟨a, t, rfl⟩, z⟩ := Classical.not_imp.1 hx
  refine core_arithmetic_eq_lem_10620 _ st g h ?_
  rw [← inv_mul_cancel_left₀ z g, ← map_inv₀]
  exact mul_mem (Algebra.subset_adjoin ⟨_, rfl⟩) (mem_div_iff_forall_mul_mem.1 t g h)

include matrixLinearDef_1116 val_iff_lem_404 val_abs_ne_zero_lem_4
theorem ideal_prime_eq_zero_lem (eta : UniformBounds.IsPolyEqPred8) (polynomial_rings_eq_zero_of_inj_lem_4 : UniformBounds.IsPolyValExistsPred2) (m0 : 0 < m) {μ' : ValuationSubring L → ℕ}
    (hμ : ∀ O, (¬ ∀ a, j a ∈ O) → μ' O = μ (O.comap (j : K →+* L))) {a : K} (h : MatrixLinearNs556 D' μ' m (fun _ => 1) (j a)) :
    MatrixLinearNs556 D μ m (fun _ => 1) a := fun h_step_hyp_54108 IsConvexMeasureLePred102 π pu => by
  obtain ⟨-, li, -⟩ := sum_iff_lem_44.1 k F L K j f.fg ge fr
  rcases val_iff_lem_404 k K f.fg σ z D f h_step_hyp_54108 IsConvexMeasureLePred102 with t | ⟨u, i, val_iff_lem_160, un⟩
  · exact all t m0 _
  have tb := (matrix_linear_le_lem_368 k F L K j σ u val_iff_lem_160.1).1 fr
  obtain ⟨O, matrix_linear_le_lem_2040, matrixLinearDef_724, o⟩ := CoreArithmeticNs2768.lift li IsConvexMeasureLePred102.2 val_iff_lem_160 un tb
  obtain rfl : O.comap (j : K →+* L) = h_step_hyp_54108 := ValuationSubring.ext _ _ fun b => ⟨o b, matrix_linear_le_lem_2040 b⟩
  obtain ⟨h_step_hyp_47284, -, ⟨ϖ, IsArtinGaloisIffPred10⟩, -⟩ := val_abs_ne_zero_lem_4 F L f'.fg σ O _ i matrixLinearDef_724
  have h1 := swap (j : K →+* L) IsArtinGaloisIffPred10 pu (h O h_step_hyp_47284 ϖ IsArtinGaloisIffPred10)
  rw [hμ O (mvpoly_poly_eq_lem_1152 _ pu).2] at h1
  generalize a * π ^ (m - m ⌈/⌉ μ (O.comap (j : K →+* L))) = a at h1 ⊢
  obtain ⟨y, prodDef_40, hy⟩ := h1
  obtain ⟨⟨D₂, f₂, -⟩, ch⟩ := matrixLinearDef_1116 F L f'.fg σ _ tb
  obtain ⟨θ, χ, top, measurableDef_2⟩ := (polynomial_rings_eq_zero_of_inj_lem_4 k K f.fg σ (O.comap (j : K →+* L)) u i val_iff_lem_160).2 un
  have mm : ∀ x ∈ adjoin k (range u), j x ∈ adjoin F (range (j ∘ u)) := fun x q =>
    (adjoin_le_iff (T := ((adjoin F (range (j ∘ u))).restrictScalars k).comap j)).2 (range_subset_iff.2 fun i => subset_adjoin F _ ⟨i, rfl⟩) q
  obtain ⟨all, χ', et'⟩ := CoreArithmeticNs2768.schemes_curves_prop_of_mvpoly_poly_lem matrix_linear_le_lem_2040 fr.1 _ _ mm top measurableDef_2
  have l1 := CoreArithmeticNs2768.abs_ne_zero_lem_140 eta matrixLinearDef_724 f₂ all et' prodDef_40
  have e : IsDerivExistsPred14 D' (j ∘ u) = j (IsDerivExistsPred14 D u) := CoreArithmeticNs2768.matrix_linear_ne_zero_lem_760 (j : K →+* L) ((matrix_linear_le_lem_368 k F L K j σ z f.tb).2 D D' f f') u
  have n := pow_ne_zero m ((matrixLinearDef_1116 k K f.fg σ u val_iff_lem_160.1).2 z D f).1
  rw [(ch _ D' f').2 D₂ f₂ y, e, map_mul, one_mul] at hy
  refine ⟨u, (val_abs_ne_zero_lem_4 k K f.fg σ (O.comap (j : K →+* L)) u i val_iff_lem_160).2.1, ?_⟩
  rw [one_mul, ← map_pow]
  refine ((O.comap (j : K →+* L)).valuation_le_iff _ _).2 ⟨⟨a / IsDerivExistsPred14 D u ^ m, o _ ((O.valuation_le_one_iff _).1 ?_)⟩, div_mul_cancel₀ _ n⟩
  rw [map_div₀, map_div₀, map_pow, map_pow]
  exact div_le_one_of_le₀ (hy.trans (pow_le_pow_left' (mul_le_of_le_one_right' l1) m)) zero_le

theorem ideal_exists_of_prime_lem (eta : UniformBounds.IsPolyEqPred8) (polynomial_rings_eq_zero_of_inj_lem_4 : UniformBounds.IsPolyValExistsPred2) (val_exists_lem_172 : UniformBounds.IsCardValIffPred) (matrix_linear_iff_lem_1256 : IsAbsIffPred34) (m0 : 0 < m) (hf : IsNcardAbsEqZeroPred k μ) {g : L}
    (h : g ∈ submoduleAbsDef_18 D' (pull μ (j : K →+* L)) m) : g ∈ span F (j '' submoduleAbsDef_18 D μ m) := by
  have h_eq_hyp_8074 := submoduleDef_248 F (AlgebraicClosure F)
  obtain ⟨L', _, _, _, _, j', fr'⟩ := sum_iff_lem_44.2 F L f'.fg (AlgebraicClosure F)
  let _ : Algebra k L' := ((algebraMap F L').comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F L' := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k (AlgebraicClosure F) L' := .of_algebraMap_eq fun c => IsScalarTower.algebraMap_apply F (AlgebraicClosure F) L' (algebraMap k F c)
  have gen : ∀ T : Set L, adjoin F T = ⊤ → adjoin (AlgebraicClosure F) (j' '' T) = ⊤ := fun T e => top_le_iff.1 (fr'.1.ge.trans (adjoin_le_iff.2 (range_subset_iff.2 fun x =>
    (e.ge.trans ((adjoin_le_iff (T := ((adjoin (AlgebraicClosure F) (j' '' T)).restrictScalars F).comap j')).2 fun y q => subset_adjoin _ _ ⟨y, q, rfl⟩)) trivial)))
  have h_step_hyp_38486 : WittSubspaceNs64 (AlgebraicClosure F) ((j'.restrictScalars k).comp j) := ⟨(congrArg _ (range_comp j' j)).trans (gen _ fr.1), fr'.2.trans fr.2⟩
  obtain ⟨T, hT⟩ := f'.fg
  obtain ⟨D'', f'', -⟩ := (matrixLinearDef_1116 _ L' ((congrArg IntermediateField.FG (gen _ hT)).mp (fg_adjoin_of_finite (T.finite_toSet.image j'))) σ _ ((matrix_linear_le_lem_368 F _ L' L j' σ _ f'.tb).1 fr')).1
  have u := artin_galois_mem_lem_752 matrixLinearDef_1116 val_iff_lem_404 val_abs_ne_zero_lem_4 val_exists_lem_172 matrix_linear_iff_lem_1256 f' f'' (j' : L →+* L') (fun c => ⟨_, (j'.commutes c).trans
    (IsScalarTower.algebraMap_apply F (AlgebraicClosure F) L' c)⟩) ((matrix_linear_le_lem_368 F _ L' L j' σ _ f'.tb).2 D' D'' f' f'') h
  rw [pp] at u
  have r := (matrix_linear_iff_lem_1256 _ L' f''.fg σ _ D'' f'').1 (pull μ ((j' : L →+* L').comp (j : K →+* L))) m
  refine CoreArithmeticNs2768.abs_le_of_sum_lem (sum_iff_lem_44.1 F _ L' L j' f'.fg (sum_iff_lem_44.1 k F L K j f.fg ge fr).1 fr').2.1 (span_mono ?_ (submodule_mem_lem_6 matrix_linear_le_lem_368 sum_iff_lem_44 ge h_step_hyp_38486 f f''
    (r.2.1 (artin_galois_mem_lem_526 _ (fun c => ⟨_, (((j'.restrictScalars k).comp j).commutes c).trans
      (IsScalarTower.algebraMap_apply k (AlgebraicClosure F) L' c)⟩) hf)) (fun α a b c w p => ?_) u))
  · rintro _ ⟨a, q, rfl⟩
    exact ⟨j a, subset_span ⟨a, subset_span (ideal_prime_eq_zero_lem matrixLinearDef_1116 val_iff_lem_404 val_abs_ne_zero_lem_4 matrix_linear_le_lem_368 sum_iff_lem_44 ge h_step_hyp_38486 f f'' eta polynomial_rings_eq_zero_of_inj_lem_4 m0 (fun O n => if_neg n) ((r.1 _).1 q)), rfl⟩, rfl⟩
  · have := artin_galois_mem_lem_752 matrixLinearDef_1116 val_iff_lem_404 val_abs_ne_zero_lem_4 val_exists_lem_172 matrix_linear_iff_lem_1256 f'' f'' α b c p
    rwa [pp, show α.comp ((j' : L →+* L').comp (j : K →+* L)) = (j' : L →+* L').comp (j : K →+* L) from RingHom.ext a] at this
end UniformPoints2.ArtinGaloisNs2916.C

open UniformBounds UniformPoints2.C in
theorem UniformPoints2.ArtinGaloisNs2916.C.abelian_heights_prop_lem_224 (matrix_linear_iff_lem_1256 : UniformPoints2.C.IsAbsIffPred34) (core_arithmetic_eq_lem_20596 : UniformBounds.IsArtinGaloisEqPred2246) (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (val_abs_ne_zero_lem_4 : UniformBounds.IsMatrixLinearExistsPred558) (val_iff_lem_404 : UniformBounds.IsMatrixLinearExistsPred654) (val_exists_lem_172 : UniformBounds.IsCardValIffPred) (eta : UniformBounds.IsPolyEqPred8)
    (polynomial_rings_eq_zero_of_inj_lem_4 : UniformBounds.IsPolyValExistsPred2) (sum_iff_lem_44 : UniformBounds.MatrixLinearStruct144) : UniformPoints2.C.IsLogHeightFinrankLogExistsPred := by
  intro k F L _ _ _ _ _ _ _ _ K _ _ j ge fr σ _ _ z D D' f f'
  have matrix_linear_le_lem_368 : CoreArithmeticNs2768.IsMatrixLinearEqPred1664 := fun k F L _ _ _ _ _ _ _ _ K _ _ j σ _ _ z t =>
    ⟨fun r => MatrixLinearNs176.ArtinGaloisStruct2 r.1 r.2 t, fun _ _ d d' => MatrixLinearNs176.val_mem_lem j t d.dual d'.dual⟩
  have cF := submoduleDef_248 k F
  have hc : ∀ c, ∃ c', (j : K →+* L) (algebraMap k K c) = algebraMap F L c' := fun c =>
    ⟨_, (j.commutes c).trans (IsScalarTower.algebraMap_apply k F L c)⟩
  have cm := (matrix_linear_le_lem_368 k F L K j σ z f.tb).2 D D' f f'
  have r := (matrix_linear_iff_lem_1256 k K f.fg σ z D f).1
  have r' := (matrix_linear_iff_lem_1256 F L f'.fg σ _ D' f').1
  refine ⟨fun μ m hf => le_antisymm (fun g h => ?_) (Submodule.span_le.2 ?_), fun ι _ b μ' w polynomial_rings_lt_lem_158 p hb =>
    ⟨fun i => ideal_prime_eq_zero_lem matrixLinearDef_1116 val_iff_lem_404 val_abs_ne_zero_lem_4 matrix_linear_le_lem_368 sum_iff_lem_44 ge fr f f' eta polynomial_rings_eq_zero_of_inj_lem_4 polynomial_rings_lt_lem_158 (fun _ _ => rfl) ((r' μ' w).2.2.1 p _ (hb i)),
      fun m g h => Submodule.subset_span fun O IsConvexMeasureLePred102 π un => ?_⟩⟩
  · rcases m.eq_zero_or_pos with rfl | m0
    · refine Submodule.span_mono (Set.image_mono fun a q => Submodule.subset_span fun O IsConvexMeasureLePred102 π _ => ?_)
        ((core_arithmetic_eq_lem_20596 k F L K j ge fr σ z D D' 0 f f').le (submodule_iff_lem_30.2 fun O IsConvexMeasureLePred102 => (val_exists_of_mvpoly_poly_lem IsConvexMeasureLePred102.1).elim fun π u => ?_))
      · rw [Nat.zero_sub, pow_zero, mul_one]
        exact submodule_iff_lem_30.1 q O IsConvexMeasureLePred102
      · simpa only [Nat.zero_sub, pow_zero, mul_one] using ((r' _ 0).1 g).1 h O IsConvexMeasureLePred102 π u.1
    · exact ideal_exists_of_prime_lem matrixLinearDef_1116 val_iff_lem_404 val_abs_ne_zero_lem_4 matrix_linear_le_lem_368 sum_iff_lem_44 ge fr f f' eta polynomial_rings_eq_zero_of_inj_lem_4 val_exists_lem_172 matrix_linear_iff_lem_1256 m0 hf h
  · rintro _ ⟨g, h, rfl⟩
    exact artin_galois_mem_lem_752 matrixLinearDef_1116 val_iff_lem_404 val_abs_ne_zero_lem_4 val_exists_lem_172 matrix_linear_iff_lem_1256 f f' (j : K →+* L) hc cm h
  have matrix_linear_ne_zero_lem_760 := CoreArithmeticNs2768.matrix_linear_ne_zero_lem_760 (j : K →+* L) cm
  by_cases t : ∀ a, (j : K →+* L) a ∈ O
  · exact triv f _ matrix_linear_ne_zero_lem_760 t un.2.1 g _
  have d := artin_galois_eq_lem_4548 _ hc IsConvexMeasureLePred102 t
  have q := ((r _ m).1 g).1 h _ d
  obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (n := coreArithmeticDef_2492 D w b (O.comap (j : K →+* L))) (Nat.one_le_iff_ne_zero.1 (le_max_left _ _))
  rw [hs] at q
  rcases s.eq_zero_or_pos with rfl | s0
  · exact up matrixLinearDef_1116 val_iff_lem_404 val_abs_ne_zero_lem_4 val_exists_lem_172 f f' _ matrix_linear_ne_zero_lem_760 IsConvexMeasureLePred102 un d ((core_arithmetic_eq_lem_154 _ _).trans_eq (ceilDiv_one m).symm) (core_arithmetic_eq_lem_154 _ _) q
  have n := Nat.notMem_of_lt_sInf ((lt_max_iff.1 (s.lt_succ_self.trans_eq hs.symm)).resolve_left (not_lt.2 s0))
  obtain ⟨i, n⟩ := not_forall.1 (not_and.1 n s0)
  obtain ⟨ϖ, n⟩ := not_forall.1 n
  exact matrix_linear_prop_of_mvpoly_poly_lem_14 matrixLinearDef_1116 val_iff_lem_404 val_abs_ne_zero_lem_4 val_exists_lem_172 f f' _ matrix_linear_ne_zero_lem_760 IsConvexMeasureLePred102 un d s0 (p O) polynomial_rings_lt_lem_158 q (Classical.not_imp.1 n).1 (Classical.not_imp.1 n).2
    (((r' μ' w).1 _).1 (hb i) O IsConvexMeasureLePred102 π un)
