import Proofs.Matrix.MatrixComplexNorm33
import Proofs.MvPolynomial.MvpolyMatrixDet74
import Proofs.Matrix.MatrixComplexNorm7
import Proofs.Matrix.MatrixComplexNormEq6
import Proofs.Matrix.MatrixComplexNorm4
import Proofs.Matrix.MatrixComplexExp7

set_option autoImplicit false

noncomputable section
namespace aux_sym_2832.B
open aux_sym_5167.aux_sym_6953 Matrix Complex MvPolynomial aux_sym_9078
open aux_sym_9078.aux_sym_956 (aux_sym_78 aux_sym_165 toAuxStruct76)

variable {g M : ℕ}

theorem eq_of_complex_lem_1059 (τ : aux_sym_3628 g) (x : aux_sym_6975 g → ℝ) (z : Fin g → ℂ) :
    aux_sym_3879 τ x z = ex (aux_decl_363 x ⬝ᵥ aux_sym_173 x / 2) * matrixComplexMultisetDef_5 0 τ (fun j => -x (.inr j)) (aux_sym_173 x + z) := by
  rw [aux_sym_3879, matrixComplexMultisetDef_5, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have hu : (fun j => (((n j : ℝ) + -x (.inr j) : ℝ) : ℂ)) = aux_decl_329 n - aux_decl_363 x := by
    funext j; simp [aux_decl_329, aux_decl_363, sub_eq_add_neg]
  rw [auxDef_3497, Multiset.map_zero, Multiset.prod_zero, one_mul, aux_sym_8395, hu, complexDef_484, ex, ex, ← exp_add]
  congr 1; ring

theorem eq_of_complex_lem_525 [NeZero M] (τ : aux_sym_3628 g) (c : aux_sym_6119 g M) (z : Fin g → ℂ) :
    aux_sym_3879 τ (fun i => ((c i : ℕ) : ℝ) / M) z = aux_sym_165 c * aux_sym_3667 M τ z (aux_sym_78 c) := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  have e : (fun i => -(((c (.inr i) : ℕ) : ℝ) / M)) = fun i => (((aux_sym_78 c).1 i : ℕ) : ℝ) / M +
      ((fun i => if (c (.inr i) : ℕ) = 0 then (0 : ℤ) else -1) i : ℤ) := by
    funext i
    show _ = (((-c (.inr i) : Fin M) : ℕ) : ℝ) / M + _
    rcases aux_sym_956.aux_sym_10212 (c (.inr i)) with ⟨h1, h2⟩ | h
    · simp [h1, h2]
    · have h0 : (c (.inr i) : ℕ) ≠ 0 := fun h0 => by have := (-c (.inr i)).2; omega
      have h' : (((-c (.inr i) : Fin M) : ℕ) : ℝ) + (c (.inr i) : ℕ) = M := by exact_mod_cast h
      simp only [if_neg h0]
      push_cast; field_simp
      linear_combination -h'
  rw [eq_of_complex_lem_1059, e, eq_of_matrix_complex_lem_168]
  congr 1
  · rw [aux_sym_165]
    congr 1
    simp only [dotProduct, aux_sym_173, aux_decl_363]
    push_cast
    rw [Finset.sum_div, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  · refine tsum_congr fun n => ?_
    have hb : aux_sym_173 (fun i => ((c i : ℕ) : ℝ) / M) + z = fun j => z j + (((aux_sym_78 c).2 j : ℕ) : ℂ) / M := by
      funext j
      show _ = z j + ((c (.inl j) : ℕ) : ℂ) / M
      simp [aux_sym_173, add_comm]
    rw [hb]
    simp [auxDef_3497, aux_sym_8395]

theorem aux_eq_lem_10421 [NeZero M] {τ : aux_sym_3628 g} (hτ : τ.IsSymm) (y : aux_sym_6975 g → ℝ) :
    toAuxStruct76 (aux_sym_347 M τ y) = ex (-(aux_decl_363 y ⬝ᵥ aux_sym_4636 τ y) / 2) • matrixComplexDef_77 M τ (aux_sym_4636 τ y) := by
  ext c
  obtain ⟨i, rfl⟩ := aux_sym_78.surjective c
  refine mul_left_cancel₀ (aux_sym_956.aux_ne_zero_lem_576 i) ?_
  rw [aux_sym_956.eq_of_complex_lem_548, aux_sym_347, aux_eq_lem_67 hτ, eq_of_complex_lem_525, mul_left_comm]; rfl

theorem complex_deriv_eq_zero_lem_3 (hM : 0 < M) (h2 : 2 ∣ M) {τ : aux_sym_3628 g} (hτ : AuxNs1421 τ) : ContDiff ℂ 1 (matrixComplexDef_77 M τ) ∧
    ∀ (z : Fin g → ℂ) (s : ℂ) (v : Fin g → ℂ),
      s • matrixComplexDef_77 M τ z + fderiv ℂ (matrixComplexDef_77 M τ) z v = 0 → s = 0 ∧ v = 0 := by
  have hd := fun c => aux_lem_8825 g M τ c hτ
  refine ⟨?_, fun z s v aux_sym_6589 => ?_⟩
  · obtain ⟨ε, hε, -, hs⟩ := aux_lem_2214 g M τ hτ
    refine contDiff_pi.2 fun c => ?_
    have h1 : ContDiff ℂ 1 fun z : Fin g → ℂ => ((0 : auxDef_8359 g → ℂ), z) := by fun_prop
    have := (hs c).comp_contDiff h1 fun z => ⟨Metric.mem_ball_self hε, Set.mem_univ _⟩
    simpa [Function.comp_def, matrixComplexSumDef_16, matrixComplexDef_77] using this
  · have hl := Fintype.linearIndependent_iff.1 (aux_sym_5167.aux_sym_6953.AuxNs6580.aux_lem_19622 g M τ z hM h2 hτ)
      (fun o => o.elim s v) (by
        rw [Fintype.sum_option, ← aux_sym_6589]
        congr 1
        ext c
        have e1 : fderiv ℂ (matrixComplexDef_77 M τ) z v c =
            fderiv ℂ (fun w => aux_sym_3667 M τ w c) z v := by
          have := fderiv_pi (𝕜 := ℂ) (x := z) (φ := fun c w => aux_sym_3667 M τ w c) fun c => hd c z
          exact congrFun (congrArg (fun L : (Fin g → ℂ) →L[ℂ] aux_sym_10374 g M → ℂ => L v) this) c
        have e2 : v = ∑ j, v j • (Pi.single j 1 : Fin g → ℂ) := by
          ext j; simp [Pi.single_apply]
        rw [e1]
        conv_rhs => rw [e2]
        simp)
    exact ⟨hl none, funext fun j => hl (some j)⟩

theorem complex_eq_of_mvpoly_eval_lem_6 (hF : mvpolyIdealComplexDef_48) (hM : 0 < M) (h2 : 2 ∣ M) {τ : aux_sym_3628 g} (hτ : AuxNs1421 τ) (x : aux_sym_10374 g M → ℂ)
    (hx : x ≠ 0) (h : ∀ k (P : MvPolynomial (aux_sym_10374 g M) ℂ), P.IsHomogeneous k →
      (∀ z, eval (matrixComplexDef_77 M τ z) P = 0) → eval x P = 0) :
    ∃ (s : ℂ) (z : Fin g → ℂ), x = s • matrixComplexDef_77 M τ z := by
  classical
  obtain ⟨hs, h_step_31414⟩ := complex_deriv_eq_zero_lem_3 hM h2 hτ
  obtain ⟨k, hrel⟩ := aux_sym_956.aux_lem_4896 g M hM
  replace hrel := hrel τ hτ
  have aux_sym_8036 := fun z => AuxNs6580.aux_lem_19046 g M τ z hM h2 hτ
  have hper : ∀ z, ∃ y ∈ Set.Icc (0 : aux_sym_6975 g → ℝ) fun _ => 2 * M, ∃ κ : ℂ,
      matrixComplexDef_77 M τ z = κ • matrixComplexDef_77 M τ (aux_sym_4636 τ y) := by
    intro z
    obtain ⟨y, rfl⟩ := eq_of_complex_lem_856 hτ z
    have hM' : (0 : ℝ) < 2 * M := by positivity
    let l : aux_sym_6975 g → ℤ := fun i => ⌊y i / (2 * M)⌋
    refine ⟨fun i => y i - l i * (2 * M), ⟨fun i => Int.sub_floor_div_mul_nonneg _ hM',
      fun i => (Int.sub_floor_div_mul_lt _ hM').le⟩, ?_⟩
    have e : aux_sym_4636 τ y = aux_sym_4636 τ (fun i => y i - l i * (2 * M)) + (2 * M : ℂ) • complexDef_594 (fun j => l (.inl j)) +
        (2 * M : ℂ) • τ *ᵥ complexDef_594 fun j => -l (.inr j) := by
      have e1 : aux_sym_173 y = aux_sym_173 (fun i => y i - l i * (2 * M)) + (2 * M : ℂ) • complexDef_594 fun j => l (.inl j) := by
        funext j; simp [aux_sym_173, complexDef_594]; ring
      have e2 : aux_decl_363 y = aux_decl_363 (fun i => y i - l i * (2 * M)) - (2 * M : ℂ) • complexDef_594 fun j => -l (.inr j) := by
        funext j; simp [aux_decl_363, complexDef_594]; ring
      rw [aux_sym_4636, aux_sym_4636, e1, e2, mulVec_sub, mulVec_smul]; abel
    exact ⟨_, funext fun c => by
      rw [e, matrixComplexDef_77, aux_sym_956.complex_exp_of_matrix_lem_21 hM hτ.1, aux_sym_956.complex_eq_of_matrix_lem_50 hM hτ.1]; rfl⟩
  have aux_sym_1439 : Continuous (aux_sym_4636 τ) := by unfold aux_sym_4636 aux_sym_173 aux_decl_363; fun_prop
  generalize matrixComplexDef_77 M τ = φ at *
  have hd : Differentiable ℂ φ := hs.differentiable one_ne_zero
  have hcd : Differentiable ℂ (AuxNs394.aux_decl_194 φ) := by unfold AuxNs394.aux_decl_194; fun_prop
  have aux_sym_446 : IsClosed (Set.range (AuxNs394.aux_decl_194 φ)) := by
    haveI : CompactSpace (Set.Icc (0 : aux_sym_6975 g → ℝ) fun _ => 2 * M) := isCompact_iff_compactSpace.1 isCompact_Icc
    have hc := hd.continuous
    have := isClosedMap_fst_of_compactSpace (X := aux_sym_10374 g M → ℂ)
      {p : (aux_sym_10374 g M → ℂ) × Set.Icc (0 : aux_sym_6975 g → ℝ) fun _ => 2 * M |
        ∀ a b, φ (aux_sym_4636 τ p.2) a * p.1 b = φ (aux_sym_4636 τ p.2) b * p.1 a}
      (by simp only [Set.setOf_forall]
          exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_eq (by fun_prop) (by fun_prop))
    convert this using 1
    ext w
    constructor
    · rintro ⟨⟨s, z⟩, rfl⟩
      obtain ⟨y, hy, κ, e⟩ := hper z
      exact ⟨(_, ⟨y, hy⟩), fun a b => by simp only [AuxNs394.aux_decl_194, e, Pi.smul_apply, smul_eq_mul]; ring, rfl⟩
    · rintro ⟨⟨w, y⟩, hp, rfl⟩
      obtain ⟨a, ha⟩ := Function.ne_iff.1 (aux_sym_8036 (aux_sym_4636 τ y))
      exact ⟨(_, _), (AuxNs394.eq_of_complex_lem_926 ha (hp a)).symm⟩
  have hmem : ∀ P, P ∈ vanishingIdeal ℂ (Set.range (AuxNs394.aux_decl_194 φ)) ↔ ∀ q, eval (AuxNs394.aux_decl_194 φ q) P = 0 := fun P =>
    ⟨fun h q => h _ ⟨q, rfl⟩, by rintro h _ ⟨q, rfl⟩; exact h q⟩
  generalize hP : vanishingIdeal ℂ (Set.range (AuxNs394.aux_decl_194 φ)) = P at hmem
  haveI hprime : P.IsPrime := ⟨fun h1 => by simpa using (hmem 1).1 (h1 ▸ Submodule.mem_top) 0, fun {p q} hpq => by
    by_contra hc
    rw [not_or, hmem, hmem, not_forall, not_forall] at hc
    obtain ⟨w, hw⟩ := AuxNs394.prod_ne_zero_of_complex_deriv_lem Finset.univ (fun (b : Bool) w => eval (AuxNs394.aux_decl_194 φ w) (cond b p q))
      (fun b => by
        have := (AuxNs394.complex_deriv_of_mvpoly_lem_6 (cond b p q)).comp hcd
        exact this) (by rintro (_ | _); exacts [hc.2, hc.1])
    exact hw (by simpa using (hmem _).1 hpq w)⟩
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.1 hx
  obtain ⟨q, e⟩ := hF _ P (X c₀) (g + 1) _ hprime hP
    (fun q => by
      by_contra hc
      push Not at hc
      have hi : AlgebraicIndependent ℂ fun i => Ideal.Quotient.mkₐ ℂ P (q i) := by
        rw [algebraicIndependent_iff]
        intro R hR
        by_contra h_step_12408
        refine hc R h_step_12408 (Ideal.Quotient.eq_zero_iff_mem.1 ?_)
        rw [← comp_aeval] at hR
        exact hR
      haveI : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range fun c => Ideal.Quotient.mkₐ ℂ P (X c)))
          (MvPolynomial (aux_sym_10374 g M) ℂ ⧸ P) := ⟨fun d => by
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ P d
        refine isAlgebraic_algebraMap (⟨_, ?_⟩ : Algebra.adjoin ℂ (Set.range fun c => Ideal.Quotient.mkₐ ℂ P (X c)))
        rw [Algebra.adjoin_range_eq_range_aeval]
        exact ⟨f, (DFunLike.congr_fun (aeval_unique (Ideal.Quotient.mkₐ ℂ P)) f).symm⟩⟩
      haveI : FaithfulSMul ℂ (MvPolynomial (aux_sym_10374 g M) ℂ ⧸ P) :=
        (faithfulSMul_iff_algebraMap_injective _ _).2 hi.algebraMap_injective
      obtain ⟨t, ht, hb⟩ := exists_isTranscendenceBasis_subset (R := ℂ)
        (Set.range fun c => Ideal.Quotient.mkₐ ℂ P (X c))
      have hle : Cardinal.mk (Option (Option (Fin g))) ≤ Cardinal.mk t := by
        rw [hb.cardinalMk_eq_trdeg]
        exact le_trans (by simp) hi.cardinalMk_le_trdeg
      obtain ⟨ι⟩ := (Cardinal.le_def _ _).1 hle
      choose j hj using fun o => ht (ι o).2
      obtain ⟨R, aux_sym_7579, h_step_6907, aux_sym_9292⟩ := hrel (LinearMap.funLeft ℂ ℂ j)
      refine aux_sym_7579 (algebraicIndependent_iff.1 (hb.1.comp ι ι.injective) R ?_)
      rw [show (Subtype.val ∘ ι) = fun o => Ideal.Quotient.mkₐ ℂ P (X (j o)) from funext fun o => (hj o).symm,
        ← comp_aeval]
      refine Ideal.Quotient.eq_zero_iff_mem.2 ((hmem _).2 fun w => ?_)
      have := AuxNs394.eq_of_mvpoly_lem_166 h_step_6907 w.1 (LinearMap.funLeft ℂ ℂ j (φ w.2))
      rw [aux_sym_9292, mul_zero] at this
      rw [← this]
      change eval (AuxNs394.aux_decl_194 φ w) (aeval (fun o => X (j o)) R) = _
      rw [show aeval (fun o => X (j o)) R = rename j R from DFunLike.congr_fun (rename_eq_aeval j).symm R,
        eval_rename]
      rfl)
    (fun w hw _ => aux_sym_446.closure_subset hw)
    (by
      rintro _ ⟨q, rfl⟩ h0
      have hq : q.1 ≠ 0 := fun e => h0 (by simp [AuxNs394.aux_decl_194, e])
      let e : (Fin (g + 1) → ℂ) ≃L[ℂ] ℂ × (Fin g → ℂ) := ContinuousLinearEquiv.ofFinrankEq (by simp [add_comm])
      have h3 := (hasFDerivAt_fst (𝕜 := ℂ) (p := q)).smul ((hd q.2).hasFDerivAt.comp q hasFDerivAt_snd)
      have h4 : HasFDerivAt (fun w => q + e w) (e : (Fin (g + 1) → ℂ) →L[ℂ] ℂ × (Fin g → ℂ)) 0 :=
        e.hasFDerivAt.const_add q
      have h5 := HasFDerivAt.comp (g := AuxNs394.aux_decl_194 φ) 0 (by rw [map_zero, add_zero]; exact h3) h4
      refine ⟨AuxNs394.aux_decl_194 φ ∘ fun w => q + e w, 1, one_pos, by simp,
        (hcd.comp (e.differentiable.const_add q)).differentiableOn, ?_, fun w _ => ⟨_, rfl⟩⟩
      rw [h5.fderiv]
      refine (injective_iff_map_eq_zero _).2 fun v aux_sym_6589 => ?_
      have hv' : (e v).1 • φ q.2 + fderiv ℂ φ q.2 (q.1 • (e v).2) = 0 := by
        rw [map_smul, add_comm]
        simpa using aux_sym_6589
      obtain ⟨e1, e2⟩ := h_step_31414 _ _ _ hv'
      exact e.map_eq_zero_iff.1 (Prod.ext e1 ((smul_eq_zero.1 e2).resolve_left hq)))
    x (fun p hp => by
      show eval x p = 0
      rw [← sum_homogeneousComponent p, map_sum]
      exact Finset.sum_eq_zero fun k _ => h k _ (homogeneousComponent_isHomogeneous k p) fun z =>
        aux_sym_956.eval_of_mvpoly_lem_14 p _ (fun s => by simpa only [AuxNs394.aux_decl_194] using (hmem p).1 hp (s, z)) k)
    (by simpa using hc₀)
  exact ⟨q.1, q.2, e.symm⟩

theorem aux_lem_5376 (hF : mvpolyIdealComplexDef_48) : auxDef_11671 := by
  intro g M hM h2 τ hτ
  haveI : NeZero M := ⟨hM.ne'⟩
  have e := aux_eq_lem_10421 (M := M) hτ.1
  refine ⟨fun y h0 => ?_, fun y y' ⟨s, hs, aux_sym_4847⟩ => ?_, fun y η s hd => ?_, fun x hx h => ?_⟩
  · have := e y
    rw [h0, map_zero] at this
    exact AuxNs6580.aux_lem_19046 g M τ _ hM h2 hτ ((smul_eq_zero.1 this.symm).resolve_left (aux_ne_zero_lem_866 _))
  · have h1 := congrArg toAuxStruct76 aux_sym_4847
    rw [map_smul, e, e, ← eq_inv_smul_iff₀ (aux_ne_zero_lem_866 _), smul_smul, smul_smul] at h1
    obtain ⟨p, q, h3⟩ := aux_lem_11248 AuxNs6580.aux_lem_25577
      AuxNs6580.aux_lem_19046 g M τ _ _ hM h2 hτ
      ⟨_, mul_ne_zero (mul_ne_zero (inv_ne_zero (aux_ne_zero_lem_866 _)) hs) (aux_ne_zero_lem_866 _), h1⟩
    refine ⟨Sum.elim q (-p), aux_eq_lem_1500 hτ ?_⟩
    rw [h3, aux_eq_lem_11949]
    congr 1
    funext j
    simp [aux_sym_4636, aux_sym_173, aux_decl_363, aux_sym_8733, mulVec, dotProduct, Finset.mul_sum, mul_add, add_comm, mul_left_comm]
  · obtain ⟨hs, h_step_31414⟩ := complex_deriv_eq_zero_lem_3 hM h2 hτ
    have d0 : HasDerivAt (fun t : ℂ => aux_sym_4636 τ y + t • aux_sym_4636 τ η) (aux_sym_4636 τ η) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (aux_sym_4636 τ η)).const_add (aux_sym_4636 τ y)
    have d1 := HasFDerivAt.comp_hasDerivAt (l := matrixComplexDef_77 M τ) (0 : ℂ)
      (by rw [zero_smul, add_zero]; exact (hs.differentiable one_ne_zero (aux_sym_4636 τ y)).hasFDerivAt) d0
    have d2 : DifferentiableAt ℂ (fun t : ℂ => ex (-((aux_decl_363 y + t • aux_decl_363 η) ⬝ᵥ (aux_sym_4636 τ y + t • aux_sym_4636 τ η)) / 2)) 0 := by
      unfold ex dotProduct; fun_prop
    obtain ⟨κ, d3⟩ : ∃ κ, HasDerivAt (fun t : ℂ => ex (-((aux_decl_363 y + t • aux_decl_363 η) ⬝ᵥ (aux_sym_4636 τ y + t • aux_sym_4636 τ η)) / 2)) κ 0 :=
      ⟨_, d2.hasDerivAt⟩
    refine aux_eq_zero_lem_304 hτ ((smul_eq_zero.1 (h_step_31414 (aux_sym_4636 τ y) (κ - s * ex (-(aux_decl_363 y ⬝ᵥ aux_sym_4636 τ y) / 2))
      (ex (-(aux_decl_363 y ⬝ᵥ aux_sym_4636 τ y) / 2) • aux_sym_4636 τ η) (funext fun c => ?_)).2).resolve_left (aux_ne_zero_lem_866 _))
    obtain ⟨i, rfl⟩ := aux_sym_78.surjective c
    have aux_sym_5663 := ((d3.mul (hasDerivAt_pi.1 d1 (aux_sym_78 i))).const_mul (aux_sym_165 i)).comp_ofReal (z := 0)
    have e1 : ∀ w, aux_sym_347 M τ w i = aux_sym_165 i * (ex (-(aux_decl_363 w ⬝ᵥ aux_sym_4636 τ w) / 2) * matrixComplexDef_77 M τ (aux_sym_4636 τ w) (aux_sym_78 i)) :=
      fun w => by rw [← aux_sym_956.eq_of_complex_lem_548 (aux_sym_347 M τ w), e]; rfl
    have aux_sym_6133 := hd i
    simp only [e1, aux_eq_lem_9407, complex_eq_lem_417, aux_eq_lem_11949, complex_eq_lem_266] at aux_sym_6133
    have aux_sym_7310 := aux_sym_6133.unique aux_sym_5663
    simp only [Function.comp_apply, zero_smul, add_zero] at aux_sym_7310
    refine mul_left_cancel₀ (aux_sym_956.aux_ne_zero_lem_576 i) ?_
    simp only [map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    linear_combination -aux_sym_7310
  · obtain ⟨s, z, h1⟩ := complex_eq_of_mvpoly_eval_lem_6 hF hM h2 hτ (toAuxStruct76 x) (fun h0 => hx (aux_sym_956.complex_injective_lem_2 (by rw [h0, map_zero])))
      fun k P hP aux_sym_6589 => by
        obtain ⟨Q, hQ, aux_sym_1855⟩ := AuxNs394.eval_of_mvpoly_linear_map_lem hP (toAuxStruct76 (g := g) (M := M))
        refine (aux_sym_1855 x).trans (h k Q hQ fun y => (aux_sym_1855 _).symm.trans ?_)
        show eval (toAuxStruct76 (aux_sym_347 M τ y)) P = 0
        rw [e, AuxNs394.eq_of_mvpoly_lem_166 hP, aux_sym_6589, mul_zero]
    obtain ⟨y, rfl⟩ := eq_of_complex_lem_856 hτ z
    have h3 : x = (s / ex (-(aux_decl_363 y ⬝ᵥ aux_sym_4636 τ y) / 2)) • aux_sym_347 M τ y :=
      aux_sym_956.complex_injective_lem_2 (by rw [map_smul, e, smul_smul, div_mul_cancel₀ _ (aux_ne_zero_lem_866 _), h1])
    exact ⟨y, _, fun h0 => hx (by rw [h3, h0, zero_smul]), h3⟩

end aux_sym_2832.B
