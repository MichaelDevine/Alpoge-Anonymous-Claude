import Proofs.MatrixLinear.KDefsAbsNeZero
import Proofs.PolynomialRings.CPolynomialRingsEqPart8
import Proofs.PolynomialRings.CPolynomialRings198
import Proofs.PolynomialRings.CArtinGaloisStruct2

set_option autoImplicit false
noncomputable section

open MvPolynomial NumberField SmoothHypersurfaces SmoothHypersurfaces.EffectiveForm ProjectiveVarieties.E ProjectiveVarieties.B ProjectiveVarieties.C
open Filter hiding map

namespace ProjectiveVarieties.K.GeneralPosition

def ArtinGaloisNs42 (D : ArtinGaloisNs2300) (k E : ℕ) : Prop := 0 < D.a ∧ D.n + 1 ≤ D.N → (∀ j, (D.G j).IsHomogeneous D.d) →
  (∀ e ≤ k, IsProdExistsPred14 (D.N - (D.n + 1)) D.d e D.G) → IsTotDegExistsPred2 k D.G → IsDerivSumExistsPred2 D.n D.d D.a D.e D.G →
  IsAbelianHeightsEqPred1146 (artinGaloisDef_934 D.y) (D.N - (D.n + 1)) D.e D.G → ∃ p ≤ k, ∃ τ : Fin p → ℂ, IsArtinGaloisExistsPred86 E k D.y τ ∧ IsAbsExistsPred196 D.n k D.G D.y τ

theorem all : PolynomialRingsStruct340 → IsPolynomialRingsExistsPred294 → IsAbelianHeightsLtPred36 → IsPrimeIffPred8 → ValAbsStruct4 → ValAbsStruct6 → IsAbelianHeightsEventuallyPred → IsAbelianHeightsExistsPred66 → E.CompleteVarieties ArtinGaloisNs42 := by
  rintro o fb subsetLogPrice ii matrix_linear_eq_zero_of_norm_lem_2 linear_recurrence_eq_zero_of_submodule_matrix_lem_4 bi matrix_linear_iff_lem_120 ⟨s, N, n, d, a, b, e, T, G, y, g⟩
  by_cases h1 : ∀ k, IsProdExistsPred14 (N - (n + 1)) d k G
  swap
  · obtain ⟨k, hk⟩ := not_forall.1 h1
    exact ⟨k, fun _ _ _ h => (hk (h k le_rfl)).elim⟩
  by_cases h2 : ∀ k, IsTotDegExistsPred2 k G
  swap
  · obtain ⟨k, hk⟩ := not_forall.1 h2
    exact ⟨k, fun _ _ _ _ h => (hk h).elim⟩
  by_cases h3 : (0 < a ∧ n + 1 ≤ N) ∧ (∀ j, (G j).IsHomogeneous d) ∧ IsDerivSumExistsPred2 n d a e G ∧ IsAbelianHeightsEqPred1146 (artinGaloisDef_934 y) (N - (n + 1)) e G
  swap
  · exact ⟨0, fun _ p q _ _ r t => (h3 ⟨p, q, r, t⟩).elim⟩
  obtain ⟨⟨a0, hN⟩, hG, gt, rc⟩ := h3
  have matrix_linear_le_lem_2338 := (o.polynomial_rings_iff_of_mvpoly_poly_lem_10 N d ℂ _ G hG _).2 h1
  have pr := (ii N d ℂ _ G hG _ matrix_linear_le_lem_2338).2 h2
  have fa : IsMatrixLinearExistsPred82 n d 0 0 G := ⟨hG, matrix_linear_le_lem_2338, 0, (o.val_fld_4548 N d ℂ _ G hG n 0 0 0 hN matrix_linear_le_lem_2338).1 ⟨fun _ _ => 1,
    fun _ _ => by simpa using isHomogeneous_one (Fin N) ℂ, fun x _ => ⟨⟨⟨n, hN⟩, Fin.elim0, by simp⟩,
      fun _ _ _ _ _ _ => by simp⟩⟩⟩
  obtain ⟨K, _, _, _, z, rfl, top⟩ := SmoothHypersurfaces.EffectiveForm.ArtinGaloisNs714.gen y
  have sub : ∀ O : Set K, 0 ∈ O → (∀ i, z i ∈ O) → artinGaloisDef_934 (algebraMap K ℂ ∘ z) ⊆ algebraMap K ℂ '' O := fun O convexMeasureDef_642 l => by
    rintro _ (rfl | ⟨i, rfl⟩)
    exacts [⟨0, convexMeasureDef_642, map_zero _⟩, ⟨z i, l i, rfl⟩]
  obtain ⟨G₀, rfl, hG₀⟩ := MatrixLinearNs2768.ideal_prime_eq_zero_lem (algebraMap K ℂ) G
    (fun j α => Set.image_subset_range _ _ (sub Set.univ trivial (fun _ => trivial) ((rc.1 j).2 α))) hG
  obtain ⟨φ, hφ⟩ := MatrixLinearNs2768.lift (K := K)
  have f₀ := MatrixLinearNs2768.lin_indep_exists_lem o.val_fld_6188 _ G₀ hG₀ fa
  obtain ⟨R, _, _, x, g₀, t₀, ge⟩ := o.val_fld_1260 N n d K _ G₀ f₀ (MatrixLinearNs2768.card_abs_prod_le_lem o.field o.gen φ _ (by rwa [MatrixLinearNs2768.matrix_det_ne_zero_of_lin_indep_lem_4, hφ]))
  obtain ⟨pt, -, -, ex⟩ := o.val_fld_4734 N d K R _ G₀ x hG₀ g₀
  obtain ⟨R₁, _, _, j₁, l₁⟩ := (ex _ (algebraMap K (AlgebraicClosure K))).1
  obtain ⟨R₂, _, _, j₂, l₂⟩ := (ex ℂ (algebraMap K ℂ)).1
  obtain ⟨g₂, -, q₂⟩ := (ex ℂ _).2 R₂ j₂ ge l₂
  obtain ⟨w, hw⟩ := MatrixLinearNs2768.ArtinGaloisStruct2 (l₂.2.2.trans t₀)
  obtain ⟨D, hD⟩ := (o.matrixLinearDef_1116 ℂ R₂ (o.val_fld_4734 N d ℂ R₂ _ _ _ hG g₂).2.1 (Fin n) w hw).1.exists
  obtain ⟨p, m, τ, π, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670, core_arithmetic_le_lem_3792⟩ := fb N n d K R R₁ _ _ z G₀ x j₁ top f₀ pt t₀ ge
    (q₂.1 (subsetLogPrice N n d ℂ R₂ _ _ _ w D fa g₂ hD a e a0 gt)) l₁
  obtain ⟨M, f, linear_recurrence_eq_lem_96, fr⟩ := matrix_linear_eq_zero_of_norm_lem_2 K p m {Set.range z} τ π (IntermediateField.fg_def.2 ⟨_, Set.finite_range z, top⟩)
    (Set.finite_singleton _) (fun T q => by rw [q]; exact ⟨Set.finite_range z, top⟩) core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 fun O hO => by
      have h := core_arithmetic_le_lem_3792 O hO
      rw [show {u | (∀ i, z i ∈ O) ∧ IsPolynomialRingsExistsPred106 (N - (n + 1)) O G₀ → O.valuation u = 1} =
        {u | (∀ i, z i ∈ O) → O.valuation u = 1} from Set.ext fun u => ⟨fun k l => k ⟨l,
          (matrix_linear_iff_lem_120.1 N _ e K ℂ _ _ G₀).2 O _ (sub O O.zero_mem l) rc⟩, fun k l => k l.1⟩] at h
      simpa only [Set.mem_singleton_iff, exists_eq_left, Set.range_subset_iff, SetLike.mem_coe] using h
  have c1 := linear_recurrence_eq_zero_of_submodule_matrix_lem_4 _ K p M z τ f top core_arithmetic_le_lem_4728 linear_recurrence_eq_lem_96 fun O q => by
    simpa only [Set.mem_singleton_iff, exists_eq_left, Set.range_subset_iff, SetLike.mem_coe] using fr O q
  have c2 := bi N n d p _ K R₁ _ φ z τ (complexAnalyticDef_134 _ G₀) _ top (fun j => (hG₀ j).map _) ((ex _ _).2 R₁ j₁ ge l₁).1 (l₁.2.2.trans t₀) core_arithmetic_le_lem_3670
  rw [MatrixLinearNs2768.matrix_det_ne_zero_of_lin_indep_lem_4, ← Function.comp_assoc, ← Function.comp_assoc, ← RingHom.coe_comp, hφ] at c2
  obtain ⟨k, ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩, linear_recurrence_eq_lem_320⟩ := ((c1.and c2).and (eventually_ge_atTop p)).exists
  exact ⟨k, fun E _ _ _ _ _ _ => ⟨p, linear_recurrence_eq_lem_320, _, ((o.transfer _ K ℂ _ E k p z).2 _).2 ⟨τ, rfl, linear_recurrence_eq_lem_486 E⟩, linear_recurrence_eq_lem_500⟩⟩


theorem polynomial_rings_eq_lem_2166 : PolynomialRingsStruct340 → IsAbelianHeightsLePred102 → IsPrimeIffPred8 → IsLogHeightDiscrFinrankExistsPred8 → IsLogHeightFinrankLePred6 → IsAbelianHeightsExistsPred66 → PolynomialRingsNs1106 ArtinGaloisNs42 → IsDiscrFinrankLogLePred4 := by
  rintro o ⟨cm, pm, hm⟩ ir ⟨E, pE, ch, absDef_232, hh⟩ ⟨IsCoreArithmeticLtPred24, pb, hb⟩ ⟨r1, ce, combinatorics_graph_eq_lem_5482, r2⟩ polynomial_rings_eq_lem_4466
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((o.val_fld_2690 _ _).2 a b).1
  obtain ⟨cf, pf, hf⟩ := polynomial_rings_eq_lem_4466 (fun _ k => E k) (pE.to_comp.comp Computable.snd).to₂
  obtain ⟨g, logSuppCoeffDef, coreArithmeticDef_2634, matrixLinearDef_900⟩ := o.val_fld_3220 (fun u => (2 * u) ^ ch u)
    ((o.val_fld_2690 _ _).2 ((o.val_fld_2690 _ _).2 (Computable.const 2) Computable.id).2.1 absDef_232).2.2.1
  obtain ⟨e₀, p0, e0⟩ : ∃ e₀ : ℕ → ℕ, Computable e₀ ∧ ∀ σ, e₀ σ = ce (σ + σ + 1) :=
    ⟨_, combinatorics_graph_eq_lem_5482.comp (ad (ad .id .id) (.const 1)), fun _ => rfl⟩
  obtain ⟨s₁, p1, e1⟩ : ∃ s₁ : ℕ → ℕ, Computable s₁ ∧ ∀ σ, s₁ σ = σ + σ + cm σ + e₀ σ + e₀ σ :=
    ⟨_, ad (ad (ad (ad .id .id) pm) p0) p0, fun _ => rfl⟩
  obtain ⟨s₂, p2, e2⟩ : ∃ s₂ : ℕ → ℕ, Computable s₂ ∧ ∀ σ, s₂ σ = s₁ σ + cf (s₁ σ) + cf (s₁ σ) :=
    ⟨_, ad (ad p1 (pf.comp p1)) (pf.comp p1), fun _ => rfl⟩
  refine ⟨fun σ => IsCoreArithmeticLtPred24 (s₂ σ) * (g (s₂ σ) + 1), ((o.val_fld_2690 _ _).2 (pb.comp p2) (ad (logSuppCoeffDef.comp p2) (.const 1))).2.1, ?_⟩
  intro σ N n d s M K _ _ G hσ M0 mvpolyPolyDef_182 gt go
  have nN := ((o.witt_subspace_eq_of_mvpoly_poly_lem_350 N n K _).2 ((o.witt_subspace_eq_of_mvpoly_poly_lem_350 N n K _).1 d 0 0 mvpolyPolyDef_182).1).2.2 inferInstance
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  obtain ⟨e, le, y, rc, polynomial_rings_eq_lem_7340⟩ := r2 (σ + σ + 1) N _ d (s + 1) M K G (by omega) M0 gt.1.1 go
  have tensor_liouville_eq_lem_788 := (r1 N _ e K ℂ _ φ G).1 _ rc
  rw [artinGaloisDef_934, Set.image_insert_eq, map_zero, ← Set.range_comp] at tensor_liouville_eq_lem_788
  have fa := ((o.gen N K _ G).2.2.2 ℂ φ).2.2.2 n d 0 0 gt.1
  have prop_fld_1252 := ((o.sat N K _).2.2.2.2.2.2 ℂ φ).2.2.2.2 n d 0 0 mvpolyPolyDef_182
  rw [PolynomialRingsNs38.polynomial_rings_eq_lem_5510 o] at prop_fld_1252
  have pr : (IsAbsExistsPred10 (gen (complexAnalyticDef_134 φ G))).IsPrime := by
    obtain ⟨P, a, b, -⟩ := mvpolyPolyDef_182.integral ℂ φ
    rwa [← PolynomialRingsNs38.polynomial_rings_eq_lem_5510 o, ← show P = IsAbsExistsPred10 _ from Ideal.ext b]
  have ga : IsDerivSumExistsPred2 n d (cm σ) e (complexAnalyticDef_134 φ G) := by
    obtain ⟨linear_recurrence_eq_lem_96, R, _, _, x, g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278⟩ := gt
    obtain ⟨⟨R', _, _, j, matrix_det_prod_eq_lem_42⟩, up⟩ := (o.val_fld_4734 N d K R _ G x linear_recurrence_eq_lem_96.1 g1).2.2.2 ℂ φ
    obtain ⟨a, -, b⟩ := up R' j coreArithmeticDef_2204 matrix_det_prod_eq_lem_42
    obtain ⟨z, hz⟩ := PolynomialRingsNs38.ArtinGaloisStruct2 (matrix_det_prod_eq_lem_42.2.2.trans g2)
    have := charZero_of_injective_algebraMap (algebraMap ℂ R').injective
    obtain ⟨D, hD⟩ := (o.val_fld_4424 ℂ R').2.1 n z hz.1
    refine (hm σ).2 N n d ℂ R' _ _ _ z D fa a ⟨(o.val_fld_4734 N d ℂ R' _ _ _ fa.1 a).2.1, hz, hD⟩ (by omega) prop_fld_1252 (b.2 artin_galois_eq_lem_10278) e fun l => ?_
    obtain ⟨q, -, u⟩ := tensor_liouville_eq_lem_788.2 l
    exact Ideal.mem_span_range_iff_exists_fun.2 ⟨q, u.symm⟩
  have a0 := e0 σ
  have a1 := e1 σ
  have a2 := e2 σ
  obtain ⟨k, abs_exists_lem_148, h⟩ := hf (s₁ σ) ⟨s, N, n, d, cm σ, 0, e, ce (σ + σ + 1), complexAnalyticDef_134 φ G, φ ∘ y, 1⟩ ⟨show s + N + n + d + cm σ + 0 + e + ce (σ + σ + 1) ≤ s₁ σ by omega,
    fun j => (fa.1 j).totalDegree_le.trans (show d ≤ s₁ σ by omega)⟩
  obtain ⟨p, lp, τ, c1, c2⟩ := h ⟨(hm σ).1, nN⟩ fa.1 (fun e _ => (o.polynomial_rings_iff_of_mvpoly_poly_lem_10 N d ℂ _ _ fa.1 _).1 fa.2.1 e)
    ((ir N d ℂ _ _ fa.1 _ fa.2.1).1 pr k) ga tensor_liouville_eq_lem_788
  obtain ⟨τ, rfl, matrix_linear_eq_lem_12938⟩ := ((o.transfer _ K ℂ φ _ k p y).2 τ).1 c1
  have l1 : (1 : ℝ) ≤ 1 + Real.log M + Real.log |(discr K : ℝ)| := by
    rw [Real.log_abs]
    linarith [Real.log_natCast_nonneg M, Real.log_intCast_nonneg (discr K)]
  have hτ := fun a => (hh (s₁ σ + k + k) k p M _ K y τ (by omega) lp M0 matrix_linear_eq_lem_12938 polynomial_rings_eq_lem_7340 a).trans (mul_le_mul_of_nonneg_right
    (show ((2 * Module.finrank ℚ K : ℝ)) ^ ch (s₁ σ + k + k) ≤ ((2 * (s₁ σ + k + k)) ^ ch (s₁ σ + k + k) : ℕ) by
      exact_mod_cast Nat.pow_le_pow_left (by omega) _) (zero_le_one.trans l1))
  beta_reduce
  generalize 1 + Real.log M + Real.log |(discr K : ℝ)| = B at l1 hτ ⊢
  refine PolynomialRingsNs38.up (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) (le_of_eq (by rw [Nat.cast_mul, mul_assoc]))
    (hb (s₂ σ) N n d k _ p K _ φ G y τ ((g (s₂ σ) + 1 : ℕ) * B) (by omega)
      (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 (Nat.succ_pos _)) l1) gt c2 fun a => (hτ a).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (((matrixLinearDef_900 (s₁ σ + k + k)).trans (coreArithmeticDef_2634 (show s₁ σ + k + k ≤ s₂ σ by omega))).trans (Nat.le_succ _))) (zero_le_one.trans l1)))


section
open PolynomialRingsNs1080 PolynomialRingsNs1080.MatrixLinearNs1998 PolynomialRingsNs1080.PolynomialRingsNs918 SmoothHypersurfaces.EffectiveForm.PolynomialRingsNs2192
attribute [local irreducible] IsProdExistsPred14 IsTotDegExistsPred2 IsDerivSumExistsPred2 IsArtinGaloisExistsPred86 IsAbsExistsPred196 IsSumExistsPred2 ArtinGaloisNs846 artinGaloisDef_1548 artinGaloisDef_934 CoreArithmeticNs1462 PolynomialRingsNs1080.MatrixLinearNs1998.WittSubspaceNs282 PolynomialRingsNs1076 PolynomialRingsNs280 SchemesCurvesNs588 ArtinGaloisNs82

theorem polynomial_rings_eq_lem_4466 : PolynomialRingsStruct114 → IsPolynomialRingsEqPred1604 → IsPolynomialRingsEqPred896 → IsPolynomialRingsEqPred178 ArtinGaloisNs42 := by
  intro o gt bi Γ D k hs hN hn hd ha hb he hT hk hG hy hg E hE
  have K : ArtinGaloisNs206 := o.toPolynomialRingsStruct382.toArtinGaloisNs206
  have y := artinGaloisDef_1050 K hN
  have s1 : PolynomialRingsNs1072 Γ fun z => (D z).s + 1 := polynomial_rings_eq_lem_2428 K hs (IsAbelianHeightsLePred24 1)
  have n1 : PolynomialRingsNs1072 Γ fun z => (D z).n + 1 := polynomial_rings_eq_lem_2428 K hn (IsAbelianHeightsLePred24 1)
  have hc : PolynomialRingsNs1072 Γ fun z => (D z).N - ((D z).n + 1) := polynomial_rings_eq_lem_4442 K hN n1
  have matrix_linear_eq_of_matrix_lem_1076 := artinGaloisDef_1050 K s1
  have coreArithmeticDef_1746 := artinGaloisDef_1050 K hT
  have a1 := matrix_linear_eq_lem_6810 K (norm_le_lem_1184 K (IsAbelianHeightsLePred24 1) ha) (norm_le_lem_1184 K n1 hN)
  have sz := (o.val_fld_2000.1 Γ _ coreArithmeticDef_1746).1 (fun z => (D z).y) hy
  have m := polynomial_rings_eq_lem_68 K Γ fun z => Fin ((D z).s + 1)
  have q := fun Z b IsConvexMeasureExistsPred82 hb => (o.val_fld_2000.1 (Γ.primeDef_258 fun z => Fin ((D z).s + 1)) _ (polynomial_rings_eq_lem_6492 K m y)).2 Z (fun z => (D z.1).G z.2) b IsConvexMeasureExistsPred82 hG hb
  have a2 := polynomial_rings_eq_lem_2910 K matrix_linear_eq_of_matrix_lem_1076 (q (fun _ => Set.univ) (fun z => (D z.1).d) (PolynomialRingsNs692.mvpoly_poly_abs_mem_lem_22 K _) (mvpoly_poly_eq_lem_1152 K m hd :)).2.2.1
  have a3 := PolynomialRingsNs1472.polynomial_rings_le_lem_1320 K hk (Φ := fun z e => IsProdExistsPred14 ((D z).N - ((D z).n + 1)) (D z).d e (D z).G) fun Δ σ c e matrix_linear_eq_zero_lem_1192 =>
    (o.val_fld_1594 Δ _ (polynomial_rings_eq_lem_6492 K c matrix_linear_eq_of_matrix_lem_1076) (fun b => (D (σ b)).N) (fun b => (D (σ b)).G) (mvpoly_poly_eq_lem_1152 K c hN :) (PolynomialRingsNs692.mvpoly_poly_eq_lem_222 K c (G := fun z => (D z).G) hG :)
      (fun b => (D (σ b)).N - ((D (σ b)).n + 1)) (fun b => (D (σ b)).d) e (mvpoly_poly_eq_lem_1152 K c hc :) (mvpoly_poly_eq_lem_1152 K c hd :) matrix_linear_eq_zero_lem_1192).1
  have g := gt Γ _ matrix_linear_eq_of_matrix_lem_1076 (fun z => (D z).N) (fun z => (D z).G) hN hG (fun z => (D z).n) (fun z => (D z).d) fun z => (D z).a
  have polynomial_rings_le_lem_1128 := (g k hn hd ha hk).1
  have polynomial_rings_le_lem_1056 := (g (fun z => (D z).e) hn hd ha he).2
  have polynomial_rings_exists_lem_148 := polynomial_rings_eq_lem_2910 K matrix_linear_eq_of_matrix_lem_1076 (q (fun z => artinGaloisDef_934 (D z.1).y) (fun z => (D z.1).e)
    (pS K m (S := fun z => {u : Unit → ℂ | u () ∈ artinGaloisDef_934 (D z).y}) sz :) (mvpoly_poly_eq_lem_1152 K m he :)).2.1
  have sg := (o.val_fld_536.2 Γ _ matrix_linear_eq_of_matrix_lem_1076 (fun z => (D z).N) (fun z => (D z).G) hN hG).2 _ hc
  have coeffSumDef_6 := polynomial_rings_eq_lem_4506 K matrix_linear_eq_of_matrix_lem_1076 (mvpolyPolyIdealDef_200 K (polynomial_rings_eq_lem_2716 K matrix_linear_eq_of_matrix_lem_1076 hc) (polynomial_rings_eq_lem_2716 K y hc))
  have a7 := polynomial_rings_eq_lem_3548 K y (Φ := fun z l => IsSumExistsPred2 (artinGaloisDef_934 (D z).y) (D z).e (artinGaloisDef_1548 ((D z).N - ((D z).n + 1)) (D z).G) (X l ^ (D z).e)) fun Δ σ c l hl => by
    have p := o.val_fld_536.1 Δ _ (polynomial_rings_eq_lem_6492 K c y)
    have x := p.1 l hl
    exact o.val_fld_2000.2.1 Δ _ (polynomial_rings_eq_lem_6492 K c coeffSumDef_6) (fun b => (D (σ b)).N) (fun b => artinGaloisDef_1548 ((D (σ b)).N - ((D (σ b)).n + 1)) (D (σ b)).G) (mvpoly_poly_eq_lem_1152 K c hN :)
      (PolynomialRingsNs692.mvpoly_poly_eq_lem_222 K c (G := fun z => artinGaloisDef_1548 ((D z).N - ((D z).n + 1)) (D z).G) sg :) (fun b => artinGaloisDef_934 (D (σ b)).y) (fun b => (D (σ b)).e)
      (fun b => X (l b) ^ (D (σ b)).e) (pS K c (S := fun z => {u : Unit → ℂ | u () ∈ artinGaloisDef_934 (D z).y}) sz :) (mvpoly_poly_eq_lem_1152 K c he :)
      ((p.2.2.1 _ _ x x).2.2.2.1 (fun b => (D (σ b)).e) (mvpoly_poly_eq_lem_1152 K c he :))
  have core_arithmetic_le_lem_6554 := polynomial_rings_exists_lem_116 K hk (Φ := fun z p => ∃ τ : Fin p → ℂ, IsArtinGaloisExistsPred86 (E z) (k z) (D z).y τ ∧ IsAbsExistsPred196 (D z).n (k z) (D z).G (D z).y τ)
    fun Δ σ c p hp => convexMeasureDef_152 K (artinGaloisDef_1050 K hp) (Φ := fun b τ => IsArtinGaloisExistsPred86 (E (σ b)) (k (σ b)) (D (σ b)).y τ ∧
      IsAbsExistsPred196 (D (σ b)).n (k (σ b)) (D (σ b)).G (D (σ b)).y τ) fun Θ ρ c' τ hτ => by
      have u := computable_eq_lem_48 K c c'
      have v := polynomial_rings_eq_lem_934 K u (x := fun z => (D z).y) hy
      have p' := mvpoly_poly_eq_lem_1152 K c' hp
      exact matrix_linear_eq_lem_6810 K (o.val_fld_4170 Θ _ (polynomial_rings_eq_lem_6492 K u coreArithmeticDef_1746) (fun b => E (σ (ρ b))) (fun b => k (σ (ρ b))) (fun b => p (ρ b)) (fun b => (D (σ (ρ b))).y) τ (mvpoly_poly_eq_lem_1152 K u hE :)
        (mvpoly_poly_eq_lem_1152 K u hk :) p' v hτ) (bi Θ (fun b => D (σ (ρ b))) (fun b => k (σ (ρ b))) (mvpoly_poly_eq_lem_1152 K u hs :) (mvpoly_poly_eq_lem_1152 K u hN :) (mvpoly_poly_eq_lem_1152 K u hn :) (mvpoly_poly_eq_lem_1152 K u hd :)
        (mvpoly_poly_eq_lem_1152 K u ha :) (mvpoly_poly_eq_lem_1152 K u hb :) (mvpoly_poly_eq_lem_1152 K u he :) (mvpoly_poly_eq_lem_1152 K u hT :) (mvpoly_poly_eq_lem_1152 K u hk :) (PolynomialRingsNs692.mvpoly_poly_eq_lem_222 K u (G := fun z => (D z).G) hG :) v
        (polynomial_rings_eq_lem_934 K u (x := fun z (w : Fin (D z).N × Fin (D z).N) => (D z).g w.1 w.2) hg :) (fun b => p (ρ b)) τ p' hτ)
  exact polynomial_rings_eq_lem_78 (IsSubmoduleAbsExistsPred2 K a1 (IsSubmoduleAbsExistsPred2 K a2 (IsSubmoduleAbsExistsPred2 K a3 (IsSubmoduleAbsExistsPred2 K polynomial_rings_le_lem_1128 (IsSubmoduleAbsExistsPred2 K polynomial_rings_le_lem_1056 (IsSubmoduleAbsExistsPred2 K (matrix_linear_eq_lem_6810 K polynomial_rings_exists_lem_148 a7) core_arithmetic_le_lem_6554)))))) fun _ => Iff.rfl

end

theorem core_arithmetic_eq_lem_15276 (o : PolynomialRingsStruct340) (f : PolynomialRingsStruct114) (q : PolynomialRingsStruct406) (polynomial_rings_eq_lem_2330 : E.ArtinGaloisNs50) (fb : IsPolynomialRingsExistsPred294) (matrix_linear_eq_zero_of_norm_lem_2 : ValAbsStruct4) (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 : ValAbsStruct6)
    (ch : IsLogHeightDiscrFinrankExistsPred8) : AbelianHeightsNs558.PolynomialRingsNs966 :=
  have ga := q.gauge o
  have sz := q.val_fld_1464 o (polynomial_rings_eq_lem_2166 o (q.val_fld_24 o ga (q.coreArithmeticDef_2010 o)) (q.val_fld_5734 o) ch (q.val_fld_4020 o) (q.val_fld_1904 o)
    (polynomial_rings_eq_lem_2330 _ (polynomial_rings_eq_lem_4466 f (q.val_fld_3466 f) (q.val_fld_1108 f)) (all o fb (q.val_fld_2602 o ga) (q.val_fld_5734 o) matrix_linear_eq_zero_of_norm_lem_2 linear_recurrence_eq_zero_of_submodule_matrix_lem_4 (q.val_fld_6530 o) (q.val_fld_1904 o))))
    (q.val_fld_6196 o)
  q.effective o sz (q.val_fld_2320 o sz) (q.val_fld_386 o) (q.val_fld_4434 o) (q.val_fld_3454 o)

end ProjectiveVarieties.K.GeneralPosition
