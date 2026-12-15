import Proofs.MatrixLinear.RMatrixLinearLePart2
import Proofs.MatrixLinear.MatrixLinearNs160CardAbsLe
import Proofs.MatrixLinear.ArtinGaloisNs1886MatrixLinearIff
import Proofs.CoreArithmetic.MatrixLinearNs806CoreArithmeticEqPart2
import Proofs.ArtinGalois.MatrixLinearNs1030ArtinGaloisNs818

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs606.R
open Matrix Module NumberField PureShimura.L PureShimura.MatrixLinearNs806 PureShimura.E MatrixLinearNs2372.CurveReduction
open PolynomialRingsNs1684 (ArtinGaloisNs2550 ConvexMeasureSitesNs CoreArithmeticNs24)
open scoped IntermediateField

abbrev IsPolynomialRingsEqPred380 (k : AlgClosureLoc10) : Subgroup (ℂ ≃+* ℂ) := fixingSubgroup (ℂ ≃+* ℂ) (k : Set ℂ)
theorem linear_recurrence_iff_lem_16 {k : AlgClosureLoc10} {σ : ℂ ≃+* ℂ} : σ ∈ IsPolynomialRingsEqPred380 k ↔ ∀ a ∈ k, σ a = a := mem_fixingSubgroup_iff _
open Polynomial in
theorem matrix_linear_eq_lem_6310 (f1 : MatrixLinearNs790.PolynomialRingsNs1186) {k k₂ : AlgClosureLoc10} [FiniteDimensional ℚ k] [FiniteDimensional ℚ k₂] {H : Subgroup (IsPolynomialRingsEqPred380 k)} (i : H.index ≠ 0)
    (h : ∀ g : IsPolynomialRingsEqPred380 k, g.1 ∈ IsPolynomialRingsEqPred380 k₂ → g ∈ H) : ∃ k' : AlgClosureLoc10, FiniteDimensional ℚ k' ∧ k ≤ k' ∧
      finrank ℚ k' ≤ finrank ℚ k * H.index ∧ ∀ g : IsPolynomialRingsEqPred380 k, g.1 ∈ IsPolynomialRingsEqPred380 k' → g ∈ H := by
  classical
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element ℚ k₂
  have h1 : ∀ g : IsPolynomialRingsEqPred380 k, g.1 θ = θ → g ∈ H := fun g e => h g (linear_recurrence_iff_lem_16.2 fun a u => DFunLike.congr_fun
    ((Field.primitive_element_iff_algHom_eq_of_eval' ℚ ℂ (fun _ => IsAlgClosed.splits _) θ).1 hθ
      (a₁ := g.1.toRingHom.toRatAlgHom.comp k₂.val) (a₂ := k₂.val) e) ⟨a, u⟩)
  obtain ⟨O, hO⟩ : ∃ O : Finset ℂ, ∀ z, z ∈ O ↔ ∃ g ∈ H, g.1 θ = z := Set.Finite.exists_finset
    ((Set.finite_range fun φ : k₂ →ₐ[ℚ] ℂ => φ θ).subset fun _ ⟨g, _, e⟩ => ⟨g.1.toRingHom.toRatAlgHom.comp k₂.val, e⟩)
  have h2 : ∀ σ : ℂ ≃+* ℂ, (∏ z ∈ O, (X - C z)).map σ.toRingHom = ∏ z ∈ O, (X - C (σ z)) := fun σ => by simp [Polynomial.map_prod]
  have h3 : ∀ g ∈ H, ∀ j, g.1 ((∏ z ∈ O, (X - C z)).coeff j) = (∏ z ∈ O, (X - C z)).coeff j := fun g u j =>
    (coeff_map g.1.toRingHom j).symm.trans (congrArg (coeff · j) ((h2 g.1).trans (Finset.prod_nbij' g.1 g⁻¹.1
      (fun z v => ((hO z).1 v).elim fun g' w => (hO _).2 ⟨g * g', H.mul_mem u w.1, congrArg g.1 w.2⟩)
      (fun z v => ((hO z).1 v).elim fun g' w => (hO _).2 ⟨g⁻¹ * g', H.mul_mem (H.inv_mem u) w.1, congrArg g⁻¹.1 w.2⟩)
      (fun z _ => g.1.symm_apply_apply z) (fun z _ => g.1.apply_symm_apply z) fun _ _ => rfl)))
  haveI := H.fintypeOfIndexNeZero i
  obtain ⟨k', a1, a2, a3, polynomial_rings_le_lem_1128⟩ := f1 k (∏ z ∈ O, (X - C z)).support (fun j => (∏ z ∈ O, (X - C z)).coeff j)
    (Finset.univ.image fun (q : IsPolynomialRingsEqPred380 k ⧸ H) j => q.out.1 ((∏ z ∈ O, (X - C z)).coeff j)) fun σ u => by
      obtain ⟨g, e⟩ := QuotientGroup.mk_out_eq_mul H ⟨σ, linear_recurrence_iff_lem_16.2 u⟩
      exact Finset.mem_image.2 ⟨_, Finset.mem_univ _, funext fun j => by rw [e]; exact congrArg σ (h3 g.1 g.2 j)⟩
  refine ⟨k', a1, a2, a3.trans (Nat.mul_le_mul_left _ (Finset.card_image_le.trans_eq Nat.card_eq_fintype_card.symm)), fun g u => ?_⟩
  have h4 : (∏ z ∈ O, (X - C z)).map g.1.toRingHom = ∏ z ∈ O, (X - C z) := Polynomial.ext fun j => (coeff_map _ j).trans
    (linear_recurrence_iff_lem_16.1 u _ ((em _).elim (fun v => polynomial_rings_le_lem_1128 ⟨j, v⟩) fun v => notMem_support_iff.1 v ▸ zero_mem k'))
  have h5 := congrArg (eval (g.1 θ)) ((h2 g.1).symm.trans h4)
  rw [eval_prod, eval_prod, Finset.prod_eq_zero ((hO θ).2 ⟨1, H.one_mem, rfl⟩) (by simp), eq_comm, Finset.prod_eq_zero_iff] at h5
  obtain ⟨_, v, e⟩ := h5
  obtain ⟨g', w, rfl⟩ := (hO _).1 v
  rw [eval_sub, eval_X, eval_C, sub_eq_zero] at e
  exact (H.mul_mem_cancel_left (H.inv_mem w)).1 (h1 _ ((congrArg g'⁻¹.1 e).trans (g'.1.symm_apply_apply _)))

variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {y : IsPolynomialRingsEqPred490 D.n ℝ} {k : AlgClosureLoc10}
theorem ncard_supp_eq_zero_of_lin_indep_lem (c2 : F.ArtinGaloisNs674) (h : y ∈ D.X) {β : matrixLinearDef_768 D.n} (b : β ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (e : arithmeticAction β y = y) : β = 1 := by
  have w : D.submoduleAbsDef ⊥ y = {y} := Set.eq_singleton_iff_unique_mem.2 ⟨WittSubspaceNs26.matrix_linear_mem_lem_1500 h, fun x u => sub_eq_zero.1
    ((submodule_iff_lem_198 (W := ⊥)).2 (fun a v => (Submodule.mem_bot ℚ).1 v ▸ funext fun _ => Rat.cast_zero) u.2)⟩
  have := (c2 D ⊥ y β b ⟨WittSubspaceNs26.submodule_eq_zero_lem_40 h, fun _ _ _ => bot_le⟩ (by rw [w, Set.image_singleton, e])).2
  exact Units.ext (ext_iff_mulVec.2 fun a => matrix_inj_eq_lem_4 ((matrix_linear_eq_of_matrix_lem_974 _ a).trans ((this _ (matrix_linear_iff_lem_1120.2 fun x u => by
    rw [(Submodule.mem_bot ℚ).1 u, sum_eq_zero_lem_176, zero_mulVec])).trans (congrArg submoduleDef_248 (one_mulVec a).symm))))
theorem polynomial_rings_eq_lem_5700 (m0 : MatrixLinearNs14) {σ y' u u'} (a : C.SchemesCurvesNs244 σ y y u) (b : C.SchemesCurvesNs244 σ y y' u') :
    ∃ β ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, y' = arithmeticAction β y ∧ ∀ N, 0 < N → MatrixLinearNs774 N (u' N) (β.1 * u N) := by
  simpa using (m0 D (matrixLinearDef_1564 C) σ y y u a).2.1 1 (one_mem _) y' u' ((WittSubspaceNs26.core_arithmetic_eq_lem_248 y).symm ▸ b)
theorem matrix_linear_eq_of_mvpoly_poly_lem_8 (c2 : F.ArtinGaloisNs674) (m0 : MatrixLinearNs14) {σ u u'} (a : C.SchemesCurvesNs244 σ y y u) (b : C.SchemesCurvesNs244 σ y y u') (N : ℕ) (p : 0 < N) : MatrixLinearNs774 N (u' N) (u N) := by
  obtain ⟨β, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := polynomial_rings_eq_lem_5700 m0 a b
  simpa [ncard_supp_eq_zero_of_lin_indep_lem c2 (C.wf _ _ _ _ a).1 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406.symm] using polynomial_rings_eq_lem_3516 N p
theorem core_arithmetic_le_lem_6248 {M M' : ℕ} (d : M ∣ M') : D.core_arithmetic_eq_of_matrix_lem_476 M' ≤ D.core_arithmetic_eq_of_matrix_lem_476 M := Subgroup.closure_mono fun _ h => ⟨h.1, core_arithmetic_eq_lem_21510 d h.2⟩
theorem val_lt_lem_294 (lv : F.CanonicalHeights) (c2 : F.ArtinGaloisNs674) (m0 : MatrixLinearNs14) (matrix_linear_lt_lem_352 : PolynomialRingsNs736) (h : C.ArtinGaloisNs846 k y) {M : ℕ} (p : 0 < M) (d : 3 ∣ M) : ∃ k₂ : AlgClosureLoc10,
    FiniteDimensional ℚ k₂ ∧ ∀ σ ∈ IsPolynomialRingsEqPred380 k₂, ∀ u, C.SchemesCurvesNs244 σ y y u → MatrixLinearNs774 M (u M) 1 := by
  obtain ⟨B, z⟩ := C.base M p d
  haveI := h.2.1
  haveI := IntermediateField.adjoin.finiteDimensional z.isIntegral
  have a1 : ∀ σ : ℂ ≃+* ℂ, σ (C.ζ M) = C.ζ M → ∀ u, C.SchemesCurvesNs244 σ y y u → ∃ β ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, arithmeticAction β y ∈ D.X ∧ MatrixLinearNs774 M (β.1 * u M) 1 ∧
      MatrixLinearNs2372.ConvexMeasureNs1122 (fun i => σ (C.θ M y i)) (C.θ M (arithmeticAction β y)) := fun σ e u m => by
    obtain ⟨y', u', m', c⟩ := (C.ex M σ p d e).1 y h.1
    obtain ⟨β, mvpoly_poly_eq_lem_1986, rfl, polynomial_rings_eq_lem_3516⟩ := polynomial_rings_eq_lem_5700 m0 m m'
    exact ⟨β, mvpoly_poly_eq_lem_1986, (C.wf _ _ _ _ m').2.1, core_arithmetic_dvd_lem_168 (matrix_eq_lem_450 (polynomial_rings_eq_lem_3516 M p)) c, ((C.ex M σ p d e).2 _ _ _ m' c).2.2⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (B.model.ne y h.1)
  have a2 : ∀ i, IsIntegral ℚ (C.θ M y i / C.θ M y j) := fun i => by
    haveI : Countable (matrixLinearDef_768 D.n) := (Units.val_injective (α := CoreArithmeticNs1920 D.n ℤ)).countable (β := Fin D.n → Fin D.n → ℤ)
    refine isIntegral_trans (A := ↥(k ⊔ ℚ⟮C.ζ M⟯)) _ (IsAlgebraic.isIntegral ((MatrixLinearNs2372.F.artin_galois_eq_lem_8254 MatrixLinearNs2372.F.polynomial_rings_eq_lem_770 (k ⊔ ℚ⟮C.ζ M⟯).toSubfield
      N.MatrixLinearNs1030.card_le_of_mvpoly_poly_lem_20).2.1 _ ((Set.countable_range fun β => C.θ M (arithmeticAction β y) i / C.θ M (arithmeticAction β y) j).mono ?_)))
    rintro _ ⟨σ, s, rfl⟩
    obtain ⟨u, m⟩ := (matrix_linear_lt_lem_352 D C k y h).2.1 σ fun a v => s a (le_sup_left (α := AlgClosureLoc10) v)
    obtain ⟨β, -, -, -, b⟩ := a1 σ (s _ (le_sup_right (α := AlgClosureLoc10) (IntermediateField.mem_adjoin_simple_self ℚ _))) u m
    exact ⟨β, (ArtinGaloisNs1886.core_arithmetic_eq_lem_20128 b i j).trans (map_div₀ σ _ _).symm⟩
  refine ⟨.adjoin ℚ (insert (C.ζ M) (Set.range fun i => C.θ M y i / C.θ M y j)), IntermediateField.finiteDimensional_adjoin
    (Set.forall_mem_insert.2 ⟨z.isIntegral, Set.forall_mem_range.2 a2⟩), fun σ s u m => ?_⟩
  replace s := fun a v => linear_recurrence_iff_lem_16.1 s a (IntermediateField.subset_adjoin ℚ _ v)
  obtain ⟨β, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, t, t0, polynomial_rings_exists_lem_690⟩ := a1 σ (s _ (.inl rfl)) u m
  obtain ⟨γ, c1, h_le_hyp_13938⟩ := (B.sep y h.1 _ polynomial_rings_eq_lem_4406).1 ⟨t * σ (C.θ M y j) / C.θ M y j, div_ne_zero (mul_ne_zero t0 (σ.map_ne_zero_iff.2 hj)) hj,
    polynomial_rings_exists_lem_690.trans (funext fun i => by
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, div_mul_comm, ← s (C.θ M y i / C.θ M y j) (.inr ⟨i, rfl⟩),
        mul_left_comm, ← map_mul, div_mul_cancel₀ _ hj])⟩
  obtain rfl : γ = β := inv_mul_eq_one.1 (ncard_supp_eq_zero_of_lin_indep_lem c2 h.1 (mul_mem (inv_mem (core_arithmetic_le_lem_6248 d c1)) mvpoly_poly_eq_lem_1986) (by
    rw [WittSubspaceNs26.core_arithmetic_eq_lem_24950, h_le_hyp_13938, ← WittSubspaceNs26.core_arithmetic_eq_lem_24950, inv_mul_cancel, WittSubspaceNs26.core_arithmetic_eq_lem_248]))
  exact core_arithmetic_dvd_lem_168 (one_mul (u M) ▸ matrix_eq_lem_450 (matrix_dvd_lem_12 (((lv D M).1 γ).1 c1).2 artin_galois_eq_lem_6518) :) polynomial_rings_eq_lem_3516
theorem rep (c2 : F.ArtinGaloisNs674) (m0 : MatrixLinearNs14) (matrix_linear_lt_lem_352 : PolynomialRingsNs736) (MatrixLinearSizeNs : IsMatrixLinearLtPred) (h : C.ArtinGaloisNs846 k y) :
    ∃ ρ : IsPolynomialRingsEqPred380 k → ℕ → CoreArithmeticNs1920 D.n ℤ, (∀ g, C.SchemesCurvesNs244 g.1 y y (ρ g)) ∧ CoreArithmeticNs42 D ρ := by
  choose ρ m using fun g : IsPolynomialRingsEqPred380 k => (matrix_linear_lt_lem_352 D C k y h).2.1 g.1 (linear_recurrence_iff_lem_16.1 g.2)
  exact ⟨ρ, m, fun g => have w := C.wf _ _ _ _ (m g); ⟨w.2.2.1, fun N p => ⟨matrix_linear_eq_of_mvpoly_poly_lem_8 c2 m0 (u := fun _ => 1) ((C.one y h.1 _ _).2
    ⟨1, one_mem _, (WittSubspaceNs26.core_arithmetic_eq_lem_248 y).symm, fun _ _ => artin_galois_eq_lem_6518⟩) (m 1) N p, fun N' d => w.2.2.2.1 N' N p d,
    fun g' => matrix_linear_eq_of_mvpoly_poly_lem_8 c2 m0 (C.mul _ _ _ _ _ _ _ (m g') (m g)) (m (g * g')) N p, fun a => (w.2.2.2.2 N p a).1,
    fun z c => MatrixLinearSizeNs D C _ _ _ _ (m g) z (fun x => ext_iff_mulVec.2 fun b => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, (c x trivial).2 b trivial]) N p⟩⟩⟩
theorem val_le_lem_136 {k' : AlgClosureLoc10} (h : C.ArtinGaloisNs846 k y) (l : k ≤ k') (f : FiniteDimensional ℚ k') : C.ArtinGaloisNs846 k' y :=
  ⟨h.1, f, l h.2.2.1, fun i j => l (h.2.2.2 i j)⟩
theorem inf_place_exp_le_lem_6 {k' : AlgClosureLoc10} {η η' : ℝ} (h : C.PolynomialRingsNs56 k y η) (l : k ≤ k') (e : η ≤ η') : C.PolynomialRingsNs56 k' y η' :=
  ⟨h.1.trans e, h.2.imp fun _ h => ⟨h.1, fun i => ⟨l (h.2 i).1, (h.2 i).2.1, fun σ => ((h.2 i).2.2 σ).trans (Real.exp_le_exp.2 e)⟩⟩⟩
theorem submodule_le_of_witt_mvpoly_lem {p E E' M M' : ℕ} {v : ArtinGaloisNs2550 p} {x : IsPolynomialRingsEqPred490 D.n ℝ} (h : CoreArithmeticNs24 C v E M' x y) (l : E ≤ E') (d : M ∣ M') :
    CoreArithmeticNs24 C v E' M x y := fun κ m f a b => by
  obtain ⟨α, j, a1, a2, a3, ⟨i, A, polynomial_rings_le_lem_1128⟩, polynomial_rings_le_lem_1056⟩ := h κ m f ⟨a.1, a.2.1, fun γ u => a.2.2 γ (core_arithmetic_le_lem_6248 d u)⟩ b
  obtain ⟨c, rfl⟩ := d
  have : (0 : ℝ) < E := Nat.cast_pos.2 ((pow_pos v.hp.1.pos j).trans_le a2)
  refine ⟨α, j, a1, a2.trans l, a3, ⟨i, (c : ℤ) • A, polynomial_rings_le_lem_1128.trans (Matrix.ext fun _ _ => by
    simp only [PolynomialRingsNs1684.matrixMatrixDef_106, Matrix.smul_apply, map_apply, smul_eq_mul]; push_cast; ring)⟩, polynomial_rings_le_lem_1056.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 v.hp.1.pos) (by gcongr))
      (pow_nonneg (Real.iSup_nonneg fun _ => v.ν.nonneg _) κ))⟩
variable (S : WittSubspaceNs1120)
theorem convexMeasureDef_606 (f1 : MatrixLinearNs790.PolynomialRingsNs1186) (lv : F.CanonicalHeights) (c2 : F.ArtinGaloisNs674) (m0 : MatrixLinearNs14) (matrix_linear_lt_lem_352 : PolynomialRingsNs736) (MatrixLinearSizeNs : IsMatrixLinearLtPred) {M Y : ℕ} {𝒢 : MatrixLinearNs556 D M} {η : ℝ}
    (h : (S.C D).ArtinGaloisNs846 k y) (h' : (S.C D).PolynomialRingsNs56 k y η) (p : 0 < M) (d : 3 ∣ M) (g : ∀ ρ : IsPolynomialRingsEqPred380 k → _, (∀ g, (S.C D).SchemesCurvesNs244 g.1 y y (ρ g)) →
      CoreArithmeticNs42 D ρ → ∃ G₁ : Subgroup (IsPolynomialRingsEqPred380 k), G₁.index ≠ 0 ∧ G₁.index ≤ Y ∧ ∀ g ∈ G₁, (ρ g (M ^ 3)).map (Int.cast : ℤ → ZMod (M ^ 3)) ∈ 𝒢) :
    ∃ k' : AlgClosureLoc10, FiniteDimensional ℚ k' ∧ finrank ℚ k' ≤ finrank ℚ k * Y ∧ ∀ (k'' : AlgClosureLoc10) (X : ℝ), FiniteDimensional ℚ k'' → k' ≤ k'' →
      η ≤ X → finrank ℚ k'' ≤ X → MatrixLinearNs2362 S M 𝒢 k'' X y := by
  obtain ⟨ρ, m, r⟩ := rep c2 m0 matrix_linear_lt_lem_352 MatrixLinearSizeNs h
  obtain ⟨G₁, g1, g2, coreArithmeticDef_2204⟩ := g ρ m r
  have core_arithmetic_ne_zero_lem_70 := pow_pos p 3
  obtain ⟨k₂, _, o⟩ := val_lt_lem_294 lv c2 m0 matrix_linear_lt_lem_352 h core_arithmetic_ne_zero_lem_70 (d.trans (dvd_pow_self M three_ne_zero))
  let φ : IsPolynomialRingsEqPred380 k →* CoreArithmeticNs1920 D.n (ZMod (M ^ 3)) := ⟨⟨fun g => (ρ g (M ^ 3)).map (Int.castRingHom _), (matrix_norm_iff_of_prime_lem.1 ((r 1).2 _ core_arithmetic_ne_zero_lem_70).1).trans
    (Matrix.map_one _ (map_zero _) (map_one _))⟩, fun g g' => (matrix_norm_iff_of_prime_lem.1 (((r g).2 _ core_arithmetic_ne_zero_lem_70).2.2.1 g')).trans Matrix.map_mul⟩
  have i := Subgroup.index_dvd_of_le (le_sup_left : G₁ ≤ G₁ ⊔ φ.ker)
  haveI := h.2.1
  obtain ⟨k', a1, a2, a3, polynomial_rings_le_lem_1128⟩ := matrix_linear_eq_lem_6310 f1 (k₂ := k₂) (ne_zero_of_dvd_ne_zero g1 i) fun g u => Subgroup.mem_sup_right
    ((matrix_norm_iff_of_prime_lem.1 (o _ u _ (m g))).trans (Matrix.map_one _ (map_zero _) (map_one _)))
  refine ⟨k', a1, a3.trans (Nat.mul_le_mul_left _ ((Nat.le_of_dvd g1.bot_lt i).trans g2)), fun k'' X f l e e' =>
    ⟨val_le_lem_136 h (a2.trans l) f, inf_place_exp_le_lem_6 h' (a2.trans l) e, e', fun u ⟨σ, s, w⟩ => ?_⟩⟩
  obtain ⟨a, u1, b, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := Subgroup.mem_sup_of_normal_right.1 (polynomial_rings_le_lem_1128 ⟨σ, linear_recurrence_iff_lem_16.2 fun a v => s a (l (a2 v))⟩
    (linear_recurrence_iff_lem_16.2 fun a v => s a (l v)))
  have := congrArg φ wittMvpolyPolyDef_84
  rw [map_mul, core_arithmetic_eq_lem_20322, mul_one] at this
  exact Set.mem_of_eq_of_mem ((matrix_norm_iff_of_prime_lem.1 (matrix_linear_eq_of_mvpoly_poly_lem_8 c2 m0 (m ⟨σ, _⟩) w _ core_arithmetic_ne_zero_lem_70)).trans this.symm) (coreArithmeticDef_2204 a u1)
variable {S} {U 𝔱 : MatrixLinearNs1520 D.n} {t x δ} {E E' : ℕ}
theorem _root_.PureShimura.PolynomialRingsNs606.WittSubspaceNs24.le (h : WittSubspaceNs24 D y U t E x 𝔱 δ) (l : E ≤ E') : WittSubspaceNs24 D y U t E' x 𝔱 δ :=
  ⟨h.tor, ⟨h.reg.1, h.reg.2.1.imp fun _ u => ⟨u.1.trans l, u.2⟩, h.reg.2.2⟩, h.sub⟩
theorem artin_galois_iff_lem_122 (c : D.cen 𝔱 = 𝔱) {z} (u : z ∈ matrixLinearDef_666 𝔱) : ∀ a ∈ 𝔱, CoreArithmeticNs3214 D z a := fun a v =>
  matrix_linear_iff_lem_1038.1 (c.symm ▸ submodule_iff_lem_144 v : matrix_linear_prop_of_prime_lem_26 a ∈ matrixLinearDef_666 (D.cen 𝔱)) z u
theorem _root_.PureShimura.PolynomialRingsNs606.WittSubspaceNs24.prime_spectrum_ideal_norm_ideal_le_lem_2 (val_fld_3436 : F.MatrixLinearNs2856) (h : WittSubspaceNs24 D y U t E x 𝔱 δ) : ∀ z ∈ D.X, W.coreArithmeticDef_224 δ z = z ↔ z = x := by
  have a : ∀ z, W.coreArithmeticDef_224 δ z = z ↔ z ∈ matrixLinearDef_666 𝔱 := fun z => ⟨fun e => matrix_linear_iff_lem_1258.2 fun φ => (h.tor.2.2 _).2 ((matrix_iff_lem_134 φ δ z).symm.trans
    (congrArg _ e)), fun u => (submodule_iff_lem_198 (W := LinearMap.eqLocus (submoduleMatrixMatrixDef_2 δ).mulVecLin LinearMap.id)).2 (fun b v =>
      (matrix_eq_lem_1592 δ b).trans (congrArg matrix_linear_prop_of_prime_lem_26 ((h.tor.2.2 b).1 v))) u⟩
  have b : ∀ z ∈ matrixLinearDef_666 𝔱, MatrixLinearNs806.MatrixLinearNs946 D 𝔱 0 z := fun z u => ⟨mvpoly_poly_iff_lem_62 ▸ zero_mem _, fun c v _ => artin_galois_iff_lem_122 h.tor.2.1 u c v⟩
  exact fun z u => (a z).trans ⟨fun v => MatrixLinearNs160.matrix_linear_eq_lem_3362 val_fld_3436 (abelian_heights_eq_lem_404 h.tor.1) ⟨u, sub_mem v h.tor.1.2.2⟩ (b z v) (b x h.tor.1.2.2),
    fun e => e ▸ h.tor.1.2.2⟩
theorem coprime_prod_exists_lem {q : ℕ} (h : q.Coprime 3) (B : ℕ) : ∃ M₀, 0 < M₀ ∧ 3 ∣ M₀ ∧ M₀.Coprime q ∧ ∀ M ≤ B, 0 < M → M.Coprime q → M ^ 3 ∣ M₀ :=
  ⟨3 * ∏ M ∈ (Finset.Icc 1 B).filter (·.Coprime q), M ^ 3, Nat.mul_pos three_pos (Finset.prod_pos fun _ u =>
    pow_pos (Finset.mem_Icc.1 (Finset.mem_filter.1 u).1).1 3), dvd_mul_right _ _, h.symm.mul_left (Nat.Coprime.prod_left fun _ u =>
      (Finset.mem_filter.1 u).2.pow_left 3), fun _ a b c => (Finset.dvd_prod_of_mem _ (Finset.mem_filter.2
        ⟨Finset.mem_Icc.2 ⟨b, a⟩, c⟩)).mul_left 3⟩

theorem artin_galois_prop_lem_1910 (f1 : MatrixLinearNs790.PolynomialRingsNs1186) (lv : F.CanonicalHeights) (val_fld_3436 : F.MatrixLinearNs2856) (val_fld_3346 : F.PolynomialRingsNs1912) (c2 : F.ArtinGaloisNs674) (m0 : MatrixLinearNs14) (matrix_linear_lt_lem_352 : PolynomialRingsNs736) (t1 : IsMatrixLinearEqPred1402) (core_arithmetic_eq_lem_19620 : IsMatrixLinearEqPred1416)
    (MatrixLinearSizeNs : IsMatrixLinearLtPred) (S : WittSubspaceNs1120) : IsLinearRecurrenceEqPred88 S := by
  intro iso core_arithmetic_prop_lem_2490 core matrix_linear_eq_zero_lem_392 D U₀ D' h_step_hyp_51246 s1 cr s2
  obtain ⟨n, core⟩ := core D D' cr
  obtain ⟨IsSumEqPred54, matrix_linear_eq_zero_lem_392⟩ := matrix_linear_eq_zero_lem_392 D cr n
  obtain ⟨artinGaloisDef_324, iso⟩ := iso D cr
  obtain ⟨c, core⟩ := core ((2 * artinGaloisDef_324 + 4) * IsSumEqPred54)
  obtain ⟨mvpoly_poly_eq_lem_1628, core_arithmetic_prop_lem_2490⟩ := core_arithmetic_prop_lem_2490 (n + 1) D U₀ D' h_step_hyp_51246 s1 cr s2
  haveI : NumberField (⊥ : AlgClosureLoc10) := ⟨⟩
  obtain ⟨c₁, mvpoly_poly_eq_lem_1986⟩ : PolynomialRingsNs1260 fun W => (3 * (W + (NumberField.discr (⊥ : AlgClosureLoc10)).natAbs)) ^ mvpoly_poly_eq_lem_1628 := by pb
  obtain ⟨c₂, polynomial_rings_eq_lem_4406⟩ : PolynomialRingsNs1260 fun W => (3 * ((W + W ^ c₁ + 2) ^ c + W * W ^ c₁ + W)) ^ mvpoly_poly_eq_lem_1628 := by pb
  obtain ⟨c₃, polynomial_rings_eq_lem_3516⟩ : PolynomialRingsNs1260 fun W => (W + W ^ c₁ + W ^ c₂ + 2) ^ c + W ^ c₁ * W ^ c₂ := by pb
  obtain ⟨c₄, polynomial_rings_exists_lem_690⟩ : PolynomialRingsNs1260 fun W => W ^ c₃ * (3 * W ^ c₃ + W) ^ c₃ := by pb
  refine ⟨2 * c₄, fun y hy y' hy' k η U U' t B β e e' ψ core_arithmetic_le_lem_4728 h1 core_arithmetic_le_lem_2850 h2 gp ex deriv_norm_integral_le_lem_2 absDef_436 abs_exists_lem_148 => ?_⟩
  specialize core_arithmetic_prop_lem_2490 y hy y' hy' k η U U' t B β e e' ψ core_arithmetic_le_lem_4728 h1 core_arithmetic_le_lem_2850 h2 gp ex deriv_norm_integral_le_lem_2 absDef_436 abs_exists_lem_148
  have x0 : ∀ W : ℕ, finrank ℚ k + η + B + 2 ≤ W → finrank ℚ k ≤ W ∧ B ≤ W ∧ 2 ≤ W ∧ η ≤ W := fun W w => by
    have := h1.1
    have : (0 : ℝ) ≤ B := B.cast_nonneg
    have : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
    exact ⟨Nat.cast_le.1 (show (_ : ℝ) ≤ _ by linarith), Nat.cast_le.1 (show (_ : ℝ) ≤ _ by linarith),
      Nat.cast_le.1 (show ((2 : ℕ) : ℝ) ≤ _ by push_cast; linarith), by linarith⟩
  have core_arithmetic_le_lem_5742 : (2 : ℝ) ≤ finrank ℚ k + η + B + 2 := le_add_of_nonneg_left (by have := h1.1; positivity)
  beta_reduce at core_arithmetic_prop_lem_2490 ⊢
  generalize (finrank ℚ k + η + B + 2 : ℝ) = X at core_arithmetic_prop_lem_2490 x0 core_arithmetic_le_lem_5742
  have IsMvpolyPolyCardExistsPred10 : ∀ (d : ℤ) (r W W' a : ℕ), X ≤ W → W ≤ W' → d.natAbs ≤ W' → r ≤ W' →
      (a : ℝ) ≤ (X + Real.log |(d : ℝ)| + Real.log r) ^ mvpoly_poly_eq_lem_1628 → a ≤ (3 * W') ^ mvpoly_poly_eq_lem_1628 := fun d r W W' a abelianHeightsDef_260 complexAnalyticDef_38 complexAnalyticDef_128 complexAnalyticDef_66 h => by
    rw [← Int.cast_abs, ← Nat.cast_natAbs] at h
    rw [← Nat.cast_le (α := ℝ)] at complexAnalyticDef_38 complexAnalyticDef_128 complexAnalyticDef_66 ⊢
    have := Real.log_le_self (Nat.cast_nonneg d.natAbs)
    have := Real.log_le_self (Nat.cast_nonneg r)
    exact h.trans ((pow_le_pow_left₀ (by positivity) (by push_cast; linarith) mvpoly_poly_eq_lem_1628).trans_eq (Nat.cast_pow _ _).symm)
  have fx : ∀ {z} {V : MatrixLinearNs1520 D.n} {σ u}, (∀ a ∈ V, CoreArithmeticNs3214 D z a) → (S.C D).SchemesCurvesNs244 σ z z u → IsMatrixLtPred28 V u := fun h m N p a v i =>
    t1 D _ _ _ _ m a (h _ v) N i p
  have pair : ∀ W r : ℕ, X ≤ W → r ≤ W → 0 < r → 3 ∣ r → ∃ q N, q.Coprime r ∧ N + q ≤ W ^ c₃ ∧ IsMatrixExistsPred156 ψ q N := fun W r abelianHeightsDef_260 complexAnalyticDef_38 abelianHeightsDef_526 matrix_linear_le_lem_238 => by
    obtain ⟨complexAnalyticDef_128, complexAnalyticDef_66, h_le_hyp_11112, mvpolyPolyDef_388⟩ := x0 W abelianHeightsDef_260
    obtain ⟨p, v, E₁, P, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := core_arithmetic_prop_lem_2490 ⊥ r (by simp) abelianHeightsDef_526
    replace p2 := (IsMvpolyPolyCardExistsPred10 _ r W _ (p + E₁) abelianHeightsDef_260 le_self_add le_add_self (complexAnalyticDef_38.trans le_self_add) (by exact_mod_cast p2)).trans (mvpoly_poly_eq_lem_1986 W h_le_hyp_11112)
    obtain ⟨K, _, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := core y y' U U' t W β e e' ψ P ⟨⟨gp.IsSumPrimeExistsPred2.1, gp.IsSumPrimeExistsPred2.2.imp fun _ u => ⟨u.1.trans complexAnalyticDef_66, u.2⟩⟩, gp.core_arithmetic_eq_lem_13896.1,
      fun i => (gp.core_arithmetic_eq_lem_13896.2.1 i).trans (Int.ofNat_le.2 complexAnalyticDef_66), gp.core_arithmetic_eq_lem_13896.2.2⟩ ex (deriv_norm_integral_le_lem_2.imp fun _ u => ⟨u.1.trans complexAnalyticDef_66, u.2⟩) absDef_436
    have c1 := v.hp.1.coprime_iff_not_dvd.2 p1
    obtain ⟨x, 𝔱, δ, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, -⟩ := core_arithmetic_ne_zero_lem_70 3 ⟨three_pos, dvd_rfl, (c1.coprime_dvd_right matrix_linear_le_lem_238).symm⟩
    have linear_recurrence_eq_lem_320 := (linear_recurrence_eq_lem_500 p E₁ x 𝔱 δ v.hp.1 witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334).1.trans (Nat.pow_le_pow_left (show _ ≤ W + W ^ c₁ + 2 by omega) c)
    obtain ⟨p', v', E₂, P', matrix_linear_le_lem_512, core_arithmetic_iff_lem_736, matrix_linear_eq_lem_10522⟩ := core_arithmetic_prop_lem_2490 K (r * p) (linear_recurrence_eq_lem_486.trans n.le_succ) (Nat.mul_pos abelianHeightsDef_526 v.hp.1.pos)
    replace core_arithmetic_iff_lem_736 := (IsMvpolyPolyCardExistsPred10 _ _ W _ (p' + E₂) abelianHeightsDef_260 le_add_self (linear_recurrence_eq_lem_320.trans (le_self_add.trans le_self_add)) ((Nat.mul_le_mul complexAnalyticDef_38
      (le_self_add.trans p2)).trans (le_add_self.trans le_self_add)) (by exact_mod_cast core_arithmetic_iff_lem_736)).trans (polynomial_rings_eq_lem_4406 W h_le_hyp_11112)
    have matrix_linear_eq_lem_12938 := c1.mul_left (v'.hp.1.coprime_iff_not_dvd.2 matrix_linear_le_lem_512).coprime_mul_right_right
    have ne : p ≠ p' := fun e => matrix_linear_le_lem_512 (e ▸ dvd_mul_left p r)
    have matrixLinearDef_216 := isLeast_csInf (s := {N | IsMatrixExistsPred156 ψ (p * p') N}) (matrix_linear_exists_of_matrix_lem_32 val_fld_3346 gp.IsSumPrimeExistsPred2.1.1 ex.1 absDef_436 _)
    generalize sInf {N | IsMatrixExistsPred156 ψ (p * p') N} = N at matrixLinearDef_216
    obtain ⟨M₀, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812⟩ := coprime_prod_exists_lem (matrix_linear_eq_lem_12938.coprime_dvd_right matrix_linear_le_lem_238) (N ^ c)
    obtain ⟨x, 𝔱, δ, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, -, core_arithmetic_exists_lem_1208, -⟩ := core_arithmetic_ne_zero_lem_70 M₀ ⟨m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914.coprime_mul_right_right⟩
    obtain ⟨x', val_fld_846, δ', -, polynomial_rings_eq_lem_2634, core_arithmetic_eq_lem_8902, h_le_hyp_9824, -, core_arithmetic_exists_lem_160⟩ := matrix_linear_eq_lem_10522 M₀ ⟨m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914.coprime_mul_left_right⟩
    replace core_arithmetic_exists_lem_182 := core_arithmetic_exists_lem_182.le (E' := E₁ + E₂) le_self_add
    replace polynomial_rings_eq_lem_2634 := polynomial_rings_eq_lem_2634.le (E' := E₁ + E₂) le_add_self
    refine ⟨p * p', N, matrix_linear_eq_lem_12938, le_trans (Nat.add_le_add ?_ (Nat.mul_le_mul (le_self_add.trans p2) (le_self_add.trans core_arithmetic_iff_lem_736))) (polynomial_rings_eq_lem_3516 W h_le_hyp_11112), matrixLinearDef_216.1⟩
    obtain h | ⟨D₁, Γ, M, A, 𝒢, Y, d, R, g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278, artin_galois_eq_lem_1364, artin_galois_eq_lem_4184, matrix_linear_eq_lem_266, matrix_linear_eq_lem_11610, finrank_eq_lem_10⟩ := (linear_recurrence_eq_lem_500 p _ x 𝔱 δ v.hp.1 witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182
      (matrix_linear_ne_zero_lem_334.imp fun _ u => ⟨u.1.trans le_self_add, u.2⟩)).2 p' x' val_fld_846 δ' N v'.hp.1 ne (matrix_linear_eq_lem_12938.coprime_dvd_right matrix_linear_le_lem_238) polynomial_rings_eq_lem_2634
        (core_arithmetic_eq_lem_8902.imp fun _ u => ⟨u.1.trans le_add_self, u.2⟩) h_le_hyp_9824 matrixLinearDef_216
    · exact h.trans (Nat.pow_le_pow_left (by omega) c)
    have core_arithmetic_le_lem_1694 : ∀ a i, a ≤ Y ^ i → i ≤ 2 * artinGaloisDef_324 + 4 → (a : ℝ) ≤ Y ^ (2 * artinGaloisDef_324 + 4) := fun a i u w => by
      exact_mod_cast u.trans (Nat.pow_le_pow_right (by omega) w)
    have sp : ∀ {x h_step_hyp_8978 δ}, WittSubspaceNs24 D y U t (E₁ + E₂) x h_step_hyp_8978 δ → h_step_hyp_8978 = 𝔱 ∨ h_step_hyp_8978 = val_fld_846 → ∃ k' : AlgClosureLoc10, FiniteDimensional ℚ k' ∧
        finrank ℚ k' ≤ Y ^ (artinGaloisDef_324 + 1) ∧ ∀ k'' : AlgClosureLoc10, FiniteDimensional ℚ k'' → k' ≤ k'' → (finrank ℚ k'' : ℝ) ≤ Y ^ (2 * artinGaloisDef_324 + 4) →
          MatrixLinearNs2362 S M 𝒢 k'' (Y ^ (2 * artinGaloisDef_324 + 4)) x := fun T o => by
      obtain ⟨N', n1, polynomial_rings_not_lem_24⟩ := T.reg.2.1
      obtain ⟨k₁, a1, a2, a3⟩ := iso _ _ N' T.reg.1 polynomial_rings_not_lem_24 T.tor.1.1 (T.prime_spectrum_ideal_norm_ideal_le_lem_2 val_fld_3436)
      have polynomial_rings_le_lem_1128 := Nat.pow_le_pow_left (show N' + 2 ≤ Y by omega) artinGaloisDef_324
      obtain ⟨k', polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148, a7⟩ := convexMeasureDef_606 S f1 lv c2 m0 matrix_linear_lt_lem_352 MatrixLinearSizeNs a1 a3 g1.2.2.1.1 g1.2.2.1.2.1 fun ρ m r => finrank_eq_lem_10 _ ρ (fun _ _ => 0) r
        (o.elim (fun e => .inl fun g => e ▸ fx (artin_galois_iff_lem_122 T.tor.2.1 T.tor.1.2.2) (m g))
          fun e => .inr (.inl fun g => e ▸ fx (artin_galois_iff_lem_122 T.tor.2.1 T.tor.1.2.2) (m g)))
      exact ⟨k', polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148.trans (Nat.mul_le_mul_right Y (a2.trans polynomial_rings_le_lem_1128)), fun k'' f l =>
        a7 k'' _ f l (by exact_mod_cast core_arithmetic_le_lem_1694 _ _ polynomial_rings_le_lem_1128 (by omega))⟩
    obtain ⟨k₁, _, a1, a2⟩ := sp core_arithmetic_exists_lem_182 (.inl rfl)
    obtain ⟨k₂, _, a3, polynomial_rings_le_lem_1128⟩ := sp polynomial_rings_eq_lem_2634 (.inr rfl)
    obtain ⟨ρ', m', r'⟩ := rep c2 m0 matrix_linear_lt_lem_352 MatrixLinearSizeNs core_arithmetic_le_lem_2850
    obtain ⟨k₃, _, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148⟩ := convexMeasureDef_606 S f1 lv c2 m0 matrix_linear_lt_lem_352 MatrixLinearSizeNs core_arithmetic_le_lem_4728 h1 g1.2.2.1.1 g1.2.2.1.2.1 fun ρ m r => finrank_eq_lem_10 _ ρ ρ' r (.inr (.inr ⟨r', fun g =>
      ⟨core_arithmetic_eq_lem_19620 D _ _ _ _ U (m g) gp.IsSumPrimeExistsPred2.1.1, fx (fun a u => gp.core_arithmetic_eq_lem_13896.1.2 a u.1 ((matrix_eq_lem_1910 _ _).trans (neg_eq_zero.2 u.2))) (m g),
        abs_exists_lem_148 _ _ _ (linear_recurrence_iff_lem_16.1 g.2) (m g) (m' g)⟩⟩))
    have a7 := core_arithmetic_le_lem_1694 _ _ ((IntermediateField.finrank_sup_le (k₁ ⊔ k₂) k₃).trans ((Nat.mul_le_mul ((IntermediateField.finrank_sup_le
      k₁ k₂).trans (Nat.mul_le_mul a1 a3)) (polynomial_rings_le_lem_1056.trans (Nat.mul_le_mul_right Y (show _ ≤ Y by omega)))).trans_eq (by ring))) le_rfl
    have core_arithmetic_le_lem_6554 := core_arithmetic_le_lem_1694 Y 1 (pow_one Y).ge (by omega)
    have artin_galois_le_lem_2288 := val_fld_1812 M artin_galois_eq_lem_10278 g1.2.2.1.1 coreArithmeticDef_2204
    obtain ⟨f1, f2, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836, linear_recurrence_eq_lem_360, linear_recurrence_iff_lem_14, ι, Y', matrix_linear_eq_zero_lem_944, core_arithmetic_eq_lem_2278, core_arithmetic_eq_lem_20046⟩ := g1
    have := matrix_linear_eq_zero_lem_392 D₁ _ Γ M A 𝒢 (k₁ ⊔ k₂ ⊔ k₃) x y x' p p' v v' _ Y d R ⟨f1, f2, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836.trans core_arithmetic_le_lem_6554, linear_recurrence_eq_lem_360.trans core_arithmetic_le_lem_6554, linear_recurrence_iff_lem_14.trans core_arithmetic_le_lem_6554, ι, Y', matrix_linear_eq_zero_lem_944,
      core_arithmetic_eq_lem_2278.trans core_arithmetic_le_lem_6554, core_arithmetic_eq_lem_20046⟩ g2 (a2 _ inferInstance (le_sup_left.trans le_sup_left) a7) (polynomial_rings_exists_lem_148 _ _ inferInstance le_sup_right
        (mvpolyPolyDef_388.trans (core_arithmetic_le_lem_1694 W 1 (by rw [pow_one]; omega) (by omega))) a7) (polynomial_rings_le_lem_1128 _ inferInstance (le_sup_right.trans le_sup_left) a7) ne coreArithmeticDef_2204
      (by exact_mod_cast core_arithmetic_le_lem_1694 (E₁ + E₂ + Y + p + p') 2 (by nlinarith) (by omega)) (submodule_le_of_witt_mvpoly_lem core_arithmetic_exists_lem_1208 le_self_add artin_galois_le_lem_2288)
      (submodule_le_of_witt_mvpoly_lem core_arithmetic_exists_lem_160 le_add_self artin_galois_le_lem_2288) matrix_linear_eq_lem_266 matrix_linear_eq_lem_11610
    rw [← pow_mul] at this
    exact absurd (by exact_mod_cast this) artin_galois_eq_lem_4184.not_ge
  obtain ⟨W, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ : ∃ W : ℕ, X ≤ W ∧ 3 ≤ W ∧ W ≤ X ^ 2 := by
    have := Nat.ceil_lt_add_one (zero_le_two.trans core_arithmetic_le_lem_5742)
    have := Nat.le_ceil X
    exact ⟨⌈X⌉₊ + 1, by push_cast; linarith, Nat.succ_le_succ (Nat.cast_le.1 (core_arithmetic_le_lem_5742.trans this :)), by push_cast; nlinarith⟩
  obtain ⟨q, N, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, j, core_arithmetic_exists_lem_1208⟩ := pair W 3 abelianHeightsDef_260 complexAnalyticDef_38 three_pos dvd_rfl
  obtain ⟨q', N', polynomial_rings_eq_lem_2634, core_arithmetic_eq_lem_8902, h_le_hyp_9824, j', core_arithmetic_exists_lem_160⟩ := pair (3 * W ^ c₃ + W) (3 * q) (abelianHeightsDef_260.trans (Nat.cast_le.2 le_add_self)) (by omega)
    (Nat.mul_pos three_pos (Nat.pos_of_ne_zero fun e => by simp [e] at witt_subspace_eq_lem_336)) (dvd_mul_right _ _)
  obtain ⟨a, b, h⟩ := Nat.Coprime.cast (R := ℤ) (polynomial_rings_eq_lem_2634.coprime_mul_left_right.pow j' j)
  refine ⟨N * N', ⟨Nat.mul_pos matrix_linear_ne_zero_lem_334 h_le_hyp_9824, 0, fun i l => ?_⟩, ?_⟩
  · convert ((core_arithmetic_exists_lem_160 i l).smul (a * N)).add ((core_arithmetic_exists_lem_1208 i l).smul (b * N')) using 1
    have := congrArg (Int.cast (R := ℂ)) h
    simp only [Matrix.smul_apply, smul_eq_mul, zsmul_eq_mul]
    push_cast at this ⊢
    linear_combination -(N * N' * ψ i l) * this
  · rw [pow_mul]
    refine le_trans ?_ (pow_le_pow_left₀ W.cast_nonneg complexAnalyticDef_128 c₄)
    exact_mod_cast (Nat.mul_le_mul (le_self_add.trans core_arithmetic_exists_lem_182) (le_self_add.trans core_arithmetic_eq_lem_8902)).trans (polynomial_rings_exists_lem_690 W (by omega))

end PureShimura.PolynomialRingsNs606.R
