module
public import Proofs.MatrixLinear.MatrixLinearNs398ConvexMeasureNs1422

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace ArtinGaloisNs1868.V

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [CoreArithmeticNs2252 k F]
open MatrixLinearNs398 WithZero

theorem artin_galois_eq_lem_3966 : ∃ t : F, ConvexMeasureNs1422 k t := (CoreArithmeticNs2252.ex (k := k) (F := F)).imp fun _ h => ⟨h.1⟩

theorem supp_eq_lem_4 (f : F) (P : CoreArithmeticNs226 k F) : val_iff_lem_160 k f P = P.nat_deg_exists_lem f := by
  have : (Function.support fun P : CoreArithmeticNs226 k F => P.nat_deg_exists_lem f).Finite := by
    rcases eq_or_ne f 0 with rfl | hf
    · simp [CoreArithmeticNs226.nat_deg_exists_lem]
    obtain ⟨t, h⟩ := artin_galois_eq_lem_3966 (k := k) (F := F)
    obtain ⟨D, hD⟩ := h.polynomial_rings_exists_of_ideal_prime_lem_8 hf
    exact D.hasFiniteSupport.subset fun P hP e => hP (by simp [CoreArithmeticNs226.nat_deg_exists_lem, hD P, e])
  rw [val_iff_lem_160, dif_pos this]
  rfl

theorem artin_galois_eq_zero_lem_120 {f : F} (hf : f ≠ 0) : IsMatrixLinearEqPred30 f (val_iff_lem_160 k f) := fun P => by rw [supp_eq_lem_4, P.sum_eq_zero_lem_206 hf]

theorem artin_galois_ne_zero_lem_846 : val_iff_lem_160 k (0 : F) = 0 := Finsupp.ext fun P => by simp [supp_eq_lem_4, CoreArithmeticNs226.nat_deg_exists_lem]

theorem deg_le_lem_64 {f : F} (hf : f ≠ 0) : MatrixLinearNs504 f (val_iff_lem_160 k f)⁻ := mono_eq_lem_130 (artin_galois_eq_zero_lem_120 hf)

theorem artin_galois_eq_of_deg_lem_8 {X : Type} {D E : X →₀ ℤ} (h : D ≤ E) (hd : E.degree ≤ D.degree) : D = E := by
  obtain ⟨y, e⟩ := MatrixLinearNs398.sum_eq_of_deg_lem (sub_nonneg.2 h) (N := 0) (le_antisymm (by
    rw [map_sub]; simpa using hd) (witt_subspace_le_lem_98 (sub_nonneg.2 h)))
  exact (sub_eq_zero.1 (by simpa using e)).symm

theorem witt_subspace_ne_zero_lem_262 {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) : val_iff_lem_160 k (f * g) = val_iff_lem_160 k f + val_iff_lem_160 k g := Finsupp.ext fun P => by
  simp only [Finsupp.add_apply, supp_eq_lem_4, P.artin_galois_ne_zero_lem_4 hf hg]

theorem artin_galois_iff_lem_230 (f : F) (n : ℤ) : val_iff_lem_160 k (f ^ n) = n • val_iff_lem_160 k f := Finsupp.ext fun P => by
  simp only [Finsupp.smul_apply, supp_eq_lem_4, P.artin_galois_eq_zero_lem_668, smul_eq_mul]

theorem artin_galois_iff_lem_718 {f : F} : val_iff_lem_160 k f = 0 ↔ f ∈ Set.range (algebraMap k F) := by
  refine ⟨fun h => by_contra fun c => ?_, by
    rintro ⟨a, rfl⟩; exact Finsupp.ext fun P => by simp [supp_eq_lem_4, P.artin_galois_ne_zero_lem_566]⟩
  obtain ⟨P, hP⟩ := prime_spectrum_ideal_prop_lem (artin_galois_iff_lem_116.2 c) 0
  rw [map_zero, sub_zero, artin_galois_eq_zero_lem_120 (fun e => c ⟨0, by simp [e]⟩) P, h] at hP
  simp at hP

theorem finrank_deg_eq_lem_6 {t : F} (ht : Transcendental k t) : (val_iff_lem_160 k t)⁺.degree = finrank k⟮t⟯ F := by
  have h := (ConvexMeasureNs1422.mk ht).core_arithmetic_eq_lem_90
  rw [matrix_linear_eventually_lem_2 (y := t⁻¹) (by simpa using inv_mem (mem_adjoin_simple_self k t⁻¹))
    (inv_mem (mem_adjoin_simple_self k t)), ← h.finrank_deg_eq_lem_2 (mono_eq_lem_130 (matrix_linear_ne_zero_lem_8
      (artin_galois_eq_zero_lem_120 fun e : t = 0 => ht (e ▸ isAlgebraic_zero)))), neg_neg]
  rfl

theorem finrank_deg_eq_lem_2 {t : F} (ht : Transcendental k t) : (val_iff_lem_160 k t)⁻.degree = finrank k⟮t⟯ F := (ConvexMeasureNs1422.mk ht).finrank_deg_eq_lem_2 (deg_le_lem_64 fun e => ht (e ▸ isAlgebraic_zero))

theorem deriv_deg_le_of_mvpoly_poly_lem (f : F) : (val_iff_lem_160 k f).degree = 0 := by
  rcases eq_or_ne f 0 with rfl | hf
  · rw [artin_galois_ne_zero_lem_846, map_zero]
  · exact artin_galois_eq_lem_3966.elim fun _ h => h.deg_abs_eq_zero_lem_2 (artin_galois_eq_zero_lem_120 hf)

theorem artin_galois_ne_zero_lem_230 {D : CoreArithmeticNs1746 k F} : D ∈ submoduleDef_110 k F ↔ ∃ f : F, f ≠ 0 ∧ val_iff_lem_160 k f = D := by
  have one : val_iff_lem_160 k (1 : F) = 0 := artin_galois_iff_lem_718.2 ⟨1, map_one _⟩
  refine ⟨fun h => ?_, fun ⟨f, _, h⟩ => Submodule.subset_span ⟨f, h⟩⟩
  induction h using Submodule.span_induction with
  | mem D h =>
    obtain ⟨f, rfl⟩ := h
    rcases eq_or_ne f 0 with rfl | e
    exacts [⟨1, one_ne_zero, one.trans artin_galois_ne_zero_lem_846.symm⟩, ⟨f, e, rfl⟩]
  | zero => exact ⟨1, one_ne_zero, one⟩
  | add D E _ _ h h' =>
    obtain ⟨f, linear_recurrence_eq_lem_96, rfl⟩ := h
    obtain ⟨g, matrixLinearDef_936, rfl⟩ := h'
    exact ⟨f * g, mul_ne_zero linear_recurrence_eq_lem_96 matrixLinearDef_936, witt_subspace_ne_zero_lem_262 linear_recurrence_eq_lem_96 matrixLinearDef_936⟩
  | smul n D _ h =>
    obtain ⟨f, linear_recurrence_eq_lem_96, rfl⟩ := h
    exact ⟨f ^ n, zpow_ne_zero _ linear_recurrence_eq_lem_96, artin_galois_iff_lem_230 f n⟩

theorem artin_galois_iff_lem_658 {D : CoreArithmeticNs1746 k F} {f : F} (hf : f ≠ 0) : f ∈ matrixDef_200 D ↔ 0 ≤ val_iff_lem_160 k f + D := by
  rw [artin_galois_iff_lem_798 hf, Finsupp.le_def]
  exact forall_congr' fun P => by
    rw [Finsupp.add_apply, supp_eq_lem_4, Finsupp.zero_apply, neg_le_iff_add_nonneg', add_comm]

instance h_step_hyp_42914 (D : CoreArithmeticNs1746 k F) : FiniteDimensional k (matrixDef_200 D) := artin_galois_eq_lem_3966.elim fun _ h => h.matrix_linear_eq_lem_48 D

theorem matrix_linear_eq_of_deg_lem_10 {D : CoreArithmeticNs1746 k F} (hD : D.degree < 0) : matrixDef_200 D = ⊥ := artin_galois_eq_lem_3966.elim fun _ h => h.matrix_linear_eq_of_deg_lem_10 hD

theorem artin_galois_eq_lem_6714 : tensorLiouvilleDef_12 (0 : CoreArithmeticNs1746 k F) = 1 := by
  obtain ⟨t, h⟩ := artin_galois_eq_lem_3966 (k := k) (F := F)
  have a := h.deg_le_lem_12 (D := 0) (by simp)
  have b := card_le_of_matrix_lem_2 (D := (0 : CoreArithmeticNs1746 k F)) (s := fun _ : Unit => (1 : F))
    (linearIndependent_unique_iff.2 one_ne_zero) fun _ => artin_galois_iff_lem_392.2 fun P => by simp
  simp only [map_zero, zero_add, Fintype.card_unique] at a b
  omega

theorem deg_le_lem_12 {D : CoreArithmeticNs1746 k F} (hD : -1 ≤ D.degree) : (tensorLiouvilleDef_12 D : ℤ) ≤ D.degree + 1 := artin_galois_eq_lem_3966.elim fun _ h => h.deg_le_lem_12 hD

theorem matrix_linear_le_lem_1152 (D : CoreArithmeticNs1746 k F) (P : CoreArithmeticNs226 k F) :
    tensorLiouvilleDef_12 (D - IsConvexMeasureExistsPred2 P) ≤ tensorLiouvilleDef_12 D ∧ tensorLiouvilleDef_12 D ≤ tensorLiouvilleDef_12 (D - IsConvexMeasureExistsPred2 P) + 1 := artin_galois_eq_lem_3966.elim fun _ h => h.matrix_linear_le_lem_1152 D P

theorem deg_le_lem_40 (D : CoreArithmeticNs1746 k F) {E : CoreArithmeticNs1746 k F} (hE : 0 ≤ E) :
    (tensorLiouvilleDef_12 D : ℤ) ≤ tensorLiouvilleDef_12 (D - E) + E.degree := artin_galois_eq_lem_3966.elim fun _ h => h.deg_le_lem_40 D hE

theorem artin_galois_eq_lem_1180 {D : CoreArithmeticNs1746 k F} (hD : D ∈ submoduleDef_110 k F) (E : CoreArithmeticNs1746 k F) : tensorLiouvilleDef_12 (E + D) = tensorLiouvilleDef_12 E := by
  obtain ⟨f, linear_recurrence_eq_lem_96, rfl⟩ := artin_galois_ne_zero_lem_230.1 hD
  rw [← sub_neg_eq_add, tensorLiouvilleDef_12, matrix_linear_eq_lem_7508 (inv_ne_zero linear_recurrence_eq_lem_96) (matrix_linear_ne_zero_lem_8 (artin_galois_eq_zero_lem_120 linear_recurrence_eq_lem_96))]
  exact (Submodule.equivMapOfInjective _ (mul_right_injective₀ (inv_ne_zero linear_recurrence_eq_lem_96)) _).finrank_eq.symm

theorem artin_galois_mem_of_deg_lem_2 {D : CoreArithmeticNs1746 k F} (hD : D.degree = 0) (h : 0 < tensorLiouvilleDef_12 D) : D ∈ submoduleDef_110 k F := by
  obtain ⟨f, hf, linear_recurrence_eq_lem_96⟩ := (Submodule.ne_bot_iff (matrixDef_200 D)).1 fun e => by
    rw [tensorLiouvilleDef_12, e, finrank_bot] at h; exact h.false
  have := artin_galois_eq_of_deg_lem_8 ((artin_galois_iff_lem_658 linear_recurrence_eq_lem_96).1 hf) (by rw [map_add, deriv_deg_le_of_mvpoly_poly_lem, hD, map_zero, add_zero])
  rw [eq_neg_of_add_eq_zero_right this.symm]
  exact neg_mem (Submodule.subset_span ⟨f, rfl⟩)

theorem sum_eq_of_deg_lem {X : Type} {D : X →₀ ℤ} (hD : 0 ≤ D) {N : ℕ} (hN : D.degree = N) :
    ∃ y : Fin N → X, D = ∑ j, Finsupp.single (y j) 1 := MatrixLinearNs398.sum_eq_of_deg_lem hD hN

theorem artin_galois_eq_of_deg_lem_12 {X : Type} {D E : X →₀ ℤ} (h : D ≤ E) (hd : E.degree ≤ D.degree) :
    D = E := artin_galois_eq_of_deg_lem_8 h hd

theorem abs_eq_lem_320 {t : F} (ht : Transcendental k t) {S : Set k} (hS : S.Finite) :
    {P : CoreArithmeticNs226 k F | P.ev t ∈ S}.Finite := (ConvexMeasureNs1422.mk ht).abs_eq_lem_320 hS

theorem convex_measure_lt_lem_4 {f : F} (hf : f ≠ 0) : {P : CoreArithmeticNs226 k F | P.1 f ≠ 1}.Finite := (val_iff_lem_160 k f).hasFiniteSupport.subset fun P hP e => hP (by rw [artin_galois_eq_zero_lem_120 hf P, e]; rfl)

theorem artin_galois_eq_lem_5590 {t : F} (ht : k⟮t⟯ = ⊤) : ∃ e : Option k ≃ CoreArithmeticNs226 k F, (e none).nat_deg_exists_lem t = -1 ∧
    ∀ a, val_iff_lem_160 k (t - algebraMap k F a) = IsConvexMeasureExistsPred2 (e (some a)) - IsConvexMeasureExistsPred2 (e none) := by
  classical
  have tr : Transcendental k t := fun c => by
    obtain ⟨u, h, -⟩ := CoreArithmeticNs2252.ex (k := k) (F := F)
    have : k⟮t⟯ ≤ algebraicClosure k F := adjoin_simple_le_iff.2 (mem_algebraicClosure_iff.2 c)
    exact h (mem_algebraicClosure_iff.1 (this (ht ▸ mem_top)))
  have one : ∀ a : k, finrank k⟮t - algebraMap k F a⟯ F = 1 := fun a => by
    rw [matrix_linear_eventually_lem_2 (y := t) (sub_mem (mem_adjoin_simple_self k t) (IntermediateField.algebraMap_mem _ a)) (by
      simpa using add_mem (mem_adjoin_simple_self k (t - algebraMap k F a)) (IntermediateField.algebraMap_mem _ a)),
      ht, IntermediateField.finrank_top]
  have sg : ∀ D : CoreArithmeticNs1746 k F, 0 ≤ D → D.degree = (1 : ℕ) → ∃ P, D = IsConvexMeasureExistsPred2 P := fun D h1 h2 =>
    (sum_eq_of_deg_lem h1 h2).elim fun y e => ⟨y 0, by simpa using e⟩
  have ta := fun a => (abs_mem_lem_152 ⟨tr⟩ a).tr
  have n0 : ∀ a, t - algebraMap k F a ≠ 0 := fun a e => ta a (e ▸ isAlgebraic_zero)
  choose z hz using fun a => sg _ (posPart_nonneg _) ((finrank_deg_eq_lem_6 (ta a)).trans (congrArg _ (one a)))
  choose w hw using fun a => sg _ (negPart_nonneg _) ((finrank_deg_eq_lem_2 (ta a)).trans (congrArg _ (one a)))
  have core_arithmetic_eq_zero_lem_70 : ∀ a P, P = z a ↔ P.1 (t - algebraMap k F a) < 1 := fun a P => by
    have := DFunLike.congr_fun (hz a) P
    rw [← P.val_lt_lem_2 (n0 a), ← supp_eq_lem_4]
    change max (val_iff_lem_160 k _ P) 0 = _ at this
    rw [Finsupp.single_apply] at this
    rw [eq_comm]
    split_ifs at this with c <;> simp only [c, true_iff, false_iff] <;> omega
  have tensorPower : ∀ a P, P = w a ↔ 1 < P.1 t := fun a P => by
    have := DFunLike.congr_fun (hw a) P
    rw [show 1 < P.1 t ↔ 1 < P.1 (t - algebraMap k F a) from ⟨fun e => by
      rwa [P.1.map_sub_eq_of_lt_left ((nat_deg_val_le_lem_2 P a).trans_lt e)], fun e => not_le.1 fun c =>
        e.not_ge (P.1.map_sub_le c (nat_deg_val_le_lem_2 P a))⟩, ← not_le, ← P.val_eq_zero_lem_16, ← supp_eq_lem_4, not_le]
    change max (-val_iff_lem_160 k _ P) 0 = _ at this
    rw [Finsupp.single_apply] at this
    rw [eq_comm]
    split_ifs at this with c <;> simp only [c, true_iff, false_iff] <;> omega
  have le : ∀ a, (z a).1 t ≤ 1 := fun a => by
    simpa using (z a).1.map_add_le ((core_arithmetic_eq_zero_lem_70 a _).1 rfl).le (nat_deg_val_le_lem_2 _ a)
  have mvpoly_poly_det_exists_lem_2 : ∀ a, val_iff_lem_160 k (t - algebraMap k F a) = IsConvexMeasureExistsPred2 (z a) - IsConvexMeasureExistsPred2 (w 0) := fun a => by
    rw [(tensorPower a _).2 ((tensorPower 0 _).1 rfl), ← hz, ← hw, posPart_sub_negPart]
  refine ⟨Equiv.ofBijective (fun o => o.elim (w 0) z) ⟨?_, fun P => ?_⟩, ?_, mvpoly_poly_det_exists_lem_2⟩
  · rintro (_ | a) (_ | b) e
    · rfl
    · exact absurd ((tensorPower 0 _).1 e.symm) (le b).not_gt
    · exact absurd ((tensorPower 0 _).1 e) (le a).not_gt
    · exact congrArg _ (((z b).mvpoly_poly_eq_lem_994 ((core_arithmetic_eq_zero_lem_70 a _).1 e.symm)).symm.trans ((z b).mvpoly_poly_eq_lem_994 ((core_arithmetic_eq_zero_lem_70 b _).1 rfl)))
  · rcases le_or_gt (P.1 t) 1 with c | c
    exacts [⟨some _, ((core_arithmetic_eq_zero_lem_70 _ P).2 (P.schemes_curves_le_lem_178 c)).symm⟩, ⟨none, ((tensorPower 0 P).2 c).symm⟩]
  · have := DFunLike.congr_fun (mvpoly_poly_det_exists_lem_2 0) (w 0)
    have ne : z 0 ≠ w 0 := fun e => (le 0).not_gt ((tensorPower 0 _).1 e)
    change (w 0).nat_deg_exists_lem t = -1
    simpa [supp_eq_lem_4, ne] using this

end ArtinGaloisNs1868.V

end
