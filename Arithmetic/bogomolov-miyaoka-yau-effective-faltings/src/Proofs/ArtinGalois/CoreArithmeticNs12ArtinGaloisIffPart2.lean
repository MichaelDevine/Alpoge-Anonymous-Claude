import Proofs.ArtinGalois.ParshinArtinGaloisEq
import Proofs.MatrixLinear.CoreArithmeticNs12ArtinGaloisStruct86

noncomputable section

namespace Arithmetic2.Parshin.CoreArithmeticNs12

open Module CoreArithmeticNs3662 IntermediateField
open scoped NNReal Classical Matrix

namespace ArtinGaloisNs2236

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [MatrixLinearNs232 Ω F]
  {S : MatrixLinearNs2202 L} {M : ComplexAnalyticNs64 Ω F S}

theorem artin_galois_iff_lem_98 (x : Place Ω F) (β : S.CoreArithmeticNs3758) : M.Over x (S.matrix_linear_eq_lem_3368 β) ↔ M.Over x β := by
  unfold ComplexAnalyticNs64.Over
  rw [S.prop_fld_1118]
  exact or_comm

theorem artin_galois_iff_lem_772 (β : S.CoreArithmeticNs3758) : M.CoreArithmeticNs16 (S.matrix_linear_eq_lem_3368 β) = M.CoreArithmeticNs16 β := by
  ext a
  simp only [ComplexAnalyticNs64.CoreArithmeticNs16, Set.mem_ofPred_eq, artin_galois_iff_lem_98, S.prop_fld_1118]
  tauto

theorem card_le_lem_860 (k : ArtinGaloisNs206) (i : S.ι) : Nonempty (Place L (S.K i)) := by
  have := k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_5518 L (S.K i)
  infer_instance

theorem val_eq_lem_172 {w : Valuation F ℝ≥0} {a : F} (ha : a ≠ 0) (h1 : w a ≤ 1) (h2 : w a⁻¹ ≤ 1) :
    w a = 1 := by
  rw [map_inv₀] at h2
  have coeff_ne_zero_of_val_lem : w a ≠ 0 := (Valuation.ne_zero_iff w).mpr ha
  refine le_antisymm h1 ?_
  calc (1 : ℝ≥0) = w a * (w a)⁻¹ := (mul_inv_cancel₀ coeff_ne_zero_of_val_lem).symm
    _ ≤ w a * 1 := by gcongr
    _ = w a := mul_one _

theorem artin_galois_eq_zero_lem_626 (k : ArtinGaloisNs206) {β : S.CoreArithmeticNs3758} {a : F} (ha : a ≠ 0) (h1 : a ∈ M.CoreArithmeticNs16 β) (h2 : a⁻¹ ∈ M.CoreArithmeticNs16 β)
    (x : Place Ω F) (hx : M.Over x β) : x.nat_deg_exists_lem a = 0 := by
  have e1 := h1.1 x hx
  have e2 := h2.1 x hx
  rw [x.matrix_linear_iff_lem_570 ha] at e1
  rw [x.matrix_linear_iff_lem_570 (inv_ne_zero ha), x.artin_galois_eq_lem_9850 k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_eq_lem_308 ha] at e2
  omega

theorem artin_galois_ne_zero_lem_236 {G : S.CoreArithmeticNs3758 → F} (hG : AbsStruct16 M G) (β : S.CoreArithmeticNs3758) :
    G (S.matrix_linear_eq_lem_3368 β) / G β ≠ 0 ∧ G (S.matrix_linear_eq_lem_3368 β) / G β ∈ M.CoreArithmeticNs16 β ∧ (G (S.matrix_linear_eq_lem_3368 β) / G β)⁻¹ ∈ M.CoreArithmeticNs16 β ∧
      G (S.matrix_linear_eq_lem_3368 β) = G β * (G (S.matrix_linear_eq_lem_3368 β) / G β) := by
  refine ⟨div_ne_zero (hG.ne _) (hG.ne _), hG.matrix_linear_eq_lem_3368 β, ?_, (mul_div_cancel₀ _ (hG.ne β)).symm⟩
  have h := hG.matrix_linear_eq_lem_3368 (S.matrix_linear_eq_lem_3368 β)
  rw [S.prop_fld_1118, artin_galois_iff_lem_772] at h
  rwa [inv_div]

theorem artin_galois_eq_lem_262 (k : ArtinGaloisNs206) {G : S.CoreArithmeticNs3758 → F} (hG : AbsStruct16 M G) {x : Place Ω F} {β : S.CoreArithmeticNs3758}
    (hx : M.Over x β) : x.nat_deg_exists_lem (G (M.sp x)) = x.nat_deg_exists_lem (G β) := by
  rcases hx with h | h
  · rw [h]
  · obtain ⟨hu0, hu1, hu2, hu⟩ := artin_galois_ne_zero_lem_236 hG β
    rw [h, hu, k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_eq_lem_308 Ω F x _ _ (hG.ne β) hu0,
      artin_galois_eq_zero_lem_626 k hu0 hu1 hu2 x (Or.inr h), add_zero]

theorem artin_galois_eq_lem_8048 {G : S.CoreArithmeticNs3758 → F} (hG : AbsStruct16 M G) (x : Place Ω F) :
    log_height_le_lem_26 M G x = -x.nat_deg_exists_lem (G (M.sp x)) := by
  unfold log_height_le_lem_26
  rw [SchemesCurvesNs8.matrix_linear_eq_of_supp_lem_20]
  exact hG.fin.subset fun y hy => by simpa using hy

theorem artin_galois_eq_lem_344 {G : S.CoreArithmeticNs3758 → F} (hG : AbsStruct16 M G) (i : S.ι) (P : Place L (S.K i)) :
    artinGaloisDef_732 M G i = M.v i (G ⟨i, P⟩) := by
  have h : (fun P' => M.v i (G ⟨i, P'⟩)) = fun _ => M.v i (G ⟨i, P⟩) :=
    funext fun P' => hG.size i P' P
  have : Nonempty (Place L (S.K i)) := ⟨P⟩
  show iSup _ = _
  rw [h, ciSup_const]

theorem artin_galois_eq_lem_4624 {G : S.CoreArithmeticNs3758 → F} (hG : AbsStruct16 M G) (β : S.CoreArithmeticNs3758) : artinGaloisDef_732 M G β.1 = M.v β.1 (G β) :=
  artin_galois_eq_lem_344 hG β.1 β.2

theorem artin_galois_eq_lem_4032 {G : S.CoreArithmeticNs3758 → F} (hG : AbsStruct16 M G) (β : S.CoreArithmeticNs3758) :
    artinGaloisDef_732 M G (S.matrix_linear_eq_lem_3368 β).1 = M.v (S.matrix_linear_eq_lem_3368 β).1 (G β) := by
  obtain ⟨hu0, hu1, hu2, hu⟩ := artin_galois_ne_zero_lem_236 hG β
  rw [artin_galois_eq_lem_4624 hG (S.matrix_linear_eq_lem_3368 β), hu, map_mul, val_eq_lem_172 hu0 hu1.2.2 hu2.2.2, mul_one]

theorem artin_galois_ne_zero_lem_796 (k : ArtinGaloisNs206) {G : S.CoreArithmeticNs3758 → F} (hG : AbsStruct16 M G) (i : S.ι) : artinGaloisDef_732 M G i ≠ 0 := by
  obtain ⟨P⟩ := card_le_lem_860 k (S := S) i
  rw [artin_galois_eq_lem_344 hG i P]
  exact (Valuation.ne_zero_iff _).mpr (hG.ne _)

theorem artin_galois_eq_zero_lem_526 (k : ArtinGaloisNs206) {t : Ω} (ht : CoreArithmeticValuesNs L t) {b : ArtinGaloisDefsNs6 L t} (hM : CoreArithmeticNs2878 b.1 M)
    {G : S.CoreArithmeticNs3758 → F} (hG : AbsStruct16 M G) {β : S.CoreArithmeticNs3758} (hβ : β ∉ S.convexMeasureDef_14)
    (hs : ∀ x : Place Ω F, x.nat_deg_exists_lem (G (M.sp x)) ≠ 0 → M.sp x ≠ β) : M.idealIdealDef Ω β (G β) = 0 := by
  have h := k.MatrixLinearNs108 ht hM β (hG.ne β)
  rw [if_neg hβ, add_zero] at h
  rw [← h]
  have h_eq_hyp_3362 : S.matrix_linear_eq_lem_3368 β = β := by
    by_contra coeff_ne_zero_of_val_lem
    exact hβ (by simp [MatrixLinearNs2202.convexMeasureDef_14, coeff_ne_zero_of_val_lem])
  refine finsum_eq_zero_of_forall_eq_zero fun x => ?_
  rw [finsum_eq_if]
  split_ifs with hx
  swap
  · rfl
  have hx' : M.sp x = β := by
    rcases hx with h' | h'
    · exact h'
    · rwa [h_eq_hyp_3362] at h'
  by_contra coeff_ne_zero_of_val_lem
  exact hs x (by rwa [hx']) hx'

theorem abs_mem_lem_134 {T : Set S.CoreArithmeticNs3758} (hT : T.Finite) (i : S.ι) :
    {P : Place L (S.K i) | (⟨i, P⟩ : S.CoreArithmeticNs3758) ∈ T}.Finite :=
  Set.Finite.of_finite_image (f := fun P => (⟨i, P⟩ : S.CoreArithmeticNs3758))
    (hT.subset (by rintro _ ⟨P, hP, rfl⟩; exact hP)) (fun P _ Q _ h => by simpa using h)

theorem artin_galois_eq_lem_600 (k : ArtinGaloisNs206) {t : Ω} (ht : CoreArithmeticValuesNs L t) {b : ArtinGaloisDefsNs6 L t} (hM : CoreArithmeticNs2878 b.1 M)
    {G : S.CoreArithmeticNs3758 → F} (hG : AbsStruct16 M G) (i : S.ι) (P : Place L (S.K i)) :
    artinGaloisDef_404 M G i P = -M.idealIdealDef Ω ⟨i, P⟩ (G ⟨i, P⟩) := by
  unfold artinGaloisDef_404
  rw [SchemesCurvesNs8.matrix_linear_eq_of_supp_lem_20]
  refine ((abs_mem_lem_134 S.convexMeasureDef_14.finite_toSet i).union (abs_mem_lem_134 (hG.fin.image M.sp) i)).subset
    fun Q hQ => ?_
  simp only [Function.mem_support, ne_eq, neg_eq_zero] at hQ
  by_contra hno
  simp only [Set.mem_union, Finset.mem_coe, Set.mem_image, Set.mem_ofPred_eq,
    not_or, not_exists, not_and] at hno
  exact hQ (artin_galois_eq_zero_lem_526 k ht hM hG hno.1 fun x hx mvpoly_poly_submodule_exists_lem_6 => hno.2 x hx mvpoly_poly_submodule_exists_lem_6)

theorem artin_galois_eq_lem_3256 (k : ArtinGaloisNs206) {t : Ω} (ht : CoreArithmeticValuesNs L t) {b : ArtinGaloisDefsNs6 L t} (hM : CoreArithmeticNs2878 b.1 M)
    {G : S.CoreArithmeticNs3758 → F} (hG : AbsStruct16 M G) (β : S.CoreArithmeticNs3758) : artinGaloisDef_404 M G β.1 β.2 = -M.idealIdealDef Ω β (G β) :=
  artin_galois_eq_lem_600 k ht hM hG β.1 β.2

theorem artin_galois_eq_zero_lem_276 (k : ArtinGaloisNs206) {t : Ω} (ht : CoreArithmeticValuesNs L t) {b : ArtinGaloisDefsNs6 L t} (X : Frame Ω F)
    (hM : CoreArithmeticNs2878 b.1 M) (hR : SchemesCurvesNs112) {γ : S.CoreArithmeticNs3758} {a : F} (ha : a ≠ 0) (h1 : a ∈ M.CoreArithmeticNs16 γ)
    (h2 : a⁻¹ ∈ M.CoreArithmeticNs16 γ) : M.idealIdealDef Ω γ a = 0 := by
  have hV := k.artin_galois_prop_lem_12 ht hM
  have core_arithmetic_eq_lem_15176 : M.v γ.1 a = 1 := val_eq_lem_172 ha h1.2.1 h2.2.1
  have hr := (hR L Ω F t ht X b S M hM).2 γ
  have g1 := ((hr.1 a).mp (hr.2.2.2 a h1).1).2
  have g2 := ((hr.1 a⁻¹).mp (hr.2.2.2 a⁻¹ h2).1).2
  have h_step_hyp_26672 : M.red γ.1 a ≠ 0 := fun h0 => by
    have h3 := (hM.core_arithmetic_eq_zero_lem_196 γ.1 a h1.2.1).mp h0
    rw [core_arithmetic_eq_lem_15176] at h3
    exact lt_irrefl _ h3
  rw [hV.inv γ.1 a core_arithmetic_eq_lem_15176] at g2
  rw [hV.matrix_linear_eq_of_ideal_lem_72 γ a 1 (by rw [one_smul]; exact core_arithmetic_eq_lem_15176), one_smul]
  rw [γ.2.matrix_linear_iff_lem_570 h_step_hyp_26672] at g1
  rw [γ.2.matrix_linear_iff_lem_570 (inv_ne_zero h_step_hyp_26672), γ.2.artin_galois_eq_lem_9850 k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_eq_lem_308 h_step_hyp_26672] at g2
  omega

theorem artin_galois_iff_lem_300 (k : ArtinGaloisNs206) {G : S.CoreArithmeticNs3758 → F} (hG : AbsStruct16 M G) (φ : F) :
    φ ∈ IsAbsMemPred10 M G ↔ φ ∈ matrixDef_200 Ω (log_height_le_lem_26 M G) ∧ artinGaloisDef_1494 M G φ ≤ 1 := by
  have hn : artinGaloisDef_1494 M G φ ≤ 1 ↔ ∀ i, M.v i φ ≤ artinGaloisDef_732 M G i := by
    unfold artinGaloisDef_1494
    rw [Finset.sup_le_iff]
    simp only [Finset.mem_univ, true_imp_iff]
    exact forall_congr' fun i => div_le_one₀ (pos_iff_ne_zero.mpr (artin_galois_ne_zero_lem_796 k hG i))
  have hq : ∀ (i : S.ι) (g : F), g ≠ 0 → (M.v i (φ / g) ≤ 1 ↔ M.v i φ ≤ M.v i g) :=
    fun i g hg => by
      rw [map_div₀]
      exact div_le_one₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hg))
  have ho : ∀ (x : Place Ω F) (g : F), g ≠ 0 → (x.suppSumProdDef 0 (φ / g) ↔ x.suppSumProdDef (x.nat_deg_exists_lem g) φ) :=
    fun x g hg => by
      by_cases h0 : φ = 0
      · subst h0
        simp [Place.suppSumProdDef]
      · rw [x.matrix_linear_iff_lem_570 (div_ne_zero h0 hg), x.matrix_linear_iff_lem_570 h0, x.sum_prod_ne_zero_lem_10 k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_eq_lem_308 h0 hg]
        omega
  rw [k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_2362 Ω F, hn]
  constructor
  · intro h
    refine ⟨fun x => ?_, fun i => ?_⟩
    · rw [artin_galois_eq_lem_8048 hG, neg_neg]
      exact (ho x _ (hG.ne _)).mp ((h (M.sp x)).1 x (Or.inl rfl))
    · obtain ⟨P⟩ := card_le_lem_860 k (S := S) i
      rw [artin_galois_eq_lem_344 hG i P]
      exact (hq i _ (hG.ne _)).mp (h ⟨i, P⟩).2.1
  · rintro ⟨h1, h2⟩ β
    refine ⟨fun x hx => ?_, ?_, ?_⟩
    · have h3 := h1 x
      rw [artin_galois_eq_lem_8048 hG, neg_neg, artin_galois_eq_lem_262 k hG hx] at h3
      exact (ho x _ (hG.ne _)).mpr h3
    · exact (hq _ _ (hG.ne _)).mpr (artin_galois_eq_lem_4624 hG β ▸ h2 β.1)
    · exact (hq _ _ (hG.ne _)).mpr (artin_galois_eq_lem_4032 hG β ▸ h2 (S.matrix_linear_eq_lem_3368 β).1)

theorem polynomial_rings_ne_zero_of_matrix_abs_lem {X : Frame Ω F} {b : Valuation Ω ℝ≥0} (k : ArtinGaloisNs206) (hMod : IsModel X b M)
    {G : S.CoreArithmeticNs3758 → F} (hG : AbsStruct16 M G) (W : Submodule Ω F) (hW : Module.Finite Ω W) :
    AbelianHeightsNs22 b (artinGaloisDef_1494 M G) W := by
  have hc : ∀ i, ∃ c : Ω, artinGaloisDef_732 M G i = b c := fun i => by
    obtain ⟨P⟩ := card_le_lem_860 k (S := S) i
    rw [artin_galois_eq_lem_344 hG i P]
    exact hMod.group i _
  choose c hc using hc
  have hc0 : ∀ i, c i ≠ 0 := fun i h => artin_galois_ne_zero_lem_796 k hG i (by rw [hc i, h, map_zero])
  let s : S.ι → F := fun i => algebraMap Ω F (c i)⁻¹
  have hs : s ≠ 0 := fun h => by
    have h3 := congrFun h S.pos.some
    simp [s, hc0] at h3
  convert hMod.dim s W hs hW using 1
  funext q
  unfold artinGaloisDef_1494
  congr 1
  funext i
  simp only [s, map_mul, hMod.ext, map_inv₀, hc i, div_eq_mul_inv]

end ArtinGaloisNs2236

theorem ArtinGaloisNs2236 : IsMatrixLinearEqPred2032 := by
  intro k hR L Ω F _ _ _ _ _ _ t ht X b S M hM G hG
  have hV := k.artin_galois_prop_lem_12 ht hM
  refine ⟨fun x β hx => ?_, fun β => ?_, fun i => ArtinGaloisNs2236.artin_galois_ne_zero_lem_796 k hG i,
    fun φ => ArtinGaloisNs2236.artin_galois_iff_lem_300 k hG φ, fun c φ => ?_,
    fun W hW => ArtinGaloisNs2236.polynomial_rings_ne_zero_of_matrix_abs_lem k (k.coreArithmeticDef_8 ht X hM) hG W hW⟩
  · rw [ArtinGaloisNs2236.artin_galois_eq_lem_8048 hG, ArtinGaloisNs2236.artin_galois_eq_lem_262 k hG hx]
  · obtain ⟨hu0, hu1, hu2, hu⟩ := ArtinGaloisNs2236.artin_galois_ne_zero_lem_236 hG β
    refine ⟨ArtinGaloisNs2236.artin_galois_eq_lem_3256 k ht hM hG β, ?_, ArtinGaloisNs2236.artin_galois_eq_lem_4624 hG β, ArtinGaloisNs2236.artin_galois_eq_lem_4032 hG β⟩
    have h_lt_hyp_1928 : G (S.matrix_linear_eq_lem_3368 β) / G β ∈ M.CoreArithmeticNs16 (S.matrix_linear_eq_lem_3368 β) := by rw [ArtinGaloisNs2236.artin_galois_iff_lem_772]; exact hu1
    have h_mem_hyp_2058 : (G (S.matrix_linear_eq_lem_3368 β) / G β)⁻¹ ∈ M.CoreArithmeticNs16 (S.matrix_linear_eq_lem_3368 β) := by rw [ArtinGaloisNs2236.artin_galois_iff_lem_772]; exact hu2
    rw [ArtinGaloisNs2236.artin_galois_eq_lem_3256 k ht hM hG (S.matrix_linear_eq_lem_3368 β), hu, hV.matrix_eq_lem_2122 _ _ _ (hG.ne β) hu0,
      ArtinGaloisNs2236.artin_galois_eq_zero_lem_276 k ht X hM hR hu0 h_lt_hyp_1928 h_mem_hyp_2058, add_zero]
  · unfold artinGaloisDef_1494
    rw [NNReal.mul_finset_sup]
    congr 1
    funext i
    rw [hV.smul, mul_div_assoc]

end Arithmetic2.Parshin.CoreArithmeticNs12
