import Proofs.ArtinGalois.ParshinArtinGaloisEq
import Proofs.MatrixLinear.CoreArithmeticNs12ArtinGaloisStruct86

noncomputable section

namespace Arithmetic2.Parshin.CoreArithmeticNs12

open Module CoreArithmeticNs3662 IntermediateField
open scoped NNReal Classical Matrix

namespace ArtinGaloisNs1124

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [MatrixLinearNs232 Ω F]
  {S : MatrixLinearNs2202 L} {M : ComplexAnalyticNs64 Ω F S}

theorem card_le_lem_860 (k : ArtinGaloisNs206) (i : S.ι) : Nonempty (Place L (S.K i)) := by
  have := k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_5518 L (S.K i)
  infer_instance

theorem val_eq_lem_172 {w : Valuation F ℝ≥0} {a : F} (ha : a ≠ 0) (h1 : w a ≤ 1)
    (h2 : w a⁻¹ ≤ 1) : w a = 1 := by
  rw [map_inv₀] at h2
  have coeff_ne_zero_of_val_lem : w a ≠ 0 := (Valuation.ne_zero_iff w).mpr ha
  refine le_antisymm h1 ?_
  calc (1 : ℝ≥0) = w a * (w a)⁻¹ := (mul_inv_cancel₀ coeff_ne_zero_of_val_lem).symm
    _ ≤ w a * 1 := by gcongr
    _ = w a := mul_one _

theorem artin_galois_eq_zero_lem_626 (k : ArtinGaloisNs206) {β : S.CoreArithmeticNs3758} {a : F} (ha : a ≠ 0) (h1 : a ∈ M.CoreArithmeticNs16 β)
    (h2 : a⁻¹ ∈ M.CoreArithmeticNs16 β) (x : Place Ω F) (hx : M.Over x β) : x.nat_deg_exists_lem a = 0 := by
  have e1 := h1.1 x hx
  have e2 := h2.1 x hx
  rw [x.matrix_linear_iff_lem_570 ha] at e1
  rw [x.matrix_linear_iff_lem_570 (inv_ne_zero ha), x.artin_galois_eq_lem_9850 k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_eq_lem_308 ha] at e2
  omega

theorem matrix_linear_mem_lem_20 (k : ArtinGaloisNs206) {β : S.CoreArithmeticNs3758} {a a' : F} (ha : a ∈ M.CoreArithmeticNs16 β) (ha' : a' ∈ M.CoreArithmeticNs16 β) :
    a * a' ∈ M.CoreArithmeticNs16 β :=
  (M.ring k.polynomial_rings_mem_of_has_deriv_deriv_lem β).mul_mem ha ha'

theorem artin_galois_mem_lem_1284 {G : S.CoreArithmeticNs3758 → F} (hG : AbsStruct16 M G) (β : S.CoreArithmeticNs3758) :
    G β / G (S.matrix_linear_eq_lem_3368 β) ∈ M.CoreArithmeticNs16 β := by
  have h := hG.matrix_linear_eq_lem_3368 (S.matrix_linear_eq_lem_3368 β)
  rwa [S.prop_fld_1118, M.artin_galois_iff_lem_772] at h

theorem artin_galois_mem_lem_18 (k : ArtinGaloisNs206) {β : S.CoreArithmeticNs3758} {a : F} (h1 : a ∈ M.CoreArithmeticNs16 β) (h2 : a⁻¹ ∈ M.CoreArithmeticNs16 β)
    (n : ℤ) : a ^ n ∈ M.CoreArithmeticNs16 β := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast]
    exact M.sum_mem_lem_1474 k.polynomial_rings_mem_of_has_deriv_deriv_lem β h1 m
  · rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact M.sum_mem_lem_1474 k.polynomial_rings_mem_of_has_deriv_deriv_lem β h2 m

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

theorem artin_galois_eq_lem_3182 (k : ArtinGaloisNs206) {t : Ω} (ht : CoreArithmeticValuesNs L t) {b : ArtinGaloisDefsNs6 L t} (hM : CoreArithmeticNs2878 b.1 M)
    (β : S.CoreArithmeticNs3758) {a : F} (ha : a ≠ 0) (n : ℤ) : M.idealIdealDef Ω β (a ^ n) = n * M.idealIdealDef Ω β a := by
  have hV := k.artin_galois_prop_lem_12 ht hM
  have h1 : M.idealIdealDef Ω β (1 : F) = 0 := by simpa using hV.combinatorics_graph_lt_lem_382 β 1 one_ne_zero
  have deriv_coeff_nat_deg_le_lem_6 : ∀ m : ℕ, M.idealIdealDef Ω β (a ^ m) = m * M.idealIdealDef Ω β a := by
    intro m
    induction m with
    | zero => simp [h1]
    | succ m ih =>
      rw [pow_succ, hV.matrix_eq_lem_2122 β _ _ (pow_ne_zero m ha) ha, ih]
      push_cast
      ring
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, deriv_coeff_nat_deg_le_lem_6]
  · have h := hV.matrix_eq_lem_2122 β (a ^ m) (a ^ m)⁻¹ (pow_ne_zero m ha) (inv_ne_zero (pow_ne_zero m ha))
    rw [mul_inv_cancel₀ (pow_ne_zero m ha), h1, deriv_coeff_nat_deg_le_lem_6] at h
    rw [zpow_neg, zpow_natCast]
    linarith

end ArtinGaloisNs1124

theorem ArtinGaloisNs1124 : IsMatrixLinearEqPred184 := by
  intro k hR hO L Ω F _ _ _ _ _ _ t ht X b S M hM
  have hV := k.artin_galois_prop_lem_12 ht hM
  have hC := k.polynomial_rings_mem_of_has_deriv_deriv_lem
  have hd : ∀ G, AbsStruct16 M G → ∀ x, log_height_le_lem_26 M G x = -x.nat_deg_exists_lem (G (M.sp x)) := fun G hG x =>
    (hO L Ω F t ht X b S M hM G hG).1 x _ (M.core_arithmetic_iff_lem_880 x)
  have core_arithmetic_eq_lem_15176 : ∀ G, AbsStruct16 M G → ∀ i (P : Place L (S.K i)),
      artinGaloisDef_404 M G i P = -M.idealIdealDef Ω ⟨i, P⟩ (G ⟨i, P⟩) := fun G hG i P =>
    ((hO L Ω F t ht X b S M hM G hG).2.1 ⟨i, P⟩).1
  have hs : ∀ G, AbsStruct16 M G → ∀ i (P : Place L (S.K i)), artinGaloisDef_732 M G i = M.v i (G ⟨i, P⟩) :=
    fun G hG i P => ((hO L Ω F t ht X b S M hM G hG).2.1 ⟨i, P⟩).2.2.1
  refine ⟨fun f hf => ?_, fun G hG => ⟨fun n => ?_, fun G' hG' => ?_, fun G' hu => ?_⟩⟩
  · have hG : AbsStruct16 M (fun _ => f) := by
      refine ⟨fun _ => hf, fun β => ?_, fun _ _ _ => rfl, hC.val_fld_6160 Ω F f hf⟩
      show f / f ∈ M.CoreArithmeticNs16 β
      rw [div_self hf]
      exact (M.ring hC β).one_mem
    refine ⟨hG, ?_, fun i => ?_⟩
    · ext x
      rw [hd _ hG x, Finsupp.neg_apply, supp_eq_lem hC.val_fld_6160 hf]
    · have hc : M.v i ((Classical.epsilon fun c : Ω => M.v i (c • f) = 1) • f) = 1 :=
        Classical.epsilon_spec (hV.scale i f hf)
      have hg : M.red i ((Classical.epsilon fun c : Ω => M.v i (c • f) = 1) • f) ≠ 0 :=
        fun h0 => by
          have h3 := (hM.core_arithmetic_eq_zero_lem_196 i _ hc.le).mp h0
          rw [hc] at h3
          exact lt_irrefl _ h3
      have e : artinGaloisDef_404 M (fun _ => f) i =
          -core_arithmetic_eq_lem_300 L (M.red i ((Classical.epsilon fun c : Ω => M.v i (c • f) = 1) • f)) := by
        ext P
        rw [core_arithmetic_eq_lem_15176 _ hG i P, Finsupp.neg_apply, supp_eq_lem hC.val_fld_6160 hg]
        rfl
      unfold artinGaloisDef_464
      rw [e, SchemesCurvesNs8.matrix_linear_eq_lem_5160, hC.val_fld_6542 L (S.K i) _ hg, neg_zero]
  · have h_step_hyp_55716 : AbsStruct16 M (G ^ n) := by
      refine ⟨fun β => ?_, fun β => ?_, fun i P P' => ?_, ?_⟩
      · show G β ^ n ≠ 0
        exact zpow_ne_zero n (hG.ne β)
      · show G (S.matrix_linear_eq_lem_3368 β) ^ n / G β ^ n ∈ M.CoreArithmeticNs16 β
        rw [← div_zpow]
        exact ArtinGaloisNs1124.artin_galois_mem_lem_18 k (hG.matrix_linear_eq_lem_3368 β) (by rw [inv_div]; exact ArtinGaloisNs1124.artin_galois_mem_lem_1284 hG β) n
      · show M.v i (G ⟨i, P⟩ ^ n) = M.v i (G ⟨i, P'⟩ ^ n)
        rw [map_zpow₀, map_zpow₀, hG.size i P P']
      · refine hG.fin.subset fun x hx => ?_
        show x.nat_deg_exists_lem (G (M.sp x)) ≠ 0
        intro h0
        apply hx
        show x.nat_deg_exists_lem (G (M.sp x) ^ n) = 0
        rw [x.artin_galois_eq_zero_lem_668 hC.val_eq_lem_308 (hG.ne _), h0, mul_zero]
    refine ⟨h_step_hyp_55716, ?_, fun i => ?_⟩
    · ext x
      rw [hd _ h_step_hyp_55716, Finsupp.smul_apply, hd _ hG, smul_eq_mul]
      show -x.nat_deg_exists_lem (G (M.sp x) ^ n) = _
      rw [x.artin_galois_eq_zero_lem_668 hC.val_eq_lem_308 (hG.ne _)]
      ring
    · obtain ⟨P⟩ := ArtinGaloisNs1124.card_le_lem_860 k i
      have e : artinGaloisDef_404 M (G ^ n) i = n • artinGaloisDef_404 M G i := by
        ext Q
        rw [core_arithmetic_eq_lem_15176 _ h_step_hyp_55716, Finsupp.smul_apply, core_arithmetic_eq_lem_15176 _ hG, smul_eq_mul]
        show -M.idealIdealDef Ω ⟨i, Q⟩ (G ⟨i, Q⟩ ^ n) = _
        rw [ArtinGaloisNs1124.artin_galois_eq_lem_3182 k ht hM _ (hG.ne _)]
        ring
      refine ⟨e, by unfold artinGaloisDef_464; rw [e, SchemesCurvesNs8.matrix_linear_le_lem_708], ?_⟩
      rw [hs _ h_step_hyp_55716 i P, hs _ hG i P]
      exact map_zpow₀ _ _ _
  · have h_step_hyp_40434 : AbsStruct16 M (G * G') := by
      refine ⟨fun β => mul_ne_zero (hG.ne β) (hG'.ne β), fun β => ?_, fun i P P' => ?_, ?_⟩
      · show G (S.matrix_linear_eq_lem_3368 β) * G' (S.matrix_linear_eq_lem_3368 β) / (G β * G' β) ∈ M.CoreArithmeticNs16 β
        rw [mul_div_mul_comm]
        exact ArtinGaloisNs1124.matrix_linear_mem_lem_20 k (hG.matrix_linear_eq_lem_3368 β) (hG'.matrix_linear_eq_lem_3368 β)
      · show M.v i (G ⟨i, P⟩ * G' ⟨i, P⟩) = M.v i (G ⟨i, P'⟩ * G' ⟨i, P'⟩)
        rw [map_mul, map_mul, hG.size i P P', hG'.size i P P']
      · refine (hG.fin.union hG'.fin).subset fun x hx => ?_
        rw [Set.mem_union]
        by_cases h1 : x.nat_deg_exists_lem (G (M.sp x)) = 0
        · refine Or.inr fun h2 => hx ?_
          show x.nat_deg_exists_lem (G (M.sp x) * G' (M.sp x)) = 0
          rw [hC.val_eq_lem_308 Ω F x _ _ (hG.ne _) (hG'.ne _), h1, h2, add_zero]
        · exact Or.inl h1
    refine ⟨h_step_hyp_40434, ?_, fun i => ?_⟩
    · ext x
      rw [hd _ h_step_hyp_40434, Finsupp.add_apply, hd _ hG, hd _ hG']
      show -x.nat_deg_exists_lem (G (M.sp x) * G' (M.sp x)) = _
      rw [hC.val_eq_lem_308 Ω F x _ _ (hG.ne _) (hG'.ne _)]
      ring
    · obtain ⟨P⟩ := ArtinGaloisNs1124.card_le_lem_860 k i
      have e : artinGaloisDef_404 M (G * G') i = artinGaloisDef_404 M G i + artinGaloisDef_404 M G' i := by
        ext Q
        rw [core_arithmetic_eq_lem_15176 _ h_step_hyp_40434, Finsupp.add_apply, core_arithmetic_eq_lem_15176 _ hG, core_arithmetic_eq_lem_15176 _ hG']
        show -M.idealIdealDef Ω ⟨i, Q⟩ (G ⟨i, Q⟩ * G' ⟨i, Q⟩) = _
        rw [hV.matrix_eq_lem_2122 _ _ _ (hG.ne _) (hG'.ne _)]
        ring
      refine ⟨e, by unfold artinGaloisDef_464; rw [e, SchemesCurvesNs8.witt_subspace_le_lem_1044], ?_⟩
      rw [hs _ h_step_hyp_40434 i P, hs _ hG i P, hs _ hG' i P]
      exact map_mul _ _ _
  · have hu0 : ∀ β, G' β / G β ≠ 0 := fun β => div_ne_zero (hu β).1 (hG.ne β)
    have hu1 : ∀ β, (G' β / G β)⁻¹ ∈ M.CoreArithmeticNs16 β := fun β => by
      rw [inv_div]
      exact (hu β).2.2
    have hsplit : ∀ β, G' β = G β * (G' β / G β) := fun β =>
      (mul_div_cancel₀ _ (hG.ne β)).symm
    have hvu : ∀ β, M.v β.1 (G' β) = M.v β.1 (G β) := fun β => by
      rw [hsplit β, map_mul, ArtinGaloisNs1124.val_eq_lem_172 (hu0 β) (hu β).2.1.2.1 (hu1 β).2.1, mul_one]
    have h_step_hyp_30152 : ∀ x : Place Ω F, x.nat_deg_exists_lem (G' (M.sp x)) = x.nat_deg_exists_lem (G (M.sp x)) := fun x => by
      rw [hsplit (M.sp x), hC.val_eq_lem_308 Ω F x _ _ (hG.ne _) (hu0 _),
        ArtinGaloisNs1124.artin_galois_eq_zero_lem_626 k (hu0 _) (hu _).2.1 (hu1 _) x (M.core_arithmetic_iff_lem_880 x), add_zero]
    have h_step_hyp_41172 : AbsStruct16 M G' := by
      refine ⟨fun β => (hu β).1, fun β => ?_, fun i P P' => ?_, ?_⟩
      · have h' : G' (S.matrix_linear_eq_lem_3368 β) / G (S.matrix_linear_eq_lem_3368 β) ∈ M.CoreArithmeticNs16 β := by
          have := (hu (S.matrix_linear_eq_lem_3368 β)).2.1
          rwa [M.artin_galois_iff_lem_772] at this
        have hb := hG.ne β
        have hb' := (hu β).1
        have ho := hG.ne (S.matrix_linear_eq_lem_3368 β)
        have e : G' (S.matrix_linear_eq_lem_3368 β) / G' β =
            G (S.matrix_linear_eq_lem_3368 β) / G β * (G' (S.matrix_linear_eq_lem_3368 β) / G (S.matrix_linear_eq_lem_3368 β)) * (G β / G' β) := by
          field_simp
        rw [e]
        exact ArtinGaloisNs1124.matrix_linear_mem_lem_20 k (ArtinGaloisNs1124.matrix_linear_mem_lem_20 k (hG.matrix_linear_eq_lem_3368 β) h') (hu β).2.2
      · exact (hvu ⟨i, P⟩).trans ((hG.size i P P').trans (hvu ⟨i, P'⟩).symm)
      · simp only [h_step_hyp_30152]
        exact hG.fin
    refine ⟨h_step_hyp_41172, ?_, ?_, ?_, ?_⟩
    · ext x
      rw [hd _ h_step_hyp_41172, hd _ hG, h_step_hyp_30152]
    · funext i
      ext P
      rw [core_arithmetic_eq_lem_15176 _ h_step_hyp_41172, core_arithmetic_eq_lem_15176 _ hG, hsplit ⟨i, P⟩, hV.matrix_eq_lem_2122 _ _ _ (hG.ne _) (hu0 _),
        ArtinGaloisNs1124.artin_galois_eq_zero_lem_276 k ht X hM hR (hu0 _) (hu _).2.1 (hu1 _), add_zero]
    · funext i
      obtain ⟨P⟩ := ArtinGaloisNs1124.card_le_lem_860 k i
      rw [hs _ h_step_hyp_41172 i P, hs _ hG i P]
      exact hvu ⟨i, P⟩
    · ext φ
      show (∀ β, φ / G' β ∈ M.CoreArithmeticNs16 β) ↔ ∀ β, φ / G β ∈ M.CoreArithmeticNs16 β
      constructor
      · intro h β
        have e : φ / G β = φ / G' β * (G' β / G β) := (div_mul_div_cancel₀ (hu β).1).symm
        rw [e]
        exact ArtinGaloisNs1124.matrix_linear_mem_lem_20 k (h β) (hu β).2.1
      · intro h β
        have e : φ / G' β = φ / G β * (G β / G' β) := (div_mul_div_cancel₀ (hG.ne β)).symm
        rw [e]
        exact ArtinGaloisNs1124.matrix_linear_mem_lem_20 k (h β) (hu β).2.2

end Arithmetic2.Parshin.CoreArithmeticNs12
