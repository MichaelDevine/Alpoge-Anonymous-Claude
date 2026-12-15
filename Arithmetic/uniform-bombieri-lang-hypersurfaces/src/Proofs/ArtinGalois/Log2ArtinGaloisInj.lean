import Proofs.ArtinGalois.ArtinGaloisSpreadNsSpreadMatrixLinearNs2798

noncomputable section

open MvPolynomial Arithmetic2.V.SchemeSetting

namespace Arithmetic2.Hyperbolic.Log2

namespace ArtinGaloisSpreadNs

theorem artin_galois_prop_of_inj_lem_62 {m M : ℕ} {ι : Fin m → Fin M} (hι : Function.Injective ι)
    {S' : Set (Space2 m)} {S : Set (Space2 M)} (hS : ∀ y ∈ S', MatrixLinearNs2798 ι y ∈ S) {L : ℝ}
    {p q : Space2 m} (h : Chain2 S' L p q) :
    Chain2 S L (MatrixLinearNs2798 ι p) (MatrixLinearNs2798 ι q) := by
  induction h with
  | refl p c hc =>
    rw [convex_measure_eq_lem_1178 hι]
    exact Chain2.refl _ c hc
  | step L p X a c hX h_mem_hyp_1612 ha hc _ ih =>
    rw [convex_measure_eq_lem_1178 hι]
    refine Chain2.step L (MatrixLinearNs2798 ι p) (fun z => MatrixLinearNs2798 ι (X z)) a c ?_
      (fun z hz => hS _ (h_mem_hyp_1612 z hz)) ha hc ih
    refine differentiableOn_pi.2 fun i => ?_
    by_cases hi : i ∈ Set.range ι
    · obtain ⟨j, rfl⟩ := hi
      simp only [witt_subspace_eq_zero_of_inj_lem hι]
      exact differentiableOn_pi.1 hX j
    · simp only [witt_subspace_eq_zero_lem_202 _ hi]
      exact differentiableOn_const 0

theorem artin_galois_prop_of_inj_lem_38 {m M : ℕ} {ι : Fin m → Fin M} (hι : Function.Injective ι)
    {S' Δ' : Set (Space2 m)} {S Δ : Set (Space2 M)} (hS : ∀ y ∈ S', MatrixLinearNs2798 ι y ∈ S)
    (hΔ : ∀ y ∈ S', MatrixLinearNs2798 ι y ∈ Δ → y ∈ Δ') (h : IsPolynomialRingsExistsPred476 S Δ) :
    IsPolynomialRingsExistsPred476 S' Δ' := by
  intro p hp q hq hch
  rcases h _ (hS p hp) _ (hS q hq)
      (fun ε hε => (hch ε hε).imp fun L hL => ⟨hL.1, artin_galois_prop_of_inj_lem_62 hι hS hL.2⟩) with
    ⟨c, hc⟩ | ⟨h_not_hyp_16, h_ne_zero_hyp_1828⟩
  · exact Or.inl ⟨c, inj_prop_lem_170 hι (hc.trans (convex_measure_eq_lem_1178 hι c p).symm)⟩
  · exact Or.inr ⟨hΔ p hp h_not_hyp_16, hΔ q hq h_ne_zero_hyp_1828⟩

variable {k K L : Type} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem artin_galois_eq_lem_3014 {Y : ArtinGaloisNs80 k K} {y : Fin (Y.M + 1) → L} (hy : WittSubspaceNs904.IsArtinGaloisPropPred76 Y y)
    {a : L} (ha : a ≠ 0) : WittSubspaceNs904.IsArtinGaloisPropPred76 Y (a • y) := by
  refine ⟨smul_ne_zero ha hy.1, fun G e hG h_ne_zero_hyp_1812 => ?_⟩
  rw [PolynomialRingsNs2182.polynomial_rings_eq_of_mvpoly_poly_lem_662 hG, hy.2 G e hG h_ne_zero_hyp_1812, mul_zero]

theorem artin_galois_prop_of_mvpoly_poly_lem_98 {m s d : ℕ} {g : Fin s → MvPolynomial (Fin (m + 1)) k}
    (hg : ∀ l, (g l).IsHomogeneous d) {y : Fin (m + 1) → L} {O : ValuationSubring L}
    (h : OffBoundary g d y O)
    {a : L} (ha : a ≠ 0) : OffBoundary g d (a • y) O := by
  intro b hb log_height_finrank_le_lem_62
  have hb' : y b ≠ 0 := fun h0 => hb (by simp [h0])
  obtain ⟨l, hl⟩ := h b hb' fun i => by
    have := log_height_finrank_le_lem_62 i
    simpa only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ ha] using this
  refine ⟨l, ?_⟩
  rwa [PolynomialRingsNs2182.polynomial_rings_eq_of_mvpoly_poly_lem_662 (hg l), Pi.smul_apply, smul_eq_mul, mul_pow,
    mul_div_mul_left _ _ (pow_ne_zero d ha)]

theorem artin_galois_eq_of_mvpoly_poly_lem_230 {F : Type} [Field F] [Algebra k F] (V : PolynomialRingsNs1224 F) {m s d : ℕ}
    {ι : Fin (m + 1) → Fin (V.M + 1)} (hι : Function.Injective ι)
    (hS : ∀ i, X i ∉ V.ideal ↔ i ∈ Set.range ι)
    (g : Fin s → MvPolynomial (Fin (V.M + 1)) k) {x : Fin (V.M + 1) → F} (hx : V.IsWittSubspacePropPred52 x)
    {O : ValuationSubring F} (h : OffBoundary g d x O) :
    OffBoundary (fun l => mvpolyPolyInjDef ι (map (algebraMap k F) (g l))) d (x ∘ ι) O := by
  intro b hb log_height_finrank_le_lem_62
  obtain ⟨l, hl⟩ := h (ι b) hb fun i => by
    by_cases hi : i ∈ Set.range ι
    · obtain ⟨j, rfl⟩ := hi
      exact log_height_finrank_le_lem_62 j
    · rw [artin_galois_eq_zero_lem_130 V hS hx hi, zero_div]
      exact zero_mem O
  refine ⟨l, ?_⟩
  rwa [artin_galois_eq_of_mvpoly_poly_lem_334 hι, artin_galois_eq_of_inj_lem_24 V hS hι hx, aeval_map_algebraMap]

end ArtinGaloisSpreadNs

open ArtinGaloisSpreadNs in
theorem abs_eq_lem_1424 : IsCoreArithmeticEqPred2388 := by
  intro h_step_hyp_53104 hC h_step_hyp_13306 k _ _ _ N s d G H g hk hGH hg h_step_hyp_40516 F _ _ _ T
  rcases N with _ | M
  · refine Set.Finite.subset Set.finite_empty fun x _ => ?_
    exact x.rep_nonzero (Subsingleton.elim _ _)
  by_contra hinf
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨V, hM, n, Q, hn, matrix_linear_mem_lem_1702, hQP, hQ⟩ := hC F M _ hinf
  subst hM
  have key : ∀ (P : MvPolynomial (Fin (V.M + 1)) F) (e : ℕ), P.IsHomogeneous e →
      ((∀ x ∈ Q, aeval x.rep P = 0) ↔ P ∈ V.ideal) := by
    intro P e hP
    have h := (hQ P e hP).1
    rwa [PolynomialRingsNs146.polynomial_rings_eq_of_mvpoly_poly_lem_506] at h
  have h_le_hyp_10380 : ∀ x ∈ Q, V.IsWittSubspacePropPred52 x.rep := fun x hx =>
    polynomial_rings_prop_of_mvpoly_poly_lem_132 V x.rep_nonzero fun P e hP h_step_hyp_10226 => (key P e hP).2 h_step_hyp_10226 x hx
  obtain ⟨m, ι, hι, hS⟩ : ∃ (m : ℕ) (ι : Fin (m + 1) → Fin (V.M + 1)),
      Function.Injective ι ∧ ∀ i, X i ∉ V.ideal ↔ i ∈ Set.range ι := by
    classical
    obtain ⟨b, hb⟩ := V.relevant
    set S := Finset.univ.filter fun i : Fin (V.M + 1) => X i ∉ V.ideal
    obtain ⟨m, hm⟩ : ∃ m, S.card = m + 1 :=
      Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.2 ⟨b, by simp [S, hb]⟩)
    refine ⟨m, S.orderEmbOfFin hm, (S.orderEmbOfFin hm).injective, fun i => ?_⟩
    rw [Finset.range_orderEmbOfFin]
    simp [S]
  let φ : F →ₐ[k] ℂ := IsAlgClosed.lift
  let _ : Algebra F ℂ := φ.toRingHom.toAlgebra
  have : IsScalarTower k F ℂ := IsScalarTower.of_algebraMap_eq fun a => (φ.commutes a).symm
  have h_mem_hyp_686 : ∀ f ∈ G, map (algebraMap k F) f ∈ V.ideal := by
    intro f hf
    obtain ⟨e, he⟩ := hGH f (Or.inl hf)
    refine (key _ e (he.map _)).1 fun x hx => ?_
    rw [aeval_map_algebraMap]
    exact (hQP hx).1 f hf
  obtain ⟨x₀, hx₀⟩ := (hQ 0 0 (isHomogeneous_zero _ _ _)).2.2.nonempty
  obtain ⟨h, hH, h_step_hyp_48532⟩ := (hQP hx₀).2.1
  obtain ⟨e, he⟩ := hGH h (Or.inr hH)
  have h_le_hyp_3440 : map (algebraMap k F) h ∉ V.ideal := fun hm => h_step_hyp_48532 (by
    rw [← aeval_map_algebraMap F]
    exact (key _ e (he.map _)).2 hm x₀ hx₀)
  obtain ⟨l₀, hl₀⟩ : ∃ l, map (algebraMap k F) (g l) ∉ V.ideal := by
    obtain ⟨b, hb⟩ : ∃ b, x₀.rep b ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact x₀.rep_nonzero (funext hcon)
    obtain ⟨l, hl⟩ := (hQP hx₀).2.2 ⊤ (fun c _ => ValuationSubring.mem_top c) b hb
      fun i => ValuationSubring.mem_top _
    refine ⟨l, fun hm => ?_⟩
    have h0 : aeval x₀.rep (g l) = 0 := by
      rw [← aeval_map_algebraMap F]
      exact (key _ d ((hg l).map _)).2 hm x₀ hx₀
    rw [h0, zero_div, map_zero] at hl
    simp at hl
  let Y := convexMeasureDef_26 V hS
  let g' : Fin s → MvPolynomial (Fin (m + 1)) F := fun l =>
    mvpolyPolyInjDef ι (map (algebraMap k F) (g l))
  let G' : MvPolynomial (Fin (m + 1)) F := mvpolyPolyInjDef ι (map (algebraMap k F) h)
  have hg' : ∀ l, (g' l).IsHomogeneous d := fun l => artin_galois_prop_of_mvpoly_poly_lem_276 hι ((hg l).map _)
  have h_step_hyp_9788 : G'.IsHomogeneous e := artin_galois_prop_of_mvpoly_poly_lem_276 hι (he.map _)
  have h_eq_hyp_5572 : ∃ l, aeval Y.x (g' l) ≠ 0 :=
    ⟨l₀, fun h0 =>
      hl₀ ((artin_galois_iff_of_mvpoly_poly_lem_48 V hS hι ((hg l₀).map _)).1 h0)⟩
  have h_ne_zero_hyp_712 : aeval Y.x G' ≠ 0 := fun h0 =>
    h_le_hyp_3440 ((artin_galois_iff_of_mvpoly_poly_lem_48 V hS hι (he.map _)).1 h0)
  have absDef_164 : IsPolynomialRingsExistsPred476
      {y : Space2 (Y.M + 1) | WittSubspaceNs904.IsArtinGaloisPropPred76 Y y ∧ ∃ l, aeval y (g' l) ≠ 0}
      {y | aeval y G' = 0} := by
    refine artin_galois_prop_of_inj_lem_38 hι ?_ ?_ h_step_hyp_40516
    · rintro y ⟨hy, l, hl⟩
      have hP := artin_galois_prop_of_inj_lem_28 V hS hι hy
      refine ⟨hP.1, fun f hf => ?_, l, ?_⟩
      · have := hP.2 _ (h_mem_hyp_686 f hf)
        rwa [aeval_map_algebraMap] at this
      · rwa [artin_galois_eq_of_mvpoly_poly_lem_334 hι, aeval_map_algebraMap] at hl
    · rintro y - hΔ
      change aeval y G' = 0
      rw [artin_galois_eq_of_mvpoly_poly_lem_334 hι, aeval_map_algebraMap]
      exact hΔ h hH
  have h_step_hyp_14776 := h_step_hyp_13306 F V.SchemesCurvesStruct8 Y n s d e g' G' hn matrix_linear_mem_lem_1702 hg' h_eq_hyp_5572 h_step_hyp_9788 h_ne_zero_hyp_712 absDef_164
  have hF : (⊤ : IntermediateField ℚ F).FG :=
    ArtinGaloisNs242.artin_galois_prop_lem_982 k F hk
  obtain ⟨G'', e'', h_step_hyp_56170, h_step_hyp_28752, hfin⟩ := h_step_hyp_53104 F V.SchemesCurvesStruct8 Y n s d g' hn hF hg' h_eq_hyp_5572 h_step_hyp_14776
  have h_prod_hyp_16 := hfin F T (IntermediateField.fg_top F F)
  classical
  let π : Projectivization F (Fin (V.M + 1) → F) → Projectivization F (Fin (m + 1) → F) :=
    fun x => if hx : x.rep ∘ ι = 0 then
      Projectivization.mk F (fun _ => 1) fun h1 => one_ne_zero (congrFun h1 0)
    else Projectivization.mk F (x.rep ∘ ι) hx
  have h_abs_ne_zero_hyp : {x ∈ Q | aeval (x.rep ∘ ι) G'' ≠ 0}.Finite := by
    refine Set.Finite.of_injOn (f := π) ?_ ?_ h_prod_hyp_16
    · rintro x ⟨hx, hx0⟩
      have hxp := artin_galois_prop_of_inj_lem_8 V hS hι (h_le_hyp_10380 x hx)
      obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F (x.rep ∘ ι) hxp.1
      have hπ : π x = Projectivization.mk F (x.rep ∘ ι) hxp.1 := by simp [π, hxp.1]
      rw [hπ]
      change _ ∧ _ ∧ _
      rw [← ha, Units.smul_def]
      refine ⟨artin_galois_eq_lem_3014 hxp a.ne_zero, ?_, fun O hO => ?_⟩
      · rw [PolynomialRingsNs2182.polynomial_rings_eq_of_mvpoly_poly_lem_662 h_step_hyp_56170]
        exact mul_ne_zero (pow_ne_zero _ a.ne_zero) hx0
      · exact artin_galois_prop_of_mvpoly_poly_lem_98 hg'
          (artin_galois_eq_of_mvpoly_poly_lem_230 V hι hS g (h_le_hyp_10380 x hx) ((hQP hx).2.2 O hO)) a.ne_zero
    · rintro x ⟨hx, -⟩ x' ⟨hx', -⟩ hxx
      have hp := artin_galois_prop_of_inj_lem_8 V hS hι (h_le_hyp_10380 x hx)
      have hp' := artin_galois_prop_of_inj_lem_8 V hS hι (h_le_hyp_10380 x' hx')
      have hπ : π x = Projectivization.mk F (x.rep ∘ ι) hp.1 := by simp [π, hp.1]
      have hπ' : π x' = Projectivization.mk F (x'.rep ∘ ι) hp'.1 := by simp [π, hp'.1]
      rw [hπ, hπ'] at hxx
      obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff F _ _ hp.1 hp'.1).1 hxx
      rw [← Projectivization.mk_rep x, ← Projectivization.mk_rep x']
      refine (Projectivization.mk_eq_mk_iff F _ _ x.rep_nonzero x'.rep_nonzero).2 ⟨a, ?_⟩
      calc a • x'.rep = a • MatrixLinearNs2798 ι (x'.rep ∘ ι) := by
            rw [artin_galois_eq_of_inj_lem_24 V hS hι (h_le_hyp_10380 x' hx')]
        _ = MatrixLinearNs2798 ι (a • (x'.rep ∘ ι)) := by
            rw [Units.smul_def, Units.smul_def, convex_measure_eq_lem_1178 hι]
        _ = MatrixLinearNs2798 ι (x.rep ∘ ι) := by rw [ha]
        _ = x.rep := artin_galois_eq_of_inj_lem_24 V hS hι (h_le_hyp_10380 x hx)
  have h_abs_eq_zero_hyp_4 : {x ∈ Q | aeval x.rep (rename ι G'') = 0}.Infinite := by
    intro hfz
    refine (hQ 0 0 (isHomogeneous_zero _ _ _)).2.2 ((hfz.union h_abs_ne_zero_hyp).subset fun x hx => ?_)
    by_cases h0 : aeval (x.rep ∘ ι) G'' = 0
    · exact Or.inl ⟨hx, by rwa [aeval_rename]⟩
    · exact Or.inr ⟨hx, h0⟩
  have core_arithmetic_eq_lem_7230 := (hQ (rename ι G'') e'' h_step_hyp_56170.rename_isHomogeneous).2.1 h_abs_eq_zero_hyp_4
  have h_eq_hyp_9790 := (key _ e'' h_step_hyp_56170.rename_isHomogeneous).1 core_arithmetic_eq_lem_7230
  exact h_step_hyp_28752 ((artin_galois_iff_of_mvpoly_poly_lem_74 V hS hι h_step_hyp_56170).2 h_eq_hyp_9790)

end Arithmetic2.Hyperbolic.Log2
