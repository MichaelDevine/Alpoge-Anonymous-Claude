import Proofs.PolynomialRings.MilnorWoodComp

noncomputable section

open MeasureTheory Set Filter Topology

namespace Arithmetic2.MilnorWood.Core
open Hyperbolic (Space2)

private theorem mvpoly_poly_abs_eq_zero_lem_2 {Δ : MvPolynomial (Fin 1) ℂ} (hΔ : Δ ≠ 0) :
    {s : Space2 1 | MvPolynomial.eval s Δ = 0}.Finite := by
  have key : ∀ (Q : MvPolynomial (Fin 1) ℂ) (s : Space2 1),
      MvPolynomial.eval s Q = (MvPolynomial.aeval (fun _ => Polynomial.X) Q).eval (s 0) := by
    intro Q s
    induction Q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp, Fin.fin_one_eq_zero i]
  set P : Polynomial ℂ := MvPolynomial.aeval (fun _ => Polynomial.X) Δ
  have hP : P ≠ 0 := by
    intro h0
    apply hΔ
    apply MvPolynomial.funext
    intro s
    simp [key, P, h0]
  refine ((P.roots.toFinset.finite_toSet).image fun t : ℂ => fun _ : Fin 1 => t).subset ?_
  intro s hs
  refine ⟨s 0, ?_, ?_⟩
  · rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot, ← key]
    exact hs
  · funext i
    rw [Fin.fin_one_eq_zero i]

private theorem mvpoly_poly_abs_ne_zero_lem_22 {Δ : MvPolynomial (Fin 1) ℂ} (hΔ : Δ ≠ 0) :
    IsConnected {s : Space2 1 | MvPolynomial.eval s Δ ≠ 0} := by
  have hrank : 1 < Module.rank ℝ (Space2 1) := by
    rw [← Module.finrank_eq_rank]
    simp [Module.finrank_pi_fintype, Complex.finrank_real_complex]
  exact (mvpoly_poly_abs_eq_zero_lem_2 hΔ).countable.isConnected_compl_of_one_lt_rank hrank

private theorem mvpoly_poly_abs_ne_zero_lem_16 {Δ : MvPolynomial (Fin 1) ℂ} (hΔ : Δ ≠ 0) :
    {s : Space2 1 | MvPolynomial.eval s Δ ≠ 0}.Infinite := by
  have : Infinite (Space2 1) :=
    Infinite.of_injective (fun t : ℂ => fun _ : Fin 1 => t) fun a b h => congrFun h 0
  exact (mvpoly_poly_abs_eq_zero_lem_2 hΔ).infinite_compl

private theorem combinatorics_graph_subset_lem_26 {T B : Type} [TopologicalSpace T] [TopologicalSpace B] {Ω : Set T}
    {p : T → B} {O : Set B} (hc : IsCoveringMapOn (Ω.domRestrict p) O) (hmaps : ∀ x ∈ Ω, p x ∈ O)
    (hO : IsPreconnected O) (coeff_ne_zero_of_val_lem : Ω.Nonempty) : O ⊆ p '' Ω := by
  set f := Ω.domRestrict p
  have hrange : range f = p '' Ω := by
    ext y
    constructor
    · rintro ⟨e, rfl⟩
      exact ⟨e.1, e.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  have hcover : ∀ x ∈ O, x ∈ interior (range f) ∨ x ∈ interior (range f)ᶜ := by
    intro x hx
    obtain ⟨-, W, hxW, hW, -, H, hH⟩ := hc x hx
    by_cases hx' : x ∈ range f
    · obtain ⟨e₀, he₀⟩ := hx'
      refine Or.inl (mem_interior.2 ⟨W, fun y hy => ?_, hW, hxW⟩)
      refine ⟨(H.symm (⟨y, hy⟩, ⟨e₀, he₀⟩)).1, ?_⟩
      rw [← hH, H.apply_symm_apply]
    · refine Or.inr (mem_interior.2 ⟨W, ?_, hW, hxW⟩)
      rintro y hy ⟨e, rfl⟩
      exact hx' ⟨(H ⟨e, hy⟩).2.1, (H ⟨e, hy⟩).2.2⟩
  rw [← hrange]
  by_contra hsub
  obtain ⟨x₁, h_step_hyp_39360, hx₁⟩ := not_subset.1 hsub
  obtain ⟨ω, hω⟩ := coeff_ne_zero_of_val_lem
  have h_step_hyp_25444 : p ω ∈ range f := ⟨⟨ω, hω⟩, rfl⟩
  have hu : (O ∩ interior (range f)).Nonempty := by
    refine ⟨p ω, hmaps ω hω, ?_⟩
    rcases hcover (p ω) (hmaps ω hω) with h | h
    · exact h
    · exact absurd h_step_hyp_25444 (interior_subset h)
  have core_arithmetic_eq_lem_15176 : (O ∩ interior (range f)ᶜ).Nonempty := by
    refine ⟨x₁, h_step_hyp_39360, ?_⟩
    rcases hcover x₁ h_step_hyp_39360 with h | h
    · exact absurd (interior_subset h) hx₁
    · exact h
  obtain ⟨y, -, h_step_hyp_306, hyv⟩ := hO _ _ isOpen_interior isOpen_interior (fun x hx => hcover x hx) hu core_arithmetic_eq_lem_15176
  exact interior_subset hyv (interior_subset h_step_hyp_306)

private theorem combinatorics_graph_exists_of_mvpoly_poly_lem_2 (hS : IsMvpolyPolyDerivNeZeroPred) {T : Type} [TopologicalSpace T] {n : ℕ}
    (V : MatrixLinearNs626 T n) (hV : V.IsMvpolyPolyAbsNeZeroPred2) (hO : IsPreconnected {ξ | MvPolynomial.eval ξ V.Δ ≠ 0}) {s₀ : Space2 n}
    (hs₀ : MvPolynomial.eval s₀ V.Δ ≠ 0) {z : T} (hz : z ∈ V.Ω) :
    ∃ w ∈ V.abs_le_lem_6 s₀, connectedComponentIn V.Ω z = connectedComponentIn V.Ω w := by
  obtain ⟨-, -, -, -, -, -, -, hcomp⟩ := hS n T V hV
  have hK := hcomp z hz
  obtain ⟨w, hw, h_eq_hyp_6708⟩ :=
    combinatorics_graph_subset_lem_26 hK.1.2.2.1 hK.1.2.1 hO hK.2.nonempty (show s₀ ∈ _ from hs₀)
  exact ⟨w, ⟨connectedComponentIn_subset _ _ hw, h_eq_hyp_6708⟩, connectedComponentIn_eq hw⟩

private theorem ncard_eq_of_mvpoly_poly_lem (hS : IsMvpolyPolyDerivNeZeroPred) {T : Type} [TopologicalSpace T] {n : ℕ}
    (V : MatrixLinearNs626 T n) (hV : V.IsMvpolyPolyAbsNeZeroPred2) {t : Space2 n} (ht : MvPolynomial.eval t V.Δ ≠ 0) :
    (V.Ω.domRestrict V.p ⁻¹' {t}).encard = V.deg_ne_lem := by
  obtain ⟨-, IsPolyCoeffNatDegLePred6, -⟩ := hS n T V hV
  have himage : Subtype.val '' (V.Ω.domRestrict V.p ⁻¹' {t}) = V.abs_le_lem_6 t := by
    ext x
    constructor
    · rintro ⟨e, he, rfl⟩
      exact ⟨e.2, he⟩
    · rintro ⟨hx, hpx⟩
      exact ⟨⟨x, hx⟩, hpx, rfl⟩
  rw [← Subtype.val_injective.encard_image, himage, ← (hV.2.2.2 t).cast_ncard_eq, IsPolyCoeffNatDegLePred6 t ht]

private theorem ncard_le_lem_50 (hS : IsMvpolyPolyDerivNeZeroPred) {T : Type} [TopologicalSpace T] {n : ℕ} (V : MatrixLinearNs626 T n)
    (hV : V.IsMvpolyPolyAbsNeZeroPred2) (ξ : Space2 n) : (V.abs_le_lem_6 ξ).ncard ≤ V.deg_ne_lem := by
  by_cases hξ : MvPolynomial.eval ξ V.Δ = 0
  · have hempty : V.abs_le_lem_6 ξ = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => hV.2.1 x hx.1 ?_
      rw [show V.p x = ξ from hx.2]
      exact hξ
    rw [hempty, ncard_empty]
    exact Nat.zero_le _
  · exact ((hS n T V hV).2.1 ξ hξ).le

private theorem combinatorics_graph_prop_lem_906 {T : Type} [TopologicalSpace T] {n : ℕ} {V : MatrixLinearNs626 T n} {Ω' : Set T}
    (h_step_hyp_31450 : Ω' ⊆ V.Ω) {f : T → ℂ} (hf : V.ComplexAnalyticNs154 f) : (⟨Ω', V.p, V.Δ⟩ : MatrixLinearNs626 T n).ComplexAnalyticNs154 f :=
  fun O σ h => hf O σ ⟨h.1, h.2.1, fun ξ hξ => ⟨h_step_hyp_31450 (h.2.2 ξ hξ).1, (h.2.2 ξ hξ).2⟩⟩

private theorem combinatorics_graph_prop_lem_1486 {T : Type} [TopologicalSpace T] {n : ℕ} {V : MatrixLinearNs626 T n} {Ω' : Set T}
    (h_step_hyp_31450 : Ω' ⊆ V.Ω) {f : T → ℂ} (hf : V.MatrixLinearNs1264 f) : (⟨Ω', V.p, V.Δ⟩ : MatrixLinearNs626 T n).MatrixLinearNs1264 f := by
  obtain ⟨h_step_hyp_59684, a, C, hC⟩ := hf
  exact ⟨combinatorics_graph_prop_lem_906 h_step_hyp_31450 h_step_hyp_59684, a, C, fun x hx => hC x (h_step_hyp_31450 hx)⟩

private theorem combinatorics_graph_prop_of_ncard_abs_lem {Y X L : Type} {n N r : ℕ} (C : MatrixLinearNs626 Y 1) (U : MatrixLinearNs626 X n) (pj : L → X)
    (γ : Y → Space2 n) (g : Fin r → L → ℂ) (h_step_hyp_55236 : ∀ ξ, (C.abs_le_lem_6 ξ).Finite) (h_step_hyp_45570 : ∀ ξ, (C.abs_le_lem_6 ξ).ncard ≤ C.deg_ne_lem)
    (h_mem_hyp_1732 : ∀ ξ, ((U.pull pj).abs_le_lem_6 ξ).Finite)
    (hN : ∀ ξ, {z ∈ (U.pull pj).abs_le_lem_6 ξ | ∀ i, g i z = 0}.ncard ≤ N)
    (K : MatrixLinearNs626 {w : {z : Y × U.Ω // γ z.1 = U.Ω.domRestrict U.p z.2} × L // w.1.1.2.1 = pj w.2} 1)
    (h_eq_hyp_3408 : ∀ w, K.p w = C.p w.1.1.1.1) (h_subset_hyp_24 : ∀ w ∈ K.Ω, w.1.1.1.1 ∈ C.Ω ∧ ∀ i, g i w.1.2 = 0) :
    K.deg_ne_lem ≤ N * C.deg_ne_lem := by
  classical
  show ⨆ ξ, (K.abs_le_lem_6 ξ).ncard ≤ N * C.deg_ne_lem
  refine ciSup_le' fun ξ => ?_
  have h_finite_hyp_184 : ∀ η, {z ∈ (U.pull pj).abs_le_lem_6 η | ∀ i, g i z = 0}.Finite := fun η =>
    (h_mem_hyp_1732 η).subset fun z hz => hz.1
  let S : Finset (Y × L) := (h_step_hyp_55236 ξ).toFinset.biUnion fun y => ({y} : Finset Y) ×ˢ (h_finite_hyp_184 (γ y)).toFinset
  have hS : S.card ≤ N * C.deg_ne_lem := by
    calc S.card ≤ ∑ y ∈ (h_step_hyp_55236 ξ).toFinset, (({y} : Finset Y) ×ˢ (h_finite_hyp_184 (γ y)).toFinset).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ (h_step_hyp_55236 ξ).toFinset, N := by
          refine Finset.sum_le_sum fun y _ => ?_
          rw [Finset.card_product, Finset.card_singleton, one_mul, ← Set.ncard_eq_toFinset_card _ (h_finite_hyp_184 (γ y))]
          exact hN (γ y)
      _ = (h_step_hyp_55236 ξ).toFinset.card * N := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ N * C.deg_ne_lem := by
          rw [mul_comm]
          refine Nat.mul_le_mul_left N ?_
          rw [← Set.ncard_eq_toFinset_card _ (h_step_hyp_55236 ξ)]
          exact h_step_hyp_45570 ξ
  refine le_trans ?_ hS
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun w => (w.1.1.1.1, w.1.2)) ?_ ?_ (Finset.finite_toSet S)
  · intro w hw
    obtain ⟨h_step_hyp_51586, hwp⟩ := hw
    obtain ⟨hy, hg⟩ := h_subset_hyp_24 w h_step_hyp_51586
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨w.1.1.1.1, (Set.Finite.mem_toFinset _).2 ⟨hy, ?_⟩, ?_⟩
    · show C.p w.1.1.1.1 ∈ ({ξ} : Set (Space2 1))
      rw [← h_eq_hyp_3408]
      exact hwp
    · rw [Finset.mem_product, Finset.mem_singleton, Set.Finite.mem_toFinset]
      refine ⟨rfl, ⟨?_, ?_⟩, hg⟩
      · show pj w.1.2 ∈ U.Ω
        rw [← w.2]
        exact w.1.1.1.2.2
      · show U.p (pj w.1.2) ∈ ({γ w.1.1.1.1} : Set (Space2 n))
        rw [← w.2, Set.mem_singleton_iff]
        exact w.1.1.2.symm
  · rintro ⟨⟨⟨⟨y, x⟩, hx⟩, l⟩, hw⟩ - ⟨⟨⟨⟨y', x'⟩, hx'⟩, l'⟩, hw'⟩ - h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hxx : x = x' := Subtype.ext (hw.trans hw'.symm)
    subst hxx
    rfl

private theorem abs_eq_zero_of_mvpoly_poly_lem_4 (hS : IsMvpolyPolyDerivNeZeroPred) {T : Type} [TopologicalSpace T] {n r : ℕ}
    (V : MatrixLinearNs626 T n) (hV : V.IsMvpolyPolyAbsNeZeroPred2) (hO : IsPreconnected {ξ | MvPolynomial.eval ξ V.Δ ≠ 0})
    (hs : ∃ s₀, MvPolynomial.eval s₀ V.Δ ≠ 0) (G : Fin r → T → ℂ) (hG : ∀ i, V.ComplexAnalyticNs154 (G i))
    (coeff_ne_zero_of_val_lem : ∀ w ∈ V.Ω, ∃ i, ∃ x ∈ connectedComponentIn V.Ω w, G i x ≠ 0) :
    volume (V.p '' {x ∈ V.Ω | ∀ i, G i x = 0}) = 0 := by
  obtain ⟨s₀, hs₀⟩ := hs
  choose i y hy h_tendsto_hyp_40 using coeff_ne_zero_of_val_lem
  have : Countable (V.abs_le_lem_6 s₀) := (hV.2.2.2 s₀).countable.to_subtype
  have h_step_hyp_34084 : ∀ w : V.abs_le_lem_6 s₀,
      volume (V.p '' {x ∈ connectedComponentIn V.Ω w | G (i w w.2.1) x = 0}) = 0 := by
    rintro ⟨w, hw⟩
    have h_step_hyp_20834 : MatrixLinearNs626.IsMatrixLinearEqPred1430 (⟨connectedComponentIn V.Ω w, V.p, V.Δ⟩ : MatrixLinearNs626 T n) :=
      (hS n T V hV).2.2.2.2.2.2.2 w hw.1
    exact ((hS n T _ h_step_hyp_20834.1).2.2.2.2.2.2.1 isPreconnected_connectedComponentIn (G (i w hw.1))
      (combinatorics_graph_prop_lem_906 (connectedComponentIn_subset _ _) (hG _)) ⟨y w hw.1, hy w hw.1, h_tendsto_hyp_40 w hw.1⟩).2
  have hsub : V.p '' {x ∈ V.Ω | ∀ i, G i x = 0} ⊆
      ⋃ w : V.abs_le_lem_6 s₀, V.p '' {x ∈ connectedComponentIn V.Ω w | G (i w w.2.1) x = 0} := by
    rintro _ ⟨x, ⟨hx, h_ne_zero_hyp_1812⟩, rfl⟩
    obtain ⟨w, hw, hxw⟩ := combinatorics_graph_exists_of_mvpoly_poly_lem_2 hS V hV hO hs₀ hx
    refine mem_iUnion.2 ⟨⟨w, hw⟩, x, ⟨?_, h_ne_zero_hyp_1812 _⟩, rfl⟩
    rw [← hxw]
    exact mem_connectedComponentIn hx
  exact measure_mono_null hsub (measure_iUnion_null h_step_hyp_34084)

theorem combinatorics_graph_eq_lem_912 : IsPolynomialRingsEqPred476 := by
  intro hL primeDef_116 h_step_hyp_40584 h_step_hyp_59878 h_eq_hyp_2486 h_step_hyp_30450 n N X _ A U I hU h_le_hyp_12420 convexMeasureDef_844
  obtain ⟨Y, _, C, γ, i₀, h_step_hyp_35444, h_step_hyp_3590, h_step_hyp_26646, hγ⟩ := h_step_hyp_59878 n I U.Δ convexMeasureDef_844
  have hC : C.IsMvpolyPolyAbsNeZeroPred2 := h_step_hyp_35444.1
  have hbase : IsConnected {s : Space2 1 | MvPolynomial.eval s C.Δ ≠ 0} := mvpoly_poly_abs_ne_zero_lem_22 hC.1
  obtain ⟨s₀, hs₀⟩ := hbase.nonempty
  have hπ₁ : C.AbelianHeightsNs8 (polynomialRingsDef_812 γ (U.Ω.domRestrict U.p)) U.deg_ne_lem :=
    (h_eq_hyp_2486 1 U.deg_ne_lem Y U.Ω (Space2 n) C γ (U.Ω.domRestrict U.p) {ξ | MvPolynomial.eval ξ U.Δ ≠ 0} h_step_hyp_3590
      (fun y _ => (hγ y).2.1) hU.2.2.1).2 fun t ht => ncard_eq_of_mvpoly_poly_lem hL.deriv_sum_eq_of_analytic_lem U hU ht
  have h_eq_hyp_7004 := hL.cover 1 Y _ C _ _ hC hπ₁
  set C₁ := C.pull (polynomialRingsDef_812 γ (U.Ω.domRestrict U.p)) with h_step_hyp_35406
  have hC₁ : C₁.IsMvpolyPolyAbsNeZeroPred2 := h_eq_hyp_7004.1
  let ι₁ : {z : Y × U.Ω // γ z.1 = U.Ω.domRestrict U.p z.2} → X := fun z => z.1.2.1
  have hι₁ : Continuous ι₁ := continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  have h_step_hyp_44234 : ∀ z, U.p (ι₁ z) = γ z.1.1 := fun z => z.2.symm
  have h_step_hyp_12294 : ∀ l, C₁.MatrixLinearNs1264 fun z => U.p (ι₁ z) l := fun l => by
    have := h_eq_hyp_7004.2.2.2.1 _ (h_step_hyp_26646 l)
    convert this using 2 with z
    exact congrFun (h_step_hyp_44234 z) l
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ j in atTop, ∀ w₁ ∈ C₁.abs_le_lem_6 s₀,
      ∀ z ∈ ((C₁.comp w₁).pull (polynomialRingsDef_812 ι₁ (A.proj j))).Ω,
        N * C.deg_ne_lem < (((C₁.comp w₁).pull (polynomialRingsDef_812 ι₁ (A.proj j))).comp z).deg_ne_lem := by
    refine (Filter.eventually_all_finite (hC₁.2.2.2 s₀)).2 fun w₁ hw₁ => ?_
    have hK : (C₁.comp w₁).IsMatrixLinearEqPred1430 := (hL.deriv_sum_eq_of_analytic_lem 1 _ C₁ hC₁).2.2.2.2.2.2.2 w₁ hw₁.1
    refine h_step_hyp_30450 n (N * C.deg_ne_lem) X _ A U (C₁.comp w₁) ι₁ h_le_hyp_12420 hK hι₁ (fun z _ => z.1.2.2)
      (fun l => combinatorics_graph_prop_lem_1486 (connectedComponentIn_subset _ _) (h_step_hyp_12294 l)) ?_
    rintro ⟨ξ, hξ⟩
    have hsurj := combinatorics_graph_subset_lem_26 hK.1.2.2.1 hK.1.2.1 hbase.isPreconnected hK.2.nonempty
    obtain ⟨a, ha, b, hb, hab⟩ := (mvpoly_poly_abs_ne_zero_lem_16 hC.1).nontrivial
    obtain ⟨norm_abs_le_lem_50, hza, rfl⟩ := hsurj ha
    obtain ⟨surjDef_24, hzb, rfl⟩ := hsurj hb
    apply hab
    funext k
    fin_cases k
    have e₁ := (hγ norm_abs_le_lem_50.1.1).1
    have e₂ := (hγ surjDef_24.1.1).1
    rw [← h_step_hyp_44234, hξ norm_abs_le_lem_50 hza] at e₁
    rw [← h_step_hyp_44234, hξ surjDef_24 hzb] at e₂
    exact e₁.symm.trans e₂
  filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12] with j hj
  intro r g hg hN
  by_contra hcon
  push Not at hcon
  have h_eq_hyp_5124 := (primeDef_116 X A j).2.1 n U
  have hπ₂ : C₁.AbelianHeightsNs8 (polynomialRingsDef_812 ι₁ (A.proj j)) (A.N j).index :=
    (h_eq_hyp_2486 1 _ _ (A.CoreArithmeticNs172 j) X C₁ ι₁ (A.proj j) U.Ω hι₁ (fun z _ => z.1.2.2) h_eq_hyp_5124.1).2 h_eq_hyp_5124.2
  have h_eq_hyp_1998 := hL.cover 1 _ _ C₁ _ _ hC₁ hπ₂
  set C₂ := C₁.pull (polynomialRingsDef_812 ι₁ (A.proj j)) with h_step_hyp_61756
  have hC₂ : C₂.IsMvpolyPolyAbsNeZeroPred2 := h_eq_hyp_1998.1
  have h_eq_hyp_1366 : (U.pull (A.proj j)).IsMvpolyPolyAbsNeZeroPred2 := (hL.cover n X _ U _ _ hU h_eq_hyp_5124).1
  let G : Fin r → {w : {z : Y × U.Ω // γ z.1 = U.Ω.domRestrict U.p z.2} × A.CoreArithmeticNs172 j // ι₁ w.1 = A.proj j w.2} → ℂ :=
    fun i w => g i w.1.2
  have h_measurable_hyp_90 : ∀ i, C₂.MatrixLinearNs1264 (G i) := by
    intro i
    have h_step_hyp_44144 := (h_step_hyp_40584 n (A.CoreArithmeticNs172 j) (U.pull (A.proj j)) h_eq_hyp_1366).2 1 _ C₂ (fun w => w.1.2) hC₂
      (continuous_snd.comp continuous_subtype_val).continuousOn
      (fun w _ => by
        show A.proj j w.1.2 ∈ U.Ω
        rw [← w.2]
        exact w.1.1.1.2.2)
      (fun l => by
        have := h_eq_hyp_1998.2.2.2.1 _ (h_step_hyp_12294 l)
        convert this using 2 with w
        show U.p (A.proj j w.1.2) l = U.p (ι₁ w.1.1) l
        rw [w.2])
    exact h_step_hyp_44144.2.1 (g i) (hg i)
  by_cases core_arithmetic_eq_lem_7230 : ∃ w ∈ C₂.Ω, ∀ i, ∀ x ∈ connectedComponentIn C₂.Ω w, G i x = 0
  · obtain ⟨w, hw, hw0⟩ := core_arithmetic_eq_lem_7230
    obtain ⟨w₁, hw₁, hcomp⟩ :=
      combinatorics_graph_exists_of_mvpoly_poly_lem_2 hL.deriv_sum_eq_of_analytic_lem C₁ hC₁ hbase.isPreconnected hs₀ hw
    have hwK : w ∈ ((C₁.comp w₁).pull (polynomialRingsDef_812 ι₁ (A.proj j))).Ω := by
      show polynomialRingsDef_812 ι₁ (A.proj j) w ∈ connectedComponentIn C₁.Ω w₁
      rw [← hcomp]
      exact mem_connectedComponentIn hw
    have hlt := hj w₁ hw₁ w hwK
    refine absurd (combinatorics_graph_prop_of_ncard_abs_lem C U (A.proj j) γ g hC.2.2.2 (ncard_le_lem_50 hL.deriv_sum_eq_of_analytic_lem C hC)
      h_eq_hyp_1366.2.2.2 hN _ (fun _ => rfl) fun x hx => ?_) (not_le.2 hlt)
    have hx' : x ∈ connectedComponentIn C₂.Ω w :=
      connectedComponentIn_mono _ (preimage_mono (connectedComponentIn_subset _ _)) hx
    exact ⟨connectedComponentIn_subset C₂.Ω w hx', fun i => hw0 i x hx'⟩
  · push Not at core_arithmetic_eq_lem_7230
    have h_step_hyp_34084 := abs_eq_zero_of_mvpoly_poly_lem_4 hL.deriv_sum_eq_of_analytic_lem C₂ hC₂ hbase.isPreconnected ⟨s₀, hs₀⟩ G
      (fun i => (h_measurable_hyp_90 i).1) core_arithmetic_eq_lem_7230
    have hsub : {s : Space2 1 | MvPolynomial.eval s C.Δ ≠ 0} ⊆ C₂.p '' {x ∈ C₂.Ω | ∀ i, G i x = 0} := by
      intro s hs
      obtain ⟨y, hy, rfl⟩ :=
        combinatorics_graph_subset_lem_26 hC.2.2.1 hC.2.1 hbase.isPreconnected h_step_hyp_35444.2.nonempty hs
      obtain ⟨z, hz, h_step_hyp_21172⟩ := hcon (γ y) (hγ y).2.1 (hγ y).2.2
      have h_mem_hyp_1992 : A.proj j z ∈ U.Ω := hz.1
      have h_norm_lt_hyp_2 : γ y = U.Ω.domRestrict U.p ⟨A.proj j z, h_mem_hyp_1992⟩ := (hz.2 : U.p (A.proj j z) = γ y).symm
      exact ⟨⟨(⟨(y, ⟨A.proj j z, h_mem_hyp_1992⟩), h_norm_lt_hyp_2⟩, z), rfl⟩, ⟨hy, h_step_hyp_21172⟩, rfl⟩
    have hpos : 0 < volume {s : Space2 1 | MvPolynomial.eval s C.Δ ≠ 0} :=
      (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const).measure_pos volume hbase.nonempty
    exact absurd (measure_mono_null hsub h_step_hyp_34084) hpos.ne'

end Arithmetic2.MilnorWood.Core
