import Proofs.Measure.MeasureIntermediateFieldMvpoly8

noncomputable section

open MeasureTheory Set Filter Topology

namespace aux_sym_5167.aux_sym_7962.Core
open AuxNs5459 (AuxStruct22)

private theorem mvpoly_eval_eq_zero_of_complex_lem {Δ : MvPolynomial (Fin 1) ℂ} (hΔ : Δ ≠ 0) :
    {s : AuxStruct22 1 | MvPolynomial.eval s Δ = 0}.Finite := by
  have key : ∀ (Q : MvPolynomial (Fin 1) ℂ) (s : AuxStruct22 1),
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

private theorem mvpoly_eval_ne_zero_of_complex_lem_11 {Δ : MvPolynomial (Fin 1) ℂ} (hΔ : Δ ≠ 0) :
    IsConnected {s : AuxStruct22 1 | MvPolynomial.eval s Δ ≠ 0} := by
  have hrank : 1 < Module.rank ℝ (AuxStruct22 1) := by
    rw [← Module.finrank_eq_rank]
    simp [Module.finrank_pi_fintype, Complex.finrank_real_complex]
  exact (mvpoly_eval_eq_zero_of_complex_lem hΔ).countable.isConnected_compl_of_one_lt_rank hrank

private theorem mvpoly_eval_ne_zero_of_complex_lem_8 {Δ : MvPolynomial (Fin 1) ℂ} (hΔ : Δ ≠ 0) :
    {s : AuxStruct22 1 | MvPolynomial.eval s Δ ≠ 0}.Infinite := by
  have : Infinite (AuxStruct22 1) :=
    Infinite.of_injective (fun t : ℂ => fun _ : Fin 1 => t) fun a b h => congrFun h 0
  exact (mvpoly_eval_eq_zero_of_complex_lem hΔ).infinite_compl

private theorem aux_subset_lem_196 {T B : Type} [TopologicalSpace T] [TopologicalSpace B] {Ω : Set T}
    {p : T → B} {O : Set B} (hc : IsCoveringMapOn (Ω.domRestrict p) O) (hmaps : ∀ x ∈ Ω, p x ∈ O)
    (hO : IsPreconnected O) (aux_sym_8036 : Ω.Nonempty) : O ⊆ p '' Ω := by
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
  obtain ⟨x₁, h_step_34782, hx₁⟩ := not_subset.1 hsub
  obtain ⟨ω, hω⟩ := aux_sym_8036
  have h_step_22505 : p ω ∈ range f := ⟨⟨ω, hω⟩, rfl⟩
  have hu : (O ∩ interior (range f)).Nonempty := by
    refine ⟨p ω, hmaps ω hω, ?_⟩
    rcases hcover (p ω) (hmaps ω hω) with h | h
    · exact h
    · exact absurd h_step_22505 (interior_subset h)
  have aux_sym_6589 : (O ∩ interior (range f)ᶜ).Nonempty := by
    refine ⟨x₁, h_step_34782, ?_⟩
    rcases hcover x₁ h_step_34782 with h | h
    · exact absurd (interior_subset h) hx₁
    · exact h
  obtain ⟨y, -, h_step_241, hyv⟩ := hO _ _ isOpen_interior isOpen_interior (fun x hx => hcover x hx) hu aux_sym_6589
  exact interior_subset hyv (interior_subset h_step_241)

private theorem eq_of_mvpoly_eval_lem_4 (hS : mvpolyComplexDerivDef_4) {T : Type} [TopologicalSpace T] {n : ℕ}
    (V : aux_sym_2191 T n) (hV : V.mvpolyEvalDef_9) (hO : IsPreconnected {ξ | MvPolynomial.eval ξ V.Δ ≠ 0}) {s₀ : AuxStruct22 n}
    (hs₀ : MvPolynomial.eval s₀ V.Δ ≠ 0) {z : T} (hz : z ∈ V.Ω) :
    ∃ w ∈ V.aux_sym_124 s₀, connectedComponentIn V.Ω z = connectedComponentIn V.Ω w := by
  obtain ⟨-, -, -, -, -, -, -, hcomp⟩ := hS n T V hV
  have hK := hcomp z hz
  obtain ⟨w, hw, h_step_38512⟩ :=
    aux_subset_lem_196 hK.1.2.2.1 hK.1.2.1 hO hK.2.nonempty (show s₀ ∈ _ from hs₀)
  exact ⟨w, ⟨connectedComponentIn_subset _ _ hw, h_step_38512⟩, connectedComponentIn_eq hw⟩

private theorem eq_of_mvpoly_eval_lem (hS : mvpolyComplexDerivDef_4) {T : Type} [TopologicalSpace T] {n : ℕ}
    (V : aux_sym_2191 T n) (hV : V.mvpolyEvalDef_9) {t : AuxStruct22 n} (ht : MvPolynomial.eval t V.Δ ≠ 0) :
    (V.Ω.domRestrict V.p ⁻¹' {t}).encard = V.aux_sym_377 := by
  obtain ⟨-, aux_sym_8921, -⟩ := hS n T V hV
  have himage : Subtype.val '' (V.Ω.domRestrict V.p ⁻¹' {t}) = V.aux_sym_124 t := by
    ext x
    constructor
    · rintro ⟨e, he, rfl⟩
      exact ⟨e.2, he⟩
    · rintro ⟨hx, hpx⟩
      exact ⟨⟨x, hx⟩, hpx, rfl⟩
  rw [← Subtype.val_injective.encard_image, himage, ← (hV.2.2.2 t).cast_ncard_eq, aux_sym_8921 t ht]

private theorem aux_le_lem_4827 (hS : mvpolyComplexDerivDef_4) {T : Type} [TopologicalSpace T] {n : ℕ} (V : aux_sym_2191 T n)
    (hV : V.mvpolyEvalDef_9) (ξ : AuxStruct22 n) : (V.aux_sym_124 ξ).ncard ≤ V.aux_sym_377 := by
  by_cases hξ : MvPolynomial.eval ξ V.Δ = 0
  · have hempty : V.aux_sym_124 ξ = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => hV.2.1 x hx.1 ?_
      rw [show V.p x = ξ from hx.2]
      exact hξ
    rw [hempty, ncard_empty]
    exact Nat.zero_le _
  · exact ((hS n T V hV).2.1 ξ hξ).le

private theorem of_complex_lem_529 {T : Type} [TopologicalSpace T] {n : ℕ} {V : aux_sym_2191 T n} {Ω' : Set T}
    (h_step_27742 : Ω' ⊆ V.Ω) {f : T → ℂ} (hf : V.aux_sym_8435 f) : (⟨Ω', V.p, V.Δ⟩ : aux_sym_2191 T n).aux_sym_8435 f :=
  fun O σ h => hf O σ ⟨h.1, h.2.1, fun ξ hξ => ⟨h_step_27742 (h.2.2 ξ hξ).1, (h.2.2 ξ hξ).2⟩⟩

private theorem of_complex_lem_862 {T : Type} [TopologicalSpace T] {n : ℕ} {V : aux_sym_2191 T n} {Ω' : Set T}
    (h_step_27742 : Ω' ⊆ V.Ω) {f : T → ℂ} (hf : V.AuxNs3221 f) : (⟨Ω', V.p, V.Δ⟩ : aux_sym_2191 T n).AuxNs3221 f := by
  obtain ⟨h_step_52819, a, C, hC⟩ := hf
  exact ⟨of_complex_lem_529 h_step_27742 h_step_52819, a, C, fun x hx => hC x (h_step_27742 hx)⟩

private theorem le_of_complex_lem_10 {Y X L : Type} {n N r : ℕ} (C : aux_sym_2191 Y 1) (U : aux_sym_2191 X n) (pj : L → X)
    (γ : Y → AuxStruct22 n) (g : Fin r → L → ℂ) (h_step_48911 : ∀ ξ, (C.aux_sym_124 ξ).Finite) (h_step_40226 : ∀ ξ, (C.aux_sym_124 ξ).ncard ≤ C.aux_sym_377)
    (h_step_21607 : ∀ ξ, ((U.pull pj).aux_sym_124 ξ).Finite)
    (hN : ∀ ξ, {z ∈ (U.pull pj).aux_sym_124 ξ | ∀ i, g i z = 0}.ncard ≤ N)
    (K : aux_sym_2191 {w : {z : Y × U.Ω // γ z.1 = U.Ω.domRestrict U.p z.2} × L // w.1.1.2.1 = pj w.2} 1)
    (h_step_19372 : ∀ w, K.p w = C.p w.1.1.1.1) (h_step_5514 : ∀ w ∈ K.Ω, w.1.1.1.1 ∈ C.Ω ∧ ∀ i, g i w.1.2 = 0) :
    K.aux_sym_377 ≤ N * C.aux_sym_377 := by
  classical
  show ⨆ ξ, (K.aux_sym_124 ξ).ncard ≤ N * C.aux_sym_377
  refine ciSup_le' fun ξ => ?_
  have h_step_44731 : ∀ η, {z ∈ (U.pull pj).aux_sym_124 η | ∀ i, g i z = 0}.Finite := fun η =>
    (h_step_21607 η).subset fun z hz => hz.1
  let S : Finset (Y × L) := (h_step_48911 ξ).toFinset.biUnion fun y => ({y} : Finset Y) ×ˢ (h_step_44731 (γ y)).toFinset
  have hS : S.card ≤ N * C.aux_sym_377 := by
    calc S.card ≤ ∑ y ∈ (h_step_48911 ξ).toFinset, (({y} : Finset Y) ×ˢ (h_step_44731 (γ y)).toFinset).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ (h_step_48911 ξ).toFinset, N := by
          refine Finset.sum_le_sum fun y _ => ?_
          rw [Finset.card_product, Finset.card_singleton, one_mul, ← Set.ncard_eq_toFinset_card _ (h_step_44731 (γ y))]
          exact hN (γ y)
      _ = (h_step_48911 ξ).toFinset.card * N := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ N * C.aux_sym_377 := by
          rw [mul_comm]
          refine Nat.mul_le_mul_left N ?_
          rw [← Set.ncard_eq_toFinset_card _ (h_step_48911 ξ)]
          exact h_step_40226 ξ
  refine le_trans ?_ hS
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun w => (w.1.1.1.1, w.1.2)) ?_ ?_ (Finset.finite_toSet S)
  · intro w hw
    obtain ⟨h_step_45681, hwp⟩ := hw
    obtain ⟨hy, hg⟩ := h_step_5514 w h_step_45681
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨w.1.1.1.1, (Set.Finite.mem_toFinset _).2 ⟨hy, ?_⟩, ?_⟩
    · show C.p w.1.1.1.1 ∈ ({ξ} : Set (AuxStruct22 1))
      rw [← h_step_19372]
      exact hwp
    · rw [Finset.mem_product, Finset.mem_singleton, Set.Finite.mem_toFinset]
      refine ⟨rfl, ⟨?_, ?_⟩, hg⟩
      · show pj w.1.2 ∈ U.Ω
        rw [← w.2]
        exact w.1.1.1.2.2
      · show U.p (pj w.1.2) ∈ ({γ w.1.1.1.1} : Set (AuxStruct22 n))
        rw [← w.2, Set.mem_singleton_iff]
        exact w.1.1.2.symm
  · rintro ⟨⟨⟨⟨y, x⟩, hx⟩, l⟩, hw⟩ - ⟨⟨⟨⟨y', x'⟩, hx'⟩, l'⟩, hw'⟩ - h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hxx : x = x' := Subtype.ext (hw.trans hw'.symm)
    subst hxx
    rfl

private theorem measure_eq_zero_of_mvpoly_complex_lem (hS : mvpolyComplexDerivDef_4) {T : Type} [TopologicalSpace T] {n r : ℕ}
    (V : aux_sym_2191 T n) (hV : V.mvpolyEvalDef_9) (hO : IsPreconnected {ξ | MvPolynomial.eval ξ V.Δ ≠ 0})
    (hs : ∃ s₀, MvPolynomial.eval s₀ V.Δ ≠ 0) (G : Fin r → T → ℂ) (hG : ∀ i, V.aux_sym_8435 (G i))
    (aux_sym_8036 : ∀ w ∈ V.Ω, ∃ i, ∃ x ∈ connectedComponentIn V.Ω w, G i x ≠ 0) :
    volume (V.p '' {x ∈ V.Ω | ∀ i, G i x = 0}) = 0 := by
  obtain ⟨s₀, hs₀⟩ := hs
  choose i y hy h_step_17485 using aux_sym_8036
  have : Countable (V.aux_sym_124 s₀) := (hV.2.2.2 s₀).countable.to_subtype
  have h_step_30039 : ∀ w : V.aux_sym_124 s₀,
      volume (V.p '' {x ∈ connectedComponentIn V.Ω w | G (i w w.2.1) x = 0}) = 0 := by
    rintro ⟨w, hw⟩
    have h_step_18435 : aux_sym_2191.auxDef_10289 (⟨connectedComponentIn V.Ω w, V.p, V.Δ⟩ : aux_sym_2191 T n) :=
      (hS n T V hV).2.2.2.2.2.2.2 w hw.1
    exact ((hS n T _ h_step_18435.1).2.2.2.2.2.2.1 isPreconnected_connectedComponentIn (G (i w hw.1))
      (of_complex_lem_529 (connectedComponentIn_subset _ _) (hG _)) ⟨y w hw.1, hy w hw.1, h_step_17485 w hw.1⟩).2
  have hsub : V.p '' {x ∈ V.Ω | ∀ i, G i x = 0} ⊆
      ⋃ w : V.aux_sym_124 s₀, V.p '' {x ∈ connectedComponentIn V.Ω w | G (i w w.2.1) x = 0} := by
    rintro _ ⟨x, ⟨hx, h_step_48548⟩, rfl⟩
    obtain ⟨w, hw, hxw⟩ := eq_of_mvpoly_eval_lem_4 hS V hV hO hs₀ hx
    refine mem_iUnion.2 ⟨⟨w, hw⟩, x, ⟨?_, h_step_48548 _⟩, rfl⟩
    rw [← hxw]
    exact mem_connectedComponentIn hx
  exact measure_mono_null hsub (measure_iUnion_null h_step_30039)

theorem aux_lem_5433 : auxDef_4413 := by
  intro hL aux_sym_4697 h_step_35866 h_step_53000 h_step_14129 h_step_26870 n N X _ A U I hU h_step_44574 aux_sym_10283
  obtain ⟨Y, _, C, γ, i₀, h_step_31245, h_step_3152, h_step_23577, hγ⟩ := h_step_53000 n I U.Δ aux_sym_10283
  have hC : C.mvpolyEvalDef_9 := h_step_31245.1
  have hbase : IsConnected {s : AuxStruct22 1 | MvPolynomial.eval s C.Δ ≠ 0} := mvpoly_eval_ne_zero_of_complex_lem_11 hC.1
  obtain ⟨s₀, hs₀⟩ := hbase.nonempty
  have hπ₁ : C.AuxNs151 (auxDef_8959 γ (U.Ω.domRestrict U.p)) U.aux_sym_377 :=
    (h_step_14129 1 U.aux_sym_377 Y U.Ω (AuxStruct22 n) C γ (U.Ω.domRestrict U.p) {ξ | MvPolynomial.eval ξ U.Δ ≠ 0} h_step_3152
      (fun y _ => (hγ y).2.1) hU.2.2.1).2 fun t ht => eq_of_mvpoly_eval_lem hL.aux_sym_8886 U hU ht
  have h_step_40151 := hL.cover 1 Y _ C _ _ hC hπ₁
  set C₁ := C.pull (auxDef_8959 γ (U.Ω.domRestrict U.p)) with h_step_31215
  have hC₁ : C₁.mvpolyEvalDef_9 := h_step_40151.1
  let ι₁ : {z : Y × U.Ω // γ z.1 = U.Ω.domRestrict U.p z.2} → X := fun z => z.1.2.1
  have hι₁ : Continuous ι₁ := continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  have h_step_39076 : ∀ z, U.p (ι₁ z) = γ z.1.1 := fun z => z.2.symm
  have h_step_10834 : ∀ l, C₁.AuxNs3221 fun z => U.p (ι₁ z) l := fun l => by
    have := h_step_40151.2.2.2.1 _ (h_step_23577 l)
    convert this using 2 with z
    exact congrFun (h_step_39076 z) l
  have aux_sym_398 : ∀ᶠ j in atTop, ∀ w₁ ∈ C₁.aux_sym_124 s₀,
      ∀ z ∈ ((C₁.comp w₁).pull (auxDef_8959 ι₁ (A.proj j))).Ω,
        N * C.aux_sym_377 < (((C₁.comp w₁).pull (auxDef_8959 ι₁ (A.proj j))).comp z).aux_sym_377 := by
    refine (Filter.eventually_all_finite (hC₁.2.2.2 s₀)).2 fun w₁ hw₁ => ?_
    have hK : (C₁.comp w₁).auxDef_10289 := (hL.aux_sym_8886 1 _ C₁ hC₁).2.2.2.2.2.2.2 w₁ hw₁.1
    refine h_step_26870 n (N * C.aux_sym_377) X _ A U (C₁.comp w₁) ι₁ h_step_44574 hK hι₁ (fun z _ => z.1.2.2)
      (fun l => of_complex_lem_862 (connectedComponentIn_subset _ _) (h_step_10834 l)) ?_
    rintro ⟨ξ, hξ⟩
    have hsurj := aux_subset_lem_196 hK.1.2.2.1 hK.1.2.1 hbase.isPreconnected hK.2.nonempty
    obtain ⟨a, ha, b, hb, hab⟩ := (mvpoly_eval_ne_zero_of_complex_lem_8 hC.1).nontrivial
    obtain ⟨aux_sym_3384, hza, rfl⟩ := hsurj ha
    obtain ⟨aux_sym_10669, hzb, rfl⟩ := hsurj hb
    apply hab
    funext k
    fin_cases k
    have e₁ := (hγ aux_sym_3384.1.1).1
    have e₂ := (hγ aux_sym_10669.1.1).1
    rw [← h_step_39076, hξ aux_sym_3384 hza] at e₁
    rw [← h_step_39076, hξ aux_sym_10669 hzb] at e₂
    exact e₁.symm.trans e₂
  filter_upwards [aux_sym_398] with j hj
  intro r g hg hN
  by_contra hcon
  push Not at hcon
  have h_step_29742 := (aux_sym_4697 X A j).2.1 n U
  have hπ₂ : C₁.AuxNs151 (auxDef_8959 ι₁ (A.proj j)) (A.N j).index :=
    (h_step_14129 1 _ _ (A.AuxNs345 j) X C₁ ι₁ (A.proj j) U.Ω hι₁ (fun z _ => z.1.2.2) h_step_29742.1).2 h_step_29742.2
  have h_step_11247 := hL.cover 1 _ _ C₁ _ _ hC₁ hπ₂
  set C₂ := C₁.pull (auxDef_8959 ι₁ (A.proj j)) with h_step_54653
  have hC₂ : C₂.mvpolyEvalDef_9 := h_step_11247.1
  have h_step_7917 : (U.pull (A.proj j)).mvpolyEvalDef_9 := (hL.cover n X _ U _ _ hU h_step_29742).1
  let G : Fin r → {w : {z : Y × U.Ω // γ z.1 = U.Ω.domRestrict U.p z.2} × A.AuxNs345 j // ι₁ w.1 = A.proj j w.2} → ℂ :=
    fun i w => g i w.1.2
  have h_step_40784 : ∀ i, C₂.AuxNs3221 (G i) := by
    intro i
    have h_step_38998 := (h_step_35866 n (A.AuxNs345 j) (U.pull (A.proj j)) h_step_7917).2 1 _ C₂ (fun w => w.1.2) hC₂
      (continuous_snd.comp continuous_subtype_val).continuousOn
      (fun w _ => by
        show A.proj j w.1.2 ∈ U.Ω
        rw [← w.2]
        exact w.1.1.1.2.2)
      (fun l => by
        have := h_step_11247.2.2.2.1 _ (h_step_10834 l)
        convert this using 2 with w
        show U.p (A.proj j w.1.2) l = U.p (ι₁ w.1.1) l
        rw [w.2])
    exact h_step_38998.2.1 (g i) (hg i)
  by_cases aux_sym_3246 : ∃ w ∈ C₂.Ω, ∀ i, ∀ x ∈ connectedComponentIn C₂.Ω w, G i x = 0
  · obtain ⟨w, hw, hw0⟩ := aux_sym_3246
    obtain ⟨w₁, hw₁, hcomp⟩ :=
      eq_of_mvpoly_eval_lem_4 hL.aux_sym_8886 C₁ hC₁ hbase.isPreconnected hs₀ hw
    have hwK : w ∈ ((C₁.comp w₁).pull (auxDef_8959 ι₁ (A.proj j))).Ω := by
      show auxDef_8959 ι₁ (A.proj j) w ∈ connectedComponentIn C₁.Ω w₁
      rw [← hcomp]
      exact mem_connectedComponentIn hw
    have hlt := hj w₁ hw₁ w hwK
    refine absurd (le_of_complex_lem_10 C U (A.proj j) γ g hC.2.2.2 (aux_le_lem_4827 hL.aux_sym_8886 C hC)
      h_step_7917.2.2.2 hN _ (fun _ => rfl) fun x hx => ?_) (not_le.2 hlt)
    have hx' : x ∈ connectedComponentIn C₂.Ω w :=
      connectedComponentIn_mono _ (preimage_mono (connectedComponentIn_subset _ _)) hx
    exact ⟨connectedComponentIn_subset C₂.Ω w hx', fun i => hw0 i x hx'⟩
  · push Not at aux_sym_3246
    have h_step_30039 := measure_eq_zero_of_mvpoly_complex_lem hL.aux_sym_8886 C₂ hC₂ hbase.isPreconnected ⟨s₀, hs₀⟩ G
      (fun i => (h_step_40784 i).1) aux_sym_3246
    have hsub : {s : AuxStruct22 1 | MvPolynomial.eval s C.Δ ≠ 0} ⊆ C₂.p '' {x ∈ C₂.Ω | ∀ i, G i x = 0} := by
      intro s hs
      obtain ⟨y, hy, rfl⟩ :=
        aux_subset_lem_196 hC.2.2.1 hC.2.1 hbase.isPreconnected h_step_31245.2.nonempty hs
      obtain ⟨z, hz, h_step_18726⟩ := hcon (γ y) (hγ y).2.1 (hγ y).2.2
      have h_step_25586 : A.proj j z ∈ U.Ω := hz.1
      have h_step_2415 : γ y = U.Ω.domRestrict U.p ⟨A.proj j z, h_step_25586⟩ := (hz.2 : U.p (A.proj j z) = γ y).symm
      exact ⟨⟨(⟨(y, ⟨A.proj j z, h_step_25586⟩), h_step_2415⟩, z), rfl⟩, ⟨hy, h_step_18726⟩, rfl⟩
    have hpos : 0 < volume {s : AuxStruct22 1 | MvPolynomial.eval s C.Δ ≠ 0} :=
      (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const).measure_pos volume hbase.nonempty
    exact absurd (measure_mono_null hsub h_step_30039) hpos.ne'

end aux_sym_5167.aux_sym_7962.Core
