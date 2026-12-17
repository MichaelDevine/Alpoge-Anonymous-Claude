import Proofs.IntermediateField.IntermediateFieldMvpolyIdeal15

noncomputable section

open MvPolynomial aux_sym_5167.V.aux_sym_956

namespace aux_sym_5167.AuxNs5459.AuxNs376

namespace AuxNs1648

theorem aux_lem_31376 {m M : ℕ} {ι : Fin m → Fin M} (hι : Function.Injective ι)
    {S' : Set (AuxStruct22 m)} {S : Set (AuxStruct22 M)} (hS : ∀ y ∈ S', aux_sym_10485 ι y ∈ S) {L : ℝ}
    {p q : AuxStruct22 m} (h : AuxNs423 S' L p q) :
    AuxNs423 S L (aux_sym_10485 ι p) (aux_sym_10485 ι q) := by
  induction h with
  | refl p c hc =>
    rw [aux_eq_lem_2557 hι]
    exact AuxNs423.refl _ c hc
  | step L p X a c hX h_step_20085 ha hc _ ih =>
    rw [aux_eq_lem_2557 hι]
    refine AuxNs423.step L (aux_sym_10485 ι p) (fun z => aux_sym_10485 ι (X z)) a c ?_
      (fun z hz => hS _ (h_step_20085 z hz)) ha hc ih
    refine differentiableOn_pi.2 fun i => ?_
    by_cases hi : i ∈ Set.range ι
    · obtain ⟨j, rfl⟩ := hi
      simp only [aux_eq_lem_1098 hι]
      exact differentiableOn_pi.1 hX j
    · simp only [aux_eq_zero_lem_1635 _ hi]
      exact differentiableOn_const 0

theorem aux_lem_20857 {m M : ℕ} {ι : Fin m → Fin M} (hι : Function.Injective ι)
    {S' Δ' : Set (AuxStruct22 m)} {S Δ : Set (AuxStruct22 M)} (hS : ∀ y ∈ S', aux_sym_10485 ι y ∈ S)
    (hΔ : ∀ y ∈ S', aux_sym_10485 ι y ∈ Δ → y ∈ Δ') (h : HyperbolicModuloInternal S Δ) :
    HyperbolicModuloInternal S' Δ' := by
  intro p hp q hq hch
  rcases h _ (hS p hp) _ (hS q hq)
      (fun ε hε => (hch ε hε).imp fun L hL => ⟨hL.1, aux_lem_31376 hι hS hL.2⟩) with
    ⟨c, hc⟩ | ⟨h_step_3224, h_step_48705⟩
  · exact Or.inl ⟨c, aux_injective_lem_251 hι (hc.trans (aux_eq_lem_2557 hι c p).symm)⟩
  · exact Or.inr ⟨hΔ p hp h_step_3224, hΔ q hq h_step_48705⟩

variable {k K L : Type} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem aux_lem_9825 {Y : AuxNs400 k K} {y : Fin (Y.M + 1) → L} (hy : AuxNs5216.auxDef_6025 Y y)
    {a : L} (ha : a ≠ 0) : AuxNs5216.auxDef_6025 Y (a • y) := by
  refine ⟨smul_ne_zero ha hy.1, fun G e hG h_step_48548 => ?_⟩
  rw [IntermediateFieldMvpolyNs64.aeval_eq_of_mvpoly_lem_114 hG, hy.2 G e hG h_step_48548, mul_zero]

theorem of_mvpoly_lem_95 {m s d : ℕ} {g : Fin s → MvPolynomial (Fin (m + 1)) k}
    (hg : ∀ l, (g l).IsHomogeneous d) {y : Fin (m + 1) → L} {O : ValuationSubring L}
    (h : OffBoundary2 g d y O)
    {a : L} (ha : a ≠ 0) : OffBoundary2 g d (a • y) O := by
  intro b hb aux_sym_8683
  have hb' : y b ≠ 0 := fun h0 => hb (by simp [h0])
  obtain ⟨l, hl⟩ := h b hb' fun i => by
    have := aux_sym_8683 i
    simpa only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ ha] using this
  refine ⟨l, ?_⟩
  rwa [IntermediateFieldMvpolyNs64.aeval_eq_of_mvpoly_lem_114 (hg l), Pi.smul_apply, smul_eq_mul, mul_pow,
    mul_div_mul_left _ _ (pow_ne_zero d ha)]

theorem alg_hom_of_mvpoly_lem_5 {F : Type} [Field F] [Algebra k F] (V : ProjVarietyInternal F) {m s d : ℕ}
    {ι : Fin (m + 1) → Fin (V.M + 1)} (hι : Function.Injective ι)
    (hS : ∀ i, X i ∉ V.ideal ↔ i ∈ Set.range ι)
    (g : Fin s → MvPolynomial (Fin (V.M + 1)) k) {x : Fin (V.M + 1) → F} (hx : V.aux_decl_954 x)
    {O : ValuationSubring F} (h : OffBoundary2 g d x O) :
    OffBoundary2 (fun l => mvpolyAevalDef_3 ι (map (algebraMap k F) (g l))) d (x ∘ ι) O := by
  intro b hb aux_sym_8683
  obtain ⟨l, hl⟩ := h (ι b) hb fun i => by
    by_cases hi : i ∈ Set.range ι
    · obtain ⟨j, rfl⟩ := hi
      exact aux_sym_8683 j
    · rw [aux_eq_zero_lem_335 V hS hx hi, zero_div]
      exact zero_mem O
  refine ⟨l, ?_⟩
  rwa [aeval_eq_of_mvpoly_lem_195 hι, aux_eq_lem_3239 V hS hι hx, aeval_map_algebraMap]

end AuxNs1648

open AuxNs1648 in
theorem aux_lem_30827 : auxDef_11255 := by
  intro h_step_47016 hC h_step_11737 k _ _ _ N s d G H g hk hGH hg h_step_35776 F _ _ _ T
  rcases N with _ | M
  · refine Set.Finite.subset Set.finite_empty fun x _ => ?_
    exact x.rep_nonzero (Subsingleton.elim _ _)
  by_contra hinf
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨V, hM, n, Q, hn, aux_sym_6778, hQP, hQ⟩ := hC F M _ hinf
  subst hM
  have key : ∀ (P : MvPolynomial (Fin (V.M + 1)) F) (e : ℕ), P.IsHomogeneous e →
      ((∀ x ∈ Q, aeval x.rep P = 0) ↔ P ∈ V.ideal) := by
    intro P e hP
    have h := (hQ P e hP).1
    rwa [MvpolyAlgHomNs.eq_of_mvpoly_lem_112] at h
  have h_step_37018 : ∀ x ∈ Q, V.aux_decl_954 x.rep := fun x hx =>
    of_mvpoly_aeval_lem_2 V x.rep_nonzero fun P e hP h_step_9001 => (key P e hP).2 h_step_9001 x hx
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
  have h_step_8321 : ∀ f ∈ G, map (algebraMap k F) f ∈ V.ideal := by
    intro f hf
    obtain ⟨e, he⟩ := hGH f (Or.inl hf)
    refine (key _ e (he.map _)).1 fun x hx => ?_
    rw [aeval_map_algebraMap]
    exact (hQP hx).1 f hf
  obtain ⟨x₀, hx₀⟩ := (hQ 0 0 (isHomogeneous_zero _ _ _)).2.2.nonempty
  obtain ⟨h, hH, h_step_42956⟩ := (hQP hx₀).2.1
  obtain ⟨e, he⟩ := hGH h (Or.inr hH)
  have h_step_12512 : map (algebraMap k F) h ∉ V.ideal := fun hm => h_step_42956 (by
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
  let Y := aux_decl_200 V hS
  let g' : Fin s → MvPolynomial (Fin (m + 1)) F := fun l =>
    mvpolyAevalDef_3 ι (map (algebraMap k F) (g l))
  let G' : MvPolynomial (Fin (m + 1)) F := mvpolyAevalDef_3 ι (map (algebraMap k F) h)
  have hg' : ∀ l, (g' l).IsHomogeneous d := fun l => of_mvpoly_lem_278 hι ((hg l).map _)
  have h_step_8612 : G'.IsHomogeneous e := of_mvpoly_lem_278 hι (he.map _)
  have h_step_32055 : ∃ l, aeval Y.x (g' l) ≠ 0 :=
    ⟨l₀, fun h0 =>
      hl₀ ((aeval_iff_of_mvpoly_lem_16 V hS hι ((hg l₀).map _)).1 h0)⟩
  have h_step_20820 : aeval Y.x G' ≠ 0 := fun h0 =>
    h_step_12512 ((aeval_iff_of_mvpoly_lem_16 V hS hι (he.map _)).1 h0)
  have aux_sym_3024 : HyperbolicModuloInternal
      {y : AuxStruct22 (Y.M + 1) | AuxNs5216.auxDef_6025 Y y ∧ ∃ l, aeval y (g' l) ≠ 0}
      {y | aeval y G' = 0} := by
    refine aux_lem_20857 hι ?_ ?_ h_step_35776
    · rintro y ⟨hy, l, hl⟩
      have hP := aux_lem_17116 V hS hι hy
      refine ⟨hP.1, fun f hf => ?_, l, ?_⟩
      · have := hP.2 _ (h_step_8321 f hf)
        rwa [aeval_map_algebraMap] at this
      · rwa [aeval_eq_of_mvpoly_lem_195 hι, aeval_map_algebraMap] at hl
    · rintro y - hΔ
      change aeval y G' = 0
      rw [aeval_eq_of_mvpoly_lem_195 hι, aeval_map_algebraMap]
      exact hΔ h hH
  have h_step_13020 := h_step_11737 F V.auxDef_212 Y n s d e g' G' hn aux_sym_6778 hg' h_step_32055 h_step_8612 h_step_20820 aux_sym_3024
  have hF : (⊤ : IntermediateField ℚ F).FG :=
    IntermediateFieldMvpolyNs4.intermediate_field_lem_17 k F hk
  obtain ⟨G'', e'', h_step_49732, h_step_25403, hfin⟩ := h_step_47016 F V.auxDef_212 Y n s d g' hn hF hg' h_step_32055 h_step_13020
  have h_step_30417 := hfin F T (IntermediateField.fg_top F F)
  classical
  let π : Projectivization F (Fin (V.M + 1) → F) → Projectivization F (Fin (m + 1) → F) :=
    fun x => if hx : x.rep ∘ ι = 0 then
      Projectivization.mk F (fun _ => 1) fun h1 => one_ne_zero (congrFun h1 0)
    else Projectivization.mk F (x.rep ∘ ι) hx
  have h_step_4286 : {x ∈ Q | aeval (x.rep ∘ ι) G'' ≠ 0}.Finite := by
    refine Set.Finite.of_injOn (f := π) ?_ ?_ h_step_30417
    · rintro x ⟨hx, hx0⟩
      have hxp := aux_lem_5009 V hS hι (h_step_37018 x hx)
      obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F (x.rep ∘ ι) hxp.1
      have hπ : π x = Projectivization.mk F (x.rep ∘ ι) hxp.1 := by simp [π, hxp.1]
      rw [hπ]
      change _ ∧ _ ∧ _
      rw [← ha, Units.smul_def]
      refine ⟨aux_lem_9825 hxp a.ne_zero, ?_, fun O hO => ?_⟩
      · rw [IntermediateFieldMvpolyNs64.aeval_eq_of_mvpoly_lem_114 h_step_49732]
        exact mul_ne_zero (pow_ne_zero _ a.ne_zero) hx0
      · exact of_mvpoly_lem_95 hg'
          (alg_hom_of_mvpoly_lem_5 V hι hS g (h_step_37018 x hx) ((hQP hx).2.2 O hO)) a.ne_zero
    · rintro x ⟨hx, -⟩ x' ⟨hx', -⟩ hxx
      have hp := aux_lem_5009 V hS hι (h_step_37018 x hx)
      have hp' := aux_lem_5009 V hS hι (h_step_37018 x' hx')
      have hπ : π x = Projectivization.mk F (x.rep ∘ ι) hp.1 := by simp [π, hp.1]
      have hπ' : π x' = Projectivization.mk F (x'.rep ∘ ι) hp'.1 := by simp [π, hp'.1]
      rw [hπ, hπ'] at hxx
      obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff F _ _ hp.1 hp'.1).1 hxx
      rw [← Projectivization.mk_rep x, ← Projectivization.mk_rep x']
      refine (Projectivization.mk_eq_mk_iff F _ _ x.rep_nonzero x'.rep_nonzero).2 ⟨a, ?_⟩
      calc a • x'.rep = a • aux_sym_10485 ι (x'.rep ∘ ι) := by
            rw [aux_eq_lem_3239 V hS hι (h_step_37018 x' hx')]
        _ = aux_sym_10485 ι (a • (x'.rep ∘ ι)) := by
            rw [Units.smul_def, Units.smul_def, aux_eq_lem_2557 hι]
        _ = aux_sym_10485 ι (x.rep ∘ ι) := by rw [ha]
        _ = x.rep := aux_eq_lem_3239 V hS hι (h_step_37018 x hx)
  have h_step_22588 : {x ∈ Q | aeval x.rep (rename ι G'') = 0}.Infinite := by
    intro hfz
    refine (hQ 0 0 (isHomogeneous_zero _ _ _)).2.2 ((hfz.union h_step_4286).subset fun x hx => ?_)
    by_cases h0 : aeval (x.rep ∘ ι) G'' = 0
    · exact Or.inl ⟨hx, by rwa [aeval_rename]⟩
    · exact Or.inr ⟨hx, h0⟩
  have aux_sym_3246 := (hQ (rename ι G'') e'' h_step_49732.rename_isHomogeneous).2.1 h_step_22588
  have h_step_55918 := (key _ e'' h_step_49732.rename_isHomogeneous).1 aux_sym_3246
  exact h_step_25403 ((aeval_iff_of_mvpoly_lem_25 V hS hι h_step_49732).2 h_step_55918)

end aux_sym_5167.AuxNs5459.AuxNs376
