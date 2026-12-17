import Proofs.Measure.MeasureNumberFieldPlace6
import Proofs.NumberField.NumberFieldPlaceKaehlerLe
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace34

noncomputable section
namespace aux_sym_5167.AuxNs2369.AuxNs5212
open AuxNs409 AuxNs2369.aux_sym_126 NumberField Module Height

theorem aux_sym_6468 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (v : AbsoluteValue F ℝ) (m M N : ℕ)
    (τ s : K) (hW : ∀ W : ValuationSubring K, (∀ a, algebraMap F K a ∈ W ↔ v a ≤ 1) →
      ∃ z : K × K, finrankDef_53 F τ M z ∧ (N : K) * (s * (z.1 / z.2) ^ m) ∈ W) :
    IsLogarithmic2 (((N : K) * s) • aux_decl_196 F m (KaehlerDifferential.D F K τ)) v := by
  intro W aux_sym_6589
  obtain ⟨⟨u, d⟩, ⟨hD, hd, -⟩, hf⟩ := hW W aux_sym_6589
  simp only at hD hd
  refine ⟨(N : K) * (s * (u / d) ^ m), hf, u, ?_⟩
  by_cases hu : u = 0
  · subst hu
    have h0 : KaehlerDifferential.D F K τ = 0 := by
      rw [map_zero, eq_comm, smul_eq_zero] at hD
      exact hD.resolve_left hd
    rcases m with _ | m
    · simp [h0]
    · simp [h0, AuxNs157.aux_eq_zero_lem_1132]
  · rw [hD, smul_smul, AuxNs157.aux_eq_lem_3543, smul_smul, mul_assoc (N : K), mul_assoc s,
      ← mul_pow, show u / d * (u⁻¹ * d) = 1 by field_simp, one_pow, mul_one]

theorem place_finrank_ne_of_number_field_lem {E : Type} [Field E] [NumberField E] (N : ℕ) (hN : 0 < N) (α : FinitePlace E → E)
    (hα : ∀ v, α v ≠ 0) (hfin : (Set.range α).Finite) : {v : FinitePlace E | v ((N : E) * α v) ≠ 1}.Finite ∧
      ∑ᶠ v : FinitePlace E, Real.log (v ((N : E) * α v)) =
        -(finrank ℚ E * Real.log N) + ∑ᶠ v : FinitePlace E, Real.log (v (α v)) := by
  have aux_sym_6804 : (N : E) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hS : (⋃ a ∈ Set.range α, Function.mulSupport (fun v : FinitePlace E => v a)).Finite :=
    hfin.biUnion fun a ⟨w, hw⟩ => hw ▸ FinitePlace.hasFiniteMulSupport (hα w)
  have h_step_44574 : (Function.mulSupport (fun v : FinitePlace E => v (N : E))).Finite :=
    FinitePlace.hasFiniteMulSupport aux_sym_6804
  have hsub : ∀ v : FinitePlace E, v (α v) ≠ 1 →
      v ∈ ⋃ a ∈ Set.range α, Function.mulSupport (fun v : FinitePlace E => v a) :=
    fun v aux_sym_6589 => Set.mem_biUnion ⟨v, rfl⟩ aux_sym_6589
  constructor
  · refine (h_step_44574.union hS).subset fun v aux_sym_6589 => ?_
    by_contra H
    rw [Set.mem_union, not_or] at H
    apply aux_sym_6589
    have h1 : v (N : E) = 1 := by simpa [Function.mem_mulSupport] using H.1
    have h2 : v (α v) = 1 := by
      by_contra H2
      exact H.2 (hsub v H2)
    simp only [map_mul, h1, h2, mul_one]
  · rw [← place_finrank_eq_of_number_field_lem_3 N hN, ← finsum_add_distrib]
    · congr 1
      ext v
      rw [map_mul, Real.log_mul ((map_ne_zero v).mpr aux_sym_6804) ((map_ne_zero v).mpr (hα v))]
    · exact h_step_44574.subset fun v aux_sym_6589 h1 => aux_sym_6589 (by beta_reduce at h1 ⊢; rw [h1, Real.log_one])
    · exact hS.subset fun v aux_sym_6589 => hsub v fun h1 => aux_sym_6589 (by beta_reduce; rw [h1, Real.log_one])

theorem aux_lem_28028 : AuxStruct341 → auxDef_5298 := by
  intro G m k M N hm
  have gauge := G.fld_2547
  refine ⟨(k + 2) * Real.log ((N : ℕ) : ℝ), ?_⟩
  intro E _ _ C x T n n' a b h ha hb h_step_29410 hcan
  obtain ⟨τ, l, Y, Z, hτ, hl, hY, h_step_28320, aux_sym_5944, hZc, h_step_34073⟩ := h_step_29410
  choose y h_step_17675 h_step_52459 h_step_16564 using fun v : InfinitePlace E =>
    h_step_34073 (fun N' => {e : E | ‖v.embedding e‖ ≤ ((N' : ℕ) : ℝ)}) ((gauge E).2.1 v.embedding)
  choose y' h_step_19521 h_step_15156 h_step_27690 using fun v : FinitePlace E =>
    h_step_34073 (fun N' => {e : E | v (((N' : ℕ) : E) * e) ≤ 1}) ((gauge E).2.2 v)
  have hfin : (Set.range fun v : FinitePlace E => (y' v).2).Finite :=
    (hY.image Prod.snd).subset (Set.range_subset_iff.2 fun v => ⟨y' v, h_step_19521 v, rfl⟩)
  have aux_sym_6804 : ((N : ℕ) : E) ≠ 0 := Nat.cast_ne_zero.mpr N.pos.ne'
  obtain ⟨f1, f2⟩ := place_finrank_ne_of_number_field_lem N N.pos (fun v => (y' v).2) (fun v => (h_step_28320 _ (h_step_19521 v)).2.2) hfin
  have aux_sym_9897 := hcan τ (fun v => (y v).1) (fun v => (y v).2) (fun v => algebraMap E _ ((N : ℕ) : E) * (y' v).1)
    (fun v => ((N : ℕ) : E) * (y' v).2) hτ
    (fun v => ⟨h_step_28320 _ (h_step_17675 v), fun σ hσ => ⟨Z, aux_sym_5944, hZc, fun χ =>
      h_step_16564 v (fun N' => {e | ‖χ.1 e‖ ≤ ((N' : ℕ) : ℝ)}) ((gauge C.field).2.1 χ.1) fun M' e he => by
        have aux_sym_7719 : ‖v.embedding e‖ ≤ ((M' : ℕ) : ℝ) := he
        show ‖χ.1 (algebraMap E C.field e)‖ ≤ ((M' : ℕ) : ℝ)
        rw [← RingHom.comp_apply, χ.2, ← InfinitePlace.apply, hσ, ← InfinitePlace.norm_embedding_eq]
        exact aux_sym_7719⟩⟩)
    (fun v => ⟨alg_hom_lem_49 G.fld_667 (h_step_28320 _ (h_step_19521 v)) aux_sym_6804, by
      rw [map_natCast]
      exact aux_sym_6468 v.1 m M N τ (y' v).1 fun W hW => by
        obtain ⟨z, hz, hfz⟩ := h_step_27690 v (fun M' => {e | ((M' : ℕ) : C.field) * e ∈ W})
          ((gauge C.field).1 W) fun M' e he => by
            have := (hW (((M' : ℕ) : E) * e)).2 he
            show ((M' : ℕ) : C.field) * algebraMap E C.field e ∈ W
            simpa only [map_mul, map_natCast] using this
        exact ⟨z, hZc z hz, hfz⟩⟩) f1
  have hcmp := G.fld_2267 E n n' m k N a b l (fun v => (y v).2) (fun v => (y' v).2) hm N.pos ha hb hl hfin
    (fun v => ⟨(h_step_28320 _ (h_step_17675 v)).2.2, by
      obtain ⟨j, hj⟩ := h_step_52459 v
      exact ⟨j, fun i => by
        obtain ⟨g, hg, e⟩ := hj i
        exact ⟨g, by rw [← InfinitePlace.norm_embedding_eq]; exact hg, e⟩⟩⟩)
    fun v => ⟨(h_step_28320 _ (h_step_19521 v)).2.2, h_step_15156 v⟩
  rw [f2] at aux_sym_9897
  have s1 := mul_le_mul_of_nonneg_left aux_sym_9897 (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  linarith

end aux_sym_5167.AuxNs2369.AuxNs5212
