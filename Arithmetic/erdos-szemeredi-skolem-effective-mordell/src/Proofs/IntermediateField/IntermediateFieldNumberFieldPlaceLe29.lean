module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyEq14

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module aux_sym_4157 Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {hT : AuxStruct81} {s : AuxNs1294} {d : ℕ} {Ω : Type} {V : AuxNs1083 hT s d Ω} {pivot : Fin (auxDef_6044 s.σ.g 4)} {A : ℕ} {c δ : ℝ}
  {Λ : Set (aux_sym_6423 s)}

private theorem le_of_number_field_place_lem_11 {F : Type} [Field F] [NumberField F] (v : InfinitePlace F) {q : ℕ}
    (hq : 0 < q) : v ((q : F)⁻¹) ≤ 1 := by
  have aux_sym_6589 : v (q : F) = q := by
    rw [← v.norm_embedding_eq, map_natCast, Complex.norm_natCast]
  rw [map_inv₀, aux_sym_6589]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast hq)

theorem AuxNs5542.AuxNs566.aux_lem_29128 {o : Ω} {h : AuxNs5542 V pivot A c δ o} {D : AuxNs1784 s Λ (V.X o).F}
    (hD : h.AuxNs566 D) {l : HeightOneSpectrum (𝓞 (V.X o).F)} (hl : h.fld_2796 l ∈ Λ) :
    (∀ z ∈ D.aux_sym_69 (aux_sym_6423.aux_sym_16 Λ A pivot) ⟨_, hl⟩, FinitePlace.mk l z ≤ 1) ∧
      D.aux_sym_199 (aux_sym_6423.aux_sym_16 Λ A pivot) ⟨_, hl⟩ = (h.U : (V.X o).F)⁻¹ := by
  have hfin := h.fld_1287 l
  have he : (h.fld_2796 l).aux_sym_203 = 0 := by simp [aux_sym_6423.aux_sym_203, hfin.finite]
  refine ⟨fun z hz => ?_, ?_⟩
  · rcases hz with ((hz | ⟨a, rfl⟩) | ⟨j, rfl⟩)
    · rcases Set.mem_insert_iff.1 hz with rfl | hz
      · show FinitePlace.mk l (D.base.aux_sym_4614 ^ (h.fld_2796 l).aux_sym_203) ≤ 1
        rw [he, pow_zero, map_one]
      · obtain ⟨η, hη, hz⟩ := Set.mem_iUnion₂.1 hz
        exact (hD.table _ η).aux_lem_507 (fun c => hfin.mem η hη c) z hz
    · rw [hD.θ]
      show FinitePlace.mk l (if (h.fld_2796 l).infinite then _ else 1) ≤ 1
      rw [hfin.finite]
      exact (map_one _).le
    · obtain ⟨N, hN, h_step_19525⟩ := hfin.inverse
      rw [hD.M ⟨_, hl⟩ N hN j, aux_sym_6478]
      show l.valuation _ (h.U * (h.q : (V.X o).F) ^ (8 * (h.fld_2796 l).aux_sym_203) * _ * N pivot j) ≤ 1
      rw [he, mul_zero, pow_zero, mul_one]
      exact h_step_19525 j
  · show D.base.aux_sym_7085 * D.base.aux_sym_4614 ^ (h.fld_2796 l).aux_sym_203 = _
    rw [he, pow_zero, mul_one, hD.aux_sym_7085]

theorem AuxNs5542.place_exp_le_lem (s : AuxNs1294) (c : ℝ) : ∃ c' : ℝ, 0 < c' ∧
    ∀ {hT : AuxStruct81} {d : ℕ} {Ω : Type} {V : AuxNs1083 hT s d Ω} {pivot : Fin (auxDef_6044 s.σ.g 4)} {A : ℕ}
      {δ : ℝ} {Λ : Set (aux_sym_6423 s)} {o : Ω} {h : AuxNs5542 V pivot A c δ o} {D : AuxNs1784 s Λ (V.X o).F},
      h.AuxNs566 D → ∀ {v : InfinitePlace (V.X o).F} (aux_sym_6589 : h.place_fld_2 v ∈ Λ),
        (∀ z ∈ D.aux_sym_69 (aux_sym_6423.aux_sym_16 Λ A pivot) ⟨_, aux_sym_6589⟩, v z ≤ Real.exp (c' * (V.X o).size)) ∧
          D.aux_sym_199 (aux_sym_6423.aux_sym_16 Λ A pivot) ⟨_, aux_sym_6589⟩ = ((((h.U * h.q : ℕ) : ℚ)⁻¹ : ℚ) : (V.X o).F) := by
  obtain ⟨K, hK, h_step_23181⟩ : ∃ K : ℝ, 2 ≤ K ∧ normFinsetCoeffDef s.aux_sym_4591 * 2 ^ (s.σ.auxDef_1669 * s.β.d) *
      (((s.β.r : ℝ) + 2) ^ s.β.r) ^ (s.σ.auxDef_1669 * s.β.d + Fintype.card (auxDef_12251 s.σ.g) * s.auxDef_3911) ≤ K :=
    ⟨_, le_max_left _ _, le_max_right _ _⟩
  have hM : (1 : ℝ) ≤ ((s.β.r : ℝ) + 2) ^ s.β.r := one_le_pow₀ (by linarith [(s.β.r.cast_nonneg : (0 : ℝ) ≤ s.β.r)])
  refine ⟨max c 0 + K + 2, by linarith [le_max_right c 0], ?_⟩
  intro hT d Ω V pivot A δ Λ o h D hD v aux_sym_6589
  have hinf := h.fld_1580 v
  have he : (h.place_fld_2 v).aux_sym_203 = 1 := by simp [aux_sym_6423.aux_sym_203, hinf.infinite]
  have aux_sym_2965 := (V.X o).aux_le_lem_10575
  have h_step_38017 : K ≤ Real.exp ((max c 0 + K + 2) * (V.X o).size) := by
    have h1 : max c 0 + K + 2 ≤ (max c 0 + K + 2) * (V.X o).size :=
      le_mul_of_one_le_right (by linarith [le_max_right c 0]) aux_sym_2965
    have h2 := Real.add_one_le_exp ((max c 0 + K + 2) * (V.X o).size)
    linarith [le_max_right c 0]
  have h_step_51150 : Real.exp (c * (V.X o).size) ≤ Real.exp ((max c 0 + K + 2) * (V.X o).size) := by
    gcongr
    linarith [le_max_left c 0, le_max_right c 0]
  have hf : ∀ i, V.f o i ∈ (V.X o).aux_sym_4787 i.1.1 := fun i =>
    (V.reduced o i.1).span_eq ▸ Submodule.subset_span ⟨i.2, rfl⟩
  refine ⟨fun z hz => ?_, ?_⟩
  · rcases hz with ((hz | ⟨a, rfl⟩) | ⟨j, rfl⟩)
    · rcases Set.mem_insert_iff.1 hz with rfl | hz
      · show v (D.base.aux_sym_4614 ^ (h.place_fld_2 v).aux_sym_203) ≤ _
        rw [he, pow_one, hD.aux_sym_4614]
        linarith [le_of_number_field_place_lem_11 v h.q_pos]
      · obtain ⟨η, hη, hz⟩ := Set.mem_iUnion₂.1 hz
        have hz' := (hD.table ⟨_, aux_sym_6589⟩ η).card_le_of_place_lem (B := s.aux_sym_4591)
          (D := (8 * s.σ.auxDef_1669 + 2) * s.aux_decl_836)
          (fun c => ((V.C o).aux_lem_7610 hf η c).smul _) ((V.C o).aux_le_lem_10172 η)
          s.aux_le_lem_1918.2.2 le_rfl hM (fun c => hinf.norm_le η hη c) z hz
        linarith
    · rw [hD.θ]
      show v (if (h.place_fld_2 v).infinite then _ else 1) ≤ _
      simp only [hinf.infinite, ↓reduceIte]
      linarith [h.aux_sym_5092 v a]
    · obtain ⟨N, hN, h_step_19525⟩ := hinf.inverse
      rw [hD.M ⟨_, aux_sym_6589⟩ N hN j]
      show v (h.U * (h.q : (V.X o).F) ^ (8 * (h.place_fld_2 v).aux_sym_203) * _ * N pivot j) ≤ _
      rw [he, mul_one]
      exact (h_step_19525 j).trans h_step_51150
  · show D.base.aux_sym_7085 * D.base.aux_sym_4614 ^ (h.place_fld_2 v).aux_sym_203 = _
    rw [he, pow_one, hD.aux_sym_7085, hD.aux_sym_4614]
    push_cast
    rw [mul_inv]

end aux_sym_5167.aux_sym_3096
