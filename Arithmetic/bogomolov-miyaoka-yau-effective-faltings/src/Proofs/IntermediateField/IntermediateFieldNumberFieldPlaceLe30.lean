module
public import Proofs.Finset.FinsetCardCoeffDefs
public import Proofs.Computability.ComputableLe6
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe29
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace67
public import Proofs.General.ExpCardLe
import all Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe29

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module aux_sym_4157 Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open aux_sym_5167.V.aux_sym_7037
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {G : ℕ → ℕ} {hT : AuxStruct81} {s : AuxNs1294} {d b : ℕ} {Ω : Type} {V : AuxNs1083 hT s d Ω}
  {pivot : Fin (auxDef_6044 s.σ.g 4)} {A : ℕ} {c δ : ℝ} {Λ : Set (aux_sym_6423 s)} {o : Ω}
  {h : AuxNs5542 V pivot A c δ o} {D : AuxNs1784 s Λ (V.X o).F}

theorem AuxNs5542.AuxNs566.exp_le_of_place_lem_7 (hG : aux_sym_8606 G) (hs : s.AuxNs5898 b) (hc : c ≤ b) (hD : h.AuxNs566 D)
    {v : InfinitePlace (V.X o).F} (aux_sym_6589 : h.place_fld_2 v ∈ Λ) :
    ∀ z ∈ D.aux_sym_69 (aux_sym_6423.aux_sym_16 Λ A pivot) ⟨_, aux_sym_6589⟩, v z ≤ Real.exp ((aux_sym_1727^[5] G b : ℕ) * (V.X o).size) := by
  set K := max s.cardDef_140 2
  have hK : 2 ≤ K := le_max_right _ _
  have h_step_23181 : normFinsetCoeffDef s.aux_sym_4591 * 2 ^ (s.σ.auxDef_1669 * s.β.d) *
      (((s.β.r : ℝ) + 2) ^ s.β.r) ^ (s.σ.auxDef_1669 * s.β.d + Fintype.card (auxDef_12251 s.σ.g) * s.auxDef_3911) ≤ K :=
    (le_add_of_nonneg_right (by positivity)).trans (le_max_left _ _)
  have hM : (1 : ℝ) ≤ ((s.β.r : ℝ) + 2) ^ s.β.r := one_le_pow₀ (by linarith [(s.β.r.cast_nonneg : (0 : ℝ) ≤ s.β.r)])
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
  have key : ∀ z ∈ D.aux_sym_69 (aux_sym_6423.aux_sym_16 Λ A pivot) ⟨_, aux_sym_6589⟩, v z ≤ Real.exp ((max c 0 + K + 2) * (V.X o).size) := by
    intro z hz
    rcases hz with ((hz | ⟨a, rfl⟩) | ⟨j, rfl⟩)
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
  have hb : (max c 0 + K + 2 : ℝ) ≤ (G^[42] b : ℕ) := by
    have h0 : max c 0 ≤ (G^[40] b : ℕ) := hG.aux_lem_21738 (i := 0) (max_le hc (Nat.cast_nonneg _)) (by omega)
    have h1 : K ≤ (G^[40] b : ℕ) := max_le (hs.aux_le_lem_7505 (i := 0) hG) (hG.aux_le_lem_83 (hG.aux_le_lem_107 (i := 38) (by norm_num)))
    have h2 : (2 : ℝ) ≤ (G^[41] b : ℕ) := hG.aux_le_lem_83 (hG.aux_le_lem_107 (i := 39) (by norm_num))
    exact hG.aux_le_lem_2056 (hG.aux_le_lem_2056 h0 h1) h2
  have hj : (G^[42] b : ℝ) ≤ (aux_sym_1727^[5] G b : ℕ) :=
    Nat.cast_le.2 (hG.aux_le_lem_8421 (k := 1) (hG.aux_le_lem_498 (n := 42) (by norm_num) le_rfl) (by norm_num))
  exact fun z hz => (key z hz).trans (Real.exp_le_exp.2 (by nlinarith))

end aux_sym_5167.aux_sym_3096
