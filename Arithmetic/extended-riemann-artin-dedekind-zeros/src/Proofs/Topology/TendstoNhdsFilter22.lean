module
public import Proofs.Matrix.MatrixSubmoduleLinearMap45

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace aux_sym_9833.Field
open aux_sym_4249

attribute [local instance 2000] Pi.Function.module AuxStruct26.mod

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] (ω : Module.Basis D ℤ O) (T : aux_sym_223)
  {κ : Type} [Fintype κ]

def ennrealNnrealDef_3 (f : ℕ) {κ : Type} [Fintype κ] (A B : (auxDef_11831 ω T).Sub κ) : ℝ≥0∞ :=
  T.rel (linearMapDef_59 ω T κ A) (linearMapDef_59 ω T κ B) / f

theorem aux_lem_5747 (f : ℕ) : MatrixEnnrealNnrealStruct (auxDef_11831 ω T) (ennrealNnrealDef_3 ω T f) where
  aux_sym_7315 h := by
    rw [ennrealNnrealDef_3, T.aux_sym_7315 ((aux_iff_lem_360 ω T).mpr h), ENNReal.zero_div]
  fld_2898 A B := by
    rw [ennrealNnrealDef_3, ennrealNnrealDef_3, aux_eq_lem_10735, T.fld_2898]
  rel_add hCB hBA := by
    rw [ennrealNnrealDef_3, ennrealNnrealDef_3, ennrealNnrealDef_3, T.rel_add ((aux_iff_lem_360 ω T).mpr hCB) ((aux_iff_lem_360 ω T).mpr hBA), ENNReal.add_div]
  rel_map t A B := by
    rw [ennrealNnrealDef_3, ennrealNnrealDef_3, aux_eq_lem_928, eq_of_matrix_lem_756, eq_of_matrix_lem_647, matrixDef_296, matrixDef_54, T.rel_map]

def auxDef_13987 (f : ℕ) : AuxStruct318 ℤ := AuxStruct318.aux_decl_157 (auxDef_11831 ω T) (ennrealNnrealDef_3 ω T f) (aux_lem_5747 ω T f)

theorem of_tendsto_nhds_lem_12 [DecidableEq κ] {S : T.Sub (κ × D)} (A : ℕ → T.Sub (κ × D))
    (hA : ∀ n, auxDef_13445 T ω (A n))
    (h : Tendsto (fun n => T.rel S (A n) + T.rel (A n) S) atTop (𝓝 0)) : auxDef_13445 T ω S := by
  intro a
  apply T.strict
  refine le_antisymm (ge_of_tendsto' h fun n => ?_) (zero_le)
  calc T.rel (matrixDef_268 T ω a S) S
      ≤ T.rel (matrixDef_268 T ω a S) (matrixDef_268 T ω a (A n)) + T.rel (matrixDef_268 T ω a (A n)) S :=
        AuxStruct318.aux_le_lem_7259 _ _ _ _
    _ ≤ T.rel S (A n) + (T.rel (matrixDef_268 T ω a (A n)) (A n) + T.rel (A n) S) :=
        add_le_add (AuxStruct318.aux_le_lem_1306 _ _ _ _) (AuxStruct318.aux_le_lem_7259 _ _ _ _)
    _ = T.rel S (A n) + T.rel (A n) S := by
        rw [T.aux_sym_7315 (hA n a), zero_add]

theorem aux_eq_lem_4710 {f : ℕ} (hf : 0 < f) (A B : (auxDef_11831 ω T).Sub κ) :
    T.rel (linearMapDef_59 ω T κ A) (linearMapDef_59 ω T κ B) = f * ennrealNnrealDef_3 ω T f A B :=
  (ENNReal.mul_div_cancel (by exact_mod_cast hf.ne') (ENNReal.natCast_ne_top f)).symm

theorem aux_le_lem_3354 {f : ℕ} (hf : 0 < f) {A B : (auxDef_11831 ω T).Sub κ} (h : ennrealNnrealDef_3 ω T f A B = 0) : A ≤ B := by
  rw [ennrealNnrealDef_3, ENNReal.div_eq_zero_iff] at h
  rcases h with h | h
  · exact (aux_iff_lem_360 ω T).mp (T.strict h)
  · exact absurd h (ENNReal.natCast_ne_top f)

theorem aux_lem_10442 {f : ℕ} (hf : 0 < f) : (auxDef_13987 ω T f).AuxNs416 where
  up {κ} _ A hA hb := by
    classical
    obtain ⟨S, h0, hl⟩ := T.complete.up (fun n => linearMapDef_59 ω T κ (A n))
      (fun m n h => (aux_iff_lem_360 ω T).mpr (hA h)) (by
        rw [iSup_congr fun n => aux_eq_lem_4710 ω T hf (A n) (A 0), ← ENNReal.mul_iSup]
        exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top f) hb)
    obtain ⟨B, rfl⟩ := (aux_iff_lem_759 ω T S).mpr (of_tendsto_nhds_lem_12 ω T _
      (fun n => (aux_iff_lem_759 ω T _).mp ⟨A n, rfl⟩) (by simpa [h0] using hl))
    refine ⟨B, fun n => ?_, ?_⟩
    · change T.rel _ _ / f = 0
      rw [h0 n, ENNReal.zero_div]
    · have := ENNReal.Tendsto.div_const hl (b := (f : ℝ≥0∞)) (Or.inr (by exact_mod_cast hf.ne'))
      rwa [ENNReal.zero_div] at this
  down {κ} _ A hA hb := by
    classical
    obtain ⟨S, h0, hl⟩ := T.complete.down (fun n => linearMapDef_59 ω T κ (A n))
      (fun m n h => (aux_iff_lem_360 ω T).mpr (hA h)) (by
        rw [iSup_congr fun n => aux_eq_lem_4710 ω T hf (A 0) (A n), ← ENNReal.mul_iSup]
        exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top f) hb)
    obtain ⟨B, rfl⟩ := (aux_iff_lem_759 ω T S).mpr (of_tendsto_nhds_lem_12 ω T _
      (fun n => (aux_iff_lem_759 ω T _).mp ⟨A n, rfl⟩) (by simpa [h0] using hl))
    refine ⟨B, fun n => ?_, ?_⟩
    · change T.rel _ _ / f = 0
      rw [h0 n, ENNReal.zero_div]
    · have := ENNReal.Tendsto.div_const hl (b := (f : ℝ≥0∞)) (Or.inr (by exact_mod_cast hf.ne'))
      rwa [ENNReal.zero_div] at this

def auxDef_13234 (f : ℕ) (hf : 0 < f) : AuxStruct328.{0} ℤ where
  toAuxStruct318 := auxDef_13987 ω T f
  strict h := aux_le_lem_3354 ω T hf h
  complete := aux_lem_10442 ω T hf

end aux_sym_9833.Field
