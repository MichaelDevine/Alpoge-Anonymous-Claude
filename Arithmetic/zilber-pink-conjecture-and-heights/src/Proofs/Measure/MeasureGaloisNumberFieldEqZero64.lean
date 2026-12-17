module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs12
public import Proofs.Galois.GaloisNumberFieldFinrankLt3
public import Proofs.Measure.MeasureGaloisNumberFieldEq146
public import Proofs.Measure.MeasurableMeasureIntegral124
public import Proofs.Measure.MeasureZmodNnrealLe14

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)

theorem AuxNs1686.eq_zero_of_finset_lem_37 {ι : Type} (s : Finset ι) (u : ι → w.W.M.F)
    (h : ∀ i ∈ s, (u i).aux_sym_181 = 0) : (aux_sym_4518 s u).aux_sym_181 = 0 := by
  unfold aux_sym_4518
  have h' : ∀ i ∈ s.toList, (u i).aux_sym_181 = 0 := fun i hi => h i (Finset.mem_toList.mp hi)
  generalize s.toList = l at h'
  induction l with
  | nil => exact aux_sym_6440.aux_sym_8397
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [aux_sym_6440.aux_eq_lem_2289, h' i (by simp), ih fun j hj => h' j (by simp [hj]), add_zero]

theorem AuxNs1686.finset_of_zmod_nnreal_lem_9 {σ : Type} [Fintype σ] [DecidableEq σ] {ι : Type} [DecidableEq ι]
    (P : Nat.Primes) (n : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (ha : ∀ α, AuxNs5949 n (a α))
    (E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) (hE : AuxNs2909 fun ω α => E α ω) (s : Finset ι) (e : ι → σ)
    (he : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j) (ha0 : ∀ α, (∀ i ∈ s, e i ≠ α) → a α = 0) :
    aux_sym_4518 s (fun i => w.aux_sym_345.aux_decl_194 P n (a (e i)) (E (e i))) =
      aux_sym_4518 Finset.univ fun α => w.aux_sym_345.aux_decl_194 P n (a α) (E α) := by
  exact w.aux_sym_345.finset_of_zmod_nnreal_lem_9 P n a ha E hE s e he ha0

theorem aux_lt_lem_391 (sc : AuxStruct286) (hc : w.aux_sym_9065 ≤ sc.T) :
    (Fintype.card w.D : ℝ) *
        (sc.G + sc.G + w.aux_sym_9065 * (sc.G + sc.e / 2) * (2 * (sc.G + sc.e / 2) / (sc.e / 4))) /
        (18 * sc.e ^ 2 / (sc.G + sc.e / 2) * sc.ω.Λ) < 4 / 5 := by
  have hT := sc.aux_sym_5686
  have h_step_41943 := sc.aux_sym_10381
  have he := sc.aux_sym_1729
  have he1 : sc.e ≤ 1 / 100 := sc.aux_sym_2272.trans (by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hΛ := sc.fld_1990
  have hd : (Fintype.card w.D : ℝ) ≤ w.aux_sym_9065 := w.card_le_lem_138
  have aux_sym_6653 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  set G := sc.G
  set e := sc.e
  set Λ := sc.ω.Λ
  set d : ℝ := (Fintype.card w.D : ℝ)
  set c := w.aux_sym_9065
  have hG : 100 ≤ G := hT.trans h_step_41943
  have aux_sym_4071 : c ≤ G := hc.trans h_step_41943
  have h_step_21523 : d ≤ G := hd.trans aux_sym_4071
  have hc0 : 0 ≤ c := aux_sym_6653.trans hd
  have hS : 0 < G + e / 2 := by linarith
  have hS2 : G + e / 2 ≤ 2 * G := by linarith
  have h_step_44214 : G ^ 20 ≤ e ^ 3 * Λ := by
    have h1 : G ^ 20 = e ^ 20 * (G / e) ^ 20 := by field_simp
    have h2 : e ^ 20 ≤ e ^ 3 := pow_le_pow_of_le_one he.le (by linarith) (by norm_num)
    have h_step_24673 : 0 ≤ Λ := le_trans (by positivity) hΛ
    calc G ^ 20 = e ^ 20 * (G / e) ^ 20 := h1
      _ ≤ e ^ 3 * Λ := mul_le_mul h2 hΛ (by positivity) (by positivity)
  have hden : 0 < 18 * e ^ 2 / (G + e / 2) * Λ := by
    have : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
    positivity
  rw [div_lt_iff₀ hden]
  have h_step_21241 : 2 * (G + e / 2) / (e / 4) = 8 * (G + e / 2) / e := by field_simp; ring
  rw [h_step_21241]
  have hX2 : (G + e / 2) ^ 2 ≤ 4 * G ^ 2 := by nlinarith
  have hinner : G + G + c * (G + e / 2) * (8 * (G + e / 2) / e) ≤ 34 * G ^ 3 / e := by
    rw [show c * (G + e / 2) * (8 * (G + e / 2) / e) = 8 * c * (G + e / 2) ^ 2 / e by ring]
    have h1 : 8 * c * (G + e / 2) ^ 2 ≤ 32 * G ^ 3 := by
      have : 8 * c * (G + e / 2) ^ 2 ≤ 8 * G * (4 * G ^ 2) :=
        mul_le_mul (by linarith) hX2 (by positivity) (by positivity)
      nlinarith
    have h2 : (G + G) * e ≤ 2 * G ^ 3 := by nlinarith
    rw [le_div_iff₀ he, add_mul, div_mul_cancel₀ _ he.ne']
    linarith
  have hnum : d * (G + G + c * (G + e / 2) * (8 * (G + e / 2) / e)) * (G + e / 2) ≤ 68 * G ^ 5 / e := by
    have h_step_5343 : 0 ≤ G + G + c * (G + e / 2) * (8 * (G + e / 2) / e) := by positivity
    calc d * (G + G + c * (G + e / 2) * (8 * (G + e / 2) / e)) * (G + e / 2)
        ≤ G * (34 * G ^ 3 / e) * (2 * G) :=
          mul_le_mul (mul_le_mul h_step_21523 hinner h_step_5343 (by linarith)) hS2 hS.le (by positivity)
      _ = 68 * G ^ 5 / e := by ring
  have hrhs : 68 * G ^ 5 / e < 4 / 5 * (18 * e ^ 2 / (G + e / 2) * Λ) * (G + e / 2) := by
    rw [show 4 / 5 * (18 * e ^ 2 / (G + e / 2) * Λ) * (G + e / 2) = 72 / 5 * e ^ 2 * Λ by field_simp; ring]
    rw [div_lt_iff₀ he]
    have h5 : 0 < G ^ 5 := by positivity
    have h_step_18844 : (100 : ℝ) ≤ G ^ 15 := by
      calc (100 : ℝ) ≤ G := hG
        _ ≤ G ^ 15 := le_self_pow₀ (by linarith) (by norm_num)
    have : 68 * G ^ 5 < 72 / 5 * G ^ 20 := by
      have : G ^ 20 = G ^ 5 * G ^ 15 := by ring
      rw [this]; nlinarith
    nlinarith
  calc d * (G + G + c * (G + e / 2) * (8 * (G + e / 2) / e))
      = d * (G + G + c * (G + e / 2) * (8 * (G + e / 2) / e)) * (G + e / 2) / (G + e / 2) := by
        field_simp
    _ < 4 / 5 * (18 * e ^ 2 / (G + e / 2) * Λ) := by
        rw [div_lt_iff₀ hS]; linarith

end aux_sym_9833.Field.AuxNs305
