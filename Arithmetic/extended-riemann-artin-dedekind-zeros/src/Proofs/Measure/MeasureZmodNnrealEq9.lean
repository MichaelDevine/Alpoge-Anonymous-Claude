module
public import Proofs.Measure.MeasureExpLogDefs
public import Proofs.Measure.MeasureZmodFilter40
import Proofs.Measure.MeasureMatrixDetEq8
import Proofs.Measure.MeasurableMeasureNumberField4
import Proofs.Measure.MeasureMatrixSubgroupMem2
import Proofs.Measure.MeasureZmodPrime96

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1915

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs200

private theorem eq_of_zmod_lem_163 (p : ℕ) [NeZero p] (u : OnePoint (ZMod p)) : ∃ s : AuxNs269, s.aux_sym_205 p = u := by
  induction u using OnePoint.rec with
  | infty => exact ⟨none, rfl⟩
  | coe x => exact ⟨some ((x.val : ℕ) : ℤ), by simp [AuxNs269.aux_sym_205]⟩

private theorem aux_ne_lem_196 {p : ℕ} (hp : 7 ≤ p) {x y : ℤ} (h0 : y - x ≠ 0) (h7 : |y - x| < 7) :
    AuxNs269.aux_sym_205 p (some x) ≠ AuxNs269.aux_sym_205 p (some y) := by
  intro h
  have h' : ((x : ZMod p) : OnePoint (ZMod p)) = ((y : ZMod p) : OnePoint (ZMod p)) := h
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub x y p).1 (OnePoint.coe_injective h')
  have hle := Int.le_of_dvd (abs_pos.2 h0) ((dvd_abs _ _).2 hd)
  have : (7 : ℤ) ≤ p := by exact_mod_cast hp
  linarith

private theorem aux_injective_lem_98 {p : ℕ} (hp : 7 ≤ p) :
    Function.Injective fun v : Fin 3 => AuxNs269.aux_sym_205 p (some (auxDef_8627 v)) := by
  intro a b hab
  have aux_sym_4595 : ∀ a b : Fin 3, |auxDef_8627 b - auxDef_8627 a| < 7 := by decide
  have hinj : ∀ a b : Fin 3, auxDef_8627 b - auxDef_8627 a = 0 → a = b := by decide
  by_contra aux_sym_8036
  exact aux_ne_lem_196 hp (fun h => aux_sym_8036 (hinj a b h)) (aux_sym_4595 a b) hab

open Classical in
theorem zmod_finset_eq_lem_8 (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) :
    (Finset.univ.image fun i : Fin 3 => AuxNs269.aux_sym_205 (P : ℕ) (some (auxDef_8627 i))).card = 3 ∧
      aux_sym_86.zmodDef_273 (P : ℕ) (0, 1) = AuxNs269.aux_sym_205 (P : ℕ) (some 0) ∧
      ∃ ℓ : OnePoint (ZMod (P : ℕ)) → AuxNs269, (∀ v, (ℓ v).aux_sym_205 (P : ℕ) = v) ∧
        ∀ i, ℓ (AuxNs269.aux_sym_205 (P : ℕ) (some (auxDef_8627 i))) = some (auxDef_8627 i) := by
  have : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  have : Fact (1 < (P : ℕ)) := ⟨by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (aux_injective_lem_98 h7)]
    simp
  · simp [aux_sym_86.zmodDef_273, AuxNs269.aux_sym_205]
  · refine ⟨fun u => if hu : ∃ v : Fin 3, AuxNs269.aux_sym_205 (P : ℕ) (some (auxDef_8627 v)) = u then some (auxDef_8627 hu.choose)
      else (eq_of_zmod_lem_163 (P : ℕ) u).choose, fun u => ?_, fun i => ?_⟩
    · dsimp only
      split_ifs with hu
      · exact hu.choose_spec
      · exact (eq_of_zmod_lem_163 (P : ℕ) u).choose_spec
    · have hex : ∃ v : Fin 3, AuxNs269.aux_sym_205 (P : ℕ) (some (auxDef_8627 v)) = AuxNs269.aux_sym_205 (P : ℕ) (some (auxDef_8627 i)) := ⟨i, rfl⟩
      dsimp only
      rw [dif_pos hex, aux_injective_lem_98 h7 hex.choose_spec]

open Classical in
theorem finset_of_zmod_nnreal_lem_4 {w : aux_sym_9833.AuxNs1686} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {m n : ℕ} (P : Nat.Primes)
    (h7 : 7 ≤ (P : ℕ)) (t c ρ₀ : ℝ≥0) (g : Φ × Fin (m + 1) → ℕ → ℝ → ℝ≥0) (hg : ∀ α, aux_sym_9833.AuxNs5949 n (g α))
    {E : aux_sym_1797 → Φ × Fin (m + 1) → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 E) (ℓ : OnePoint (ZMod (P : ℕ)) → AuxNs269)
    (hℓ : ∀ i, ℓ (AuxNs269.aux_sym_205 (P : ℕ) (some (auxDef_8627 i))) = some (auxDef_8627 i)) (x : OnePoint (ZMod (P : ℕ))) :
    aux_sym_312 (P : ℕ) (Finset.univ.image fun i : Fin 3 => AuxNs269.aux_sym_205 (P : ℕ) (some (auxDef_8627 i)))
             (aux_sym_86.zmodNnrealDef_27 (w := w) P n auxDef_8627 (fun i => some (auxDef_8627 i)) t (fun _ => c) (fun _ => ρ₀) (fun _ => g) E) x =
      aux_sym_312 (P : ℕ) (Finset.univ.image fun i : Fin 3 => AuxNs269.aux_sym_205 (P : ℕ) (some (auxDef_8627 i)))
        (fun v => aux_sym_4518 Finset.univ fun φ =>
          zmodDef_159 (w.sys P h7) n ((t * c) • aux_sym_86.nnrealDef_5 ρ₀ g φ) (fun o l => E o (φ, l)) (ℓ v)) x := by
  have aux_sym_10077 : ∀ φ, auxDef_3059 n (aux_sym_86.nnrealDef_5 ρ₀ g φ) := fun φ l => AuxNs214.AuxNs6437.of_nnreal_lem_302 (hg (φ, l)) _
  refine aux_sym_2444.aux_eq_lem_16612 _ (fun u hu => ?_) _
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hu
  have hex : ∃ v' : Fin 3, AuxNs269.aux_sym_205 (P : ℕ) (some (auxDef_8627 v')) = AuxNs269.aux_sym_205 (P : ℕ) (some (auxDef_8627 v)) := ⟨v, rfl⟩
  have h_step_8070 : hex.choose = v := aux_injective_lem_98 h7 hex.choose_spec
  simp only [aux_sym_86.zmodNnrealDef_27]
  rw [dif_pos hex, hℓ v, h_step_8070]
  unfold aux_sym_86.aux_sym_8110
  rw [dif_pos h7, aux_sym_9833.aux_sym_670]
  congr 1
  funext φ
  exact (eq_of_nnreal_lem_439 (w.sys P h7) (aux_sym_10077 φ) (t * c) (MeasureMatrixNs7.of_zmod_lem_27 P n hE φ) _).symm

end aux_sym_10207.AuxNs200.AuxNs1915
