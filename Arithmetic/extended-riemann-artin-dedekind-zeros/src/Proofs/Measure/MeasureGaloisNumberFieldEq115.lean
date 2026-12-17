module

public import Proofs.Measure.MeasureGaloisNumberFieldEq30
public import Proofs.Measure.MeasureGaloisNumberField36
public import Proofs.Measure.MeasurableMeasureIntegrableEq49

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs205.MeasureGaloisNs173
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L} {sc : AuxStruct286} {c : ℕ} {B : ℝ}

theorem finset_eq_lem_112 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] (u : Unit → X) :
    aux_sym_4518 Finset.univ u = u () := by
  simp only [aux_sym_4518, Finset.univ_unique, Finset.toList_singleton, List.map_cons, List.map_nil, List.foldr_cons,
    List.foldr_nil, aux_sym_4274]

theorem aux_lem_53 {m : ℕ} {a : aux_sym_4209 L} (ha : AuxNs5212 w sc c B m a) :
    w.aux_sym_9065 ≤ sc.T ∧ w.AuxStruct101 sc.ω ∧ (AuxStruct286.depth sc m).n = m := by
  obtain ⟨h1, h2, g, hR, -, -⟩ := ha
  obtain ⟨-, -, h_step_49311, aux_sym_10160⟩ := hR
  refine ⟨?_, h_step_49311.aux_sym_1790, AuxStruct286.aux_eq_lem_8452 h1 h2⟩
  rcases le_or_gt w.aux_sym_9065 1 with h | h
  · linarith [sc.aux_sym_5686]
  · exact (le_self_pow₀ h.le (by norm_num : (10 : ℕ) ≠ 0)).trans aux_sym_10160

theorem alg_hom_lem_168 (R : AuxNs205 w sc c B) {m q : ℕ} [NeZero q] {a : aux_sym_4209 L} (ha : AuxNs5212 w sc c B m a)
    (hq : aux_sym_7570 w sc m q) {X : aux_sym_1797 → aux_sym_8728 w.D q} (hX : AuxNs2909 X) :
    w.AuxNs6522 (AuxStruct286.depth sc m) (fun p : Unit × (L ≃ₐ[ℚ] L) => a p.2) (fun _ => w.algHomDef_175 1 X) (R.aux_sym_3555 a q X) := by
  have h := R.fld_2934 (ν := Unit) m (fun _ => a) (fun _ => q) (fun _ => X) (fun _ => 1)
    (by simp only [Fintype.card_unit, Nat.cast_one]; linarith [sc.aux_sym_5686]) (fun _ => ha) (fun _ => hq)
    (fun _ => hX) (fun _ => le_rfl)
  rw [finset_eq_lem_112] at h
  simpa only [one_smul] using h

theorem zmod_lem_126 {m q : ℕ} [NeZero q] {a : aux_sym_4209 L} (hc : 1 ≤ c) (ha : AuxNs5212 w sc c B m a) (hq : aux_sym_7570 w sc m q)
    {X : aux_sym_1797 → aux_sym_8728 w.D q} (hX : AuxNs2909 X) (P : Nat.Primes) (hP : P ∈ sc.ω.S) :
    ∃ E : Unit × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ m), w.algHomZmodDef_5 P m (sc.τ / 4) E (fun _ => w.algHomDef_175 1 X) := by
  obtain ⟨h_step_14040, hIn, -⟩ := aux_lem_53 ha
  obtain ⟨-, -, g, ⟨⟨⟨-, h_step_37521⟩, ⟨-, -, h_step_49283, hlo, -⟩⟩, -, -, aux_sym_10160⟩, -, -⟩ := ha
  have hPs : P ∈ w.aux_sym_5458 := hIn hP
  have h_step_43370 : (P : ℝ) ≤ sc.Y := (sc.aux_sym_7862 P hP).2
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have hT := sc.aux_sym_5686
  have hτ := sc.aux_sym_3445
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_10953 : (1 : ℝ) ≤ g.β := (one_le_pow₀ aux_sym_9572).trans h_step_49283
  have h_step_45884 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_step_10953 aux_sym_9572
  have h_step_36733 : g.β * sc.T ≤ sc.lo := (le_self_pow₀ h_step_45884 (by omega)).trans hlo
  have h_step_54627 : 0 < sc.lo := by linarith
  have h_step_33655 : 0 ≤ sc.Y := hP0.trans h_step_43370
  have h_step_1237 : (P : ℝ) ^ m ≤ sc.Y ^ m := pow_le_pow_left₀ hP0 h_step_43370 m
  have h_step_8840 : ((P : ℕ) ^ m : ℕ) ≤ q := by
    have h1 : (P : ℝ) ^ m ≤ q := by
      have : sc.Y ^ m ≤ sc.Y ^ m * sc.lo := by
        have h_step_11548 : 1 ≤ sc.lo := by linarith
        nlinarith [pow_nonneg h_step_33655 m]
      linarith [hq.1]
    exact_mod_cast h1
  have hUX : AuxNs2909 fun o (_ : Unit) => X o := by
    let e : aux_sym_8728 w.D q ≃ (Unit → aux_sym_8728 w.D q) :=
      { toFun := fun x _ => x, invFun := fun f => f (), left_inv := fun _ => rfl,
        right_inv := fun f => funext fun u => by cases u; rfl }
    exact aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_17925 hX e
  obtain ⟨E, h_step_50981, h_step_36968⟩ := w.alg_hom_zmod_exists_lem_4 (ν := Unit) hPs m (q := fun _ => q) q h_step_8840 (fun _ => le_rfl)
    (fun _ => X) hUX
  refine ⟨E, h_step_50981, fun α τ' => (h_step_36968 α τ').trans ?_⟩
  have aux_sym_1538 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_2
  have hdc : (Fintype.card w.D : ℝ) ≤ w.aux_sym_9065 := w.card_le_lem_138
  have h_step_6280 : 4 * (Fintype.card w.D : ℝ) ≤ sc.T := by
    rcases le_or_gt w.aux_sym_9065 25 with h | h
    · linarith
    · have h2 : w.aux_sym_9065 ^ 2 ≤ w.aux_sym_9065 ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
  have aux_sym_2439 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_step_5671 : sc.Y ^ m * sc.lo ≤ q := hq.1
  push_cast
  rw [div_le_iff₀ aux_sym_2439]
  have h_step_248 : 1 ≤ sc.τ * g.β := by
    have := mul_le_mul_of_nonneg_right h_step_37521 (by linarith : (0 : ℝ) ≤ g.β)
    rwa [inv_mul_cancel₀ (by linarith)] at this
  have h_step_2030 : 4 * (Fintype.card w.D : ℝ) ≤ sc.τ * sc.lo := by
    have : sc.T ≤ sc.τ * (g.β * sc.T) := by nlinarith
    nlinarith
  have h_step_48348 : 0 ≤ sc.Y ^ m := pow_nonneg h_step_33655 m
  calc (Fintype.card w.D : ℝ) * (P : ℝ) ^ m ≤ (Fintype.card w.D : ℝ) * sc.Y ^ m :=
        mul_le_mul_of_nonneg_left h_step_1237 (by linarith)
    _ ≤ sc.τ / 4 * (sc.Y ^ m * sc.lo) := by nlinarith
    _ ≤ sc.τ / 4 * q := mul_le_mul_of_nonneg_left h_step_5671 (by linarith)

end aux_sym_10207.AuxNs205.MeasureGaloisNs173
