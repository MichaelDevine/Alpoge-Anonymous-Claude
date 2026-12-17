module
public import Proofs.Measure.MeasureGaloisNumberField101
public import Proofs.Measure.MeasureGaloisNumberFieldLe17
public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.Measure.MeasureNumberFieldDist
public import Proofs.Measure.MeasureGaloisNumberFieldEq
public import Proofs.Measure.MeasureGaloisNumberFieldLe125
public import Proofs.Galois.GaloisNumberFieldDistEq7

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs6758
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_3790 (E : AuxNs3964 L) (K : ℕ) (hE : E.AuxNs149 (K + 2)) : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ K)⁻¹ := by
  have he : E.sc.e ≤ (E.sc.T ^ E.aux_sym_2847)⁻¹ := E.aux_sym_7415.1.1.1
  have hT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.aux_sym_5686
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have hcR : K + 2 ≤ E.aux_sym_2847 := hE.1
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ aux_sym_1266 (by omega)) hE.2.1
  have hsplit : E.sc.T ^ E.aux_sym_2847 = E.sc.T ^ (E.aux_sym_2847 - 2) * E.sc.T ^ 2 := by
    rw [← pow_add]; congr 1; omega
  have h1 : E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.aux_sym_2847)⁻¹ * E.sc.T ^ 2 :=
    mul_le_mul_of_nonneg_right he (by positivity)
  rw [hsplit, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one] at h1
  refine h1.trans ((inv_anti₀ (by positivity) (pow_le_pow_right₀ hT (by omega : K ≤ E.aux_sym_2847 - 2))).trans ?_)
  exact inv_anti₀ (pow_pos (lt_of_lt_of_le one_pos aux_sym_1266) _) (pow_le_pow_left₀ (by linarith) hZT K)

theorem of_option_lem_20 (E : AuxNs3964 L) {ν : Type} [Fintype ν] [DecidableEq ν] {Q : ℕ} [NeZero Q]
    (W : Option ν → aux_sym_1797 → aux_sym_8728 E.w.D Q) (h : E.auxDef_4480 W) : E.auxDef_4480 (fun j : ν => W (some j)) := by
  let f : (Option ν → aux_sym_8728 E.w.D Q) →+ (ν → aux_sym_8728 E.w.D Q) :=
    { toFun := fun x j => x (some j)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun y => ⟨fun i => i.elim 0 y, rfl⟩
  exact aux_sym_4249.aux_sym_1256.AuxNs2909.comp h (f := fun x j => x (some j)) (aux_sym_4249.aux_sym_1256.aux_lem_30302 f hf)

theorem aux_lem_9280 (E : AuxNs3964 L) {ν : Type} [Fintype ν] [DecidableEq ν] {Q : ℕ} [NeZero Q]
    (W : ν → aux_sym_1797 → aux_sym_8728 E.w.D Q) (h : E.auxDef_4480 W) (i : ν) : AuxNs2909 (W i) :=
  aux_sym_4249.aux_sym_1256.AuxNs2909.comp h (f := fun x => x i)
    (aux_sym_4249.aux_sym_1256.aux_lem_30302 (Pi.evalAddMonoidHom (fun _ : ν => aux_sym_8728 E.w.D Q) i) (Function.surjective_eval i))

theorem aux_sym_3679 (hH : AuxNs305.expNnrealDef_4 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ F : E.AuxNs6642,
    (F.M : ℝ) ≤ E.Z ^ κ → ∀ W : Option (Fin F.M) → aux_sym_1797 → aux_sym_8728 E.w.D E.top, E.auxDef_4480 W →
    (∀ j, aux_sym_297 (fun ω => E.aux_sym_81 (2 * F.r) (E.aux_sym_10502 F.X (F.aux_sym_2741 j)) ω ≠ E.aux_sym_81 (2 * F.r) (W (some j)) ω) ≤
      E.sc.τ / 8) →
    ∀ w : Fin F.M → ℝ≥0, w ≤ 1 →
      dist (E.S.aux_sym_27 (F.aux_sym_4159 w))
        (E.S.aux_sym_27 (E.finsetDef_88 (fun i : Option (Fin F.M) => i.elim 0 fun j => w j • F.c) (fun _ => E.top) W)) ≤
        (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c1, h1⟩ := aux_sym_10207.AuxNs3964.dist_nnreal_le_lem_28 hH κ (k + 2)
  obtain ⟨c2, h2⟩ := aux_sym_10207.AuxNs3964.dist_finset_le_lem_15 (L := L) κ (k + 2)
  obtain ⟨aux_sym_10146, h3⟩ := aux_sym_10207.AuxNs3964.aux_le_lem_6974 (L := L)
  obtain ⟨aux_sym_10046, h4⟩ := aux_sym_10207.AuxNs3964.aux_exists_lem_144 hH (k + κ + 2)
  refine ⟨c1 + c2 + aux_sym_10146 + aux_sym_10046 + k + κ + 4, ?_⟩
  intro E hE F hM W hW hres w hw
  haveI : NeZero F.q := F.hq
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have h_step_1054 : E.Z ≠ 0 := by positivity
  have h_step_46835 : 1 ≤ E.aux_sym_2847 := by have := hE.1; omega
  obtain ⟨h_step_34073, h_step_51285, -, -⟩ := h3 E (hE.mono (by omega)) F
  have hct : E.AuxNs2627 F.m F.c E.top := h_step_34073 F.c (by simp) E.top (by simp)
  have h_step_10780 : ∀ j, w j ≤ 1 := fun j => hw j
  have h_step_39789 : ∀ j, E.AuxNs2627 F.m (w j • F.c) E.top := fun j =>
    ⟨hct.1, hct.2.1, hct.2.2.1, aux_sym_10207.AuxNs3964.aux_lem_4613 hct.2.2.2.1 (h_step_10780 j), hct.2.2.2.2⟩
  have h_step_26778 : E.AuxNs2627 F.m 0 E.top := by
    have h0 : (0 : aux_sym_4209 L) = (0 : ℝ≥0) • F.c := (zero_smul _ _).symm
    rw [h0]
    exact ⟨hct.1, hct.2.1, hct.2.2.1, aux_sym_10207.AuxNs3964.aux_lem_4613 hct.2.2.2.1 zero_le_one, hct.2.2.2.2⟩
  have h_step_6903 : ∀ {a : aux_sym_4209 L} {q : ℕ}, E.AuxNs2627 F.m a q → AuxNs5212 E.w E.sc E.aux_sym_2847 E.B F.m a :=
    fun h => ⟨h.1, h.2.1, E.g, E.aux_sym_7415, E.fld_2971, h.2.2.2.1⟩
  set a : Option (Fin F.M) → aux_sym_4209 L := fun i => i.elim 0 fun j => w j • F.c with ha
  have h_step_19612 : ∀ i, E.AuxNs2627 F.m (a i) E.top := by
    intro i
    cases i with
    | none => exact h_step_26778
    | some j => exact h_step_39789 j
  have h_step_34015 : ∀ i, AuxNs2909 (W i) := aux_lem_9280 E W hW
  have hsplit : E.finsetDef_88 a (fun _ => E.top) W =
      E.finsetDef_88 (fun j => w j • F.c) (fun _ => E.top) (fun j => W (some j)) := by
    have hb := aux_sym_10207.AuxNs205.finset_eq_of_option_lem (w := E.w) (X := W) hW (fun i => E.ℛ.aux_sym_3555 (a i) E.top (W i))
      (fun i => E.ℛ.aux_sym_3123 (W i) (h_step_6903 (h_step_19612 i)) (h_step_19612 i).2.2.2.2 (h_step_34015 i))
      (fun i => E.ℛ.fix (W i) (h_step_6903 (h_step_19612 i)) (h_step_19612 i).2.2.2.2 (h_step_34015 i))
    have hz : E.ℛ.aux_sym_3555 (a none) E.top (W none) = 0 := E.ℛ.zero E.top (W none)
    show aux_sym_4518 Finset.univ (fun i => E.ℛ.aux_sym_3555 (a i) E.top (W i)) = _
    rw [hb, hz, aux_sym_10020.aux_sym_3680]
    rfl
  have hR := h2 E (hE.mono (by omega)) F.m (fun j => w j • F.c) (fun _ => E.top) (fun j => W (some j))
    (by simpa using hM) (fun j => h_step_39789 j) (of_option_lem_20 E W hW)
  have hG := h1 E (hE.mono (by omega)) F hM w hw
  set δ : ℝ := (E.Z ^ (k + κ + 2))⁻¹ with hδ
  have h_step_14050 : E.sc.e * E.sc.T ^ 2 ≤ δ := aux_le_lem_3790 E (k + κ + 2) (hE.mono (by omega))
  have h_step_31698 := (h4 E (hE.mono (by omega)) F).1
  have h_step_12338 : ∀ j, dist (w j • E.S.aux_sym_27 (F.aux_sym_3549 j)) (E.aux_sym_74 (w j • F.c) E.top (W (some j))) ≤ δ + δ := by
    intro j
    have aux_sym_1538 : dist (E.aux_sym_74 F.c F.q (E.aux_sym_10502 F.X (F.aux_sym_2741 j))) (E.aux_sym_74 F.c E.top (W (some j))) ≤ δ :=
      h_step_31698 F.q E.top (E.aux_sym_10502 F.X (F.aux_sym_2741 j)) (W (some j)) (h_step_51285 F.q (by simp)) (h_step_51285 E.top (by simp))
        ((aux_sym_10207.AuxNs3964.aux_lem_6457 F).2.2.1 j) (h_step_34015 (some j)) (hres j)
    have aux_sym_5488 : dist (E.S.aux_sym_27 (E.ℛ.aux_sym_3555 (w j • F.c) E.top (W (some j))))
        (E.S.aux_sym_27 (w j • E.ℛ.aux_sym_3555 F.c E.top (W (some j)))) ≤ E.sc.e * E.sc.T ^ 2 :=
      (aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95.dist_le_lem_64 E.S _ _).trans
        (aux_sym_10207.AuxNs205.dist_le_lem_2 E.ℛ (h_step_10780 j) h_step_46835 (h_step_6903 hct) (h_step_6903 (h_step_39789 j)) hct.2.2.2.2 (h_step_34015 (some j)))
    have hwr : ((w j : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast h_step_10780 j
    calc dist (w j • E.S.aux_sym_27 (F.aux_sym_3549 j)) (E.aux_sym_74 (w j • F.c) E.top (W (some j)))
        ≤ dist (w j • E.S.aux_sym_27 (F.aux_sym_3549 j)) (E.S.aux_sym_27 (w j • E.ℛ.aux_sym_3555 F.c E.top (W (some j)))) +
          dist (E.S.aux_sym_27 (w j • E.ℛ.aux_sym_3555 F.c E.top (W (some j)))) (E.aux_sym_74 (w j • F.c) E.top (W (some j))) :=
          dist_triangle _ _ _
      _ ≤ δ + δ := by
        refine add_le_add ?_ ?_
        · rw [aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95.aux_sym_925, aux_sym_10020.aux_sym_9889]
          exact (mul_le_of_le_one_left dist_nonneg hwr).trans aux_sym_1538
        · rw [dist_comm]
          exact aux_sym_5488.trans h_step_14050
  have hmid : dist (aux_sym_4518 Finset.univ fun j => w j • E.S.aux_sym_27 (F.aux_sym_3549 j))
      (aux_sym_4518 Finset.univ fun j => E.aux_sym_74 (w j • F.c) E.top (W (some j))) ≤ 2 * (E.Z ^ (k + 2))⁻¹ := by
    refine (aux_sym_10207.AuxNs3964.AuxNs17.dist_sum_le_of_finset_lem_10 _ _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => h_step_12338 j).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have aux_sym_5513 : E.Z ^ (k + κ + 2) = E.Z ^ (k + 2) * E.Z ^ κ := by ring
    calc (F.M : ℝ) * (δ + δ) ≤ E.Z ^ κ * (δ + δ) := mul_le_mul_of_nonneg_right hM (by positivity)
      _ = 2 * (E.Z ^ (k + 2))⁻¹ := by rw [hδ, aux_sym_5513]; field_simp; ring
  have hfin : 4 * (E.Z ^ (k + 2))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have hZ2 : (4 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    have aux_sym_2720 : (E.Z ^ (k + 2))⁻¹ = (E.Z ^ k)⁻¹ * (E.Z ^ 2)⁻¹ := by rw [pow_add, mul_inv]
    have h_step_48767 : 4 * (E.Z ^ 2)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact hZ2
    have aux_sym_6142 : 0 ≤ (E.Z ^ k)⁻¹ := by positivity
    calc 4 * (E.Z ^ (k + 2))⁻¹ = (E.Z ^ k)⁻¹ * (4 * (E.Z ^ 2)⁻¹) := by rw [aux_sym_2720]; ring
      _ ≤ (E.Z ^ k)⁻¹ * 1 := mul_le_mul_of_nonneg_left h_step_48767 aux_sym_6142
      _ = (E.Z ^ k)⁻¹ := mul_one _
  rw [hsplit]
  calc dist (E.S.aux_sym_27 (F.aux_sym_4159 w)) (E.S.aux_sym_27 (E.finsetDef_88 (fun j => w j • F.c) (fun _ => E.top) fun j => W (some j)))
      ≤ dist (E.S.aux_sym_27 (F.aux_sym_4159 w)) (aux_sym_4518 Finset.univ fun j => w j • E.S.aux_sym_27 (F.aux_sym_3549 j)) +
        dist (aux_sym_4518 Finset.univ fun j => w j • E.S.aux_sym_27 (F.aux_sym_3549 j))
          (aux_sym_4518 Finset.univ fun j => E.aux_sym_74 (w j • F.c) E.top (W (some j))) +
        dist (aux_sym_4518 Finset.univ fun j => E.aux_sym_74 (w j • F.c) E.top (W (some j)))
          (E.S.aux_sym_27 (E.finsetDef_88 (fun j => w j • F.c) (fun _ => E.top) fun j => W (some j))) :=
        dist_triangle4 _ _ _ _
    _ ≤ (E.Z ^ (k + 2))⁻¹ + 2 * (E.Z ^ (k + 2))⁻¹ + (E.Z ^ (k + 2))⁻¹ := by
        refine add_le_add (add_le_add hG hmid) ?_
        rw [dist_comm]; exact hR
    _ = 4 * (E.Z ^ (k + 2))⁻¹ := by ring
    _ ≤ (E.Z ^ k)⁻¹ := hfin

end aux_sym_10207.AuxNs3964.AuxNs6758

end
