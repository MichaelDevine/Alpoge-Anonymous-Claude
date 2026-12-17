module

public import Proofs.Measure.MeasureGaloisNumberFieldEq30
public import Proofs.Measure.MeasureGaloisNumberFieldLe134
public import Proofs.Measure.MeasureGaloisNumberField36
public import Proofs.Measure.MeasureDistLogLe13

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs205
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L} {sc : AuxStruct286} {c : ℕ} {B : ℝ}
  (R : AuxNs205 w sc c B)

namespace AuxNs2022

theorem dist_sum_le_lem_4 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {ι : Type} (u v : ι → X) :
    ∀ l : List ι, dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤
      (l.map fun i => dist (u i) (v i)).sum := by
  intro l
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.map_cons, List.foldr_cons, List.foldr_cons, List.map_cons, List.sum_cons]
    exact (aux_sym_4249.aux_sym_10020.dist_lem_19 _ _ _ _).trans (add_le_add le_rfl ih)

theorem dist_le_lem_145 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {ι : Type} (s : Finset ι)
    (u v : ι → X) : dist (aux_sym_4518 s u) (aux_sym_4518 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold aux_sym_4518
  rw [← Finset.sum_map_toList]
  exact dist_sum_le_lem_4 u v _

theorem aux_lem_29076 {Γ : Type} [Fintype Γ] {E : aux_sym_1797 → Γ} (h : AuxNs2909 E) : AuxNs2909 fun o (_ : Unit) => E o := by
  have h' := aux_sym_1069.aux_lem_17925 h (Equiv.funUnique Unit Γ).symm
  convert h' using 1
  funext o u
  rfl

theorem nnreal_finset_eq_lem_4 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] (x : X) :
    (aux_sym_4518 Finset.univ fun _ : Unit => (1 : ℝ≥0) • x) = x := by
  rw [eq_of_finset_lem_228 Finset.univ _ (Finset.mem_univ ()) fun i _ hi => absurd (Subsingleton.elim i ()) hi]
  exact one_smul _ _

theorem aux_le_lem_2251 (hc : 1 ≤ c) {m : ℕ} {a : aux_sym_4209 L} (ha : AuxNs5212 w sc c B m a) :
    w.AuxStruct101 sc.ω ∧ w.aux_sym_9065 ≤ sc.T ∧ 4 * (Fintype.card w.D : ℝ) ≤ sc.τ * sc.lo ∧ 1 ≤ sc.lo := by
  obtain ⟨-, -, g, ⟨⟨⟨-, h_step_37521⟩, -⟩, ⟨⟨-, -, h_step_49283, hlo, -, -, -, -⟩, h_step_49311, aux_sym_10160⟩⟩, -, -⟩ := ha
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_1538 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_2
  have hdc : (Fintype.card w.D : ℝ) ≤ w.aux_sym_9065 := w.card_le_lem_138
  have hc1 : (1 : ℝ) ≤ w.aux_sym_9065 := aux_sym_1538.trans hdc
  have h_step_25428 : w.aux_sym_9065 ≤ w.aux_sym_9065 ^ 10 := le_self_pow₀ hc1 (by norm_num)
  have h_step_14040 : w.aux_sym_9065 ≤ sc.T := h_step_25428.trans aux_sym_10160
  have h4 : 4 * w.aux_sym_9065 ≤ sc.T := by
    rcases le_or_gt w.aux_sym_9065 25 with h | h
    · linarith
    · have h2 : w.aux_sym_9065 ^ 2 ≤ w.aux_sym_9065 ^ 10 := pow_le_pow_right₀ hc1 (by norm_num)
      nlinarith
  have h_step_10953 : 1 ≤ g.β := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans h_step_49283
  have h_step_17974 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_step_10953 (by linarith)
  have h_step_36733 : g.β * sc.T ≤ sc.lo :=
    (le_of_eq (pow_one _).symm).trans ((pow_le_pow_right₀ h_step_17974 hc).trans hlo)
  have h_step_45916 : 0 < g.β := by linarith
  have h_step_17542 : sc.T ≤ sc.τ * sc.lo := by
    calc sc.T = g.β⁻¹ * (g.β * sc.T) := by field_simp
      _ ≤ sc.τ * sc.lo := mul_le_mul h_step_37521 h_step_36733 (by linarith) sc.aux_sym_3445.le
  exact ⟨h_step_49311.2.1, h_step_14040, by linarith, by linarith⟩

end AuxNs2022

theorem dist_le_lem_377 (hc : 1 ≤ c) {m q q' : ℕ} [NeZero q] [NeZero q'] {a : aux_sym_4209 L}
    (ha : AuxNs5212 w sc c B m a) (hq : aux_sym_7570 w sc m q) (hq' : aux_sym_7570 w sc m q') {X : aux_sym_1797 → aux_sym_8728 w.D q}
    {X' : aux_sym_1797 → aux_sym_8728 w.D q'} (hX : AuxNs2909 X) (hX' : AuxNs2909 X')
    (h : aux_sym_297 (fun o => w.algHomDef_175 1 X o ≠ w.algHomDef_175 1 X' o) ≤ sc.τ / 2) :
    dist (R.aux_sym_3555 a q X) (R.aux_sym_3555 a q' X') ≤ 20 * sc.e := by
  classical
  obtain ⟨hIn, h_step_14040, h_step_15226, h_step_11548⟩ := AuxNs2022.aux_le_lem_2251 hc ha
  have hn : (AuxStruct286.depth sc m).n = m := AuxStruct286.aux_eq_lem_8452 ha.1 ha.2.1
  have hTν : (Fintype.card Unit : ℝ) ≤ sc.T := by
    simp only [Fintype.card_unit, Nat.cast_one]
    linarith [sc.aux_sym_5686]
  have t1 := R.fld_2934 m (fun _ : Unit => a) (fun _ => q) (fun _ => X) (fun _ => 1) hTν (fun _ => ha)
    (fun _ => hq) (fun _ => hX) (fun _ => le_rfl)
  have t2 := R.fld_2934 m (fun _ : Unit => a) (fun _ => q') (fun _ => X') (fun _ => 1) hTν (fun _ => ha)
    (fun _ => hq') (fun _ => hX') (fun _ => le_rfl)
  rw [AuxNs2022.nnreal_finset_eq_lem_4] at t1 t2
  have hτ := sc.aux_sym_3445
  have aux_sym_6653 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have aux_sym_1041 : ∀ P ∈ (AuxStruct286.depth sc m).ω.S, ∃ E : Unit × (L ≃ₐ[ℚ] L) → aux_sym_1797 →
      ZMod ((P : ℕ) ^ (AuxStruct286.depth sc m).n),
      w.algHomZmodDef_5 P (AuxStruct286.depth sc m).n ((AuxStruct286.depth sc m).τ / 4) E (fun _ => w.algHomDef_175 1 X) := by
    intro P hP
    have hPs : P ∈ w.aux_sym_5458 := hIn hP
    have h_step_43370 : (P : ℝ) ≤ sc.Y := (sc.aux_sym_7862 P hP).2
    have h_step_33655 : (0 : ℝ) ≤ sc.Y := (Nat.cast_nonneg _).trans h_step_43370
    have aux_sym_2439 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have aux_sym_5406 : (P : ℝ) ^ (AuxStruct286.depth sc m).n ≤ sc.Y ^ m := by
      rw [hn]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) h_step_43370 m
    have h_step_31370 : (0 : ℝ) ≤ sc.Y ^ m := pow_nonneg h_step_33655 m
    have h_step_9267 : sc.Y ^ m * sc.lo ≤ q := hq.1
    have h_step_8840 : (P : ℝ) ^ (AuxStruct286.depth sc m).n ≤ q := by
      have : sc.Y ^ m ≤ sc.Y ^ m * sc.lo := le_mul_of_one_le_right h_step_31370 h_step_11548
      linarith
    have hPQ : (P : ℕ) ^ (AuxStruct286.depth sc m).n ≤ q := by exact_mod_cast h_step_8840
    obtain ⟨E, h_step_50981, h_step_41553⟩ := w.alg_hom_zmod_exists_lem_4 hPs (AuxStruct286.depth sc m).n q hPQ (fun _ => le_rfl)
      (fun _ : Unit => X) (AuxNs2022.aux_lem_29076 hX)
    refine ⟨E, h_step_50981, fun α τ' => (h_step_41553 α τ').trans ?_⟩
    show (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (AuxStruct286.depth sc m).n : ℕ) : ℝ) / q ≤ sc.τ / 4
    push_cast
    rw [div_le_iff₀ aux_sym_2439]
    have e1 : (Fintype.card w.D : ℝ) * (P : ℝ) ^ (AuxStruct286.depth sc m).n ≤ (Fintype.card w.D : ℝ) * sc.Y ^ m :=
      mul_le_mul_of_nonneg_left aux_sym_5406 aux_sym_6653
    have e2 : (Fintype.card w.D : ℝ) * sc.Y ^ m ≤ sc.Y ^ m * (sc.τ * sc.lo) / 4 := by
      nlinarith [mul_le_mul_of_nonneg_left h_step_15226 h_step_31370]
    have aux_sym_7858 : sc.Y ^ m * (sc.τ * sc.lo) / 4 ≤ sc.τ / 4 * q := by
      have := mul_le_mul_of_nonneg_left h_step_9267 (by linarith : (0 : ℝ) ≤ sc.τ / 4)
      nlinarith
    linarith
  have h_step_29830 : ∀ α : Unit, aux_sym_297 (fun o => w.algHomDef_175 1 X o ≠ w.algHomDef_175 1 X' o) ≤ (AuxStruct286.depth sc m).τ / 2 := by
    intro _
    show _ ≤ sc.τ / 2
    linarith
  exact aux_sym_9833.Field.AuxNs305.AuxNs1686.AuxNs6522.aux_le_lem_87 (w := w) (sc := AuxStruct286.depth sc m) t1 t2 hIn h_step_14040 h_step_29830 aux_sym_1041

theorem aux_le_lem_9276 (sc : AuxStruct286) : 20 * sc.e ≤ sc.e * sc.T ^ 2 := by
  have hT := sc.aux_sym_5686
  have he := sc.aux_sym_1729
  have h2 : (20 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h2 he.le]

theorem dist_le_lem_229 {m q q' : ℕ} [NeZero q] [NeZero q'] {a : aux_sym_4209 L} (hc : 1 ≤ c) (ha : AuxNs5212 w sc c B m a)
    (hq : aux_sym_7570 w sc m q) (hq' : aux_sym_7570 w sc m q') {X : aux_sym_1797 → aux_sym_8728 w.D q} {X' : aux_sym_1797 → aux_sym_8728 w.D q'} (hX : AuxNs2909 X)
    (hX' : AuxNs2909 X') (h : aux_sym_297 (fun o => w.algHomDef_175 1 X o ≠ w.algHomDef_175 1 X' o) ≤ sc.τ / 2) :
    dist (R.aux_sym_3555 a q X) (R.aux_sym_3555 a q' X') ≤ sc.e * sc.T ^ 2 :=
  (R.dist_le_lem_377 hc ha hq hq' hX hX' h).trans (aux_le_lem_9276 sc)

theorem dist_finset_le_of_card_lem {ν : Type} [Fintype ν] {m : ℕ} {q q' : ν → ℕ} [∀ i, NeZero (q i)]
    [∀ i, NeZero (q' i)] {a : ν → aux_sym_4209 L} (hc : 1 ≤ c) (hν : (Fintype.card ν : ℝ) ≤ sc.T) (ha : ∀ i, AuxNs5212 w sc c B m (a i))
    (hq : ∀ i, aux_sym_7570 w sc m (q i)) (hq' : ∀ i, aux_sym_7570 w sc m (q' i)) {X : ∀ i, aux_sym_1797 → aux_sym_8728 w.D (q i)}
    {X' : ∀ i, aux_sym_1797 → aux_sym_8728 w.D (q' i)} (hX : ∀ i, AuxNs2909 (X i)) (hX' : ∀ i, AuxNs2909 (X' i))
    (h : ∀ i, aux_sym_297 (fun o => w.algHomDef_175 1 (X i) o ≠ w.algHomDef_175 1 (X' i) o) ≤ sc.τ / 2) :
    dist (aux_sym_4518 Finset.univ fun i => R.aux_sym_3555 (a i) (q i) (X i))
      (aux_sym_4518 Finset.univ fun i => R.aux_sym_3555 (a i) (q' i) (X' i)) ≤ sc.e * sc.T ^ 2 := by
  have he := sc.aux_sym_1729
  have hT := sc.aux_sym_5686
  calc _ ≤ ∑ i, dist (R.aux_sym_3555 (a i) (q i) (X i)) (R.aux_sym_3555 (a i) (q' i) (X' i)) := AuxNs2022.dist_le_lem_145 _ _ _
    _ ≤ ∑ _i : ν, 20 * sc.e :=
        Finset.sum_le_sum fun i _ => R.dist_le_lem_377 hc (ha i) (hq i) (hq' i) (hX i) (hX' i) (h i)
    _ = (Fintype.card ν : ℝ) * (20 * sc.e) := by simp
    _ ≤ sc.T * (20 * sc.e) := mul_le_mul_of_nonneg_right hν (by linarith)
    _ ≤ sc.e * sc.T ^ 2 := by
        nlinarith [mul_nonneg (mul_nonneg he.le (by linarith : (0 : ℝ) ≤ sc.T)) (by linarith : (0 : ℝ) ≤ sc.T - 20)]

end aux_sym_10207.AuxNs205
