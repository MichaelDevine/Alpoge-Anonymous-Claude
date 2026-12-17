module
public import Proofs.Measure.MeasureGaloisNumberField143
public import Proofs.Measure.MeasureGaloisNumberFieldLe125
public import Proofs.Ideal.IdealRingHomDistEq
public import Proofs.Topology.FilterContinuousDistMem2
public import Proofs.Topology.FilterContinuousDistEqZero2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs3013

theorem sum_le_of_finset_lem_114 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {σ : Type} (t : Finset σ)
    (f : σ → X) (z : X) : ∑ q ∈ t, aux_sym_6129 (f q) z ≤ aux_sym_6129 (aux_sym_4518 t f) z := by
  have key : ∀ l : List σ, (l.map fun q => aux_sym_6129 (f q) z).sum ≤ aux_sym_6129 ((l.map f).foldr (· ⊞₂ ·) 0) z := by
    intro l
    induction l with
    | nil => simp
    | cons q l ih =>
      simp only [List.map_cons, List.sum_cons, List.foldr_cons]
      have h := aux_lem_27896 z (f q) ((l.map f).foldr (· ⊞₂ ·) 0)
      rw [aux_sym_876 z (f q), aux_sym_876 z, aux_sym_876 z] at h
      linarith
  have e : ∑ q ∈ t, aux_sym_6129 (f q) z = (t.toList.map fun q => aux_sym_6129 (f q) z).sum := by
    exact (Finset.sum_map_toList t _).symm
  rw [e]
  exact key t.toList

theorem aux_lem_22944 (E : AuxNs3964 L) {ν : Type} [Fintype ν] [DecidableEq ν] {q : ν → ℕ}
    [∀ i, NeZero (q i)] (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)) (h : E.auxDef_4480 X) (i : ν) : AuxNs2909 (X i) :=
  aux_sym_4249.aux_sym_1256.AuxNs2909.comp h (f := fun x : (∀ j, aux_sym_8728 E.w.D (q j)) => x i)
    (aux_sym_4249.aux_sym_1256.aux_lem_30302 (Pi.evalAddMonoidHom (fun j => aux_sym_8728 E.w.D (q j)) i) (Function.surjective_eval i))

theorem aux_le_lem_8112 (E : AuxNs3964 L) (k κ : ℕ) (hE : E.AuxNs149 (k + 2 * κ + 2)) :
    E.sc.e * E.sc.T ^ 2 * E.Z ^ (k + 2 * κ) ≤ 1 := by
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.aux_sym_5686
  have he : E.sc.e ≤ (E.sc.T ^ E.aux_sym_2847)⁻¹ := E.aux_sym_7415.1.1.1
  have he0 := E.sc.aux_sym_1729
  have hZT : E.Z ≤ E.sc.T := by
    have h1 : E.Z ≤ E.Z ^ (k + 2 * κ + 2) := le_self_pow₀ (by linarith) (by omega)
    exact le_trans h1 hE.2.1
  have h1 : E.Z ^ (k + 2 * κ) ≤ E.sc.T ^ (k + 2 * κ) := pow_le_pow_left₀ (by linarith) hZT _
  have h2 : E.sc.T ^ (k + 2 * κ + 2) ≤ E.sc.T ^ E.aux_sym_2847 := pow_le_pow_right₀ (by linarith) hE.1
  have h3 : E.sc.e * E.sc.T ^ E.aux_sym_2847 ≤ 1 := by
    rw [← le_div_iff₀ (by positivity), one_div]; exact he
  calc E.sc.e * E.sc.T ^ 2 * E.Z ^ (k + 2 * κ) ≤ E.sc.e * E.sc.T ^ 2 * E.sc.T ^ (k + 2 * κ) := by gcongr
    _ = E.sc.e * E.sc.T ^ (k + 2 * κ + 2) := by ring
    _ ≤ E.sc.e * E.sc.T ^ E.aux_sym_2847 := by gcongr
    _ ≤ 1 := h3

theorem card_le_lem_29 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (m : ℕ) (a : ι → aux_sym_4209 L)
      (b : ι' → aux_sym_4209 L) (q : ι → ℕ) (q' : ι' → ℕ) [∀ i, NeZero (q i)] [∀ j, NeZero (q' j)]
      (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)) (Y : ∀ j, aux_sym_1797 → aux_sym_8728 E.w.D (q' j)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (Fintype.card ι' : ℝ) ≤ E.Z ^ κ → (∀ i, E.AuxNs2627 m (a i) (q i)) →
      (∀ j, E.AuxNs2627 m (b j) (q' j)) → E.auxDef_4480 X → E.auxDef_4480 Y →
      -(E.Z ^ k)⁻¹ ≤ aux_sym_6129 (E.finsetDef_88 a q X) (E.finsetDef_88 b q' Y) := by
  intro κ k
  refine ⟨k + 2 * κ + 2, ?_⟩
  intro E hE ι ι' _ _ _ _ m a b q q' _ _ X Y hι hι' hFa h_step_9688 hX hY
  have hc1 : 1 ≤ E.aux_sym_2847 := le_trans (by omega) hE.1
  have hg : ∀ i j, -(E.sc.e * E.sc.T ^ 2) ≤ aux_sym_6129 (E.ℛ.aux_sym_3555 (a i) (q i) (X i)) (E.ℛ.aux_sym_3555 (b j) (q' j) (Y j)) := by
    intro i j
    have aux_sym_7163 : AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m (a i) :=
      ⟨(hFa i).1, (hFa i).2.1, E.g, E.aux_sym_7415, E.fld_2971, (hFa i).2.2.2.1⟩
    have aux_sym_8993 : AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m (b j) :=
      ⟨(h_step_9688 j).1, (h_step_9688 j).2.1, E.g, E.aux_sym_7415, E.fld_2971, (h_step_9688 j).2.2.2.1⟩
    exact aux_sym_10207.AuxNs205.aux_le_lem_4226 E.ℛ hc1 aux_sym_7163 aux_sym_8993 (hFa i).2.2.2.2 (h_step_9688 j).2.2.2.2
      (aux_lem_22944 E X hX i) (aux_lem_22944 E Y hY j)
  have aux_sym_10077 : ∀ i, -((Fintype.card ι' : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤
      aux_sym_6129 (E.ℛ.aux_sym_3555 (a i) (q i) (X i)) (E.finsetDef_88 b q' Y) := by
    intro i
    have h := sum_le_of_finset_lem_114 Finset.univ (fun j => E.ℛ.aux_sym_3555 (b j) (q' j) (Y j)) (E.ℛ.aux_sym_3555 (a i) (q i) (X i))
    have hs : ∑ _j : ι', -(E.sc.e * E.sc.T ^ 2) ≤
        ∑ j : ι', aux_sym_6129 (E.ℛ.aux_sym_3555 (b j) (q' j) (Y j)) (E.ℛ.aux_sym_3555 (a i) (q i) (X i)) :=
      Finset.sum_le_sum fun j _ => by rw [aux_sym_876]; exact hg i j
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
    rw [aux_sym_876]
    show _ ≤ aux_sym_6129 (aux_sym_4518 Finset.univ fun j => E.ℛ.aux_sym_3555 (b j) (q' j) (Y j)) _
    linarith
  have aux_sym_3246 : -((Fintype.card ι : ℝ) * ((Fintype.card ι' : ℝ) * (E.sc.e * E.sc.T ^ 2))) ≤
      aux_sym_6129 (E.finsetDef_88 a q X) (E.finsetDef_88 b q' Y) := by
    have h := sum_le_of_finset_lem_114 Finset.univ (fun i => E.ℛ.aux_sym_3555 (a i) (q i) (X i)) (E.finsetDef_88 b q' Y)
    have hs : ∑ _i : ι, -((Fintype.card ι' : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤
        ∑ i : ι, aux_sym_6129 (E.ℛ.aux_sym_3555 (a i) (q i) (X i)) (E.finsetDef_88 b q' Y) :=
      Finset.sum_le_sum fun i _ => aux_sym_10077 i
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
    show _ ≤ aux_sym_6129 (aux_sym_4518 Finset.univ fun i => E.ℛ.aux_sym_3555 (a i) (q i) (X i)) _
    linarith
  have h_step_41736 := aux_le_lem_8112 E k κ hE
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have hε0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := by have := E.sc.aux_sym_1729; positivity
  have h_step_45489 : 0 < E.Z ^ k := by positivity
  have hcc : (Fintype.card ι : ℝ) * (Fintype.card ι' : ℝ) ≤ E.Z ^ κ * E.Z ^ κ :=
    mul_le_mul hι hι' (by positivity) (by positivity)
  have h_step_2030 : (Fintype.card ι : ℝ) * ((Fintype.card ι' : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤ (E.Z ^ k)⁻¹ := by
    have h1 : (Fintype.card ι : ℝ) * ((Fintype.card ι' : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤
        E.Z ^ κ * E.Z ^ κ * (E.sc.e * E.sc.T ^ 2) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcc hε0
    have h2 : E.Z ^ κ * E.Z ^ κ * (E.sc.e * E.sc.T ^ 2) =
        (E.sc.e * E.sc.T ^ 2 * E.Z ^ (k + 2 * κ)) / E.Z ^ k := by
      field_simp; ring
    rw [h2] at h1
    calc _ ≤ _ := h1
      _ ≤ 1 / E.Z ^ k := div_le_div_of_nonneg_right h_step_41736 h_step_45489.le
      _ = (E.Z ^ k)⁻¹ := one_div _
  linarith

theorem card_le_lem_73 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (m : ℕ) (a : ι → aux_sym_4209 L)
      (b : ι' → aux_sym_4209 L) (q : ι → ℕ) (q' : ι' → ℕ) [∀ i, NeZero (q i)] [∀ j, NeZero (q' j)]
      (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)) (Y : ∀ j, aux_sym_1797 → aux_sym_8728 E.w.D (q' j)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (Fintype.card ι' : ℝ) ≤ E.Z ^ κ → (∀ i, E.AuxNs2627 m (a i) (q i)) →
      (∀ j, E.AuxNs2627 m (b j) (q' j)) → E.auxDef_4480 X → E.auxDef_4480 Y →
      -(E.Z ^ k)⁻¹ ≤ aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 a q X)) (E.S.aux_sym_27 (E.finsetDef_88 b q' Y)) := by
  intro κ k
  obtain ⟨c, h⟩ := card_le_lem_29 (L := L) κ k
  refine ⟨c, fun E hE ι ι' _ _ _ _ m a b q q' _ _ X Y hι hι' hFa h_step_9688 hX hY => ?_⟩
  have h1 := h E hE m a b q q' X Y hι hι' hFa h_step_9688 hX hY
  have h2 := aux_sym_9833.Field.aux_sym_5890.aux_le_lem_2150 E.S.res (E.finsetDef_88 a q X) (E.finsetDef_88 b q' Y)
  exact le_trans h1 h2

theorem aux_le_lem_6797 {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : |a - b| ≤ δ) :
    |a ^ 2 - b ^ 2| ≤ δ * (2 * a + δ) := by
  have hδ : 0 ≤ δ := le_trans (abs_nonneg _) h
  have h1 : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
  rw [h1, abs_mul, abs_of_nonneg (add_nonneg ha hb)]
  have hb' : b ≤ a + δ := by linarith [(abs_le.mp h).1]
  calc |a - b| * (a + b) ≤ δ * (a + b) := mul_le_mul_of_nonneg_right h (add_nonneg ha hb)
    _ ≤ δ * (2 * a + δ) := mul_le_mul_of_nonneg_left (by linarith) hδ

theorem le_of_dist_lem_7 {X : Type*} [MetricSpace X] [aux_sym_10020 X] {x y y' : X} {δ : ℝ} (h : dist y y' ≤ δ) :
    aux_sym_6129 x y - δ * (aux_sym_2804 x + 2 * aux_sym_2804 y + δ) ≤ aux_sym_6129 x y' := by
  have hn : |aux_sym_2804 y - aux_sym_2804 y'| ≤ δ := by
    unfold aux_sym_2804; exact le_trans (abs_dist_sub_le y y' 0) h
  have hd : |dist x y - dist x y'| ≤ δ := by
    rw [dist_comm x y, dist_comm x y']; exact le_trans (abs_dist_sub_le y y' x) h
  have hx : 0 ≤ aux_sym_2804 x := dist_nonneg
  have hy : 0 ≤ aux_sym_2804 y := dist_nonneg
  have h1 := aux_le_lem_6797 hy (dist_nonneg : (0 : ℝ) ≤ dist y' 0) hn
  have h2 := aux_le_lem_6797 (dist_nonneg : (0 : ℝ) ≤ dist x y) dist_nonneg hd
  have hxy : dist x y ≤ aux_sym_2804 x + aux_sym_2804 y := by
    unfold aux_sym_2804; calc dist x y ≤ dist x 0 + dist 0 y := dist_triangle _ _ _
      _ = dist x 0 + dist y 0 := by rw [dist_comm 0 y]
  have hδ : 0 ≤ δ := le_trans dist_nonneg h
  have h2' : |dist x y ^ 2 - dist x y' ^ 2| ≤ δ * (2 * (aux_sym_2804 x + aux_sym_2804 y) + δ) :=
    le_trans h2 (mul_le_mul_of_nonneg_left (by linarith) hδ)
  unfold aux_sym_6129
  have e1 := (abs_le.mp h1).2
  have e2 := (abs_le.mp h2').1
  unfold aux_sym_2804 at e1 e2 ⊢
  nlinarith [e1, e2]

end AuxNs3013

end aux_sym_10207.AuxNs3964

end
