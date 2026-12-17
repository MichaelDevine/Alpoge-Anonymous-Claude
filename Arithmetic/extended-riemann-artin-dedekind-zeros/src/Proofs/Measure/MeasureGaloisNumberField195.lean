module
public import Proofs.Measure.MeasureGaloisNumberFieldLe130
public import Proofs.Galois.GaloisNumberFieldDistEq7
public import Proofs.Measure.MeasureGaloisNumberField169
public import Proofs.Measure.MeasureGaloisNumberFieldNe5
public import Proofs.Galois.GaloisNumberFieldNnrealEq3
public import Proofs.Measure.MeasureGaloisNumberField219
public import Proofs.Measure.MeasureZmodPrimeEq51

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs3013

theorem aux_lem_23287 (E : AuxNs3964 L) {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (a : ι → aux_sym_4209 L)
    (q : ι → ℕ) [∀ i, NeZero (q i)] (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)) (hFa : ∀ i, E.AuxNs2627 m (a i) (q i))
    (hX : E.auxDef_4480 X) : aux_sym_34 (fun ω i => X i ω) (E.S.aux_sym_27 (E.finsetDef_88 a q X)) := by
  have hfix : aux_sym_34 (fun ω i => X i ω) (E.finsetDef_88 a q X) := by
    show aux_sym_34 _ (aux_sym_4518 Finset.univ fun i => E.ℛ.aux_sym_3555 (a i) (q i) (X i))
    refine aux_sym_9833.Field.AuxNs305.AuxNs5402.of_finset_lem_207 E.w Finset.univ (AuxNs423.aux_sym_10174 _) fun i _ => ?_
    have aux_sym_7163 : AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m (a i) :=
      ⟨(hFa i).1, (hFa i).2.1, E.g, E.aux_sym_7415, E.fld_2971, (hFa i).2.2.2.1⟩
    have hf := E.ℛ.fix (X i) aux_sym_7163 (hFa i).2.2.2.2 (aux_lem_22944 E X hX i)
    have h_step_55675 : auxDef_10189 (X i) (fun ω j => X j ω) := fun ω ω' h => congrFun h i
    intro g hg
    apply hf g
    funext ω
    exact h_step_55675 _ _ (congrFun hg ω)
  intro g hg
  rw [← aux_sym_10207.AuxNs2966.aux_lem_5077 E.S g (E.finsetDef_88 a q X), hfix g hg]

theorem aux_le_lem_4934 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (a : ι → aux_sym_4209 L) (s : aux_sym_4209 L) (aux_sym_4611 h_step_55642 : ι → ℕ)
      [∀ i, NeZero (aux_sym_4611 i)] [∀ i, NeZero (h_step_55642 i)] (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (aux_sym_4611 i))
      (D : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (h_step_55642 i)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.AuxNs2627 m (a i) (aux_sym_4611 i)) →
      (∀ i, E.AuxNs2627 m s (h_step_55642 i)) → E.AuxNs2658 m r (E.Z ^ k')⁻¹ s → (∀ i, E.AuxNs421 m r (h_step_55642 i)) →
      E.auxDef_4480 X → E.auxDef_4480 D → AuxNs2909 (fun ω => ((fun i => X i ω), (fun i => D i ω))) →
      aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 a aux_sym_4611 X)) (E.S.aux_sym_27 (E.finsetDef_88 (fun _ => s) h_step_55642 D)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨aux_sym_2016, hI⟩ := aux_sym_10207.AuxNs3964.AuxNs1747.card_le_lem_31 (L := L) κ (k + κ + 1)
  obtain ⟨aux_sym_3979, hM⟩ := card_le_lem_311 (L := L) κ
  refine ⟨0, max aux_sym_2016 aux_sym_3979, ?_⟩
  intro E hE ι _ _ m r a s aux_sym_4611 h_step_55642 _ _ X D hcard _ hFa hFs _ _ hX _ hXD
  have h1 := hI E (hE.mono (le_max_left _ _)) m (fun _ => s) h_step_55642 D (fun ω i => X i ω)
    (E.S.aux_sym_27 (E.finsetDef_88 a aux_sym_4611 X)) hcard hFs hXD (aux_lem_23287 E m a aux_sym_4611 X hFa hX)
  have aux_sym_4 := hM E (hE.mono (le_max_right _ _)) m a aux_sym_4611 X hcard hFa (aux_lem_22944 E X hX)
  have hr : aux_sym_2804 (E.S.aux_sym_27 (E.finsetDef_88 a aux_sym_4611 X)) = aux_sym_2804 (E.finsetDef_88 a aux_sym_4611 X) :=
    aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95.aux_lem_22442 E.S (E.finsetDef_88 a aux_sym_4611 X)
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have h_step_1054 : E.Z ≠ 0 := by positivity
  rw [aux_sym_876]
  calc aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 (fun _ => s) h_step_55642 D)) (E.S.aux_sym_27 (E.finsetDef_88 a aux_sym_4611 X))
        ≤ aux_sym_2804 (E.S.aux_sym_27 (E.finsetDef_88 a aux_sym_4611 X)) * (E.Z ^ (k + κ + 1))⁻¹ := h1
    _ ≤ E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 1))⁻¹ := by rw [hr]; gcongr
    _ = (E.Z ^ k)⁻¹ := by
      rw [show k + κ + 1 = k + (κ + 1) by ring, pow_add E.Z k (κ + 1), mul_inv, mul_left_comm,
        mul_inv_cancel₀ (pow_ne_zero _ h_step_1054), mul_one]
theorem card_le_lem_19 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (a c : ι → aux_sym_4209 L) (s : aux_sym_4209 L) (aux_sym_4611 h_step_22569 h_step_55642 : ι → ℕ)
      [∀ i, NeZero (aux_sym_4611 i)] [∀ i, NeZero (h_step_22569 i)] [∀ i, NeZero (h_step_55642 i)] (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (aux_sym_4611 i))
      (W : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (h_step_22569 i)) (D : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (h_step_55642 i)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.AuxNs2627 m (a i) (aux_sym_4611 i)) →
      (∀ i, E.AuxNs2627 m (c i) (h_step_22569 i)) → (∀ i, E.AuxNs2627 m s (h_step_55642 i)) → E.AuxNs2658 m r (E.Z ^ k')⁻¹ s →
      (∀ i, E.AuxNs421 m r (h_step_55642 i)) → E.auxDef_4480 X → E.auxDef_4480 W → E.auxDef_4480 D →
      AuxNs2909 (fun ω => ((fun i => X i ω), (fun i => D i ω))) →
      aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 a aux_sym_4611 X)) (E.S.aux_sym_27 (E.finsetDef_88 c h_step_22569 W)) ≤
        aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 a aux_sym_4611 X ⊞₂ E.finsetDef_88 (fun _ => s) h_step_55642 D)) (E.S.aux_sym_27 (E.finsetDef_88 c h_step_22569 W)) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', h_step_42461, hO⟩ := aux_le_lem_4934 (L := L) κ (2 * (k + κ + 5))
  obtain ⟨cN, hN⟩ := card_le_lem_29 (L := L) κ (2 * (k + κ + 5))
  obtain ⟨aux_sym_2847, hR⟩ := card_le_lem_73 (L := L) κ (k + 1)
  obtain ⟨aux_sym_3979, hM⟩ := card_le_lem_311 (L := L) κ
  refine ⟨k', max (max h_step_42461 cN) (max aux_sym_2847 aux_sym_3979), ?_⟩
  intro E hE ι _ _ m r a c s aux_sym_4611 h_step_22569 h_step_55642 _ _ _ X W D hcard hr hFa hFc hFs hRs h_step_49945 hX hW hD hXD
  have h_step_27837 := hO E (hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))) m r a s aux_sym_4611 h_step_55642 X D hcard hr hFa hFs hRs
    h_step_49945 hX hD hXD
  have hN' := hN E (hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))) m a (fun _ => s) aux_sym_4611 h_step_55642 X D hcard
    hcard hFa hFs hX hD
  have hR' := hR E (hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))) m (fun _ => s) c h_step_55642 h_step_22569 D W hcard
    hcard hFs hFc hD hW
  have h_step_4665 := hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))
  have aux_sym_4 := hM E h_step_4665 m a aux_sym_4611 X hcard hFa (aux_lem_22944 E X hX)
  have aux_sym_3125 := hM E h_step_4665 m (fun _ => s) h_step_55642 D hcard hFs (aux_lem_22944 E D hD)
  have aux_sym_10119 := hM E h_step_4665 m c h_step_22569 W hcard hFc (aux_lem_22944 E W hW)
  set A := E.finsetDef_88 a aux_sym_4611 X with h_step_53407
  set S := E.finsetDef_88 (fun _ => s) h_step_55642 D with h_step_38171
  set C := E.finsetDef_88 c h_step_22569 W with h_step_29206
  set K := k + κ + 5 with hK
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have h_step_1054 : (0 : ℝ) < E.Z := by linarith
  have h_step_33718 : (0 : ℝ) < (E.Z ^ K)⁻¹ := by positivity
  have e2 : (E.Z ^ (2 * K))⁻¹ = ((E.Z ^ K)⁻¹) ^ 2 := by rw [inv_pow, ← pow_mul, mul_comm K 2]
  rw [e2] at h_step_27837 hN'
  have hsq := aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95.dist_le_lem_87 E.S A S
  have aux_sym_6653 : 0 ≤ dist (E.S.aux_sym_27 (A ⊞₂ S)) (E.S.aux_sym_27 A ⊞₂ E.S.aux_sym_27 S) := dist_nonneg
  have hd : dist (E.S.aux_sym_27 (A ⊞₂ S)) (E.S.aux_sym_27 A ⊞₂ E.S.aux_sym_27 S) ≤ 2 * (E.Z ^ K)⁻¹ := by
    by_contra h_step_30065
    have hcon := not_le.mp h_step_30065
    have := mul_lt_mul'' hcon hcon (by positivity) (by positivity)
    nlinarith
  have aux_sym_4330 : aux_sym_2804 (E.S.aux_sym_27 A) = aux_sym_2804 A := aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95.aux_lem_22442 E.S A
  have aux_sym_9080 : aux_sym_2804 (E.S.aux_sym_27 S) = aux_sym_2804 S := aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95.aux_lem_22442 E.S S
  have aux_sym_4416 : aux_sym_2804 (E.S.aux_sym_27 C) = aux_sym_2804 C := aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95.aux_lem_22442 E.S C
  have aux_sym_903 : aux_sym_2804 (E.S.aux_sym_27 A ⊞₂ E.S.aux_sym_27 S) ≤ aux_sym_2804 (E.S.aux_sym_27 A) + aux_sym_2804 (E.S.aux_sym_27 S) := by
    have hb := dist_lem_19 (E.S.aux_sym_27 A) (E.S.aux_sym_27 S) 0 0
    rwa [aux_sym_4274] at hb
  have hd' : dist (E.S.aux_sym_27 A ⊞₂ E.S.aux_sym_27 S) (E.S.aux_sym_27 (A ⊞₂ S)) ≤ 2 * (E.Z ^ K)⁻¹ := by rw [dist_comm]; exact hd
  have aux_sym_4717 := le_of_dist_lem_7 (x := E.S.aux_sym_27 C) hd'
  have hsup := aux_lem_27896 (E.S.aux_sym_27 C) (E.S.aux_sym_27 A) (E.S.aux_sym_27 S)
  rw [aux_sym_876 (E.S.aux_sym_27 C) (E.S.aux_sym_27 A), aux_sym_876 (E.S.aux_sym_27 C) (E.S.aux_sym_27 S)] at hsup
  rw [aux_sym_876 (E.S.aux_sym_27 C) (E.S.aux_sym_27 (A ⊞₂ S))] at aux_sym_4717
  have h_step_40248 : aux_sym_6129 (E.S.aux_sym_27 C) (E.S.aux_sym_27 A ⊞₂ E.S.aux_sym_27 S) - 2 * (E.Z ^ K)⁻¹ *
      (aux_sym_2804 (E.S.aux_sym_27 C) + 2 * aux_sym_2804 (E.S.aux_sym_27 A ⊞₂ E.S.aux_sym_27 S) + 2 * (E.Z ^ K)⁻¹) ≤ aux_sym_6129 (E.S.aux_sym_27 (A ⊞₂ S)) (E.S.aux_sym_27 C) :=
    aux_sym_4717
  rw [aux_sym_876 (E.S.aux_sym_27 C) (E.S.aux_sym_27 A ⊞₂ E.S.aux_sym_27 S)] at h_step_40248
  set t := (E.Z ^ k)⁻¹ with ht
  have aux_sym_9449 : 0 < t := by positivity
  have h_step_10123 : (0 : ℝ) < E.Z ^ (κ + 1) := by positivity
  have h_step_12115 : (E.Z ^ K)⁻¹ * E.Z ^ (κ + 1) = t * (E.Z ^ 4)⁻¹ := by
    rw [hK, ht, show k + κ + 5 = k + 4 + (κ + 1) by ring, pow_add, pow_add, mul_inv, mul_inv]
    field_simp
  have aux_sym_6640 : (E.Z ^ (k + 1))⁻¹ = t * E.Z⁻¹ := by rw [ht, pow_succ, mul_inv]
  have h_step_1067 : (E.Z ^ 4)⁻¹ ≤ (100 : ℝ)⁻¹ ^ 4 := by
    rw [← inv_pow]; exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) aux_sym_5944) 4
  have aux_sym_1266 : E.Z⁻¹ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) aux_sym_5944
  have h_step_44461 : (E.Z ^ K)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have h_step_43197 : (1 : ℝ) ≤ E.Z ^ (κ + 1) := one_le_pow₀ (by linarith)
  have h_step_48919 : aux_sym_2804 (E.S.aux_sym_27 C) ≤ E.Z ^ (κ + 1) := by rw [aux_sym_4416]; exact aux_sym_10119
  have hny : aux_sym_2804 (E.S.aux_sym_27 A ⊞₂ E.S.aux_sym_27 S) ≤ 2 * E.Z ^ (κ + 1) := by rw [aux_sym_4330, aux_sym_9080] at aux_sym_903; linarith
  have aux_sym_1930 : 0 ≤ aux_sym_2804 (E.S.aux_sym_27 C) := dist_nonneg
  have hy0 : 0 ≤ aux_sym_2804 (E.S.aux_sym_27 A ⊞₂ E.S.aux_sym_27 S) := dist_nonneg
  have h_step_1806 : 2 * (E.Z ^ K)⁻¹ * (aux_sym_2804 (E.S.aux_sym_27 C) + 2 * aux_sym_2804 (E.S.aux_sym_27 A ⊞₂ E.S.aux_sym_27 S) + 2 * (E.Z ^ K)⁻¹) ≤
      12 * (E.Z ^ K)⁻¹ * E.Z ^ (κ + 1) := by
    have h_step_7511 : (2 : ℝ) ≤ E.Z ^ (κ + 1) := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ E.Z) (by omega))
    have : aux_sym_2804 (E.S.aux_sym_27 C) + 2 * aux_sym_2804 (E.S.aux_sym_27 A ⊞₂ E.S.aux_sym_27 S) + 2 * (E.Z ^ K)⁻¹ ≤ 6 * E.Z ^ (κ + 1) := by
      linarith
    calc _ ≤ 2 * (E.Z ^ K)⁻¹ * (6 * E.Z ^ (κ + 1)) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have h_step_7756 : 2 * (E.Z ^ K)⁻¹ * (aux_sym_2804 (E.S.aux_sym_27 C) + 2 * aux_sym_2804 (E.S.aux_sym_27 A ⊞₂ E.S.aux_sym_27 S) + 2 * (E.Z ^ K)⁻¹) ≤
      12 * (t * (E.Z ^ 4)⁻¹) := by
    rw [← h_step_12115]; linarith
  rw [aux_sym_6640] at hR'
  have hfin : 12 * (t * (E.Z ^ 4)⁻¹) + t * E.Z⁻¹ ≤ t := by
    have h1 : t * (E.Z ^ 4)⁻¹ ≤ t * (100 : ℝ)⁻¹ ^ 4 := mul_le_mul_of_nonneg_left h_step_1067 aux_sym_9449.le
    have h2 : t * E.Z⁻¹ ≤ t * (100 : ℝ)⁻¹ := mul_le_mul_of_nonneg_left aux_sym_1266 aux_sym_9449.le
    nlinarith
  linarith

end AuxNs3013

end aux_sym_10207.AuxNs3964

end
