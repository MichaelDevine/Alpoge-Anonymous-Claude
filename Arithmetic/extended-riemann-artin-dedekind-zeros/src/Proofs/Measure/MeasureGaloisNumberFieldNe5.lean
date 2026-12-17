module
public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.Measure.MeasureGaloisNumberFieldLe74
public import Proofs.Measure.MeasureGaloisNumberFieldEq
public import Proofs.Measure.MeasureGaloisNumberFieldEq2
public import Proofs.Galois.GaloisNumberFieldDistEq7
public import Proofs.Measure.MeasureGaloisNumberFieldLe243

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs1747
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace MeasureGaloisNs59

def auxDef_1021 {ν : Type} [DecidableEq ν] (C : ν → Type) (Γ : Type) (i₀ : ν) :
    Γ × (∀ i, C i) ≃ C i₀ × (Γ × ∀ j : {i // i ≠ i₀}, C j.1) where
  toFun p := (p.2 i₀, p.1, fun j => p.2 j.1)
  invFun r := (r.2.1, fun i => if h : i = i₀ then cast (congrArg C h.symm) r.1 else r.2.2 ⟨i, h⟩)
  left_inv p := by
    obtain ⟨g, f⟩ := p
    refine Prod.ext rfl (funext fun i => ?_)
    by_cases h : i = i₀
    · subst h; simp
    · simp [h]
  right_inv r := by
    obtain ⟨x, g, f⟩ := r
    refine Prod.ext (by simp) (Prod.ext rfl (funext fun j => ?_))
    simp [j.2]

theorem aux_le_lem_3176 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] (x y : X) :
    aux_sym_2804 (x ⊞₂ y) ≤ aux_sym_2804 x + aux_sym_2804 y := by
  have h1 := aux_sym_10020.aux_eq_lem_15214 x y
  have h2 := aux_sym_10020.aux_le_lem_2748 x y
  have h3 := aux_sym_10020.aux_sym_6881 x
  have h4 := aux_sym_10020.aux_sym_6881 y
  have h5 := aux_sym_10020.aux_sym_6881 (x ⊞₂ y)
  have aux_sym_10106 : aux_sym_2804 (x ⊞₂ y) ^ 2 ≤ (aux_sym_2804 x + aux_sym_2804 y) ^ 2 := by nlinarith [le_abs_self (aux_sym_6129 x y)]
  exact (pow_le_pow_iff_left₀ h5 (by positivity) two_ne_zero).1 aux_sym_10106

theorem aux_lem_15072 {h : Ext L} {ρ ρ' o o' : ℝ} {z : h.W.M.F} (hz : aux_sym_7723 h ρ o z) (hρ : ρ ≤ ρ') (ho : o ≤ o') :
    aux_sym_7723 h ρ' o' z := by
  obtain ⟨z', hz', hd⟩ := hz
  exact ⟨z', hz'.mono hρ, hd.trans ho⟩

end MeasureGaloisNs59

open MeasureGaloisNs59

theorem card_le_lem_31 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (b : ν → aux_sym_4209 L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (aux_sym_2741 : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)) {Γ : Type} [Fintype Γ] (T' : aux_sym_1797 → Γ) (v : E.S.R.F),
      (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.AuxNs2627 m (b i) (q i)) →
      AuxNs2909 (fun ω => (T' ω, fun i => aux_sym_2741 i ω)) → aux_sym_34 T' v →
      aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 b q aux_sym_2741)) v ≤ aux_sym_2804 v * (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨cS, hS⟩ := sqrt_eq_zero_lem (L := L) (κ + 3) (k + κ)
  obtain ⟨aux_sym_2847, hR⟩ := sqrt_exists_lem (L := L)
  obtain ⟨aux_sym_10075, hT⟩ := log_nnreal_le_lem_2 (L := L) κ
  obtain ⟨cN, hN⟩ := MeasureGaloisNs201.aux_le_lem_3119 (L := L)
  refine ⟨cS + aux_sym_2847 + aux_sym_10075 + cN + κ + 2, ?_⟩
  intro E hE ν _ _ m b q _ aux_sym_2741 Γ _ T' v hν hb hU aux_sym_6589
  have ok : ∀ c' : ℕ, c' ≤ cS + aux_sym_2847 + aux_sym_10075 + cN + κ + 2 → E.AuxNs149 c' := fun c' h => AuxNs3964.AuxNs149.mono h hE
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have h_step_1054 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos aux_sym_1266
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) < E.sc.T := lt_of_lt_of_le one_pos aux_sym_9572
  have hZT : E.Z ^ κ ≤ E.sc.T :=
    le_trans (pow_le_pow_right₀ aux_sym_1266 (by omega : κ ≤ cS + aux_sym_2847 + aux_sym_10075 + cN + κ + 2)) hE.2.1
  have h_step_15112 : E.S.aux_sym_27 (0 : E.w.W.M.F) = 0 := by
    have h : E.S.aux_sym_27 ((0 : ℝ≥0) • (0 : E.w.W.M.F)) = (0 : ℝ≥0) • E.S.aux_sym_27 0 :=
      aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95.aux_sym_925 E.S _ _
    rw [aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_10020.nnreal_eq_zero_lem_2] at h
    exact h
  have key : ∀ n : ℕ, ∀ (μ : Type) [Fintype μ] [DecidableEq μ], Fintype.card μ = n →
      ∀ (b : μ → aux_sym_4209 L) (q : μ → ℕ) [∀ i, NeZero (q i)] (aux_sym_2741 : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)),
      (Fintype.card μ : ℝ) ≤ E.Z ^ κ → (∀ i, E.AuxNs2627 m (b i) (q i)) →
      AuxNs2909 (fun ω => (T' ω, fun i => aux_sym_2741 i ω)) →
      aux_sym_2804 (E.finsetDef_88 b q aux_sym_2741) ≤ Fintype.card μ * E.Z ^ 2 ∧
      (0 < Fintype.card μ → aux_sym_7723 E.w.toExt (Fintype.card μ * Real.sqrt E.sc.T)
        (Fintype.card μ * (E.sc.T ^ 3)⁻¹) (E.finsetDef_88 b q aux_sym_2741)) ∧
      aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 b q aux_sym_2741)) v ≤ Fintype.card μ * (aux_sym_2804 v * (E.Z ^ (k + κ))⁻¹) := by
    intro n
    induction n with
    | zero =>
      intro μ _ _ hμ b q _ aux_sym_2741 _ _ _
      have h_step_4308 : E.finsetDef_88 b q aux_sym_2741 = 0 := by
        have h := Finset.univ_eq_empty_iff.2 (Fintype.card_eq_zero_iff.1 hμ)
        simp [AuxNs3964.finsetDef_88, aux_sym_4518, h]
      refine ⟨?_, fun h => by omega, ?_⟩
      · rw [h_step_4308, hμ]; simp
      · rw [h_step_4308, h_step_15112, hμ]; simp
    | succ n ih =>
      intro μ _ _ hμ b q _ aux_sym_2741 hcard hb hU
      obtain ⟨i₀⟩ : Nonempty μ := Fintype.card_pos_iff.1 (by omega)
      have h_step_24792 : Fintype.card {i : μ // i ≠ i₀} = n := by
        have h := Fintype.card_congr (Equiv.optionSubtypeNe i₀)
        rw [Fintype.card_option] at h
        omega
      have h_step_31557 : (Fintype.card {i : μ // i ≠ i₀} : ℝ) ≤ E.Z ^ κ := by
        refine le_trans ?_ hcard
        rw [h_step_24792, hμ]
        push_cast
        linarith
      have h_step_6903 : ∀ i, AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m (b i) := fun i =>
        ⟨(hb i).1, (hb i).2.1, E.g, E.aux_sym_7415, E.fld_2971, (hb i).2.2.2.1⟩
      have aux_sym_3246 : AuxNs2909 (fun ω i => aux_sym_2741 i ω) := aux_sym_1069.aux_sym_10511 (E := T') hU
      have h_step_54534 : ∀ i, AuxNs2909 (aux_sym_2741 i) := fun i => (aux_iff_lem_1763.1 aux_sym_3246).1 i
      have hy : ∀ i, AuxNs3846 (E.ℛ.aux_sym_3555 (b i) (q i) (aux_sym_2741 i)) := fun i =>
        E.ℛ.aux_sym_3123 (aux_sym_2741 i) (h_step_6903 i) (hb i).2.2.2.2 (h_step_54534 i)
      have hf : ∀ i, aux_sym_34 (aux_sym_2741 i) (E.ℛ.aux_sym_3555 (b i) (q i) (aux_sym_2741 i)) := fun i =>
        E.ℛ.fix (aux_sym_2741 i) (h_step_6903 i) (hb i).2.2.2.2 (h_step_54534 i)
      let e : Option {i : μ // i ≠ i₀} ≃ μ := Equiv.optionSubtypeNe i₀
      have hA : AuxNs2909 (fun o (j : Option {i : μ // i ≠ i₀}) => aux_sym_2741 (e j) o) :=
        aux_sym_1069.aux_lem_17925 aux_sym_3246 (Equiv.piCongrLeft' (fun i => aux_sym_8728 E.w.D (q i)) e.symm)
      have hC : AuxNs2909 (fun ω => (aux_sym_2741 i₀ ω, (T' ω, fun j : {i : μ // i ≠ i₀} => aux_sym_2741 j.1 ω))) :=
        aux_sym_1069.aux_lem_17925 hU (auxDef_1021 (fun i => aux_sym_8728 E.w.D (q i)) Γ i₀)
      have hB : AuxNs2909 (fun ω => (T' ω, fun j : {i : μ // i ≠ i₀} => aux_sym_2741 j.1 ω)) :=
        aux_sym_1069.aux_sym_10511 hC
      obtain ⟨z, h_step_4499⟩ : ∃ z, z = E.finsetDef_88 (fun j : {i : μ // i ≠ i₀} => b j.1) (fun j => q j.1)
          (fun j => aux_sym_2741 j.1) := ⟨_, rfl⟩
      have hsplit : E.finsetDef_88 b q aux_sym_2741 = E.ℛ.aux_sym_3555 (b i₀) (q i₀) (aux_sym_2741 i₀) ⊞₂ z := by
        rw [h_step_4499]
        unfold AuxNs3964.finsetDef_88
        rw [← AuxNs205.finset_eq_lem_37 aux_sym_3246 (fun i => E.ℛ.aux_sym_3555 (b i) (q i) (aux_sym_2741 i)) hy hf e]
        rw [AuxNs205.finset_eq_of_option_lem (X := fun j o => aux_sym_2741 (e j) o) hA ((fun i => E.ℛ.aux_sym_3555 (b i) (q i) (aux_sym_2741 i)) ∘ e)
          (fun j => hy (e j)) (fun j => hf (e j))]
        all_goals rfl
      obtain ⟨h_step_44573, h_step_48600, h_step_15401⟩ := ih {i : μ // i ≠ i₀} h_step_24792 (fun j => b j.1) (fun j => q j.1)
        (fun j => aux_sym_2741 j.1) h_step_31557 (fun j => hb j.1) hB
      rw [← h_step_4499] at h_step_44573 h_step_48600 h_step_15401
      have h_step_18726 : Fintype.card {i : μ // i ≠ i₀} = 0 → z = 0 := fun h0 => by
        have h := Finset.univ_eq_empty_iff.2 (Fintype.card_eq_zero_iff.1 h0)
        rw [h_step_4499]
        simp [AuxNs3964.finsetDef_88, aux_sym_4518, h]
      have hR₀ := hR E (ok _ (by omega)) m (q i₀) (b i₀) (aux_sym_2741 i₀) (hb i₀) (h_step_54534 i₀)
      have h_step_30639 := hT E (ok _ (by omega)) (ν := {i : μ // i ≠ i₀}) (μ := Empty) m (fun j => b j.1)
        (fun j => q j.1) (fun j => aux_sym_2741 j.1) (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun j => j.elim)
        h_step_31557 (by rw [Fintype.card_eq_zero]; simpa using pow_nonneg h_step_1054.le κ) (fun j => hb j.1)
        (fun j => h_step_54534 j.1) (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
      have h_step_15173 : E.AuxNs458 z := by
        rw [h_step_4499]
        simpa [aux_sym_4518, AuxNs3964.finsetDef_88, one_smul] using h_step_30639
      have h_step_46842 : aux_sym_2804 z ≤ E.Z ^ (κ + 3) := by
        calc aux_sym_2804 z ≤ _ := h_step_44573
          _ ≤ E.Z ^ κ * E.Z ^ 2 := mul_le_mul_of_nonneg_right h_step_31557 (by positivity)
          _ ≤ E.Z ^ (κ + 3) := by rw [← pow_add]; exact pow_le_pow_right₀ aux_sym_1266 (by omega)
      have h_step_9547 : aux_sym_7723 E.w.toExt (E.Z ^ (κ + 3) * Real.sqrt E.sc.T) (E.sc.T ^ 2)⁻¹ z := by
        rcases Nat.eq_zero_or_pos (Fintype.card {i : μ // i ≠ i₀}) with h0 | hpos
        · have h1 := AuxNs205.of_nnreal_lem_216 (κ := 0) zero_le_one hR₀
          rw [aux_sym_10020.nnreal_eq_zero_lem_2, ← h_step_18726 h0] at h1
          exact aux_lem_15072 h1 (le_mul_of_one_le_left (Real.sqrt_nonneg _) (one_le_pow₀ aux_sym_1266))
            (inv_anti₀ (pow_pos aux_sym_4786 2) (pow_le_pow_right₀ aux_sym_9572 (by norm_num)))
        · refine aux_lem_15072 (h_step_48600 hpos) ?_ ?_
          · exact mul_le_mul_of_nonneg_right (le_trans h_step_31557 (pow_le_pow_right₀ aux_sym_1266 (by omega)))
              (Real.sqrt_nonneg _)
          · have hc : (Fintype.card {i : μ // i ≠ i₀} : ℝ) ≤ E.sc.T := le_trans h_step_31557 hZT
            have h3 : E.sc.T * (E.sc.T ^ 3)⁻¹ = (E.sc.T ^ 2)⁻¹ := by
              field_simp
            rw [← h3]
            exact mul_le_mul_of_nonneg_right hc (inv_nonneg.2 (pow_nonneg aux_sym_4786.le 3))
      have h_step_10588 : AuxNs2909 (fun ω (j : {i : μ // i ≠ i₀}) => aux_sym_2741 j.1 ω) := aux_sym_1069.aux_sym_10511 hB
      have hfz : aux_sym_34 (fun ω (j : {i : μ // i ≠ i₀}) => aux_sym_2741 j.1 ω) z := by
        rw [h_step_4499]
        exact AuxNs205.aux_lem_6628 h_step_10588 (fun j => E.ℛ.aux_sym_3555 (b j.1) (q j.1) (aux_sym_2741 j.1)) (fun j => hy j.1)
          (fun j => hf j.1)
      have h_step_9177 : aux_sym_34 (fun ω => (T' ω, fun j : {i : μ // i ≠ i₀} => aux_sym_2741 j.1 ω)) z :=
        hfz.mono (fun ω ω' h => congrArg Prod.snd h)
      have h_step_33782 : aux_sym_34 (fun ω => (T' ω, fun j : {i : μ // i ≠ i₀} => aux_sym_2741 j.1 ω)) v :=
        aux_sym_6589.mono (fun ω ω' h => congrArg Prod.fst h)
      have aux_sym_5024 := hS E (ok _ (by omega)) m (q i₀) (b i₀) (aux_sym_2741 i₀)
        (fun ω => (T' ω, fun j : {i : μ // i ≠ i₀} => aux_sym_2741 j.1 ω)) z v (hb i₀) hC h_step_9177 h_step_33782 h_step_15173.1.1 h_step_46842 h_step_9547
      have h_step_11888 : (Fintype.card μ : ℝ) = Fintype.card {i : μ // i ≠ i₀} + 1 := by
        rw [hμ, h_step_24792]; push_cast; ring
      rw [hsplit, h_step_11888]
      refine ⟨?_, fun _ => ?_, ?_⟩
      · calc aux_sym_2804 (E.ℛ.aux_sym_3555 (b i₀) (q i₀) (aux_sym_2741 i₀) ⊞₂ z)
            ≤ aux_sym_2804 (E.ℛ.aux_sym_3555 (b i₀) (q i₀) (aux_sym_2741 i₀)) + aux_sym_2804 z := aux_le_lem_3176 _ _
          _ ≤ E.Z ^ 2 + Fintype.card {i : μ // i ≠ i₀} * E.Z ^ 2 :=
            add_le_add (hN E (ok _ (by omega)) m (q i₀) (b i₀) (aux_sym_2741 i₀) (hb i₀) (h_step_54534 i₀)) h_step_44573
          _ = (Fintype.card {i : μ // i ≠ i₀} + 1) * E.Z ^ 2 := by ring
      · rcases Nat.eq_zero_or_pos (Fintype.card {i : μ // i ≠ i₀}) with h0 | hpos
        · rw [h_step_18726 h0, aux_sym_10020.aux_sym_4274, h0]
          simpa using hR₀
        · exact aux_lem_15072 (AuxNs205.aux_lem_33418 hR₀ (h_step_48600 hpos)) (le_of_eq (by ring)) (le_of_eq (by ring))
      · calc _ ≤ aux_sym_6129 (E.S.aux_sym_27 z) v + aux_sym_2804 v * (E.Z ^ (k + κ))⁻¹ := aux_sym_5024
          _ ≤ Fintype.card {i : μ // i ≠ i₀} * (aux_sym_2804 v * (E.Z ^ (k + κ))⁻¹) + aux_sym_2804 v * (E.Z ^ (k + κ))⁻¹ := by
            linarith [h_step_15401]
          _ = (Fintype.card {i : μ // i ≠ i₀} + 1) * (aux_sym_2804 v * (E.Z ^ (k + κ))⁻¹) := by ring
  obtain ⟨-, -, hI⟩ := key _ ν rfl b q aux_sym_2741 hν hb hU
  have h_step_48919 : 0 ≤ aux_sym_2804 v * (E.Z ^ (k + κ))⁻¹ :=
    mul_nonneg (aux_sym_10020.aux_sym_6881 v) (inv_nonneg.2 (pow_nonneg h_step_1054.le _))
  calc _ ≤ Fintype.card ν * (aux_sym_2804 v * (E.Z ^ (k + κ))⁻¹) := hI
    _ ≤ E.Z ^ κ * (aux_sym_2804 v * (E.Z ^ (k + κ))⁻¹) := mul_le_mul_of_nonneg_right hν h_step_48919
    _ = aux_sym_2804 v * (E.Z ^ k)⁻¹ := by
      have h1 := pow_pos h_step_1054 κ
      have h2 := pow_pos h_step_1054 k
      rw [pow_add]
      field_simp

end aux_sym_10207.AuxNs3964.AuxNs1747

end
