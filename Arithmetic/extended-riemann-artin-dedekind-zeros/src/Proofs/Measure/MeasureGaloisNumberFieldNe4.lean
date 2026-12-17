module

public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.Measure.MeasureGaloisNumberFieldEq2
public import Proofs.Measure.MeasureGaloisNumberFieldEq
public import Proofs.Galois.GaloisNumberFieldDistEq7

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.MeasureGaloisNs43
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem aux_lem_10468 (E : AuxNs3964 L) {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (a : ι → aux_sym_4209 L)
    (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, aux_sym_1797 → aux_sym_8728 E.w.D (q z)) (aux_sym_5952 : E.auxDef_4480 X)
    (ha : ∀ z, E.AuxNs2627 m (a z) (q z)) (x : ι) :
    E.finsetDef_88 a q X = E.ℛ.aux_sym_3555 (a x) (q x) (X x) ⊞₂
      E.finsetDef_88 (fun z : {z // z ≠ x} => a z.1) (fun z => q z.1) (fun z => X z.1) := by
  have h_step_33693 : ∀ z, AuxNs2909 (X z) := fun z => ((aux_iff_lem_1763 (E := X)).1 aux_sym_5952).1 z
  have hT : ∀ z, AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m (a z) :=
    fun z => ⟨(ha z).1, (ha z).2.1, E.g, E.aux_sym_7415, E.fld_2971, (ha z).2.2.2.1⟩
  set y : ι → E.w.W.M.F := fun z => E.ℛ.aux_sym_3555 (a z) (q z) (X z) with hy
  have hN : ∀ z, AuxNs3846 (y z) := fun z => E.ℛ.aux_sym_3123 (X z) (hT z) (ha z).2.2.2.2 (h_step_33693 z)
  have hF : ∀ z, aux_sym_34 (X z) (y z) := fun z => E.ℛ.fix (X z) (hT z) (ha z).2.2.2.2 (h_step_33693 z)
  let e : Option {z // z ≠ x} ≃ ι := Equiv.optionSubtypeNe x
  have h_step_42711 : AuxNs2909 (fun o (i : Option {z // z ≠ x}) => X (e i) o) :=
    aux_sym_1069.aux_lem_17925 aux_sym_5952 (Equiv.piCongrLeft (fun z => aux_sym_8728 E.w.D (q z)) e).symm
  have h1 := aux_sym_10207.AuxNs205.finset_eq_lem_37 aux_sym_5952 y hN hF e
  have h2 := aux_sym_10207.AuxNs205.finset_eq_of_option_lem h_step_42711 (y ∘ e) (fun i => hN (e i)) (fun i => hF (e i))
  unfold AuxNs3964.finsetDef_88
  rw [← h1, h2]
  rfl

theorem card_le_lem_328 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → aux_sym_4209 L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)) {Γ : Type} [Fintype Γ] (V : aux_sym_1797 → Γ) (z : E.w.W.M.F),
      (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.AuxNs2627 m (a i) (q i)) →
      AuxNs2909 (fun ω => ((fun i => X i ω), V ω)) → E.AuxNs458 z → aux_sym_34 V z →
      aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 a q X)) (E.S.aux_sym_27 z) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, hST⟩ := AuxNs3964.aux_sym_314 (L := L) (k + κ)
  obtain ⟨c₂, hTS⟩ := AuxNs3964.log_nnreal_le_lem_2 (L := L) κ
  refine ⟨max c₁ c₂, ?_⟩
  intro E hE ν _ _ m a q _ X Γ _ V z hν h_step_20527 h_step_5023 hz hzV
  have h_step_20940 : E.AuxNs149 c₁ := hE.mono (le_max_left _ _)
  have h_step_26162 : E.AuxNs149 c₂ := hE.mono (le_max_right _ _)
  have h_step_1054 : (0 : ℝ) < E.Z := lt_of_lt_of_le (by norm_num) E.aux_sym_5516
  have h_step_10123 : (0 : ℝ) ≤ E.Z ^ κ := pow_nonneg h_step_1054.le κ
  have hε : (0 : ℝ) ≤ (E.Z ^ (k + κ))⁻¹ := by positivity
  suffices H : ∀ n : ℕ, ∀ {ν' : Type} [Fintype ν'] [DecidableEq ν'] (a' : ν' → aux_sym_4209 L) (q' : ν' → ℕ)
      [∀ i, NeZero (q' i)] (X' : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q' i)), Fintype.card ν' ≤ n →
      (Fintype.card ν' : ℝ) ≤ E.Z ^ κ → (∀ i, E.AuxNs2627 m (a' i) (q' i)) →
      AuxNs2909 (fun ω => ((fun i => X' i ω), V ω)) →
      aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 a' q' X')) (E.S.aux_sym_27 z) ≤ (Fintype.card ν' : ℝ) * (E.Z ^ (k + κ))⁻¹ by
    have h := H _ a q X le_rfl hν h_step_20527 h_step_5023
    have h2 : (Fintype.card ν : ℝ) * (E.Z ^ (k + κ))⁻¹ ≤ E.Z ^ κ * (E.Z ^ (k + κ))⁻¹ :=
      mul_le_mul_of_nonneg_right hν hε
    have h3 : E.Z ^ κ * (E.Z ^ (k + κ))⁻¹ = (E.Z ^ k)⁻¹ := by
      rw [show k + κ = κ + k by ring, pow_add, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ h_step_1054.ne'), one_mul]
    linarith
  intro n
  induction n with
  | zero =>
    intro ν' _ _ a' q' _ X' hc _ _ _
    have h0 : Fintype.card ν' = 0 := Nat.le_zero.mp hc
    haveI : IsEmpty ν' := Fintype.card_eq_zero_iff.mp h0
    have hs : E.finsetDef_88 a' q' X' = 0 := by
      unfold AuxNs3964.finsetDef_88
      simp [aux_sym_4518]
    have hr : E.S.aux_sym_27 (0 : E.w.W.M.F) = 0 := by
      have h := aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95.aux_lem_22442 (S := E.S) (0 : E.w.W.M.F)
      simp only [aux_sym_2804, dist_self] at h
      exact dist_eq_zero.mp h
    rw [hs, hr, h0, Nat.cast_zero, zero_mul]
    simp only [aux_sym_6129, aux_sym_2804, dist_self]
    rw [dist_comm]
    norm_num
  | succ n ih =>
    intro ν' _ _ a' q' _ X' hc hν' hF hU
    rcases isEmpty_or_nonempty ν' with hem | aux_sym_8036
    · exact ih a' q' X' (by rw [Fintype.card_eq_zero]; exact Nat.zero_le _) hν' hF hU
    obtain ⟨x⟩ := aux_sym_8036
    have aux_sym_5952 : E.auxDef_4480 X' := aux_sym_1069.aux_sym_9113 (E := fun ω i => X' i ω) (E' := V) hU
    have h_step_1963 := aux_lem_10468 E m a' q' X' aux_sym_5952 hF x
    let T' : aux_sym_1797 → ∀ z : {z // z ≠ x}, aux_sym_8728 E.w.D (q' z.1) := fun ω z => X' z.1 ω
    have hP : AuxNs2909 (fun ω => (X' x ω, (T' ω, V ω))) :=
      aux_sym_1069.aux_lem_17925 hU ((Equiv.prodCongr (Equiv.piSplitAt x (fun z => aux_sym_8728 E.w.D (q' z)))
        (Equiv.refl Γ)).trans (Equiv.prodAssoc _ _ _))
    have hU' : AuxNs2909 (fun ω => ((fun z : {z // z ≠ x} => X' z.1 ω), V ω)) :=
      aux_sym_1069.aux_sym_10511 (E := X' x) (E' := fun ω => (T' ω, V ω)) hP
    have hJs : E.auxDef_4480 (fun z : {z // z ≠ x} => X' z.1) := aux_sym_1069.aux_sym_9113 (E := T') (E' := V) hU'
    have hXs : ∀ z : {z // z ≠ x}, AuxNs2909 (X' z.1) :=
      fun z => ((aux_iff_lem_1763 (E := fun z : {z // z ≠ x} => X' z.1)).1 hJs).1 z
    have hcard : Fintype.card {z // z ≠ x} + 1 = Fintype.card ν' := by
      rw [← Fintype.card_option]
      exact Fintype.card_congr (Equiv.optionSubtypeNe x)
    have hcs : (Fintype.card {z // z ≠ x} : ℝ) ≤ E.Z ^ κ :=
      le_trans (by exact_mod_cast (by omega : Fintype.card {z // z ≠ x} ≤ Fintype.card ν')) hν'
    have h_step_11902 := ih (fun z : {z // z ≠ x} => a' z.1) (fun z => q' z.1) (fun z => X' z.1) (by omega) hcs
      (fun z => hF z.1) hU'
    have hT : ∀ z, AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m (a' z) :=
      fun z => ⟨(hF z).1, (hF z).2.1, E.g, E.aux_sym_7415, E.fld_2971, (hF z).2.2.2.1⟩
    have h_step_43600 : aux_sym_34 (fun ω => (T' ω, V ω))
        (E.finsetDef_88 (fun z : {z // z ≠ x} => a' z.1) (fun z => q' z.1) (fun z => X' z.1)) :=
      (aux_sym_10207.AuxNs205.aux_lem_6628 hJs _
        (fun z => E.ℛ.aux_sym_3123 (X' z.1) (hT z.1) (hF z.1).2.2.2.2 (hXs z))
        (fun z => E.ℛ.fix (X' z.1) (hT z.1) (hF z.1).2.2.2.2 (hXs z))).mono
        (fun o o' h => congrArg Prod.fst h)
    have h_step_38617 : aux_sym_34 (fun ω => (T' ω, V ω)) z := hzV.mono (fun o o' h => congrArg Prod.snd h)
    have htS : E.AuxNs458 (E.finsetDef_88 (fun z : {z // z ≠ x} => a' z.1) (fun z => q' z.1) (fun z => X' z.1)) := by
      have ht := hTS E h_step_26162 (μ := Empty) m (fun z : {z // z ≠ x} => a' z.1) (fun z => q' z.1)
        (fun z => X' z.1) (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun _ => 0) hcs
        (by simpa using h_step_10123) (fun z => hF z.1) hXs (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl)
        (fun j => j.elim)
      have h0 : ∀ u : Empty → E.w.W.M.F, aux_sym_4518 Finset.univ u = 0 := fun u => by simp [aux_sym_4518]
      simp only [one_smul, h0, aux_sym_10020.aux_sym_4274] at ht
      exact ht
    have hs := hST E h_step_20940 m (q' x) (a' x) (X' x) (fun ω => (T' ω, V ω)) _ z (hF x) hP h_step_43600 h_step_38617 htS hz
    rw [h_step_1963]
    have h1 : ((Fintype.card {z // z ≠ x} : ℝ) + 1) * (E.Z ^ (k + κ))⁻¹ ≤
        (Fintype.card ν' : ℝ) * (E.Z ^ (k + κ))⁻¹ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard.le) hε
    rw [add_mul, one_mul] at h1
    linarith

end aux_sym_10207.AuxNs3964.MeasureGaloisNs43

end
