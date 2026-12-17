module

public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.Measure.MeasureGaloisNumberFieldEq2
public import Proofs.Measure.MeasureGaloisNumberFieldEq
public import Proofs.Galois.GaloisNumberFieldDistEq7
public import Proofs.Finset.NnrealFinsetCardEq5

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.MeasureGaloisNs142
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field aux_sym_10207.AuxNs3964

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_ne_lem_216 (E : AuxNs3964 L) {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (a : ι → aux_sym_4209 L)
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

theorem log_card_le_lem_17 (E : AuxNs3964 L) {ι : Type} [Fintype ι] [DecidableEq ι] (κ r : ℕ)
    (hι : (Fintype.card ι : ℝ) ≤ E.Z ^ κ) (hr : (r : ℝ) ≤ E.Z ^ 3) :
    Real.log (Fintype.card (ι → aux_sym_8728 E.w.D (E.P ^ r))) ≤ E.Z ^ (κ + 5) := by
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have hD : Nonempty E.w.D := E.w.ω.index_nonempty
  have hP2 : (2 : ℝ) ≤ E.P := by exact_mod_cast E.p.1.P.prop.two_le
  have h_step_28935 : (E.P : ℝ) ^ Fintype.card E.w.D ≤ E.Z := E.pow_le
  have hP : (E.P : ℝ) ≤ E.Z := (le_self_pow₀ (by linarith) Fintype.card_ne_zero).trans h_step_28935
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h2 : (Fintype.card E.w.D : ℝ) < 2 ^ Fintype.card E.w.D := by
      exact_mod_cast Nat.lt_two_pow_self
    have h3 : (2 : ℝ) ^ Fintype.card E.w.D ≤ (E.P : ℝ) ^ Fintype.card E.w.D :=
      pow_le_pow_left₀ (by norm_num) hP2 _
    linarith
  have h_step_660 : Real.log E.P ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hcard : (Fintype.card (ι → aux_sym_8728 E.w.D (E.P ^ r)) : ℝ) =
      ((E.P : ℝ) ^ r) ^ (Fintype.card E.w.D * Fintype.card ι) := by
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, ← pow_mul]
    push_cast
    ring
  rw [hcard, Real.log_pow, Real.log_pow]
  have h_step_46413 : 0 ≤ Real.log E.P := Real.log_nonneg (by linarith)
  have h_step_1054 : 0 ≤ E.Z := by linarith
  calc ((Fintype.card E.w.D * Fintype.card ι : ℕ) : ℝ) * (r * Real.log E.P)
      = (Fintype.card ι : ℝ) * ((Fintype.card E.w.D : ℝ) * ((r : ℝ) * Real.log E.P)) := by push_cast; ring
    _ ≤ E.Z ^ κ * (E.Z * (E.Z ^ 3 * E.Z)) := by
        gcongr
    _ = E.Z ^ (κ + 5) := by ring

theorem card_le_lem_80 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (b : ι → aux_sym_4209 L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)) (D : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ r))
      (H : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (E.auxDef_6353 r)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.AuxNs2627 m (b i) (q i)) → (∀ i, E.AuxNs421 m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) →
      AuxNs2909 (fun ω => ((fun i : ι => X i ω), (fun i : ι => D i ω), (fun i : ι => H i ω))) →
      aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 b q X)) (E.S.aux_sym_27 (aux_sym_9505 E.w.W (fun ω (i : ι) => D i ω))) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, hST⟩ := AuxNs3964.aux_sym_314 (L := L) (k + κ)
  obtain ⟨c₂, hTS⟩ := AuxNs3964.log_nnreal_le_lem_2 (L := L) (κ + 5)
  refine ⟨max c₁ c₂, ?_⟩
  intro E hE ι _ _ m r b q _ X D H hι hr hb _ _ hU
  haveI : E.w.W.IsDense := Ext.aux_lem_6289 E.w.toExt
  have h_step_20940 : E.AuxNs149 c₁ := hE.mono (le_max_left _ _)
  have h_step_26162 : E.AuxNs149 c₂ := hE.mono (le_max_right _ _)
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have h_step_1054 : (0 : ℝ) < E.Z := by linarith
  have hε : (0 : ℝ) ≤ (E.Z ^ (k + κ))⁻¹ := by positivity
  have h0 : ∀ u : Empty → E.w.W.M.F, aux_sym_4518 Finset.univ u = 0 := fun u => by simp [aux_sym_4518]
  have h_step_15112 : E.S.aux_sym_27 (0 : E.w.W.M.F) = 0 := by
    have h := aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95.aux_lem_22442 (S := E.S) (0 : E.w.W.M.F)
    simp only [aux_sym_2804, dist_self] at h
    exact dist_eq_zero.mp h
  set aux_sym_3495 : aux_sym_1797 → (ι → aux_sym_8728 E.w.D (E.P ^ r)) × (ι → aux_sym_8728 E.w.D (E.auxDef_6353 r)) :=
    fun ω => ((fun i => D i ω), (fun i => H i ω)) with h_step_44809
  obtain ⟨-, h_step_18475, -⟩ := aux_sym_3104.1 hU
  obtain ⟨h_step_32482, -, -⟩ := aux_sym_3104.1 h_step_18475
  set aux_sym_4804 := aux_sym_9505 E.w.W (fun ω (i : ι) => D i ω) with h_step_10328
  have h_step_1376 : aux_sym_34 aux_sym_3495 aux_sym_4804 := (aux_sym_9660 h_step_32482.1).mono (fun o o' h => congrArg Prod.fst h)
  have h_step_14386 : E.AuxNs458 aux_sym_4804 := by
    have ht := hTS E h_step_26162 (ν := Empty) (μ := Unit) m (fun j => j.elim) (fun _ => 1) (fun j => j.elim)
      (fun _ => ι → aux_sym_8728 E.w.D (E.P ^ r)) (fun _ ω i => D i ω) (fun _ => 0) (fun _ => 1)
      (by simp; positivity) (by simp; exact one_le_pow₀ aux_sym_1266) (fun j => j.elim) (fun j => j.elim)
      (fun _ => h_step_32482) (fun _ => log_card_le_lem_17 E κ r hι hr) (fun j => j.elim) (fun _ => le_rfl)
    simp only [one_smul, h0, aux_sym_10020.aux_sym_3680, aux_sym_1256.nnreal_card_eq_of_finset_lem, Finset.card_univ, Fintype.card_unit,
      Nat.cast_one] at ht
    rw [h_step_10328]
    exact ht
  suffices Hyp : ∀ n : ℕ, ∀ {ν' : Type} [Fintype ν'] [DecidableEq ν'] (a' : ν' → aux_sym_4209 L) (q' : ν' → ℕ)
      [∀ i, NeZero (q' i)] (X'' : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q' i)), Fintype.card ν' ≤ n →
      (Fintype.card ν' : ℝ) ≤ E.Z ^ κ → (∀ i, E.AuxNs2627 m (a' i) (q' i)) →
      AuxNs2909 (fun ω => ((fun i => X'' i ω), aux_sym_3495 ω)) →
      aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 a' q' X'')) (E.S.aux_sym_27 aux_sym_4804) ≤ (Fintype.card ν' : ℝ) * (E.Z ^ (k + κ))⁻¹ by
    have h := Hyp _ b q X le_rfl hι hb hU
    have h2 : (Fintype.card ι : ℝ) * (E.Z ^ (k + κ))⁻¹ ≤ E.Z ^ κ * (E.Z ^ (k + κ))⁻¹ :=
      mul_le_mul_of_nonneg_right hι hε
    have h3 : E.Z ^ κ * (E.Z ^ (k + κ))⁻¹ = (E.Z ^ k)⁻¹ := by
      rw [show k + κ = κ + k by ring, pow_add, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ h_step_1054.ne'), one_mul]
    linarith
  intro n
  induction n with
  | zero =>
    intro ν' _ _ a' q' _ X'' hcd _ _ _
    have hc0 : Fintype.card ν' = 0 := Nat.le_zero.mp hcd
    haveI : IsEmpty ν' := Fintype.card_eq_zero_iff.mp hc0
    have hs : E.finsetDef_88 a' q' X'' = 0 := by
      unfold AuxNs3964.finsetDef_88
      simp [aux_sym_4518]
    rw [hs, h_step_15112, hc0, Nat.cast_zero, zero_mul]
    simp only [aux_sym_6129, aux_sym_2804, dist_self]
    rw [dist_comm]
    norm_num
  | succ n ih =>
    intro ν' _ _ a' q' _ X'' hcd hν' hF h_step_20974
    rcases isEmpty_or_nonempty ν' with hem | aux_sym_8036
    · exact ih a' q' X'' (by rw [Fintype.card_eq_zero]; exact Nat.zero_le _) hν' hF h_step_20974
    obtain ⟨x⟩ := aux_sym_8036
    have aux_sym_5952 : E.auxDef_4480 X'' := aux_sym_1069.aux_sym_9113 (E := fun ω i => X'' i ω) (E' := aux_sym_3495) h_step_20974
    have h_step_1963 := aux_ne_lem_216 E m a' q' X'' aux_sym_5952 hF x
    let T' : aux_sym_1797 → (∀ z : {z // z ≠ x}, aux_sym_8728 E.w.D (q' z.1)) × _ := fun ω => ((fun z => X'' z.1 ω), aux_sym_3495 ω)
    have hP : AuxNs2909 (fun ω => (X'' x ω, T' ω)) :=
      aux_sym_1069.aux_lem_17925 h_step_20974 ((Equiv.prodCongr (Equiv.piSplitAt x (fun z => aux_sym_8728 E.w.D (q' z)))
        (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))
    have aux_sym_3777 : AuxNs2909 (fun ω => ((fun z : {z // z ≠ x} => X'' z.1 ω), aux_sym_3495 ω)) :=
      aux_sym_1069.aux_sym_10511 (E := X'' x) (E' := T') hP
    have hJs : E.auxDef_4480 (fun z : {z // z ≠ x} => X'' z.1) :=
      aux_sym_1069.aux_sym_9113 (E := fun ω (z : {z // z ≠ x}) => X'' z.1 ω) (E' := aux_sym_3495) aux_sym_3777
    have hXs : ∀ z : {z // z ≠ x}, AuxNs2909 (X'' z.1) :=
      fun z => ((aux_iff_lem_1763 (E := fun z : {z // z ≠ x} => X'' z.1)).1 hJs).1 z
    have hcard : Fintype.card {z // z ≠ x} + 1 = Fintype.card ν' := by
      rw [← Fintype.card_option]
      exact Fintype.card_congr (Equiv.optionSubtypeNe x)
    have hcs : (Fintype.card {z // z ≠ x} : ℝ) ≤ E.Z ^ κ :=
      le_trans (by exact_mod_cast (by omega : Fintype.card {z // z ≠ x} ≤ Fintype.card ν')) hν'
    have h_step_11902 := ih (fun z : {z // z ≠ x} => a' z.1) (fun z => q' z.1) (fun z => X'' z.1) (by omega) hcs
      (fun z => hF z.1) aux_sym_3777
    have hT : ∀ z, AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m (a' z) :=
      fun z => ⟨(hF z).1, (hF z).2.1, E.g, E.aux_sym_7415, E.fld_2971, (hF z).2.2.2.1⟩
    set aux_sym_5108 := E.finsetDef_88 (fun z : {z // z ≠ x} => a' z.1) (fun z => q' z.1) (fun z => X'' z.1) with h_step_12352
    have h_step_43600 : aux_sym_34 T' aux_sym_5108 :=
      (aux_sym_10207.AuxNs205.aux_lem_6628 hJs _
        (fun z => E.ℛ.aux_sym_3123 (X'' z.1) (hT z.1) (hF z.1).2.2.2.2 (hXs z))
        (fun z => E.ℛ.fix (X'' z.1) (hT z.1) (hF z.1).2.2.2.2 (hXs z))).mono
        (fun o o' h => congrArg Prod.fst h)
    have h_step_20612 : aux_sym_34 T' aux_sym_4804 := h_step_1376.mono (fun o o' h => congrArg Prod.snd h)
    have h_step_16013 : E.AuxNs458 aux_sym_5108 := by
      have ht := hTS E h_step_26162 (μ := Empty) m (fun z : {z // z ≠ x} => a' z.1) (fun z => q' z.1)
        (fun z => X'' z.1) (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun _ => 0)
        (hcs.trans (pow_le_pow_right₀ aux_sym_1266 (by omega))) (by simp; positivity)
        (fun z => hF z.1) hXs (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
      simp only [one_smul, h0, aux_sym_10020.aux_sym_4274] at ht
      rw [h_step_12352]
      unfold AuxNs3964.finsetDef_88
      exact ht
    have hs := hST E h_step_20940 m (q' x) (a' x) (X'' x) T' aux_sym_5108 aux_sym_4804 (hF x) hP h_step_43600 h_step_20612 h_step_16013 h_step_14386
    rw [h_step_1963]
    have h1 : ((Fintype.card {z // z ≠ x} : ℝ) + 1) * (E.Z ^ (k + κ))⁻¹ ≤
        (Fintype.card ν' : ℝ) * (E.Z ^ (k + κ))⁻¹ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard.le) hε
    rw [add_mul, one_mul] at h1
    linarith

end aux_sym_10207.AuxNs3964.MeasureGaloisNs142

end
