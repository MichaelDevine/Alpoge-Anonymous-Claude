module

public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.Measure.MeasureGaloisNumberFieldEq2
public import Proofs.Measure.MeasureGaloisNumberFieldEq
public import Proofs.Measure.MeasureGaloisNumberFieldLe247
public import Proofs.Measure.MeasureGaloisNumberFieldEq104
public import Proofs.Measure.MeasurePrimeFilterLe12
public import Proofs.Finset.NnrealFinsetCardEq5

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs2437
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem of_finset_lem_272 (E : AuxNs3964 L) {Γ : Type} {Z : aux_sym_1797 → Γ} {σ : Type} (s : Finset σ) (u : σ → E.w.W.M.F)
    (hu : ∀ i, aux_sym_34 Z (u i)) : aux_sym_34 Z (aux_sym_4518 s u) := by
  suffices h : ∀ l : List σ, aux_sym_34 Z ((l.map u).foldr (· ⊞₂ ·) 0) from h s.toList
  intro l
  induction l with
  | nil => exact fun g _ => aux_sym_9332 g
  | cons x l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact AuxNs1721.aux_sym_459 (hu x) ih

theorem aux_ne_lem_46 (E : AuxNs3964 L) {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (a : ι → aux_sym_4209 L)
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

theorem log_le_lem_513 (E : AuxNs3964 L) {ι : Type} [Fintype ι] [DecidableEq ι] (κ r : ℕ) (hι : (Fintype.card ι : ℝ) ≤ E.Z ^ κ)
    (hr : (r : ℝ) ≤ E.Z ^ 3) : Real.log (Fintype.card (ι → aux_sym_8728 E.w.D (E.P ^ r))) ≤ E.Z ^ (κ + 5) := by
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

theorem zmod_card_le_lem_16 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (b c : ι → aux_sym_4209 L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)) (D : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ r))
      (H : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (E.auxDef_6353 r)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.AuxNs2627 m (b i) (q i)) → (∀ i, E.AuxNs2627 m (c i) (q i)) →
      (∀ i, E.AuxNs421 m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) →
      AuxNs2909 (fun ω => ((fun i : ι => X i ω), (fun i : ι => D i ω), (fun i : ι => H i ω))) →
      aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 b q (fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ⊞₂ aux_sym_9505 E.w.W (fun ω (i : ι) => D i ω))) (E.S.aux_sym_27 (E.finsetDef_88 c (fun _ => E.top) (fun i => E.zmodDef_105 r (D i) (H i) E.top))) ≤ aux_sym_6129 (E.S.aux_sym_27 (aux_sym_9505 E.w.W (fun ω (i : ι) => D i ω))) (E.S.aux_sym_27 (E.finsetDef_88 c (fun _ => E.top) (fun i => E.zmodDef_105 r (D i) (H i) E.top))) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, hST⟩ := AuxNs3964.aux_sym_314 (L := L) (k + κ)
  obtain ⟨c₂, hTS⟩ := AuxNs3964.log_nnreal_le_lem_2 (L := L) (κ + 5)
  obtain ⟨c₃, h_step_109⟩ := AuxNs6805.aux_lem_21933 (L := L)
  obtain ⟨c₄, h_step_23503⟩ := AuxNs1747.aux_lem_15968 (L := L)
  refine ⟨max (max c₁ c₂) (max c₃ c₄), ?_⟩
  intro E hE ι _ _ m r b c q _ X D H hι hr hb hc h_step_51285 htop hU
  haveI : E.w.W.IsDense := Ext.aux_lem_6289 E.w.toExt
  have h_step_20940 : E.AuxNs149 c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have h_step_26162 : E.AuxNs149 c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have h_step_29921 : E.AuxNs149 c₃ := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have h_step_27359 : E.AuxNs149 c₄ := hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have h_step_1054 : (0 : ℝ) < E.Z := by linarith
  have h_step_10123 : (Fintype.card ι : ℝ) ≤ E.Z ^ (κ + 5) :=
    hι.trans (pow_le_pow_right₀ aux_sym_1266 (by omega))
  have hε : (0 : ℝ) ≤ (E.Z ^ (k + κ))⁻¹ := by positivity
  set aux_sym_3495 : aux_sym_1797 → (ι → aux_sym_8728 E.w.D (E.P ^ r)) × (ι → aux_sym_8728 E.w.D (E.auxDef_6353 r)) :=
    fun ω => ((fun i => D i ω), (fun i => H i ω)) with h_step_44809
  obtain ⟨h_step_45997, h_step_18475, h_step_14480⟩ := aux_sym_3104.1 hU
  obtain ⟨h_step_32482, h_step_43642, h_step_38582⟩ := aux_sym_3104.1 h_step_18475
  have hU' : AuxNs2909 (fun ω => ((fun i => fun j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))), aux_sym_3495 ω)) := by
    let e : ((∀ i, aux_sym_8728 E.w.D (q i)) × (ι → aux_sym_8728 E.w.D (E.P ^ r)) × (ι → aux_sym_8728 E.w.D (E.auxDef_6353 r))) ≃
        ((∀ i, aux_sym_8728 E.w.D (q i)) × (ι → aux_sym_8728 E.w.D (E.P ^ r)) × (ι → aux_sym_8728 E.w.D (E.auxDef_6353 r))) :=
      { toFun := fun p => (fun i j => p.1 i j - (((p.2.1 i j).val : ℕ) : ZMod (q i)), p.2)
        invFun := fun p => (fun i j => p.1 i j + (((p.2.1 i j).val : ℕ) : ZMod (q i)), p.2)
        left_inv := fun p => by simp
        right_inv := fun p => by simp }
    exact aux_sym_1069.aux_lem_17925 hU e
  have h_step_25315 : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have : (r : ℝ) ≤ E.Z ^ 5 := hr.trans (pow_le_pow_right₀ aux_sym_1266 (by norm_num))
    exact_mod_cast this.trans (Nat.le_ceil _)
  have h_step_16104 : ∀ i, AuxNs2909 (E.zmodDef_105 r (D i) (H i) E.top) := by
    intro i
    refine h_step_23503 E h_step_27359 r (D i) (H i) hr (aux_sym_3104.2 ⟨((aux_iff_lem_1763 (E := D)).1 h_step_32482).1 i,
      ((aux_iff_lem_1763 (E := H)).1 h_step_43642).1 i, ?_⟩)
    exact h_step_38582.mono (fun o o' h => congrFun h i) (fun o o' h => congrFun h i)
  have h_step_41831 : ∀ i, E.AuxNs2627 m (c i) E.top := by
    intro i
    obtain ⟨h1, h2, h3, h_step_23016, -⟩ := hc i
    have h_step_2954 : (1 : ℝ) ≤ E.Υ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
    have h_step_23624 : q i ≤ E.top :=
      (Nat.le_mul_of_pos_right (q i) (Nat.pos_of_ne_zero (NeZero.ne E.Υ))).trans (htop i)
    have hq : (q i : ℝ) ≤ E.top := by exact_mod_cast h_step_23624
    obtain ⟨s1, s2, -⟩ := h_step_51285 i
    have h_step_53037 : E.AuxNs421 m r E.top := ⟨s1.trans hq, s2.trans h_step_23624, Or.inr rfl⟩
    exact ⟨h1, h2, h3, h_step_23016, h_step_109 E h_step_29921 m r E.top h1 h3 h2 hr h_step_53037⟩
  have h_step_14040 : ∀ i, AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m (c i) :=
    fun i => ⟨(hc i).1, (hc i).2.1, E.g, E.aux_sym_7415, E.fld_2971, (hc i).2.2.2.1⟩
  set v := E.finsetDef_88 c (fun _ => E.top) (fun i => E.zmodDef_105 r (D i) (H i) E.top) with aux_sym_6589
  have h_step_36046 : aux_sym_34 aux_sym_3495 v := by
    refine of_finset_lem_272 E _ _ fun i => ?_
    refine (E.ℛ.fix _ (h_step_14040 i) (h_step_41831 i).2.2.2.2 (h_step_16104 i)).mono ?_
    intro o o' h
    have hD : D i o = D i o' := congrFun (congrArg Prod.fst h) i
    have hH : H i o = H i o' := congrFun (congrArg Prod.snd h) i
    show E.zmodDef_105 r (D i) (H i) E.top o = E.zmodDef_105 r (D i) (H i) E.top o'
    unfold AuxNs3964.zmodDef_105 AuxNs3964.aux_sym_81
    simp only [AuxNs305.AuxNs1686.algHomDef_175, hD, hH]
  have h_step_37996 : E.AuxNs458 v := by
    have ht := hTS E h_step_26162 (μ := Empty) m c (fun _ => E.top) (fun i => E.zmodDef_105 r (D i) (H i) E.top)
      (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun _ => 0) h_step_10123 (by simp; positivity) h_step_41831 h_step_16104
      (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
    have h0 : ∀ u : Empty → E.w.W.M.F, aux_sym_4518 Finset.univ u = 0 := fun u => by simp [aux_sym_4518]
    simp only [one_smul, h0, aux_sym_10020.aux_sym_4274] at ht
    exact ht
  set aux_sym_4804 := aux_sym_9505 E.w.W (fun ω (i : ι) => D i ω) with h_step_10328
  have h_step_1376 : aux_sym_34 aux_sym_3495 aux_sym_4804 := (aux_sym_9660 h_step_32482.1).mono (fun o o' h => congrArg Prod.fst h)
  have h_step_1885 : AuxNs3846 aux_sym_4804 := aux_lem_13361 h_step_32482.1
  suffices Hyp : ∀ n : ℕ, ∀ {ν' : Type} [Fintype ν'] [DecidableEq ν'] (a' : ν' → aux_sym_4209 L) (q' : ν' → ℕ)
      [∀ i, NeZero (q' i)] (X'' : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q' i)), Fintype.card ν' ≤ n →
      (Fintype.card ν' : ℝ) ≤ E.Z ^ κ → (∀ i, E.AuxNs2627 m (a' i) (q' i)) →
      AuxNs2909 (fun ω => ((fun i => X'' i ω), aux_sym_3495 ω)) →
      aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 a' q' X'' ⊞₂ aux_sym_4804)) (E.S.aux_sym_27 v) ≤
        aux_sym_6129 (E.S.aux_sym_27 aux_sym_4804) (E.S.aux_sym_27 v) + (Fintype.card ν' : ℝ) * (E.Z ^ (k + κ))⁻¹ by
    have h := Hyp _ b q (fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) le_rfl hι hb hU'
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
    have h0 : Fintype.card ν' = 0 := Nat.le_zero.mp hcd
    haveI : IsEmpty ν' := Fintype.card_eq_zero_iff.mp h0
    have hs : E.finsetDef_88 a' q' X'' = 0 := by
      unfold AuxNs3964.finsetDef_88
      simp [aux_sym_4518]
    rw [hs, aux_sym_10020.aux_sym_3680, h0, Nat.cast_zero, zero_mul, add_zero]
  | succ n ih =>
    intro ν' _ _ a' q' _ X'' hcd hν' hF h_step_20974
    rcases isEmpty_or_nonempty ν' with hem | aux_sym_8036
    · exact ih a' q' X'' (by rw [Fintype.card_eq_zero]; exact Nat.zero_le _) hν' hF h_step_20974
    obtain ⟨x⟩ := aux_sym_8036
    have aux_sym_5952 : E.auxDef_4480 X'' := aux_sym_1069.aux_sym_9113 (E := fun ω i => X'' i ω) (E' := aux_sym_3495) h_step_20974
    have h_step_1963 := aux_ne_lem_46 E m a' q' X'' aux_sym_5952 hF x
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
    have h_step_11820 : aux_sym_34 T' v := h_step_36046.mono (fun o o' h => congrArg Prod.snd h)
    have h_step_27892 : AuxNs2909 (X'' x) := ((aux_iff_lem_1763 (E := X'')).1 aux_sym_5952).1 x
    have h_step_21100 : AuxNs3846 (E.ℛ.aux_sym_3555 (a' x) (q' x) (X'' x)) := E.ℛ.aux_sym_3123 (X'' x) (hT x) (hF x).2.2.2.2 h_step_27892
    have h_step_36299 : aux_sym_34 (X'' x) (E.ℛ.aux_sym_3555 (a' x) (q' x) (X'' x)) := E.ℛ.fix (X'' x) (hT x) (hF x).2.2.2.2 h_step_27892
    have h_step_45794 := (dist_eq_lem_62 (aux_sym_3104.1 hP).2.2 h_step_21100 h_step_36299 h_step_43600 h_step_20612).2
    have h_step_16013 : E.AuxNs458 (aux_sym_5108 ⊞₂ aux_sym_4804) := by
      have ht := hTS E h_step_26162 (μ := Unit) m (fun z : {z // z ≠ x} => a' z.1) (fun z => q' z.1)
        (fun z => X'' z.1) (fun _ => ι → aux_sym_8728 E.w.D (E.P ^ r)) (fun _ ω i => D i ω) (fun _ => 1) (fun _ => 1)
        (hcs.trans (pow_le_pow_right₀ aux_sym_1266 (by omega))) (by simp; exact one_le_pow₀ aux_sym_1266)
        (fun z => hF z.1) hXs (fun _ => h_step_32482) (fun _ => log_le_lem_513 E κ r hι hr) (fun _ => le_rfl)
        (fun _ => le_rfl)
      simp only [one_smul, aux_sym_1256.nnreal_card_eq_of_finset_lem, Finset.card_univ, Fintype.card_unit, Nat.cast_one] at ht
      rw [h_step_12352, h_step_10328]
      unfold AuxNs3964.finsetDef_88
      exact ht
    have hs := hST E h_step_20940 m (q' x) (a' x) (X'' x) T' (aux_sym_5108 ⊞₂ aux_sym_4804) v (hF x) hP (AuxNs1721.aux_sym_459 h_step_43600 h_step_20612)
      h_step_11820 h_step_16013 h_step_37996
    rw [h_step_1963, ← h_step_45794]
    have h1 : ((Fintype.card {z // z ≠ x} : ℝ) + 1) * (E.Z ^ (k + κ))⁻¹ ≤
        (Fintype.card ν' : ℝ) * (E.Z ^ (k + κ))⁻¹ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard.le) hε
    rw [add_mul, one_mul] at h1
    linarith

end aux_sym_10207.AuxNs3964.AuxNs2437

end
