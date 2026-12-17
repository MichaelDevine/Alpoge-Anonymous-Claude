module
public import Proofs.Measure.MeasureGaloisNumberField143
public import Proofs.Measure.MeasureGaloisNumberFieldLt2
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
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace MeasureGaloisNs137

theorem of_finset_lem_272 (E : AuxNs3964 L) {Γ : Type} {Z : aux_sym_1797 → Γ} {σ : Type} (s : Finset σ) (u : σ → E.w.W.M.F)
    (hu : ∀ i, aux_sym_34 Z (u i)) : aux_sym_34 Z (aux_sym_4518 s u) := by
  suffices h : ∀ l : List σ, aux_sym_34 Z ((l.map u).foldr (· ⊞₂ ·) 0) from h s.toList
  intro l
  induction l with
  | nil => exact fun g _ => aux_sym_9332 g
  | cons x l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact AuxNs1721.aux_sym_459 (hu x) ih

end MeasureGaloisNs137

namespace MeasureGaloisNs137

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

end MeasureGaloisNs137

namespace AuxNs4475

theorem matrix_det_eq_zero_lem : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (a c : ι → aux_sym_4209 L) (s : aux_sym_4209 L) (G : Matrix ι ι ℤ)
      (aux_sym_4611 h_step_55642 : ι → ℕ) [∀ i, NeZero (aux_sym_4611 i)] [∀ i, NeZero (h_step_55642 i)]
      (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (aux_sym_4611 i)) (D : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (h_step_55642 i)) (H : ι → aux_sym_1797 → aux_sym_8728 E.w.D (E.auxDef_6353 r)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i j, G i j = 0 ∨ G i j = 1) → G.det = 1 →
      (∀ i, E.AuxNs2627 m (a i) (aux_sym_4611 i)) → (∀ i, E.AuxNs2627 m s (h_step_55642 i)) → (∀ i, E.AuxNs2627 m (c i) E.top) →
      (∀ i, E.P ^ r ∣ aux_sym_4611 i) → (∀ i, E.P ^ r ∣ h_step_55642 i) → (∀ i, h_step_55642 i * E.Υ ≤ aux_sym_4611 i) → (∀ i, aux_sym_4611 i * E.Υ ≤ E.top) →
      AuxNs2909 (fun ω => ((fun i => X i ω), ((fun i => D i ω), (fun i => H i ω)))) →
      aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 a aux_sym_4611 (fun i => aux_sym_840 (X i) (D i)) ⊞₂ E.finsetDef_88 (fun _ => s) h_step_55642 D)) (E.S.aux_sym_27 (E.finsetDef_88 c (fun _ => E.top) (aux_sym_1173 E G r D H))) ≤
        aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 (fun _ => s) h_step_55642 D)) (E.S.aux_sym_27 (E.finsetDef_88 c (fun _ => E.top) (aux_sym_1173 E G r D H))) +
          (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, hST⟩ := AuxNs3964.aux_sym_314 (L := L) (k + κ)
  obtain ⟨c₂, hTS⟩ := AuxNs3964.log_nnreal_le_lem_2 (L := L) (κ + 1)
  refine ⟨max c₁ c₂, ?_⟩
  intro E hE ι _ _ m r a c s G aux_sym_4611 h_step_55642 _ _ X D H hι hr _ aux_sym_6395 ha hs hc _ h_step_49761 _ _ hU
  haveI : E.w.W.IsDense := Ext.aux_lem_6289 E.w.toExt
  have h_step_20940 : E.AuxNs149 c₁ := hE.mono (le_max_left _ _)
  have h_step_26162 : E.AuxNs149 c₂ := hE.mono (le_max_right _ _)
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have h_step_1054 : (0 : ℝ) < E.Z := by linarith
  have h_step_10123 : (Fintype.card ι : ℝ) ≤ E.Z ^ (κ + 1) :=
    hι.trans (pow_le_pow_right₀ aux_sym_1266 (by omega))
  have hε : (0 : ℝ) ≤ (E.Z ^ (k + κ))⁻¹ := by positivity
  set aux_sym_3495 : aux_sym_1797 → (∀ i, aux_sym_8728 E.w.D (h_step_55642 i)) × (ι → aux_sym_8728 E.w.D (E.auxDef_6353 r)) :=
    fun ω => ((fun i => D i ω), (fun i => H i ω)) with h_step_44809
  obtain ⟨_, h_step_18475, _⟩ := aux_sym_3104.1 hU
  obtain ⟨h_step_32482, _, _⟩ := aux_sym_3104.1 h_step_18475
  have h_step_44711 : ∀ i, AuxNs2909 (D i) := fun i => ((aux_iff_lem_1763 (E := D)).1 h_step_32482).1 i
  have hU' : AuxNs2909 (fun ω => ((fun i => aux_sym_840 (X i) (D i) ω), aux_sym_3495 ω)) := by
    let e : ((∀ i, aux_sym_8728 E.w.D (aux_sym_4611 i)) × (∀ i, aux_sym_8728 E.w.D (h_step_55642 i)) × (ι → aux_sym_8728 E.w.D (E.auxDef_6353 r))) ≃
        ((∀ i, aux_sym_8728 E.w.D (aux_sym_4611 i)) × (∀ i, aux_sym_8728 E.w.D (h_step_55642 i)) × (ι → aux_sym_8728 E.w.D (E.auxDef_6353 r))) :=
      { toFun := fun p => (fun i j => p.1 i j - (((p.2.1 i j).val : ℕ) : ZMod (aux_sym_4611 i)), p.2)
        invFun := fun p => (fun i j => p.1 i j + (((p.2.1 i j).val : ℕ) : ZMod (aux_sym_4611 i)), p.2)
        left_inv := fun p => by simp
        right_inv := fun p => by simp }
    exact aux_sym_1069.aux_lem_17925 hU e
  have h_step_25315 : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have : (r : ℝ) ≤ E.Z ^ 5 := hr.trans (pow_le_pow_right₀ aux_sym_1266 (by norm_num))
    exact_mod_cast this.trans (Nat.le_ceil _)
  have h_step_8996 : E.auxDef_4480 (aux_sym_1173 E G r D H) := MeasureGaloisNs191.of_matrix_det_lem_15 E G r D H h_step_25315 h_step_49761 aux_sym_6395 h_step_18475
  have h_step_16104 : ∀ i, AuxNs2909 (aux_sym_1173 E G r D H i) := fun i => ((aux_iff_lem_1763 (E := aux_sym_1173 E G r D H)).1 h_step_8996).1 i
  have h_step_14040 : ∀ i, AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m (c i) :=
    fun i => ⟨(hc i).1, (hc i).2.1, E.g, E.aux_sym_7415, E.fld_2971, (hc i).2.2.2.1⟩
  have h_step_53037 : ∀ i, AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m s :=
    fun i => ⟨(hs i).1, (hs i).2.1, E.g, E.aux_sym_7415, E.fld_2971, (hs i).2.2.2.1⟩
  set v := E.finsetDef_88 c (fun _ => E.top) (aux_sym_1173 E G r D H) with aux_sym_6589
  have h_step_36046 : aux_sym_34 aux_sym_3495 v := by
    refine MeasureGaloisNs137.of_finset_lem_272 E _ _ fun i => ?_
    refine (E.ℛ.fix _ (h_step_14040 i) (hc i).2.2.2.2 (h_step_16104 i)).mono ?_
    intro o o' h
    have hD : ∀ j, D j o = D j o' := fun j => congrFun (congrArg Prod.fst h) j
    have hH : ∀ j, H j o = H j o' := fun j => congrFun (congrArg Prod.snd h) j
    show aux_sym_1173 E G r D H i o = aux_sym_1173 E G r D H i o'
    unfold aux_sym_1173 AuxNs3964.matrixSumDef_18 AuxNs3964.aux_sym_81
    simp only [AuxNs305.AuxNs1686.algHomDef_175, hD, hH]
  have h_step_37996 : E.AuxNs458 v := by
    have ht := hTS E h_step_26162 (μ := Empty) m c (fun _ => E.top) (aux_sym_1173 E G r D H)
      (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun _ => 0) h_step_10123 (by simp; positivity) hc h_step_16104
      (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
    have h0 : ∀ u : Empty → E.w.W.M.F, aux_sym_4518 Finset.univ u = 0 := fun u => by simp [aux_sym_4518]
    simp only [one_smul, h0, aux_sym_10020.aux_sym_4274] at ht
    exact ht
  set B := E.finsetDef_88 (fun _ => s) h_step_55642 D with hB
  have h_step_48625 : aux_sym_34 aux_sym_3495 B :=
    MeasureGaloisNs137.of_finset_lem_272 E _ _ fun i =>
      (E.ℛ.fix (D i) (h_step_53037 i) (hs i).2.2.2.2 (h_step_44711 i)).mono (fun o o' h => congrFun (congrArg Prod.fst h) i)
  suffices Hyp : ∀ n : ℕ, ∀ {ν' : Type} [Fintype ν'] [DecidableEq ν'] (a' : ν' → aux_sym_4209 L) (q' : ν' → ℕ)
      [∀ i, NeZero (q' i)] (X'' : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q' i)), Fintype.card ν' ≤ n →
      (Fintype.card ν' : ℝ) ≤ E.Z ^ κ → (∀ i, E.AuxNs2627 m (a' i) (q' i)) →
      AuxNs2909 (fun ω => ((fun i => X'' i ω), aux_sym_3495 ω)) →
      aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 a' q' X'' ⊞₂ B)) (E.S.aux_sym_27 v) ≤
        aux_sym_6129 (E.S.aux_sym_27 B) (E.S.aux_sym_27 v) + (Fintype.card ν' : ℝ) * (E.Z ^ (k + κ))⁻¹ by
    have h := Hyp _ a aux_sym_4611 (fun i => aux_sym_840 (X i) (D i)) le_rfl hι ha hU'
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
    have hs0 : E.finsetDef_88 a' q' X'' = 0 := by
      unfold AuxNs3964.finsetDef_88
      simp [aux_sym_4518]
    rw [hs0, aux_sym_10020.aux_sym_3680, h0, Nat.cast_zero, zero_mul, add_zero]
  | succ n ih =>
    intro ν' _ _ a' q' _ X'' hcd hν' hF h_step_20974
    rcases isEmpty_or_nonempty ν' with hem | aux_sym_8036
    · exact ih a' q' X'' (by rw [Fintype.card_eq_zero]; exact Nat.zero_le _) hν' hF h_step_20974
    obtain ⟨x⟩ := aux_sym_8036
    have aux_sym_5952 : E.auxDef_4480 X'' := aux_sym_1069.aux_sym_9113 (E := fun ω i => X'' i ω) (E' := aux_sym_3495) h_step_20974
    have h_step_1963 := MeasureGaloisNs137.aux_ne_lem_216 E m a' q' X'' aux_sym_5952 hF x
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
    have h_step_34098 : aux_sym_34 T' B := h_step_48625.mono (fun o o' h => congrArg Prod.snd h)
    have h_step_11820 : aux_sym_34 T' v := h_step_36046.mono (fun o o' h => congrArg Prod.snd h)
    have h_step_27892 : AuxNs2909 (X'' x) := ((aux_iff_lem_1763 (E := X'')).1 aux_sym_5952).1 x
    have h_step_21100 : AuxNs3846 (E.ℛ.aux_sym_3555 (a' x) (q' x) (X'' x)) := E.ℛ.aux_sym_3123 (X'' x) (hT x) (hF x).2.2.2.2 h_step_27892
    have h_step_36299 : aux_sym_34 (X'' x) (E.ℛ.aux_sym_3555 (a' x) (q' x) (X'' x)) := E.ℛ.fix (X'' x) (hT x) (hF x).2.2.2.2 h_step_27892
    have h_step_45794 := (dist_eq_lem_62 (aux_sym_3104.1 hP).2.2 h_step_21100 h_step_36299 h_step_43600 h_step_34098).2
    have h_step_16013 : E.AuxNs458 (aux_sym_5108 ⊞₂ B) := by
      let Q : {z // z ≠ x} ⊕ ι → ℕ := Sum.elim (fun z => q' z.1) h_step_55642
      let A : {z // z ≠ x} ⊕ ι → aux_sym_4209 L := Sum.elim (fun z => a' z.1) (fun _ => s)
      haveI hQ : ∀ i, NeZero (Q i) := fun i => match i with
        | .inl z => (inferInstance : NeZero (q' z.1))
        | .inr i => (inferInstance : NeZero (h_step_55642 i))
      let aux_sym_2741 : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (Q i) := fun i =>
        Sum.rec (motive := fun i => aux_sym_1797 → aux_sym_8728 E.w.D (Q i)) (fun z => X'' z.1) (fun i => D i) i
      have hAD : AuxNs2909 (fun ω => ((fun z : {z // z ≠ x} => X'' z.1 ω), (fun i => D i ω))) := by
        have h1 := aux_sym_1069.aux_lem_17925 aux_sym_3777 (Equiv.prodAssoc _ _ _).symm
        exact aux_sym_1069.aux_sym_9113 (E := fun ω => ((fun z : {z // z ≠ x} => X'' z.1 ω), (fun i => D i ω)))
          (E' := fun ω (i : ι) => H i ω) h1
      have h_step_23792 : AuxNs2909 (fun o i => aux_sym_2741 i o) := by
        have h := aux_sym_1069.aux_lem_17925 hAD (Equiv.sumPiEquivProdPi (fun i => aux_sym_8728 E.w.D (Q i))).symm
        convert h using 1
        funext o i
        cases i <;> rfl
      have h_step_51202 : ∀ i, AuxNs2909 (aux_sym_2741 i) := fun i => ((aux_iff_lem_1763 (E := aux_sym_2741)).1 h_step_23792).1 i
      have hFs : ∀ i, E.AuxNs2627 m (A i) (Q i) := by
        rintro (z | i)
        · exact hF z.1
        · exact hs i
      have hTs : ∀ i, AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m (A i) :=
        fun i => ⟨(hFs i).1, (hFs i).2.1, E.g, E.aux_sym_7415, E.fld_2971, (hFs i).2.2.2.1⟩
      have h_step_18367 : ∀ i, AuxNs3846 (E.ℛ.aux_sym_3555 (A i) (Q i) (aux_sym_2741 i)) :=
        fun i => E.ℛ.aux_sym_3123 (aux_sym_2741 i) (hTs i) (hFs i).2.2.2.2 (h_step_51202 i)
      have aux_sym_8175 : ∀ i, aux_sym_34 (aux_sym_2741 i) (E.ℛ.aux_sym_3555 (A i) (Q i) (aux_sym_2741 i)) :=
        fun i => E.ℛ.fix (aux_sym_2741 i) (hTs i) (hFs i).2.2.2.2 (h_step_51202 i)
      have hsplit := aux_sym_10207.AuxNs205.finset_eq_lem_83 h_step_23792 (fun i => E.ℛ.aux_sym_3555 (A i) (Q i) (aux_sym_2741 i)) h_step_18367 aux_sym_8175
      have aux_sym_514 : (Fintype.card ({z // z ≠ x} ⊕ ι) : ℝ) ≤ E.Z ^ (κ + 1) := by
        rw [Fintype.card_sum, Nat.cast_add, pow_succ]
        have hZ2 : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
        have h2 : 2 * E.Z ^ κ ≤ E.Z ^ κ * E.Z := by nlinarith [pow_pos h_step_1054 κ]
        linarith
      have ht := hTS E h_step_26162 (μ := Empty) m A Q aux_sym_2741 (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun _ => 0)
        aux_sym_514 (by simp; positivity) hFs h_step_51202 (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
      have h0 : ∀ u : Empty → E.w.W.M.F, aux_sym_4518 Finset.univ u = 0 := fun u => by simp [aux_sym_4518]
      have ht' : E.AuxNs458 (aux_sym_4518 Finset.univ fun i => E.ℛ.aux_sym_3555 (A i) (Q i) (aux_sym_2741 i)) := by
        simpa only [one_smul, h0, aux_sym_10020.aux_sym_4274] using ht
      rw [hsplit] at ht'
      rw [h_step_12352, hB]
      unfold AuxNs3964.finsetDef_88
      exact ht'
    have hs1 := hST E h_step_20940 m (q' x) (a' x) (X'' x) T' (aux_sym_5108 ⊞₂ B) v (hF x) hP (AuxNs1721.aux_sym_459 h_step_43600 h_step_34098)
      h_step_11820 h_step_16013 h_step_37996
    rw [h_step_1963, ← h_step_45794]
    have h1 : ((Fintype.card {z // z ≠ x} : ℝ) + 1) * (E.Z ^ (k + κ))⁻¹ ≤
        (Fintype.card ν' : ℝ) * (E.Z ^ (k + κ))⁻¹ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard.le) hε
    rw [add_mul, one_mul] at h1
    linarith

end AuxNs4475

end aux_sym_10207.AuxNs3964

end
