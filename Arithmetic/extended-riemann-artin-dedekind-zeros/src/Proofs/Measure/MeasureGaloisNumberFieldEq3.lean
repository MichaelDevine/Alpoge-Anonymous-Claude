module

public import Proofs.Measure.MeasureGaloisNumberField26
public import Proofs.Measure.MeasurableMeasureGalois6
public import Proofs.Measure.MeasureGaloisNumberFieldEq2
public import Proofs.Measure.MeasureGaloisNumberFieldEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs6805
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_eq_lem_1682 {X : Type*} [MetricSpace X] [aux_sym_10020 X] (x y : X) : aux_sym_6129 x y = aux_sym_6129 y x := by
  unfold aux_sym_6129
  rw [dist_comm]
  ring

theorem aux_eq_zero_lem_911 (E : AuxNs3964 L) : E.aux_sym_205 0 = 0 := by
  funext τ k μ
  simp [AuxNs3964.aux_sym_205]

theorem aux_lem_11713 (E : AuxNs3964 L) {m r i : ℕ} {G : ℕ → AuxNs2220 L} (hG : E.AuxNs232 m r G) (hi : i ≤ r) :
    E.AuxNs423 m i (G i) :=
  ⟨G, ⟨hG.1, fun j hj => hG.2.1 j (lt_of_lt_of_le hj hi), fun j hj => hG.2.2 j (le_trans hj hi)⟩, rfl⟩

theorem aux_ne_lem_67 (E : AuxNs3964 L) {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (a : ι → aux_sym_4209 L)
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

theorem card_le_lem_168 : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → aux_sym_4209 L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.AuxNs2627 m (a i) (q i)) →
      (∀ i, AuxNs2909 (X i)) → E.AuxNs458 (E.finsetDef_88 a q X) := by
  intro κ
  obtain ⟨c, h⟩ := AuxNs3964.log_nnreal_le_lem_2 (L := L) κ
  refine ⟨c, ?_⟩
  intro E hE ν _ _ m a q _ X hν ha hX
  have aux_sym_5944 : (0 : ℝ) ≤ E.Z ^ κ := pow_nonneg (le_trans (by norm_num) E.aux_sym_5516) κ
  have ht := h E hE (μ := Empty) m a q X (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun _ => 0) hν
    (by simpa using aux_sym_5944) ha hX (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
  have h0 : ∀ u : Empty → E.w.W.M.F, aux_sym_4518 Finset.univ u = 0 := fun u => by simp [aux_sym_4518]
  simp only [one_smul, h0, aux_sym_10020.aux_sym_4274] at ht
  exact ht

theorem card_eq_zero_lem_5 (hH : AuxNs305.expNnrealDef_4 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → AuxNs2220 L) (t : ι → ℕ × ℕ)
      (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, aux_sym_1797 → aux_sym_8728 E.w.D (q z)) (x : ι),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → AuxNs1802 E m r₁ r₂ F F' → AuxNs2209 E m r₁ r₂ t q → E.auxDef_4480 X →
      ((t x).1 = 0 ∨ (t x).2 = 0) →
      E.auxDef_846 F F' t q X ≤
        E.auxDef_846 F F' (fun z : {z // z ≠ x} => t z.1) (fun z => q z.1) (fun z => X z.1) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h_step_13266⟩ := AuxNs3964.aux_sym_314 (L := L) k
  obtain ⟨c₂, h_step_55425⟩ := card_le_lem_168 (L := L) κ
  refine ⟨max c₁ c₂, ?_⟩
  intro E hE ι _ _ m r₁ r₂ F F' t q _ X x hcard hS hP aux_sym_5952 hx
  have h_step_20940 : E.AuxNs149 c₁ := hE.mono (le_max_left _ _)
  have h_step_26162 : E.AuxNs149 c₂ := hE.mono (le_max_right _ _)
  have h_step_34073 : ∀ {G : ℕ → AuxNs2220 L} {r i : ℕ}, E.AuxNs232 m r G → i ≤ r → ∀ z, E.AuxNs2627 m (E.aux_sym_205 (G i)) (q z) :=
    fun hG hi z => ⟨hS.1, hS.2.2.1, hS.2.1, AuxNs1137.aux_lem_30752 E (aux_lem_11713 E hG hi), hP.2.2 z⟩
  have ha : ∀ z, E.AuxNs2627 m (E.aux_sym_205 (F (t z).1)) (q z) := fun z => h_step_34073 hS.2.2.2.2.1 (hP.1 z).1 z
  have hb : ∀ z, E.AuxNs2627 m (E.aux_sym_205 (F' (t z).2)) (q z) := fun z => h_step_34073 hS.2.2.2.2.2.1 (hP.1 z).2 z
  let T' : aux_sym_1797 → ∀ z : {z // z ≠ x}, aux_sym_8728 E.w.D (q z.1) := fun ω z => X z.1 ω
  have h_step_14264 : AuxNs2909 (fun ω => (X x ω, T' ω)) :=
    aux_sym_1069.aux_lem_17925 aux_sym_5952 (Equiv.piSplitAt x (fun z => aux_sym_8728 E.w.D (q z)))
  have hJs : E.auxDef_4480 (fun z : {z // z ≠ x} => X z.1) := aux_sym_1069.aux_sym_10511 (E := X x) (E' := T') h_step_14264
  have hXs : ∀ z : {z // z ≠ x}, AuxNs2909 (X z.1) :=
    fun z => ((aux_iff_lem_1763 (E := fun z : {z // z ≠ x} => X z.1)).1 hJs).1 z
  have hcs : (Fintype.card {z // z ≠ x} : ℝ) ≤ E.Z ^ κ :=
    le_trans (by exact_mod_cast Fintype.card_subtype_le _) hcard
  have hfix : ∀ a : ι → aux_sym_4209 L, (∀ z, E.AuxNs2627 m (a z) (q z)) →
      aux_sym_34 T' (E.finsetDef_88 (fun z : {z // z ≠ x} => a z.1) (fun z => q z.1) (fun z => X z.1)) := fun a ha' =>
    aux_sym_10207.AuxNs205.aux_lem_6628 hJs _
      (fun z => E.ℛ.aux_sym_3123 (X z.1) ⟨(ha' z.1).1, (ha' z.1).2.1, E.g, E.aux_sym_7415, E.fld_2971, (ha' z.1).2.2.2.1⟩
        (ha' z.1).2.2.2.2 (hXs z))
      (fun z => E.ℛ.fix (X z.1) ⟨(ha' z.1).1, (ha' z.1).2.1, E.g, E.aux_sym_7415, E.fld_2971, (ha' z.1).2.2.2.1⟩
        (ha' z.1).2.2.2.2 (hXs z))
  have aux_sym_1552 : ∀ a : ι → aux_sym_4209 L, (∀ z, E.AuxNs2627 m (a z) (q z)) →
      E.AuxNs458 (E.finsetDef_88 (fun z : {z // z ≠ x} => a z.1) (fun z => q z.1) (fun z => X z.1)) :=
    fun a ha' => h_step_55425 E h_step_26162 m _ _ _ hcs (fun z => ha' z.1) hXs
  let a₁ : ι → aux_sym_4209 L := fun z => E.aux_sym_205 (F (t z).1)
  let b₁ : ι → aux_sym_4209 L := fun z => E.aux_sym_205 (F' (t z).2)
  unfold AuxNs3964.auxDef_846
  rw [aux_ne_lem_67 E m a₁ q X aux_sym_5952 ha x, aux_ne_lem_67 E m b₁ q X aux_sym_5952 hb x]
  rcases hx with h1 | h2
  · have h0 : E.ℛ.aux_sym_3555 (E.aux_sym_205 (F (t x).1)) (q x) (X x) = 0 := by
      rw [h1, hS.2.2.2.2.1.1, aux_eq_zero_lem_911, E.ℛ.zero]
    rw [h0, aux_sym_10020.aux_sym_3680, aux_eq_lem_1682]
    refine (h_step_13266 E h_step_20940 m (q x) (E.aux_sym_205 (F' (t x).2)) (X x) T' _ _ (hb x) h_step_14264 (hfix b₁ hb) (hfix a₁ ha)
      (aux_sym_1552 b₁ hb) (aux_sym_1552 a₁ ha)).trans (le_of_eq ?_)
    rw [aux_eq_lem_1682]
  · have h0 : E.ℛ.aux_sym_3555 (E.aux_sym_205 (F' (t x).2)) (q x) (X x) = 0 := by
      rw [h2, hS.2.2.2.2.2.1.1, aux_eq_zero_lem_911, E.ℛ.zero]
    rw [h0, aux_sym_10020.aux_sym_3680]
    exact h_step_13266 E h_step_20940 m (q x) (E.aux_sym_205 (F (t x).1)) (X x) T' _ _ (ha x) h_step_14264 (hfix a₁ ha) (hfix b₁ hb)
      (aux_sym_1552 a₁ ha) (aux_sym_1552 b₁ hb)

end aux_sym_10207.AuxNs3964.AuxNs6805

end
