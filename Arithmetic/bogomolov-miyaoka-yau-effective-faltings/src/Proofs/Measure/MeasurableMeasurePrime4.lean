module

public import Proofs.Measure.MeasurableMeasureMvpolyEq

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs4360
open aux_sym_3844 AuxStruct26

section Fixed
variable {Ω L : Type} [MeasurableSpace Ω] [aux_sym_7861 L] {C : AuxNs3234 Ω L} {g : L ≃o L}
variable (C g) in
def AuxNs5938 (E : Set Ω) : Prop := MeasurableSet E ∧ g (C.cell E) = C.cell E
theorem AuxNs5938.aux_lem_4 {E F : Set Ω} (hE : AuxNs5938 C g E) (hF : AuxNs5938 C g F) : AuxNs5938 C g (E ∩ F) :=
  ⟨hE.1.inter hF.1, by rw [C.measurable_fld_2 E F hE.1 hF.1, g.map_inf, hE.2, hF.2]⟩
theorem AuxNs5938.aux_lem_9 {E F : Set Ω} (hE : AuxNs5938 C g E) (hF : AuxNs5938 C g F) : AuxNs5938 C g (E ∪ F) :=
  ⟨hE.1.union hF.1, by rw [C.measurable_fld_5 E F hE.1 hF.1, g.map_sup, hE.2, hF.2]⟩
theorem AuxNs5938.i_inter_lem {B : Type} [Fintype B] {E : B → Set Ω} (h : ∀ β, AuxNs5938 C g (E β)) : AuxNs5938 C g (⋂ β, E β) := by
  rw [← Set.iInf_eq_iInter, ← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction ⟨.univ, by rw [Set.top_eq_univ, C.fld_1812, g.map_top]⟩ (fun _ a _ b => a.aux_lem_4 b)
    fun β _ => h β
theorem AuxNs5938.aux_lem_22 {B : Type} [Fintype B] {E : B → Set Ω} (h : ∀ β, AuxNs5938 C g (E β)) : AuxNs5938 C g (⋃ β, E β) := by
  rw [← Set.iSup_eq_iUnion, ← Finset.sup_univ_eq_iSup]
  exact Finset.sup_induction ⟨.empty, by rw [Set.bot_eq_empty, C.aux_eq_lem_8136, g.map_bot]⟩ (fun _ a _ b => a.aux_lem_9 b)
    fun β _ => h β
end Fixed

section h_step_4445
variable {B : Type} [Fintype B] [DecidableEq B]
theorem aux_eq_lem_14855 (β : B) (ω : AuxNs34 B) : aux_sym_378 (Pi.single β 1) (Pi.single β 1) ω = aux_sym_4028 ω β := by
  rw [aux_sym_378, Finset.sum_eq_single β (fun β' _ h => by simp [h]) (by simp)]
  simp [aux_sym_4028]
theorem aux_eq_lem_8945 (β : B) (ω : AuxNs34 B) : aux_sym_378 0 (Pi.single β 1) ω = (ω β).2 := by
  rw [aux_sym_378, Finset.sum_eq_single β (fun β' _ h => by simp [h]) (by simp)]
  simp
omit [DecidableEq B] in
theorem sum_eq_of_nnreal_lem_22 (t : B → ℝ≥0) (ω : AuxNs34 B) : aux_sym_378 0 t ω = ∑ β, t β * (ω β).2 := by simp [aux_sym_378]
omit [DecidableEq B] in
theorem sum_eq_of_nnreal_lem_25 (s : B → ℝ≥0) (ω : AuxNs34 B) : aux_sym_378 s 0 ω = ∑ β, s β * (ω β).1 := by simp [aux_sym_378]

variable {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : aux_sym_3844.{0} (aux_sym_7328 p)} {κ : ℝ} (X : AuxStruct92 p Ω j κ) (P : aux_sym_5591)

theorem aux_lem_16621 (z : B → ℤ) : ∃ g : Ω.Sub Unit ≃o Ω.Sub Unit, (∀ S, aux_sym_6360 (g S) = aux_sym_6360 S) ∧
    (∀ s t c, g (X.Y 0 s t c) = X.Y z s t c) ∧ g (X.M P) = X.M P ∧ g (X.AuxStruct4 P) = X.AuxStruct4 P := by
  obtain ⟨g, len, hg⟩ := X.move z
  have level : ∀ s t c, s ≤ t → AuxNs5938 X.C g {ω | c ≤ aux_sym_378 s t ω} := fun s t c h =>
    ⟨measurable_le_of_nnreal_lem_2 s t c, by rw [← X.aux_sym_6181, hg, X.fix z s t c h]⟩
  have v : ∀ β c, AuxNs5938 X.C g {ω | c ≤ aux_sym_4028 ω β} := fun β c => by
    simpa only [aux_eq_lem_14855] using level (Pi.single β 1) (Pi.single β 1) c le_rfl
  have x : ∀ β, AuxNs5938 X.C g {ω | 0 ≤ (ω β).2} := fun β => by
    simpa only [aux_eq_lem_8945] using level 0 (Pi.single β 1) 0 zero_le
  have sum : AuxNs5938 X.C g {ω | P.N ≤ ∑ β, (ω β).2} := by
    simpa [sum_eq_of_nnreal_lem_22] using level 0 1 P.N zero_le
  have M : AuxNs5938 X.C g P.aux_sym_2331 := by
    rw [aux_sym_5591.aux_sym_2331, Set.ofPred_forall]
    exact .i_inter_lem fun β => (v β P.A).aux_lem_4 (x β)
  have out : AuxNs5938 X.C g {ω | ∃ β, P.A + P.Δ ≤ aux_sym_4028 ω β} := by
    rw [Set.ofPred_exists]
    exact .aux_lem_22 fun β => v β _
  exact ⟨g, len, hg, M.2, (M.aux_lem_4 (out.aux_lem_9 sum)).2⟩

theorem aux_eq_lem_9703 {E : Set (AuxNs34 B)} (hE : MeasurableSet E) : aux_sym_6360 (X.C.cell E) = (aux_sym_8265 j κ).real E := by
  rw [← X.law]
  exact X.C.measurable_fld_7 E hE

theorem le_of_nnreal_lem_184 (s t : B → ℝ≥0) (c : ℝ) :
    aux_sym_6360 (X.M P ⊓ X.Y 0 s t c ⊔ X.AuxStruct4 P) = (aux_sym_8265 j κ).real (P.aux_sym_2331 ∩ {ω | c ≤ aux_sym_378 s t ω} ∪ P.aux_sym_2339) := by
  have inter := P.measurable_lem_72.inter (measurable_le_of_nnreal_lem_2 s t c)
  rw [← aux_eq_lem_9703 X (inter.union P.measurable_lem_41), X.C.measurable_fld_5 _ _ inter P.measurable_lem_41,
    X.C.measurable_fld_2 _ _ P.measurable_lem_72 (measurable_le_of_nnreal_lem_2 s t c), X.aux_sym_6181]
  rfl

theorem le_of_nnreal_lem_19 (z : B → ℤ) (s t : B → ℝ≥0) (c : ℝ) :
    aux_sym_6360 (X.M P ⊓ X.Y z s t c ⊔ X.AuxStruct4 P) = (aux_sym_8265 j κ).real (P.aux_sym_2331 ∩ {ω | c ≤ aux_sym_378 s t ω} ∪ P.aux_sym_2339) := by
  obtain ⟨g, len, hg, hM, hO⟩ := aux_lem_16621 X P z
  rw [← le_of_nnreal_lem_184 X, ← len (X.M P ⊓ X.Y 0 s t c ⊔ X.AuxStruct4 P), g.map_sup, g.map_inf, hg, hM, hO]

omit [DecidableEq B] in
theorem sum_le_lem_396 {ω : AuxNs34 B} (h : ω ∈ P.aux_sym_2331) (h' : ω ∉ P.aux_sym_2339) :
    ω ∈ P.auxDef_3263 ∧ (∀ β, 0 ≤ (ω β).2) ∧ ∑ β, (ω β).2 < P.N := by
  refine ⟨fun β => ⟨(h β).1, not_le.1 fun le => h' ⟨h, .inl ⟨β, le⟩⟩⟩, fun β => (h β).2,
    not_le.1 fun le => h' ⟨h, .inr le⟩⟩

theorem card_le_of_finset_lem_27 (hΔ : 0 ≤ P.Δ) (z : B → ℤ) (T : Finset B) (θ : ℝ) :
    aux_sym_6360 (X.M P ⊓ X.Y z (aux_sym_4076 T) 0 (T.card * P.A - θ) ⊔ X.AuxStruct4 P) - aux_sym_6360 (X.AuxStruct4 P) ≤
      (aux_sym_8265 j κ).real (P.auxDef_858 (aux_sym_8954 (fun β => aux_sym_4076 T β) (θ + Fintype.card B * P.Δ) P.N)) := by
  rw [le_of_nnreal_lem_19, AuxStruct92.AuxStruct4, aux_eq_lem_9703 X P.measurable_lem_41, sub_le_iff_le_add]
  refine le_trans (measureReal_mono fun ω hω => ?_) (measureReal_union_le _ _)
  by_cases out : ω ∈ P.aux_sym_2339
  · exact .inr out
  obtain ⟨hM, hω⟩ := hω.resolve_right out
  obtain ⟨box, pos, lt⟩ := sum_le_lem_396 P hM out
  refine .inl ⟨box, pos, lt, ?_⟩
  rw [Set.mem_ofPred_eq, sum_eq_of_nnreal_lem_25, sum_eq_of_finset_lem_158] at hω
  have aux_sym_805 := Finset.sum_le_sum fun β (_ : β ∈ T) => (box β).2.le
  have card : (T.card : ℝ) * P.Δ ≤ Fintype.card B * P.Δ :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_univ _)) hΔ
  simp only [aux_sym_4028, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at aux_sym_805
  rw [sum_eq_of_finset_lem_158]
  linarith

theorem le_of_nnreal_lem_167 (t : B → ℝ≥0) (γ : ℝ) : aux_sym_6360 (X.M P ⊓ X.Y 0 0 t γ ⊔ X.AuxStruct4 P) - aux_sym_6360 (X.AuxStruct4 P) ≤
    X.aux_sym_7933 P - (aux_sym_8265 j κ).real (P.auxDef_858 (aux_sym_8954 (fun β => t β) (γ - 1) P.N)) := by
  have le : X.AuxStruct4 P ≤ X.M P :=
    X.C.aux_le_lem_9417 P.measurable_lem_41 P.measurable_lem_72 Set.inter_subset_left.eventuallyLE
  have aux_sym_9193 : Disjoint (P.aux_sym_2331 ∩ {ω | γ ≤ aux_sym_378 0 t ω} ∪ P.aux_sym_2339) (P.auxDef_858 (aux_sym_8954 (fun β => t β) (γ - 1) P.N)) := by
    refine Set.disjoint_left.2 ?_
    rintro ω (⟨-, hω⟩ | ⟨-, ⟨β, hω⟩ | hω⟩) ⟨box, -, lt, low⟩
    · rw [Set.mem_ofPred_eq, sum_eq_of_nnreal_lem_22] at hω
      linarith
    · exact (box β).2.not_ge hω
    · exact lt.not_ge hω
  have sub : P.aux_sym_2331 ∩ {ω | γ ≤ aux_sym_378 0 t ω} ∪ P.aux_sym_2339 ∪ P.auxDef_858 (aux_sym_8954 (fun β => t β) (γ - 1) P.N) ⊆ P.aux_sym_2331 :=
    Set.union_subset (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
      fun ω hω β => ⟨(hω.1 β).1, hω.2.1 β⟩
  have add := measureReal_mono (μ := aux_sym_8265 j κ) sub
  rw [measureReal_union aux_sym_9193 (P.measurable_lem_158 (measurable_lem_132 _ _ _))] at add
  rw [le_of_nnreal_lem_19, AuxStruct92.aux_sym_7933, AuxStruct315.rel, inf_eq_right.2 le, aux_eq_lem_4150, aux_eq_lem_4150, AuxStruct92.M, aux_eq_lem_9703 X P.measurable_lem_72]
  linarith
end h_step_4445

end aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs4360
