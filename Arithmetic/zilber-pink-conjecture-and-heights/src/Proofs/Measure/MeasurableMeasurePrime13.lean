module

public import Proofs.Measure.MeasurableMeasureMvpolyEq2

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
theorem AuxNs5938.aux_lem_4 {E F : Set Ω} (hE : AuxNs5938 C g E) (hF : AuxNs5938 C g F) :
    AuxNs5938 C g (E ∩ F) :=
  ⟨hE.1.inter hF.1, by rw [C.measurable_fld_2 _ _ hE.1 hF.1, g.map_inf, hE.2, hF.2]⟩
theorem AuxNs5938.aux_lem_9 {E F : Set Ω} (hE : AuxNs5938 C g E) (hF : AuxNs5938 C g F) :
    AuxNs5938 C g (E ∪ F) :=
  ⟨hE.1.union hF.1, by rw [C.measurable_fld_5 _ _ hE.1 hF.1, g.map_sup, hE.2, hF.2]⟩
theorem AuxNs5938.i_inter_lem {B : Type} [Fintype B] {E : B → Set Ω} (h : ∀ β, AuxNs5938 C g (E β)) :
    AuxNs5938 C g (⋂ β, E β) := by
  rw [← Set.iInf_eq_iInter, ← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction ⟨.univ, by simp [C.fld_1812]⟩ (fun _ ha _ hb => ha.aux_lem_4 hb)
    fun β _ => h β
theorem AuxNs5938.aux_lem_22 {B : Type} [Fintype B] {E : B → Set Ω} (h : ∀ β, AuxNs5938 C g (E β)) :
    AuxNs5938 C g (⋃ β, E β) := by
  rw [← Set.iSup_eq_iUnion, ← Finset.sup_univ_eq_iSup]
  exact Finset.sup_induction ⟨.empty, by simp [C.aux_eq_lem_8136]⟩ (fun _ ha _ hb => ha.aux_lem_9 hb)
    fun β _ => h β
end Fixed

section h_step_4445
variable {B : Type} [Fintype B] [DecidableEq B]
theorem aux_eq_lem_14855 (β : B) (ω : AuxNs34 B) :
    aux_sym_378 (Pi.single β 1) (Pi.single β 1) ω = aux_sym_4028 ω β := by
  rw [aux_sym_378, Finset.sum_eq_single β (fun b _ hb => by simp [hb]) (by simp)]
  simp [aux_sym_4028]
theorem aux_eq_lem_8945 (β : B) (ω : AuxNs34 B) : aux_sym_378 0 (Pi.single β 1) ω = (ω β).2 := by
  rw [aux_sym_378, Finset.sum_eq_single β (fun b _ hb => by simp [hb]) (by simp)]
  simp
omit [DecidableEq B] in
theorem sum_eq_of_nnreal_lem_22 (t : B → ℝ≥0) (ω : AuxNs34 B) : aux_sym_378 0 t ω = ∑ β, t β * (ω β).2 := by
  simp [aux_sym_378]
omit [DecidableEq B] in
theorem sum_eq_of_nnreal_lem_25 (s : B → ℝ≥0) (ω : AuxNs34 B) : aux_sym_378 s 0 ω = ∑ β, s β * (ω β).1 := by
  simp [aux_sym_378]

variable {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : aux_sym_3844.{0} (aux_sym_7328 p)} {κ : ℝ} (X : AuxStruct92 p Ω j κ)
  (P : aux_sym_5591)

theorem aux_lem_16621 (z : B → ℤ) :
    ∃ g : Ω.Sub Unit ≃o Ω.Sub Unit, (∀ S, aux_sym_6360 (g S) = aux_sym_6360 S) ∧
      (∀ s t c, g (X.Y 0 s t c) = X.Y z s t c) ∧ g (X.M P) = X.M P ∧ g (X.AuxStruct4 P) = X.AuxStruct4 P := by
  obtain ⟨g, hlg, hY⟩ := X.move z
  have hfix : ∀ s t c, s ≤ t → AuxNs5938 X.C g {ω | c ≤ aux_sym_378 s t ω} := fun s t c hst =>
    ⟨measurable_le_of_nnreal_lem_2 s t c, by rw [← X.aux_sym_6181, hY, X.fix z s t c hst]⟩
  have aux_sym_6589 : ∀ c β, AuxNs5938 X.C g {ω | c ≤ aux_sym_4028 ω β} := fun c β => by
    simpa only [aux_eq_lem_14855] using hfix (Pi.single β 1) (Pi.single β 1) c le_rfl
  have hx : ∀ β, AuxNs5938 X.C g {ω | 0 ≤ (ω β).2} := fun β => by
    simpa only [aux_eq_lem_8945] using hfix 0 (Pi.single β 1) 0 zero_le
  have hn : AuxNs5938 X.C g {ω | P.N ≤ ∑ β, (ω β).2} := by
    simpa [sum_eq_of_nnreal_lem_22] using hfix 0 1 P.N zero_le
  have h_step_14193 : AuxNs5938 X.C g P.aux_sym_2331 := by
    convert AuxNs5938.i_inter_lem fun β => (aux_sym_6589 P.A β).aux_lem_4 (hx β) using 1
    ext ω
    simp [aux_sym_5591.aux_sym_2331]
  have h_step_16706 : AuxNs5938 X.C g P.aux_sym_2339 := by
    convert h_step_14193.aux_lem_4 ((AuxNs5938.aux_lem_22 fun β => aux_sym_6589 (P.A + P.Δ) β).aux_lem_9 hn) using 1
    ext ω
    simp [aux_sym_5591.aux_sym_2339]
  exact ⟨g, hlg, hY, h_step_14193.2, h_step_16706.2⟩

theorem aux_eq_lem_9703 {E : Set (AuxNs34 B)} (hE : MeasurableSet E) : aux_sym_6360 (X.C.cell E) = (aux_sym_8265 j κ).real E := by
  rw [← aux_eq_lem_4150, X.C.measurable_fld_7 E hE, X.law]

theorem le_of_nnreal_lem_19 (z : B → ℤ) (s t : B → ℝ≥0) (c : ℝ) :
    aux_sym_6360 (X.M P ⊓ X.Y z s t c ⊔ X.AuxStruct4 P) =
      (aux_sym_8265 j κ).real (P.aux_sym_2331 ∩ {ω | c ≤ aux_sym_378 s t ω} ∪ P.aux_sym_2339) := by
  obtain ⟨g, hlg, hY, hM, hO⟩ := aux_lem_16621 X P z
  have h_step_14193 := P.measurable_lem_72 (B := B)
  have hL := measurable_le_of_nnreal_lem_2 s t c
  rw [← hY, ← hM, ← hO, ← g.map_inf, ← g.map_sup, hlg, X.aux_sym_6181, AuxStruct92.M, AuxStruct92.AuxStruct4,
    ← X.C.measurable_fld_2 _ _ h_step_14193 hL,
    ← X.C.measurable_fld_5 _ _ (h_step_14193.inter hL) P.measurable_lem_41,
    aux_eq_lem_9703 X ((h_step_14193.inter hL).union P.measurable_lem_41)]

omit [DecidableEq B] in
theorem sum_le_lem_396 {ω : AuxNs34 B} (h : ω ∈ P.aux_sym_2331) (h' : ω ∉ P.aux_sym_2339) :
    ω ∈ P.auxDef_3263 ∧ (∀ β, 0 ≤ (ω β).2) ∧ ∑ β, (ω β).2 < P.N := by
  simp only [aux_sym_5591.aux_sym_2339, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq, not_and, not_or,
    not_exists, not_le] at h'
  obtain ⟨h1, h2⟩ := h' h
  exact ⟨fun β => ⟨(h β).1, h1 β⟩, fun β => (h β).2, h2⟩

theorem card_le_of_finset_lem_27 (hΔ : 0 ≤ P.Δ) (z : B → ℤ) (T : Finset B) (θ : ℝ) :
    aux_sym_6360 (X.M P ⊓ X.Y z (aux_sym_4076 T) 0 (T.card * P.A - θ) ⊔ X.AuxStruct4 P) - aux_sym_6360 (X.AuxStruct4 P) ≤
      (aux_sym_8265 j κ).real (P.auxDef_858 (aux_sym_8954 (fun β => aux_sym_4076 T β) (θ + Fintype.card B * P.Δ) P.N)) := by
  rw [le_of_nnreal_lem_19, AuxStruct92.AuxStruct4, aux_eq_lem_9703 X P.measurable_lem_41, sub_le_iff_le_add]
  refine (measureReal_mono fun ω hω => or_iff_not_imp_right.2 fun hO => ?_).trans
    (measureReal_union_le _ _)
  obtain ⟨hM, hc⟩ := hω.resolve_right hO
  obtain ⟨aux_sym_903, hx, hN⟩ := sum_le_lem_396 P hM hO
  refine ⟨aux_sym_903, hx, hN, ?_⟩
  have hz := sum_eq_of_nnreal_lem_25 (aux_sym_4076 T) ω
  show ∑ β, (aux_sym_4076 T β : ℝ) * (ω β).2 ≤ _
  rw [sum_eq_of_finset_lem_158] at hz ⊢
  have hs := T.sum_le_card_nsmul (fun β => (ω β).1 + (ω β).2) _
    fun β _ => (aux_sym_903 β).2.le
  rw [Finset.sum_add_distrib, nsmul_eq_mul, mul_add] at hs
  have hT : (T.card : ℝ) ≤ Fintype.card B := by exact_mod_cast T.card_le_univ
  linarith [mul_le_mul_of_nonneg_right hT hΔ, hc.out]

theorem le_of_nnreal_lem_167 (t : B → ℝ≥0) (γ : ℝ) :
    aux_sym_6360 (X.M P ⊓ X.Y 0 0 t γ ⊔ X.AuxStruct4 P) - aux_sym_6360 (X.AuxStruct4 P) ≤
      X.aux_sym_7933 P - (aux_sym_8265 j κ).real (P.auxDef_858 (aux_sym_8954 (fun β => t β) (γ - 1) P.N)) := by
  have h_step_14193 := P.measurable_lem_72 (B := B)
  have h_step_16706 := P.measurable_lem_41 (B := B)
  rw [le_of_nnreal_lem_19, AuxStruct92.aux_sym_7933, AuxStruct315.rel, AuxStruct92.M, AuxStruct92.AuxStruct4, ← X.C.measurable_fld_2 _ _ h_step_14193 h_step_16706,
    Set.inter_eq_right.2 (fun _ h => h.1 : P.aux_sym_2339 ⊆ _), aux_eq_lem_4150, aux_eq_lem_4150, aux_eq_lem_9703 X h_step_16706,
    aux_eq_lem_9703 X h_step_14193]
  set R := P.aux_sym_2331 ∩ {ω | γ ≤ aux_sym_378 0 t ω} ∪ P.aux_sym_2339
  set K := P.auxDef_858 (aux_sym_8954 (fun β => t β) (γ - 1) P.N)
  have hdisj : Disjoint R K := Set.disjoint_left.2 fun ω h1 h2 => by
    obtain ⟨aux_sym_903, -, hN, hs⟩ := h2
    rcases h1 with ⟨-, hγ⟩ | ⟨-, ⟨β, hβ⟩ | hβ⟩
    · linarith [sum_eq_of_nnreal_lem_22 t ω, hγ.out]
    · linarith [(aux_sym_903 β).2, hβ]
    · linarith [hβ.out]
  have hsub : R ∪ K ⊆ P.aux_sym_2331 := Set.union_subset
    (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
    fun ω h β => ⟨(h.1 β).1, h.2.1 β⟩
  have hK := P.measurable_lem_158 (measurable_lem_132 (fun β => (t β : ℝ)) (γ - 1) P.N)
  have h1 := measureReal_union (μ := aux_sym_8265 j κ) hdisj hK
  have h2 := measureReal_mono (μ := aux_sym_8265 j κ) hsub
  linarith
end h_step_4445

end aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs4360
