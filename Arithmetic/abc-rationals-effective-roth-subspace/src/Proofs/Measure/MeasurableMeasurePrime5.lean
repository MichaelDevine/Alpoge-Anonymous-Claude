import Proofs.Measure.MeasureMvpolyTrace
import Proofs.LinearMap.LinearMapTendstoNhdsLe
import Proofs.Submodule.SubmoduleAlgHomSubalgebra

open MeasureTheory
noncomputable section
namespace aux_sym_5167.AuxNs6095
open aux_sym_4249 aux_sym_4249.aux_sym_3844 aux_sym_4249.AuxStruct26 aux_sym_4249.AuxNs4096.AuxNs5507

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
  {Ω : aux_sym_3844.{0} (aux_sym_7328 p)} {κ : ℝ}

private def auxDef_9743 (P : aux_sym_5591) (D : ℕ) (H : Set (B → ℕ)) : Set (AuxNs34 B) :=
  {ω | ∃ h ∈ H, ∀ β, AuxStruct92.aux_sym_242 (p := p) P D ω β = h β}

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem aux_eq_lem_13653 (P : aux_sym_5591) (D : ℕ) {ω : AuxNs34 B} (hω : ω ∈ P.aux_sym_7723) :
    ∃ h : B → ℕ, ∀ β, AuxStruct92.aux_sym_242 (p := p) P D ω β = h β := by
  refine ⟨fun β => (AuxStruct92.aux_sym_242 (p := p) P D ω β).toNat, fun β => ?_⟩
  have aux_sym_6589 := (hω.1 β).2
  have hx := (hω.2 β).1
  simp only [aux_sym_4028] at aux_sym_6589
  have : ⌊(ω β).1 * (p : ℝ) ^ D⌋ ≤ ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ :=
    Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  simp only [AuxStruct92.aux_sym_242]
  omega

private theorem mem_of_measurable_lem_3 (X : AuxStruct92 p Ω j κ) (P : aux_sym_5591) {E : Set (AuxNs34 B)}
    (hE : MeasurableSet E) :
    X.e E ∈ submoduleSubalgebraDef_5 (X.AuxNs187 P) (X.M P) :=
  ⟨(X.measurable_iff_lem_3.2.2.2.2 _).1 (X.C.of_measurable_lem_43 P.measurable_lem_72) E hE,
    (X.measurable_iff_lem_3.2.2.2.2 _).1 (X.C.of_measurable_lem_43 (P.measurable_lem_72.diff P.measurable_lem_13)) E hE⟩

private def auxDef_13608 (X : AuxStruct92 p Ω j κ) (P : aux_sym_5591) (E : Set (AuxNs34 B)) : (X.aux_sym_5046 P).toAuxStruct26.subalgebraDef_25 :=
  SubmoduleAlgHomNs3.aux_sym_47 (X.aux_le_lem_6520 P) (X.e E)

private theorem eq_of_measurable_lem_22 (X : AuxStruct92 p Ω j κ) (P : aux_sym_5591) {E : Set (AuxNs34 B)}
    (hE : MeasurableSet E) :
    Sub.linearMapDef_4 (auxDef_13608 X P E) ⊤ = X.aux_sym_79 P (X.C.cell (E ∩ P.aux_sym_2331)) := by
  have hM : MeasurableSet (P.aux_sym_2331 : Set (AuxNs34 B)) := P.measurable_lem_72
  have cut : (X.M P).linearMapDef_4 (X.e E) = X.C.cell (E ∩ P.aux_sym_2331) := by
    rw [AuxStruct92.M, ← X.measurable_iff_lem_3.2.2.2.1 P.aux_sym_2331 hM, ← Sub.aux_eq_lem_2636, ← X.measurable_iff_lem_3.2.1 E P.aux_sym_2331 hE hM,
      X.measurable_iff_lem_3.2.2.2.1 _ (hE.inter hM)]
  rw [← SubmoduleAlgHomNs3.aux_eq_lem_12557 (X.aux_le_lem_6520 P), auxDef_13608,
    SubmoduleAlgHomNs3.aux_eq_lem_15863 (mem_of_measurable_lem_3 X P hE) le_rfl, cut]

private theorem le_of_measurable_lem_4 (X : AuxStruct92 p Ω j κ) (P : aux_sym_5591) {S : Ω.Sub Unit}
    (hS : X.C.AuxNs6352 S) {E : Set (AuxNs34 B)} (hE : MeasurableSet E) :
    (X.aux_sym_79 P S).linearMapDef_4 (auxDef_13608 X P E) ≤ X.aux_sym_79 P S := by
  have hM : MeasurableSet (P.aux_sym_2331 : Set (AuxNs34 B)) := P.measurable_lem_72
  have key : ∀ T : Ω.Sub Unit, X.C.AuxNs6352 T → T.linearMapDef_4 (X.e E) ≤ T := fun T hT =>
    (X.measurable_iff_lem_3.2.2.2.2 T).1 hT E hE
  have hMk : (X.M P).linearMapDef_4 (X.e E) ≤ X.M P := key _ (X.C.of_measurable_lem_43 hM)
  have h_step_15953 : (X.AuxNs187 P).linearMapDef_4 (X.e E) ≤ X.AuxNs187 P :=
    key _ (X.C.of_measurable_lem_43 (hM.diff P.measurable_lem_13))
  have hSM : (S ⊓ X.M P).linearMapDef_4 (X.e E) ≤ S ⊓ X.M P :=
    le_inf ((AuxNs6302.aux_le_lem_3456 _ inf_le_left).trans (key S hS))
      ((AuxNs6302.aux_le_lem_3456 _ inf_le_right).trans hMk)
  rw [AuxStruct92.aux_sym_79, ← SubmoduleAlgHomNs3.aux_eq_lem_6125 (X.aux_le_lem_6520 P) S, auxDef_13608,
    SubmoduleAlgHomNs3.aux_eq_lem_15863 (mem_of_measurable_lem_3 X P hE) (sup_le inf_le_right (X.aux_le_lem_6520 P))]
  exact (auxDef_14174 (X.aux_le_lem_6520 P) Unit).mono
    ((Sub.aux_lem_23800 (X.e E)).l_sup.trans_le (sup_le_sup hSM h_step_15953))

theorem aux_lem_5468 : primeDef_2 := by
  intro p _ B _ _ j Ω κ X P D G hG S hS i
  have hM : MeasurableSet (P.aux_sym_2331 : Set (AuxNs34 B)) := P.measurable_lem_72
  have hK : MeasurableSet (P.aux_sym_2331 \ P.aux_sym_7723 : Set (AuxNs34 B)) := hM.diff P.measurable_lem_13
  have h_step_32633 : Measurable (AuxStruct92.aux_sym_242 (p := p) P D : AuxNs34 B → B → ℤ) :=
    Measurable.of_eval fun β => (((measurable_pi_apply β).fst).mul_const _).floor.const_sub _
  have h_step_23817 : ∀ H : Set (B → ℕ), MeasurableSet (auxDef_9743 (p := p) P D H) := fun H =>
    h_step_32633 (MeasurableSet.of_discrete (s := {k : B → ℤ | ∃ h ∈ H, ∀ β, k β = (h β : ℤ)}))
  set E := auxDef_9743 (p := p) P D {i}
  set F := auxDef_9743 (p := p) P D {i}ᶜ
  have hE : MeasurableSet E := h_step_23817 _
  have hF : MeasurableSet F := h_step_23817 _
  have one : auxDef_13608 X P E + auxDef_13608 X P Eᶜ = 1 := by
    rw [auxDef_13608, auxDef_13608,
      ← SubmoduleAlgHomNs3.aux_eq_lem_4112 (mem_of_measurable_lem_3 X P hE) (mem_of_measurable_lem_3 X P hE.compl),
      ← X.measurable_iff_lem_3.2.2.1 _ _ hE hE.compl disjoint_compl_right, Set.union_compl_self, X.measurable_iff_lem_3.1,
      SubmoduleAlgHomNs3.aux_sym_324]
  have h_step_36431 : Sub.linearMapDef_4 (auxDef_13608 X P E) ⊤ ≤ G.aux_sym_60 {i} := by
    rw [eq_of_measurable_lem_22 X P hE, hG]
    exact (auxDef_14174 (X.aux_le_lem_6520 P) Unit).mono
      (X.C.aux_le_lem_9417 (hE.inter hM) hE Set.inter_subset_left.eventuallyLE)
  have sub : Eᶜ ∩ P.aux_sym_2331 ⊆ F ∩ P.aux_sym_2331 ∪ P.aux_sym_2331 \ P.aux_sym_7723 := by
    rintro ω ⟨hω, h_step_12372⟩
    by_cases hR : ω ∈ P.aux_sym_7723
    · obtain ⟨h, aux_sym_8600⟩ := aux_eq_lem_13653 (p := p) P D hR
      refine Or.inl ⟨⟨h, fun hi => hω ⟨i, rfl, fun β => ?_⟩, aux_sym_8600⟩, h_step_12372⟩
      rw [aux_sym_8600 β, Set.mem_singleton_iff.1 hi]
    · exact Or.inr ⟨h_step_12372, hR⟩
  have cells : X.C.cell (Eᶜ ∩ P.aux_sym_2331) ⊓ X.M P ≤ X.C.cell F ⊓ X.M P ⊔ X.AuxNs187 P := by
    rw [AuxStruct92.M, AuxStruct92.AuxNs187, ← X.C.measurable_fld_2 _ _ hF hM, ← X.C.measurable_fld_5 _ _ (hF.inter hM) hK]
    exact inf_le_left.trans
      (X.C.aux_le_lem_9417 (hE.compl.inter hM) ((hF.inter hM).union hK) sub.eventuallyLE)
  have aux_sym_7956 : Sub.linearMapDef_4 (auxDef_13608 X P Eᶜ) ⊤ ≤ G.aux_sym_60 {i}ᶜ := by
    rw [eq_of_measurable_lem_22 X P hE.compl, hG, SubmoduleAlgHomNs3.aux_iff_lem_1004]
    exact cells
  have aux_sym_6965 : G.aux_sym_297 ∅ = 0 := by simp [AuxNs3239.aux_sym_297]
  have aux_sym_10611 : G.π i * auxDef_13608 X P Eᶜ = 0 := by
    rw [← AuxNs6302.aux_iff_lem_1954, ← le_bot_iff, Sub.aux_eq_lem_2636]
    refine (AuxNs6302.aux_le_lem_3456 _ aux_sym_7956).trans (le_of_eq ?_)
    rw [AuxNs3239.aux_sym_60, ← Sub.aux_eq_lem_2636, ← G.aux_eq_lem_14439, G.aux_eq_lem_1168, Set.inter_compl_self, aux_sym_6965,
      AuxNs6302.aux_iff_lem_1954]
  have h_step_28190 : G.aux_sym_297 {i}ᶜ * auxDef_13608 X P E = 0 := by
    rw [← AuxNs6302.aux_iff_lem_1954, ← le_bot_iff, Sub.aux_eq_lem_2636]
    refine (AuxNs6302.aux_le_lem_3456 _ h_step_36431).trans (le_of_eq ?_)
    rw [AuxNs3239.aux_sym_60, ← Sub.aux_eq_lem_2636, G.aux_eq_lem_1168, Set.compl_inter_self, aux_sym_6965,
      AuxNs6302.aux_iff_lem_1954]
  have split : G.π i + G.aux_sym_297 {i}ᶜ = 1 := by
    rw [← G.aux_eq_lem_14439, ← G.aux_eq_lem_8747 disjoint_compl_right, Set.union_compl_self, G.aux_eq_lem_8234]
  have eq : G.π i = auxDef_13608 X P E :=
    calc G.π i = G.π i * (auxDef_13608 X P E + auxDef_13608 X P Eᶜ) := by rw [one, mul_one]
      _ = G.π i * auxDef_13608 X P E := by rw [mul_add, aux_sym_10611, add_zero]
      _ = (G.π i + G.aux_sym_297 {i}ᶜ) * auxDef_13608 X P E := by rw [add_mul, h_step_28190, add_zero]
      _ = auxDef_13608 X P E := by rw [split, one_mul]
  rw [eq]
  exact le_of_measurable_lem_4 X P hS hE

end aux_sym_5167.AuxNs6095
