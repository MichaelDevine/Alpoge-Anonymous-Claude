module

public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.Measure.MeasureGaloisNumberField169
public import Proofs.Measure.MeasureGaloisNumberFieldNe9
public import Proofs.Measure.MeasureGaloisNumberFieldLe221
public import Proofs.Galois.GaloisNumberFieldDistEq7
public import Proofs.Measure.MeasureGaloisNumberField110
public import Proofs.Measure.MeasureMatrixRingHom4
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasureLinIndepZmodEq2
public import Proofs.Measure.MeasureFilterContinuousEq3

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs2437
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem zmod_card_le_lem_13 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (b c : ι → aux_sym_4209 L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)) (D : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ r))
      (H : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (E.auxDef_6353 r)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.AuxNs2627 m (b i) (q i)) → (∀ i, E.AuxNs2627 m (c i) (q i)) →
      (∀ i, E.AuxNs421 m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) →
      AuxNs2909 (fun ω => ((fun i : ι => X i ω), (fun i : ι => D i ω), (fun i : ι => H i ω))) →
      aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 b q X)) (E.S.aux_sym_27 (E.finsetDef_88 c q X)) ≤
        aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 b q (fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ⊞₂ aux_sym_9505 E.w.W (fun ω (i : ι) => D i ω))) (E.S.aux_sym_27 (E.finsetDef_88 c q X)) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := MeasureGaloisNs142.card_le_lem_80 (L := L) κ (2 * k + 2 * κ + 4)
  obtain ⟨c₂, h₂⟩ := MeasureGaloisNs7.zmod_dist_le_lem_43 (L := L) κ (k + κ + 2)
  obtain ⟨c₃, h₃⟩ := aux_sym_10207.AuxNs3964.card_le_lem_311 (L := L) κ
  refine ⟨max c₁ (max c₂ c₃), ?_⟩
  intro E hE ι _ _ m r b c q _ X D H hι hr hb hc h_step_51285 htop hU
  have e₁ := h₁ E (hE.mono (le_max_left _ _)) m r b q X D H hι hr hb h_step_51285 htop hU
  have e₂ := h₂ E (hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))) m r b q X D H hι hr hb h_step_51285 htop hU
  have aux_sym_5952 : AuxNs2909 (fun ω (i : ι) => X i ω) :=
    (show AuxNs2909 (aux_sym_352 (fun ω (i : ι) => X i ω) (aux_sym_352 (fun ω (i : ι) => D i ω) (fun ω (i : ι) => H i ω)))
      from hU).aux_decl_90
  have h_step_33693 : ∀ i, AuxNs2909 (X i) := fun i => ((aux_sym_4249.aux_sym_1256.aux_iff_lem_1763 (E := X)).1 aux_sym_5952).1 i
  have e₃ := h₃ E (hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))) m c q X hι hc h_step_33693
  have h_step_32598 : ∀ {a : aux_sym_4209 L} {qq : ℕ}, E.AuxNs2627 m a qq → AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m a :=
    fun hf => ⟨hf.1, hf.2.1, E.g, E.aux_sym_7415, E.fld_2971, hf.2.2.2.1⟩
  haveI := E.w.toExt.aux_lem_6289
  have h_step_23585 : aux_sym_4249.aux_sym_1256.Indep (fun ω (i : ι) => X i ω) (fun ω (i : ι) => D i ω) :=
    (aux_sym_4249.aux_sym_1256.AuxNs2909.aux_lem_150 hU).mono (aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_22342 _)
      (aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_sym_10186 _ _)
  have hfy : aux_sym_4249.aux_sym_1256.aux_sym_34 (fun ω (i : ι) => X i ω) (E.finsetDef_88 b q X) :=
    aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs55.of_finset_lem_243 E.w _ fun i _ =>
      (E.ℛ.fix (X i) (h_step_32598 (hb i)) (hb i).2.2.2.2 (h_step_33693 i)).mono (fun o o' h => congrFun h i)
  have hfx : aux_sym_4249.aux_sym_1256.aux_sym_34 (fun ω (i : ι) => X i ω) (E.finsetDef_88 c q X) :=
    aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs55.of_finset_lem_243 E.w _ fun i _ =>
      (E.ℛ.fix (X i) (h_step_32598 (hc i)) (hc i).2.2.2.2 (h_step_33693 i)).mono (fun o o' h => congrFun h i)
  have hy0 : aux_sym_6129 (E.finsetDef_88 b q X) (aux_sym_9505 E.w.W (fun ω (i : ι) => D i ω)) = 0 := (aux_eq_zero_lem_205 h_step_23585 hfy).2
  have hx0 : aux_sym_6129 (E.finsetDef_88 c q X) (aux_sym_9505 E.w.W (fun ω (i : ι) => D i ω)) = 0 := (aux_eq_zero_lem_205 h_step_23585 hfx).2
  set y := E.finsetDef_88 b q X with h_step_11123
  set x := E.finsetDef_88 c q X with h_step_5469
  set F := aux_sym_9505 E.w.W (fun ω (i : ι) => D i ω) with h_step_29193
  have h_step_50534 := aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95.dist_le_lem_87 E.S y F
  have h_step_49918 := aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95.dist_le_lem_87 E.S F x
  rw [hy0] at h_step_50534
  rw [aux_sym_876 F x, hx0] at h_step_49918
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have h_step_1054 : (0 : ℝ) < E.Z := by linarith
  have hZne : E.Z ≠ 0 := h_step_1054.ne'
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = (E.Z ^ (k + κ + 2))⁻¹ := ⟨_, rfl⟩
  have he0 : 0 ≤ e := by rw [he]; positivity
  have aux_sym_5187 : (E.Z ^ (2 * k + 2 * κ + 4))⁻¹ = e ^ 2 := by
    rw [he, show 2 * k + 2 * κ + 4 = (k + κ + 2) * 2 by ring, pow_mul, inv_pow]
  rw [aux_sym_5187] at e₁
  rw [← he] at e₂
  have hd : dist (E.S.aux_sym_27 (y ⊞₂ F)) (E.S.aux_sym_27 y ⊞₂ E.S.aux_sym_27 F) ≤ 2 * e := by
    have h0 : 0 ≤ dist (E.S.aux_sym_27 (y ⊞₂ F)) (E.S.aux_sym_27 y ⊞₂ E.S.aux_sym_27 F) := dist_nonneg
    nlinarith
  have hF0 : 0 ≤ aux_sym_6129 (E.S.aux_sym_27 F) (E.S.aux_sym_27 x) := by
    nlinarith [sq_nonneg (dist (E.S.aux_sym_27 (F ⊞₂ x)) (E.S.aux_sym_27 F ⊞₂ E.S.aux_sym_27 x))]
  have h_step_45126 : dist (E.S.aux_sym_27 (y ⊞₂ F))
      (E.S.aux_sym_27 (E.finsetDef_88 b q (fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ⊞₂ F)) ≤ e :=
    (aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95.dist_le_lem_64 E.S _ _).trans e₂
  have hw : aux_sym_2804 (E.S.aux_sym_27 x) ≤ E.Z ^ (κ + 1) := by rw [aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95.aux_lem_22442]; exact e₃
  have hw0 : 0 ≤ aux_sym_2804 (E.S.aux_sym_27 x) := dist_nonneg
  have aux_sym_7635 := aux_lem_27896 (E.S.aux_sym_27 x) (E.S.aux_sym_27 y) (E.S.aux_sym_27 F)
  have aux_sym_4725 := (abs_le.1 (aux_le_lem_3977 (E.S.aux_sym_27 x) (E.S.aux_sym_27 y ⊞₂ E.S.aux_sym_27 F) (E.S.aux_sym_27 (y ⊞₂ F)))).2
  have aux_sym_5959 := (abs_le.1 (aux_le_lem_3977 (E.S.aux_sym_27 x) (E.S.aux_sym_27 (y ⊞₂ F))
    (E.S.aux_sym_27 (E.finsetDef_88 b q (fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ⊞₂ F)))).2
  rw [dist_comm] at aux_sym_4725
  rw [aux_sym_876 (E.S.aux_sym_27 x), aux_sym_876 (E.S.aux_sym_27 x), aux_sym_876 (E.S.aux_sym_27 x)] at aux_sym_7635
  rw [aux_sym_876 (E.S.aux_sym_27 x), aux_sym_876 (E.S.aux_sym_27 x)] at aux_sym_4725 aux_sym_5959
  have hm1 : aux_sym_2804 (E.S.aux_sym_27 x) * dist (E.S.aux_sym_27 (y ⊞₂ F)) (E.S.aux_sym_27 y ⊞₂ E.S.aux_sym_27 F) ≤ E.Z ^ (κ + 1) * (2 * e) :=
    mul_le_mul hw hd dist_nonneg (by positivity)
  have aux_sym_3668 : aux_sym_2804 (E.S.aux_sym_27 x) * dist (E.S.aux_sym_27 (y ⊞₂ F))
      (E.S.aux_sym_27 (E.finsetDef_88 b q (fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ⊞₂ F)) ≤
      E.Z ^ (κ + 1) * e := mul_le_mul hw h_step_45126 dist_nonneg (by positivity)
  have h_step_49927 : E.Z ^ (κ + 1) * e = (E.Z ^ (k + 1))⁻¹ := by
    rw [he, show k + κ + 2 = (κ + 1) + (k + 1) by ring, pow_add E.Z (κ + 1) (k + 1)]
    have : E.Z ^ (κ + 1) ≠ 0 := pow_ne_zero _ hZne
    field_simp
  have h_step_45489 : (0 : ℝ) < (E.Z ^ k)⁻¹ := inv_pos.2 (pow_pos h_step_1054 k)
  have h_step_12450 : E.Z⁻¹ ≤ 1 / 4 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h3 : 3 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_succ, mul_inv]
    nlinarith
  nlinarith

end aux_sym_10207.AuxNs3964.AuxNs2437

end

