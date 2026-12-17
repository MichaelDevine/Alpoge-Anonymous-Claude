module

public import Proofs.Measure.MeasureGaloisNumberFieldEq115
public import Proofs.Measure.MeasureGaloisNumberFieldLe214

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs205.AuxNs6105.MeasureGaloisNs87
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_10207.AuxNs205

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L} {sc : AuxStruct286} {c : ℕ} {B : ℝ}
  (R : AuxNs205 w sc c B)

theorem dist_le_lem_81 {m q : ℕ} [NeZero q] {a : aux_sym_4209 L} (hc : 1 ≤ c) (ha : AuxNs5212 w sc c B m a)
    (hq : aux_sym_7570 w sc m q) {X : aux_sym_1797 → aux_sym_8728 w.D q} (hX : AuxNs2909 X) {Δ : Type} [Fintype Δ] {Z : aux_sym_1797 → Δ} (aux_sym_5944 : Loc Z) :
    sc.ω.AuxNs6603 (1 / 10) fun P => dist (w.aux_sym_27 P (R.aux_sym_3555 a q X)) (w.aux_sym_27 P (aux_sym_9505 w.W Z)) ≤
      sc.e + √((aux_sym_2804 (R.aux_sym_3555 a q X) + sc.e) ^ 2 + H Z) := by
  obtain ⟨-, hIn, hn⟩ := MeasureGaloisNs173.aux_lem_53 ha
  have hst : ∀ τ, AuxNs5949 m (a τ) := by
    obtain ⟨-, -, g, -, -, h_step_23016⟩ := ha
    exact fun τ => (h_step_23016 τ).1
  obtain ⟨-, -, hM⟩ := MeasureGaloisNs173.alg_hom_lem_168 R ha hq hX
  rw [hn] at hM
  refine AuxNs26.AuxNs6603.mono _ hM le_rfl ?_
  intro P hP hQ
  have hSp : P ∈ w.aux_sym_5458 := hIn hP
  obtain ⟨E, hE⟩ := MeasureGaloisNs173.zmod_lem_126 hc ha hq hX P hP
  have h_step_42058 : w.algHomZmodDef_5 P m sc.τ E (fun _ => w.algHomDef_175 1 X) :=
    ⟨hE.1, fun α τ' => (hE.2 α τ').trans (by linarith [sc.aux_sym_3445])⟩
  set x := R.aux_sym_3555 a q X with hx
  set c : (w.A.res P).M.F := aux_sym_4518 Finset.univ fun i : Unit × (L ≃ₐ[ℚ] L) => w.aux_sym_345.aux_decl_194 P m (a i.2) (E i)
    with h_step_47321
  have h1 : dist (w.aux_sym_27 P x) c ≤ sc.e := hQ E h_step_42058
  have hpos : 0 ≤ aux_sym_6129 c (aux_sym_9505 (w.A.res P) Z) := by
    classical
    haveI : NeZero ((P : ℕ) ^ m) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    rw [aux_sym_876]
    refine le_trans ?_ (aux_sym_4249.aux_sym_1256.sum_lem_175 _ _ _)
    refine Finset.sum_nonneg fun i _ => ?_
    exact (w.le_of_zmod_nnreal_lem_20 P (hst i.2) (aux_sym_9833.of_zmod_lem_169 (q := fun _ => (P : ℕ) ^ m) (by convert hE.1) i) aux_sym_5944).trans_eq (aux_sym_876 _ _)
  rw [w.aux_eq_lem_15641 hSp aux_sym_5944]
  have h_step_27243 : aux_sym_2804 (aux_sym_9505 (w.A.res P) Z) ^ 2 = H Z := aux_eq_lem_12804 aux_sym_5944
  have hr : aux_sym_2804 (w.aux_sym_27 P x) = aux_sym_2804 x := (w.aux_eq_lem_16468 hSp x).2
  have hnc : aux_sym_2804 c ≤ aux_sym_2804 x + sc.e := by
    have h_step_35581 := dist_triangle c (w.aux_sym_27 P x) 0
    have h_step_48525 : dist c (w.aux_sym_27 P x) ≤ sc.e := by rw [dist_comm]; exact h1
    have hc0 : aux_sym_2804 c = dist c 0 := rfl
    have hr0 : aux_sym_2804 (w.aux_sym_27 P x) = dist (w.aux_sym_27 P x) 0 := rfl
    linarith
  have hdc : dist c (aux_sym_9505 (w.A.res P) Z) ≤ √((aux_sym_2804 x + sc.e) ^ 2 + H Z) := by
    apply Real.le_sqrt_of_sq_le
    rw [dist_lem]
    have h0 := aux_sym_6881 c
    nlinarith
  calc dist (w.aux_sym_27 P x) (aux_sym_9505 (w.A.res P) Z)
      ≤ dist (w.aux_sym_27 P x) c + dist c (aux_sym_9505 (w.A.res P) Z) := dist_triangle _ _ _
    _ ≤ sc.e + √((aux_sym_2804 x + sc.e) ^ 2 + H Z) := add_le_add h1 hdc

end aux_sym_10207.AuxNs205.AuxNs6105.MeasureGaloisNs87
