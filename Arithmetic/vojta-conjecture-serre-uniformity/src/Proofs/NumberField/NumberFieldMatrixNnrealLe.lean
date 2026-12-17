import Proofs.General.AuxLemmas118
import Proofs.General.CardLe7

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349
open aux_sym_5167.E (auxDef_263 zmodDef_125)

namespace AuxNs4610

variable {A : AuxStruct6} {n : ℕ} (S : AuxNs218 A n)

theorem aux_le_lem_949 : 0 ≤ S.aux_sym_9945 := by
  have := S.aux_sym_8186.nonneg
  unfold AuxNs218.aux_sym_9945
  positivity

theorem aux_lem_31952 {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] {P : A.aux_sym_7730}
    (hP : P ∈ S.W) (Z : 𝒜 → auxDef_263) {w : σ → 𝒜 → A.AuxStruct4} (hw : AuxNs6901 P w) (p : ℝ) :
    S.AuxNs4076 P Z w 0 0 0 p := by
  refine ⟨hw, fun E hE => ?_⟩
  have aux_sym_2202 : S.aux_sym_283 w 0 P E = 0 := by
    have h := (S.cont P hP).aux_sym_5969.smul E (Matrix.of fun α l => P.2 (w α l)) 0 0 hE.1 hw
    rw [zero_smul, zero_smul'] at h
    exact h
  have h_step_23599 : A.auxDef_6224 P 0 = 0 := by
    have h := A.eq_of_nnreal_lem_449 P 0 0
    rwa [zero_smul', zero_smul'] at h
  rw [aux_sym_2202, h_step_23599, dist_self]

end AuxNs4610

open AuxNs4610 in
theorem aux_lem_12482 : auxDef_2794 := by
  intro h_step_49001 h_step_19766 _ h_step_21929 A n S 𝒜 σ _ _ _ _ ι _ Z w a y R D e p m hy hR hD h_step_52168
  classical
  have hK := h_step_49001 S
  have h_step_12338 : ∀ i, 0 ≤ D i + S.aux_sym_9945 := fun i =>
    add_nonneg ((A.aux_sym_3481 (hy i).1).trans (hy i).2.2) (aux_le_lem_949 S)
  have hsub : ∀ s : Finset ι, ∑ i ∈ s, (D i + S.aux_sym_9945) ≤ S.aux_sym_9049 := fun s =>
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun i _ _ => h_step_12338 i).trans hD
  have key : ∀ s : Finset ι, ∃ x, A.AuxNs12 (s.card * R) (∑ i ∈ s, (D i + S.aux_sym_9945)) x ∧
      S.AuxNs6603 (m + s.card * S.aux_sym_5341) fun P => (AuxNs6901 P w ∧ ∀ i, S.AuxNs4076 P Z w (a i) (y i) (e i) p) ∧
        S.AuxNs4076 P Z w (∑ i ∈ s, a i) x (∑ i ∈ s, (e i + S.aux_sym_79)) p := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨0, ⟨AuxStruct6.AuxNs1526.aux_sym_256, by simpa using aux_sym_10033.AuxNs2652.aux_sym_256, by simp [A.aux_lem_13119]⟩, ?_⟩
      refine hK.mono h_step_52168 (by simp) fun P hP hq => ⟨hq, ?_⟩
      simpa using aux_lem_31952 S hP Z hq.1 p
    | @insert j s hj ih =>
      obtain ⟨x, ⟨fx, lx, aux_sym_3501⟩, hx⟩ := ih
      have hcard : s.card * R ≤ S.aux_sym_4644 :=
        (Nat.mul_le_mul_right R (Finset.card_le_univ s)).trans hR
      have h_step_24878 : S.AuxNs1402 x := ⟨fx, lx.mono hcard, aux_sym_3501.trans (hsub s)⟩
      have aux_sym_3753 : R ≤ S.aux_sym_4644 :=
        (Nat.le_mul_of_pos_left R (Fintype.card_pos_iff.2 ⟨j⟩)).trans hR
      have h_step_2661 : S.AuxNs1402 (y j) := ⟨(hy j).1, (hy j).2.1.mono aux_sym_3753,
        (hy j).2.2.trans ((le_add_of_nonneg_right (aux_le_lem_949 S)).trans
          ((Finset.single_le_sum (fun i _ => h_step_12338 i) (Finset.mem_univ j)).trans (hsub _)))⟩
      obtain ⟨h_step_18814, -, aux_sym_6778⟩ := h_step_19766 S x (y j) h_step_24878 h_step_2661
      refine ⟨x ⊞₂ y j, ⟨fx.box (hy j).1, ?_, ?_⟩, ?_⟩
      · rw [Finset.card_insert_of_notMem hj, Nat.succ_mul]
        exact lx.box (hy j).2.1
      · rw [Finset.sum_insert hj]
        linarith [(hy j).2.2]
      · refine hK.mono (hK.and hx aux_sym_6778) ?_ fun P hP hq => ⟨hq.1.1, ?_⟩
        · rw [Finset.card_insert_of_notMem hj]
          push_cast
          linarith
        have h := (h_step_21929 S P Z w _ x _ p hP hq.1.2).box (a j) (y j) (e j) S.aux_sym_79 (hq.1.1.2 j) hq.2.2.1
        rw [Finset.sum_insert hj, Finset.sum_insert hj, add_comm (a j)]
        convert h using 1
        ring
  obtain ⟨x, hx, hrep⟩ := key Finset.univ
  rw [Finset.card_univ] at hx hrep
  exact ⟨x, hx, hK.mono hrep le_rfl fun _ _ hq => hq.2⟩

end aux_sym_5167.aux_sym_10058.AuxNs4887
