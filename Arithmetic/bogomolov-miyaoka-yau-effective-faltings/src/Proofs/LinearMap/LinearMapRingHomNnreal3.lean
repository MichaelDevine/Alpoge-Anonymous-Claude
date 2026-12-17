import Proofs.Valuation.ValuationFinrankSubmodule4
import Proofs.Valuation.ValuationRingHomAlgHomEq

noncomputable section

namespace aux_sym_5167.AuxNs6291.Height

open Module AuxNs253
open scoped NNReal Classical

namespace LinearMapRingHomNs3

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [AuxNs699 Ω F]

theorem aux_lem_816 (hI : auxDef_4706) (X : Frame Ω F) (x : aux_sym_9762 Ω F) (n j : ℤ) {f : F}
    (hf : f ∈ X.R n (-Finsupp.single x j)) : x.aux_decl_218 (j - n * X.K x) f := by
  rw [Frame.R, hI Ω F] at hf
  have := hf x
  simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul,
    Finsupp.single_eq_same] at this
  exact x.aux_lem_27824 (by omega) this

theorem finsupp_iff_lem (hI : auxDef_4706) (hK : algHomDef_52) (X : Frame Ω F) (x : aux_sym_9762 Ω F)
    (hz : x.aux_sym_61 x.aux_sym_350 = 1) (n j : ℤ) (f : F) :
    f ∈ X.R n (-Finsupp.single x (j + 1)) ↔
      f ∈ X.R n (-Finsupp.single x j) ∧ aux_decl_138 X n x.aux_sym_350 x j f = 0 := by
  obtain ⟨-, -, -, -, aux_sym_1561, -, -, -, h_step_55443, -⟩ := hK Ω F X x x.aux_sym_350 hz
  have hx : ∀ m : ℤ, f ∈ X.R n (-Finsupp.single x m) ↔
      x.aux_decl_218 (m - n * X.K x) f ∧ ∀ P, P ≠ x → P.aux_decl_218 (-(n * X.K P)) f := by
    intro m
    rw [Frame.R, hI Ω F]
    constructor
    · intro h
      refine ⟨?_, fun P hP => ?_⟩
      · have := h x
        simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul,
          Finsupp.single_eq_same] at this
        exact x.aux_lem_27824 (by omega) this
      · have := h P
        simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul,
          Finsupp.single_apply, Ne.symm hP, ↓reduceIte] at this
        exact P.aux_lem_27824 (by omega) this
    · rintro ⟨h1, h2⟩ P
      by_cases hP : P = x
      · subst hP
        simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul,
          Finsupp.single_eq_same]
        exact P.aux_lem_27824 (by omega) h1
      · simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul,
          Finsupp.single_apply, Ne.symm hP, ↓reduceIte]
        exact P.aux_lem_27824 (by omega) (h2 P hP)
  rw [hx, hx, h_step_55443, h_step_55443, aux_sym_1561, aux_sym_1561]
  unfold aux_decl_138
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun l hl => h1 l (by omega), h2⟩, h1 j (by omega)⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun l hl => ?_, h2⟩
    rcases lt_or_eq_of_le (Int.lt_add_one_iff.mp hl) with hl | rfl
    · exact h1 l hl
    · exact h3

end LinearMapRingHomNs3

theorem aux_lem_1518 : auxDef_13314 := by
  intro hC hA hB hK hL L Ω F _ _ _ _ _ _ t ht hg C x h hh n hn j aux_sym_8036
  obtain ⟨μ, hμ, hs, rfl⟩ := hh
  have hz : x.aux_sym_61 x.aux_sym_350 = 1 := x.aux_eq_lem_12895 hC.fld_1474
  have hM := hA.mean L Ω t ht
  have hD := hA.degree L Ω t ht F F F
  obtain ⟨aux_sym_1264, aux_sym_2955, -⟩ := hK Ω F C.X x x.aux_sym_350 hz
  let l : F →ₗ[Ω] Ω :=
    { toFun := fun q => aux_decl_138 C.X n x.aux_sym_350 x j q
      map_add' := fun f g => by simp only [aux_decl_138, add_div]; exact aux_sym_1264 _ _ _
      map_smul' := fun c f => by simp only [aux_decl_138, smul_div_assoc, RingHom.id_apply]; exact aux_sym_2955 _ _ _ }
  set W := C.X.R n (-Finsupp.single x (j : ℤ)) with h_step_33335
  have h_step_30850 : W ≤ C.X.R n 0 := aux_le_lem_9854 hC.aux_sym_3971 (Finsupp.le_def.mpr fun P => by
    simp only [Finsupp.add_apply, Finsupp.neg_apply, add_zero,
      Finsupp.single_apply]
    split_ifs <;> omega)
  have aux_sym_5181 : W ⊓ LinearMap.ker l = C.X.R n (-Finsupp.single x ((j : ℤ) + 1)) := by
    ext f
    rw [LinearMapRingHomNs3.finsupp_iff_lem hC.aux_sym_3971 hK C.X x hz]
    rfl
  have h_step_50841 : AuxNs1126 (C.ν n) W := hD.sub _ _ _ (hB L Ω F t ht hg C n hn).1 h_step_30850
  have hex : ∃ v ∈ W, l v ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    apply aux_sym_8036
    rw [← aux_sym_5181]
    exact inf_eq_left.mpr fun v aux_sym_6589 => hcon v aux_sym_6589
  have hμ0 : ∀ b, μ b ≠ 0 := fun b hb => by
    obtain ⟨s, -, -, h1⟩ := (hμ b).unit
    rw [hb] at h1
    simp at h1
  set m : ℤ := n + j with hm
  have hφ : ∀ b, μ b ^ m ≠ 0 := fun b => zpow_ne_zero _ (hμ0 b)
  have h_step_32982 : AuxNs46 fun b => aux_sym_6360 (μ b ^ m) := by
    have := hM.map₂ (fun a _ => (m : ℝ) * a) _ _ (by simp) hs hs
    simpa [aux_eq_lem_2543] using this
  have key := ((hL L Ω t ht F (C.ν n) W l (fun b => μ b ^ m) h_step_50841 hex hφ).2 h_step_32982).1
    fun b v aux_sym_6589 => (hμ b).upper n (by omega) j v (h_step_30850 aux_sym_6589) (LinearMapRingHomNs3.aux_lem_816 hC.aux_sym_3971 C.X x n j aux_sym_6589)
  have h_step_47938 : (aux_sym_181 fun b => aux_sym_6360 (μ b ^ m)) = m * aux_sym_181 fun b => aux_sym_6360 (μ b) := by
    rw [← hM.fld_1035.smul (m : ℝ) _ hs]
    congr 1
    funext b
    simp [aux_eq_lem_2543]
  rw [aux_sym_5181, h_step_47938] at key
  unfold aux_sym_92
  rw [hm] at key
  push_cast at key
  linarith

end aux_sym_5167.AuxNs6291.Height
