import Proofs.Matrix.MatrixSubmoduleLinearMapIff15
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly157

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open aux_sym_4729.X
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929
open Matrix
section h_step_25551
variable {n : ℕ} {L : MatrixSumStruct n} {K : Type} [Field K] [CharZero K]
section str
variable {X Y : aux_sym_5046 n K} {u0 u1 aux_sym_8753 : aux_sym_3583 n K}
end str
section aux_sym_9805
variable {x E F : aux_sym_3583 n K} (aux_sym_5944 : aux_sym_9732 L 2 x) (hE : E ∈ wt L x 2) (hF : F ∈ wt L x (-2))
  (hEF : ad L K E *ᵥ F = x)
end aux_sym_9805
end h_step_25551
theorem aux_lem_12813 [aux_sym_4729.T.Sc] (aux_sym_2719 : aux_sym_6671.aux_sym_6929.T.auxDef_9297) : aux_sym_6671.aux_sym_6929.T.auxDef_10127 := by
  intro c
  obtain ⟨C, hC⟩ := aux_sym_2719 c
  refine ⟨0, fun _ _ => ⟨0, ?_⟩⟩
  intro n L l _inst a β B δ w t d hB
  obtain ⟨h_step_38913, -, hex⟩ := hC n L ℚ_[l] (aux_sym_10744 l) (l ^ β) d.ok.1
  have ty := d.ty.1
  obtain ⟨-, aux_sym_2947, aux_sym_4641, hEF, -⟩ := ty.two hB
  obtain ⟨-, hZ2, -, h_step_29080, h_step_1316⟩ := ty.aux_sym_1289
  have hl : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  obtain ⟨μ, h_step_44800⟩ : ∃ μ : ℚ_[l], μ = (l : ℚ_[l]) ^ a := ⟨_, rfl⟩
  have hμ : μ ≠ 0 := by rw [h_step_44800]; exact pow_ne_zero _ hl
  have aux_sym_2639 := aux_eq_zero_lem_1393 hZ2 aux_sym_2947
  have aux_sym_10335 := aux_eq_zero_lem_1881 hZ2 aux_sym_4641
  have aux_sym_3303 : ∀ c : ℚ_[l], ∃ g : GL (Fin n) ℚ_[l], g.1 = auxDef_1952 (ad L ℚ_[l] d.E) c ∧ aux_sym_2678 L (c • d.E) g := fun c => by
    have hn : IsNilpotent (ad L ℚ_[l] (c • d.E)) := ⟨3, by rw [aux_sym_6671.L.aux_sym_8511, smul_pow, aux_sym_2639, smul_zero]⟩
    obtain ⟨g, hg, -⟩ := hex _ hn
    exact ⟨g, by rw [hg.2, aux_sym_6671.L.aux_sym_8511, exp_eq_lem_58 aux_sym_2639], hg⟩
  have aux_sym_10862 : ∀ c : ℚ_[l], ∃ g : GL (Fin n) ℚ_[l], g.1 = auxDef_1952 (ad L ℚ_[l] d.F) c ∧ aux_sym_2678 L (c • d.F) g := fun c => by
    have hn : IsNilpotent (ad L ℚ_[l] (c • d.F)) := ⟨3, by rw [aux_sym_6671.L.aux_sym_8511, smul_pow, aux_sym_10335, smul_zero]⟩
    obtain ⟨g, hg, -⟩ := hex _ hn
    exact ⟨g, by rw [hg.2, aux_sym_6671.L.aux_sym_8511, exp_eq_lem_58 aux_sym_10335], hg⟩
  choose h_step_27899 h_step_11311 using aux_sym_3303
  choose h_step_24144 h_step_9428 using aux_sym_10862
  have aux_sym_7866 : ∀ c, (h_step_27899 c).1 = auxDef_1952 (ad L ℚ_[l] d.E) c := fun c => (h_step_11311 c).1
  have aux_sym_7955 : ∀ c, (h_step_24144 c).1 = auxDef_1952 (ad L ℚ_[l] d.F) c := fun c => (h_step_9428 c).1
  have aux_sym_6829 : ∀ c, h_step_27899 c ∈ aux_sym_9965 L ℚ_[l] := fun c => Subgroup.subset_closure ⟨_, (h_step_11311 c).2⟩
  have mF : ∀ c, h_step_24144 c ∈ aux_sym_9965 L ℚ_[l] := fun c => Subgroup.subset_closure ⟨_, (h_step_9428 c).2⟩
  have hT : d.t₀ = h_step_27899 μ * h_step_24144 (-μ⁻¹) * h_step_27899 μ * h_step_27899 (-1) * h_step_24144 1 * h_step_27899 (-1) := by
    refine Units.ext ?_
    simp only [Units.val_mul, aux_sym_7866, aux_sym_7955]
    refine aux_eq_lem_8650 hZ2 fun i hi y hy => ?_
    rw [d.tt.2.2 i y hy]
    change _ = auxDef_9591 (ad L _ d.E) (ad L _ d.F) μ *ᵥ y
    rw [aux_eq_lem_13460 hZ2 aux_sym_2947 aux_sym_4641 hEF hμ hi hy, h_step_44800, ← _root_.zpow_natCast, ← _root_.zpow_mul]
  have h_step_43441 : t ∈ aux_sym_9965 L ℚ_[l] := by
    rw [d.tt.2.1 hB, hT]
    exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (aux_sym_6829 _) (mF _)) (aux_sym_6829 _)) (aux_sym_6829 _)) (mF _)) (aux_sym_6829 _)
  obtain ⟨s, hs⟩ : ∃ s, s = h_step_27899 1 * h_step_24144 (-1) * h_step_27899 1 := ⟨_, rfl⟩
  have hsG : s ∈ G L ℚ_[l] := h_step_38913 (by rw [hs]; exact mul_mem (mul_mem (aux_sym_6829 _) (mF _)) (aux_sym_6829 _))
  have h_step_11377 : s.1 = auxDef_1952 (ad L ℚ_[l] d.E) 1 * auxDef_1952 (ad L ℚ_[l] d.F) (-1) * auxDef_1952 (ad L ℚ_[l] d.E) 1 := by
    rw [hs]; simp only [Units.val_mul, aux_sym_7866, aux_sym_7955]
  have h_step_27892 : ad L ℚ_[l] d.E *ᵥ d.x = -((2 : ℚ_[l]) • d.E) := by
    rw [aux_sym_6671.L.aux_eq_lem_10312, aux_iff_lem_459.1 aux_sym_2947]; norm_num
  have hXE : ad L ℚ_[l] d.E *ᵥ d.E = 0 := aux_sym_6671.L.aux_sym_6513 _
  have h_step_6022 : ad L ℚ_[l] d.F *ᵥ d.x = (2 : ℚ_[l]) • d.F := by
    rw [aux_sym_6671.L.aux_eq_lem_10312, aux_iff_lem_459.1 aux_sym_4641]; norm_num
  have hYE : ad L ℚ_[l] d.F *ᵥ d.E = -d.x := by rw [aux_sym_6671.L.aux_eq_lem_10312, hEF]
  have h_step_52333 : ad L ℚ_[l] d.F *ᵥ d.F = 0 := aux_sym_6671.L.aux_sym_6513 _
  have hsx : s.1 *ᵥ d.x = -d.x := by
    have s1 : auxDef_1952 (ad L ℚ_[l] d.E) 1 *ᵥ d.x = d.x - (2 : ℚ_[l]) • d.E := by
      rw [aux_eq_lem_12618]; simp only [h_step_27892, hXE, mulVec_neg, mulVec_smul, smul_zero, neg_zero]; module
    have s2 : auxDef_1952 (ad L ℚ_[l] d.F) (-1) *ᵥ (d.x - (2 : ℚ_[l]) • d.E) = -d.x - (2 : ℚ_[l]) • d.E := by
      rw [aux_eq_lem_12618]; simp only [mulVec_sub, mulVec_add, mulVec_neg, mulVec_smul, h_step_6022, hYE, h_step_52333, smul_zero]; module
    have aux_sym_7098 : auxDef_1952 (ad L ℚ_[l] d.E) 1 *ᵥ (-d.x - (2 : ℚ_[l]) • d.E) = -d.x := by
      rw [aux_eq_lem_12618]; simp only [mulVec_sub, mulVec_neg, mulVec_smul, h_step_27892, hXE, smul_zero, neg_zero, sub_zero]; module
    rw [h_step_11377, ← mulVec_mulVec, ← mulVec_mulVec, s1, s2, aux_sym_7098]
  have hHs : aux_sym_6671.L.aux_sym_10576 L s.1 := hsG.1.1
  have h_step_12413 : ∀ {i : ℤ} {y : aux_sym_3583 n ℚ_[l]}, y ∈ wt L d.x i → s.1 *ᵥ y ∈ wt L d.x (-i) := fun {i y} hy => by
    have e := congrArg (· *ᵥ y) (hHs d.x)
    simp only [← mulVec_mulVec, hsx, aux_sym_6671.L.aux_eq_lem_14178, neg_mulVec, aux_iff_lem_459.1 hy, mulVec_smul] at e
    rw [aux_iff_lem_459, Int.cast_neg, neg_smul, e, neg_neg]
  have h_step_22194 : ad L ℚ_[l] d.E *ᵥ d.h = 0 := by rw [aux_sym_6671.L.aux_eq_lem_10312, aux_iff_lem_459.1 h_step_29080]; simp
  have h_step_25392 : ad L ℚ_[l] d.F *ᵥ d.h = 0 := by rw [aux_sym_6671.L.aux_eq_lem_10312, aux_iff_lem_459.1 h_step_1316]; simp
  have h_step_45126 : s.1 *ᵥ d.h = d.h := by
    rw [h_step_11377, ← mulVec_mulVec, ← mulVec_mulVec, aux_eq_lem_4396 h_step_22194, aux_eq_lem_4396 h_step_25392, aux_eq_lem_4396 h_step_22194]
  have h_step_33639 : s ∈ aux_decl_371 d.h := ⟨h_step_45126, by
    change (s⁻¹).1 *ᵥ d.h = d.h
    conv_lhs => rw [← h_step_45126]
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]⟩
  have h_step_50366 : d.e₁ *ᵥ d.E = d.E := by
    rw [← ty.mem.2.1, mulVec_mulVec, d.cut.2.2.1]
  have h_step_13937 : d.e₁ *ᵥ d.F = d.F := by
    rw [← ty.mem.2.2.1, mulVec_mulVec, d.cut.2.2.1]
  have hXe : ad L ℚ_[l] d.E * (1 - d.e₁) = 0 := by
    rw [mul_sub, mul_one, aux_eq_lem_2822 d.cut.1 h_step_50366, sub_self]
  have h_step_20093 : ad L ℚ_[l] d.F * (1 - d.e₁) = 0 := by
    rw [mul_sub, mul_one, aux_eq_lem_2822 d.cut.1 h_step_13937, sub_self]
  have h_step_11770 : s.1 * (1 - d.e₁) = 1 - d.e₁ := by
    rw [h_step_11377, mul_assoc, mul_assoc, aux_eq_lem_15225 hXe, aux_eq_lem_15225 h_step_20093, aux_eq_lem_15225 hXe]
  have hsδ : s ∈ aux_decl_411 {δ.1} := (d.ww.2.2 s hsG).1 h_step_11770 h_step_33639
  have h_step_9457 : aux_sym_6671.L.aux_sym_10576 L w.1 := d.ww.1.1.1
  have h_step_5862 : w.1 *ᵥ d.E = d.E := by rw [← ty.mem.2.1, mulVec_mulVec, d.ww.2.1]
  have h_step_35565 : w.1 *ᵥ d.F = d.F := by rw [← ty.mem.2.2.1, mulVec_mulVec, d.ww.2.1]
  have h_step_9326 : Commute w.1 (ad L ℚ_[l] d.E) := by
    show w.1 * ad L ℚ_[l] d.E = ad L ℚ_[l] d.E * w.1
    rw [h_step_9457 d.E, h_step_5862]
  have h_step_21484 : Commute w.1 (ad L ℚ_[l] d.F) := by
    show w.1 * ad L ℚ_[l] d.F = ad L ℚ_[l] d.F * w.1
    rw [h_step_9457 d.F, h_step_35565]
  have hws : Commute w.1 s.1 := by
    rw [h_step_11377]; exact ((aux_lem_31514 h_step_9326 1).mul_right (aux_lem_31514 h_step_21484 (-1))).mul_right (aux_lem_31514 h_step_9326 1)
  have h_step_8781 : s ∈ aux_decl_411 {δ.1, w.1} := by
    obtain ⟨h1, h2⟩ := hsδ
    have h_step_48525 : (s : aux_sym_5046 n ℚ_[l]) ∈ Submonoid.centralizer {δ.1} := h1
    have h2' : ((s⁻¹ : GL (Fin n) ℚ_[l]) : aux_sym_5046 n ℚ_[l]) ∈ Submonoid.centralizer {δ.1} := h2
    refine ⟨show (s : aux_sym_5046 n ℚ_[l]) ∈ Submonoid.centralizer {δ.1, w.1} from
      Submonoid.mem_centralizer_iff.2 fun g hg => ?_,
      show ((s⁻¹ : GL (Fin n) ℚ_[l]) : aux_sym_5046 n ℚ_[l]) ∈ Submonoid.centralizer {δ.1, w.1} from
      Submonoid.mem_centralizer_iff.2 fun g hg => ?_⟩
    · rcases hg with rfl | rfl
      · exact Submonoid.mem_centralizer_iff.1 h_step_48525 _ (Set.mem_singleton _)
      · exact hws.eq
    · rcases hg with rfl | rfl
      · exact Submonoid.mem_centralizer_iff.1 h2' _ (Set.mem_singleton _)
      · exact hws.units_inv_right.eq
  refine ⟨h_step_43441, s, ⟨hsG, h_step_8781⟩, ?_⟩
  rw [d.tt.2.1 hB, mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq]
  refine Units.ext ?_
  simp only [Units.val_mul]
  refine aux_eq_lem_8650 hZ2 fun i _ y hy => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, d.tt.2.2 i y hy, mulVec_smul, mulVec_smul, d.tt.2.2 (-i) _ (h_step_12413 hy),
    smul_smul, ← _root_.zpow_add₀ hl, show (a : ℤ) * i + a * -i = 0 by ring, _root_.zpow_zero, one_smul]
end aux_sym_6671.aux_sym_6929
