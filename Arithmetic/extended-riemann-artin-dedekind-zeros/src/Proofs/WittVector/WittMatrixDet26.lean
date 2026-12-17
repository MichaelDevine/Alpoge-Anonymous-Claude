module

public import Proofs.WittVector.WittMatrixDet28
public import Proofs.Measure.MeasureTendstoNhdsDefs3
public import Proofs.General.NnrealEq13
public import Proofs.ZMod.ZmodPrimeNnrealDefs3
public import Proofs.Measure.MeasureZmodPrime96
public import Proofs.Measure.MeasurableMeasureIntegral75
public import Proofs.Measure.MeasureMatrixTendsto17
public import Proofs.Measure.MeasureMatrixSubmoduleIff2
public import Proofs.Measure.MeasureAlgHomSubgroup2

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs100
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_10207.AuxNs2450
open aux_sym_4249.AuxNs4096 (AuxNs285 aux_sym_7087 aux_sym_2222)

namespace AuxNs6430

variable {p : ℕ} [Fact p.Prime] {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ}

theorem of_matrix_lem_45 {σ B : Type} [Fintype B] [DecidableEq B] {L : Matrix σ B (AuxNs265 p)} {g : Matrix B B (AuxNs265 p)}
    (hL : AuxNs564 L) (hg : IsUnit g.det) : AuxNs564 (L * g) := by
  set r : AuxNs265 p →+* aux_sym_1256.aux_sym_7932 p := WittVector.constantCoeff with hr
  have hu : IsUnit (g.map r) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    simpa [RingHom.map_det] using hg.map r
  have hinj : LinearMap.ker (Matrix.vecMulLinear (g.map r)) = ⊥ :=
    LinearMap.ker_eq_bot.2 (Matrix.vecMul_injective_of_isUnit hu)
  have key := hL.map' _ hinj
  unfold AuxNs564
  convert key using 1
  ext α l
  simp only [Matrix.mul_apply, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Function.comp_apply, Matrix.map_apply]
  simp only [hr, ← WittVector.constantCoeff_apply, map_sum, map_mul]

theorem aux_eq_lem_13176 (x : W.M.F) : aux_sym_2222 (aux_sym_3844.AuxNs2400.aux_decl_6 W.M) x = x := aux_sym_6440.ext (funext fun _ => rfl)

theorem aux_lem_1363 {φ ψ : W.M.toAuxStruct26.Hom W.M.toAuxStruct26} (hφ : aux_sym_3844.AuxNs2400 φ) (hψ : aux_sym_3844.AuxNs2400 ψ) (x : W.M.F) :
    aux_sym_2222 (hφ.comp hψ) x = aux_sym_2222 hψ (aux_sym_2222 hφ x) := aux_sym_6440.ext (funext fun _ => rfl)

theorem aux_lem_32427 (x : W.M.F) {c : ℝ} (hc : 0 ≤ c) : aux_sym_7087 x x c :=
  ⟨fun _ => x.anti (sub_le_self _ hc), fun _ => x.anti (sub_le_self _ hc)⟩

theorem aux_lem_17280 {x y z : W.M.F} {c c' : ℝ} (h : aux_sym_7087 x y c) (h' : aux_sym_7087 y z c') : aux_sym_7087 x z (c + c') :=
  ⟨fun a => (h.1 a).trans ((h'.1 (a - c)).trans_eq (congrArg z.step (by ring))),
    fun a => (h'.2 a).trans ((h.2 (a - c')).trans_eq (congrArg x.step (by ring)))⟩

theorem aux_lem_6731 (ξ : matrixZmodNnrealDef_2 W n) {B : Type} [Fintype B] [DecidableEq B] :
    AuxNs3684 ξ (1 : Matrix B B (AuxNs265 p)) := by
  refine ⟨by simp, fun Z I τ _ _ L a aux_sym_5944 _ => ⟨Z, aux_sym_5944, fun ε hε => ?_⟩⟩
  refine ⟨AuxStruct26.Hom.aux_decl_6 _, AuxStruct26.Hom.aux_decl_6 _, aux_sym_3844.AuxNs2400.aux_decl_6 W.M, aux_sym_3844.AuxNs2400.aux_decl_6 W.M, fun y => by rw [aux_eq_lem_13176, aux_eq_lem_13176],
    fun i => ?_⟩
  rw [aux_eq_lem_13176, Matrix.mul_one]
  exact aux_lem_32427 _ hε.le

theorem aux_lem_17816 (ξ : matrixZmodNnrealDef_2 W n) {B : Type} [Fintype B] [DecidableEq B] {g h : Matrix B B (AuxNs265 p)}
    (hg : AuxNs3684 ξ g) (hh : AuxNs3684 ξ h) : AuxNs3684 ξ (g * h) := by
  refine ⟨by rw [Matrix.det_mul]; exact hg.1.mul hh.1, fun Z I τ _ _ L a aux_sym_5944 hL => ?_⟩
  obtain ⟨h_step_41180, h_step_29080, aux_sym_10014⟩ := hh.2 Z (fun i => L i * g) a aux_sym_5944 (fun i => of_matrix_lem_45 (hL i) hg.1)
  obtain ⟨aux_sym_4126, h_step_6029, aux_sym_6568⟩ := hg.2 h_step_41180 L a h_step_29080 hL
  refine ⟨aux_sym_4126, h_step_6029, fun ε hε => ?_⟩
  obtain ⟨h_step_1404, h_step_42137, h_step_18659, h_step_5944, h_step_29499, h_step_42912⟩ := aux_sym_10014 (ε / 2) (half_pos hε)
  obtain ⟨h_step_8258, h_step_21384, h_step_27119, h_step_44388, h_step_17951, h_step_36685⟩ := aux_sym_6568 (ε / 2) (half_pos hε)
  refine ⟨h_step_1404.comp h_step_8258, h_step_21384.comp h_step_42137, h_step_27119.comp h_step_18659, h_step_5944.comp h_step_44388, fun y => ?_, fun i => ?_⟩
  · rw [aux_lem_1363 h_step_5944 h_step_44388, aux_lem_1363 h_step_27119 h_step_18659, h_step_17951, h_step_29499]
  · have step := aux_lem_17280 ((AuxNs4096.aux_iff_lem_240 h_step_18659).2 (h_step_36685 i)) (h_step_42912 i)
    rw [add_halves, ← aux_lem_1363 h_step_27119 h_step_18659, Matrix.mul_assoc] at step
    exact step

end AuxNs6430

theorem aux_lem_28623 : AuxNs6430 := by
  intro p _ _ W n ζ ξ κ _ _ _ _ B _ _
  exact ⟨AuxNs6430.aux_lem_6731 ξ, fun _ _ hg hh => AuxNs6430.aux_lem_17816 ξ hg hh⟩

end aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs100
