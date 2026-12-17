module

public import Proofs.WittVector.WittMatrixDet28
public import Proofs.Measure.MeasureTendstoNhdsDefs3
public import Proofs.General.NnrealEq13
public import Proofs.ZMod.ZmodPrimeNnrealDefs3
public import Proofs.Measure.MeasurableMeasureIntegral75
public import Proofs.Measure.MeasureZmodPrime96
public import Proofs.Measure.MeasureAlgHomSubgroup2
public import Proofs.Measure.MeasureMatrixTendsto17
public import Proofs.Measure.MeasurableMeasureTendstoEq4

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs100
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_10207.AuxNs2450
open aux_sym_4249.AuxNs4096 (AuxNs285 aux_sym_7087 aux_sym_2222)

namespace AuxNs1313

variable {p : ℕ} [Fact p.Prime]

theorem witt_matrix_lem_6 {B : Type} [Fintype B] [DecidableEq B] (l : B) (t : (aux_sym_1256.aux_sym_7932 p)ˣ) :
    IsUnit (Matrix.diagonal (Function.update 1 l (WittVector.teichmuller p (t : aux_sym_1256.aux_sym_7932 p)))).det := by
  rw [Matrix.det_diagonal]
  refine Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one fun k _ => ?_
  rcases eq_or_ne k l with rfl | hk
  · rw [Function.update_self]
    exact t.isUnit.map (WittVector.teichmuller p)
  · rw [Function.update_of_ne hk]
    exact isUnit_one

theorem witt_matrix_lem_4 {A σ : Type} [Fintype A] [DecidableEq A] (l : A) (t : (aux_sym_1256.aux_sym_7932 p)ˣ)
    (w : Matrix σ A (AuxNs265 p)) :
    w * Matrix.diagonal (Function.update 1 l (WittVector.teichmuller p (t : aux_sym_1256.aux_sym_7932 p))) = aux_sym_4969 l t w := by
  ext α k
  rw [Matrix.mul_diagonal, aux_sym_4969, Matrix.of_apply]
  rcases eq_or_ne k l with rfl | hk
  · rw [Function.update_self, ite_eq_left rfl, mul_comm]
  · rw [Function.update_of_ne hk, ite_eq_right hk, Pi.one_apply, mul_one]

theorem aux_lem_682 {W : aux_sym_1256.zmodPrimeDef_17 p} (u : (aux_sym_4249.AuxNs4096.aux_sym_340 W.M)ˣ) :
    ∃ (Φ : W.M.toAuxStruct26.Hom W.M.toAuxStruct26) (hΦ : aux_sym_3844.AuxNs2400 Φ), ∀ x, aux_sym_2222 hΦ x = aux_sym_4249.AuxNs4096.auxDef_4375 u • x := by
  obtain ⟨Φ, hΦ, app⟩ := aux_sym_3844.aux_eq_lem_6104 u
  exact ⟨Φ, hΦ, fun x => aux_sym_6440.ext (funext fun s => by rw [aux_sym_4249.AuxNs4096.aux_eq_lem_7943, aux_sym_4249.AuxNs4096.aux_eq_lem_12919, app])⟩

theorem eventually_filter_le_lem_107 (c : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ D : ℕ in atTop, c / (p : ℝ) ^ D ≤ ε :=
  (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt
    (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt))).eventually (ge_mem_nhds hε)

end AuxNs1313

open AuxNs1313 in
theorem aux_lem_33027 : AuxNs1313 := by
  intro p _ _ _ _ _ ξ _ _ _ _ rule _ _ _ l t
  refine ⟨witt_matrix_lem_6 l t, fun Z I τ _ _ L a aux_sym_5944 hL => ⟨Z, aux_sym_5944, fun ε hε => ?_⟩⟩
  obtain ⟨N, -, aux_sym_8479⟩ := rule.aux_sym_2624 Z l aux_sym_5944
  choose c hc using fun i => aux_sym_8479 (L i) (a i) t (hL i)
  obtain ⟨D, hD⟩ := ((eventually_all.2 hc).and (eventually_all.2 fun i => eventually_filter_le_lem_107 (p := p) (c i) hε)).exists
  obtain ⟨Φ, hΦ, h_step_34320⟩ := aux_lem_682 (N.tor p D (auxDef_10369 D t))
  obtain ⟨Ψ, hΨ, h_step_30419⟩ := aux_lem_682 (N.tor p D (auxDef_10369 D t))⁻¹
  refine ⟨Φ, Ψ, hΦ, hΨ, fun y => ?_, fun i => ?_⟩
  · rw [h_step_30419, h_step_34320, smul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
  · rw [h_step_34320, witt_matrix_lem_4]
    exact (hD.1 i).mono (hD.2 i)

end aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs100
