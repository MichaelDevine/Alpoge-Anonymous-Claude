module

public import Proofs.WittVector.WittMatrixDet22
public import Proofs.Measure.MeasureTendstoNhdsDefs3
public import Proofs.General.NnrealEq13
public import Proofs.ZMod.ZmodPrimeNnrealDefs3
public import Proofs.Measure.MeasurableMeasureIntegral75
public import Proofs.Measure.MeasureAlgHomSubgroup2
public import Proofs.Measure.MeasureFilterContinuousEq3
public import Proofs.Measure.MeasureFilterDist26
public import Proofs.Measure.MeasureFilterEnnrealEq11

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs100
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_10207.AuxNs2450
open aux_sym_4249.AuxNs4096 (AuxNs285 aux_sym_7087 aux_sym_2222)

private theorem aux_eq_lem_8815 (lim : AuxNs3848) {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} (aux_sym_1256.aux_sym_7932 p)} {x y : M.F}
    (C : ℝ) (h : ∀ ε > 0, aux_sym_7087 x y (C * ε)) : x = y := by
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  refine (lim p M fun _ => x).2.1 x y ⟨0, .of_forall fun D => aux_sym_7087.aux_sym_169 x (by simp)⟩ ⟨C, .of_forall fun D => ?_⟩
  have e := h (1 / (p : ℝ) ^ D) (by positivity)
  rwa [mul_one_div] at e

private theorem aux_lem_9340 {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} (aux_sym_1256.aux_sym_7932 p)} {x y : M.F} {c : ℝ} (t : ℝ≥0) (h : aux_sym_7087 x y c) : aux_sym_7087 (t • x) (t • y) (t * c) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_10020.nnreal_eq_zero_lem_2]
    exact aux_sym_7087.aux_sym_169 _ (by simp)
  have tpos : (0 : ℝ) < t := by positivity
  refine ⟨fun a => ?_, fun a => ?_⟩ <;> rw [aux_sym_6440.aux_sym_10291 ht, aux_sym_6440.aux_sym_10291 ht]
  · convert h.1 (a / t) using 2
    field_simp
  · convert h.2 (a / t) using 2
    field_simp

private theorem matrix_lem_148 {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] :
    AuxNs564 (1 : Matrix σ σ (AuxNs265 p)) := by
  have e : (fun α l => ((1 : Matrix σ σ (AuxNs265 p)) α l).coeff 0) = fun α => Pi.basisFun (aux_sym_1256.aux_sym_7932 p) σ α := by
    ext α l
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    split_ifs <;> simp
  unfold AuxNs564
  rw [e]
  exact (Pi.basisFun _ _).linearIndependent

theorem aux_lem_20813 : auxDef_5487 := by
  intro lim p _ _ W n ζ ξ κ _ _ ex rule tr
  obtain ⟨κ₁, l, z⟩ := ex.zeta
  classical
  refine ⟨fun {A σ} _ _ _ Z w a b aux_sym_5944 hw => ?_, fun {A σ} _ _ _ Z w t a aux_sym_5944 hw => ?_⟩
  · obtain ⟨E, hE, aux_sym_3679⟩ := tr (I := Fin 3) (τ := fun _ => σ) Z w (fun _ => 1) ![a, b, a + b] aux_sym_5944 hw
      fun _ => matrix_lem_148
    refine aux_eq_lem_8815 lim 3 fun ε hε => ?_
    obtain ⟨Φ, Ψ, hΦ, hΨ, -, hN⟩ := aux_sym_3679 ε hε
    have n0 := hN 0
    have n1 := hN 1
    have aux_sym_6544 := hN 2
    simp only [Matrix.one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, rule.base E _ hE, z.add E a b hE] at n0 n1 aux_sym_6544
    rw [aux_sym_2222, aux_sym_3844.aux_sym_1736] at aux_sym_6544
    have := aux_sym_6544.symm.trans (n0.box n1)
    exact this.mono (by linarith)
  · obtain ⟨E, hE, aux_sym_3679⟩ := tr (I := Fin 2) (τ := fun _ => σ) Z w (fun _ => 1) ![a, t • a] aux_sym_5944 hw
      fun _ => matrix_lem_148
    refine aux_eq_lem_8815 lim (1 + t) fun ε hε => ?_
    obtain ⟨Φ, Ψ, hΦ, hΨ, -, hN⟩ := aux_sym_3679 ε hε
    have n0 := hN 0
    have n1 := hN 1
    simp only [Matrix.one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, rule.base E _ hE,
      z.smul E t a hE] at n0 n1
    rw [aux_sym_2222, aux_sym_3844.aux_sym_10195] at n1
    have := n1.symm.trans (aux_lem_9340 t n0)
    exact this.mono (by nlinarith)

end aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs100
