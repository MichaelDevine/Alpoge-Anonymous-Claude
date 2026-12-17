module
public import Proofs.Measure.MeasurePrimeFilter13
public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.WittVector.WittMatrixDet25
public import Proofs.Measure.MeasureMatrixPrime6
public import Proofs.Measure.MeasureMatrixSubmoduleEq3
public import Proofs.Measure.MeasureMatrixSubmodule13

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.AuxNs3775
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 Matrix aux_sym_10207.AuxNs2450 aux_sym_10207.AuxNs829

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {X : AuxNs2134 m Ω (integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U))}
  {φ : Ω.toAuxStruct26.Hom W.M.toAuxStruct26} (hφ : aux_sym_3844.AuxNs2400 φ)

theorem finsupp_sum_of_nnreal_lem (hU : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (ok : AuxNs149 p (aux_sym_9676 U) lam) (hX : ∀ N, AuxNs3625 N → aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.ζ N) = S.aux_sym_10683 (aux_sym_9676 U) lam ι N)
    {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : nnrealDef_51 (m + 1) c) :
    aux_sym_6440.AuxNs5301 (zmodDef_34 S (m + 1) (aux_sym_10817 r (m + 1) (aux_sym_9676 U)) (fun ω α => aux_sym_4243 ι (aux_sym_253 (α : ℕ) : aux_sym_7019 p m) ω) 0)
        (aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.aux_decl_439 (-((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ)))).up)
        (zmodDef_34 S (m + 1) (aux_sym_10075 c U) (fun ω α => aux_sym_4243 ι (aux_sym_253 (α : ℕ) : aux_sym_7019 p m) ω) 1) ∧
      aux_sym_6440.AuxNs5301 (zmodDef_34 S (m + 1) (aux_sym_10817 r (m + 1) (aux_sym_9676 U)) (fun ω α => aux_sym_4243 ι (aux_sym_253 (α : ℕ) : aux_sym_7019 p m) ω) 0)
        (aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.aux_decl_439 (-((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ)))).up)
        ((X.aux_decl_439 (-∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (l : ℤ))).map hφ).up := by
  have hk : (∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (((fun _ : Fin (r + 1) => r) l : ℕ) : ℤ)) =
      (r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ) := by
    rw [Finset.smul_sum]
    simp [Finsupp.smul_single]
  have h_step_43910 : zmodDef_34 S (m + 1) (aux_sym_10817 r (m + 1) (aux_sym_9676 U)) (fun ω α => aux_sym_4243 ι (aux_sym_253 (α : ℕ) : aux_sym_7019 p m) ω) 0 =
      aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.aux_decl_439 ((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ))).up := by
    rw [← hk]
    exact finsupp_sum_lem_3 S ι hφ hU hUI ok hX (fun _ => r)
  have hneg : aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.aux_decl_439 (-((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ)))).up =
      aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.aux_decl_439 ((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ))).aux_sym_9054 := by
    rw [X.aux_eq_lem_7508]
    rfl
  rw [h_step_43910, hneg]
  refine ⟨?_, ?_⟩
  · obtain ⟨y, hy, hyΦ⟩ := MeasureMatrixNs20.finsupp_sum_eq_of_nnreal_lem_2 S ι hφ hU hUI ok hX hc
    rw [← hyΦ]
    exact (aux_sym_1256.aux_lem_13510 φ (hφ Unit)).2 hy
  · exact (aux_sym_1256.aux_lem_13510 φ (hφ Unit)).2 (X.aux_lem_31164 _ _).1

end aux_sym_10207.AuxNs829.AuxNs3775
