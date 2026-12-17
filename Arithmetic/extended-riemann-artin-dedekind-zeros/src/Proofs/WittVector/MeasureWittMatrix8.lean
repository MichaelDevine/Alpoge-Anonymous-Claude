module
public import Proofs.WittVector.MeasureWittMatrix11
public import Proofs.Measure.MeasureZmodPrime74
public import Proofs.Measure.MeasurePrimeTendstoEq2
public import Proofs.Measure.MeasurePrimeFilter13
public import Proofs.Measure.MeasureMatrixPrimeLe2
public import Proofs.Measure.MeasureMatrixSubmoduleEq5
public import Proofs.Measure.MeasureFilterEnnrealEq11

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.AuxNs2881
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_4249.aux_sym_10033 Matrix aux_sym_10207.AuxNs2450 aux_sym_10207.AuxNs829

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {X : AuxNs2134 m Ω (integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U))}
  {φ : Ω.toAuxStruct26.Hom W.M.toAuxStruct26} (hφ : aux_sym_3844.AuxNs2400 φ) {ξ : matrixZmodNnrealDef_2 W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

def matrixDef_34 (v : aux_sym_7932 p) : GL (Fin 2) (aux_sym_7932 p) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, v; 0, 1] (by simp [Matrix.det_fin_two_of])

def nnrealDef_52 (c : Fin (r + 1) → ℕ → ℝ≥0) : W.M.F := zmodDef_34 S (m + 1) (aux_sym_10075 c U) (fun ω α => aux_sym_2772 ι r α ω) 1

structure WittNnrealStruct (ξ : matrixZmodNnrealDef_2 W (m + 1)) (c : Fin (r + 1) → ℕ → ℝ≥0) (η : aux_sym_3096 p W.M) : Prop where
  aux_sym_4288 : η.AuxNs1207
  fib : ∀ s : (aux_sym_7932 p)ˣ, (s : aux_sym_7932 p) ≠ 1 →
    η.aux_sym_347 ((s : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) = ξ (aux_sym_2772 ι r) (matrixDef_314 r (WittVector.teichmuller p (s : aux_sym_7932 p))) (aux_decl_62 (m + 1) c)
  aux_sym_2285 : AuxNs4528.aux_sym_281 ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) (auxDef_3521 hφ (X := X) r).up η =
    -aux_sym_6129 (auxDef_3521 hφ (X := X) r).aux_sym_9054 (nnrealDef_52 (U := U) (m := m) S ι c)
  fld_543 : AuxNs4528.aux_sym_281 OnePoint.infty (auxDef_3521 hφ (X := X) r).aux_sym_9054 η = -aux_sym_6129 (auxDef_3521 hφ (X := X) r).up (nnrealDef_52 (U := U) (m := m) S ι c)
  dg : η.aux_sym_92 ≤ -aux_sym_6129 (auxDef_3521 hφ (X := X) r).up (nnrealDef_52 (U := U) (m := m) S ι c) - aux_sym_6129 (auxDef_3521 hφ (X := X) r).aux_sym_9054 (nnrealDef_52 (U := U) (m := m) S ι c)

theorem aux_exists_lem_278 (hr : 1 ≤ r) (hU : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (ok : AuxNs149 p (aux_sym_9676 U) lam)
    (hξ : auxDef_1628 S U lam m ξ)
    (hX : ∀ N, AuxNs3625 N → aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.ζ N) = S.aux_sym_10683 (aux_sym_9676 U) lam ι N) (hc : nnrealDef_51 (m + 1) c) :
    ∃ η : aux_sym_3096 p W.M, WittNnrealStruct S ι hφ (X := X) (U := U) ξ c η := by
  have hκ : 0 < integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U) := ok.pos
  have h1 : (finsuppSumDef_6 r) 1 = 1 := by
    unfold finsuppSumDef_6
    rw [Finsupp.finset_sum_apply, Finset.sum_eq_single (⟨1, by omega⟩ : Fin (r + 1))]
    · simp
    · intro b _ hb
      rw [Finsupp.single_apply, if_neg]
      intro h
      exact hb (Fin.ext h)
    · simp
  have hk : -finsuppSumDef_6 r ≠ 0 := by
    intro h
    have h' := congrArg (fun f : ℕ →₀ ℤ => f 1) h
    simp [Finsupp.neg_apply, h1] at h'
  have hat : ∀ a, (auxDef_3521 hφ (X := X) r).up.aux_decl_3 {a} = 0 := fun a => by
    show (aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.aux_decl_439 (-finsuppSumDef_6 r)).up).aux_decl_3 {a} = 0
    rw [aux_sym_3844.aux_eq_lem_3425]
    exact aux_sym_10207.AuxNs829.aux_eq_zero_lem_793 X hκ hk a
  obtain ⟨h_step_3933, h_step_3918⟩ := AuxNs5371.aux_eq_zero_lem_1263 S ι hφ (r := r) hU hUI ok hX
  obtain ⟨η, hfin, h_step_23817, h0, hinf, aux_sym_4448⟩ := aux_sym_10207.AuxNs829.aux_ne_zero_lem_856 (N := auxDef_3521 hφ (X := X) r) hat h_step_3933 h_step_3918
    (AuxNs5371.aux_eq_zero_lem_141 S ι hU hUI hc) (AuxNs5371.aux_lem_31597 S ι hφ hU hUI ok hX hc)
    (fun s => ξ (aux_sym_2772 ι r) (matrixDef_314 r (WittVector.teichmuller p s)) (aux_decl_62 (m + 1) c))
    (fun s => witt_of_nnreal_lem_2 S ι hφ hU hUI ok hξ hX hc s)
  exact ⟨η, hfin, fun s hs => h_step_23817 s (Units.ne_zero s) hs, h0, hinf, aux_sym_4448⟩

end aux_sym_10207.AuxNs829.AuxNs2881
