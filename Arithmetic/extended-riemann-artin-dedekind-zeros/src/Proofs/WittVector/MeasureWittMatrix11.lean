module
public import Proofs.Measure.MeasurePrimeFilter13
public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.WittVector.WittMatrixDet25
public import Proofs.Measure.MeasureMatrixPrime6
public import Proofs.Measure.MeasureMatrixZmodEq19
public import Proofs.WittVector.MeasureWittMatrix6
public import Proofs.Measure.MeasureMatrixPrime5
public import Proofs.Measure.MeasureMatrixSubmodule9
public import Proofs.Measure.MeasureMatrixSubmoduleEq3
public import Proofs.Measure.MeasureMatrixPrime7
public import Proofs.Submodule.SubmoduleZmodPrime5

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 Matrix aux_sym_10207.AuxNs2450

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {X : AuxNs2134 m Ω (integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U))}
  {φ : Ω.toAuxStruct26.Hom W.M.toAuxStruct26} (hφ : aux_sym_3844.AuxNs2400 φ)

def aux_sym_2772 (r : ℕ) : Fin (r + 1) → aux_sym_1797 → ZMod (p ^ (m + 1)) := fun l => aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p m)

def finsuppSumDef_4 (r : ℕ) : ℕ →₀ ℤ := ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) 1

def finsuppSumDef_6 (r : ℕ) : ℕ →₀ ℤ := ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (l : ℤ)

def auxDef_3521 (r : ℕ) : AuxNs5727 W.M := (X.aux_decl_439 (-finsuppSumDef_6 r)).map hφ

namespace MeasureWittNs3

theorem of_eventually_filter_lem_24 {L : Type} [aux_sym_7861 L] {x x' : ℕ → aux_sym_6440 L} {y : aux_sym_6440 L}
    (h : ∃ c : ℝ, ∀ᶠ D in atTop, aux_sym_7087 (x D) (x' D) (c / (p : ℝ) ^ D)) (h' : eventuallyFilterDef_6 p x' y) :
    eventuallyFilterDef_6 p x y := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨c + c', (hc.and hc').mono fun D hD => ?_⟩
  rw [add_div]
  exact hD.1.trans hD.2

theorem aux_lem_19651 {ξ : matrixZmodNnrealDef_2 W (m + 1)} (hξ : auxDef_1628 S U lam m ξ)
    (hX : ∀ N, AuxNs3625 N → aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.ζ N) = S.aux_sym_10683 (aux_sym_9676 U) lam ι N) (l : Fin (r + 1)) :
    matrixZmodDef_40 (S.aux_sym_113 (aux_sym_9676 U) (m + 1)) ξ (aux_sym_2772 ι r) l ((X.aux_sym_1545 l).map hφ) := by
  obtain ⟨N, hN, aux_sym_10764, hdn⟩ := hξ.1.2 ι Fin.valEmbedding l (Pi.single l 1) (by simp)
  have hsum : (∑ k : Fin (r + 1), (Pi.single l 1 : Fin (r + 1) → ZMod (p ^ (m + 1))) k •
      (aux_sym_253 (Fin.valEmbedding k) : aux_sym_7019 p m)) = aux_sym_253 (l : ℕ) := by
    simp [Pi.single_apply, ite_smul]
  have aux_sym_5944 : Function.update (fun k : Fin (r + 1) => aux_sym_4243 ι (aux_sym_253 (Fin.valEmbedding k) : aux_sym_7019 p m)) l
      (aux_sym_4243 ι (∑ k : Fin (r + 1), (Pi.single l 1 : Fin (r + 1) → ZMod (p ^ (m + 1))) k •
        (aux_sym_253 (Fin.valEmbedding k) : aux_sym_7019 p m))) = aux_sym_2772 ι r := by
    rw [hsum]
    funext k
    by_cases hk : k = l
    · subst hk
      simp [aux_sym_2772]
    · simp [Function.update_of_ne hk, aux_sym_2772]
  rw [aux_sym_5944] at hN
  have hNe : N = (X.aux_sym_1545 l).map hφ := by
    apply AuxNs5727.ext
    · rw [aux_sym_10764, hsum]
      show _ = aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.aux_sym_1545 (l : ℕ)).up
      rw [X.aux_eq_lem_13061]
      exact (hX _ (Or.inl (Submodule.fg_span_singleton _))).symm
    · rw [hdn]
      show _ = aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.aux_sym_1545 (l : ℕ)).aux_sym_9054
      rw [X.aux_eq_lem_3632]
      exact (hX _ (Or.inr (aux_lem_33376 _ _))).symm
  exact hNe ▸ hN

theorem witt_of_nnreal_lem {ξ : matrixZmodNnrealDef_2 W (m + 1)} (hξ : auxDef_1628 S U lam m ξ)
    (hX : ∀ N, AuxNs3625 N → aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.ζ N) = S.aux_sym_10683 (aux_sym_9676 U) lam ι N) (s : (aux_sym_7932 p)ˣ)
    (a : Fin (r + 1) × Fin (m + 1) → ℝ≥0) (j : ℕ) (hj : j ≤ r + 1) :
    eventuallyFilterDef_6 p (fun D => auxDef_4375 (AuxNs3775.auxDef_5832 (fun l => (X.aux_sym_1545 l).map hφ) p D (auxDef_10369 D s) j) •
        ξ (aux_sym_2772 ι r) (matrixDef_314 r (1 : AuxNs265 p)) a)
      (ξ (aux_sym_2772 ι r) (AuxNs3775.matrixPrimeDef_2 r (WittVector.teichmuller p (s : aux_sym_7932 p)) j) a) := by
  have ht : IsUnit (WittVector.teichmuller p (s : aux_sym_7932 p)) := s.isUnit.map (WittVector.teichmuller p)
  induction j with
  | zero =>
    have h0 : AuxNs3775.matrixPrimeDef_2 r (WittVector.teichmuller p (s : aux_sym_7932 p)) 0 = matrixDef_314 r (1 : AuxNs265 p) := by
      ext i l
      simp [AuxNs3775.matrixPrimeDef_2]
    refine ⟨0, Filter.Eventually.of_forall fun D => ?_⟩
    simp only [AuxNs3775.auxDef_5832, map_one, one_smul, h0, zero_div]
    exact aux_sym_7087.aux_sym_169 _ le_rfl
  | succ j ih =>
    have h_step_39101 : j < r + 1 := by omega
    obtain ⟨c, hc⟩ := ih (by omega)
    have h_step_21305 := (aux_lem_19651 S ι hφ hξ hX ⟨j, h_step_39101⟩).2
      (AuxNs3775.matrixPrimeDef_2 r (WittVector.teichmuller p (s : aux_sym_7932 p)) j) a (s ^ j)
      (AuxNs3775.aux_lem_19441 ht j)
    have aux_sym_9897 : aux_sym_4969 (⟨j, h_step_39101⟩ : Fin (r + 1)) (s ^ j)
        (AuxNs3775.matrixPrimeDef_2 r (WittVector.teichmuller p (s : aux_sym_7932 p)) j) =
        AuxNs3775.matrixPrimeDef_2 r (WittVector.teichmuller p (s : aux_sym_7932 p)) (j + 1) := by
      ext i l
      simp only [aux_sym_4969, AuxNs3775.matrixPrimeDef_2, Matrix.of_apply]
      by_cases hl : (l : ℕ) = j
      · have hl' : l = ⟨j, h_step_39101⟩ := Fin.ext hl
        subst hl'
        simp [Units.val_pow_eq_pow_val, map_pow]
      · have hl' : l ≠ ⟨j, h_step_39101⟩ := fun h => hl (by simp [h])
        have hlt : ((l : ℕ) < j + 1) ↔ ((l : ℕ) < j) := by omega
        simp only [hl', if_false, hlt]
    rw [aux_sym_9897] at h_step_21305
    refine of_eventually_filter_lem_24 ⟨c, hc.mono fun D hD => ?_⟩ h_step_21305
    have h_step_44887 : AuxNs3775.auxDef_5832 (fun l => (X.aux_sym_1545 l).map hφ) p D (auxDef_10369 D s) (j + 1) =
        ((X.aux_sym_1545 j).map hφ).tor p D (auxDef_10369 D (s ^ j)) *
          AuxNs3775.auxDef_5832 (fun l => (X.aux_sym_1545 l).map hφ) p D (auxDef_10369 D s) j := by
      simp [AuxNs3775.auxDef_5832, auxDef_10369, map_pow]
    rw [h_step_44887, map_mul, mul_smul]
    exact aux_sym_7087.smul _ hD

end MeasureWittNs3

open MeasureWittNs3 in
theorem witt_of_nnreal_lem_2 (hU : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (ok : AuxNs149 p (aux_sym_9676 U) lam) {ξ : matrixZmodNnrealDef_2 W (m + 1)}
    (hξ : auxDef_1628 S U lam m ξ)
    (hX : ∀ N, AuxNs3625 N → aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.ζ N) = S.aux_sym_10683 (aux_sym_9676 U) lam ι N)
    {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : nnrealDef_51 (m + 1) c) (s : (aux_sym_7932 p)ˣ) :
    eventuallyFilterDef_6 p (fun D => auxDef_4375 ((auxDef_3521 hφ (X := X) r).tor p D (auxDef_10369 D s))⁻¹ •
        zmodDef_34 S (m + 1) (aux_sym_10075 c U) (fun ω α => aux_sym_2772 ι r α ω) 1)
      (ξ (aux_sym_2772 ι r) (matrixDef_314 r (WittVector.teichmuller p (s : aux_sym_7932 p))) (aux_decl_62 (m + 1) c)) := by
  have ht : IsUnit (WittVector.teichmuller p (s : aux_sym_7932 p)) := s.isUnit.map (WittVector.teichmuller p)
  obtain ⟨y, hy, hyΦ⟩ := AuxNs3775.aux_lem_682 S ι hφ hU hUI ok hX hc
  have h_step_22013 : aux_sym_2222 hφ y = zmodDef_34 S (m + 1) (aux_sym_10075 c U) (fun ω α => aux_sym_2772 ι r α ω) 1 := hyΦ
  have hstart : zmodDef_34 S (m + 1) (aux_sym_10075 c U) (fun ω α => aux_sym_2772 ι r α ω) 1 =
      ξ (aux_sym_2772 ι r) (matrixDef_314 r (1 : AuxNs265 p)) (aux_decl_62 (m + 1) c) :=
    AuxNs3775.eq_of_nnreal_lem_221 S ι hU hUI hξ hc
  have hfin : ξ (aux_sym_2772 ι r) (AuxNs3775.matrixPrimeDef_2 r (WittVector.teichmuller p (s : aux_sym_7932 p)) (r + 1))
      (aux_decl_62 (m + 1) c) = ξ (aux_sym_2772 ι r) (matrixDef_314 r (WittVector.teichmuller p (s : aux_sym_7932 p))) (aux_decl_62 (m + 1) c) :=
    AuxNs3775.eq_of_nnreal_lem_163 S ι hξ ht (aux_decl_62 (m + 1) c)
  have hchain := witt_of_nnreal_lem S ι hφ hξ hX s (aux_decl_62 (m + 1) c) (r + 1) le_rfl
  rw [hfin] at hchain
  obtain ⟨c₀, hc₀⟩ := AuxNs3775.finsupp_sum_lem_11 X r hy (fun D => auxDef_10369 D s)
  refine of_eventually_filter_lem_24 ⟨c₀, hc₀.mono fun D hD => ?_⟩ hchain
  have h1 := (aux_iff_lem_240 hφ).2 (hD ())
  rw [aux_eq_lem_3124, aux_eq_lem_3124, h_step_22013, map_inv, AuxNs5727.aux_eq_lem_6581 _ hφ, AuxNs3775.aux_eq_lem_12871 hφ, hstart] at h1
  rw [hstart]
  exact h1

theorem aux_eq_lem_2641 (hU : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (ok : AuxNs149 p (aux_sym_9676 U) lam)
    (hX : ∀ N, AuxNs3625 N → aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.ζ N) = S.aux_sym_10683 (aux_sym_9676 U) lam ι N) :
    (auxDef_3521 hφ (X := X) r).aux_sym_9054 =
        zmodDef_34 S (m + 1) (fun i => (i : ℕ) • aux_sym_9833.Cone.auxDef_5939 (m + 1) (aux_sym_9676 U)) (fun ω α => aux_sym_2772 ι r α ω) 0 ∧
      (auxDef_3521 hφ (X := X) r).aux_sym_9054 = zmodDef_173 S (m + 1) (auxDef_280 r (m + 1) (aux_sym_9676 U)) (fun ω α => aux_sym_2772 ι r α ω) := by
  have hdn : (auxDef_3521 hφ (X := X) r).aux_sym_9054 = aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.aux_decl_439 (finsuppSumDef_6 r)).up := by
    show aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.aux_decl_439 (-finsuppSumDef_6 r)).aux_sym_9054 = _
    rw [X.aux_eq_lem_7508]
    rfl
  have hb : zmodDef_34 S (m + 1) (fun i => (i : ℕ) • aux_sym_9833.Cone.auxDef_5939 (m + 1) (aux_sym_9676 U))
      (fun ω α => aux_sym_2772 ι r α ω) 0 = aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.aux_decl_439 (finsuppSumDef_6 r)).up :=
    AuxNs3775.finsupp_sum_lem_3 S ι hφ hU hUI ok hX (fun i => (i : ℕ))
  have hinf : zmodDef_173 S (m + 1) (auxDef_280 r (m + 1) (aux_sym_9676 U)) (fun ω α => aux_sym_2772 ι r α ω) =
      zmodDef_34 S (m + 1) (fun i => (i : ℕ) • aux_sym_9833.Cone.auxDef_5939 (m + 1) (aux_sym_9676 U)) (fun ω α => aux_sym_2772 ι r α ω) 0 := by
    unfold zmodDef_173 zmodDef_34 aux_sym_8814
    have hUT : (auxDef_280 r (m + 1) (aux_sym_9676 U) ∘ Fin.rev) = fun i : Fin (r + 1) => (i : ℕ) • aux_sym_9833.Cone.auxDef_5939 (m + 1) (aux_sym_9676 U) := by
      funext i
      have hi : r - (r + 1 - ((i : ℕ) + 1)) = (i : ℕ) := by omega
      simp only [Function.comp, auxDef_280, Fin.val_rev, hi]
    rw [hUT]
    congr 1
    funext ω
    simp [aux_eq_lem_9915]
  exact ⟨hdn.trans hb.symm, hdn.trans (hb.symm.trans hinf.symm)⟩

theorem aux_lem_12668 (hU : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (ok : AuxNs149 p (aux_sym_9676 U) lam)
    (hX : ∀ N, AuxNs3625 N → aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.ζ N) = S.aux_sym_10683 (aux_sym_9676 U) lam ι N) :
    (auxDef_3521 hφ (X := X) r).up ⊞₂ zmodDef_34 S (m + 1) (aux_sym_10817 r (m + 1) (aux_sym_9676 U)) (fun ω α => aux_sym_2772 ι r α ω) 0 =
      zmodDef_34 S (m + 1) (auxDef_280 r (m + 1) (aux_sym_9676 U)) (fun ω α => aux_sym_2772 ι r α ω) 0 := by
  have hV : zmodDef_34 S (m + 1) (aux_sym_10817 r (m + 1) (aux_sym_9676 U)) (fun ω α => aux_sym_2772 ι r α ω) 0 =
      aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.aux_decl_439 (∑ l : Fin (r + 1), Finsupp.single (l : ℕ) ((r : ℕ) : ℤ))).up :=
    AuxNs3775.finsupp_sum_lem_3 S ι hφ hU hUI ok hX (fun _ => r)
  have hUt : zmodDef_34 S (m + 1) (auxDef_280 r (m + 1) (aux_sym_9676 U)) (fun ω α => aux_sym_2772 ι r α ω) 0 =
      aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.aux_decl_439 (∑ l : Fin (r + 1), Finsupp.single (l : ℕ) ((r - (l : ℕ) : ℕ) : ℤ))).up :=
    AuxNs3775.finsupp_sum_lem_3 S ι hφ hU hUI ok hX (fun l => r - (l : ℕ))
  have hk : -finsuppSumDef_6 r + ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) ((r : ℕ) : ℤ) =
      ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) ((r - (l : ℕ) : ℕ) : ℤ) := by
    rw [finsuppSumDef_6, neg_add_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finsupp.single_sub, Nat.cast_sub (Nat.lt_succ_iff.mp l.2)]
  rw [hV, hUt, ← hk, aux_eq_lem_8072 X, aux_sym_3844.aux_sym_1736]
  rfl

theorem of_nnreal_lem_242 (hU : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (ok : AuxNs149 p (aux_sym_9676 U) lam)
    (hX : ∀ N, AuxNs3625 N → aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.ζ N) = S.aux_sym_10683 (aux_sym_9676 U) lam ι N)
    {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : nnrealDef_51 (m + 1) c) :
    aux_sym_6440.AuxNs5301 (zmodDef_34 S (m + 1) (aux_sym_10817 r (m + 1) (aux_sym_9676 U)) (fun ω α => aux_sym_2772 ι r α ω) 0)
        (aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.aux_decl_439 (-((r : ℤ) • finsuppSumDef_4 r))).up)
        (zmodDef_34 S (m + 1) (aux_sym_10075 c U) (fun ω α => aux_sym_2772 ι r α ω) 1) ∧
      aux_sym_6440.AuxNs5301 (zmodDef_34 S (m + 1) (aux_sym_10817 r (m + 1) (aux_sym_9676 U)) (fun ω α => aux_sym_2772 ι r α ω) 0)
        (aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.aux_decl_439 (-((r : ℤ) • finsuppSumDef_4 r))).up) (auxDef_3521 hφ (X := X) r).up :=
  AuxNs3775.finsupp_sum_of_nnreal_lem S ι hφ hU hUI ok hX hc

end aux_sym_10207.AuxNs829
