module

public import Proofs.WittVector.MeasureWittMatrix8
public import Proofs.Measure.MeasureMatrixZmodEqZero
import Proofs.Measure.MeasureSubmoduleLinIndepLe5
import Proofs.Submodule.SubmoduleLinearMapZmod19

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.AuxNs2881.AuxNs4303
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_4249.aux_sym_10033 Matrix aux_sym_10207.AuxNs2450 aux_sym_10207.AuxNs829

namespace MeasureMatrixNs61

variable {p : ℕ} [Fact p.Prime] [NeZero p] {m r : ℕ} (ι : ℕ ↪ ℕ)

theorem aux_lem_24835 : AuxNs2909 fun ω (α : Fin (r + 1)) => aux_sym_2772 (p := p) (m := m) ι r α ω := by
  have h := aux_lem_18355 (ι := ι) (1 : aux_sym_2902 p m) (r + 1)
  have e : (fun ω (l : Fin (r + 1)) => aux_sym_4243 ι (aux_sym_1256.aux_sym_53 (1 : aux_sym_2902 p m) l) ω) =
      fun ω α => aux_sym_2772 (p := p) (m := m) ι r α ω := by
    funext ω l
    simp only [aux_sym_2772]
    rw [AuxNs1518.aux_lem_32901]
  rwa [e] at h

end MeasureMatrixNs61

open MeasureMatrixNs61

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {X : AuxNs2134 m Ω (integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U))}
  {φ : Ω.toAuxStruct26.Hom W.M.toAuxStruct26} (hφ : aux_sym_3844.AuxNs2400 φ) {ξ : matrixZmodNnrealDef_2 W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem aux_sym_35 (hU : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (ok : AuxNs149 p (aux_sym_9676 U) lam) (hξ : auxDef_1628 S U lam m ξ)
    (hX : ∀ N, AuxNs3625 N → aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.ζ N) = S.aux_sym_10683 (aux_sym_9676 U) lam ι N) (hc : nnrealDef_51 (m + 1) c)
    {η : aux_sym_3096 p W.M} (hη : WittNnrealStruct S ι hφ (X := X) (U := U) ξ c η) :
    ∀ s, aux_sym_34 (fun (ω : aux_sym_1797) (α : Fin (r + 1)) => aux_sym_2772 (p := p) (m := m) ι r α ω) (η.aux_sym_347 s) := by
  intro s g hg
  have hunif := aux_lem_24835 (p := p) (m := m) (r := r) ι
  set η' := AuxNs4528.hom (W.act.hom g) (W.fld_1840 g Unit) η with aux_sym_600
  have h_step_23817 : ∀ t, η'.aux_sym_347 t = g • η.aux_sym_347 t := fun t => by
    rw [aux_sym_600, AuxNs4528.aux_eq_lem_14799]
    rfl
  have key : ∀ u : aux_sym_7932 p, u ≠ 0 → u ≠ 1 →
      η'.aux_sym_347 (u : OnePoint (aux_sym_7932 p)) = η.aux_sym_347 (u : OnePoint (aux_sym_7932 p)) := by
    intro u h0 h1
    rw [h_step_23817]
    have e1 := hη.fib (Units.mk0 u h0) h1
    simp only [Units.val_mk0] at e1
    rw [e1]
    exact aux_lem_1174 S (Z := aux_sym_2772 (p := p) (m := m) ι r) hU hUI ok hξ hc hunif _ g hg
  haveI : Infinite (OnePoint (aux_sym_7932 p)) := Infinite.of_injective _ OnePoint.coe_injective
  have aux_sym_398 : ∀ᶠ t in Filter.cofinite, η'.aux_sym_347 t = η.aux_sym_347 t := by
    rw [Filter.eventually_cofinite]
    refine (Set.toFinite ({OnePoint.infty, ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)),
      ((1 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))} : Set (OnePoint (aux_sym_7932 p)))).subset ?_
    intro t ht
    induction t using OnePoint.rec with
    | infty => simp
    | coe u =>
      by_contra hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hmem
      obtain ⟨-, n0, n1⟩ := hmem
      exact ht (key u (fun h => n0 (by rw [h])) (fun h => n1 (by rw [h])))
  have h_step_11541 : aux_sym_6129 η' η = aux_sym_6129 η' η' :=
    tendsto_nhds_unique (AuxNs4528.tendsto_nhds_lem_252 (ξ := η') (η := η))
      ((AuxNs4528.tendsto_nhds_lem_252 (ξ := η') (η := η')).congr' (aux_sym_398.mono fun t ht => by
        show aux_sym_6129 (η'.aux_sym_347 t) (η'.aux_sym_347 t) = aux_sym_6129 (η'.aux_sym_347 t) (η.aux_sym_347 t)
        rw [ht]))
  have h_step_11716 : aux_sym_6129 η' η = aux_sym_6129 η η :=
    tendsto_nhds_unique (AuxNs4528.tendsto_nhds_lem_252 (ξ := η') (η := η))
      ((AuxNs4528.tendsto_nhds_lem_252 (ξ := η) (η := η)).congr' (aux_sym_398.mono fun t ht => by
        show aux_sym_6129 (η.aux_sym_347 t) (η.aux_sym_347 t) = aux_sym_6129 (η'.aux_sym_347 t) (η.aux_sym_347 t)
        rw [ht]))
  have hd : dist η' η ^ 2 = 0 := by
    rw [dist_lem, ← aux_sym_2604, ← aux_sym_2604]
    linarith
  have h0 : dist η' η = 0 := (pow_eq_zero_iff two_ne_zero).1 hd
  have hs := AuxNs4528.dist_le_lem_139 (ξ := η') (η := η) (s := s)
  rw [h0] at hs
  rw [← h_step_23817]
  exact dist_le_zero.1 hs

end aux_sym_10207.AuxNs829.AuxNs2881.AuxNs4303
