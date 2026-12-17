module
public import Proofs.WittVector.MeasureWittMatrix8
public import Proofs.Topology.PrimeTendstoEventuallyLe3
public import Proofs.Measure.MeasurePolyTendstoLe3
public import Proofs.Measure.MeasureFilterContinuousEq3

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.AuxNs4647.AuxNs3349
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_4249.aux_sym_10033 Matrix aux_sym_10207.AuxNs2450 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs829.AuxNs2881

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {X : AuxNs2134 m Ω (integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U))}
  {φ : Ω.toAuxStruct26.Hom W.M.toAuxStruct26} (hφ : aux_sym_3844.AuxNs2400 φ) {ξ : matrixZmodNnrealDef_2 W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}


omit [NeZero p] in
private theorem eventually_filter_lem_25 {P : OnePoint (aux_sym_7932 p) → Prop}
    (h : ∀ s : (aux_sym_7932 p)ˣ, (s : aux_sym_7932 p) ≠ 1 → P ((s : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))) : ∀ᶠ s in Filter.cofinite, P s := by
  rw [Filter.eventually_cofinite]
  refine (Set.toFinite ({OnePoint.infty, ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)), ((1 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))} :
    Set (OnePoint (aux_sym_7932 p)))).subset ?_
  intro s hs
  induction s using OnePoint.rec with
  | infty => simp
  | coe t =>
    by_cases h0 : t = 0
    · simp [h0]
    by_cases h1 : t = 1
    · simp [h1]
    exact absurd (h (Units.mk0 t h0) h1) hs

theorem aux_eq_lem_10662 (hU : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (ok : AuxNs149 p (aux_sym_9676 U) lam)
    (hξ : auxDef_1628 S U lam m ξ)
    (hX : ∀ N, AuxNs3625 N → aux_sym_3844.aux_decl_926 φ (hφ Unit) (X.ζ N) = S.aux_sym_10683 (aux_sym_9676 U) lam ι N) (hc : nnrealDef_51 (m + 1) c)
    {η : aux_sym_3096 p W.M} (hη : WittNnrealStruct S ι hφ (X := X) (U := U) ξ c η) {w : W.M.F}
    (hw : (auxDef_3521 hφ (X := X) r).AuxNs5301 w) :
    aux_sym_6129 (AuxNs4528.aux_sym_2745 _ w) η = aux_sym_6129 w (nnrealDef_52 (U := U) (m := m) S ι c) := by
  classical
  haveI : Infinite (OnePoint (aux_sym_7932 p)) := Infinite.of_injective _ OnePoint.coe_injective
  have hfix : ∀ (D : ℕ) (t : (aux_sym_7932 p)ˣ), auxDef_4375 ((auxDef_3521 hφ (X := X) r).tor p D t)⁻¹ • w = w := by
    intro D t
    refine aux_sym_4249.AuxNs4096.aux_eq_lem_16080 fun a => ?_
    rw [← map_inv, AuxNs5727.aux_eq_lem_13575]
    exact AuxNs5727.aux_lem_17870 (hw a) _
  have h_step_27422 : ∀ s : (aux_sym_7932 p)ˣ, (s : aux_sym_7932 p) ≠ 1 →
      aux_sym_6129 w (η.aux_sym_347 ((s : aux_sym_7932 p) : OnePoint (aux_sym_7932 p))) = aux_sym_6129 w (nnrealDef_52 (U := U) (m := m) S ι c) := by
    intro s hs
    rw [hη.fib s hs]
    obtain ⟨c', hc'⟩ := witt_of_nnreal_lem_2 S ι hφ hU hUI ok hξ hX hc s
    have lim : Tendsto (fun D : ℕ => aux_sym_2804 w * (|c'| / (p : ℝ) ^ D * √(aux_sym_4249.aux_sym_127 (W.M.Sub Unit))))
        atTop (𝓝 0) := by
      simpa using ((aux_sym_10207.AuxNs2450.AuxNs3848.aux_sym_7972 p |c'|).mul_const
        (√(aux_sym_4249.aux_sym_127 (W.M.Sub Unit)))).const_mul (aux_sym_2804 w)
    have hle : |aux_sym_6129 w (ξ (aux_sym_2772 ι r) (matrixDef_314 r (WittVector.teichmuller p (s : aux_sym_7932 p))) (aux_decl_62 (m + 1) c)) -
        aux_sym_6129 w (nnrealDef_52 (U := U) (m := m) S ι c)| ≤ 0 := by
      refine ge_of_tendsto lim ?_
      filter_upwards [hc'] with D hD
      have hpos : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D
      have hd := aux_sym_10207.AuxNs2450.AuxNs3848.dist_le_lem_74 (div_nonneg (abs_nonneg c') hpos.le)
        (hD.mono (div_le_div_of_nonneg_right (le_abs_self c') hpos.le))
      have he : aux_sym_6129 w (nnrealDef_52 (U := U) (m := m) S ι c) =
          aux_sym_6129 w (auxDef_4375 ((auxDef_3521 hφ (X := X) r).tor p D (auxDef_10369 D s))⁻¹ • nnrealDef_52 (U := U) (m := m) S ι c) := by
        conv_rhs => rw [← hfix D (auxDef_10369 D s)]
        rw [AuxNs723.aux_sym_3973]
      rw [he]
      refine (aux_le_lem_3977 _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (aux_sym_6881 _))
      rw [dist_comm]
      exact hd
    have h0 := abs_nonpos_iff.mp hle
    linarith
  have aux_sym_398 : ∀ᶠ s in cofinite, aux_sym_6129 ((AuxNs4528.aux_sym_2745 _ w : aux_sym_3096 p W.M).aux_sym_347 s) (η.aux_sym_347 s) = aux_sym_6129 w (nnrealDef_52 (U := U) (m := m) S ι c) :=
    eventually_filter_lem_25 fun s hs => by rw [AuxNs4528.aux_eq_lem_12057]; exact h_step_27422 s hs
  exact tendsto_nhds_unique (AuxNs4528.tendsto_nhds_lem_252 (AuxNs4528.aux_sym_2745 _ w) η)
    (tendsto_const_nhds.congr' (aux_sym_398.mono fun s h => h.symm))

end aux_sym_10207.AuxNs829.AuxNs4647.AuxNs3349
