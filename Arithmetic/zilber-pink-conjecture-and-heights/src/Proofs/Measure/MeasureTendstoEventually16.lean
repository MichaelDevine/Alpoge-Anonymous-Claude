module
public import Proofs.Measure.MeasureIntegralMatrix9
import Proofs.Measure.MeasureMatrixTendsto11

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace AuxNs273
variable {A : aux_sym_279} (d : AuxNs273 A)

theorem tendsto_lem_5 {𝒰 : Filter ℕ} {u lam : ℕ → ℕ} (aux_sym_6910 : Tendsto lam 𝒰 atTop)
    (hu : ∃ c : ℝ, ∀ᶠ J in 𝒰, (lam J : ℝ) ^ 2 ≤ c * Real.log (u J)) :
    Tendsto (fun J => lam J * Real.log (u J)) 𝒰 atTop := by
  obtain ⟨c, hc⟩ := hu
  have pos : (0 : ℝ) < max c 1 := lt_max_of_lt_right one_pos
  refine tendsto_atTop_mono' 𝒰 ?_ ((tendsto_natCast_atTop_atTop.comp aux_sym_6910).atTop_div_const pos)
  filter_upwards [hc, aux_sym_6910.eventually_ge_atTop 1] with J aux_sym_5952 h1
  have one : (1 : ℝ) ≤ lam J := by exact_mod_cast h1
  have sq : (lam J : ℝ) ^ 2 ≤ max c 1 * Real.log (u J) :=
    aux_sym_5952.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.log_natCast_nonneg _))
  rw [Function.comp_apply, div_le_iff₀ pos]
  nlinarith [mul_le_mul_of_nonneg_left sq (by positivity : (0 : ℝ) ≤ lam J)]

theorem nonempty_of_tendsto_eventually_lem (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (u lam : ℕ → ℕ)
    (aux_sym_6910 : Tendsto lam 𝒰 atTop) (hu : ∃ c : ℝ, ∀ᶠ J in (𝒰 : Filter ℕ), (lam J : ℝ) ^ 2 ≤ c * Real.log (u J)) :
    Nonempty (d.AuxNs1547 𝒰 u lam) := by
  let σ : AuxNs4239 := ⟨𝒰, h𝒰, fun J => lam J * Real.log (u J), tendsto_lem_5 aux_sym_6910 hu⟩
  have hl : AuxNs2098.AuxNs1035 σ lam := ⟨aux_sym_6910, hu.imp fun c hc => hc.mono fun J aux_sym_5952 =>
    (show (lam J : ℝ) ^ 3 ≤ c * (lam J * Real.log (u J)) by
      nlinarith [mul_le_mul_of_nonneg_left aux_sym_5952 (Nat.cast_nonneg (lam J) : (0 : ℝ) ≤ lam J)])⟩
  obtain ⟨aux_sym_3505⟩ := (AuxNs2098.aux_sym_376 d σ).aux_lem_24384
  obtain ⟨𝔏, _, ⟨𝔘⟩⟩ : ∃ (N : Type) (_ : aux_sym_7861 N), Nonempty (aux_sym_7861.AuxNs398 σ.𝒰 (fun _ => A.M.Sub Unit) N) :=
    aux_sym_7861.aux_lem_18631 σ.𝒰 _ 1 fun _ => A.mass.le
  obtain ⟨a, ha⟩ := AuxNs2098.aux_lem_23046 aux_sym_3505
  obtain ⟨mv, h_step_27897⟩ := a.aux_eq_lem_8117
  have aux_sym_864 : ∀ (g : ℕ → aux_sym_4202 aux_sym_247) (c : ℕ) (y : ℕ → A.M.F), A.AuxNs3690 lam c y → ∀ n,
      (AuxNs2098.aux_sym_195 aux_sym_3505 𝔘).aux_sym_344 (AuxNs2098.aux_sym_205 𝔘 lam fun J => A.toAuxStruct53.aux_sym_192 (g J) (y J)) =
          a.aux_decl_812 g ((AuxNs2098.aux_sym_195 aux_sym_3505 𝔘).aux_sym_344 (AuxNs2098.aux_sym_205 𝔘 lam y)) ∧
        (AuxNs2098.aux_sym_195 aux_sym_3505 𝔘).b (AuxNs2098.aux_sym_205 𝔘 lam fun J => A.toAuxStruct53.aux_sym_192 (g J) (y J)) (a.aux_decl_812 g n) =
          (AuxNs2098.aux_sym_195 aux_sym_3505 𝔘).b (AuxNs2098.aux_sym_205 𝔘 lam y) n := by
    intro g c y hy n
    obtain ⟨γ₀, γ, h_step_22216, aux_sym_5024, -, hnb⟩ := AuxNs2098.aux_eq_lem_2706 aux_sym_3505 𝔘 a ha g
    have e : AuxNs2098.aux_sym_205 𝔘 lam (fun J => A.toAuxStruct53.aux_sym_192 (g J) (y J)) = γ (AuxNs2098.aux_sym_205 𝔘 lam y) := by
      ext β
      rw [AuxNs2098.aux_eq_lem_11919 𝔘 hl hy g h_step_22216 β, aux_sym_5024]
    rw [e]
    exact hnb _ n
  exact ⟨{
    𝔏 := 𝔏
    v := AuxNs2098.aux_sym_195 aux_sym_3505 𝔘
    cls := AuxNs2098.aux_sym_205 𝔘 lam
    mv := mv
    aux_sym_5080 := fun g n hn => (congrArg (· ∈ (AuxNs2098.aux_sym_195 aux_sym_3505 𝔘).B) (h_step_27897 g n)).mpr (AuxNs2098.aux_mem_lem_758 aux_sym_3505 a ha g hn)
    fld_51 := fun g n => (congrArg (AuxNs2098.aux_sym_195 aux_sym_3505 𝔘).aux_sym_10069 (h_step_27897 g n)).trans (a.aux_sym_10069 g n.pt.2)
    aux_sym_4827 := fun g => (h_step_27897 g _).trans (a.aux_eq_lem_13819 g)
    aux_sym_9132 := fun _ _ _ hy hz => AuxNs2098.aux_sym_9132 𝔘 hl hy hz
    aux_sym_6837 := fun _ _ hy => AuxNs2098.aux_sym_6837 𝔘 hl hy
    aux_sym_9150 := fun _ _ _ hy hz => AuxNs2098.aux_sym_9150 𝔘 hl hy hz
    aux_sym_8151 := fun _ _ _ ξ hy hz => AuxNs2098.aux_sym_8151 𝔘 hl hy hz ξ
    aux_sym_3378 := fun c y g hy => (aux_sym_864 g c y hy AuxNs423.o).1.trans (h_step_27897 g _).symm
    aux_sym_1591 := fun c y g n hy => (congrArg ((AuxNs2098.aux_sym_195 aux_sym_3505 𝔘).b _) (h_step_27897 g n)).trans (aux_sym_864 g c y hy n).2
    nnreal_fld_4 := fun _ _ _ _ _ x _ h hx => by
      have hx' : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 _) :=
        hx.congr' (hl.aux_sym_356.mono fun J aux_sym_5952 => (mul_div_mul_left _ _ (Nat.cast_ne_zero.2 aux_sym_5952)).symm)
      refine (AuxNs2098.tendsto_nhds_of_log_lem aux_sym_3505 𝔘 hl h hx').congr fun J => ?_
      exact (show _ / (_ * (_ * _)) = _ by ring)
    fld_2037 := fun _ _ _ κ hy hz h n hn h0 =>
      AuxNs2098.le_of_eventually_filter_lem aux_sym_3505 𝔘 hl hy hz (h.mono fun J aux_sym_5952 => aux_sym_5952.trans_eq (by change _ = κ * (_ * (_ * _)); ring)) n hn h0 }⟩

end AuxNs273
end aux_sym_4249
