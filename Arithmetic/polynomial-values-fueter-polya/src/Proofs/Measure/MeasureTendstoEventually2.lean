module

public import Proofs.Measure.MeasureIntegralMatrix9
import Proofs.Measure.MeasureMatrixTendsto3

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
  have h₁ : Tendsto (fun J => (lam J : ℝ) * (1 / (|c| + 1))) 𝒰 atTop :=
    (tendsto_natCast_atTop_atTop.comp aux_sym_6910).atTop_mul_const (by positivity)
  refine tendsto_atTop_mono' _ ?_ h₁
  filter_upwards [hc, aux_sym_6910.eventually_ge_atTop 1] with J aux_sym_5952 h1
  have h_step_48525 : (1 : ℝ) ≤ lam J := by exact_mod_cast h1
  have hl : 0 ≤ Real.log (u J) := Real.log_natCast_nonneg _
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [le_abs_self c]

theorem nonempty_of_tendsto_eventually_lem (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (u lam : ℕ → ℕ)
    (aux_sym_6910 : Tendsto lam 𝒰 atTop) (hu : ∃ c : ℝ, ∀ᶠ J in (𝒰 : Filter ℕ), (lam J : ℝ) ^ 2 ≤ c * Real.log (u J)) :
    Nonempty (d.AuxNs1547 𝒰 u lam) := by
  let σ : AuxNs4239 := ⟨𝒰, h𝒰, fun J => lam J * Real.log (u J), tendsto_lem_5 aux_sym_6910 hu⟩
  have hl : AuxNs2098.AuxNs1035 σ lam := ⟨aux_sym_6910, hu.imp fun c hc => hc.mono fun J aux_sym_5952 => by
    have := mul_le_mul_of_nonneg_left aux_sym_5952 (Nat.cast_nonneg (α := ℝ) (lam J))
    change (lam J : ℝ) ^ 3 ≤ c * (lam J * Real.log (u J))
    nlinarith⟩
  have e : ∀ J, (lam J : ℝ) ^ 2 * Real.log (u J) = lam J * σ.u J := fun J => by simp only [σ]; ring
  obtain ⟨R⟩ := (AuxNs2098.aux_sym_376 d σ).aux_lem_24384
  obtain ⟨𝔏, _, ⟨𝔘⟩⟩ := aux_sym_7861.aux_lem_18631 σ.𝒰 (fun _ => A.M.Sub Unit) 1 (AuxNs2098.aux_sym_1658 A)
  obtain ⟨a, ha⟩ := AuxNs2098.aux_lem_23046 R
  obtain ⟨mv, h_step_27897⟩ := a.aux_eq_lem_8117
  have aux_sym_2144 : ∀ c y (g : ℕ → aux_sym_4202 aux_sym_247), A.AuxNs3690 lam c y → ∀ n,
      (AuxNs2098.aux_sym_195 R 𝔘).aux_sym_344 (AuxNs2098.aux_sym_205 𝔘 lam fun J => A.toAuxStruct53.aux_sym_192 (g J) (y J)) =
        a.aux_decl_812 g ((AuxNs2098.aux_sym_195 R 𝔘).aux_sym_344 (AuxNs2098.aux_sym_205 𝔘 lam y)) ∧
      (AuxNs2098.aux_sym_195 R 𝔘).b (AuxNs2098.aux_sym_205 𝔘 lam fun J => A.toAuxStruct53.aux_sym_192 (g J) (y J)) (a.aux_decl_812 g n) =
        (AuxNs2098.aux_sym_195 R 𝔘).b (AuxNs2098.aux_sym_205 𝔘 lam y) n := fun c y g hy n => by
    obtain ⟨γ₀, γ, h₀, h₁, -, h₂⟩ := AuxNs2098.aux_eq_lem_2706 R 𝔘 a ha g
    have : (AuxNs2098.aux_sym_205 𝔘 lam fun J => A.toAuxStruct53.aux_sym_192 (g J) (y J)) = γ (AuxNs2098.aux_sym_205 𝔘 lam y) :=
      aux_sym_6440.ext (funext fun β => by rw [h₁, AuxNs2098.aux_eq_lem_11919 𝔘 hl hy g h₀])
    rw [this]
    exact h₂ _ n
  refine ⟨{ 𝔏 := 𝔏, v := AuxNs2098.aux_sym_195 R 𝔘, cls := AuxNs2098.aux_sym_205 𝔘 lam, mv := mv
            aux_sym_5080 := fun g n hn => (h_step_27897 g n).symm ▸ AuxNs2098.aux_mem_lem_758 R a ha g hn
            fld_51 := fun g n => (h_step_27897 g n).symm ▸ a.aux_sym_10069 g n.pt.2
            aux_sym_4827 := fun g => (h_step_27897 g _).trans (a.aux_eq_lem_13819 g)
            aux_sym_9132 := fun c y z => AuxNs2098.aux_sym_9132 𝔘 hl
            aux_sym_6837 := fun c y => AuxNs2098.aux_sym_6837 𝔘 hl
            aux_sym_9150 := fun c y z => AuxNs2098.aux_sym_9150 𝔘 hl
            aux_sym_8151 := fun c y z ξ hy hz => AuxNs2098.aux_sym_8151 𝔘 hl hy hz ξ
            aux_sym_3378 := fun c y g hy => (aux_sym_2144 c y g hy AuxNs423.o).1.trans (h_step_27897 g _).symm
            aux_sym_1591 := fun c y g n hy => (h_step_27897 g n).symm ▸ (aux_sym_2144 c y g hy n).2
            nnreal_fld_4 := fun c y z r' r x ξ h hx => ?_
            fld_2037 := fun c y z κ hy hz h => AuxNs2098.le_of_eventually_filter_lem R 𝔘 hl hy hz (by simpa only [e] using h) }⟩
  simp only [e]
  refine AuxNs2098.tendsto_nhds_of_log_lem R 𝔘 hl h (hx.congr' ?_)
  filter_upwards [aux_sym_6910.eventually_ge_atTop 1] with J h1
  have : (lam J : ℝ) ≠ 0 := by positivity
  simp only [σ]
  rw [mul_div_mul_left _ _ this]

end AuxNs273
end aux_sym_4249
