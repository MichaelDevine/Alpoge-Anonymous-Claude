module

public import Proofs.Measure.MeasureIntegralLinearMapDefs
public import Proofs.Measure.MeasurableMeasureIntegrable11
import Proofs.Measure.MeasurableMeasureIntegralEq13
import Proofs.Topology.PrimeEventuallyFilterMem
import Proofs.Finset.NnrealFinsetListEqZero

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense]

omit [W.IsDense] in
private theorem aux_lem_7012 (D : AuxNs413 W) {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → aux_sym_1797 → ZMod p}
    (hE : AuxNs2909 fun ω α => E α ω) {n : σ → ℕ} (hn : Function.Injective n) :
    ∃ g : auxDef_4947, ∀ γ, aux_sym_5666 p γ → ∀ α, g • D.aux_sym_2265 γ (aux_sym_271 p (n α)) = D.aux_sym_2265 γ (E α) := by
  have names := aux_lem_25377 (Fact.out : p.Prime).two_le ⟨n, hn⟩
  obtain ⟨g, hg⟩ := conj' names.1 hE.1 fun c => (names.2 c).trans (hE.2 c).symm
  exact ⟨g, fun γ hγ α => (D.eqv γ hγ g _ ((aux_iff_lem_1763.1 names).1 α)).trans
    (congrArg _ (funext fun ω => congrFun (congrFun hg ω) α))⟩

set_option linter.unusedSectionVars false in
theorem AuxNs413.aux_decl_196 (D : AuxNs413 W) {σ : Type} [Fintype σ] [DecidableEq σ] (q : σ → ℕ) (hq : ∀ α, 0 < q α)
    {E : σ → aux_sym_1797 → ZMod p} {E' : (Σ α, Fin (q α)) → aux_sym_1797 → ZMod p} (hE : AuxNs2909 fun ω α => E α ω)
    (h_step_42058 : AuxNs2909 fun ω a => E' a ω) : ∃ (M₀ : aux_sym_3844.{0} (aux_sym_7932 p)) (φ ψ : M₀.toAuxStruct26.Hom W.M.toAuxStruct26)
      (hφ : ∀ S : M₀.Sub Unit, aux_sym_3844.aux_sym_6360 (M := W.M) (φ.app Unit S) = aux_sym_3844.aux_sym_6360 S)
      (hψ : ∀ S : M₀.Sub Unit, aux_sym_3844.aux_sym_6360 (M := W.M) (ψ.app Unit S) = aux_sym_3844.aux_sym_6360 S)
      (x x' : σ × {γ : ℝ → ℝ≥0 // aux_sym_5666 p γ} → M₀.F), aux_sym_6440.AuxNs3561 x x' ∧ ∀ α γ,
        aux_sym_3844.aux_decl_926 φ hφ (x (α, γ)) = D.aux_sym_2265 γ.1 (E α) ∧ aux_sym_3844.aux_decl_926 ψ hψ (x (α, γ)) =
          (NNReal.sqrt (q α))⁻¹ • aux_sym_4518 Finset.univ fun l => D.aux_sym_2265 (γ.1 ∘ aux_sym_7321 p √(q α)) (E' ⟨α, l⟩) := by
  obtain ⟨s, hs⟩ := AuxNs6342.aux_exists_lem_461 σ
  obtain ⟨t, ht⟩ := AuxNs6342.aux_exists_lem_461 (Σ α, Fin (q α))
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', comm, h⟩ := AuxNs6342.sqrt_nnreal_eq_lem hq hs ht D
  obtain ⟨g, hg⟩ := aux_lem_7012 D hE hs.aux_injective_lem_2
  obtain ⟨g', hg'⟩ := aux_lem_7012 D h_step_42058 ht.aux_injective_lem_2
  refine ⟨M₀, (W.act.hom g).comp φ, (W.act.hom g').comp ψ, fun S => (W.fld_1840 g Unit _).trans (hφ S),
    fun S => (W.fld_1840 g' Unit _).trans (hψ S), x, x', comm, fun α γ => ⟨?_, ?_⟩⟩
  · exact (congrArg (g • ·) (h α γ).1).trans (hg _ γ.2 α)
  · refine (congrArg (g' • ·) (h α γ).2).trans ?_
    have pos : 0 < √(q α) := Real.sqrt_pos.2 (Nat.cast_pos.2 (hq α))
    simp only [smul_comm g', eq_of_finset_lem_52, hg' _ (AuxNs6342.of_nnreal_lem_260 γ.2 pos)]
theorem eq_of_measure_log_lem_2 (hp : 3 ≤ p) (m : Measure ℝ) [IsFiniteMeasure m] (h0 : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
    (h1 : m.real Set.univ = Real.log p) (h : m.map (aux_sym_7321 p √2) = m) : m = measureEnnrealDef p :=
  AuxNs6342.eq_of_measure_log_lem hp m h0 h1 h

private theorem aux_lem_31177 (n : ℕ) : AuxNs2909 (aux_sym_271 p n) :=
  (aux_iff_lem_1763.1 (aux_lem_25377 (Fact.out : p.Prime).two_le ⟨fun _ : Unit => n, fun _ _ _ => rfl⟩)).1 ()
private theorem aux_lem_21941 : AuxNs2909 fun ω (l : Fin 2) => aux_sym_271 p l ω :=
  aux_lem_25377 (Fact.out : p.Prime).two_le Fin.valEmbedding

private theorem integral_finset_eq_of_nnreal_lem_2 (D : AuxNs413 W) {γ : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ) :
    aux_sym_2804 (aux_sym_4518 Finset.univ fun l : Fin 2 => D.aux_sym_2265 γ (aux_sym_271 p l)) ^ 2 = 2 * ∫ μ, (γ μ * γ μ : ℝ) ∂D.m := by
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat aux_lem_21941
  have aux_sym_8686 : aux_sym_6129 (D.aux_sym_2265 γ (aux_sym_271 p 0)) (D.aux_sym_2265 γ (aux_sym_271 p 1)) = 0 := by
    have := (D.B AuxNs6342.all).aux_sym_2729 hγ hγ (AuxNs6342.lin_indep_zmod_lem_2 zero_ne_one)
    rwa [D.link _ _ _ hγ (aux_ne_zero_lem_5 _), D.link _ _ _ hγ (aux_ne_zero_lem_5 _), e, e, finsupp_eq_lem_8, finsupp_eq_lem_8] at this
  have aux_sym_5108 : ((Finset.univ : Finset (Fin 2)).erase 0).erase 1 = ∅ := by decide
  rw [flat.finset_eq_lem_94 zero_ne_one fun l => mem γ l hγ, aux_sym_5108, aux_sym_8059, aux_sym_4274, aux_eq_lem_15214, ← aux_sym_2604, ← aux_sym_2604,
    D.aux_sym_4277 hγ hγ (aux_lem_31177 _), D.aux_sym_4277 hγ hγ (aux_lem_31177 _)]
  exact (congrArg (_ + 2 * ·) aux_sym_8686).trans (by ring)

private theorem integral_eq_of_nnreal_lem_10 (D : AuxNs413 W) {γ : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ) :
    ∫ μ, (γ μ * γ μ : ℝ) ∂D.m = ∫ μ, (γ (aux_sym_7321 p √2 μ) * γ (aux_sym_7321 p √2 μ) : ℝ) ∂D.m := by
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, -, -, h⟩ := D.aux_decl_196 (fun _ : Unit => 2) (fun _ => two_pos) (E := fun _ => aux_sym_271 p 0)
    (E' := fun a => aux_sym_271 p a.2) ((aux_lem_31177 0).comp (aux_lem_18682 (Equiv.funUnique Unit _).symm))
    (aux_lem_21941.comp (aux_lem_18682 ((Equiv.uniqueSigma fun _ : Unit => Fin 2).symm.arrowCongr (Equiv.refl _))))
  have e := congrArg (· ^ 2) ((aux_eq_lem_7493 φ hφ (x ((), ⟨γ, hγ⟩))).trans (aux_eq_lem_7493 ψ hψ _).symm)
  rw [(h () ⟨γ, hγ⟩).1, (h () ⟨γ, hγ⟩).2] at e
  simp only [Nat.cast_ofNat] at e
  rw [← aux_sym_2604, D.aux_sym_4277 hγ hγ (aux_lem_31177 0), aux_eq_lem_14871, mul_pow, integral_finset_eq_of_nnreal_lem_2 D (AuxNs6342.of_nnreal_lem_260 hγ (by positivity))] at e
  simpa using e

theorem AuxNs413.aux_sym_3515 (D : AuxNs413 W) (hp : 3 ≤ p) : D.m = measureEnnrealDef p := by
  obtain ⟨fin, supp, mass⟩ := D.log_eq_zero_lem_7
  refine eq_of_measure_log_lem_2 hp D.m supp mass (Measure.ext fun A hA => ?_)
  have sq : ∀ μ, ((A.indicator fun _ => (1 : ℝ≥0)) μ * (A.indicator fun _ => (1 : ℝ≥0)) μ : ℝ) =
      A.indicator 1 μ := fun μ => by by_cases h : μ ∈ A <;> simp [h]
  have := integral_eq_of_nnreal_lem_10 D ((aux_sym_5666.const 1).aux_decl_155 hA)
  simp only [sq] at this
  rw [integral_indicator_one hA] at this
  rw [Measure.map_apply (AuxNs6342.measurable_lem_28 _) hA, ← measureReal_eq_measureReal_iff, this,
    ← integral_indicator_one (AuxNs6342.measurable_lem_28 _ hA)]
  rfl

end aux_sym_4249.aux_sym_1256
