module
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule45

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6114
open MvPowerSeries

namespace AuxNs6752

theorem complex_iff_lem_51 {φ : (Fin 2 → ℂ) → ℂ} : φ ∈ aux_sym_1562 ↔ AnalyticOnNhd ℂ φ Set.univ := Iff.rfl

theorem mem_of_complex_lem_84 {φ : (Fin 2 → ℂ) → ℂ} (hφ : φ ∈ aux_sym_1562) (y : Fin 2 → ℂ) : (fun z => φ (z + y)) ∈ aux_sym_1562 :=
  fun z _ => by
    have hy : AnalyticAt ℂ (fun w : Fin 2 → ℂ => w + y) z := analyticAt_id.add analyticAt_const
    exact AnalyticAt.comp (g := φ) (f := fun w => w + y) (hφ _ trivial) hy

def complexDerivDef_22 (i : Fin 2) (G : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ) (p : (Fin 2 → ℂ) × (Fin 2 → ℂ)) : ℂ :=
  fderiv ℂ G p (0, Pi.single i 1)

theorem complex_lem_287 {G : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ} (hG : AnalyticOnNhd ℂ G Set.univ) (i : Fin 2) :
    AnalyticOnNhd ℂ (complexDerivDef_22 i G) Set.univ := fun p _ =>
  (ContinuousLinearMap.apply ℂ ℂ ((0 : Fin 2 → ℂ), (Pi.single i 1 : Fin 2 → ℂ))).analyticAt _ |>.comp
    (hG.fderiv p trivial)

theorem complex_lem_369 {G : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ} (hG : AnalyticOnNhd ℂ G Set.univ) (i : Fin 2) (n : ℕ) :
    AnalyticOnNhd ℂ ((complexDerivDef_22 i)^[n] G) Set.univ := by
  induction n with
  | zero => exact hG
  | succ n ih => rw [Function.iterate_succ_apply']; exact complex_lem_287 ih i

theorem eq_of_complex_lem_395 {G : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ} (hG : AnalyticOnNhd ℂ G Set.univ) (i : Fin 2)
    (a : Fin 2 → ℂ) : auxDef_10045 i (fun ε => G (a, ε)) = fun ε => complexDerivDef_22 i G (a, ε) := by
  funext ε
  have h := (hG (a, ε) trivial).differentiableAt.hasFDerivAt.comp ε (hasFDerivAt_prodMk_right a ε)
  unfold auxDef_10045 complexDerivDef_22
  rw [show (fun ε => G (a, ε)) = G ∘ fun ε => (a, ε) from rfl, h.fderiv]
  rfl

theorem eq_of_complex_lem_322 {G : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ} (hG : AnalyticOnNhd ℂ G Set.univ)
    (i : Fin 2) (n : ℕ) (a : Fin 2 → ℂ) :
    (auxDef_10045 i)^[n] (fun ε => G (a, ε)) = fun ε => (complexDerivDef_22 i)^[n] G (a, ε) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, eq_of_complex_lem_395 (complex_lem_369 hG i n), Function.iterate_succ_apply']

def complexCoeffDef_4 (U : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ) (μ : Fin 2 →₀ ℕ) (a : Fin 2 → ℂ) : ℂ :=
  coeff μ (aux_sym_3864 0 fun ε => U (a, ε))

theorem mem_of_complex_lem_73 {U : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ} (hU : AnalyticOnNhd ℂ U Set.univ) (μ : Fin 2 →₀ ℕ) :
    complexCoeffDef_4 U μ ∈ aux_sym_1562 := by
  have e : complexCoeffDef_4 U μ = fun a => (((μ 0).factorial * (μ 1).factorial : ℕ) : ℂ)⁻¹ *
      (complexDerivDef_22 0)^[μ 0] ((complexDerivDef_22 1)^[μ 1] U) (a, 0) := by
    funext a
    change _ * (auxDef_10045 0)^[μ 0] ((auxDef_10045 1)^[μ 1] fun ε => U (a, ε)) 0 = _
    rw [eq_of_complex_lem_322 hU, eq_of_complex_lem_322 (complex_lem_369 hU 1 _)]
  rw [e]
  intro a _
  have hp : AnalyticAt ℂ (fun b : Fin 2 → ℂ => (b, (0 : Fin 2 → ℂ))) a := analyticAt_id.prod analyticAt_const
  exact analyticAt_const.mul (AnalyticAt.comp (f := fun b : Fin 2 → ℂ => (b, (0 : Fin 2 → ℂ)))
    (complex_lem_369 (complex_lem_369 hU 1 _) 0 _ (a, 0) trivial) hp)

def complexDef_513 (U : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ) : AuxNs4335 (AuxNs4335 ℂ) := fun μ => aux_sym_3864 0 (complexCoeffDef_4 U μ)

theorem coeff_eq_of_complex_lem_15 (U : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ) (μ : Fin 2 →₀ ℕ) :
    coeff μ (complexDef_513 U) = aux_sym_3864 0 (complexCoeffDef_4 U μ) := rfl

theorem eq_of_complex_lem_436 (x : Fin 2 → ℂ) (φ : (Fin 2 → ℂ) → ℂ) : constantCoeff (aux_sym_3864 x φ) = φ x := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  change ((((0 : Fin 2 →₀ ℕ) 0).factorial * ((0 : Fin 2 →₀ ℕ) 1).factorial : ℕ) : ℂ)⁻¹ *
    (auxDef_10045 0)^[(0 : Fin 2 →₀ ℕ) 0] ((auxDef_10045 1)^[(0 : Fin 2 →₀ ℕ) 1] φ) x = φ x
  simp

theorem of_complex_lem_710 {U : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ} (h_step_23455 : U 0 ≠ 0) : IsUnit (complexDef_513 U) := by
  rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, coeff_eq_of_complex_lem_15, isUnit_iff_constantCoeff,
    eq_of_complex_lem_436, complexCoeffDef_4, coeff_zero_eq_constantCoeff_apply, eq_of_complex_lem_436]
  rw [Prod.zero_eq_mk] at h_step_23455
  exact isUnit_iff_ne_zero.2 h_step_23455

section Laws
variable (L : AuxNs6366)
include L

theorem aux_lem_29262 (x : Fin 2 → ℂ) {φ ψ : (Fin 2 → ℂ) → ℂ} (hφ : φ ∈ aux_sym_1562) (hψ : ψ ∈ aux_sym_1562) :
    aux_sym_3864 x (φ * ψ) = aux_sym_3864 x φ * aux_sym_3864 x ψ := by
  obtain ⟨⟨ι, -, hι⟩, -⟩ := L x
  have h := hι (⟨φ, hφ⟩ * ⟨ψ, hψ⟩)
  rw [map_mul, hι, hι] at h
  exact h.symm

theorem sum_eq_of_complex_finset_lem_17 (x : Fin 2 → ℂ) {κ : Type} (s : Finset κ) (c : κ → ℂ) {φ : κ → (Fin 2 → ℂ) → ℂ}
    (hφ : ∀ i, φ i ∈ aux_sym_1562) : aux_sym_3864 x (∑ i ∈ s, c i • φ i) = ∑ i ∈ s, c i • aux_sym_3864 x (φ i) := by
  obtain ⟨⟨ι, -, hι⟩, -⟩ := L x
  have e : ((∑ i ∈ s, c i • (⟨φ i, hφ i⟩ : aux_sym_1562) : aux_sym_1562) : (Fin 2 → ℂ) → ℂ) = ∑ i ∈ s, c i • φ i := by simp
  rw [← e, ← hι, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hι]

theorem sum_eq_of_finset_lem_112 (x : Fin 2 → ℂ) {κ : Type} (s : Finset κ) {φ : κ → (Fin 2 → ℂ) → ℂ} (hφ : ∀ i, φ i ∈ aux_sym_1562) :
    aux_sym_3864 x (∑ i ∈ s, φ i) = ∑ i ∈ s, aux_sym_3864 x (φ i) := by
  simpa using sum_eq_of_complex_finset_lem_17 L x s (fun _ => 1) hφ

theorem mvpoly_eq_of_complex_lem_9 (x : Fin 2 → ℂ) (i : Fin 2) (n : ℕ) {φ : (Fin 2 → ℂ) → ℂ} (hφ : φ ∈ aux_sym_1562) :
    (auxDef_10045 i)^[n] φ ∈ aux_sym_1562 ∧ aux_sym_3864 x ((auxDef_10045 i)^[n] φ) = (pderiv i)^[n] (aux_sym_3864 x φ) := by
  induction n with
  | zero => exact ⟨hφ, rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    obtain ⟨h₁, h₂⟩ := ((L x).2 _ ih.1).1 i
    exact ⟨h₁, h₂.trans (congrArg _ ih.2)⟩

theorem coeff_eq_of_complex_lem_19 (x₀ : Fin 2 → ℂ) {f : (Fin 2 → ℂ) → ℂ} (hf : f ∈ aux_sym_1562) (ν : Fin 2 →₀ ℕ) :
    (fun a => coeff ν (aux_sym_3864 (x₀ + a) f)) ∈ aux_sym_1562 ∧
      aux_sym_3864 0 (fun a => coeff ν (aux_sym_3864 (x₀ + a) f)) = coeff ν (shift (aux_sym_3864 x₀ f)) := by
  obtain ⟨m₁, j₁⟩ := mvpoly_eq_of_complex_lem_9 L x₀ 1 (ν 1) hf
  obtain ⟨m₀, j₀⟩ := mvpoly_eq_of_complex_lem_9 L x₀ 0 (ν 0) m₁
  have e : (fun a => coeff ν (aux_sym_3864 (x₀ + a) f)) = (((ν 0).factorial * (ν 1).factorial : ℕ) : ℂ)⁻¹ •
      fun a => (auxDef_10045 0)^[ν 0] ((auxDef_10045 1)^[ν 1] f) (a + x₀) := by
    funext a
    change (((ν 0).factorial * (ν 1).factorial : ℕ) : ℂ)⁻¹ * (auxDef_10045 0)^[ν 0] ((auxDef_10045 1)^[ν 1] f) (x₀ + a) =
      (((ν 0).factorial * (ν 1).factorial : ℕ) : ℂ)⁻¹ * (auxDef_10045 0)^[ν 0] ((auxDef_10045 1)^[ν 1] f) (a + x₀)
    rw [add_comm]
  have m := mem_of_complex_lem_84 m₀ x₀
  refine ⟨e ▸ Subalgebra.smul_mem _ m _, ?_⟩
  have h := sum_eq_of_complex_finset_lem_17 L 0 {()} (fun _ => (((ν 0).factorial * (ν 1).factorial : ℕ) : ℂ)⁻¹) (fun _ => m)
  simp only [Finset.sum_singleton] at h
  rw [e, h, ((L 0).2 _ m₀).2.1 x₀, zero_add, j₀, j₁]
  rfl

theorem eq_of_complex_lem_72 {φ : (Fin 2 → ℂ) → ℂ} (hφ : φ ∈ aux_sym_1562) (y : Fin 2 → ℂ) :
    aux_sym_3864 0 (fun z => φ (z + y)) = aux_sym_3864 y φ := by
  rw [((L 0).2 φ hφ).2.1 y, zero_add]

theorem sum_eq_of_complex_lem_53 {κ : Type} [Fintype κ] {f : (Fin 2 → ℂ) → ℂ} {U : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ}
    {g h : κ → (Fin 2 → ℂ) → ℂ} {x₀ x : Fin 2 → ℂ} (hf : f ∈ aux_sym_1562) (hU : AnalyticOnNhd ℂ U Set.univ)
    (hh : ∀ i, h i ∈ aux_sym_1562) (hfg : ∀ a ε, f (x₀ + a + ε) * U (a, ε) = ∑ i, g i a * h i (x + ε)) (a : Fin 2 → ℂ) :
    aux_sym_3864 (x₀ + a) f * aux_sym_3864 0 (fun ε => U (a, ε)) = ∑ i, g i a • aux_sym_3864 x (h i) := by
  have m : (fun ε => U (a, ε)) ∈ aux_sym_1562 := fun ε _ => by
    have hp : AnalyticAt ℂ (fun e : Fin 2 → ℂ => (a, e)) ε := analyticAt_const.prod analyticAt_id
    exact AnalyticAt.comp (g := U) (f := fun e : Fin 2 → ℂ => (a, e)) (hU _ trivial) hp
  have e₁ : (fun ε => f (x₀ + a + ε) * U (a, ε)) = (fun ε => f (ε + (x₀ + a))) * fun ε => U (a, ε) := by
    funext ε; simp [add_comm]
  have e₂ : (fun ε => ∑ i, g i a * h i (x + ε)) = ∑ i, g i a • fun ε => h i (ε + x) := by
    funext ε; simp [add_comm]
  have k := congrArg (aux_sym_3864 0) (funext (hfg a))
  rw [e₁, e₂, aux_lem_29262 L 0 (mem_of_complex_lem_84 hf _) m, sum_eq_of_complex_finset_lem_17 L 0 _ _ fun i => mem_of_complex_lem_84 (hh i) x,
    eq_of_complex_lem_72 L hf] at k
  rw [k]
  exact Finset.sum_congr rfl fun i _ => by rw [eq_of_complex_lem_72 L (hh i)]

end Laws

theorem aux_lem_7018 (L : AuxNs6366) : complexSumDef_37 := by
  intro κ _ f U g h x₀ x hf hU h_step_23455 hgh hfg
  refine ⟨complexDef_513 U, of_complex_lem_710 h_step_23455, MvPowerSeries.ext fun μ => ?_⟩
  have aux_sym_9701 := fun ν => (coeff_eq_of_complex_lem_19 L x₀ hf ν).1
  have key : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal μ, (fun a => coeff p.1 (aux_sym_3864 (x₀ + a) f)) * complexCoeffDef_4 U p.2) =
      ∑ i, coeff μ (aux_sym_3864 x (h i)) • g i := by
    funext a
    have k := congrArg (coeff μ) (sum_eq_of_complex_lem_53 L hf hU (fun i => (hgh i).2) hfg a)
    rw [coeff_mul, map_sum] at k
    simp only [Finset.sum_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, complexCoeffDef_4, coeff_smul] at k ⊢
    rw [k]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  calc coeff μ (shift (aux_sym_3864 x₀ f) * complexDef_513 U)
      = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal μ, aux_sym_3864 0 (fun a => coeff p.1 (aux_sym_3864 (x₀ + a) f)) * aux_sym_3864 0 (complexCoeffDef_4 U p.2) := by
        rw [coeff_mul]
        exact Finset.sum_congr rfl fun p _ => by rw [(coeff_eq_of_complex_lem_19 L x₀ hf p.1).2, coeff_eq_of_complex_lem_15]
    _ = aux_sym_3864 0 (∑ p ∈ Finset.HasAntidiagonal.antidiagonal μ, (fun a => coeff p.1 (aux_sym_3864 (x₀ + a) f)) * complexCoeffDef_4 U p.2) := by
        rw [sum_eq_of_finset_lem_112 L 0 (Finset.HasAntidiagonal.antidiagonal μ)
          (φ := fun p : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) => (fun a => coeff p.1 (aux_sym_3864 (x₀ + a) f)) * complexCoeffDef_4 U p.2)
          fun p => Subalgebra.mul_mem _ (aux_sym_9701 p.1) (mem_of_complex_lem_73 hU p.2)]
        exact Finset.sum_congr rfl fun p _ => (aux_lem_29262 L 0 (aux_sym_9701 p.1) (mem_of_complex_lem_73 hU p.2)).symm
    _ = ∑ i, coeff μ (aux_sym_3864 x (h i)) • aux_sym_3864 0 (g i) := by rw [key, sum_eq_of_complex_finset_lem_17 L 0 _ _ fun i => (hgh i).1]
    _ = coeff μ (∑ i, C (aux_sym_3864 0 (g i)) * map C (aux_sym_3864 x (h i))) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [coeff_C_mul, coeff_map, smul_eq_C_mul, mul_comm]

end AuxNs6752

theorem aux_lem_21664 : AuxNs6752 := AuxNs6752.aux_lem_7018

end AuxNs3019.AuxNs6114
