module
public import Proofs.Calculus.ComplexDeriv3
public import Mathlib.Analysis.Complex.TaylorSeries

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6114
open MvPowerSeries _root_.AuxNs3019.AuxNs6114.ComplexDerivNs

namespace AuxNs6366

variable {f g : (Fin 2 → ℂ) → ℂ}

theorem complex_coeff_eq_lem_8 (x : Fin 2 → ℂ) (μ : Fin 2 →₀ ℕ) :
    coeff μ (aux_sym_3864 x f) = (((μ 0).factorial * (μ 1).factorial : ℕ) : ℂ)⁻¹ *
      (auxDef_10045 0)^[μ 0] ((auxDef_10045 1)^[μ 1] f) x := rfl

theorem eq_of_complex_lem_436 (x : Fin 2 → ℂ) : constantCoeff (aux_sym_3864 x f) = f x := by
  simp [← coeff_zero_eq_constantCoeff_apply, complex_coeff_eq_lem_8]

theorem aux_sym_782 (hf : f ∈ aux_sym_1562) (hg : g ∈ aux_sym_1562) (x : Fin 2 → ℂ) : aux_sym_3864 x (f + g) = aux_sym_3864 x f + aux_sym_3864 x g := by
  ext μ
  rw [map_add, complex_coeff_eq_lem_8, complex_coeff_eq_lem_8, complex_coeff_eq_lem_8, aux_eq_lem_148 hf hg, aux_eq_lem_148 (aux_mem_lem_1841 hf 1 _) (aux_mem_lem_1841 hg 1 _)]
  simp [mul_add]

theorem eq_of_complex_lem_549 (hf : f ∈ aux_sym_1562) (c : ℂ) (x : Fin 2 → ℂ) : aux_sym_3864 x (c • f) = c • aux_sym_3864 x f := by
  ext μ
  rw [map_smul, complex_coeff_eq_lem_8, complex_coeff_eq_lem_8, eq_of_complex_lem_298 hf, eq_of_complex_lem_298 (aux_mem_lem_1841 hf 1 _)]
  simp [smul_eq_mul]
  ring

theorem mvpoly_eq_of_complex_lem_13 (hf : f ∈ aux_sym_1562) (x : Fin 2 → ℂ) (i : Fin 2) :
    aux_sym_3864 x (auxDef_10045 i f) = pderiv i (aux_sym_3864 x f) := by
  ext μ
  rw [coeff_pderiv, complex_coeff_eq_lem_8, complex_coeff_eq_lem_8]
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide),
      add_zero, aux_eq_lem_9625 hf]
    rw [Nat.factorial_succ, Function.iterate_succ_apply]
    push_cast
    field_simp
  · simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide),
      add_zero, ← Function.iterate_succ_apply (auxDef_10045 1)]
    rw [Nat.factorial_succ]
    push_cast
    field_simp

theorem of_finsupp_lem_8 {P : (Fin 2 →₀ ℕ) → Prop} (h₀ : P 0) (h : ∀ μ i, P μ → P (μ + Finsupp.single i 1))
    (μ : Fin 2 →₀ ℕ) : P μ := by
  refine Finsupp.induction μ h₀ fun a b ν _ hb hν => ?_
  clear hb
  induction b with
  | zero => simpa using hν
  | succ b ih => rw [Finsupp.single_add, add_right_comm]; exact h _ _ ih

theorem mvpoly_complex_eq_lem_23 (F : AuxNs4335 ℂ) (ν : Fin 2 →₀ ℕ) (i : Fin 2) :
    coeff (ν + Finsupp.single i 1) F = ((ν i : ℂ) + 1)⁻¹ * coeff ν (pderiv i F) := by
  rw [coeff_pderiv, mul_comm, mul_inv_cancel_right₀ (Nat.cast_add_one_ne_zero _)]

theorem aux_eq_zero_lem_1760 (i : Fin 2) : auxDef_10045 i 0 = 0 := eq_zero_of_complex_lem_98 0 i

theorem eq_zero_of_complex_lem_150 (x : Fin 2 → ℂ) : aux_sym_3864 x 0 = 0 := by
  ext μ
  rw [complex_coeff_eq_lem_8, Function.iterate_fixed (aux_eq_zero_lem_1760 1), Function.iterate_fixed (aux_eq_zero_lem_1760 0)]
  simp

theorem aux_eq_lem_3651 (x : Fin 2 → ℂ) : aux_sym_3864 x 1 = 1 := by
  refine pderiv.ext (fun i => ?_) ?_
  · rw [← mvpoly_eq_of_complex_lem_13 (one_mem aux_sym_1562), show (1 : (Fin 2 → ℂ) → ℂ) = fun _ => 1 from rfl, eq_zero_of_complex_lem_98,
      eq_zero_of_complex_lem_150, pderiv_one]
  · rw [eq_of_complex_lem_436, map_one]
    rfl

theorem aux_lem_29262 (hf : f ∈ aux_sym_1562) (hg : g ∈ aux_sym_1562) (x : Fin 2 → ℂ) : aux_sym_3864 x (f * g) = aux_sym_3864 x f * aux_sym_3864 x g := by
  suffices h : ∀ μ f g, f ∈ aux_sym_1562 → g ∈ aux_sym_1562 → coeff μ (aux_sym_3864 x (f * g)) = coeff μ (aux_sym_3864 x f * aux_sym_3864 x g) from
    MvPowerSeries.ext fun μ => h μ f g hf hg
  refine of_finsupp_lem_8 (fun f g _ _ => ?_) fun ν i ih f g hf hg => ?_
  · rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, map_mul, eq_of_complex_lem_436,
      eq_of_complex_lem_436, eq_of_complex_lem_436]
    rfl
  · rw [mvpoly_complex_eq_lem_23, mvpoly_complex_eq_lem_23, ← mvpoly_eq_of_complex_lem_13 (mul_mem hf hg), aux_eq_lem_5040 hf hg,
      aux_sym_782 (mul_mem (aux_mem_lem_2441 hf i) hg) (mul_mem hf (aux_mem_lem_2441 hg i)), map_add,
      ih _ _ (aux_mem_lem_2441 hf i) hg, ih _ _ hf (aux_mem_lem_2441 hg i), Derivation.leibniz, ← mvpoly_eq_of_complex_lem_13 hf,
      ← mvpoly_eq_of_complex_lem_13 hg, smul_eq_mul, smul_eq_mul, map_add, add_comm (coeff ν (aux_sym_3864 x f * _)), mul_comm (aux_sym_3864 x g)]

def auxDef_9231 (x : Fin 2 → ℂ) : aux_sym_1562 →ₐ[ℂ] AuxNs4335 ℂ :=
  AlgHom.ofLinearMap
    { toFun := fun f => aux_sym_3864 x f
      map_add' := fun f g => aux_sym_782 f.2 g.2 x
      map_smul' := fun c f => eq_of_complex_lem_549 f.2 c x }
    (aux_eq_lem_3651 x) fun f g => aux_lem_29262 f.2 g.2 x

theorem eq_of_complex_lem_536 (f : (Fin 2 → ℂ) → ℂ) (x y : Fin 2 → ℂ) : aux_sym_3864 x (fun z => f (z + y)) = aux_sym_3864 (x + y) f := by
  ext μ
  rw [complex_coeff_eq_lem_8, complex_coeff_eq_lem_8, eq_of_complex_lem_17, eq_of_complex_lem_17]

theorem complex_deriv_eq_lem_38 (hf : f ∈ aux_sym_1562) (x v : Fin 2 → ℂ) :
    deriv (fun t : ℂ => f (x + t • v)) = fun t => fderiv ℂ f (x + t • v) v := by
  funext t
  have hl : HasDerivAt (fun t : ℂ => x + t • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  exact ((complex_deriv_lem_3 hf _).hasFDerivAt.comp_hasDerivAt t hl).deriv

theorem complex_deriv_eq_lem_15 (v : Fin 2 → ℂ) :
    (fun z => fderiv ℂ f z v) = v 0 • auxDef_10045 0 f + v 1 • auxDef_10045 1 f := funext fun z => by
  have aux_sym_6589 : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 := by
    ext j
    fin_cases j <;> simp
  conv_lhs => rw [aux_sym_6589]
  simp [auxDef_10045]

theorem complex_deriv_eq_lem_48 (hf : f ∈ aux_sym_1562) (x v : Fin 2 → ℂ) :
    aux_sym_3864 x (fun z => fderiv ℂ f z v) = aux_sym_6637 v (aux_sym_3864 x f) := by
  rw [complex_deriv_eq_lem_15, aux_sym_782 (aux_sym_1562.smul_mem (aux_mem_lem_2441 hf 0) _) (aux_sym_1562.smul_mem (aux_mem_lem_2441 hf 1) _),
    eq_of_complex_lem_549 (aux_mem_lem_2441 hf 0), eq_of_complex_lem_549 (aux_mem_lem_2441 hf 1), mvpoly_eq_of_complex_lem_13 hf, mvpoly_eq_of_complex_lem_13 hf, aux_sym_6637,
    Fin.sum_univ_two]

theorem complex_deriv_mem_lem_2 (hf : f ∈ aux_sym_1562) (v : Fin 2 → ℂ) (k : ℕ) :
    (fun (g : (Fin 2 → ℂ) → ℂ) z => fderiv ℂ g z v)^[k] f ∈ aux_sym_1562 := by
  induction k generalizing f with
  | zero => exact hf
  | succ k ih => exact Function.iterate_succ_apply _ _ _ ▸ ih (complex_deriv_mem_lem_5 hf v)

theorem complex_deriv_eq_lem_65 (hf : f ∈ aux_sym_1562) (x v : Fin 2 → ℂ) (k : ℕ) :
    (aux_sym_6637 v)^[k] (aux_sym_3864 x f) = aux_sym_3864 x ((fun (g : (Fin 2 → ℂ) → ℂ) z => fderiv ℂ g z v)^[k] f) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ← complex_deriv_eq_lem_48 hf, ih (complex_deriv_mem_lem_5 hf v),
      Function.iterate_succ_apply]

theorem complex_deriv_lem_156 (hf : f ∈ aux_sym_1562) (x v : Fin 2 → ℂ) (k : ℕ) :
    iteratedDeriv k (fun t : ℂ => f (x + t • v)) =
      fun t => (fun (g : (Fin 2 → ℂ) → ℂ) z => fderiv ℂ g z v)^[k] f (x + t • v) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [iteratedDeriv_succ', complex_deriv_eq_lem_38 hf, ih (complex_deriv_mem_lem_5 hf v), Function.iterate_succ_apply]

theorem complex_deriv_eq_lem_43 (hf : f ∈ aux_sym_1562) (x v : Fin 2 → ℂ) (k : ℕ) :
    iteratedDeriv k (fun t : ℂ => f (x + t • v)) 0 = constantCoeff ((aux_sym_6637 v)^[k] (aux_sym_3864 x f)) := by
  rw [complex_deriv_lem_156 hf, complex_deriv_eq_lem_65 hf, eq_of_complex_lem_436]
  simp only [zero_smul, add_zero]

theorem eq_zero_of_complex_lem_44 (hf : f ∈ aux_sym_1562) (x : Fin 2 → ℂ) (h : aux_sym_3864 x f = 0) : f = 0 := funext fun z => by
  have hk : ∀ k, iteratedDeriv k (fun t : ℂ => f (x + t • (z - x))) 0 = 0 := fun k => by
    rw [complex_deriv_eq_lem_43 hf, h, Function.iterate_fixed (by simp [aux_sym_6637]), map_zero]
  have hd : Differentiable ℂ fun t : ℂ => f (x + t • (z - x)) := fun t =>
    (complex_deriv_lem_3 hf _).comp t ((differentiableAt_id.smul_const _).const_add x)
  have e := Complex.taylorSeries_eq_of_entire hd 0 1
  simp only [hk, smul_zero, tsum_zero, one_smul, add_sub_cancel] at e
  exact e.symm

end AuxNs6366

open AuxNs6366 in
theorem aux_lem_17038 : AuxNs6366 := fun x =>
  ⟨⟨auxDef_9231 x, (injective_iff_map_eq_zero _).2 fun f hf => Subtype.ext (eq_zero_of_complex_lem_44 f.2 x hf), fun _ => rfl⟩,
    fun _ hf => ⟨fun i => ⟨aux_mem_lem_2441 hf i, mvpoly_eq_of_complex_lem_13 hf x i⟩, eq_of_complex_lem_536 _ x,
      complex_deriv_eq_lem_43 hf x⟩⟩

end AuxNs3019.AuxNs6114
