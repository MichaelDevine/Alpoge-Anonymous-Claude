module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs3894
public import Mathlib.LinearAlgebra.Eigenspace.Pi
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.FieldTheory.Separable
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

namespace ArtinDedekindLSeries.ArtinGaloisNs3032

open scoped Classical

open Module

variable {H : Type} [Group H] [Fintype H] {W : Type} [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ W] (τ : Representation ℂ H W)

theorem artin_galois_ne_zero_lem_404 (g : H) : Module.End.IsSemisimple (τ g) := by
  have hn : ((orderOf g : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (orderOf_pos g).ne'
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (Polynomial.separable_X_pow_sub_C (1 : ℂ) hn one_ne_zero).squarefree ?_
  rw [map_sub, Polynomial.aeval_X_pow, Polynomial.aeval_C, map_one, ← map_pow,
    pow_orderOf_eq_one, map_one, sub_self]

variable (A : Subgroup H)

noncomputable def norm_le_of_matrix_abs_lem_2 (χ : A → ℂ) : Submodule ℂ W :=
  ⨅ a : A, Module.End.eigenspace (τ a) (χ a)

theorem submodule_eq_lem_370 {χ : A → ℂ} {v : W} : v ∈ norm_le_of_matrix_abs_lem_2 τ A χ ↔ ∀ a : A, τ a v = χ a • v := by
  simp [norm_le_of_matrix_abs_lem_2, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]

theorem artin_galois_prop_lem_1150 (χ : A → ℂ) :
    norm_le_of_matrix_abs_lem_2 τ A χ = ⨅ a : A, Module.End.maxGenEigenspace (τ a) (χ a) :=
  iInf_congr fun a =>
    ((artin_galois_ne_zero_lem_404 τ a).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace _).symm

variable {A}

theorem artin_galois_prop_lem_3084 (h_step_hyp_34548 : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) (a b : A) :
    Commute (τ a) (τ b) := by
  show τ a * τ b = τ b * τ a
  rw [← map_mul, ← map_mul, h_step_hyp_34548 _ a.2 _ b.2]

theorem artin_galois_mem_lem_894 (h_step_hyp_34548 : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) : iSupIndep (norm_le_of_matrix_abs_lem_2 τ A) := by
  rw [show norm_le_of_matrix_abs_lem_2 τ A = fun χ => ⨅ a : A, Module.End.maxGenEigenspace (τ a) (χ a) from
    funext (artin_galois_prop_lem_1150 τ A)]
  exact Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo (fun a : A => τ a)
    fun a b φ => Module.End.mapsTo_maxGenEigenspace_of_comm (artin_galois_prop_lem_3084 τ h_step_hyp_34548 b a) φ

theorem artin_galois_eq_lem_10600 (h_step_hyp_34548 : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) : ⨆ χ, norm_le_of_matrix_abs_lem_2 τ A χ = ⊤ := by
  simp_rw [artin_galois_prop_lem_1150]
  exact Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
    (fun a : A => τ a) (fun a b _ => artin_galois_prop_lem_3084 τ h_step_hyp_34548 a b)
    fun a => Module.End.iSup_maxGenEigenspace_eq_top _

variable (hA : A.Normal)

def artinGaloisDef_858 (g : H) (χ : A → ℂ) : A → ℂ :=
  fun a => χ ⟨g⁻¹ * a * g, hA.conj_mem' _ a.2 g⟩

theorem artin_galois_eq_lem_6878 (χ : A → ℂ) : artinGaloisDef_858 hA 1 χ = χ :=
  funext fun a => congrArg χ (Subtype.ext (by
    show (1 : H)⁻¹ * (a : H) * 1 = a
    group))

theorem artin_galois_eq_lem_10466 (g h : H) (χ : A → ℂ) :
    artinGaloisDef_858 hA (g * h) χ = artinGaloisDef_858 hA g (artinGaloisDef_858 hA h χ) :=
  funext fun a => congrArg χ (Subtype.ext (by
    show (g * h)⁻¹ * (a : H) * (g * h) = h⁻¹ * (g⁻¹ * a * g) * h
    group))

theorem artin_galois_mem_lem_58 (g : H) (χ : A → ℂ) :
    ∀ v ∈ norm_le_of_matrix_abs_lem_2 τ A χ, τ g v ∈ norm_le_of_matrix_abs_lem_2 τ A (artinGaloisDef_858 hA g χ) := by
  intro v core_arithmetic_eq_lem_15176
  rw [submodule_eq_lem_370] at core_arithmetic_eq_lem_15176 ⊢
  intro a
  have h1 : τ (g⁻¹ * a * g) v = χ ⟨g⁻¹ * a * g, hA.conj_mem' _ a.2 g⟩ • v :=
    core_arithmetic_eq_lem_15176 ⟨g⁻¹ * a * g, hA.conj_mem' _ a.2 g⟩
  have h2 : τ a (τ g v) = τ g (τ (g⁻¹ * a * g) v) := by
    show (τ a * τ g) v = (τ g * τ (g⁻¹ * a * g)) v
    rw [← map_mul, ← map_mul, show g * (g⁻¹ * (a : H) * g) = a * g by group]
  exact h2.trans ((congrArg (τ g) h1).trans (map_smul (τ g) _ v))

theorem artin_galois_ne_lem_92 (g : H) {χ : A → ℂ} (hχ : norm_le_of_matrix_abs_lem_2 τ A χ ≠ ⊥) :
    norm_le_of_matrix_abs_lem_2 τ A (artinGaloisDef_858 hA g χ) ≠ ⊥ := by
  obtain ⟨v, core_arithmetic_eq_lem_15176, abs_sum_le_lem_246⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hχ
  refine (Submodule.ne_bot_iff _).mpr ⟨τ g v, artin_galois_mem_lem_58 τ hA g χ v core_arithmetic_eq_lem_15176, fun h => abs_sum_le_lem_246 ?_⟩
  have : τ g⁻¹ (τ g v) = v := by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  rw [← this, h, map_zero]

noncomputable def convexMeasureDef_44 : MulAction H {χ : A → ℂ // norm_le_of_matrix_abs_lem_2 τ A χ ≠ ⊥} where
  smul g χ := ⟨artinGaloisDef_858 hA g χ.1, artin_galois_ne_lem_92 τ hA g χ.2⟩
  one_smul χ := Subtype.ext (artin_galois_eq_lem_6878 hA χ.1)
  mul_smul g h χ := Subtype.ext (artin_galois_eq_lem_10466 hA g h χ.1)

end ArtinDedekindLSeries.ArtinGaloisNs3032
