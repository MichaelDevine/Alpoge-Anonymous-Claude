import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixTrace7
import Proofs.Matrix.MatrixTraceFinrank7
import Proofs.Matrix.MatrixTraceSubmoduleMem
import Proofs.Matrix.MatrixDetComplex13
import Proofs.Matrix.MatrixDetEuclideanLe2
import Proofs.Matrix.MatrixFinsetSumEq2
import Proofs.Matrix.MatrixComplexFinsetEq9
import Proofs.Matrix.MatrixTraceSubmoduleEq2
import Proofs.Matrix.MatrixDetTraceEq11

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private lemma eq_zero_of_trace_lem_6 (aux_sym_7299 : aux_sym_6390) (aux_sym_3885 : aux_sym_3740) {𝔩 : Lie g} {τ : aux_sym_3628 g}
    (hN : aux_sym_5787 𝔩 τ) {W : AuxNs196 g ℚ} (hW : W ∈ 𝔩) (hWY : ∀ Y ∈ 𝔩, (W * Y).trace = 0) : W = 0 := by
  have hR : toR W ∈ aux_sym_4713 𝔩 := Submodule.subset_span ⟨W, hW, rfl⟩
  have h_step_6597 : ∀ Z ∈ aux_sym_4713 𝔩, (toR W * Z).trace = 0 := by
    intro Z aux_sym_5944
    have hZ' : Z ∈ submoduleDef_92 {A : AuxNs196 g ℚ | ∀ B ∈ ({W} : Set (AuxNs196 g ℚ)), (B * A).trace = 0} :=
      Submodule.span_mono (Set.image_mono fun Y hY B hB => by
        rw [Set.mem_singleton_iff.mp hB]; exact hWY Y hY) aux_sym_5944
    exact ((aux_sym_7299 g).2.1 {W} Z).1 hZ' W rfl
  have h0 : toR W = 0 := (aux_sym_3885 g 𝔩 τ hN).2.1 _ hR h_step_6597
  ext i j
  have := congrFun (congrFun h0 i) j
  simpa [toR] using this

private lemma aux_lem_30147 (X : AuxNs196 g ℚ) : ∃ (B : AuxNs196 g ℤ) (k : ℤ), k ≠ 0 ∧ aux_sym_345 B = (k : ℚ) • X := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ)
    (Finset.univ : Finset (aux_sym_6975 g × aux_sym_6975 g)) (fun p => X p.1 p.2)
  choose z hz using fun p : aux_sym_6975 g × aux_sym_6975 g => hb p (Finset.mem_univ p)
  refine ⟨Matrix.of fun i j => z (i, j), b, nonZeroDivisors.coe_ne_zero b, ?_⟩
  ext i j
  have := hz (i, j)
  simp only [algebraMap_int_eq, eq_intCast] at this
  simp [aux_sym_345, this, zsmul_eq_mul]

private def auxDef_7912 (N : ℕ) (v : aux_decl_822 g ℤ) : Set (AuxNs196 g ℚ) :=
  {X | ∃ (B : AuxNs196 g ℤ) (k : ℤ), k ≠ 0 ∧ aux_sym_345 B = (k : ℚ) • X ∧ (N : ℚ) • aux_sym_345 B = aux_sym_345 (aux_sym_387 v B)}

private lemma iff_of_trace_lem (aux_sym_7299 : aux_sym_6390) (aux_sym_3885 : aux_sym_3740) {𝔩 : Lie g} {τ : aux_sym_3628 g} (hN : aux_sym_5787 𝔩 τ)
    {N : ℕ} (aux_sym_6804 : 0 < N) {v : aux_decl_822 g ℤ}
    (aux_sym_6589 : ∀ A : AuxNs196 g ℤ, aux_sym_345 (aux_sym_387 v A) ∈ 𝔩 ∧
      ∀ Y ∈ 𝔩, (((N : ℚ) • aux_sym_345 A - aux_sym_345 (aux_sym_387 v A)) * Y).trace = 0) (X : AuxNs196 g ℚ) :
    X ∈ 𝔩 ↔ X ∈ auxDef_7912 N v := by
  constructor
  · intro hX
    obtain ⟨B, k, hk, hB⟩ := aux_lem_30147 X
    refine ⟨B, k, hk, hB, ?_⟩
    have aux_sym_6184 : aux_sym_345 B ∈ 𝔩 := hB ▸ 𝔩.smul_mem (k : ℚ) hX
    have hW : (N : ℚ) • aux_sym_345 B - aux_sym_345 (aux_sym_387 v B) ∈ 𝔩 :=
      𝔩.sub_mem (𝔩.smul_mem _ aux_sym_6184) (aux_sym_6589 B).1
    exact sub_eq_zero.mp (eq_zero_of_trace_lem_6 aux_sym_7299 aux_sym_3885 hN hW (aux_sym_6589 B).2)
  · rintro ⟨B, k, hk, hB, hNB⟩
    have hm : ((N : ℚ) * k) • X ∈ 𝔩 := by
      rw [mul_smul, ← hB, hNB]; exact (aux_sym_6589 B).1
    have aux_sym_8036 : ((N : ℚ) * k) ≠ 0 := mul_ne_zero (by exact_mod_cast aux_sym_6804.ne') (by exact_mod_cast hk)
    have h := 𝔩.smul_mem ((N : ℚ) * k)⁻¹ hm
    rwa [smul_smul, inv_mul_cancel₀ aux_sym_8036, one_smul] at h

private lemma aux_lem_33502 (K : ℝ) : {v : aux_decl_822 g ℤ | ∀ a b, |(v a b : ℝ)| ≤ K}.Finite := by
  set M : ℤ := ⌈K⌉
  refine ((Set.finite_Icc (fun _ : (aux_sym_6975 g × aux_sym_6975 g) × (aux_sym_6975 g × aux_sym_6975 g) => -M) fun _ => M).image
    fun f => Matrix.of fun a b => f (a, b)).subset ?_
  intro v aux_sym_6589
  refine ⟨fun p => v p.1 p.2, ⟨fun p => ?_, fun p => ?_⟩, rfl⟩
  · have h := (abs_le.mp ((aux_sym_6589 p.1 p.2).trans (Int.le_ceil K))).1
    have : ((-M : ℤ) : ℝ) ≤ (v p.1 p.2 : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · have h := (abs_le.mp ((aux_sym_6589 p.1 p.2).trans (Int.le_ceil K))).2
    exact_mod_cast h

private lemma aux_exists_lem_301 (aux_sym_7299 : aux_sym_6390) (aux_sym_3885 : aux_sym_3740) (hS : auxDef_1901) (g : ℕ) (c : ℝ) (N : ℕ) (hc : 0 < c) :
    {𝔩 : Lie g | AuxNs313 (𝔩 : Set (AuxNs196 g ℚ)) N ∧ ∃ τ, AuxNs143 c τ ∧ aux_sym_5787 𝔩 τ}.Finite := by
  obtain ⟨C, hC⟩ := hS g c hc
  refine ((aux_lem_33502 (C * N ^ 2)).biUnion fun v _ => Set.Subsingleton.finite
    (s := {𝔩 : Lie g | 0 < N ∧ ∃ τ, aux_sym_5787 𝔩 τ ∧ ∀ A : AuxNs196 g ℤ, aux_sym_345 (aux_sym_387 v A) ∈ 𝔩 ∧
      ∀ Y ∈ 𝔩, (((N : ℚ) • aux_sym_345 A - aux_sym_345 (aux_sym_387 v A)) * Y).trace = 0}) ?_).subset ?_
  · rintro 𝔩 ⟨aux_sym_6804, τ, hN, aux_sym_6589⟩ h_step_24355 ⟨-, τ', hN', hv'⟩
    ext X
    rw [iff_of_trace_lem aux_sym_7299 aux_sym_3885 hN aux_sym_6804 aux_sym_6589, iff_of_trace_lem aux_sym_7299 aux_sym_3885 hN' aux_sym_6804 hv']
  · rintro 𝔩 ⟨hD, τ, hτ, hN⟩
    obtain ⟨v, hvb, aux_sym_6589⟩ := hC 𝔩 τ N hτ hN hD
    exact Set.mem_biUnion hvb ⟨hD.1, τ, hN, aux_sym_6589⟩

theorem aux_lem_8335 : auxDef_4529 := by
  intro g c N hc
  exact aux_exists_lem_301 aux_lem_17026 aux_lem_3471 (aux_lem_26356 aux_lem_18853 aux_lem_17026 aux_lem_3471 aux_lem_15465 aux_lem_22147 aux_lem_11003 aux_lem_3321) g c N hc

end aux_sym_9078
