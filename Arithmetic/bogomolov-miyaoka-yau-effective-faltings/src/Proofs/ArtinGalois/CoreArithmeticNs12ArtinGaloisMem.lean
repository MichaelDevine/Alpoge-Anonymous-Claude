import Proofs.ArtinGalois.ParshinArtinGaloisEq
import Proofs.MatrixLinear.CoreArithmeticNs12ArtinGaloisStruct86

noncomputable section

namespace Arithmetic2.Parshin.CoreArithmeticNs12

open Module CoreArithmeticNs3662 IntermediateField
open scoped NNReal Classical Matrix

namespace ArtinGaloisNs1382

variable {L : Type} [Field L] (S : MatrixLinearNs2202 L) (w : S.CoreArithmeticNs3758 → ℚ)

theorem artin_galois_mem_lem_760 {β : S.CoreArithmeticNs3758} (h : β ∈ S.convexMeasureDef_14) : S.matrix_linear_eq_lem_3368 β ∈ S.convexMeasureDef_14 := by
  simp only [MatrixLinearNs2202.convexMeasureDef_14, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h ⊢
  rw [S.prop_fld_1118]
  exact fun e => h e.symm

def derivDef_38 : (S.ι → ℚ) →ₗ[ℚ] (S.ι → ℚ) where
  toFun h i := ∑ β ∈ S.convexMeasureDef_14 with β.1 = i, w β * (h β.1 - h (S.matrix_linear_eq_lem_3368 β).1)
  map_add' h g := by
    funext i
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun β _ => by ring
  map_smul' c h := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ => by ring

def witt_subspace_eq_lem_40 : (S.ι → ℚ) →ₗ[ℚ] ℚ where
  toFun e := ∑ i, e i
  map_add' e f := by simp [Finset.sum_add_distrib]
  map_smul' c e := by simp [Finset.mul_sum]

theorem sum_mem_lem_1638 (h : S.ι → ℚ) (i : S.ι) :
    derivDef_38 S w h i = ∑ β ∈ S.convexMeasureDef_14 with β.1 = i, w β * (h β.1 - h (S.matrix_linear_eq_lem_3368 β).1) := rfl

theorem core_arithmetic_eventually_lem_2 (hw : ∀ β ∈ S.convexMeasureDef_14, 0 < w β ∧ w (S.matrix_linear_eq_lem_3368 β) = w β) :
    LinearMap.range (derivDef_38 S w) ≤ LinearMap.ker (witt_subspace_eq_lem_40 S) := by
  rintro _ ⟨h, rfl⟩
  show ∑ i, derivDef_38 S w h i = 0
  simp only [sum_mem_lem_1638]
  rw [Finset.sum_fiberwise S.convexMeasureDef_14 (fun β => β.1) (fun β => w β * (h β.1 - h (S.matrix_linear_eq_lem_3368 β).1))]
  have hs : ∑ β ∈ S.convexMeasureDef_14, w β * h (S.matrix_linear_eq_lem_3368 β).1 = ∑ β ∈ S.convexMeasureDef_14, w β * h β.1 :=
    Finset.sum_nbij' S.matrix_linear_eq_lem_3368 S.matrix_linear_eq_lem_3368 (fun β hβ => artin_galois_mem_lem_760 S hβ) (fun β hβ => artin_galois_mem_lem_760 S hβ)
      (fun β _ => S.prop_fld_1118 β) (fun β _ => S.prop_fld_1118 β)
      (fun β hβ => by rw [(hw β hβ).2])
  simp only [mul_sub, Finset.sum_sub_distrib, hs, sub_self]

theorem artin_galois_eq_lem_1860 (hc : S.ComplexAnalyticNs122) (hw : ∀ β ∈ S.convexMeasureDef_14, 0 < w β ∧ w (S.matrix_linear_eq_lem_3368 β) = w β)
    {h : S.ι → ℚ} (hh : derivDef_38 S w h = 0) (i j : S.ι) : h i = h j := by
  have := S.pos
  obtain ⟨m, hm⟩ := Finite.exists_max h
  have key : {i | h i = h m} = Set.univ := by
    refine hc _ ⟨m, rfl⟩ fun β hβ => ?_
    simp only [Set.mem_ofPred_eq] at hβ ⊢
    by_cases hn : β ∈ S.convexMeasureDef_14
    · have h0 := congrFun hh β.1
      rw [sum_mem_lem_1638, Pi.zero_apply] at h0
      have hnn : ∀ b ∈ S.convexMeasureDef_14.filter (fun b => b.1 = β.1),
          0 ≤ w b * (h b.1 - h (S.matrix_linear_eq_lem_3368 b).1) := by
        intro b hb
        rw [Finset.mem_filter] at hb
        refine mul_nonneg (hw b hb.1).1.le ?_
        rw [hb.2, hβ]
        linarith [hm (S.matrix_linear_eq_lem_3368 b).1]
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0 β (Finset.mem_filter.2 ⟨hn, rfl⟩)
      rcases mul_eq_zero.1 h1 with h2 | h2
      · exact absurd h2 (hw β hn).1.ne'
      · linarith
    · have ho : S.matrix_linear_eq_lem_3368 β = β := by
        by_contra coeff_ne_zero_of_val_lem
        exact hn (by simp [MatrixLinearNs2202.convexMeasureDef_14, coeff_ne_zero_of_val_lem])
      rw [ho]
      exact hβ
  have hi : i ∈ {i | h i = h m} := key ▸ Set.mem_univ i
  have hj : j ∈ {i | h i = h m} := key ▸ Set.mem_univ j
  exact hi.trans hj.symm

theorem finrank_le_lem_328 (hc : S.ComplexAnalyticNs122) (hw : ∀ β ∈ S.convexMeasureDef_14, 0 < w β ∧ w (S.matrix_linear_eq_lem_3368 β) = w β) :
    Module.finrank ℚ (LinearMap.ker (derivDef_38 S w)) ≤ 1 := by
  obtain ⟨i0⟩ := S.pos
  have coeff_ne_zero_of_val_lem : (fun _ : S.ι => (1 : ℚ)) ≠ 0 := fun e => one_ne_zero (congrFun e i0)
  have hle : LinearMap.ker (derivDef_38 S w) ≤ Submodule.span ℚ {fun _ : S.ι => (1 : ℚ)} := by
    intro h hh
    rw [Submodule.mem_span_singleton]
    refine ⟨h i0, funext fun j => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_one]
    exact artin_galois_eq_lem_1860 S w hc hw (LinearMap.mem_ker.1 hh) i0 j
  exact (Submodule.finrank_mono hle).trans (finrank_span_singleton coeff_ne_zero_of_val_lem).le

theorem matrix_linear_eq_lem_82 (hc : S.ComplexAnalyticNs122) (hw : ∀ β ∈ S.convexMeasureDef_14, 0 < w β ∧ w (S.matrix_linear_eq_lem_3368 β) = w β) :
    LinearMap.range (derivDef_38 S w) = LinearMap.ker (witt_subspace_eq_lem_40 S) := by
  obtain ⟨i0⟩ := S.pos
  apply Submodule.eq_of_le_of_finrank_le (core_arithmetic_eventually_lem_2 S w hw)
  have h1 := LinearMap.finrank_range_add_finrank_ker (derivDef_38 S w)
  have h2 := LinearMap.finrank_range_add_finrank_ker (witt_subspace_eq_lem_40 S)
  have h3 : LinearMap.range (witt_subspace_eq_lem_40 S) = ⊤ := by
    refine LinearMap.range_eq_top.2 fun c => ⟨Pi.single i0 c, ?_⟩
    show ∑ i, Pi.single i0 c i = c
    simp
  rw [h3, finrank_top, Module.finrank_self] at h2
  have h4 := finrank_le_lem_328 S w hc hw
  omega

end ArtinGaloisNs1382

theorem ArtinGaloisNs1382 : IsMatrixLinearEqPred1468 := by
  intro L _ S w e hc hw he
  have hm : e ∈ LinearMap.ker (ArtinGaloisNs1382.witt_subspace_eq_lem_40 S) := he
  rw [← ArtinGaloisNs1382.matrix_linear_eq_lem_82 S w hc hw] at hm
  obtain ⟨h, hh⟩ := hm
  exact ⟨h, fun i => congrFun hh i⟩

end Arithmetic2.Parshin.CoreArithmeticNs12
