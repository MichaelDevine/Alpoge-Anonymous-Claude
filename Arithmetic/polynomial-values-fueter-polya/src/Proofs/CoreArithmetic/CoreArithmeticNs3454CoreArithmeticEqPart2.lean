module
public import Proofs.CoreArithmetic.CoreArithmeticNs3454DefsCoreArithmetic1592

@[expose] public section

noncomputable section
namespace Arithmetic2.CoreArithmeticNs3454
open Corollaries.Curves Finset

namespace CoreArithmeticNs736

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : CombinatoricsGraphNs10 k K} {ι : Type} [DecidableEq ι]
  {P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ ι)} (Y : ArtinGaloisDefsNs P)

theorem core_arithmetic_eq_zero_lem_882 (l : ι) (j : 𝓑.WittSubspaceNs16) (f : K) :
    Y.pd (.inr l) (algebraMap P.L Y.E (P.x (.inl j) f)) = 0 := by
  rw [Y.prop_fld_2092, P.prop_fld_2364]
  simp

theorem artin_galois_eq_zero_lem_146 (l : ι) (j : 𝓑.WittSubspaceNs16) : Y.pd (.inr l) (Y.kernel (.inl j)) = 0 := by
  have hnum : Y.pd (.inr l) (∑ l', P.x (.inl j) (𝓑.dual l') • Y.y (𝓑.ω l')) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun l' _ => ?_
    rw [Algebra.smul_def, Derivation.leibniz, Y.prop_fld_666, core_arithmetic_eq_zero_lem_882, smul_zero, smul_zero, add_zero]
  have hden : Y.pd (.inr l) (Y.polynomial_rings_exists_lem_18 (.inl j)) = 0 := by
    rw [ArtinGaloisDefsNs.polynomial_rings_exists_lem_18, map_sub, Y.prop_fld_666, core_arithmetic_eq_zero_lem_882, sub_zero]
  rw [ArtinGaloisDefsNs.kernel, Derivation.leibniz_div, hnum, hden, smul_zero, smul_zero, sub_zero, smul_zero]

theorem core_arithmetic_eq_lem_7956 (p : 𝓑.WittSubspaceNs16 ⊕ ι) (c : P.L) (f : Y.E) :
    Y.pd p (c • f) = c • Y.pd p f + P.pd p c • f := by
  rw [Algebra.smul_def, Derivation.leibniz, Y.prop_fld_2092]
  simp only [smul_eq_mul, Algebra.smul_def]
  ring

theorem core_arithmetic_eq_lem_5114 (l : ι) (j : 𝓑.WittSubspaceNs16) (n : ℕ) (c : P.L) :
    (Y.pd (.inr l))^[n] (c • Y.kernel (.inl j)) = (P.pd (.inr l))^[n] c • Y.kernel (.inl j) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, core_arithmetic_eq_lem_7956, artin_galois_eq_zero_lem_146, smul_zero, zero_add, ih]

theorem sum_mem_lem_486 {A F : Type} [AddCommGroup A] [FunLike F A A] [AddMonoidHomClass F A A] (g : F) (n : ℕ) {α : Type} (s : Finset α) (f : α → A) :
    (⇑g)^[n] (∑ a ∈ s, f a) = ∑ a ∈ s, (⇑g)^[n] (f a) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, map_sum, ih]

theorem core_arithmetic_eq_lem_11340 {A F : Type} [AddCommGroup A] [FunLike F A A] [AddMonoidHomClass F A A] (g : F) (n : ℕ) (a b : A) :
    (⇑g)^[n] (a - b) = (⇑g)^[n] a - (⇑g)^[n] b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, map_sub, ih]

theorem matrix_linear_eq_lem_7640 (l : ι) (n : ℕ) : Y.artin_galois_exists_lem_16 l n = ((n.factorial : ℚ)⁻¹) •
    ((Y.pd (.inr l))^[n] (Y.kernel (.inr l)) -
      ∑ j, (P.pd (.inr l))^[n] (sumDef_20 P l j) • Y.kernel (.inl j)) := by
  have h := core_arithmetic_eq_lem_11340 (Y.pd (.inr l)) n (Y.kernel (.inr l))
    (∑ j, sumDef_20 P l j • Y.kernel (.inl j))
  have hs := sum_mem_lem_486 (Y.pd (.inr l)) n Finset.univ
    (fun j => sumDef_20 P l j • Y.kernel (.inl j))
  rw [ArtinGaloisDefsNs.artin_galois_exists_lem_16, h, hs]
  simp only [core_arithmetic_eq_lem_5114]

variable {Y} {e : ℕ} (Φ : CoreArithmeticNs1128 Y e)

theorem core_arithmetic_mem_lem_560 {f : Y.E} (hf : f ∈ Φ.O) : Φ.combinatorics_graph_ne_zero_of_fin_place_lem f = Φ.mat ⟨f, hf⟩ := by
  simp [CoreArithmeticNs1128.combinatorics_graph_ne_zero_of_fin_place_lem, hf]

theorem abs_mem_lem_284 (p : 𝓑.WittSubspaceNs16 ⊕ ι) (n : ℕ) {f : Y.E} (hf : f ∈ Φ.O) : (Y.pd p)^[n] f ∈ Φ.O := by
  induction n generalizing f with
  | zero => exact hf
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih (Φ.schemes_curves_eq_lem_248 p f hf)

theorem core_arithmetic_eq_lem_13158 (p : 𝓑.WittSubspaceNs16 ⊕ ι) (n : ℕ) {f : Y.E} (hf : f ∈ Φ.O) :
    Φ.combinatorics_graph_ne_zero_of_fin_place_lem ((Y.pd p)^[n] f) = (Φ.combinatorics_graph_ne_zero_of_fin_place_lem f).map (P.pd p)^[n] := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have h : Φ.mat ⟨Y.pd p f, Φ.schemes_curves_eq_lem_248 p f hf⟩ = (Φ.mat ⟨f, hf⟩).map (P.pd p) := Φ.prop_fld_1608 p ⟨f, hf⟩
    rw [Function.iterate_succ_apply, ih (Φ.schemes_curves_eq_lem_248 p f hf), core_arithmetic_mem_lem_560 Φ (Φ.schemes_curves_eq_lem_248 p f hf), core_arithmetic_mem_lem_560 Φ hf, h,
      Matrix.map_map]
    rfl

theorem core_arithmetic_mem_lem_788 {f g : Y.E} (hf : f ∈ Φ.O) (hg : g ∈ Φ.O) : Φ.combinatorics_graph_ne_zero_of_fin_place_lem (f - g) = Φ.combinatorics_graph_ne_zero_of_fin_place_lem f - Φ.combinatorics_graph_ne_zero_of_fin_place_lem g := by
  rw [core_arithmetic_mem_lem_560 Φ (sub_mem hf hg), core_arithmetic_mem_lem_560 Φ hf, core_arithmetic_mem_lem_560 Φ hg, ← map_sub]
  rfl

theorem sum_mem_lem_752 (c : P.L) {f : Y.E} (hf : f ∈ Φ.O) : Φ.combinatorics_graph_ne_zero_of_fin_place_lem (c • f) = c • Φ.combinatorics_graph_ne_zero_of_fin_place_lem f := by
  rw [core_arithmetic_mem_lem_560 Φ (Subalgebra.smul_mem _ hf c), core_arithmetic_mem_lem_560 Φ hf, ← map_smul]
  rfl

theorem sum_mem_lem_2134 {α : Type} (s : Finset α) (f : α → Y.E) (hf : ∀ a, f a ∈ Φ.O) :
    Φ.combinatorics_graph_ne_zero_of_fin_place_lem (∑ a ∈ s, f a) = ∑ a ∈ s, Φ.combinatorics_graph_ne_zero_of_fin_place_lem (f a) := by
  have h : (⟨∑ a ∈ s, f a, Subalgebra.sum_mem _ fun a _ => hf a⟩ : Φ.O) = ∑ a ∈ s, ⟨f a, hf a⟩ := by
    ext
    simp
  rw [core_arithmetic_mem_lem_560 Φ (Subalgebra.sum_mem _ fun a _ => hf a), h, map_sum]
  simp only [core_arithmetic_mem_lem_560 Φ (hf _)]

end CoreArithmeticNs736

open CoreArithmeticNs736 in
theorem core_arithmetic_eq_lem_9392 : CoreArithmeticNs736 := by
  intro k K _ _ _ _ 𝓑 ι _ P Y e Φ l n
  have hK := Φ.prop_fld_1478
  have hsum : ∀ j, (P.pd (.inr l))^[n] (sumDef_20 P l j) • Y.kernel (.inl j) ∈ Φ.O :=
    fun j => Subalgebra.smul_mem _ (hK _) _
  rw [matrix_linear_eq_lem_7640, ← Rat.cast_smul_eq_qsmul P.L, ← Rat.cast_smul_eq_qsmul P.L,
    sum_mem_lem_752 Φ _ (sub_mem (abs_mem_lem_284 Φ _ n (hK _)) (Subalgebra.sum_mem _ fun j _ => hsum j)),
    core_arithmetic_mem_lem_788 Φ (abs_mem_lem_284 Φ _ n (hK _)) (Subalgebra.sum_mem _ fun j _ => hsum j),
    core_arithmetic_eq_lem_13158 Φ _ n (hK _), sum_mem_lem_2134 Φ _ _ hsum]
  simp only [sum_mem_lem_752 Φ _ (hK _)]

end Arithmetic2.CoreArithmeticNs3454
