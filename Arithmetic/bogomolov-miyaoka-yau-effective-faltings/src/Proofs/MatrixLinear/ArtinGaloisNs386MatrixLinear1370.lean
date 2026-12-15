import Proofs.ArtinGalois.ArtinGaloisNs386CoeffAbsIff
import Proofs.MatrixLinear.ArtinGaloisNs386MatrixLinearEq
import Proofs.ArtinGalois.FieldArtinGaloisMemPart2

noncomputable section

open Module Filter IntermediateField
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Field.ArtinGaloisNs386
open Genus Genus.PolynomialRingsNs50
open WittSubspaceWeightsNs4 (CoreArithmeticEchelonNs)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {g : ℕ} {A : Subalgebra k k⸨X⸩}
  {j : K →ₐ[k] k⸨X⸩} {ι : A →ₐ[k] K}

theorem matrix_linear_prop_lem_1370 (j : K →ₐ[k] k⸨X⸩) {φ : K} (hφ : φ ∉ (algebraMap k K).range) :
    Transcendental k φ := by
  have key {f : K} (hf : IsAlgebraic k f) : 0 ≤ (j f).order := by
    obtain ⟨P, hP⟩ := artin_galois_iff_lem_480 j
    exact (hP f).1 ((artin_galois_mem_lem_1216 0 f).1 hf.isIntegral.tower_top P
      (fun a => (hP _).2 (artin_galois_ne_zero_lem_178 j a).ge) P.zero_mem)
  intro h
  obtain ⟨a, ha | ha⟩ := mvpoly_poly_eq_lem_198 j (key h)
  · exact hφ ⟨a, ha.symm⟩
  · have := key (h.isIntegral.sub (isIntegral_algebraMap (x := a))).isAlgebraic.inv
    rw [abs_eq_lem_364] at this
    omega

theorem matrix_linear_eq_lem_1434 (c : ConvexMeasureNs20) (h : CoreArithmeticEchelonNs g A) (hι : ∀ a, j (ι a) = a)
    (hK : ∀ f, ∃ a b : A, b ≠ 0 ∧ f * ι b = ι a) {φ : K} (hφ : Transcendental k φ) : FiniteDimensional k⟮φ⟯ K := by
  have h0 {a : A} (a0 : a ≠ 0) : ι a ≠ 0 := fun e => a0 (Subtype.ext (by rw [← hι, e, map_zero]; rfl))
  have ev (f : A) : ∀ᶠ d in atTop, f ∈ artinGaloisDef_40 A d :=
    eventually_atTop.2 ⟨(-f.1.order).toNat, fun d hd => artin_galois_mem_lem_1250.2 (by omega)⟩
  have mul {x y : A} {d e : ℕ} (hx : x ∈ artinGaloisDef_40 A d) (hy : y ∈ artinGaloisDef_40 A e) : x * y ∈ artinGaloisDef_40 A (d + e) := by
    by_cases h : x * y = 0
    · exact h ▸ zero_mem _
    rw [artin_galois_mem_lem_1250] at *
    rw [MulMemClass.coe_mul, HahnSeries.order_mul (by simpa using left_ne_zero_of_mul h)
      (by simpa using right_ne_zero_of_mul h)]
    omega
  have pow {x : A} {d : ℕ} (hx : x ∈ artinGaloisDef_40 A d) (i : ℕ) : x ^ i ∈ artinGaloisDef_40 A (i * d) := by
    rw [artin_galois_mem_lem_1250] at *
    rw [SubmonoidClass.coe_pow, HahnSeries.order_pow, nsmul_eq_mul]
    push_cast
    nlinarith
  choose p q q0 hq using hK
  obtain ⟨D, ha, hb⟩ := ((ev (p φ)).and (ev (q φ))).exists
  refine Module.rank_lt_aleph0_iff.1 ((rank_le (n := D) fun s hs => ?_).trans_lt (Cardinal.natCast_lt_aleph0))
  have hd : ∏ y ∈ s, q y ≠ 0 := Finset.prod_ne_zero_iff.2 fun y _ => q0 y
  have (y : s) : ∃ z, ι z = y * ι (∏ y ∈ s, q y) := by
    obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem q y.2
    exact ⟨p y * e, by rw [he, map_mul, map_mul, ← hq, mul_assoc]⟩
  choose z hz using this
  obtain ⟨E, hE⟩ := (eventually_all.2 fun y => ev (z y)).exists
  obtain ⟨_, hle, -⟩ := finrank_le_lem_176 c h ((E + 1) * D + E)
  let v (x : Fin (E + 2) × s) : artinGaloisDef_40 A ((E + 1) * D + E) := ⟨p φ ^ x.1.1 * q φ ^ (E + 1 - x.1.1) * z x.2, by
    convert mul (mul (pow ha x.1) (pow hb (E + 1 - x.1))) (hE x.2) using 3
    rw [← add_mul, Nat.add_sub_cancel' (Nat.le_of_lt_succ x.1.2)]⟩
  have core_arithmetic_eq_lem_15176 : LinearIndependent k v := by
    refine .of_comp (LinearMap.mulLeft k (ι (q φ) ^ (E + 1) * ι (∏ y ∈ s, q y))⁻¹ ∘ₗ ι.toLinearMap ∘ₗ
      (artinGaloisDef_40 A _).subtype) ?_
    convert (matrix_linear_eq_of_lin_indep_lem_36 hφ hs).comp (fun x : Fin (E + 2) × s => (x.1.1, x.2))
      fun x y e => Prod.ext (Fin.ext (Prod.ext_iff.1 e).1) (Prod.ext_iff.1 e).2 using 1
    funext x
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ x.1.2)
    have := h0 (q0 φ)
    have := h0 hd
    simp only [v, Function.comp, LinearMap.comp_apply, LinearMap.mulLeft_apply, Submodule.subtype_apply,
      AlgHom.toLinearMap_apply, map_mul, map_pow, hz, ← hq, hm, Nat.add_sub_cancel_left, pow_add, mul_pow]
    field_simp
  have := core_arithmetic_eq_lem_15176.fintype_card_le_finrank.trans hle
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] at this
  nlinarith

end Arithmetic2.MilnorWood.Field.ArtinGaloisNs386
