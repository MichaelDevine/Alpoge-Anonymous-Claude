module

public import Proofs.WittSubspace.MatrixLinearNs1650WittSubspaceEqPart2
import Proofs.CoreArithmetic.CoreArithmeticHomNsHomPart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370
variable {K : Type} [Field K] {M M' : ConvexMeasureNs826.{0} K} {p n : ℕ} (L : ZMod (p ^ n) → ConvexMeasureCellNs8 M) (D : ℕ)

def zmodZmodDef_172 (w : ZMod (p ^ n)) : (TensorLiouvilleTellNs M)ˣ := (L (w * 2⁻¹)).tor p D (-1) * (L 0).tor p D (-1)
open Classical in
def wittZmodDef (w : ZMod (p ^ n)) (τ : K) : (TensorLiouvilleTellNs M)ˣ :=
  if h : τ = 0 then 1
  else ((L 0).tor p D (Units.mk0 τ h))⁻¹ * zmodZmodDef_172 L D w * (L 0).tor p D (Units.mk0 τ h)
def coeffZmodWittDef (ξ : WittVector p K) : (TensorLiouvilleTellNs M)ˣ :=
  (List.ofFn fun j : Fin n =>
    wittZmodDef L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (ξ.coeff j ^ p ^ (n - 1 - j))).prod

theorem zmod_eq_lem_292 (w : ZMod (p ^ n)) : wittZmodDef L D w 0 = 1 := by simp [wittZmodDef]

theorem witt_subspace_eq_of_zmod_lem_34 {Φ : M.toCoreArithmeticNs170.Hom M'.toCoreArithmeticNs170} (h : ConvexMeasureNs826.ConvexMeasureNs748 Φ) (w : ZMod (p ^ n)) (τ : K) :
    Units.map (convexMeasureDef_478 Φ).toMonoidHom (wittZmodDef L D w τ) = wittZmodDef (fun z => (L z).map h) D w τ := by
  simp only [wittZmodDef, zmodZmodDef_172]
  split_ifs <;> simp only [map_mul, map_inv, map_one, ConvexMeasureCellNs8.convex_measure_eq_lem_3018 _ h]

private def wittSubspaceDef_558 : Subalgebra K (TensorLiouvilleTellNs M) where
  carrier := {x | (∀ φ, (∀ z, (L z).ConvexMeasureCellNs6 φ) → Commute φ x) ∧ ∀ T, (∀ z, (L z).ConvexMeasureShiftNs2 T) → Stab x T}
  mul_mem' hx hy :=
    ⟨fun φ h => (hx.1 φ h).mul_right (hy.1 φ h), fun T h => (hx.2 T h).mul (hy.2 T h)⟩
  add_mem' hx hy :=
    ⟨fun φ h => (hx.1 φ h).add_right (hy.1 φ h), fun T h => (hx.2 T h).add (hy.2 T h)⟩
  algebraMap_mem' a := ⟨fun φ _ => Algebra.commute_algebraMap_right a φ, fun T _ => by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (Stab.mvpoly_poly_eq_lem T).smul a⟩

private theorem witt_subspace_mem_of_zmod_lem (z : ZMod (p ^ n)) (f : ℝ → K) : (L z).polynomial_rings_eq_lem_74 f ∈ wittSubspaceDef_558 L :=
  ⟨fun φ h => (h z f).symm, fun T h => ConvexMeasureCellNs8.convex_measure_iff_lem_206 (h z) f⟩

private theorem witt_subspace_mem_lem_374 {G : CoreArithmeticNs506 M} (hπ : ∀ a, G.π a ∈ wittSubspaceDef_558 L) (x : TensorLiouvilleTellNs M)
    (h : ∀ a b, G.π a * x * G.π b ∈ wittSubspaceDef_558 L) : x ∈ wittSubspaceDef_558 L := by
  refine ⟨fun φ hφ => CombinatoricsGraphNs318.core_arithmetic_eq_lem_23022 G fun a b => ?_,
    fun T hT => G.convex_measure_prop_lem_1374 fun a b => (h a b).2 T hT⟩
  have ha := ((hπ a).1 φ hφ).eq
  have hb := ((hπ b).1 φ hφ).eq
  calc G.π a * (φ * x) * G.π b = φ * (G.π a * x * G.π b) := by
        rw [← mul_assoc, ← ha]; simp only [mul_assoc]
    _ = G.π a * x * G.π b * φ := ((h a b).1 φ hφ).eq
    _ = G.π a * (x * φ) * G.π b := by rw [mul_assoc _ _ φ, ← hb]; simp only [mul_assoc]

variable [Fact p.Prime]

private theorem zmod_exists_lem_8 (hL : ∀ z, (L z).deriv_norm_integral_le_lem_2 = (L 0).deriv_norm_integral_le_lem_2) :
    ∃ G : CoreArithmeticNs506 M, (∀ i, G.π i = (L 0).card_abs_prod_le_lem p D i) ∧ ∀ (w : ZMod (p ^ n)) (j : Fin n),
      (∃ c, CoreArithmeticHomNs.CoreArithmeticHomNs2 G (wittSubspaceDef_558 L) (fun τ => (wittZmodDef L D w (τ j)).1) c) ∧
      ∃ c, CoreArithmeticHomNs.CoreArithmeticHomNs2 G (wittSubspaceDef_558 L) (fun τ => (wittZmodDef L D w (τ j))⁻¹.1) c := by
  obtain ⟨G, hπ, matrix_eq_lem_224, -, hlt⟩ := (L 0).convex_measure_eq_lem_7204 (Fact.out : p.Prime).ne_zero D
  have hA a : G.π a ∈ wittSubspaceDef_558 L := hπ a ▸ witt_subspace_mem_of_zmod_lem L 0 _
  have tor (t : Kˣ) : ((L 0).tor p D t).1 = G.polynomial_rings_eq_lem_74 fun i => (t : K) ^ i := (matrix_eq_lem_224 _).symm
  have sumDef_340 (v : (TensorLiouvilleTellNs M)ˣ) (g : K → (TensorLiouvilleTellNs M)ˣ) (matrixLinearDef_936 : g 0 = 1)
      (gt : ∀ t (ht : t ≠ 0),
        g t = ((L 0).tor p D (Units.mk0 t ht))⁻¹ * v * (L 0).tor p D (Units.mk0 t ht))
      (core_arithmetic_eq_lem_15176 : v.1 ∈ wittSubspaceDef_558 L) (up : ∀ a b, b < a → G.π a * v.1 * G.π b = 0)
      (diag : ∀ a, G.π a * v.1 * G.π a = G.π a) (j : Fin n) :
      ∃ c, CoreArithmeticHomNs.CoreArithmeticHomNs2 G (wittSubspaceDef_558 L) (fun τ => (g (τ j)).1) c :=
    CoreArithmeticHomNs.core_arithmetic_exists_lem_1216 (f := fun t => (g t).1) (witt_subspace_mem_lem_374 L hA) hA core_arithmetic_eq_lem_15176 up diag
      (fun t a b => by
      by_cases ht : t = 0
      · subst ht
        rw [matrixLinearDef_936, Units.val_one]
        exact CoreArithmeticHomNs.core_arithmetic_eq_lem_21448 up diag a b
      · rw [gt t ht, Units.val_mul, Units.val_mul, ← map_inv, tor, tor]
        simpa using CoreArithmeticHomNs.core_arithmetic_eq_lem_18816 up ht a b) j
  refine ⟨G, hπ, fun w j => ?_⟩
  obtain ⟨G', -, core_arithmetic_eq_of_matrix_lem_590, -, hlt'⟩ := (L (w * 2⁻¹)).convex_measure_eq_lem_7204 (Fact.out : p.Prime).ne_zero D
  have hh i : G'.core_arithmetic_le_lem_36 i = G.core_arithmetic_le_lem_36 i := by rw [hlt, hlt', hL]
  let s : ℤ → K := fun i => (-1) ^ i
  have matrixLinearDef_1370 a : s a * s a = 1 := by simp [s, ← mul_zpow]
  have e : (zmodZmodDef_172 L D w).1 = G'.polynomial_rings_eq_lem_74 s * G.polynomial_rings_eq_lem_74 s := by rw [zmodZmodDef_172, Units.val_mul, tor, ConvexMeasureCellNs8.convex_measure_eq_lem_6262, core_arithmetic_eq_of_matrix_lem_590]; rfl
  have e' : (zmodZmodDef_172 L D w)⁻¹.1 = G.polynomial_rings_eq_lem_74 s * G'.polynomial_rings_eq_lem_74 s := by
    rw [zmodZmodDef_172, mul_inv_rev, ← map_inv, ← map_inv, inv_neg_one, Units.val_mul, tor, ConvexMeasureCellNs8.convex_measure_eq_lem_6262, core_arithmetic_eq_of_matrix_lem_590]
    rfl
  have m1 : G.polynomial_rings_eq_lem_74 s ∈ wittSubspaceDef_558 L := matrix_eq_lem_224 s ▸ witt_subspace_mem_of_zmod_lem L 0 _
  have log_sum_prod_exists_lem : G'.polynomial_rings_eq_lem_74 s ∈ wittSubspaceDef_558 L := core_arithmetic_eq_of_matrix_lem_590 s ▸ witt_subspace_mem_of_zmod_lem L _ _
  have core_arithmetic_eq_lem_17920 a b : G.π a * (G'.polynomial_rings_eq_lem_74 s * G.polynomial_rings_eq_lem_74 s) * G.π b = s b • (G.π a * G'.polynomial_rings_eq_lem_74 s * G.π b) := by
    rw [← mul_assoc, mul_assoc _ (G.polynomial_rings_eq_lem_74 s), G.convex_measure_eq_lem_7614, mul_smul_comm]
  have matrix_det_abs_eq_lem_8 a b : G.π a * (G.polynomial_rings_eq_lem_74 s * G'.polynomial_rings_eq_lem_74 s) * G.π b = s a • (G.π a * G'.polynomial_rings_eq_lem_74 s * G.π b) := by
    rw [← mul_assoc, G.convex_measure_eq_lem_3544, smul_mul_assoc, smul_mul_assoc]
  have d a : s a • (G.π a * G'.polynomial_rings_eq_lem_74 s * G.π a) = G.π a := by
    rw [CoreArithmeticHomNs.abs_eq_lem_1018 hh, smul_smul, matrixLinearDef_1370, one_smul]
  exact ⟨sumDef_340 _ _ (zmod_eq_lem_292 L D w) (fun t ht => by simp [wittZmodDef, ht]) (e ▸ mul_mem log_sum_prod_exists_lem m1)
      (fun a b hab => by rw [e, core_arithmetic_eq_lem_17920, CoreArithmeticHomNs.abs_eq_zero_lem_338 hh s hab, _root_.smul_zero])
      (fun a => by rw [e, core_arithmetic_eq_lem_17920, d]) j,
    sumDef_340 _ (fun t => (wittZmodDef L D w t)⁻¹) (by simp [zmod_eq_lem_292]) (fun t ht => by simp [wittZmodDef, ht, mul_assoc])
      (e' ▸ mul_mem m1 log_sum_prod_exists_lem)
      (fun a b hab => by rw [e', matrix_det_abs_eq_lem_8, CoreArithmeticHomNs.abs_eq_zero_lem_338 hh s hab, _root_.smul_zero])
      (fun a => by rw [e', matrix_det_abs_eq_lem_8, d]) j⟩

omit [Fact p.Prime] in
private theorem coeff_eq_of_witt_lem_36 {N : ConvexMeasureCellNs8 M} {G : CoreArithmeticNs506 M} (π : ∀ i, G.π i = N.card_abs_prod_le_lem p D i)
    {A : Subalgebra K (TensorLiouvilleTellNs M)}
    {F : (Fin n → K) → TensorLiouvilleTellNs M} {c : MvPowerSeries (Fin n) (TensorLiouvilleTellNs M)} (h : CoreArithmeticHomNs.CoreArithmeticHomNs2 G A F c)
    {f : WittVector p K → TensorLiouvilleTellNs M} (hf : ∀ ξ, f ξ = F fun j => ξ.coeff j ^ p ^ (n - 1 - j)) :
    MatrixLinearNs130 N D f fun I => MvPowerSeries.coeff I c :=
  ⟨h.zero, fun I a => by simpa [π] using h.deg I a,
    fun ξ a b hab => by rw [hf, ← π, ← π]; exact h.up _ a b hab,
    fun ξ a k => by
      rw [hf, ← π, ← π, h.poly, CoreArithmeticHomNs.hom, Finset.sum_mul]
      simp only [smul_mul_assoc, wittCoeffProdDef]⟩

theorem witt_subspace_eq_lem_3034 : coeffZmodWittDef L D 0 = 1 := List.prod_eq_one fun x hx => by
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
  rw [WittVector.zero_coeff, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), zmod_eq_lem_292]
set_option linter.unusedSectionVars false in
theorem witt_eq_of_coeff_lem_22 {ξ val_fld_48 : WittVector p K} (h : ∀ j < n, ξ.coeff j = val_fld_48.coeff j) :
    coeffZmodWittDef L D ξ = coeffZmodWittDef L D val_fld_48 := by
  simp only [coeffZmodWittDef, fun j : Fin n => h j j.2]
set_option linter.unusedSectionVars false in
theorem witt_subspace_eq_of_witt_lem_50 {Φ : M.toCoreArithmeticNs170.Hom M'.toCoreArithmeticNs170} (h : ConvexMeasureNs826.ConvexMeasureNs748 Φ) (ξ : WittVector p K) :
    Units.map (convexMeasureDef_478 Φ).toMonoidHom (coeffZmodWittDef L D ξ) = coeffZmodWittDef (fun z => (L z).map h) D ξ := by
  simp only [coeffZmodWittDef, map_list_prod, List.map_ofFn, Function.comp_def, witt_subspace_eq_of_zmod_lem_34 L D h]
theorem artin_galois_exists_of_card_lem (hL : ∀ z, (L z).deriv_norm_integral_le_lem_2 = (L 0).deriv_norm_integral_le_lem_2) : ∃ co artin_galois_eq_zero_lem_818 : (Fin n →₀ ℕ) → TensorLiouvilleTellNs M,
    MatrixLinearNs130 (L 0) D (fun ξ => (coeffZmodWittDef L D ξ).1) co ∧ MatrixLinearNs130 (L 0) D (fun ξ => (coeffZmodWittDef L D ξ)⁻¹.1) artin_galois_eq_zero_lem_818 ∧
    (∀ φ, (∀ z, (L z).ConvexMeasureCellNs6 φ) →
      (∀ ξ, Commute φ (coeffZmodWittDef L D ξ).1) ∧ ∀ I, Commute φ (co I) ∧ Commute φ (artin_galois_eq_zero_lem_818 I)) ∧
    ∀ T, (∀ z, (L z).ConvexMeasureShiftNs2 T) →
      (∀ ξ, Stab (coeffZmodWittDef L D ξ).1 T ∧ Stab (coeffZmodWittDef L D ξ)⁻¹.1 T) ∧
        ∀ I, Stab (co I) T ∧ Stab (artin_galois_eq_zero_lem_818 I) T := by
  obtain ⟨G, hπ, h_step_hyp_52186⟩ := zmod_exists_lem_8 L D hL
  have val (l : List (TensorLiouvilleTellNs M)ˣ) : (l.prod : TensorLiouvilleTellNs M) = (l.map (↑)).prod :=
    map_list_prod (Units.coeHom _) l
  obtain ⟨c, hc⟩ : ∃ c, CoreArithmeticHomNs.CoreArithmeticHomNs2 G (wittSubspaceDef_558 L)
      (fun τ => (List.ofFn fun j : Fin n =>
        wittZmodDef L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (τ j)).prod.1) c := by
    convert CoreArithmeticHomNs.core_arithmetic_exists_lem_892 (List.ofFn fun j : Fin n => fun τ : Fin n → K =>
      (wittZmodDef L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (τ j)).1) fun f hf => ?_ using 3
    · funext τ
      rw [val, Pi.list_prod_apply, List.map_ofFn, List.map_ofFn]
      rfl
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hf
      exact (h_step_hyp_52186 _ j).1
  obtain ⟨c', hc'⟩ : ∃ c, CoreArithmeticHomNs.CoreArithmeticHomNs2 G (wittSubspaceDef_558 L)
      (fun τ => (List.ofFn fun j : Fin n =>
        wittZmodDef L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (τ j)).prod⁻¹.1) c := by
    convert CoreArithmeticHomNs.core_arithmetic_exists_lem_892 (List.ofFn fun j : Fin n => fun τ : Fin n → K =>
      (wittZmodDef L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (τ j))⁻¹.1).reverse fun f hf => ?_ using 3
    · funext τ
      simp only [List.prod_inv_reverse, val, Pi.list_prod_apply, List.map_reverse, List.map_ofFn]
      rfl
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 hf)
      exact (h_step_hyp_52186 _ j).2
  exact ⟨_, _, coeff_eq_of_witt_lem_36 D hπ hc fun _ => rfl, coeff_eq_of_witt_lem_36 D hπ hc' fun _ => rfl, fun φ hφ =>
    ⟨fun ξ => (hc.mem _).1 φ hφ, fun I => ⟨(hc.coeff_mem I).1 φ hφ, (hc'.coeff_mem I).1 φ hφ⟩⟩,
    fun T hT => ⟨fun ξ => ⟨(hc.mem _).2 T hT, (hc'.mem _).2 T hT⟩,
      fun I => ⟨(hc.coeff_mem I).2 T hT, (hc'.coeff_mem I).2 T hT⟩⟩⟩

end PlacedTensorLiouville.MatrixLinearNs1650
