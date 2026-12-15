module

public import Proofs.WittSubspace.MatrixLinearNs1650WittSubspaceEq
import Proofs.CoreArithmetic.CoreArithmeticHomNsHom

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
  if h : τ = 0 then 1 else ((L 0).tor p D (Units.mk0 τ h))⁻¹ * zmodZmodDef_172 L D w * (L 0).tor p D (Units.mk0 τ h)
def coeffZmodWittDef (ξ : WittVector p K) : (TensorLiouvilleTellNs M)ˣ :=
  (List.ofFn fun j : Fin n => wittZmodDef L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (ξ.coeff j ^ p ^ (n - 1 - j))).prod

theorem zmod_eq_lem_292 (w : ZMod (p ^ n)) : wittZmodDef L D w 0 = 1 := dite_eq_left rfl

theorem witt_subspace_eq_of_zmod_lem_34 {Φ : M.toCoreArithmeticNs170.Hom M'.toCoreArithmeticNs170} (h : ConvexMeasureNs826.ConvexMeasureNs748 Φ) (w : ZMod (p ^ n)) (τ : K) :
    Units.map (convexMeasureDef_478 Φ).toMonoidHom (wittZmodDef L D w τ) = wittZmodDef (fun z => (L z).map h) D w τ := by
  unfold wittZmodDef zmodZmodDef_172
  split_ifs
  · exact map_one _
  · simp only [map_mul, map_inv, ConvexMeasureCellNs8.convex_measure_eq_lem_3018 _ h]

private def wittSubspaceDef_558 : Subalgebra K (TensorLiouvilleTellNs M) where
  carrier := {x | (∀ φ, (∀ z, (L z).ConvexMeasureCellNs6 φ) → Commute φ x) ∧ ∀ T, (∀ z, (L z).ConvexMeasureShiftNs2 T) → Stab x T}
  mul_mem' hx hy := ⟨fun φ h => (hx.1 φ h).mul_right (hy.1 φ h), fun T h => (hx.2 T h).mul (hy.2 T h)⟩
  add_mem' hx hy := ⟨fun φ h => (hx.1 φ h).add_right (hy.1 φ h), fun T h => (hx.2 T h).add (hy.2 T h)⟩
  algebraMap_mem' a := ⟨fun φ _ => Algebra.commute_algebraMap_right a φ, fun T _ => by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (Stab.mvpoly_poly_eq_lem T).smul a⟩

private theorem witt_subspace_mem_of_zmod_lem (z : ZMod (p ^ n)) (f : ℝ → K) : (L z).polynomial_rings_eq_lem_74 f ∈ wittSubspaceDef_558 L :=
  ⟨fun _ h => (h z f).symm, fun _ h => ConvexMeasureCellNs8.convex_measure_iff_lem_206 (h z) f⟩

private theorem witt_subspace_mem_lem_374 {G : CoreArithmeticNs506 M} (hπ : ∀ a, G.π a ∈ wittSubspaceDef_558 L) (x : TensorLiouvilleTellNs M)
    (h : ∀ a b, G.π a * x * G.π b ∈ wittSubspaceDef_558 L) : x ∈ wittSubspaceDef_558 L := by
  refine ⟨fun φ hφ => CombinatoricsGraphNs318.core_arithmetic_eq_lem_23022 G fun a b => ?_, fun T hT => G.convex_measure_prop_lem_1374 fun a b => (h a b).2 T hT⟩
  calc G.π a * (φ * x) * G.π b = φ * (G.π a * x * G.π b) := by
        rw [← mul_assoc, ← ((hπ a).1 φ hφ).eq, mul_assoc φ, mul_assoc φ]
    _ = G.π a * (x * φ) * G.π b := by
        rw [((h a b).1 φ hφ).eq, mul_assoc _ _ φ, ← ((hπ b).1 φ hφ).eq, ← mul_assoc, mul_assoc _ x]

variable [Fact p.Prime]

private theorem zmod_exists_lem_8 (hL : ∀ z, (L z).deriv_norm_integral_le_lem_2 = (L 0).deriv_norm_integral_le_lem_2) : ∃ G : CoreArithmeticNs506 M, (∀ i, G.π i = (L 0).card_abs_prod_le_lem p D i) ∧
    ∀ (w : ZMod (p ^ n)) (j : Fin n), (∃ c, CoreArithmeticHomNs.CoreArithmeticHomNs2 G (wittSubspaceDef_558 L) (fun τ => (wittZmodDef L D w (τ j)).1) c) ∧
      ∃ c, CoreArithmeticHomNs.CoreArithmeticHomNs2 G (wittSubspaceDef_558 L) (fun τ => (wittZmodDef L D w (τ j))⁻¹.1) c := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨G, π, fn, -, lt⟩ := (L 0).convex_measure_eq_lem_7204 hp D
  refine ⟨G, π, fun w j => ?_⟩
  obtain ⟨G', -, polynomial_rings_prop_lem_1734, -, schemes_curves_lt_lem_130⟩ := (L (w * 2⁻¹)).convex_measure_eq_lem_7204 hp D
  have statement_type_bridge : ∀ i, G'.core_arithmetic_le_lem_36 i = G.core_arithmetic_le_lem_36 i := fun i => by rw [lt, schemes_curves_lt_lem_130, hL]
  have hπ : ∀ a, G.π a ∈ wittSubspaceDef_558 L := fun a => π a ▸ witt_subspace_mem_of_zmod_lem L 0 _
  have tor : ∀ t : Kˣ, ((L 0).tor p D t).1 = G.polynomial_rings_eq_lem_74 fun i => (t : K) ^ i := fun t => (fn _).symm
  have sumDef_340 : ∀ (u : (TensorLiouvilleTellNs M)ˣ) (f : K → (TensorLiouvilleTellNs M)ˣ), u.1 ∈ wittSubspaceDef_558 L → (∀ a b, b < a → G.π a * u.1 * G.π b = 0) →
      (∀ a, G.π a * u.1 * G.π a = G.π a) → f 0 = 1 →
      (∀ t (h : t ≠ 0), f t = ((L 0).tor p D (Units.mk0 t h))⁻¹ * u * (L 0).tor p D (Units.mk0 t h)) →
      ∃ c, CoreArithmeticHomNs.CoreArithmeticHomNs2 G (wittSubspaceDef_558 L) (fun τ => (f (τ j)).1) c := fun u f mem up diag f₀ f₁ => by
    refine CoreArithmeticHomNs.core_arithmetic_exists_lem_1216 (f := fun t => (f t).1) (witt_subspace_mem_lem_374 L hπ) hπ mem up diag (fun t a b => ?_) j
    rcases eq_or_ne t 0 with rfl | ht
    · rw [f₀]
      exact CoreArithmeticHomNs.core_arithmetic_eq_lem_21448 up diag a b
    · rw [f₁ t ht, ← map_inv, Units.val_mul, Units.val_mul, tor, tor, Units.val_inv_eq_inv_val]
      exact CoreArithmeticHomNs.core_arithmetic_eq_lem_18816 up ht a b
  let s : ℤ → K := fun i => ((-1 : Kˣ) : K) ^ i
  have matrixLinearDef_1370 : ∀ i, s i * s i = 1 := fun i => by simp [s, ← mul_zpow]
  have h_eq_hyp_6998 : ((L 0).tor p D (-1)).1 = G.polynomial_rings_eq_lem_74 s := by simp only [tor, s]
  have h_eq_hyp_8896 : ((L (w * 2⁻¹)).tor p D (-1)).1 = G'.polynomial_rings_eq_lem_74 s := by
    simp only [ConvexMeasureCellNs8.convex_measure_eq_lem_6262, polynomial_rings_prop_lem_1734, s]
  have val : (zmodZmodDef_172 L D w).1 = G'.polynomial_rings_eq_lem_74 s * G.polynomial_rings_eq_lem_74 s := by rw [zmodZmodDef_172, Units.val_mul, h_eq_hyp_6998, h_eq_hyp_8896]
  have val' : (zmodZmodDef_172 L D w)⁻¹.1 = G.polynomial_rings_eq_lem_74 s * G'.polynomial_rings_eq_lem_74 s := by
    rw [zmodZmodDef_172, mul_inv_rev, ← map_inv, ← map_inv, inv_neg_one, Units.val_mul, h_eq_hyp_6998, h_eq_hyp_8896]
  have mem₀ : G.polynomial_rings_eq_lem_74 s ∈ wittSubspaceDef_558 L := fn s ▸ witt_subspace_mem_of_zmod_lem L 0 _
  have mem₁ : G'.polynomial_rings_eq_lem_74 s ∈ wittSubspaceDef_558 L := polynomial_rings_prop_lem_1734 s ▸ witt_subspace_mem_of_zmod_lem L _ _
  have block : ∀ a b, G.π a * (zmodZmodDef_172 L D w).1 * G.π b = s b • (G.π a * G'.polynomial_rings_eq_lem_74 s * G.π b) := fun a b => by
    rw [val, ← mul_assoc, mul_assoc _ (G.polynomial_rings_eq_lem_74 s), G.convex_measure_eq_lem_7614, mul_smul_comm]
  have h_step_hyp_45162 : ∀ a b, G.π a * (zmodZmodDef_172 L D w)⁻¹.1 * G.π b = s a • (G.π a * G'.polynomial_rings_eq_lem_74 s * G.π b) := fun a b => by
    rw [val', ← mul_assoc, G.convex_measure_eq_lem_3544, smul_mul_assoc, smul_mul_assoc]
  constructor
  · refine sumDef_340 (zmodZmodDef_172 L D w) (wittZmodDef L D w) (val ▸ mul_mem mem₁ mem₀) (fun a b h => ?_) (fun a => ?_) (zmod_eq_lem_292 L D w)
      fun t ht => dite_eq_right ht
    · rw [block, CoreArithmeticHomNs.abs_eq_zero_lem_338 statement_type_bridge s h, _root_.smul_zero]
    · rw [block, CoreArithmeticHomNs.abs_eq_lem_1018 statement_type_bridge, smul_smul, matrixLinearDef_1370, one_smul]
  · refine sumDef_340 (zmodZmodDef_172 L D w)⁻¹ (fun t => (wittZmodDef L D w t)⁻¹) (val' ▸ mul_mem mem₀ mem₁) (fun a b h => ?_) (fun a => ?_)
      (by rw [zmod_eq_lem_292, inv_one]) fun t ht => ?_
    · rw [h_step_hyp_45162, CoreArithmeticHomNs.abs_eq_zero_lem_338 statement_type_bridge s h, _root_.smul_zero]
    · rw [h_step_hyp_45162, CoreArithmeticHomNs.abs_eq_lem_1018 statement_type_bridge, smul_smul, matrixLinearDef_1370, one_smul]
    · rw [wittZmodDef, dite_eq_right ht, mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]

omit [Fact p.Prime] in
private theorem coeff_eq_of_witt_lem_36 {N : ConvexMeasureCellNs8 M} {G : CoreArithmeticNs506 M} (π : ∀ i, G.π i = N.card_abs_prod_le_lem p D i) {A : Subalgebra K (TensorLiouvilleTellNs M)}
    {F : (Fin n → K) → TensorLiouvilleTellNs M} {c : MvPowerSeries (Fin n) (TensorLiouvilleTellNs M)} (h : CoreArithmeticHomNs.CoreArithmeticHomNs2 G A F c)
    {f : WittVector p K → TensorLiouvilleTellNs M} (hf : ∀ ξ, f ξ = F fun j => ξ.coeff j ^ p ^ (n - 1 - j)) :
    MatrixLinearNs130 N D f fun I => MvPowerSeries.coeff I c where
  zero := h.zero
  deg I a := by simpa only [π] using h.deg I a
  up ξ a b hab := by simpa only [π, hf] using h.up _ a b hab
  poly ξ a k := by
    simpa only [π, hf, CoreArithmeticHomNs.hom, Finset.sum_mul, smul_mul_assoc, wittCoeffProdDef] using h.poly _ a k

theorem witt_subspace_eq_lem_3034 : coeffZmodWittDef L D 0 = 1 := by
  refine List.prod_eq_one fun u hu => ?_
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hu
  rw [WittVector.zero_coeff, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), zmod_eq_lem_292]
set_option linter.unusedSectionVars false in
theorem witt_eq_of_coeff_lem_22 {ξ val_fld_48 : WittVector p K} (h : ∀ j < n, ξ.coeff j = val_fld_48.coeff j) : coeffZmodWittDef L D ξ = coeffZmodWittDef L D val_fld_48 :=
  congrArg (fun f => (List.ofFn f).prod) (funext fun j => by rw [h j j.2])
set_option linter.unusedSectionVars false in
theorem witt_subspace_eq_of_witt_lem_50 {Φ : M.toCoreArithmeticNs170.Hom M'.toCoreArithmeticNs170} (h : ConvexMeasureNs826.ConvexMeasureNs748 Φ) (ξ : WittVector p K) :
    Units.map (convexMeasureDef_478 Φ).toMonoidHom (coeffZmodWittDef L D ξ) = coeffZmodWittDef (fun z => (L z).map h) D ξ := by
  rw [coeffZmodWittDef, coeffZmodWittDef, map_list_prod, List.map_ofFn]
  exact congrArg (fun f => (List.ofFn f).prod) (funext fun j => witt_subspace_eq_of_zmod_lem_34 L D h _ _)
theorem artin_galois_exists_of_card_lem (hL : ∀ z, (L z).deriv_norm_integral_le_lem_2 = (L 0).deriv_norm_integral_le_lem_2) : ∃ co artin_galois_eq_zero_lem_818 : (Fin n →₀ ℕ) → TensorLiouvilleTellNs M,
    MatrixLinearNs130 (L 0) D (fun ξ => (coeffZmodWittDef L D ξ).1) co ∧ MatrixLinearNs130 (L 0) D (fun ξ => (coeffZmodWittDef L D ξ)⁻¹.1) artin_galois_eq_zero_lem_818 ∧
    (∀ φ, (∀ z, (L z).ConvexMeasureCellNs6 φ) → (∀ ξ, Commute φ (coeffZmodWittDef L D ξ).1) ∧ ∀ I, Commute φ (co I) ∧ Commute φ (artin_galois_eq_zero_lem_818 I)) ∧
    ∀ T, (∀ z, (L z).ConvexMeasureShiftNs2 T) →
      (∀ ξ, Stab (coeffZmodWittDef L D ξ).1 T ∧ Stab (coeffZmodWittDef L D ξ)⁻¹.1 T) ∧ ∀ I, Stab (co I) T ∧ Stab (artin_galois_eq_zero_lem_818 I) T := by
  obtain ⟨G, π, sumDef_340⟩ := zmod_exists_lem_8 L D hL
  let l := List.ofFn fun (j : Fin n) (τ : Fin n → K) => (wittZmodDef L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (τ j)).1
  let l' := List.ofFn fun (j : Fin n) (τ : Fin n → K) => (wittZmodDef L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (τ j))⁻¹.1
  obtain ⟨c, hc⟩ := CoreArithmeticHomNs.core_arithmetic_exists_lem_892 (G := G) (A := wittSubspaceDef_558 L) l fun f hf => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hf
    exact (sumDef_340 _ j).1
  obtain ⟨c', hc'⟩ := CoreArithmeticHomNs.core_arithmetic_exists_lem_892 (G := G) (A := wittSubspaceDef_558 L) l'.reverse fun f hf => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 hf)
    exact (sumDef_340 _ j).2
  have val : ∀ ξ, (coeffZmodWittDef L D ξ).1 = l.prod fun j => ξ.coeff j ^ p ^ (n - 1 - j) := fun ξ => by
    rw [coeffZmodWittDef, ← Units.coeHom_apply, map_list_prod, Pi.list_prod_apply, List.map_ofFn, List.map_ofFn]
    rfl
  have val' : ∀ ξ, (coeffZmodWittDef L D ξ)⁻¹.1 = l'.reverse.prod fun j => ξ.coeff j ^ p ^ (n - 1 - j) := fun ξ => by
    rw [coeffZmodWittDef, List.prod_inv_reverse, ← Units.coeHom_apply, map_list_prod, Pi.list_prod_apply, List.map_reverse,
      List.map_reverse, List.map_ofFn, List.map_ofFn, List.map_ofFn]
    rfl
  refine ⟨_, _, coeff_eq_of_witt_lem_36 D π hc val, coeff_eq_of_witt_lem_36 D π hc' val', fun φ hφ => ⟨fun ξ => ?_, fun I => ?_⟩,
    fun T hT => ⟨fun ξ => ?_, fun I => ?_⟩⟩
  · exact val ξ ▸ (hc.mem _).1 φ hφ
  · exact ⟨(hc.coeff_mem I).1 φ hφ, (hc'.coeff_mem I).1 φ hφ⟩
  · exact ⟨val ξ ▸ (hc.mem _).2 T hT, val' ξ ▸ (hc'.mem _).2 T hT⟩
  · exact ⟨(hc.coeff_mem I).2 T hT, (hc'.coeff_mem I).2 T hT⟩

end PlacedTensorLiouville.MatrixLinearNs1650
