import Proofs.MatrixLinear.CoreArithmeticNs48OneArtinGaloisLt

noncomputable section

namespace Arithmetic2.Parshin.CoreArithmeticNs48

namespace MatrixLinearOneNs4

open Module CoreArithmeticNs3662 IntermediateField Filter
open scoped Classical

section One

variable {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] (L : LinearRecurrenceNs64)
include L

theorem artin_galois_eq_zero_lem_10 (P : Place k F) : P.nat_deg_exists_lem 1 = 0 := by
  simpa using L.val_fld_270 k F P 1 one_ne_zero

theorem artin_galois_eq_lem_18 (P : Place k F) {a : F} (ha : a ≠ 0) (c : ℕ) : P.nat_deg_exists_lem (a ^ c) = c * P.nat_deg_exists_lem a := by
  induction c with
  | zero => simp [artin_galois_eq_zero_lem_10 L P]
  | succ c ih =>
    rw [pow_succ, L.val_eq_lem_308 k F P _ _ (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem artin_galois_eq_lem_9850 (P : Place k F) {a : F} (ha : a ≠ 0) : P.nat_deg_exists_lem a⁻¹ = -P.nat_deg_exists_lem a := by
  have h := L.val_eq_lem_308 k F P a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, artin_galois_eq_zero_lem_10 L P] at h
  omega

theorem matrix_linear_eq_lem_13212 (P : Place k F) {f y : F} (hf : f ≠ 0) (hy : y ≠ 0) (c : ℕ) :
    P.nat_deg_exists_lem (f / y ^ c) = P.nat_deg_exists_lem f - c * P.nat_deg_exists_lem y := by
  rw [div_eq_mul_inv, L.val_eq_lem_308 k F P _ _ hf (inv_ne_zero (pow_ne_zero _ hy)),
    artin_galois_eq_lem_9850 L P (pow_ne_zero _ hy), artin_galois_eq_lem_18 L P hy]
  ring

theorem supp_eq_lem {y : F} (hy : y ≠ 0) (P : Place k F) : core_arithmetic_eq_lem_300 k y P = P.nat_deg_exists_lem y := by
  have h : (Function.support fun P : Place k F => P.nat_deg_exists_lem y).Finite := L.val_fld_6160 k F y hy
  unfold core_arithmetic_eq_lem_300 SchemesCurvesNs8.wittCoeffWittDef
  simp only [h, ↓reduceDIte]
  rfl

omit L

def matrixLinearDef_1382 (k : Type) {F : Type} [Field k] [Field F] [Algebra k F] (y : F) (c : ℕ) : SchemesCurvesNs8 k F :=
  (c : ℤ) • (core_arithmetic_eq_lem_300 k y).mapRange (fun n => max 0 (-n)) (by simp)

omit [MatrixLinearNs232 k F] in
theorem matrix_linear_eq_lem_7246 (y : F) (c : ℕ) (P : Place k F) :
    matrixLinearDef_1382 k y c P = c * max 0 (-(core_arithmetic_eq_lem_300 k y P)) := by
  simp [matrixLinearDef_1382]

omit [MatrixLinearNs232 k F] in
theorem matrix_linear_iff_lem_516 (y : F) (c : ℕ) : (matrixLinearDef_1382 k y c).deg_ne_lem = c * (core_arithmetic_eq_lem_300 k y).artinGaloisDef_748 := by
  unfold matrixLinearDef_1382 SchemesCurvesNs8.deg_ne_lem SchemesCurvesNs8.artinGaloisDef_748
  rw [Finsupp.sum_smul_index (by simp), Finsupp.sum_mapRange_index (by simp), Finsupp.mul_sum]

include L

theorem matrix_linear_mem_lem_758 {y : F} (hy : y ≠ 0) (c : ℕ) (f : F) : f ∈ matrixDef_200 k (matrixLinearDef_1382 k y c) ↔
    ∀ P : Place k F, (y ∈ P.R → f ∈ P.R) ∧ (y ∉ P.R → f / y ^ c ∈ P.R) := by
  rw [L.val_fld_2362 k F]
  refine forall_congr' fun P => ?_
  rw [matrix_linear_eq_lem_7246, supp_eq_lem L hy, L.val_fld_892 k F P y, L.val_fld_892 k F P f, L.val_fld_892 k F P (f / y ^ c)]
  simp only [Place.suppSumProdDef, hy, false_or]
  by_cases hf : f = 0
  · simp [hf]
  have hq : f / y ^ c ≠ 0 := div_ne_zero hf (pow_ne_zero _ hy)
  simp only [hf, hq, false_or, matrix_linear_eq_lem_13212 L P hf hy]
  rcases le_or_gt 0 (P.nat_deg_exists_lem y) with h | h
  · rw [max_eq_left (by omega)]
    simp [h]
  · rw [max_eq_right (by omega)]
    have h' : ¬ 0 ≤ P.nat_deg_exists_lem y := by omega
    simp only [h', false_imp_iff, true_and, not_false_eq_true, forall_const]
    constructor <;> intro h2 <;> linarith

theorem finrank_le_lem_246 {y : F} (hy : ∀ c : k, y ≠ algebraMap k F c) (c : ℕ) :
    (finrank k (matrixDef_200 k (matrixLinearDef_1382 k y c)) : ℤ) ≤ c * finrank k⟮y⟯ F + 1 := by
  obtain ⟨_, hp⟩ := L.artinGaloisDef_748 k F y hy
  have h := L.val_fld_3262 k F (matrixLinearDef_1382 k y c) (by rw [matrix_linear_iff_lem_516, hp]; positivity)
  rwa [matrix_linear_iff_lem_516, hp] at h

theorem finrank_le_lem_202 {y : F} (hy : ∀ c : k, y ≠ algebraMap k F c) (c : ℕ) :
    (c * finrank k⟮y⟯ F : ℤ) + 1 - genus k F ≤ finrank k (matrixDef_200 k (matrixLinearDef_1382 k y c)) := by
  obtain ⟨_, hp⟩ := L.artinGaloisDef_748 k F y hy
  obtain ⟨D, hD⟩ := L.val_fld_2444 k F y hy
  have h := L.val_fld_1850 k F ⟨y, D, hD⟩ (matrixLinearDef_1382 k y c)
  rw [matrix_linear_iff_lem_516, hp] at h
  have h0 : (0 : ℤ) ≤ finrank k (matrixDef_200 k ((⟨y, D, hD⟩ : Frame k F).K - matrixLinearDef_1382 k y c)) := by positivity
  linarith

omit L

theorem matrix_linear_ne_of_submodule_lem {y : F} {s : ℕ} (e : Fin s → F) (h : Submodule.span k⟮y⟯ (Set.range e) = ⊤) :
    ∀ c : k, y ≠ algebraMap k F c := by
  rintro c rfl
  have : Module.Finite k⟮algebraMap k F c⟯ F :=
    ⟨h ▸ Submodule.fg_span (Set.finite_range e)⟩
  have : FiniteDimensional k k⟮algebraMap k F c⟯ := adjoin.finiteDimensional isIntegral_algebraMap
  have : Module.Finite k F := Module.Finite.trans k⟮algebraMap k F c⟯ F
  obtain ⟨z, hz, _⟩ := MatrixLinearNs232.prime_spectrum_abs_mem_lem (k := k) (F := F)
  exact hz (Algebra.IsAlgebraic.isAlgebraic z)

omit [MatrixLinearNs232 k F] in
theorem matrix_linear_prop_of_finrank_submodule_lem {y : F} {s : ℕ} (e : Fin s → F) (h : Submodule.span k⟮y⟯ (Set.range e) = ⊤) :
    finrank k⟮y⟯ F ≤ s := by
  have h1 := finrank_range_le_card (R := k⟮y⟯) e
  rw [Set.finrank, h, finrank_top, Fintype.card_fin] at h1
  exact h1

end One

section IsClosedSchemeExistsPred

variable {I : Type} (U : Ultrafilter I) {k₀ F₀ k : Type} {F : I → Type} [Field k₀] [Field F₀] [Algebra k₀ F₀]
  [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] {φ : I → k₀ → k} {Φ : ∀ i, F₀ → F i}

theorem matrix_linear_mem_lem_294 [∀ i, Nonempty (Place k (F i))] (hL : MatrixLinearNs2860 U φ Φ)
    (hQ : ∀ Q : ∀ i, Place k (F i), WittSubspaceNs64 U Φ Q ∨ ∃ P : Place k₀ F₀, IsTendstoCoeffEventuallyPred U Φ Q P) {x f : F₀} {c : ℕ}
    (hf : ∀ P : Place k₀ F₀, (x ∈ P.R → f ∈ P.R) ∧ (x ∉ P.R → f / x ^ c ∈ P.R)) :
    ∀ᶠ i in U, ∀ Q : Place k (F i),
      (Φ i x ∈ Q.R → Φ i f ∈ Q.R) ∧ (Φ i x ∉ Q.R → Φ i f / Φ i x ^ c ∈ Q.R) := by
  refine tensor_liouville_eventually_lem_4 U (fun i (Q : Place k (F i)) =>
    (Φ i x ∈ Q.R → Φ i f ∈ Q.R) ∧ (Φ i x ∉ Q.R → Φ i f / Φ i x ^ c ∈ Q.R)) fun Q => ?_
  have hd : ∀ᶠ i in U, Φ i (f / x ^ c) = Φ i f / Φ i x ^ c := by
    filter_upwards [hL.hom.core_arithmetic_eq_lem_300 f (x ^ c), hL.hom.pow x c] with i h1 h2
    rw [h1, h2]
  rcases hQ Q with hF | ⟨P, hP⟩
  · filter_upwards [hF f, hF (f / x ^ c), hd] with i h1 h2 h3
    exact ⟨fun _ => h1, fun _ => h3 ▸ h2⟩
  · by_cases hx : x ∈ P.R
    · filter_upwards [(hP f).mp ((hf P).1 hx), (hP x).mp hx] with i h1 h2
      exact ⟨fun _ => h1, fun h => absurd h2 h⟩
    · have hx' : ∀ᶠ i in U, Φ i x ∉ (Q i).R :=
        Ultrafilter.eventually_not.mpr fun h => hx ((hP x).mpr h)
      filter_upwards [(hP _).mp ((hf P).2 hx), hd, hx'] with i h1 h2 h3
      exact ⟨fun h => absurd h h3, fun _ => h2 ▸ h1⟩

end IsClosedSchemeExistsPred

end MatrixLinearOneNs4

open Module CoreArithmeticNs3662 IntermediateField Filter MatrixLinearOneNs4

theorem matrix_linear_eq_lem_98 : IsMatrixLinearEqPred700 := by
  intro L _ hI hC hS I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ hL x hx
  have : ∀ i, Nonempty (Place k (F i)) := fun i =>
    have := L.val_fld_5518 k (F i); Infinite.nonempty _
  obtain ⟨hfin, _⟩ := L.artinGaloisDef_748 k₀ F₀ x hx
  have mvpoly_poly_ideal_exists_lem_42 := hS I U k₀ F₀ k F φ Φ hL x _ (fun j => Module.finBasis k₀⟮x⟯ F₀ j)
    (by simp [Basis.span_eq])
  have hx0 : x ≠ 0 := fun h => hx 0 (by simp [h])
  have := L.val_fld_3990 k₀ F₀ (matrixLinearDef_1382 k₀ x (genus k₀ F₀ + 1))
  let b := Module.finBasis k₀ (matrixDef_200 k₀ (matrixLinearDef_1382 k₀ x (genus k₀ F₀ + 1)))
  let f : Fin (finrank k₀ (matrixDef_200 k₀ (matrixLinearDef_1382 k₀ x (genus k₀ F₀ + 1)))) → F₀ := fun j => b j
  have hfi : LinearIndependent k₀ f := b.linearIndependent.map' _ (Submodule.ker_subtype _)
  have h_diff_on_diff_eventually_hyp := fun j => (matrix_linear_mem_lem_758 L hx0 _ (f j)).mp (b j).2
  have matrix_linear_eq_of_mvpoly_poly_lem_12 := eventually_all.mpr fun j => matrix_linear_mem_lem_294 U hL
    (fun Q => (hC I U k₀ F₀ k F φ Φ hL Q).1) (h_diff_on_diff_eventually_hyp j)
  have hind := hI I U k₀ F₀ k F φ Φ hL _ f hfi
  have hlo := finrank_le_lem_202 L hx (genus k₀ F₀ + 1)
  filter_upwards [mvpoly_poly_ideal_exists_lem_42, matrix_linear_eq_of_mvpoly_poly_lem_12, hind] with i h1 h2 h3
  have hy := matrix_linear_ne_of_submodule_lem _ h1
  refine ⟨hy, ?_⟩
  have hle := matrix_linear_prop_of_finrank_submodule_lem _ h1
  have hy0 : Φ i x ≠ 0 := fun h => hy 0 (by simp [h])
  have hyi := finrank_le_lem_246 L hy (genus k₀ F₀ + 1)
  have := L.val_fld_3990 k (F i) (matrixLinearDef_1382 k (Φ i x) (genus k₀ F₀ + 1))
  have hmem : ∀ j, Φ i (f j) ∈ matrixDef_200 k (matrixLinearDef_1382 k (Φ i x) (genus k₀ F₀ + 1)) := fun j =>
    (matrix_linear_mem_lem_758 L hy0 _ _).mpr (h2 j)
  have hm := LinearIndependent.fintype_card_le_finrank
    (b := fun j => (⟨Φ i (f j), hmem j⟩ : matrixDef_200 k (matrixLinearDef_1382 k (Φ i x) (genus k₀ F₀ + 1))))
    (LinearIndependent.of_comp (Submodule.subtype _) h3)
  rw [Fintype.card_fin] at hm
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  have hlt' : (finrank k⟮Φ i x⟯ (F i) : ℤ) + 1 ≤ finrank k₀⟮x⟯ F₀ := by exact_mod_cast hlt
  have hm' : (finrank k₀ (matrixDef_200 k₀ (matrixLinearDef_1382 k₀ x (genus k₀ F₀ + 1))) : ℤ) ≤
      finrank k (matrixDef_200 k (matrixLinearDef_1382 k (Φ i x) (genus k₀ F₀ + 1))) := by exact_mod_cast hm
  push_cast at hlo hyi
  have hg : (0 : ℤ) ≤ genus k₀ F₀ := by positivity
  nlinarith

end Arithmetic2.Parshin.CoreArithmeticNs48
