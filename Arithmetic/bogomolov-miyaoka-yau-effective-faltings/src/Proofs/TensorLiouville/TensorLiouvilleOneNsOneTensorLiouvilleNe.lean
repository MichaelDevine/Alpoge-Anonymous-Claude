import Proofs.MatrixLinear.CoreArithmeticNs48OneArtinGaloisLt
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

noncomputable section

namespace Arithmetic2.Parshin.CoreArithmeticNs48.TensorLiouvilleOneNs

open CoreArithmeticNs3662 Filter
open scoped Classical

section One

variable {k K : Type} [Field k] [Field K] [Algebra k K] [MatrixLinearNs232 k K]

omit [MatrixLinearNs232 k K] in
theorem tensor_liouville_ne_zero_lem_20 (X : Frame k K) (c : k) : X.x - algebraMap k K c ≠ 0 := by
  intro h
  have h1 := congrArg X.D h
  rw [map_sub, X.hD, Derivation.map_algebraMap, map_zero, sub_zero] at h1
  exact one_ne_zero h1

def abs_le_lem_6 (X : Frame k K) (c : k) : Set (Place k K) := {y | y.suppSumProdDef 1 (X.x - algebraMap k K c)}

theorem abs_eq_lem_744 (hL : LinearRecurrenceNs64) (X : Frame k K) (c : k) : (abs_le_lem_6 X c).Finite :=
  (hL.val_fld_6160 k K _ (tensor_liouville_ne_zero_lem_20 X c)).subset fun P hP => by
    have h1 := (P.matrix_linear_iff_lem_570 (tensor_liouville_ne_zero_lem_20 X c)).mp hP
    show P.nat_deg_exists_lem (X.x - algebraMap k K c) ≠ 0
    omega

omit [MatrixLinearNs232 k K] in
theorem sum_iff_lem_100 (X : Frame k K) (c : k) (ψ : Place k K → k) : artin_galois_lt_of_sum_lem X c ψ = ∑ᶠ y ∈ abs_le_lem_6 X c, ψ y := rfl

theorem tensor_liouville_iff_lem_70 (hL : LinearRecurrenceNs64) (X : Frame k K) (c : k) (P : Place k K) :
    P ∈ abs_le_lem_6 X c ↔ P.suppSumProdDef 0 X.x ∧ P.val X.x = c := by
  constructor
  · intro h
    refine ⟨?_, P.matrix_linear_eq_lem_226 hL.val_eq_lem_308 hL.artinGaloisDef_482 hL.val_fld_270 hL.val_fld_4816 h⟩
    have h1 := hL.artinGaloisDef_482 k K P 0 _ _ (P.sum_mem_lem_1812 (by norm_num) h) (P.artin_galois_eq_lem_1500 hL.val_fld_270 c)
    rwa [sub_add_cancel] at h1
  · rintro ⟨h0, core_arithmetic_eq_lem_15176⟩
    have h1 := P.matrix_linear_prop_lem_254 hL.val_fld_4816 h0
    rwa [core_arithmetic_eq_lem_15176] at h1

variable {s : ℕ}

def core_arithmetic_nonempty_lem (b : Fin s → k) {L : ℕ} (p : Fin s × Fin s × Fin (L + 1)) : k :=
  b p.1 + ((p.2.2 : ℕ) : k) * (b p.2.1 - b p.1)

def abelianHeightsDef_4 (X : Frame k K) (b : Fin s → k) {L : ℕ} (p : Fin s × Fin s × Fin (L + 1)) : Set (Place k K) :=
  if core_arithmetic_nonempty_lem b p ∈ Set.range b then ∅ else abs_le_lem_6 X (core_arithmetic_nonempty_lem b p)

theorem tensor_liouville_prop_lem_212 (hL : LinearRecurrenceNs64) (X : Frame k K) (b : Fin s → k) (L : ℕ) :
    measurableDef_6 X b L = ⋃ p : Fin s × Fin s × Fin (L + 1), abelianHeightsDef_4 X b p := by
  ext P
  simp only [measurableDef_6, Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨h0, hnr, a, j, l, hl, core_arithmetic_eq_lem_15176⟩
    have hp : core_arithmetic_nonempty_lem b ((a, j, ⟨l, by omega⟩) : Fin s × Fin s × Fin (L + 1)) = P.val X.x := by
      simp [core_arithmetic_nonempty_lem, core_arithmetic_eq_lem_15176]
    refine ⟨(a, j, ⟨l, by omega⟩), ?_⟩
    simp only [abelianHeightsDef_4, hp ▸ hnr, ↓reduceIte]
    exact (tensor_liouville_iff_lem_70 hL X _ P).mpr ⟨h0, hp.symm⟩
  · rintro ⟨p, hp⟩
    rw [abelianHeightsDef_4] at hp
    split_ifs at hp with h
    · exact absurd hp (Set.notMem_empty _)
    · obtain ⟨h0, core_arithmetic_eq_lem_15176⟩ := (tensor_liouville_iff_lem_70 hL X _ P).mp hp
      exact ⟨h0, core_arithmetic_eq_lem_15176 ▸ h, p.1, p.2.1, p.2.2, by have := p.2.2.isLt; omega, by rw [core_arithmetic_eq_lem_15176]; rfl⟩

theorem tensor_liouville_eq_lem_676 (hL : LinearRecurrenceNs64) (X : Frame k K) (b : Fin s → k) (L : ℕ) : (measurableDef_6 X b L).Finite := by
  rw [tensor_liouville_prop_lem_212 hL]
  refine Set.finite_iUnion fun p => ?_
  rw [abelianHeightsDef_4]
  split_ifs
  · exact Set.finite_empty
  · exact abs_eq_lem_744 hL X _

end One

section IsClosedSchemeExistsPred

variable {I : Type} {U : Ultrafilter I} {k₀ F₀ k : Type} {F : I → Type} [Field k₀] [Field F₀]
  [Algebra k₀ F₀] [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] [MatrixLinearNs232 k₀ F₀]
  [∀ i, MatrixLinearNs232 k (F i)] {φ : I → k₀ → k} {Φ : ∀ i, F₀ → F i} {X₀ : Frame k₀ F₀}
  {X : ∀ i, Frame k (F i)} {sp : ∀ i, Place k₀ F₀ → Place k (F i)}

theorem tensor_liouville_eventually_lem_80 (hL : LinearRecurrenceNs64) (h_step_hyp_59918 : MatrixLinearNs2860 U φ Φ) (hx : ∀ᶠ i in U, (X i).x = Φ i X₀.x)
    (mvpoly_poly_submodule_exists_lem_6 : PolynomialRingsNs660 U φ Φ sp) (c : k₀) : ∀ᶠ i in U, abs_le_lem_6 (X i) (φ i c) = sp i '' abs_le_lem_6 X₀ c := by
  set f := X₀.x - algebraMap k₀ F₀ c with h_step_hyp_24744
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := tensor_liouville_ne_zero_lem_20 X₀ c
  have IsConvexMeasureExistsPred82 := hL.val_fld_6160 k₀ F₀ f core_arithmetic_eq_zero_lem_46
  have hf : ∀ᶠ i in U, Φ i f = (X i).x - algebraMap k (F i) (φ i c) := by
    filter_upwards [h_step_hyp_59918.hom.core_arithmetic_prop_lem_12 X₀.x (algebraMap k₀ F₀ c), hx, h_step_hyp_59918.comm c] with i h1 h2 h3
    rw [h1, h2, h3]
  have h1 : ∀ᶠ i in U, ∀ P ∈ {P : Place k₀ F₀ | P.nat_deg_exists_lem f ≠ 0}, ((sp i P).suppSumProdDef 1 (Φ i f) ↔ P.suppSumProdDef 1 f) :=
    (eventually_all_finite IsConvexMeasureExistsPred82).mpr fun P _ => mvpoly_poly_submodule_exists_lem_6.ge P 1 f
  filter_upwards [hf, h1, mvpoly_poly_submodule_exists_lem_6.combinatorics_graph_eq_lem_462 f, h_step_hyp_59918.hom.matrix_linear_ne_zero_lem_18 core_arithmetic_eq_zero_lem_46] with i hfi h_integrable_hyp_120 h_eq_hyp_158 coeff_ne_zero_of_val_lem
  ext Q
  simp only [abs_le_lem_6, Set.mem_ofPred_eq, Set.mem_image]
  rw [← hfi, ← h_step_hyp_24744]
  constructor
  · intro hQ
    have h_step_hyp_9322 := (Q.matrix_linear_iff_lem_570 coeff_ne_zero_of_val_lem).mp hQ
    obtain ⟨P, hP, rfl⟩ := h_eq_hyp_158 Q (by omega)
    exact ⟨P, (h_integrable_hyp_120 P hP).mp hQ, rfl⟩
  · rintro ⟨P, hP, rfl⟩
    have hP1 := (P.matrix_linear_iff_lem_570 core_arithmetic_eq_zero_lem_46).mp hP
    exact (h_integrable_hyp_120 P (show P.nat_deg_exists_lem f ≠ 0 by omega)).mpr hP

omit [MatrixLinearNs232 k₀ F₀] [∀ i, MatrixLinearNs232 k (F i)] in
theorem tensor_liouville_eventually_lem_88 (mvpoly_poly_submodule_exists_lem_6 : PolynomialRingsNs660 U φ Φ sp) {S : Set (Place k₀ F₀)} (hS : S.Finite) :
    ∀ᶠ i in U, Set.InjOn (sp i) S := by
  have h : ∀ᶠ i in U, ∀ P ∈ S, ∀ P' ∈ S, P ≠ P' → sp i P ≠ sp i P' :=
    (eventually_all_finite hS).mpr fun P _ => (eventually_all_finite hS).mpr fun P' _ => by
      by_cases h : P = P'
      · exact .of_forall fun _ h' => absurd h h'
      · exact (mvpoly_poly_submodule_exists_lem_6.inj P P' h).mono fun _ hi _ => hi
  filter_upwards [h] with i hi P hP P' hP' he
  by_contra coeff_ne_zero_of_val_lem
  exact hi P hP P' hP' coeff_ne_zero_of_val_lem he

theorem tensor_liouville_eventually_lem_20 (hL : LinearRecurrenceNs64) (h_step_hyp_59918 : MatrixLinearNs2860 U φ Φ) (hx : ∀ᶠ i in U, (X i).x = Φ i X₀.x)
    (mvpoly_poly_submodule_exists_lem_6 : PolynomialRingsNs660 U φ Φ sp) (c : k₀) (h_eq_hyp_6376 : Place k₀ F₀ → k₀) (ψ : ∀ i, Place k (F i) → k)
    (hψ : ∀ P, ∀ᶠ i in U, ψ i (sp i P) = φ i (h_eq_hyp_6376 P)) :
    ∀ᶠ i in U, artin_galois_lt_of_sum_lem (X i) (φ i c) (ψ i) = φ i (artin_galois_lt_of_sum_lem X₀ c h_eq_hyp_6376) := by
  have hS := abs_eq_lem_744 hL X₀ c
  filter_upwards [tensor_liouville_eventually_lem_80 hL h_step_hyp_59918 hx mvpoly_poly_submodule_exists_lem_6 c, tensor_liouville_eventually_lem_88 mvpoly_poly_submodule_exists_lem_6 hS,
    (eventually_all_finite hS).mpr fun P _ => hψ P, h_step_hyp_59918.const.core_arithmetic_prop_lem_8 hS.toFinset h_eq_hyp_6376] with i h1 h2 h3 h4
  rw [sum_iff_lem_100, sum_iff_lem_100, h1, finsum_mem_image h2, finsum_mem_eq_finite_toFinset_sum _ hS,
    finsum_mem_eq_finite_toFinset_sum _ hS, h4]
  exact Finset.sum_congr rfl fun P hP => h3 P (hS.mem_toFinset.mp hP)

theorem tensor_liouville_eventually_lem_26 (hL : LinearRecurrenceNs64) (h_step_hyp_59918 : MatrixLinearNs2860 U φ Φ) (hx : ∀ᶠ i in U, (X i).x = Φ i X₀.x)
    (mvpoly_poly_submodule_exists_lem_6 : PolynomialRingsNs660 U φ Φ sp) (z : Fin 2 → F₀) (J : ℕ × ℕ × ℕ) (f : F₀) :
    ∀ᶠ i in U, core_arithmetic_iff_lem_726 (X i) (fun j => Φ i (z j)) J (Φ i f) = φ i (core_arithmetic_iff_lem_726 X₀ z J f) := by
  have hψ : ∀ P, ∀ᶠ i in U, (sp i P).val (Φ i f) * (sp i P).val (Φ i (z 0)) ^ J.2.1 *
      (sp i P).val (Φ i (z 1)) ^ J.2.2 = φ i (P.val f * P.val (z 0) ^ J.2.1 * P.val (z 1) ^ J.2.2) := by
    intro P
    filter_upwards [mvpoly_poly_submodule_exists_lem_6.val P f, mvpoly_poly_submodule_exists_lem_6.val P (z 0), mvpoly_poly_submodule_exists_lem_6.val P (z 1),
      h_step_hyp_59918.const.mul (P.val f * P.val (z 0) ^ J.2.1) (P.val (z 1) ^ J.2.2),
      h_step_hyp_59918.const.mul (P.val f) (P.val (z 0) ^ J.2.1), h_step_hyp_59918.const.pow (P.val (z 0)) J.2.1,
      h_step_hyp_59918.const.pow (P.val (z 1)) J.2.2] with i h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628 h7
    rw [h4, h5, core_arithmetic_eq_lem_23628, h7, h1, h2, h3]
  filter_upwards [tensor_liouville_eventually_lem_20 hL h_step_hyp_59918 hx mvpoly_poly_submodule_exists_lem_6 (J.1 : k₀)
    (fun P => P.val f * P.val (z 0) ^ J.2.1 * P.val (z 1) ^ J.2.2)
    (fun i Q => Q.val (Φ i f) * Q.val (Φ i (z 0)) ^ J.2.1 * Q.val (Φ i (z 1)) ^ J.2.2) hψ, h_step_hyp_59918.const.natCast J.1] with i h1 h2
  simp only [core_arithmetic_iff_lem_726]
  rw [← h2]
  exact h1

theorem tensor_liouville_eventually_lem_82 (hL : LinearRecurrenceNs64) (h_step_hyp_59918 : MatrixLinearNs2860 U φ Φ) (hx : ∀ᶠ i in U, (X i).x = Φ i X₀.x)
    (mvpoly_poly_submodule_exists_lem_6 : PolynomialRingsNs660 U φ Φ sp) {s : ℕ} (b : Fin s → k₀) {L : ℕ} (p : Fin s × Fin s × Fin (L + 1)) :
    ∀ᶠ i in U, abelianHeightsDef_4 (X i) (fun j => φ i (b j)) p = sp i '' abelianHeightsDef_4 X₀ b p := by
  have ht : ∀ᶠ i in U, core_arithmetic_nonempty_lem (fun j => φ i (b j)) p = φ i (core_arithmetic_nonempty_lem b p) := by
    filter_upwards [h_step_hyp_59918.const.add (b p.1) (((p.2.2 : ℕ) : k₀) * (b p.2.1 - b p.1)),
      h_step_hyp_59918.const.mul ((p.2.2 : ℕ) : k₀) (b p.2.1 - b p.1), h_step_hyp_59918.const.core_arithmetic_prop_lem_12 (b p.2.1) (b p.1),
      h_step_hyp_59918.const.natCast (p.2.2 : ℕ)] with i h1 h2 h3 h4
    rw [core_arithmetic_nonempty_lem, core_arithmetic_nonempty_lem, h1, h2, h3, h4]
  by_cases hr : core_arithmetic_nonempty_lem b p ∈ Set.range b
  · obtain ⟨m, hm⟩ := hr
    filter_upwards [ht] with i hi
    have h1 : core_arithmetic_nonempty_lem (fun j => φ i (b j)) p ∈ Set.range fun j => φ i (b j) := ⟨m, by rw [hi]; show φ i (b m) = _; rw [hm]⟩
    have h2 : core_arithmetic_nonempty_lem b p ∈ Set.range b := ⟨m, hm⟩
    simp only [abelianHeightsDef_4, h1, h2, ↓reduceIte, Set.image_empty]
  · have coeff_ne_zero_of_val_lem : ∀ᶠ i in U, ∀ m, φ i (b m) ≠ φ i (core_arithmetic_nonempty_lem b p) :=
      eventually_all.mpr fun m => h_step_hyp_59918.const.matrix_linear_ne_zero_of_matrix_lem_2 fun h => hr ⟨m, h⟩
    filter_upwards [ht, coeff_ne_zero_of_val_lem, tensor_liouville_eventually_lem_80 hL h_step_hyp_59918 hx mvpoly_poly_submodule_exists_lem_6 (core_arithmetic_nonempty_lem b p)] with i h1 h2 h3
    have h4 : core_arithmetic_nonempty_lem (fun j => φ i (b j)) p ∉ Set.range fun j => φ i (b j) := by
      rintro ⟨m, hm⟩
      exact h2 m (hm.trans h1)
    simp only [abelianHeightsDef_4, h4, hr, ↓reduceIte]
    rw [h1, h3]

theorem tensor_liouville_eventually_lem_94 (hL : LinearRecurrenceNs64) (h_step_hyp_59918 : MatrixLinearNs2860 U φ Φ) (hx : ∀ᶠ i in U, (X i).x = Φ i X₀.x)
    (mvpoly_poly_submodule_exists_lem_6 : PolynomialRingsNs660 U φ Φ sp) {s : ℕ} (b : Fin s → k₀) (L : ℕ) :
    ∀ᶠ i in U, measurableDef_6 (X i) (fun j => φ i (b j)) L = sp i '' measurableDef_6 X₀ b L := by
  filter_upwards [eventually_all.mpr fun p => tensor_liouville_eventually_lem_82 hL h_step_hyp_59918 hx mvpoly_poly_submodule_exists_lem_6 b (L := L) p] with i hi
  rw [tensor_liouville_prop_lem_212 hL, tensor_liouville_prop_lem_212 hL, Set.image_iUnion]
  exact Set.iUnion_congr hi

end IsClosedSchemeExistsPred

end Arithmetic2.Parshin.CoreArithmeticNs48.TensorLiouvilleOneNs

namespace Arithmetic2.Parshin.CoreArithmeticNs48

open CoreArithmeticNs3662 TensorLiouvilleOneNs

theorem tensor_liouville_eq_lem_146 : IsMatrixLinearEqPred302 := by
  intro hL I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ h_step_hyp_59918 X₀ X sp hx mvpoly_poly_submodule_exists_lem_6
  exact ⟨fun c h_eq_hyp_6376 ψ hψ => tensor_liouville_eventually_lem_20 hL h_step_hyp_59918 hx mvpoly_poly_submodule_exists_lem_6 c h_eq_hyp_6376 ψ hψ, fun z J f => tensor_liouville_eventually_lem_26 hL h_step_hyp_59918 hx mvpoly_poly_submodule_exists_lem_6 z J f,
    fun s b L => ⟨tensor_liouville_eq_lem_676 hL X₀ b L, tensor_liouville_eventually_lem_94 hL h_step_hyp_59918 hx mvpoly_poly_submodule_exists_lem_6 b L⟩⟩

end Arithmetic2.Parshin.CoreArithmeticNs48
