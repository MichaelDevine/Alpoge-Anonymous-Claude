import Proofs.WittSubspace.MatrixLinearNs2012ArtinGaloisNs134

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012
open ArtinGaloisNs1868.V Module IntermediateField Polynomial WithZero SmoothCurve SchemesCurvesNs522 MilnorWood
open scoped Classical LaurentSeries

namespace CombinatoricsGraphNs590
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem matrix_linear_exists_of_poly_lem (P : CoreArithmeticNs226 K L) {t : L} {a : K} (h : P.1 (t - algebraMap K L a) < 1) {q : K[X]} (hq : P.1 (aeval t q) < 1) :
    q.eval a = 0 := by
  obtain ⟨r, e⟩ := X_sub_C_dvd_sub_C_eval (a := a) (p := q)
  refine artin_galois_eq_lem_8752 P (f := aeval t q) ?_ (by simpa using hq)
  have := congrArg (aeval t) e
  simp only [map_sub, map_mul, aeval_C, aeval_X] at this
  rw [this, map_mul]
  exact (mul_le_of_le_one_right' (artin_galois_exists_lem_860 P (artin_galois_le_lem_1170 P h) r)).trans_lt h

theorem poly_eq_lem_2 [IsAlgClosed K] [CoreArithmeticNs2252 K L] {t : L} (ht : K⟮t⟯ = ⊤) {x : CoreArithmeticNs226 K L} (hx : ¬ x.1 t ≤ 1) : x.nat_deg_exists_lem t = -1 ∧
    (∀ P ≠ x, P.1 t ≤ 1) ∧ ∀ P ≠ x, ∀ Q ≠ x, P.ev t = Q.ev t → P = Q := by
  obtain ⟨e, e1, e2⟩ := artin_galois_eq_lem_5590 ht
  have s : ∀ a, (e (some a)).1 (t - algebraMap K L a) < 1 := fun a => by
    have : (e (some a)).nat_deg_exists_lem (t - algebraMap K L a) = 1 := by rw [← supp_eq_lem_4, e2]; simp
    exact ((e (some a)).val_lt_lem_2 fun c => by simp [c, CoreArithmeticNs226.nat_deg_exists_lem] at this).1 (by omega)
  obtain ⟨_ | a, rfl⟩ := e.surjective x
  swap
  · exact (hx (artin_galois_le_lem_1170 _ (s a))).elim
  refine ⟨e1, fun P hP => ?_, fun P hP Q hQ h => ?_⟩
  · obtain ⟨_ | a, rfl⟩ := e.surjective P
    exacts [(hP rfl).elim, artin_galois_le_lem_1170 _ (s a)]
  · obtain ⟨_ | a, rfl⟩ := e.surjective P
    · exact (hP rfl).elim
    obtain ⟨_ | b, rfl⟩ := e.surjective Q
    · exact (hQ rfl).elim
    rw [CoreArithmeticNs226.mvpoly_poly_eq_lem_994 _ (s a), CoreArithmeticNs226.mvpoly_poly_eq_lem_994 _ (s b)] at h
    rw [h]

end CombinatoricsGraphNs590
open CombinatoricsGraphNs590

theorem witt_subspace_eq_lem_486 (_h : WittSubspaceStruct64) : MatrixLinearNs2012.CoreArithmeticNs1992 := by
  intro K L _ _ _ _ _ _ F _ _ _ _ P ι m x y u f G hf
  obtain ⟨abelianHeightsDef_260, complexAnalyticDef_38⟩ := (core_arithmetic_eq_lem_13762.core_arithmetic_eq_lem_11450 F).1 P
  have ht : K⟮ι u⟯ = ⊤ := by
    rw [eq_top_iff, ← G.top, adjoin_le_iff]
    rintro _ ⟨z, rfl⟩
    have hz : z ∈ F⟮u⟯ := hf.1 ▸ mem_top
    induction hz using adjoin_induction with
    | mem _ h => exact h ▸ mem_adjoin_simple_self K _
    | algebraMap c => exact G.const c ▸ IntermediateField.algebraMap_mem _ _
    | add _ _ _ _ h h' => exact map_add ι _ _ ▸ add_mem h h'
    | inv _ _ h => exact map_inv₀ ι _ ▸ inv_mem h
    | mul _ _ _ _ h h' => exact map_mul ι _ _ ▸ mul_mem h h'
  obtain ⟨h1, h2, h3⟩ := poly_eq_lem_2 ht fun c => hf.2.1 ((G.point u).1 c)
  have ne : ∀ j, y j ≠ x := fun j e => G.IsMatrixLePred24.1 ⟨j, e⟩
  have inj : Function.Injective fun j => (y j).ev (ι u) := fun a b e => G.IsMatrixLePred24.2 (h3 _ (ne a) _ (ne b) e)
  have IsMvpolyPolyCoeffNeZeroPred : ∀ j, aeval ((y j).ev (ι u)) f = 0 := fun j => by
    rw [← eval_map_algebraMap]
    refine matrix_linear_exists_of_poly_lem (y j) ((y j).schemes_curves_le_lem_178 (h2 _ (ne j))) ?_
    rw [← map_aeval_eq_aeval_map (φ := algebraMap F K) (ψ := ι) (RingHom.ext fun c => (G.const c).symm)]
    exact G.divisor _ ((hf.2.2.2 f).1 dvd_rfl) j
  refine ⟨abelianHeightsDef_260.2 ⟨u, f, hf⟩, artin_galois_iff_lem_392.2 fun Q => ?_, h1, inj, fun a => ⟨fun ha => ?_, fun ⟨j, e⟩ => e ▸ IsMvpolyPolyCoeffNeZeroPred j⟩⟩
  · rcases eq_or_ne Q x with rfl | c
    · rw [Q.sum_eq_zero_lem_206 fun c => by simp [c, CoreArithmeticNs226.nat_deg_exists_lem] at h1, h1]
      simp
    · simpa [c] using h2 Q c
  · have mem : ∀ b : K, b ∈ (f.aroots K).toFinset ↔ aeval b f = 0 := fun b => by
      simp [hf.2.2.1.ne_zero]
    have : Finset.univ.image (fun j => (y j).ev (ι u)) = (f.aroots K).toFinset := by
      refine Finset.eq_of_subset_of_card_le (fun b hb => ?_) ?_
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
        exact (mem _).2 (IsMvpolyPolyCoeffNeZeroPred j)
      · rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]
        refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_)
        rw [natDegree_map, (complexAnalyticDef_38 u f hf).2, G.degree]
    obtain ⟨j, -, e⟩ := Finset.mem_image.1 (this ▸ (mem a).2 ha)
    exact ⟨j, e.symm⟩

end Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012
