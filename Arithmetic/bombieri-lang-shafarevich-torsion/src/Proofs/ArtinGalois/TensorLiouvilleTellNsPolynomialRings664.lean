import Proofs.MatrixLinear.MatrixLinearNs2160ArtinGaloisNs1316
import Proofs.ArtinGalois.TensorLiouvilleTellNsArtinGaloisNs2186
set_option autoImplicit false

namespace MatrixLinearNs2160.TensorLiouvilleTellNs
open MvPolynomial IntermediateField ArtinGaloisNs3042

theorem polynomial_rings_prop_lem_664 : IsCardExistsPred114 := fun k Q _ _ _ _ E M δ I F Y hp hI hF nd hY h => by
  obtain ⟨c, F', c0, h1, h2⟩ := finrank_exists_of_card_abs_lem hp hI hF nd hY h
  exact ⟨c, F', c0, h1, h2, le_antisymm Ideal.map_comap_le fun P hP => artin_galois_mem_lem_410 (E := E) fun φ => Ideal.mem_map_of_mem _
    (artin_galois_mem_lem_308 hI hY (fun x hx => ⟨(h x hx).1, (h x hx).2.1⟩) φ hP)⟩

variable {Q L ι : Type} [Field Q] [Field L] [Algebra Q L] [Fintype ι] {I : Ideal (MvPolynomial ι Q)} {F : ι → MvPolynomial ι Q} {δ : ℕ}
theorem mvpoly_poly_exists_of_ideal_prime_lem (hI : Hom I) (hF : ∀ j, (F j).IsHomogeneous δ) (hδ : δ ≠ 0) {N : ι → ℕ} {g : ι → ι → MvPolynomial ι Q}
    (h : ∀ i, X i ^ N i - ∑ j, g i j * F j ∈ I) {x : ι → L} (hx : I ≤ polyIdealPrimeDef Q x) (i : ι) :
    IsIntegral (adjoin Q (Set.range (MatrixLinearNs98 F x))) (x i) := by
  refine (D.artin_galois_mem_lem_652 (adjoin Q (Set.range (MatrixLinearNs98 F x))).toSubalgebra (x i)).2 fun O hO => ?_
  rcases eq_or_ne x 0 with rfl | h0
  · exact zero_mem _
  have o a ha := (O.valuation_le_one_iff _).2 (hO a ha)
  have := (artin_galois_exists_lem_16 hI hF h O (fun _ _ _ => o _ (Subalgebra.algebraMap_mem _ _)) hx h0).trans
    (mul_le_one' le_rfl (Finset.sup_le fun j _ => o _ (subset_adjoin Q _ ⟨j, rfl⟩)))
  exact (O.valuation_le_one_iff _).1 ((val_le_lem_162 O x i).trans ((pow_le_one_iff hδ).1 this))
theorem matrix_linear_prop_of_mvpoly_poly_lem_2 [IsAlgClosed Q] (hp : I.IsPrime) (hI : Hom I) (hF : ∀ j, (F j).IsHomogeneous δ) (hδ : δ ≠ 0)
    (maps : ∀ P ∈ I, bind₁ F P ∈ I) (nd : ∀ x : ι → Q, I ≤ polyIdealPrimeDef Q x → MatrixLinearNs98 F x = 0 → x = 0) {G : MvPolynomial ι Q}
    (h : bind₁ F G ∈ I) : G ∈ I := by_contra fun n => by
  obtain ⟨L, _, _, -, x, rfl⟩ := D.core_arithmetic_nonempty_lem hp
  obtain ⟨N, g, hg⟩ := mvpoly_poly_sum_exists_lem_2 nd
  have e (P) (q : bind₁ F P ∈ polyIdealPrimeDef Q x) : P ∈ polyIdealPrimeDef Q (MatrixLinearNs98 F x) := (aeval_bind₁ x F P).symm.trans q
  have : (polyIdealPrimeDef Q (MatrixLinearNs98 F x)).IsPrime := RingHom.ker_isPrime _
  have l := WittSubspaceNs1120.mvpoly_poly_lt_lem_4 (P := polyIdealPrimeDef Q x) (Q := polyIdealPrimeDef Q (MatrixLinearNs98 F x))
    (lt_of_le_of_ne (fun P q => e P (maps P q)) fun q => n (q ▸ e G h))
  rw [← D.card_exists_lem_116, ← D.card_exists_lem_116] at l
  refine l.not_ge (polynomial_rings_le_lem_1334 _ ?_)
  rintro _ ⟨i, rfl⟩
  exact (mvpoly_poly_exists_of_ideal_prime_lem hI hF hδ hg le_rfl i).isAlgebraic

end MatrixLinearNs2160.TensorLiouvilleTellNs
