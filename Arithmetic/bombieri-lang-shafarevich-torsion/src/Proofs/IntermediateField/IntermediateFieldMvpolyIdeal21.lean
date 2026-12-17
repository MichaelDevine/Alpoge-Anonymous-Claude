import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly45
import Proofs.IntermediateField.IntermediateFieldValuationMvpoly12
set_option autoImplicit false

namespace AuxNs5267.aux_sym_340
open MvPolynomial IntermediateField aux_sym_10583

theorem aux_sym_3724 : auxDef_11151 := fun k Q _ _ _ _ E M δ I F Y hp hI hF nd hY h => by
  obtain ⟨c, F', c0, h1, h2⟩ := aux_decl_209 hp hI hF nd hY h
  exact ⟨c, F', c0, h1, h2, le_antisymm Ideal.map_comap_le fun P hP => mem_of_linear_map_lem_3 (E := E) fun φ => Ideal.mem_map_of_mem _
    (aux_mem_lem_602 hI hY (fun x hx => ⟨(h x hx).1, (h x hx).2.1⟩) φ hP)⟩

variable {Q L ι : Type} [Field Q] [Field L] [Algebra Q L] [Fintype ι] {I : Ideal (MvPolynomial ι Q)} {F : ι → MvPolynomial ι Q} {δ : ℕ}
theorem aux_sym_299 (hI : Hom I) (hF : ∀ j, (F j).IsHomogeneous δ) (hδ : δ ≠ 0) {N : ι → ℕ} {g : ι → ι → MvPolynomial ι Q}
    (h : ∀ i, X i ^ N i - ∑ j, g i j * F j ∈ I) {x : ι → L} (hx : I ≤ aux_sym_407 Q x) (i : ι) :
    IsIntegral (adjoin Q (Set.range (AuxNs283 F x))) (x i) := by
  refine (D.aux_iff_lem_1041 (adjoin Q (Set.range (AuxNs283 F x))).toSubalgebra (x i)).2 fun O hO => ?_
  rcases eq_or_ne x 0 with rfl | h0
  · exact zero_mem _
  have o a ha := (O.valuation_le_one_iff _).2 (hO a ha)
  have := (aux_sym_308 hI hF h O (fun _ _ _ => o _ (Subalgebra.algebraMap_mem _ _)) hx h0).trans
    (mul_le_one' le_rfl (Finset.sup_le fun j _ => o _ (subset_adjoin Q _ ⟨j, rfl⟩)))
  exact (O.valuation_le_one_iff _).1 ((aux_le_lem_5747 O x i).trans ((pow_le_one_iff hδ).1 this))
theorem aux_sym_94 [IsAlgClosed Q] (hp : I.IsPrime) (hI : Hom I) (hF : ∀ j, (F j).IsHomogeneous δ) (hδ : δ ≠ 0)
    (maps : ∀ P ∈ I, bind₁ F P ∈ I) (nd : ∀ x : ι → Q, I ≤ aux_sym_407 Q x → AuxNs283 F x = 0 → x = 0) {G : MvPolynomial ι Q}
    (h : bind₁ F G ∈ I) : G ∈ I := by_contra fun n => by
  obtain ⟨L, _, _, -, x, rfl⟩ := D.aux_sym_296 hp
  obtain ⟨N, g, hg⟩ := aux_lem_435 nd
  have e (P) (q : bind₁ F P ∈ aux_sym_407 Q x) : P ∈ aux_sym_407 Q (AuxNs283 F x) := (aeval_bind₁ x F P).symm.trans q
  have : (aux_sym_407 Q (AuxNs283 F x)).IsPrime := RingHom.ker_isPrime _
  have l := aux_sym_10109.mvpoly_lt_of_ideal_lem_2 (P := aux_sym_407 Q x) (Q := aux_sym_407 Q (AuxNs283 F x))
    (lt_of_le_of_ne (fun P q => e P (maps P q)) fun q => n (q ▸ e G h))
  rw [← D.aux_lem_30529, ← D.aux_lem_30529] at l
  refine l.not_ge (le_of_intermediate_field_lem_11 _ ?_)
  rintro _ ⟨i, rfl⟩
  exact (aux_sym_299 hI hF hδ hg le_rfl i).isAlgebraic

end AuxNs5267.aux_sym_340
