import Proofs.MvPolynomial.MvpolyMatrixDet128
import Proofs.Derivation.DerivationMvpolySubmoduleMem

set_option autoImplicit false
open MvPolynomial
namespace aux_sym_7646

theorem aux_lem_16197 : idealRingHomEvalDef_2 → mvpolyRingHomEvalDef_6 → linearMapIdealAlgHomDef → AuxNs1834 → AuxNs1114 → AuxNs48 := by
  intro aux_sym_6682 gb fb cr aux_sym_7230 N c k J _ _ _ G rk aux_sym_6281 L _ φ x on
  classical
  obtain ⟨ι, κ, hΔ⟩ := rk L φ x on
  haveI : CharZero L := charZero_of_injective_ringHom φ.injective
  obtain ⟨aux_sym_8407, aux_sym_6691, -⟩ := (gb N k J G).2.2.2 L φ
  have aux_sym_5404 := ((gb N k (Fin c) (G ∘ ι)).2.2.2 L φ).1
  obtain ⟨s1, s2, -, aux_sym_9858, -⟩ := aux_sym_6682 N L (gen (aux_sym_10091 φ G))
  obtain ⟨-, -, -, -, -, -, aux_sym_6329⟩ := aux_sym_6682 N k (gen G)
  have d : eval x (aux_sym_14 (aux_sym_10091 φ (G ∘ ι)) id κ) ≠ 0 := by
    rw [show aux_sym_14 (aux_sym_10091 φ (G ∘ ι)) id κ = aux_sym_14 (aux_sym_10091 φ G) ι κ from rfl, aux_sym_6691, eval_map]
    exact hΔ
  have aux_sym_9003 : aux_sym_7508 (gen (aux_sym_10091 φ G)) (RingHom.id L) x := by
    rw [aux_sym_8407]
    exact ((aux_sym_6329 L φ).2.1 L (RingHom.id L) x).1.2 (by rwa [RingHom.id_comp])
  have aux_sym_10396 : ∀ f ∈ aux_decl_279 (gen (aux_sym_10091 φ G)), eval x f = 0 := fun f hf =>
    (eval₂_id f).symm.trans (((aux_sym_9858 L (RingHom.id L) x).1.2 aux_sym_9003).2 f hf)
  have mem : ∀ l, aux_sym_10091 φ G l ∈ aux_decl_279 (gen (aux_sym_10091 φ G)) := fun l => s1 (Ideal.subset_span ⟨l, rfl⟩)
  have hW : ∀ j, ∀ f ∈ aux_decl_279 (gen (aux_sym_10091 φ G)), ∑ i, pderiv i f * aux_decl_801 (aux_sym_10091 φ (G ∘ ι)) κ j (X i) ∈ aux_decl_279 (gen (aux_sym_10091 φ G)) := fun j => by
    have a : ∀ f ∈ gen (aux_sym_10091 φ G), ∑ i, pderiv i f * aux_decl_801 (aux_sym_10091 φ (G ∘ ι)) κ j (X i) ∈ aux_decl_279 (gen (aux_sym_10091 φ G)) := fun f hf => by
      refine Submodule.span_induction
        (p := fun f _ => ∑ i, pderiv i f * aux_decl_801 (aux_sym_10091 φ (G ∘ ι)) κ j (X i) ∈ aux_decl_279 (gen (aux_sym_10091 φ G))) ?_ (by simp)
        (fun a b _ _ ha hb => ?_) (fun a b hb h => ?_) hf
      · rintro _ ⟨l, rfl⟩
        have e : aux_decl_801 (aux_sym_10091 φ (G ∘ ι)) κ j (aux_sym_10091 φ G l) =
            aux_sym_14 (aux_sym_10091 φ G) (Fin.cons l ι : Fin (c + 1) → J) (Fin.cons j κ : Fin (c + 1) → Fin N) :=
          congrArg Matrix.det (Matrix.ext fun a b => Fin.cases rfl (fun _ => rfl) a)
        rw [← (cr N c L _ κ j).1, e, aux_sym_6691, aux_sym_8407]
        exact (aux_sym_6329 L φ).1 (Ideal.mem_map_of_mem _ (aux_sym_6281 _ _))
      · simp only [map_add, add_mul, Finset.sum_add_distrib]
        exact Ideal.add_mem _ ha hb
      · rw [smul_eq_mul, DerivationMvpolyNs12.aux_lem_12464]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h) (Ideal.mul_mem_right _ _ (s1 hb))
    intro f hf
    refine s2.le (show aux_sym_305 (aux_decl_279 (gen (aux_sym_10091 φ G))) _ from fun l => ?_)
    obtain ⟨e, he⟩ := (show aux_sym_305 _ f from hf) l
    have := a _ he
    rw [DerivationMvpolyNs12.aux_lem_12464] at this
    exact ⟨e, (Ideal.add_mem_iff_left _ (Ideal.mul_mem_right _ _ hf)).1 this⟩
  obtain ⟨aux_sym_7167, aux_sym_4350⟩ := aux_sym_7230 N c L (aux_sym_10091 φ (G ∘ ι)) κ x (fun i => aux_sym_10396 _ (mem (ι i))) d
  have le : gen (aux_sym_10091 φ (G ∘ ι)) ≤ aux_decl_279 (gen (aux_sym_10091 φ G)) := Ideal.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    exact mem (ι i))
  have aux_sym_6806 : ∀ l, ∃ h, eval x h ≠ 0 ∧ h * aux_sym_10091 φ G l ∈ gen (aux_sym_10091 φ (G ∘ ι)) := fun l => aux_sym_4350 _ _ fun r => by
    obtain ⟨q, aux_sym_1323, aux_sym_1492⟩ := aux_sym_7167 (aux_sym_10091 φ G l) r
    have := DerivationMvpolyNs12.aux_sym_216 κ x _ d (fun j i => aux_decl_801 (aux_sym_10091 φ (G ∘ ι)) κ j (X i)) (fun j => (cr N c L _ κ j).2.2.1) _ aux_sym_10396 hW r q aux_sym_1323
      ((Submodule.sub_mem_iff_right _ (Ideal.mem_sup_left (mem l))).1 (sup_le_sup_right le _ aux_sym_1492))
    rwa [this, map_zero, sub_zero] at aux_sym_1492
  choose h h1 h2 using aux_sym_6806
  letI := φ.toAlgebra
  have aux_sym_9054 := fun π => (fb N k L (gen (G ∘ ι))).2.2 Unit J (fun j _ => G j) (fun _ => ∏ l, h l) π fun j => by
    rw [Fintype.sum_unique]
    show aux_sym_10091 φ G j * ∏ l, h l ∈ (gen (G ∘ ι)).map (map φ)
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), mul_comm, mul_assoc]
    exact aux_sym_5404.le (Ideal.mul_mem_left _ _ (h2 j))
  choose g g1 g2 using aux_sym_9054
  obtain ⟨π, hπ⟩ := DerivationMvpolyNs12.aux_decl_44 x (∏ l, h l) (by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun l _ => h1 l) (fun π => g π ()) fun π => g1 π ()
  refine ⟨ι, κ, g π (), fun j => ?_, ?_⟩
  · have := g2 π j
    rwa [Fintype.sum_unique, mul_comm] at this
  · rw [eval₂_mul]
    exact mul_ne_zero hπ hΔ

end aux_sym_7646
