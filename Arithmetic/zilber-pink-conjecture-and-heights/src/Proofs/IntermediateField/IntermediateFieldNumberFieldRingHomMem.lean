import Proofs.NumberField.NumberFieldPolyMatrix37
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq38
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank9

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929.AuxNs5499
open E (AuxStruct297)
open scoped IntermediateField
variable {F L : AuxStruct297} {σ τ : ℂ ≃+* ℂ} {z θ : ℂ}

theorem aux_sym_1778 [FiniteDimensional ℚ F] (h : ∀ σ : ℂ ≃+* ℂ, aux_sym_9214 F σ (.refl ℂ) → σ z = z) : z ∈ F := by
  have : NumberField F := ⟨⟩
  have c : Countable F := (Module.finBasis ℚ F).equivFun.injective.countable
  have a : IsAlgebraic F z := (aux_sym_9078.F.aux_lem_26161 aux_sym_9078.F.aux_lem_3728 F.toSubfield c).2.1 z
    ((Set.countable_singleton z).mono fun _ ⟨σ, s, e⟩ => e.trans (h σ s))
  have := IntermediateField.adjoin.finiteDimensional a.isIntegral
  have := NumberField.of_module_finite F F⟮z⟯
  obtain ⟨y, rfl⟩ := IntermediateField.mem_bot.1 (IntermediateField.finrank_adjoin_simple_eq_one_iff.1 (by
    rw [← AlgHom.card F F⟮z⟯ ℂ]
    refine Fintype.card_eq_one_iff.2 ⟨F⟮z⟯.val, fun φ => IntermediateField.adjoin_algHom_ext F ?_⟩
    rintro _ rfl
    obtain ⟨s, hs⟩ := aux_sym_2639.aux_sym_1633.ring_hom_complex_eq_lem_27 F⟮_⟯.val.toRingHom φ.toRingHom
    exact (hs _).symm.trans (h s fun x m => (hs (algebraMap F _ ⟨x, m⟩)).trans (φ.commutes _))) : z ∈ (⊥ : IntermediateField F ℂ))
  exact y.2
theorem aux_lem_1129 (a : aux_sym_9214 L σ τ) (b : aux_sym_9214 F σ τ) : aux_sym_9214 (L ⊔ F) σ τ :=
  sup_le (c := (RingHom.eqLocusField σ.toRingHom τ.toRingHom).toIntermediateField fun x =>
    (map_ratCast σ x).trans (map_ratCast τ x).symm) a b
theorem aux_lem_4063 (a : ∀ z ∈ L, σ z ∈ L) (b : ∀ z ∈ F, σ z ∈ F) : ∀ z ∈ L ⊔ F, σ z ∈ L ⊔ F :=
  sup_le (c := (L ⊔ F).comap σ.toRingHom.toRatAlgHom) (fun z m => (le_sup_left : L ≤ _) (a z m))
    fun z m => (le_sup_right : F ≤ _) (b z m)
theorem complex_lem_72 (c : Lie.aux_sym_3590 L) (r : ∀ z ∈ L, star z = z → z ∈ F) (m : θ ∈ L) (aux_sym_517 : θ ≠ 0) (st : star θ = -θ)
    (aux_sym_4870 : aux_sym_9214 F σ (.refl ℂ)) (k : σ θ = θ) : aux_sym_9214 L σ (.refl ℂ) := fun z hz => by
  have aux_sym_10669 : star z ∈ L := (c.2.2 starRingAut z hz).1
  have h1 : σ (z + star z) = z + star z := aux_sym_4870 _ (r _ (add_mem hz aux_sym_10669) (by rw [star_add, star_star, add_comm]))
  have h2 : σ ((z - star z) * θ) = (z - star z) * θ := aux_sym_4870 _ (r _ (mul_mem (sub_mem hz aux_sym_10669) m) (by
    rw [star_mul', st, star_sub, star_star]; ring))
  rw [map_mul, k, mul_left_inj' aux_sym_517, map_sub] at h2
  rw [map_add] at h1
  show σ z = z
  linear_combination (h1 + h2) / 2
theorem aux_mem_lem_379 (c : Lie.aux_sym_3590 L) (t : aux_sym_1065 F) (r : ∀ z ∈ L, star z = z → z ∈ F) (m : z ∈ L ⊔ F) (e : star z = z) : z ∈ F := by
  have := t.1
  obtain ⟨a, ha, a0⟩ := c.2.1
  have m' := sub_mem ha (c.2.2 starRingAut a ha).1
  change a - star a ∈ L at m'
  have st : star (a - star a) = -(a - star a) := by rw [star_sub, star_star, neg_sub]
  have aux_sym_517 : a - star a ≠ 0 := fun h => a0 (Complex.conj_eq_iff_im.1 (sub_eq_zero.1 h).symm)
  refine aux_sym_1778 fun σ aux_sym_4870 => ?_
  have k : σ (_ * _) = _ * _ := aux_sym_4870 _ (r _ (mul_mem m' m') (by rw [star_mul', st, neg_mul_neg]))
  rw [map_mul] at k
  rcases mul_self_eq_mul_self_iff.1 k with k | k
  · exact aux_lem_1129 (complex_lem_72 c r m' aux_sym_517 st aux_sym_4870 k) aux_sym_4870 z m
  have h_step_40670 : aux_sym_9214 F (σ.trans starRingAut) (.refl ℂ) := fun x hx => (congrArg star (aux_sym_4870 x hx)).trans (t.2 x hx σ).2
  have : star (σ z) = z := aux_lem_1129 (complex_lem_72 c r m' aux_sym_517 st h_step_40670 ((congrArg star k).trans (by rw [star_neg, st, neg_neg]))) h_step_40670 z m
  exact (star_star _).symm.trans ((congrArg star this).trans e)
theorem aux_lem_19780 (c : Lie.aux_sym_3590 L) (t : aux_sym_1065 F) : Lie.aux_sym_3590 (L ⊔ F) :=
  have := c.1
  have := t.1
  ⟨inferInstance, let ⟨a, m, h⟩ := c.2.1; ⟨a, (le_sup_left : L ≤ _) m, h⟩, fun σ z m =>
    ⟨aux_lem_4063 (fun z m => (c.2.2 σ z m).1) (fun z m => (t.2 z m σ).1) z m,
      aux_lem_1129 (σ := starRingAut.trans σ) (τ := σ.trans starRingAut) (fun z m => (c.2.2 σ z m).2)
        (fun z m => (congrArg σ (t.2 z m σ).2).trans (t.2 _ (t.2 z m σ).1 σ).2.symm) z m⟩⟩

end aux_sym_6671.aux_sym_6929.AuxNs5499
