import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly74
import Proofs.IntermediateField.IntermediateFieldMvpolyIdeal26

namespace AuxNs4536

open CategoryTheory AlgebraicGeometry MonObj NumberField Module MvPolynomial AuxNs3019.AuxNs3294

namespace AuxNs3691

open AuxNs5287

variable {K : aux_decl_563} {A : AuxNs6036 K} {r n : ℕ} {c : A.AuxNs6103 (r + 1)}
  {ρ : Fin n → MvPolynomial (Fin (r + 1)) K} {ω : AuxNs3590 ρ} {G : ω.AuxNs4382}
  {f : Additive (A.AuxStruct13 (algebraMap K aux_sym_335)) ≃+ G.AuxStruct13 aux_sym_335}

theorem aux_sym_10395 (P : A.AuxStruct13 (algebraMap K aux_sym_335)) : IsIrreducible (Set.range P.left) := by
  rw [← Set.image_univ]
  have h : IsIrreducible (Set.univ : Set (Spec (.of aux_sym_335))) := IrreducibleSpace.isIrreducible_univ _
  exact h.image _ P.left.continuous.continuousOn

noncomputable def auxDef_3113 (aux_sym_7210 : AuxNs4989) (c : A.AuxNs6103 (r + 1)) (p : MvPolynomial (Fin (r + 1)) K) :
    Set A.X.left :=
  open Classical in
  if h : ∃ m, p.IsHomogeneous m then Classical.choose ((aux_sym_7210 K A r c).1 p _ (Classical.choose_spec h)) else ∅

theorem of_mvpoly_lem_122 (aux_sym_7210 : AuxNs4989) (c : A.AuxNs6103 (r + 1)) (p : MvPolynomial (Fin (r + 1)) K) :
    IsClosed (auxDef_3113 aux_sym_7210 c p) := by
  unfold auxDef_3113
  split_ifs with h
  · exact (Classical.choose_spec ((aux_sym_7210 K A r c).1 p _ (Classical.choose_spec h))).1
  · exact isClosed_empty

theorem aeval_iff_of_mvpoly_alg_hom_lem_3 (aux_sym_7210 : AuxNs4989) {p : MvPolynomial (Fin (r + 1)) K} (hp : ∃ m, p.IsHomogeneous m)
    {P : A.AuxStruct13 (algebraMap K aux_sym_335)} {y} (hy : c.AuxNs5668 P y) :
    Set.range P.left ⊆ auxDef_3113 aux_sym_7210 c p ↔ aeval y p = 0 := by
  unfold auxDef_3113
  rw [dif_pos hp]
  exact (Classical.choose_spec ((aux_sym_7210 K A r c).1 p _ (Classical.choose_spec hp))).2 P y hy

theorem aux_lem_25103 (cut : AuxNs4846) (aux_sym_7210 : AuxNs4989) (hρ : AuxNs70 ρ) (hΛ : ∀ b, ω.Λ b = ∅)
    (hf : ∀ P x, (f (.ofMul P)).AuxNs346 x ↔ c.AuxNs5668 P x) {n' : ℕ} (σ : Fin n' → MvPolynomial (Fin (r + 1)) K)
    {W : Set A.X.left} (hW : IsClosed W) (h_step_25684 : ∀ P y, c.AuxNs5668 P y → (∀ i, aeval y (σ i) = 0) → Set.range P.left ⊆ W)
    (h_step_16388 : ∀ Y ⊆ W, IsClosed Y → IsIrreducible Y → ∃ Y', IsClosed Y' ∧ IsIrreducible Y' ∧ Y ⊂ Y' ∧ Y' ≠ Set.univ)
    (S : Set (MvPolynomial (Fin (r + 1)) K)) (hS : ∀ p ∈ S, ∃ m, p.IsHomogeneous m) (h_step_38964 : mvpolyAevalDef_12 ρ S aux_sym_335)
    (h_step_39072 : ∀ y : Fin (r + 1) → aux_sym_335, mvpolyAevalDef_109 ρ S y → ∀ i, aeval y (σ i) = 0) :
    ∃ S' : Set (MvPolynomial (Fin (r + 1)) K), (∀ p ∈ S', ∃ m, p.IsHomogeneous m) ∧ mvpolyAevalDef_12 ρ S' aux_sym_335 ∧
      (∀ y : Fin (r + 1) → aux_sym_335, mvpolyAevalDef_109 ρ S y → mvpolyAevalDef_109 ρ S' y) ∧
      (∃ y : Fin (r + 1) → aux_sym_335, mvpolyAevalDef_109 ρ S' y ∧ ¬ mvpolyAevalDef_109 ρ S y) ∧
      ∃ y : Fin (r + 1) → aux_sym_335, AuxNs434 ρ y ∧ ¬ mvpolyAevalDef_109 ρ S' y := by
  have h_step_39047 := (aux_sym_7210 K A r c).2
  have aux_sym_8282 := aux_iff_lem_682 hρ hΛ hf
  set Y := ⋂ p ∈ S, auxDef_3113 aux_sym_7210 c p with h_step_47949
  have h_step_43800 : IsClosed Y := isClosed_biInter fun p _ => of_mvpoly_lem_122 aux_sym_7210 c p
  have h_step_2905 : ∀ P y, c.AuxNs5668 P y → (Set.range P.left ⊆ Y ↔ ∀ p ∈ S, aeval y p = 0) := by
    intro P y hy
    simp only [h_step_47949, Set.subset_iInter_iff]
    exact forall₂_congr fun p hp => aeval_iff_of_mvpoly_alg_hom_lem_3 aux_sym_7210 (hS p hp) hy
  have hon : ∀ P y, c.AuxNs5668 P y → Set.range P.left ⊆ Y → mvpolyAevalDef_109 ρ S y := fun P y hy h_step_43370 =>
    ⟨(aux_sym_8282 y).1 ⟨P, hy⟩, (h_step_2905 P y hy).1 h_step_43370⟩
  have hYW : Y ⊆ W := h_step_39047 Y W h_step_43800 hW fun P h_step_43370 => by
    obtain ⟨y, hy⟩ := aux_lem_29750 hf P
    exact h_step_25684 P y hy (h_step_39072 y (hon P y hy h_step_43370))
  have h_step_23325 : IsIrreducible Y := by
    refine ⟨?_, isPreirreducible_iff_isClosed_union_isClosed.2 fun C₁ C₂ hC₁ hC₂ hsub => ?_⟩
    · obtain ⟨y, hy⟩ := h_step_38964.1
      obtain ⟨P, hP⟩ := (aux_sym_8282 y).2 hy.1
      obtain ⟨x, hx⟩ := (aux_sym_10395 P).nonempty
      exact ⟨x, (h_step_2905 P y hP).2 hy.2 hx⟩
    obtain ⟨a₁, τ₁, hτ₁, h₁⟩ := cut K A r c C₁ hC₁
    obtain ⟨a₂, τ₂, hτ₂, h₂⟩ := cut K A r c C₂ hC₂
    have aux_sym_8200 : ∀ j l, ∀ y : Fin (r + 1) → aux_sym_335, mvpolyAevalDef_109 ρ S y → aeval y (τ₁ j * τ₂ l) = 0 := by
      intro j l y hy
      obtain ⟨P, hP⟩ := (aux_sym_8282 y).2 hy.1
      rcases isPreirreducible_iff_isClosed_union_isClosed.1 (aux_sym_10395 P).isPreirreducible C₁ C₂ hC₁ hC₂
        (((h_step_2905 P y hP).2 hy.2).trans hsub) with h | h
      · rw [map_mul, (h₁ P y hP).1 h j, zero_mul]
      · rw [map_mul, (h₂ P y hP).1 h l, mul_zero]
    have key : (∀ j, ∀ y : Fin (r + 1) → aux_sym_335, mvpolyAevalDef_109 ρ S y → aeval y (τ₁ j) = 0) ∨
        ∀ l, ∀ y : Fin (r + 1) → aux_sym_335, mvpolyAevalDef_109 ρ S y → aeval y (τ₂ l) = 0 := by
      by_contra hno
      push_neg at hno
      obtain ⟨⟨j, y, hy, hj⟩, ⟨l, y', hy', hl⟩⟩ := hno
      obtain ⟨d₁, hd₁⟩ := hτ₁ j
      obtain ⟨d₂, hd₂⟩ := hτ₂ l
      rcases h_step_38964.2 _ _ _ _ hd₁ hd₂ (aux_sym_8200 j l) with h | h
      · exact hj (h y hy)
      · exact hl (h y' hy')
    rcases key with h | h
    · refine .inl (h_step_39047 Y C₁ h_step_43800 hC₁ fun P h_step_43370 => ?_)
      obtain ⟨y, hy⟩ := aux_lem_29750 hf P
      exact (h₁ P y hy).2 fun j => h j y (hon P y hy h_step_43370)
    · refine .inr (h_step_39047 Y C₂ h_step_43800 hC₂ fun P h_step_43370 => ?_)
      obtain ⟨y, hy⟩ := aux_lem_29750 hf P
      exact (h₂ P y hy).2 fun l => h l y (hon P y hy h_step_43370)
  obtain ⟨Y', h_step_29230, h_step_2169, h_step_21066, h_step_21841⟩ := h_step_16388 Y hYW h_step_43800 h_step_23325
  obtain ⟨a, τ, hτ, hY'⟩ := cut K A r c Y' h_step_29230
  have h_step_51575 : ∀ P y, c.AuxNs5668 P y → (Set.range P.left ⊆ Y' ↔ ∀ p ∈ Set.range τ, aeval y p = 0) :=
    fun P y hy => (hY' P y hy).trans (Set.forall_mem_range (p := fun p => aeval y p = 0)).symm
  refine ⟨Set.range τ, (Set.forall_mem_range (p := fun p : MvPolynomial (Fin (r + 1)) K => ∃ m, p.IsHomogeneous m)).2 fun i => hτ i, of_mvpoly_aeval_lem_18 aux_sym_7210 hρ hΛ hf h_step_29230 h_step_2169 _ h_step_51575,
    fun y hy => ?_, ?_, ?_⟩
  · obtain ⟨P, hP⟩ := (aux_sym_8282 y).2 hy.1
    exact ⟨hy.1, (h_step_51575 P y hP).1 (((h_step_2905 P y hP).2 hy.2).trans h_step_21066.1)⟩
  · by_contra hno
    push_neg at hno
    refine h_step_21066.2 (h_step_39047 Y' Y h_step_29230 h_step_43800 fun P hP => ?_)
    obtain ⟨y, hy⟩ := aux_lem_29750 hf P
    exact (h_step_2905 P y hy).2 (hno y ⟨(aux_sym_8282 y).1 ⟨P, hy⟩, (h_step_51575 P y hy).1 hP⟩).2
  · by_contra hno
    push_neg at hno
    refine h_step_21841 (Set.eq_univ_of_univ_subset (h_step_39047 _ Y' isClosed_univ h_step_29230 fun P _ => ?_))
    obtain ⟨y, hy⟩ := aux_lem_29750 hf P
    exact (h_step_51575 P y hy).2 (hno y ((aux_sym_8282 y).1 ⟨P, hy⟩)).2

end AuxNs3691

open AuxNs5806 AuxNs5287 AuxNs3691 in
theorem aux_lem_6738 : AuxNs3691 := by
  intro aux_sym_3527 cut presentation aux_sym_7210 aux_sym_6606 aux_sym_8652 K _ A r c n' σ e hσ W hW h_step_25684 h_step_16388 ε hε
  obtain ⟨n, ρ, ω, G, f, hρ, span, closed, hΛ, hf⟩ := mvpoly_iff_lem_5 aux_sym_3527 presentation c
  have hirr := aux_lem_18445 aux_sym_7210 hρ hΛ hf
  obtain ⟨aux_sym_9700, _, _, o, ξ, h_step_52872, h_step_6532, hadj, hξ⟩ := aux_lem_9777 (E := aux_sym_335) hρ hirr
  have h_step_12266 : ∀ (q : MvPolynomial (Fin (r + 1)) K) (m : ℕ), q.IsHomogeneous m →
      (aeval ξ q = 0 ↔ ∀ y : Fin (r + 1) → aux_sym_335, AuxNs434 ρ y → aeval y q = 0) :=
    fun q m hq => aeval_iff_of_mvpoly_lem_18 hρ hirr h_step_52872 hξ hq
  have hgen := aux_lem_33333 (ω := ω) hρ hΛ h_step_52872 h_step_6532 hadj h_step_12266
  have aux_sym_8282 := aux_iff_lem_682 hρ hΛ hf
  have h_step_47735 : AuxNs70 σ := fun i => ⟨e, hσ i⟩
  have h_step_44372 : ∃ i, aeval ξ (σ i) ≠ 0 := by
    by_contra hno
    push_neg at hno
    have h_step_29740 : Set.univ ⊆ W := (aux_sym_7210 K A r c).2 _ W isClosed_univ hW fun P _ => by
      obtain ⟨y, hy⟩ := aux_lem_29750 hf P
      exact h_step_25684 P y hy fun i => (h_step_12266 (σ i) e (hσ i)).1 (hno i) y ((aux_sym_8282 y).1 ⟨P, hy⟩)
    obtain ⟨Y', -, -, hY', -⟩ := h_step_16388 Set.univ h_step_29740 isClosed_univ (aux_lem_540 A)
    exact hY'.2 (Set.subset_univ _)
  have h_step_7133 := aux_sym_6606 K r (Fin n) ρ hρ ω G span closed aux_sym_9700 o ξ hgen hΛ (Fin n') σ h_step_47735 h_step_44372
  have h_step_43952 : ω.intermediateFieldMvpolyAevalDef_6 aux_sym_9700 σ := fun L _ _ b x hx h_step_38859 =>
    intermediate_field_le_of_mvpoly_aeval_lem (E := aux_sym_335) hρ hirr h_step_6532 hξ h_step_12266 σ h_step_47735
      (fun S hS h_step_38964 h_step_39072 => aux_lem_25103 cut aux_sym_7210 hρ hΛ hf σ hW h_step_25684 h_step_16388 S hS h_step_38964 h_step_39072) L b x hx.2.1 hx.2.2 h_step_38859
  obtain ⟨q, m, A₀, B₀, hq, h_step_22643, h⟩ :=
    aux_sym_8652 K r (Fin n) ρ hρ ω G span closed aux_sym_9700 o ξ hgen (Fin n') σ e hσ h_step_43952 h_step_7133 ε hε
  obtain ⟨Z, aux_sym_5944, h_step_51894⟩ := (aux_sym_7210 K A r c).1 q m hq
  refine ⟨Z, B₀, aux_sym_5944, fun h_step_18853 => h_step_22643 ((h_step_12266 q m hq).2 fun y hy => ?_), fun F _ h_step_19436 P z hz => ?_⟩
  · obtain ⟨P, hP⟩ := (aux_sym_8282 y).2 hy
    exact (h_step_51894 P y hP).1 (h_step_18853 ▸ Set.subset_univ _)
  letI : Algebra K F := (IntermediateField.inclusion h_step_19436).toRingHom.toAlgebra
  haveI : IsScalarTower K F aux_sym_335 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsAlgClosure F aux_sym_335 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  rcases h F aux_sym_335 z (f (.ofMul P)) ((hf P _).2 hz) with ⟨H, hH, hb⟩ | hz'
  · refine .inl ⟨aux_decl_258 f H, ?_, fun b hb' => ?_⟩
    · exact Infinite.of_injective (β := H) (fun h => ⟨(f.symm h.1).toMul, by simp [aux_iff_lem_1904, h.2]⟩)
        fun h h' e => Subtype.ext (f.symm.injective (by simpa using congrArg (fun x => Additive.ofMul x.1) e))
    · have hPb := hb _ ((aux_iff_lem_1904 f H b).1 hb')
      rw [← map_add, ← ofMul_mul] at hPb
      exact (h_step_51894 _ _ ((hf _ _).1 (AuxNs3590.AuxStruct13.aux_lem_21389 _))).2 (hPb ())
  · rw [eq_zero_of_number_field_lem_15 hΛ, mul_zero, add_zero] at hz'
    exact .inr hz'

end AuxNs4536
