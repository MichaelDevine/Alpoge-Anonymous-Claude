import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly79

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs4657

namespace IntermediateFieldMvpolyNs56

open MvPolynomial

def mvpolySumDef_46 {R : Type*} [CommRing R] (a b : ℕ) (c : ℕ × ℕ → R) : MvPolynomial (Fin 2) R :=
  X 1 ^ a + ∑ p ∈ aux_sym_277 a b, C (c p) * X 0 ^ p.1 * X 1 ^ p.2

theorem aux_eq_lem_5278 {Ω : Type} [Field Ω] (a b : ℕ) (c : ℕ × ℕ → Ω) :
    aux_sym_3472 a b c = mvpolySumDef_46 a b c := rfl

theorem eq_of_ring_hom_lem_419 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a b : ℕ)
    (c : ℕ × ℕ → R) : map φ (mvpolySumDef_46 a b c) = mvpolySumDef_46 a b (fun p => φ (c p)) := by
  simp [mvpolySumDef_46, map_sum]

theorem aux_eq_lem_2379 {R : Type*} [CommRing R] (a b : ℕ) {c c' : ℕ × ℕ → R}
    (h : ∀ p ∈ aux_sym_277 a b, c p = c' p) : mvpolySumDef_46 a b c = mvpolySumDef_46 a b c' := by
  unfold mvpolySumDef_46
  rw [Finset.sum_congr rfl fun p hp => by rw [h p hp]]

theorem eval_eq_of_ring_hom_lem_4 {R S σ : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (q : σ → R)
    (P : MvPolynomial σ R) : φ (eval q P) = eval (fun i => φ (q i)) (map φ P) := by
  rw [eval_map, eval, coe_eval₂Hom, eval₂_comp_left, RingHom.comp_id]
  rfl

def mvpolyOptionDef_5 {R : Type*} [CommRing R] (P : MvPolynomial (Fin 2) R) :
    Option (Fin 2) → MvPolynomial (Fin 2) R
  | none => P
  | some i => pderiv i P

theorem eq_of_mvpoly_ring_hom_lem_31 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (P : MvPolynomial (Fin 2) R) (o : Option (Fin 2)) :
    map φ (mvpolyOptionDef_5 P o) = mvpolyOptionDef_5 (map φ P) o := by
  cases o <;> simp [mvpolyOptionDef_5, pderiv_map]

theorem eval_iff_of_mvpoly_lem_4 {Ω : Type} [Field Ω] (f : MvPolynomial (Fin 2) Ω) (p : Fin 2 → Ω) :
    auxDef_6742 f p ↔ ∀ o, eval p (mvpolyOptionDef_5 f o) = 0 := by
  simp [auxDef_6742, Option.forall, mvpolyOptionDef_5]


theorem of_coprime_lem_4 (hPG : auxDef_12600) {k F : Type} [Field k] [Field F] [Algebra k F]
    [AuxNs699 k F] {a b : ℕ} {c : ℕ × ℕ → k} {x y : F} {P : aux_sym_9762 k F} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hab : a.Coprime b) (h : AuxNs3650 F a b c x y P) :
    {p : Fin 2 → k | auxDef_6742 (aux_sym_3472 a b c) p}.Finite := by
  by_contra hinf
  obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf ((a - 1) * (b - 1) + 1)
  have := hPG k F a b c x y P ha hb hab h t fun p hp => ht hp
  omega

theorem of_intermediate_field_mvpoly_lem (hSub : intermediateFieldAlgHomDef_7) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra ℂ Ω]
    (E : IntermediateField ℂ Ω) (f : MvPolynomial (Fin 2) Ω)
    (hf : ∀ σ : Ω →+* Ω, (∀ e ∈ E, σ e = e) → map σ f = f)
    (hfin : {p | auxDef_6742 f p}.Finite) {p : Fin 2 → Ω} (hp : auxDef_6742 f p) (i : Fin 2) :
    IsAlgebraic E (p i) := by
  classical
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℂ E).injective
  set A := algebraicClosure E Ω
  have hfix : ∀ σ : Ω ≃ₐ[A] Ω, ∀ e ∈ E, σ e = e := fun σ e he =>
    σ.commutes ⟨e, mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨e, he⟩ : E))⟩
  set S := hfin.toFinset
  have hmaps : ∀ σ : Ω ≃ₐ[A] Ω, ∀ s ∈ S, (fun j => σ (s j)) ∈ S := by
    intro σ s hs
    rw [Set.Finite.mem_toFinset] at hs ⊢
    refine (eval_iff_of_mvpoly_lem_4 _ _).2 fun o => ?_
    have h1 := eval_eq_of_ring_hom_lem_4 (σ : Ω →+* Ω) s (mvpolyOptionDef_5 f o)
    rw [(eval_iff_of_mvpoly_lem_4 _ _).1 hs o, map_zero, eq_of_mvpoly_ring_hom_lem_31, hf _ (hfix σ)] at h1
    simpa using h1.symm
  set Q : Polynomial Ω := ∏ s ∈ S, (Polynomial.X - Polynomial.C (s i))
  have h_step_55212 : ∀ σ : Ω ≃ₐ[A] Ω, Q.map (σ : Ω →+* Ω) = Q := by
    intro σ
    have hinj : Function.Injective fun s : Fin 2 → Ω => fun j => σ (s j) := fun s t h =>
      funext fun j => σ.injective (congrFun h j)
    have himage : S.image (fun s : Fin 2 → Ω => fun j => σ (s j)) = S :=
      Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 (hmaps σ))
        (Finset.card_image_of_injective _ hinj).ge
    simp only [Q, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    conv_rhs => rw [← himage]
    rw [Finset.prod_image fun s _ t _ h => hinj h]
    rfl
  have hcoeff : ∀ n, Q.coeff n ∈ A := fun n =>
    (hSub E Ω A A).2 inferInstance _ fun σ => by
      have := congrArg (fun P => Polynomial.coeff P n) (h_step_55212 σ)
      simpa [Polynomial.coeff_map] using this
  obtain ⟨Q', hQ'⟩ : Q ∈ Polynomial.lifts (algebraMap A Ω) :=
    (Polynomial.lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, hcoeff n⟩, rfl⟩
  rw [Polynomial.coe_mapRingHom] at hQ'
  have h_step_17208 : Q ≠ 0 :=
    (Polynomial.monic_prod_of_monic _ _ fun s _ => Polynomial.monic_X_sub_C (s i)).ne_zero
  have hpS : p ∈ S := (Set.Finite.mem_toFinset _).2 hp
  have hA : IsAlgebraic A (p i) := by
    refine ⟨Q', fun h => h_step_17208 (by rw [← hQ', h, Polynomial.map_zero]), ?_⟩
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hQ', Polynomial.eval_prod]
    exact Finset.prod_eq_zero hpS (by simp)
  exact hA.restrictScalars (R := E)

theorem of_intermediate_field_complex_lem_4 {Ω : Type} [Field Ω] [Algebra ℂ Ω] (E : IntermediateField ℂ Ω)
    (T : Set Ω) (hT : ∀ t ∈ T, IsAlgebraic E t)
    (hL : Algebra.IsAlgebraic (IntermediateField.adjoin ℂ T) Ω) : Algebra.IsAlgebraic E Ω := by
  set A := algebraicClosure E Ω
  set L := IntermediateField.adjoin ℂ T
  have h_step_32148 : ∀ l ∈ L, l ∈ A := by
    have : L ≤ A.restrictScalars ℂ :=
      IntermediateField.adjoin_le_iff.2 fun t ht => mem_algebraicClosure_iff.2 (hT t ht)
    exact fun l hl => this hl
  let ι : L →+* A :=
    { toFun := fun l => ⟨l, h_step_32148 l.1 l.2⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  refine ⟨fun ω => ?_⟩
  obtain ⟨q, aux_sym_2439, h_step_44717⟩ := hL.isAlgebraic ω
  have hA : IsAlgebraic A ω := by
    refine ⟨q.map ι, (Polynomial.map_ne_zero_iff ι.injective).2 aux_sym_2439, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact h_step_44717
  exact hA.restrictScalars (R := E)

abbrev auxDef_13443 (a b : ℕ) (Z : Finset (Fin 2 → ℂ)) : Type := ↥(aux_sym_277 a b) ⊕ (↥Z × Fin 2)

abbrev AuxNs401 (Z : Finset (Fin 2 → ℂ)) : Type := ↥Z × Option (Fin 2)

def auxDef_11681 (a b : ℕ) (Z : Finset (Fin 2 → ℂ)) (p : ℕ × ℕ) : MvPolynomial (auxDef_13443 a b Z) ℂ :=
  if h : p ∈ aux_sym_277 a b then X (Sum.inl ⟨p, h⟩) else 0

def aux_sym_4716 (a b : ℕ) (Z : Finset (Fin 2 → ℂ)) (l : AuxNs401 Z) : MvPolynomial (auxDef_13443 a b Z) ℂ :=
  eval (fun i => X (Sum.inr (l.1, i))) (mvpolyOptionDef_5 (mvpolySumDef_46 a b (auxDef_11681 a b Z)) l.2)

def auxDef_14064 (a b : ℕ) (c : ℕ × ℕ → ℂ) (Z : Finset (Fin 2 → ℂ)) : auxDef_13443 a b Z → ℂ :=
  Sum.elim (fun p => c p.1) (fun aux_sym_2279 => aux_sym_2279.1.1 aux_sym_2279.2)

theorem eval_eq_of_mvpoly_ring_hom_lem_7 {a b : ℕ} {Z : Finset (Fin 2 → ℂ)} {S : Type*} [CommRing S]
    (φ : MvPolynomial (auxDef_13443 a b Z) ℂ →+* S) (l : AuxNs401 Z) :
    φ (aux_sym_4716 a b Z l) = eval (fun i => φ (X (Sum.inr (l.1, i))))
      (mvpolyOptionDef_5 (mvpolySumDef_46 a b fun p => φ (auxDef_11681 a b Z p)) l.2) := by
  rw [aux_sym_4716, eval_eq_of_ring_hom_lem_4, eq_of_mvpoly_ring_hom_lem_31, eq_of_ring_hom_lem_419]

theorem aux_mem_lem_293 {a b : ℕ} (ha : 2 ≤ a) : (b, 0) ∈ aux_sym_277 a b := by
  simp [aux_sym_277]
  omega

end IntermediateFieldMvpolyNs56

open IntermediateFieldMvpolyNs56 MvPolynomial in
theorem aux_lem_15753 : auxDef_1829 := by
  classical
  intro h_step_48028 h_step_53067 h_step_36498 hPG hSub g a b ha hb hab hg
  obtain ⟨hcard, c₀, Z, hc₀, aux_sym_5944, h_step_4902⟩ := h_step_48028 a b ha hb hab
  obtain ⟨Z', h_step_31142, h_step_53249⟩ :=
    Finset.exists_subset_card_eq (s := Z) (n := (a - 1) * (b - 1) / 2 - g) (by omega)
  have hp₀ : ∀ l, eval (auxDef_14064 a b c₀ Z') (aux_sym_4716 a b Z' l) = 0 := by
    rintro ⟨z, o⟩
    have h1 := (eval_iff_of_mvpoly_lem_4 _ _).1 (h_step_4902 z (h_step_31142 z.2)) o
    rw [eval_eq_of_mvpoly_ring_hom_lem_7, aux_eq_lem_2379 a b (c' := c₀) fun p hp => by
      simp [auxDef_11681, hp, auxDef_14064]]
    simp only [eval_X, auxDef_14064, Sum.elim_inr]
    exact h1
  obtain ⟨Ω, _, _, _, x, s, hx, hgen, halg, aux_sym_6778, h_step_7273⟩ :=
    h_step_53067 (auxDef_13443 a b Z') (AuxNs401 Z') (aux_sym_4716 a b Z') (auxDef_14064 a b c₀ Z') hp₀
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℂ Ω).injective
  set c : ℕ × ℕ → Ω := fun p => if h : p ∈ aux_sym_277 a b then x (Sum.inl ⟨p, h⟩) else 0
  have hc : ∀ p, aeval x (auxDef_11681 a b Z' p) = c p := by
    intro p
    by_cases h : p ∈ aux_sym_277 a b <;> simp [auxDef_11681, c, h]
  set q : ↥Z' → Fin 2 → Ω := fun z i => x (Sum.inr (z, i))
  have h_step_29503 : ∀ z, auxDef_6742 (aux_sym_3472 a b c) (q z) := by
    intro z
    refine (eval_iff_of_mvpoly_lem_4 _ _).2 fun o => ?_
    have h1 := eval_eq_of_mvpoly_ring_hom_lem_7 (aeval x).toRingHom (z, o)
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, hc, hx] at h1
    exact h1.symm
  have hq : Function.Injective q := by
    intro z z' h
    refine Subtype.ext (funext fun i => ?_)
    have h1 := hgen (X (Sum.inr (z, i)) - X (Sum.inr (z', i))) (by
      simpa [sub_eq_zero, q] using congrFun h i)
    simpa [auxDef_14064, sub_eq_zero] using h1
  have h_step_4310 : c (b, 0) ≠ 0 := by
    intro h0
    have h1 := hgen (X (Sum.inl ⟨(b, 0), aux_mem_lem_293 ha⟩)) (by simpa [c, aux_mem_lem_293 ha] using h0)
    exact hc₀ (by simpa [auxDef_14064] using h1)
  obtain ⟨F, _, _, _, aux_sym_10451, aux_sym_7006, P, hP⟩ := h_step_36498 Ω a b c ha hb hab h_step_4310
  have h_step_38034 := hPG Ω F a b c aux_sym_10451 aux_sym_7006 P ha hb hab hP (Finset.univ.image q) (by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨z, rfl⟩
    exact h_step_29503 z)
  rw [Finset.card_image_of_injective _ hq, Finset.card_univ, Fintype.card_coe] at h_step_38034
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin,
    Fintype.card_option] at h_step_7273
  set E := IntermediateField.adjoin ℂ (c '' aux_sym_277 a b)
  have h_step_34580 : ∀ p ∈ aux_sym_277 a b, c p ∈ E := fun p hp => IntermediateField.subset_adjoin _ _ ⟨p, hp, rfl⟩
  have hfin := of_coprime_lem_4 hPG ha hb hab hP
  have hT : ∀ t ∈ Set.range x, IsAlgebraic E t := by
    rintro _ ⟨j | ⟨z, i⟩, rfl⟩
    · have h1 : x (Sum.inl j) = c j.1 := by simp [c, j.2]
      rw [h1]
      exact isAlgebraic_algebraMap (⟨c j.1, h_step_34580 j.1 j.2⟩ : E)
    · refine of_intermediate_field_mvpoly_lem hSub E (aux_sym_3472 a b c) (fun σ hσ => ?_) hfin (h_step_29503 z) i
      rw [aux_eq_lem_5278, eq_of_ring_hom_lem_419]
      exact aux_eq_lem_2379 a b fun p hp => hσ _ (h_step_34580 p hp)
  refine ⟨Ω, F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, c, aux_sym_10451, aux_sym_7006,
    P, s, hP, ?_, aux_sym_6778, ?_, of_intermediate_field_complex_lem_4 E _ hT halg⟩
  · generalize (a - 1) * (b - 1) = N at *
    omega
  · generalize (a - 1) * (b - 1) = N at *
    omega

end aux_sym_5167.AuxNs6291.AuxNs4657
