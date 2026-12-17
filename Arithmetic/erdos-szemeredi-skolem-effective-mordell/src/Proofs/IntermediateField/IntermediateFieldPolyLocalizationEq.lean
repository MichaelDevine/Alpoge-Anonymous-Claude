module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace86
public import Proofs.IntermediateField.IntermediateFieldMvpolyPolyExists4
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly116

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open Polynomial IntermediateField aux_sym_5167.aux_sym_9420 aux_sym_5167.V

namespace AuxNs4560

section Point
variable {k F : Type} [Field k] [Field F] (z : AuxStruct13 k F)

theorem aux_sym_12 (u : z.A) : z.val u = z.φ u := by
  simp [AuxStruct13.val]

theorem eq_of_poly_lem_294 (B : z.A[X]) : polyCoeffSumDef_6 z (B.map z.A.subtype) = B.map z.φ := by
  ext j
  simp only [polyCoeffSumDef_6, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', mem_support_iff, coeff_map]
  split_ifs with h
  · exact aux_sym_12 z _
  · have h0 : B.coeff j = 0 := Subtype.val_injective (by simpa using h)
    rw [h0, map_zero]

theorem aux_lem_15903 (T : z.A[X][X]) : spec z (T.map (mapRingHom z.A.subtype)) = T.map (mapRingHom z.φ) := by
  ext1 j
  simp only [spec, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', mem_support_iff, coeff_map,
    coe_mapRingHom]
  split_ifs with h
  · exact eq_of_poly_lem_294 z _
  · have h0 : T.coeff j = 0 := map_injective _ Subtype.val_injective (by simpa using h)
    rw [h0, Polynomial.map_zero]

theorem poly_le_lem_133 (G : k[X][X]) : (spec z G).natDegree ≤ G.natDegree :=
  natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_monomial_le _).trans (le_natDegree_of_mem_supp i hi)

variable {z} {S : Finset k} (hS : ∀ s ∈ S, s ≠ 0) (hA : ∀ s ∈ S, s ∈ z.A) (hinv : ∀ s ∈ S, s⁻¹ ∈ z.A)

include hA in
theorem poly_eq_lem_168 [DecidableEq k] {T : k[X][X]} (hT : AuxNs980.coeffDef_19 T ⊆ S) :
    ∃ T' : z.A[X][X], T'.map (mapRingHom z.A.subtype) = T :=
  AuxNs980.poly_eq_lem_168 _ T fun j i => by
    by_cases h0 : (T.coeff j).coeff i = 0
    · exact ⟨0, by rw [map_zero, h0]⟩
    · exact ⟨⟨_, hA _ (hT (AuxNs980.coeff_mem_lem_20 h0))⟩, rfl⟩

include hA in
theorem aux_lem_477 [DecidableEq k] {p : k[X]} (hp : AuxNs980.coeffDef_19 (C p) ⊆ S) :
    ∃ p' : z.A[X], p'.map z.A.subtype = p := by
  obtain ⟨T, hT⟩ := poly_eq_lem_168 hA hp
  refine ⟨T.coeff 0, ?_⟩
  have := congrArg (fun T => T.coeff 0) hT
  simpa [coeff_map] using this

include hS hinv in
theorem aux_ne_zero_lem_1080 {u : z.A} (hu : (u : k) ∈ S) : z.φ u ≠ 0 := by
  have h1 : u * ⟨_, hinv _ hu⟩ = 1 := Subtype.ext (by simpa using mul_inv_cancel₀ (hS _ hu))
  intro h0
  have := congrArg z.φ h1
  rw [map_mul, h0, zero_mul, map_one] at this
  exact zero_ne_one this

include hS hinv in
theorem ne_zero_of_poly_lem_23 [DecidableEq k] {p : k[X]} {p' : z.A[X]} (h : p'.map z.A.subtype = p) (hp : p ≠ 0)
    (hsub : AuxNs980.coeffDef_19 (C p) ⊆ S) : z.φ p'.leadingCoeff ≠ 0 := by
  apply aux_ne_zero_lem_1080 hS hinv
  have hl : (p'.leadingCoeff : k) = p.leadingCoeff := by
    rw [← h, leadingCoeff_map_of_injective Subtype.val_injective]
    rfl
  rw [hl]
  have hmem := AuxNs980.coeff_mem_lem_20 (P := C p) (j := 0) (i := p.natDegree)
    (by rw [coeff_C_zero]; exact leadingCoeff_ne_zero.mpr hp)
  rw [coeff_C_zero] at hmem
  exact hsub hmem

include hS hinv in
theorem ne_zero_of_poly_lem_21 [DecidableEq k] {T : k[X][X]} {T' : z.A[X][X]}
    (h : T'.map (mapRingHom z.A.subtype) = T) (hT : T ≠ 0) (hsub : AuxNs980.coeffDef_19 T ⊆ S) :
    z.φ T'.leadingCoeff.leadingCoeff ≠ 0 := by
  apply aux_ne_zero_lem_1080 hS hinv
  have hl : (T'.leadingCoeff.leadingCoeff : k) = T.leadingCoeff.leadingCoeff := by
    rw [← h, leadingCoeff_map_of_injective (map_injective _ Subtype.val_injective), coe_mapRingHom,
      leadingCoeff_map_of_injective Subtype.val_injective]
    rfl
  rw [hl]
  exact hsub (AuxNs980.coeff_mem_lem_20 (leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hT)))

end Point

theorem ne_zero_of_poly_ring_hom_lem_5 {R T : Type} [CommRing R] [CommRing T] (f : R →+* T) {p : R[X]}
    (h : f p.leadingCoeff ≠ 0) : p.map f ≠ 0 := fun h0 => h (by rw [leadingCoeff, ← coeff_map, h0, coeff_zero])

theorem mem_of_finset_lem_89 {k F : Type} [Field k] [Field F] [DecidableEq k] {z : AuxStruct13 k F} {S : Finset k}
    (h : auxDef_6647 z (S ∪ S.image (·⁻¹))) : (∀ s ∈ S, s ∈ z.A) ∧ ∀ s ∈ S, s⁻¹ ∈ z.A :=
  ⟨fun s hs => h.1 s (Finset.mem_union_left _ hs),
    fun _ hs => h.1 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs))⟩

theorem aux_lem_6728 {k : Type} [Field k] (G : k[X][X]) (hpos : 0 < G.natDegree)
    (hirr : ¬ Irreducible (G.map (algebraMap k[X] (FractionRing k[X])))) :
    ∃ (A B : k[X][X]) (d : k[X]), d ≠ 0 ∧ 0 < A.natDegree ∧ 0 < B.natDegree ∧ A * B = C d * G := by
  set ψ := algebraMap k[X] (FractionRing k[X]) with hψ
  have hinj : Function.Injective ψ := IsFractionRing.injective _ _
  have hS : ∀ s : FractionRing k[X], ∃ m ∈ nonZeroDivisors k[X], ψ m * s ∈ Set.range ψ := by
    intro s
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors k[X]) s
    exact ⟨b, b.2, a, by rw [mul_comm]; exact hab.symm⟩
  have aux_sym_8921 : (G.map ψ).natDegree = G.natDegree := natDegree_map_eq_of_injective hinj G
  have hunit : ¬ IsUnit (G.map ψ) := fun h => by
    rw [natDegree_eq_zero_of_isUnit h] at aux_sym_8921; omega
  obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b, G.map ψ = a * b ∧ ¬IsUnit a ∧ ¬IsUnit b := by
    rw [irreducible_iff] at hirr; push Not at hirr; exact hirr hunit
  have hP0 : G.map ψ ≠ 0 := fun h => by rw [h, natDegree_zero] at aux_sym_8921; omega
  have ha0 : a ≠ 0 := by rintro rfl; exact hP0 (by rw [hab, zero_mul])
  have aux_sym_989 : b ≠ 0 := by rintro rfl; exact hP0 (by rw [hab, mul_zero])
  obtain ⟨α, hα, hA⟩ := AuxNs2835.mem_of_poly_ring_hom_lem_5 _ _ hS a
  obtain ⟨β, hβ, hB⟩ := AuxNs2835.mem_of_poly_ring_hom_lem_5 _ _ hS b
  obtain ⟨A, hA⟩ := (mem_lifts _).1 hA
  obtain ⟨B, hB⟩ := (mem_lifts _).1 hB
  have h_step_11213 : A.natDegree = a.natDegree := by
    rw [← natDegree_map_eq_of_injective hinj A, hA,
      natDegree_C_mul ((map_ne_zero_iff _ hinj).2 (nonZeroDivisors.ne_zero hα))]
  have h_step_22057 : B.natDegree = b.natDegree := by
    rw [← natDegree_map_eq_of_injective hinj B, hB,
      natDegree_C_mul ((map_ne_zero_iff _ hinj).2 (nonZeroDivisors.ne_zero hβ))]
  refine ⟨A, B, α * β, mul_ne_zero (nonZeroDivisors.ne_zero hα) (nonZeroDivisors.ne_zero hβ),
    h_step_11213 ▸ natDegree_pos_iff_degree_pos.2 (degree_pos_of_ne_zero_of_nonunit ha0 ha),
    h_step_22057 ▸ natDegree_pos_iff_degree_pos.2 (degree_pos_of_ne_zero_of_nonunit aux_sym_989 hb), ?_⟩
  apply map_injective _ hinj
  rw [Polynomial.map_mul, Polynomial.map_mul, hA, hB, Polynomial.map_C, hab, map_mul, C_mul]
  ring

open AuxNs980 in
theorem finset_exists_of_poly_lem {k : Type} [Field k] {G A B : k[X][X]} {d : k[X]} (hd : d ≠ 0) (hA : 0 < A.natDegree)
    (hB : 0 < B.natDegree) (hAB : A * B = C d * G) : ∃ Γ : Finset k, ∀ (F : Type) [Field F] [CharZero F]
      (z : AuxStruct13 k F), auxDef_6647 z Γ → ∀ (K : Type) [Field K] [Algebra F K] (t y : K), AuxNs699 F K →
        ¬ AuxNs6188 (spec z G) t y := by
  classical
  set S := coeffDef_19 A ∪ coeffDef_19 B ∪ coeffDef_19 (C d) ∪ coeffDef_19 G with h_step_25761
  have hS : ∀ s ∈ S, s ≠ 0 := by
    intro s hs
    simp only [h_step_25761, Finset.mem_union] at hs
    rcases hs with ((h | h) | h) | h <;> exact aux_sym_10008 h
  refine ⟨S ∪ S.image (·⁻¹), fun F _ _ z hz K _ _ t y _ hM => ?_⟩
  obtain ⟨h_step_15700, hinv⟩ := mem_of_finset_lem_89 hz
  have hsA : coeffDef_19 A ⊆ S := fun s hs => by simp [h_step_25761, hs]
  have hsB : coeffDef_19 B ⊆ S := fun s hs => by simp [h_step_25761, hs]
  have aux_sym_4289 : coeffDef_19 (C d) ⊆ S := fun s hs => by simp [h_step_25761, hs]
  have hsG : coeffDef_19 G ⊆ S := fun s hs => by simp [h_step_25761, hs]
  obtain ⟨A', hA'⟩ := poly_eq_lem_168 h_step_15700 hsA
  obtain ⟨B', hB'⟩ := poly_eq_lem_168 h_step_15700 hsB
  obtain ⟨d', hd'⟩ := aux_lem_477 h_step_15700 aux_sym_4289
  obtain ⟨G', hG'⟩ := poly_eq_lem_168 h_step_15700 hsG
  have h_step_3465 : Function.Injective (Polynomial.map z.A.subtype) := map_injective _ Subtype.val_injective
  have hinj : Function.Injective (Polynomial.map (mapRingHom z.A.subtype)) := map_injective _ h_step_3465
  have aux_sym_8526 : A' * B' = C d' * G' := hinj (by
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, coe_mapRingHom, hA', hB', hd', hG', hAB])
  rw [← hG', aux_lem_15903] at hM
  have h_step_8017 : A'.natDegree = A.natDegree := by rw [← hA', natDegree_map_eq_of_injective h_step_3465]
  have h_step_33835 : B'.natDegree = B.natDegree := by rw [← hB', natDegree_map_eq_of_injective h_step_3465]
  exact AuxNs2835.of_poly_ring_hom_lem_18 z.φ aux_sym_8526 (h_step_8017 ▸ hA) (h_step_33835 ▸ hB)
    (ne_zero_of_poly_lem_23 hS hinv hd' hd aux_sym_4289)
    (ne_zero_of_poly_lem_21 hS hinv hA' (ne_zero_of_natDegree_gt hA) hsA)
    (ne_zero_of_poly_lem_21 hS hinv hB' (ne_zero_of_natDegree_gt hB) hsB) t y hM

open AuxNs980 in
theorem finset_exists_of_poly_lem_2 {k K : Type} [Field k] [Field K] [Algebra k K] {G : k[X][X]} {t y : K}
    (hM : AuxNs6188 G t y) (hnc : ¬ AuxNs699 k K) : ∃ Γ : Finset k, ∀ (F : Type) [Field F] [CharZero F]
      (z : AuxStruct13 k F), auxDef_6647 z Γ → ∀ (K' : Type) [Field K'] [Algebra F K'] (t' y' : K'), AuxNs699 F K' →
        ¬ AuxNs6188 (spec z G) t' y' := by
  classical
  obtain ⟨x, h_step_10291, h_step_27470⟩ : ∃ x : K, IsAlgebraic k x ∧ ∀ c, algebraMap k K c ≠ x := by
    by_contra hcon
    push Not at hcon
    exact hnc ⟨⟨t, hM.transcendental, aux_lem_142 hM⟩, hcon⟩
  obtain ⟨μ, hμ0, h_step_17567⟩ := h_step_10291
  obtain ⟨P, b, aux_sym_989, hPdeg, hPx⟩ := aux_lem_15144 hM x
  obtain ⟨E, Q, h_step_4308, h_step_4984⟩ := aux_lem_15105 hM (H := aux_sym_5556 μ P b μ.natDegree)
    (by rw [eval_eq_lem_131 μ P b le_rfl hPx, h_step_17567, mul_zero])
  have hPb : ∀ c, P ≠ C (C c * b) := by
    rintro c rfl
    apply h_step_27470 c
    have hb' := aeval_ne_zero_lem_27 hM.transcendental aux_sym_989
    rw [eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, aeval_C] at hPx
    exact mul_right_cancel₀ hb' (hPx.trans (mul_comm _ _))
  obtain ⟨j, i, hw⟩ := poly_ne_zero_lem_29 aux_sym_989 hPb
  set S := coeffDef_19 P ∪ coeffDef_19 (C b) ∪ coeffDef_19 (C μ) ∪ coeffDef_19 (C E) ∪ coeffDef_19 Q ∪ coeffDef_19 G ∪
    {auxDef_11137 P b j i b.natDegree} with h_step_25761
  have hS : ∀ s ∈ S, s ≠ 0 := by
    intro s hs
    simp only [h_step_25761, Finset.mem_union, Finset.mem_singleton] at hs
    rcases hs with (((((h | h) | h) | h) | h) | h) | h
    all_goals first
      | exact aux_sym_10008 h
      | (subst h; exact hw)
  refine ⟨S ∪ S.image (·⁻¹), fun F _ _ z hz K' _ _ t' y' h_step_25907 hM' => ?_⟩
  obtain ⟨h_step_15700, hinv⟩ := mem_of_finset_lem_89 hz
  have hsP : coeffDef_19 P ⊆ S := fun s hs => by simp [h_step_25761, hs]
  have aux_sym_8090 : coeffDef_19 (C b) ⊆ S := fun s hs => by simp [h_step_25761, hs]
  have hsμ : coeffDef_19 (C μ) ⊆ S := fun s hs => by simp [h_step_25761, hs]
  have h_step_2048 : coeffDef_19 (C E) ⊆ S := fun s hs => by simp [h_step_25761, hs]
  have h_step_1917 : coeffDef_19 Q ⊆ S := fun s hs => by simp [h_step_25761, hs]
  have hsG : coeffDef_19 G ⊆ S := fun s hs => by simp [h_step_25761, hs]
  obtain ⟨P', hP'⟩ := poly_eq_lem_168 h_step_15700 hsP
  obtain ⟨Q', hQ'⟩ := poly_eq_lem_168 h_step_15700 h_step_1917
  obtain ⟨G', hG'⟩ := poly_eq_lem_168 h_step_15700 hsG
  obtain ⟨b', hb'⟩ := aux_lem_477 h_step_15700 aux_sym_8090
  obtain ⟨μ', hμ'⟩ := aux_lem_477 h_step_15700 hsμ
  obtain ⟨E', h_step_42058⟩ := aux_lem_477 h_step_15700 h_step_2048
  have h_step_3465 : Function.Injective (Polynomial.map z.A.subtype) := map_injective _ Subtype.val_injective
  have hinj : Function.Injective (Polynomial.map (mapRingHom z.A.subtype)) := map_injective _ h_step_3465
  have aux_sym_8526 : C E' * aux_sym_5556 μ' P' b' μ.natDegree = G' * Q' := by
    apply hinj
    rw [Polynomial.map_mul, Polynomial.map_mul, map_C, eq_of_poly_lem_280, coe_mapRingHom, h_step_42058, hμ', hP', hb', hG', hQ',
      h_step_4984]
  rw [← hG', aux_lem_15903] at hM'
  have h_step_35184 := ne_zero_of_poly_ring_hom_lem_5 _ (ne_zero_of_poly_lem_23 hS hinv h_step_42058 h_step_4308 h_step_2048)
  have h_step_9225 := ne_zero_of_poly_ring_hom_lem_5 _ (ne_zero_of_poly_lem_23 hS hinv hb' aux_sym_989 aux_sym_8090)
  have h_step_10612 := ne_zero_of_poly_ring_hom_lem_5 _ (ne_zero_of_poly_lem_23 hS hinv hμ' hμ0 hsμ)
  have h_step_204 := ne_zero_of_poly_ring_hom_lem_5 _
    (ne_zero_of_poly_lem_21 hS hinv hG' (ne_zero_of_natDegree_gt hM.natDegree_pos) hsG)
  have h_step_53182 : (G'.map (mapRingHom z.φ)).natDegree = G.natDegree := by
    rw [natDegree_map_of_leadingCoeff_ne_zero _ h_step_204, ← hG',
      natDegree_map_eq_of_injective (by rw [coe_mapRingHom]; exact h_step_3465)]
  have h_step_36053 : C (E'.map z.φ) * aux_sym_5556 (μ'.map z.φ) (P'.map (mapRingHom z.φ)) (b'.map z.φ) μ.natDegree =
      G'.map (mapRingHom z.φ) * Q'.map (mapRingHom z.φ) := by
    have := congrArg (Polynomial.map (mapRingHom z.φ)) aux_sym_8526
    rwa [Polynomial.map_mul, Polynomial.map_mul, map_C, eq_of_poly_lem_280, coe_mapRingHom] at this
  have aux_sym_398 := congrArg (fun T => T.eval₂ (aeval t').toRingHom y') h_step_36053
  simp only [eval₂_mul, eval₂_C, hM'.root, zero_mul] at aux_sym_398
  have hbt := aeval_ne_zero_lem_27 hM'.transcendental h_step_9225
  set x' := (P'.map (mapRingHom z.φ)).eval₂ (aeval t').toRingHom y' / aeval t' (b'.map z.φ)
  have hx' : (P'.map (mapRingHom z.φ)).eval₂ (aeval t').toRingHom y' = aeval t' (b'.map z.φ) * x' :=
    (mul_div_cancel₀ _ hbt).symm
  have h_step_2636 : (μ'.map z.φ).natDegree ≤ μ.natDegree :=
    natDegree_map_le.trans (by rw [← hμ', natDegree_map_eq_of_injective Subtype.val_injective])
  rw [eval_eq_lem_131 _ _ _ h_step_2636 hx'] at aux_sym_398
  have aux_sym_5102 : aeval x' (μ'.map z.φ) = 0 := by
    rcases mul_eq_zero.mp aux_sym_398 with h | h
    · exact absurd h (aeval_ne_zero_lem_27 hM'.transcendental h_step_35184)
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h (pow_ne_zero _ hbt)
      · exact h
  obtain ⟨c, hc⟩ := h_step_25907.2 x' ⟨μ'.map z.φ, h_step_10612, aux_sym_5102⟩
  have aux_sym_6647 : P'.map (mapRingHom z.φ) - C (C c * b'.map z.φ) = 0 := by
    apply eq_zero_of_eval_lem_2 hM'
    · calc (P'.map (mapRingHom z.φ) - C (C c * b'.map z.φ)).natDegree
          ≤ max (P'.map (mapRingHom z.φ)).natDegree (C (C c * b'.map z.φ)).natDegree := natDegree_sub_le _ _
        _ = (P'.map (mapRingHom z.φ)).natDegree := by rw [natDegree_C, max_eq_left (Nat.zero_le _)]
        _ ≤ P'.natDegree := natDegree_map_le
        _ = P.natDegree := by rw [← hP', natDegree_map_eq_of_injective h_step_3465]
        _ < G.natDegree := hPdeg
        _ = (G'.map (mapRingHom z.φ)).natDegree := h_step_53182.symm
    · rw [eval₂_sub, eval₂_C, hx', ← hc]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, aeval_C]
      ring
  have hmem : ((auxDef_11137 P' b' j i b.natDegree : z.A) : k) ∈ S := by
    rw [show ((auxDef_11137 P' b' j i b.natDegree : z.A) : k) = z.A.subtype (auxDef_11137 P' b' j i b.natDegree) from rfl,
      ← eq_of_poly_ring_hom_lem_28, hP', hb']
    simp [h_step_25761]
  apply aux_ne_zero_lem_1080 hS hinv hmem
  rw [← eq_of_poly_ring_hom_lem_28, sub_eq_zero.mp aux_sym_6647, eq_zero_of_poly_lem_5]

end AuxNs4560

open AuxNs4560 in
theorem aux_lem_23023 : AuxNs4560 := by
  intro _ k _ _ G
  by_cases hc : ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (t y : K), AuxNs699 k K ∧ AuxNs6188 G t y
  · exact Or.inl hc
  refine Or.inr ?_
  rcases Nat.eq_zero_or_pos G.natDegree with h0 | hpos
  · refine ⟨∅, fun F _ _ z _ K _ _ t y _ hM => ?_⟩
    have := poly_le_lem_133 z G
    have := hM.natDegree_pos
    omega
  by_cases hirr : Irreducible (G.map (algebraMap k[X] (FractionRing k[X])))
  · obtain ⟨K, _, _, t, y, hM⟩ := AuxNs2835.exists_of_poly_localization_lem G hpos hirr
    exact finset_exists_of_poly_lem_2 hM fun hC => hc ⟨K, _, _, t, y, hC, hM⟩
  · obtain ⟨A, B, d, hd, hA, hB, hAB⟩ := aux_lem_6728 G hpos hirr
    exact finset_exists_of_poly_lem hd hA hB hAB

end AuxNs3019.AuxNs6255
