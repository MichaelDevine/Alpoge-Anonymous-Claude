import Proofs.LaurentSeries.LaurentAlgHomSubalgebraEq
import Proofs.General.AuxDefs45

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs1907

open AuxNs3968.AuxNs4853
open AuxNs3968.AuxNs4853 Set Cone AuxNs3968
open scoped LaurentSeries

namespace AuxNs5343

theorem aux_lem_1249 {K : Type} [Field K] [CharZero K] (O : ValuationSubring K)
    (hq : ∀ c : ℚ, (c : K) ∈ O) (n : ℕ) (hn : n ≠ 0) : IsUnit (n : O) := by
  have hmem : (n : K)⁻¹ ∈ O := by simpa using hq ((n : ℚ)⁻¹)
  refine isUnit_iff_exists_inv.2 ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
  have : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn
  simp [this]

theorem aux_lem_3795 {K : Type} [Field K] [CharZero K] (O : ValuationSubring K)
    (hq : ∀ c : ℚ, (c : K) ∈ O) (n : ℕ) (hn : n ≠ 0) : IsUnit (n : O.toSubring) := by
  have hmem : (n : K)⁻¹ ∈ O.toSubring := by simpa using hq ((n : ℚ)⁻¹)
  refine isUnit_iff_exists_inv.2 ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
  have : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn
  simp [this]

theorem eq_of_ring_hom_lem_345 {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} (D : AuxStruct209 R g) (ρ : R →+* R')
    (j : ℕ) (w : ℤ) : (D.map ρ).c j w = ρ (D.c j w) := by
  simp [AuxStruct209.c, AuxStruct209.map, HahnSeries.map_coeff]

theorem eq_of_ring_hom_lem_424 {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ} (D : aux_sym_126 R g n)
    (ρ : R →+* R') (p : AuxNs73 n) : (D.map ρ).aux_sym_201 p = ρ (D.aux_sym_201 p) := by
  rcases p with p | p
  · exact eq_of_ring_hom_lem_345 D.toAuxStruct209 ρ p.1 p.2
  · rfl

theorem aux_eq_lem_5541 {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R')
    (hρ : Function.Injective ρ) (p : ℕ → R) (y : R⸨X⸩) :
    aux_sym_42 (ρ ∘ p) (y.map ρ) = ρ (aux_sym_42 p y) := by
  unfold aux_sym_42
  have e : (fun l : ℕ => (y.map ρ).coeff (-(l : ℤ)) * (ρ ∘ p) l) =
      fun l : ℕ => ρ (y.coeff (-(l : ℤ)) * p l) := by
    funext l
    simp [HahnSeries.map_coeff]
  rw [e]
  by_cases hf : (Function.support fun l : ℕ => y.coeff (-(l : ℤ)) * p l).Finite
  · exact (map_finsum ρ hf).symm
  · have hs : (Function.support fun l : ℕ => ρ (y.coeff (-(l : ℤ)) * p l)) =
        Function.support fun l : ℕ => y.coeff (-(l : ℤ)) * p l := by
      ext l
      simp only [Function.mem_support, ne_eq]
      exact not_congr (map_eq_zero_iff ρ hρ)
    rw [finsum_of_infinite_support hf, finsum_of_infinite_support (hs ▸ hf), map_zero]

theorem aux_sym_188 (cells : AuxNs3968.AuxNs204.AuxNs66) {K : Type} [Field K] [CharZero K]
    (O : ValuationSubring K) (hq : ∀ c : ℚ, (c : K) ∈ O) {g : ℕ} (hg : 0 < g)
    (D : AuxStruct209 K g) (aux_sym_6589 : D.AuxNs91) (hn : D.AuxNs285)
    (aux_sym_903 : ∀ p ∈ AuxNs3968.aux_sym_8337 g, D.c p.1 p.2 ∈ O) :
    ∃ D₀ : AuxStruct209 O g, D₀.AuxNs91 ∧ D₀.AuxNs285 ∧ D₀.map O.subtype = D := by
  have aux_sym_3246 := (cells.aux_sym_10313.generate K O.toSubring g D hg
    (aux_lem_3795 O hq _ (Nat.factorial_ne_zero _)) aux_sym_6589).2 hn aux_sym_903
  obtain ⟨D₀, h1, h2, h3, -⟩ :=
    (cells.aux_sym_10313.aux_sym_9134 K g D aux_sym_6589).2.2.2.2.2.2 O O.subtype O.subtype_injective
    (fun j w => ⟨⟨_, aux_sym_3246 j w⟩, rfl⟩)
  exact ⟨D₀, h1, h3 hn, h2⟩

end AuxNs5343

theorem AuxNs5343 : auxDef_8320 := by
  intro aux_sym_7778 g n S₀ Q co cell hg hD K _ _ r M M' aux_sym_4336 aux_sym_2202 aux_sym_8119 O ev h_step_12597 h_step_52168
  obtain ⟨z, hz, h_step_27609, l, hl⟩ := h_step_52168
  obtain ⟨b, D, h_step_2799, aux_sym_8282⟩ := (hD.aux_sym_4531 K M aux_sym_4336 z).1 hz
  obtain ⟨⟨⟨-, -, h_step_45334, -⟩, h_step_30864, -⟩, h_step_38058, Φ, hΦ, -⟩ := h_step_2799
  have hq : ∀ c : ℚ, (c : K) ∈ O := h_step_12597.2.1
  have h_step_1308 : ∀ p ∈ aux_sym_8337 g n, D.aux_sym_201 p ∈ O := by
    intro p hp
    have hp' : p ∈ Set.range co := by rw [hD.box.1]; exact hp
    obtain ⟨q, rfl⟩ := hp'
    have h := h_step_27609 q
    rw [← aux_sym_8282] at h
    exact h
  have aux_sym_903 : ∀ p ∈ AuxNs3968.aux_sym_8337 g, D.c p.1 p.2 ∈ O := fun p hp =>
    h_step_1308 (Sum.inl p) (Finset.inl_mem_disjSum.2 hp)
  obtain ⟨D₀, aux_sym_10642, aux_sym_1930, aux_sym_5060⟩ :=
    AuxNs5343.aux_sym_188 aux_sym_7778.cells O hq hg D.toAuxStruct209 h_step_38058.1 h_step_30864 aux_sym_903
  have aux_sym_3246 : ∀ j w, D.c j w ∈ O := by
    intro j w
    rw [← aux_sym_5060, AuxNs5343.eq_of_ring_hom_lem_345]
    exact (D₀.c j w).2
  have aux_sym_1515 : ∀ i j, D.val i j ∈ O := by
    intro i j
    have aux_sym_7039 := aux_sym_7778.aux_sym_2087 K g D.toAuxStruct209 h_step_38058.1
    refine (aux_sym_7039.2 (D.val i) (h_step_38058.2 i)).2.2.2.1 O.toSubring aux_sym_3246 ?_ j
    intro j' hj'
    exact h_step_1308 (Sum.inr (i, j')) (Finset.inr_mem_disjSum.2 (Finset.mem_product.2
      ⟨Finset.mem_univ _, Finset.mem_Icc.2 hj'⟩))
  obtain ⟨aux_sym_7604, h_step_12989⟩ := D
  simp only at aux_sym_5060 aux_sym_1515 h_step_45334 h_step_30864 h_step_38058 aux_sym_8282 hΦ h_step_1308
  subst aux_sym_5060
  let D₁ : aux_sym_126 O g n := ⟨D₀, fun i j => ⟨h_step_12989 i j, aux_sym_1515 i j⟩⟩
  have hD1 : D₁.map O.subtype = ⟨D₀.map O.subtype, h_step_12989⟩ := rfl
  have h_step_10108 : ∀ i, aux_decl_954 D₀ (D₁.val i) := by
    intro i
    obtain ⟨h0, aux_sym_3898, hmul⟩ := h_step_38058.2 i
    refine ⟨Subtype.ext h0, fun j hj => Subtype.ext (aux_sym_3898 j hj), fun a b => ?_⟩
    apply O.subtype_injective
    have e := AuxNs5343.aux_eq_lem_5541 O.subtype O.subtype_injective (D₁.val i)
      (D₀.f a * D₀.f b)
    have hm : (D₀.f a * D₀.f b).map O.subtype =
        (D₀.map O.subtype).f a * (D₀.map O.subtype).f b := by
      exact HahnSeries.map_mul (O.subtype.toNonUnitalRingHom) (x := D₀.f a) (y := D₀.f b)
    rw [hm] at e
    rw [← e, map_mul]
    exact hmul a b
  have hv1 : D₁.AuxNs91 := ⟨aux_sym_10642, h_step_10108⟩
  refine ⟨D₁, Φ, hv1, aux_sym_1930, hΦ, ?_⟩
  have hdisc := hD.discr O D₁ z.1
    (AuxNs5343.aux_lem_1249 O hq _ (Nat.factorial_ne_zero _)) hv1 aux_sym_1930 h_step_45334
  apply (hdisc ℂ ev).1
  refine ⟨l, ?_⟩
  have hcoe : ((MvPolynomial.aeval (D₁.aux_sym_201 ∘ co) (Q.δ z.1 l) : O) : K) =
      MvPolynomial.aeval z.2 (Q.δ z.1 l) := by
    have h := MvPolynomial.comp_aeval_apply (D₁.aux_sym_201 ∘ co) O.subtype.toIntAlgHom (Q.δ z.1 l)
    have e : (fun i => O.subtype.toIntAlgHom ((D₁.aux_sym_201 ∘ co) i)) =
        (D₁.map O.subtype).aux_sym_201 ∘ co := by
      funext i
      simp [AuxNs5343.eq_of_ring_hom_lem_424]
    rw [e, hD1, aux_sym_8282] at h
    rw [← h]
    rfl
  have hunit : IsUnit (MvPolynomial.aeval (D₁.aux_sym_201 ∘ co) (Q.δ z.1 l) : O) :=
    (O.valuation_eq_one_iff _).2 (by rw [hcoe]; exact hl)
  exact (hunit.map ev).ne_zero

end aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs1907
