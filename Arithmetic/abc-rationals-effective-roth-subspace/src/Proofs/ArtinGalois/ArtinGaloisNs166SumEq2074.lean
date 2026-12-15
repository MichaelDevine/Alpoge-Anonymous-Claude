import Proofs.ArtinGalois.ArtinGaloisNs48ArtinGalois812

section

noncomputable section
namespace ExplicitBounds.ArtinGaloisNs1054.ArtinGaloisNs48.ArtinGaloisNs166
open CountingFields NumberField Module IntermediateField Polynomial

variable {K : Type} [Field K] [Algebra K (AlgebraicClosure ℚ)] {l : ℕ} {z : K}
  {θ : AlgebraicClosure ℚ}

theorem sum_eq_lem_2074 (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) : IsIntegral K θ :=
  IsIntegral.of_pow hl (h ▸ isIntegral_algebraMap)

theorem finrank_card_le_of_poly_nat_deg_lem (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) : finrank K K⟮θ⟯ ≤ l := by
  rw [adjoin.finrank (sum_eq_lem_2074 hl h)]
  have hd := minpoly.degree_le_of_ne_zero (A := K) θ (X_pow_sub_C_ne_zero hl z)
    (by simp [h])
  have := Polynomial.natDegree_le_natDegree hd
  rwa [natDegree_X_pow_sub_C] at this

theorem artin_galois_finite_lem (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) :
    FiniteDimensional K K⟮θ⟯ :=
  adjoin.finiteDimensional (sum_eq_lem_2074 hl h)

theorem artin_galois_eq_lem_6 (θ : AlgebraicClosure ℚ) : K⟮AdjoinSimple.gen K θ⟯ = ⊤ := by
  have mvpoly_poly_coeff_eq_lem_106 : (K⟮AdjoinSimple.gen K θ⟯).map (K⟮θ⟯).val = K⟮θ⟯ := by
    rw [adjoin_map, Set.image_singleton]
    rfl
  refine eq_top_iff.2 fun x _ => ?_
  have hx : (x : AlgebraicClosure ℚ) ∈ (K⟮AdjoinSimple.gen K θ⟯).map (K⟮θ⟯).val := by
    rw [mvpoly_poly_coeff_eq_lem_106]
    exact x.2
  obtain ⟨y, hy, hyx⟩ := hx
  rwa [show y = x from Subtype.ext hyx] at hy

variable [NumberField K]

theorem artin_galois_prop_lem_548 (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) : NumberField K⟮θ⟯ :=
  have := artin_galois_finite_lem hl h
  NumberField.of_module_finite K _

variable [IsScalarTower ℚ K (AlgebraicClosure ℚ)]

def artinGaloisDef_48 (E : IntermediateField K (AlgebraicClosure ℚ)) :
    E ≃+* E.restrictScalars ℚ where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem artin_galois_finite_lem_80 (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) :
    FiniteDimensional ℚ ((K⟮θ⟯).restrictScalars ℚ) :=
  have := artin_galois_prop_lem_548 hl h
  (NumberField.of_ringEquiv _ _ (artinGaloisDef_48 K⟮θ⟯)).to_finiteDimensional

def IsArtinGaloisLtPred100 (hl : 0 < l) (z : K) (h : θ ^ l = algebraMap K _ z) : Subfields :=
  ⟨(K⟮θ⟯).restrictScalars ℚ, artin_galois_finite_lem_80 hl h⟩

def artinGaloisDef_452 (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) : K⟮θ⟯ ≃ₐ[ℚ] (IsArtinGaloisLtPred100 hl z h).1 :=
  AlgEquiv.ofRingEquiv (f := artinGaloisDef_48 K⟮θ⟯) fun x => by
    rw [eq_ratCast (algebraMap ℚ _), eq_ratCast (algebraMap ℚ _)]
    exact map_ratCast _ x

theorem discr_eq_lem_48 (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) [NumberField K⟮θ⟯] :
    discr (IsArtinGaloisLtPred100 hl z h).1 = discr K⟮θ⟯ :=
  (discr_eq_discr_of_algEquiv _ (artinGaloisDef_452 hl h)).symm

theorem finrank_le_lem_228 (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) :
    finrank ℚ (IsArtinGaloisLtPred100 hl z h).1 ≤ finrank ℚ K * l := by
  have := artin_galois_finite_lem hl h
  rw [← (artinGaloisDef_452 hl h).toLinearEquiv.finrank_eq, ← Module.finrank_mul_finrank ℚ K K⟮θ⟯]
  exact Nat.mul_le_mul_left _ (finrank_card_le_of_poly_nat_deg_lem hl h)

theorem discr_prime_dvd_lem (root : ArtinGaloisNs1518) (hl : 0 < l) {m : ℕ} (hz : z ≠ 0)
    (hout : IsPrimeSpectrumIdealValExistsPred2 m l z)
    (hD : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K → p ∣ m) (h : θ ^ l = algebraMap K _ z) :
    ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr (IsArtinGaloisLtPred100 hl z h).1 → p ∣ l * m := by
  intro p hp hpd
  have := artin_galois_prop_lem_548 hl h
  rw [discr_eq_lem_48 hl h] at hpd
  rcases root K K⟮θ⟯ m l p z (AdjoinSimple.gen K θ) hz (Subtype.ext h)
      (artin_galois_eq_lem_6 θ) hout hp hpd
    with h1 | h1
  · exact h1
  · exact Dvd.dvd.mul_left (hD p hp h1) l

open Classical in
theorem ncard_abs_le_lem_64 (roots : ArtinGaloisNs770) {ι : Type} [Fintype ι] (hl : 0 < l) {z : ι → K}
    (hz : ∀ i, z i ≠ 0) (hdist : ∀ i j, (∃ y : K, z i = z j * y ^ l) → i = j)
    {θ : ι → AlgebraicClosure ℚ}
    (hθ : ∀ i, θ i ^ l = algebraMap K _ (z i)) (i₀ : ι) :
    (Finset.univ.filter fun i => IsArtinGaloisLtPred100 hl (z i) (hθ i) = IsArtinGaloisLtPred100 hl (z i₀) (hθ i₀)).card ≤
        l ^ l := by
  set s := Finset.univ.filter fun i => IsArtinGaloisLtPred100 hl (z i) (hθ i) = IsArtinGaloisLtPred100 hl (z i₀) (hθ i₀)
  have := artin_galois_finite_lem hl (hθ i₀)
  have hmem : ∀ i ∈ s, θ i ∈ K⟮θ i₀⟯ := fun i hi => by
    have h1 : K⟮θ i⟯ = K⟮θ i₀⟯ :=
      restrictScalars_injective ℚ (congrArg Subtype.val (Finset.mem_filter.1 hi).2)
    exact h1 ▸ mem_adjoin_simple_self K (θ i)
  have coeff_ne_zero_of_val_lem : ∀ i, θ i ≠ 0 := fun i h0 => hz i ((algebraMap K (AlgebraicClosure ℚ)).injective
    (by rw [← hθ i, h0, zero_pow hl.ne', map_zero]))
  let θ' : s → K⟮θ i₀⟯ := fun i => ⟨θ i, hmem i i.2⟩
  have hcard := roots K K⟮θ i₀⟯ s l θ' hl
    (fun i => ⟨fun h0 => coeff_ne_zero_of_val_lem i (congrArg Subtype.val h0), z i, Subtype.ext (hθ i).symm⟩)
    (fun i j ⟨y, hy⟩ => Subtype.ext (hdist i j ⟨y, (algebraMap K (AlgebraicClosure ℚ)).injective (by
      have h2 : algebraMap K (AlgebraicClosure ℚ) y = θ i / θ j := congrArg Subtype.val hy
      rw [map_mul, map_pow, h2, ← hθ i, ← hθ j, div_pow]
      field_simp [pow_ne_zero l (coeff_ne_zero_of_val_lem j)])⟩))
  calc s.card = Fintype.card s := (Fintype.card_coe s).symm
    _ ≤ l ^ finrank K K⟮θ i₀⟯ := hcard
    _ ≤ l ^ l := Nat.pow_le_pow_right hl (finrank_card_le_of_poly_nat_deg_lem hl (hθ i₀))

end ExplicitBounds.ArtinGaloisNs1054.ArtinGaloisNs48.ArtinGaloisNs166
