import Proofs.CoreArithmetic.CoreArithmeticNs3692CoreArithmeticEq

section

noncomputable section
namespace ExplicitBounds.CountingFieldsBounds.CoreArithmeticNs3692.ArtinGaloisNs2664
open Arithmetic2 Arithmetic2.Variants Arithmetic2.Variants.ExplicitInequalities Arithmetic2.Variants.ExplicitInequalities.Torsion2 NumberField Module IntermediateField
  Polynomial CountingFields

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

theorem discr_prime_dvd_lem (root : ArtinGaloisNs1054.ArtinGaloisNs48.ArtinGaloisNs1518) (hl : 0 < l) {m : ℕ}
    (hz : z ≠ 0) (hout : ArtinGaloisNs1054.ArtinGaloisNs48.IsPrimeSpectrumIdealValExistsPred2 m l z)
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
theorem ncard_abs_le_lem_64 (roots : ArtinGaloisNs1054.ArtinGaloisNs48.ArtinGaloisNs770) {ι : Type} [Fintype ι]
    (hl : 0 < l) {z : ι → K} (hz : ∀ i, z i ≠ 0)
    (hdist : ∀ i j, (∃ y : K, z i = z j * y ^ l) → i = j)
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

theorem finrank_eq_lem_64 (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) :
    finrank ℚ (IsArtinGaloisLtPred100 hl z h).1 = finrank ℚ K * finrank K K⟮θ⟯ := by
  have := artin_galois_finite_lem hl h
  rw [← (artinGaloisDef_452 hl h).toLinearEquiv.finrank_eq, ← Module.finrank_mul_finrank ℚ K K⟮θ⟯]

theorem artin_galois_le_lem_3738 {l : ℝ} (hl : 1 ≤ l) (g : ℕ) : l ^ (1 / (g + 1 : ℝ)) ≤ l := by
  calc l ^ (1 / (g + 1 : ℝ)) ≤ l ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hl
            (div_le_one_of_le₀ (by linarith [g.cast_nonneg (α := ℝ)])
          (by positivity))
    _ = l := Real.rpow_one l

end ExplicitBounds.CountingFieldsBounds.CoreArithmeticNs3692.ArtinGaloisNs2664

namespace ExplicitBounds.CountingFieldsBounds.CoreArithmeticNs3692
open Arithmetic2 Arithmetic2.Variants Arithmetic2.Variants.ExplicitInequalities Arithmetic2.Variants.ExplicitInequalities.Torsion2 NumberField Module CountingFields
  ArtinGaloisNs2664

theorem artin_galois_eq_lem_9856 : IsCoreArithmeticEqPred1064 := by
  intro C root roots core_arithmetic_eq_lem_11162 d l g hl K ι _ _ _ m z hd hm hD hz hdist
  classical
  have := NumberField.isAlgebraic K
  let τ : K →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let _ : Algebra K (AlgebraicClosure ℚ) := τ.toRingHom.toAlgebra
  have : IsScalarTower ℚ K (AlgebraicClosure ℚ) :=
      IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  choose θ hθ using fun i => IsAlgClosed.exists_pow_nat_eq
      (algebraMap K (AlgebraicClosure ℚ) (z i)) hl
  have h_lt_hyp_842 : 0 < d := hd ▸ Module.finrank_pos
  set ε : ℝ := 1 / (g + 1 : ℝ)
  let Φ : ι → Subfields := fun i => ArtinGaloisNs2664.IsArtinGaloisLtPred100 hl (z i) (hθ i)
  let T := Finset.univ.image Φ
  have h_step_hyp_26934 : ∀ b ∈ T, (Finset.univ.filter fun i => Φ i = b).card ≤ l ^ l := fun b hb => by
    obtain ⟨i₀, -, rfl⟩ := Finset.mem_image.1 hb
    exact ArtinGaloisNs2664.ncard_abs_le_lem_64 roots hl (fun i => (hz i).1) hdist hθ i₀
  have hcard : Fintype.card ι ≤ T.card * l ^ l := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_image Φ Finset.univ]
    exact Finset.sum_le_card_nsmul _ _ _ h_step_hyp_26934
  have IsPolyCoeffNatDegLePred6 : ∀ F ∈ T, ∃ j ≤ l, finrank ℚ F.1 = d * j := fun F hF => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hF
    exact ⟨_, ArtinGaloisNs2664.finrank_card_le_of_poly_nat_deg_lem hl (hθ i),
        by rw [ArtinGaloisNs2664.finrank_eq_lem_64 hl (hθ i), hd]⟩
  have hsub : ∀ j, ((T.filter fun F : Subfields => finrank ℚ F.1 / d = j).card : ℝ) ≤
      C (d * j) g * ((l * m : ℕ) : ℝ) ^ ε := by
    intro j
    obtain ⟨hfin, hle⟩ := core_arithmetic_eq_lem_11162 (d * j) g (l * m) (Nat.mul_pos hl hm)
    refine le_trans ?_ hle
    rw [← Set.ncard_coe_finset]
    refine Nat.cast_le.2 (Set.ncard_le_ncard (fun F hF => ?_) hfin)
    obtain ⟨h_le_hyp_9538, h_le_hyp_7938⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hF)
    refine ⟨?_, ?_⟩
    · obtain ⟨k, -, hk⟩ := IsPolyCoeffNatDegLePred6 F h_le_hyp_9538
      rw [hk, Nat.mul_div_cancel_left _ h_lt_hyp_842] at h_le_hyp_7938
      rw [hk, h_le_hyp_7938]
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h_le_hyp_9538
      exact ArtinGaloisNs2664.discr_prime_dvd_lem root hl (hz i).1 (hz i).2 hD (hθ i)
  have hmaps : (T : Set Subfields).MapsTo (fun F : Subfields => finrank ℚ F.1 / d)
      (Finset.range (l + 1)) := by
    intro F hF
    obtain ⟨k, hk, h_irred_hyp_62⟩ := IsPolyCoeffNatDegLePred6 F (Finset.mem_coe.1 hF)
    simp only [Finset.coe_range, Set.mem_Iio]
    rw [h_irred_hyp_62, Nat.mul_div_cancel_left _ h_lt_hyp_842]
    omega
  have hT : (T.card : ℝ) ≤ ∑ j ∈ Finset.range (l + 1), C (d * j) g * ((l * m : ℕ) : ℝ) ^ ε := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
    exact Finset.sum_le_sum fun j _ => hsub j
  have val_fld_1682 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have h_step_hyp_51200 : (l : ℝ) ^ ε ≤ l := ArtinGaloisNs2664.artin_galois_le_lem_3738 val_fld_1682 g
  have h1 : (Fintype.card ι : ℝ) ≤ (T.card : ℝ) * (l : ℝ) ^ l := by exact_mod_cast hcard
  calc (Fintype.card ι : ℝ) ≤ (T.card : ℝ) * (l : ℝ) ^ l := h1
    _ ≤ (∑ j ∈ Finset.range (l + 1), C (d * j) g * ((l * m : ℕ) : ℝ) ^ ε) * (l : ℝ) ^ l := by gcongr
    _ = (l : ℝ) ^ l * (l : ℝ) ^ ε * (∑ j ∈ Finset.range (l + 1), (C (d * j) g : ℝ)) *
        (m : ℝ) ^ ε := by
      rw [← Finset.sum_mul, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      ring
    _ ≤ (l : ℝ) ^ l * l * (∑ j ∈ Finset.range (l + 1), (C (d * j) g : ℝ)) * (m : ℝ) ^ ε := by gcongr
    _ = (sumDef_232 C d l g : ℝ) * (m : ℝ) ^ ε := by
      simp [sumDef_232]

end ExplicitBounds.CountingFieldsBounds.CoreArithmeticNs3692

end

end
