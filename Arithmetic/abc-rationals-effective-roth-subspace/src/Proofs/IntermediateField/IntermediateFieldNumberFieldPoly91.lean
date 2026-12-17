import Proofs.General.AuxLemmas1318

section

noncomputable section
namespace aux_sym_4781.aux_sym_2335.AuxNs6373.AuxNs5796
open aux_sym_5167 aux_sym_5167.AuxNs105 aux_sym_5167.AuxNs105.AuxNs3439 aux_sym_5167.AuxNs105.AuxNs3439.AuxNs219 NumberField Module IntermediateField
  Polynomial AuxNs5023

variable {K : Type} [Field K] [Algebra K (AlgebraicClosure ℚ)] {l : ℕ} {z : K}
  {θ : AlgebraicClosure ℚ}

theorem aux_lem_26676 (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) : IsIntegral K θ :=
  IsIntegral.of_pow hl (h ▸ isIntegral_algebraMap)

theorem finrank_le_lem_46 (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) : finrank K K⟮θ⟯ ≤ l := by
  rw [adjoin.finrank (aux_lem_26676 hl h)]
  have hd := minpoly.degree_le_of_ne_zero (A := K) θ (X_pow_sub_C_ne_zero hl z)
    (by simp [h])
  have := Polynomial.natDegree_le_natDegree hd
  rwa [natDegree_X_pow_sub_C] at this

theorem aux_lem_497 (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) :
    FiniteDimensional K K⟮θ⟯ :=
  adjoin.finiteDimensional (aux_lem_26676 hl h)

theorem aux_eq_lem_24 (θ : AlgebraicClosure ℚ) : K⟮AdjoinSimple.gen K θ⟯ = ⊤ := by
  have aux_sym_5060 : (K⟮AdjoinSimple.gen K θ⟯).map (K⟮θ⟯).val = K⟮θ⟯ := by
    rw [adjoin_map, Set.image_singleton]
    rfl
  refine eq_top_iff.2 fun x _ => ?_
  have hx : (x : AlgebraicClosure ℚ) ∈ (K⟮AdjoinSimple.gen K θ⟯).map (K⟮θ⟯).val := by
    rw [aux_sym_5060]
    exact x.2
  obtain ⟨y, hy, hyx⟩ := hx
  rwa [show y = x from Subtype.ext hyx] at hy

variable [NumberField K]

theorem number_field_lem_2 (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) : NumberField K⟮θ⟯ :=
  have := aux_lem_497 hl h
  NumberField.of_module_finite K _

variable [IsScalarTower ℚ K (AlgebraicClosure ℚ)]

def intermediateFieldRingHomDef_2 (E : IntermediateField K (AlgebraicClosure ℚ)) :
    E ≃+* E.restrictScalars ℚ where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem of_alg_hom_lem_200 (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) :
    FiniteDimensional ℚ ((K⟮θ⟯).restrictScalars ℚ) :=
  have := number_field_lem_2 hl h
  (NumberField.of_ringEquiv _ _ (intermediateFieldRingHomDef_2 K⟮θ⟯)).to_finiteDimensional

def aux_sym_10833 (hl : 0 < l) (z : K) (h : θ ^ l = algebraMap K _ z) : SubfieldsInternal :=
  ⟨(K⟮θ⟯).restrictScalars ℚ, of_alg_hom_lem_200 hl h⟩

def algHomDef_71 (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) : K⟮θ⟯ ≃ₐ[ℚ] (aux_sym_10833 hl z h).1 :=
  AlgEquiv.ofRingEquiv (f := intermediateFieldRingHomDef_2 K⟮θ⟯) fun x => by
    rw [eq_ratCast (algebraMap ℚ _), eq_ratCast (algebraMap ℚ _)]
    exact map_ratCast _ x

theorem eq_of_number_field_alg_hom_lem_6 (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) [NumberField K⟮θ⟯] :
    discr (aux_sym_10833 hl z h).1 = discr K⟮θ⟯ :=
  (discr_eq_discr_of_algEquiv _ (algHomDef_71 hl h)).symm

theorem prime_of_alg_hom_lem_3 (root : AuxNs2405.AuxNs247.AuxNs3424) (hl : 0 < l) {m : ℕ}
    (hz : z ≠ 0) (hout : AuxNs2405.AuxNs247.numberFieldDef_184 m l z)
    (hD : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K → p ∣ m) (h : θ ^ l = algebraMap K _ z) :
    ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr (aux_sym_10833 hl z h).1 → p ∣ l * m := by
  intro p hp hpd
  have := number_field_lem_2 hl h
  rw [eq_of_number_field_alg_hom_lem_6 hl h] at hpd
  rcases root K K⟮θ⟯ m l p z (AdjoinSimple.gen K θ) hz (Subtype.ext h)
      (aux_eq_lem_24 θ) hout hp hpd
    with h1 | h1
  · exact h1
  · exact Dvd.dvd.mul_left (hD p hp h1) l

open Classical in
theorem aux_le_lem_10039 (roots : AuxNs2405.AuxNs247.AuxNs1854) {ι : Type} [Fintype ι]
    (hl : 0 < l) {z : ι → K} (hz : ∀ i, z i ≠ 0)
    (hdist : ∀ i j, (∃ y : K, z i = z j * y ^ l) → i = j)
    {θ : ι → AlgebraicClosure ℚ}
    (hθ : ∀ i, θ i ^ l = algebraMap K _ (z i)) (i₀ : ι) :
    (Finset.univ.filter fun i => aux_sym_10833 hl (z i) (hθ i) = aux_sym_10833 hl (z i₀) (hθ i₀)).card ≤
        l ^ l := by
  set s := Finset.univ.filter fun i => aux_sym_10833 hl (z i) (hθ i) = aux_sym_10833 hl (z i₀) (hθ i₀)
  have := aux_lem_497 hl (hθ i₀)
  have hmem : ∀ i ∈ s, θ i ∈ K⟮θ i₀⟯ := fun i hi => by
    have h1 : K⟮θ i⟯ = K⟮θ i₀⟯ :=
      restrictScalars_injective ℚ (congrArg Subtype.val (Finset.mem_filter.1 hi).2)
    exact h1 ▸ mem_adjoin_simple_self K (θ i)
  have aux_sym_8036 : ∀ i, θ i ≠ 0 := fun i h0 => hz i ((algebraMap K (AlgebraicClosure ℚ)).injective
    (by rw [← hθ i, h0, zero_pow hl.ne', map_zero]))
  let θ' : s → K⟮θ i₀⟯ := fun i => ⟨θ i, hmem i i.2⟩
  have hcard := roots K K⟮θ i₀⟯ s l θ' hl
    (fun i => ⟨fun h0 => aux_sym_8036 i (congrArg Subtype.val h0), z i, Subtype.ext (hθ i).symm⟩)
    (fun i j ⟨y, hy⟩ => Subtype.ext (hdist i j ⟨y, (algebraMap K (AlgebraicClosure ℚ)).injective (by
      have h2 : algebraMap K (AlgebraicClosure ℚ) y = θ i / θ j := congrArg Subtype.val hy
      rw [map_mul, map_pow, h2, ← hθ i, ← hθ j, div_pow]
      field_simp [pow_ne_zero l (aux_sym_8036 j)])⟩))
  calc s.card = Fintype.card s := (Fintype.card_coe s).symm
    _ ≤ l ^ finrank K K⟮θ i₀⟯ := hcard
    _ ≤ l ^ l := Nat.pow_le_pow_right hl (finrank_le_lem_46 hl (hθ i₀))

theorem finrank_eq_of_alg_hom_lem_4 (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) :
    finrank ℚ (aux_sym_10833 hl z h).1 = finrank ℚ K * finrank K K⟮θ⟯ := by
  have := aux_lem_497 hl h
  rw [← (algHomDef_71 hl h).toLinearEquiv.finrank_eq, ← Module.finrank_mul_finrank ℚ K K⟮θ⟯]

theorem aux_le_lem_10544 {l : ℝ} (hl : 1 ≤ l) (g : ℕ) : l ^ (1 / (g + 1 : ℝ)) ≤ l := by
  calc l ^ (1 / (g + 1 : ℝ)) ≤ l ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hl
            (div_le_one_of_le₀ (by linarith [g.cast_nonneg (α := ℝ)])
          (by positivity))
    _ = l := Real.rpow_one l

end aux_sym_4781.aux_sym_2335.AuxNs6373.AuxNs5796

namespace aux_sym_4781.aux_sym_2335.AuxNs6373
open aux_sym_5167 aux_sym_5167.AuxNs105 aux_sym_5167.AuxNs105.AuxNs3439 aux_sym_5167.AuxNs105.AuxNs3439.AuxNs219 NumberField Module AuxNs5023
  AuxNs5796

theorem aux_lem_31081 : auxDef_5083 := by
  intro C root roots aux_sym_4975 d l g hl K ι _ _ _ m z hd hm hD hz hdist
  classical
  have := NumberField.isAlgebraic K
  let τ : K →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let _ : Algebra K (AlgebraicClosure ℚ) := τ.toRingHom.toAlgebra
  have : IsScalarTower ℚ K (AlgebraicClosure ℚ) :=
      IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  choose θ hθ using fun i => IsAlgClosed.exists_pow_nat_eq
      (algebraMap K (AlgebraicClosure ℚ) (z i)) hl
  have h_step_21006 : 0 < d := hd ▸ Module.finrank_pos
  set ε : ℝ := 1 / (g + 1 : ℝ)
  let Φ : ι → SubfieldsInternal := fun i => AuxNs5796.aux_sym_10833 hl (z i) (hθ i)
  let T := Finset.univ.image Φ
  have h_step_23817 : ∀ b ∈ T, (Finset.univ.filter fun i => Φ i = b).card ≤ l ^ l := fun b hb => by
    obtain ⟨i₀, -, rfl⟩ := Finset.mem_image.1 hb
    exact AuxNs5796.aux_le_lem_10039 roots hl (fun i => (hz i).1) hdist hθ i₀
  have hcard : Fintype.card ι ≤ T.card * l ^ l := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_image Φ Finset.univ]
    exact Finset.sum_le_card_nsmul _ _ _ h_step_23817
  have aux_sym_8921 : ∀ F ∈ T, ∃ j ≤ l, finrank ℚ F.1 = d * j := fun F hF => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hF
    exact ⟨_, AuxNs5796.finrank_le_lem_46 hl (hθ i),
        by rw [AuxNs5796.finrank_eq_of_alg_hom_lem_4 hl (hθ i), hd]⟩
  have hsub : ∀ j, ((T.filter fun F : SubfieldsInternal => finrank ℚ F.1 / d = j).card : ℝ) ≤
      C (d * j) g * ((l * m : ℕ) : ℝ) ^ ε := by
    intro j
    obtain ⟨hfin, hle⟩ := aux_sym_4975 (d * j) g (l * m) (Nat.mul_pos hl hm)
    refine le_trans ?_ hle
    rw [← Set.ncard_coe_finset]
    refine Nat.cast_le.2 (Set.ncard_le_ncard (fun F hF => ?_) hfin)
    obtain ⟨h_step_33908, h_step_28428⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hF)
    refine ⟨?_, ?_⟩
    · obtain ⟨k, -, hk⟩ := aux_sym_8921 F h_step_33908
      rw [hk, Nat.mul_div_cancel_left _ h_step_21006] at h_step_28428
      rw [hk, h_step_28428]
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h_step_33908
      exact AuxNs5796.prime_of_alg_hom_lem_3 root hl (hz i).1 (hz i).2 hD (hθ i)
  have hmaps : (T : Set SubfieldsInternal).MapsTo (fun F : SubfieldsInternal => finrank ℚ F.1 / d)
      (Finset.range (l + 1)) := by
    intro F hF
    obtain ⟨k, hk, h_step_34492⟩ := aux_sym_8921 F (Finset.mem_coe.1 hF)
    simp only [Finset.coe_range, Set.mem_Iio]
    rw [h_step_34492, Nat.mul_div_cancel_left _ h_step_21006]
    omega
  have hT : (T.card : ℝ) ≤ ∑ j ∈ Finset.range (l + 1), C (d * j) g * ((l * m : ℕ) : ℝ) ^ ε := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
    exact Finset.sum_le_sum fun j _ => hsub j
  have aux_sym_2961 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have h_step_45344 : (l : ℝ) ^ ε ≤ l := AuxNs5796.aux_le_lem_10544 aux_sym_2961 g
  have h1 : (Fintype.card ι : ℝ) ≤ (T.card : ℝ) * (l : ℝ) ^ l := by exact_mod_cast hcard
  calc (Fintype.card ι : ℝ) ≤ (T.card : ℝ) * (l : ℝ) ^ l := h1
    _ ≤ (∑ j ∈ Finset.range (l + 1), C (d * j) g * ((l * m : ℕ) : ℝ) ^ ε) * (l : ℝ) ^ l := by gcongr
    _ = (l : ℝ) ^ l * (l : ℝ) ^ ε * (∑ j ∈ Finset.range (l + 1), (C (d * j) g : ℝ)) *
        (m : ℝ) ^ ε := by
      rw [← Finset.sum_mul, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      ring
    _ ≤ (l : ℝ) ^ l * l * (∑ j ∈ Finset.range (l + 1), (C (d * j) g : ℝ)) * (m : ℝ) ^ ε := by gcongr
    _ = (finsetSumDef_47 C d l g : ℝ) * (m : ℝ) ^ ε := by
      simp [finsetSumDef_47]

end aux_sym_4781.aux_sym_2335.AuxNs6373

end

end
