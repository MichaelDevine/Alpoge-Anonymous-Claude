import Proofs.Galois.GaloisIntermediateFieldNumberField39

section

noncomputable section
namespace aux_sym_4781.AuxNs2405.AuxNs247.AuxNs626
open AuxNs5023 NumberField Module IntermediateField Polynomial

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

theorem finrank_le_of_alg_hom_lem_2 (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) :
    finrank ℚ (aux_sym_10833 hl z h).1 ≤ finrank ℚ K * l := by
  have := aux_lem_497 hl h
  rw [← (algHomDef_71 hl h).toLinearEquiv.finrank_eq, ← Module.finrank_mul_finrank ℚ K K⟮θ⟯]
  exact Nat.mul_le_mul_left _ (finrank_le_lem_46 hl h)

theorem prime_of_alg_hom_lem_3 (root : AuxNs3424) (hl : 0 < l) {m : ℕ} (hz : z ≠ 0)
    (hout : numberFieldDef_184 m l z)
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
theorem aux_le_lem_10039 (roots : AuxNs1854) {ι : Type} [Fintype ι] (hl : 0 < l) {z : ι → K}
    (hz : ∀ i, z i ≠ 0) (hdist : ∀ i j, (∃ y : K, z i = z j * y ^ l) → i = j)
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

end aux_sym_4781.AuxNs2405.AuxNs247.AuxNs626
