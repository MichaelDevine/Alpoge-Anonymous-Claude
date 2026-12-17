module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq16
public import Proofs.General.AuxLemmas616

@[expose] public section

noncomputable section
open aux_sym_5167.aux_sym_6953.AuxNs108 aux_sym_5167.aux_sym_6953.Dual aux_sym_5167.aux_sym_6953.AuxNs4104 aux_sym_5167.aux_sym_6953.AuxNs4886 NumberField IntermediateField
  Polynomial
open scoped NNReal ENNReal
namespace aux_sym_5167.aux_sym_6953.AuxNs108
open AuxNs365

def cardDef_35 : Prop := numberFieldRingHomAlgHomDef_4 fun K _ _ L _ _ ι _ _ _ δ n g _ φ x s t => ∀ (m₀ r : ℕ) (θ θ' : Fin r → aux_sym_7787),
  m₀ ≠ 0 → AuxNs1077 K L m₀ θ θ' → ∀ c ∈ smoothMultipliers_2 K (𝓞 K) (aux_sym_198 K φ x),
    s.v ((m₀ * n ^ (Fintype.card ι * δ + 6)) ^ g * c) * t ≤ 1

theorem aux_lem_29611 : AuxStruct341 → algHomComplexDef_22 → AuxNs4363 → valuationRingHomSubfieldDef → derivationComplexNnrealDef →
    subalgebraDef_27 → AuxNs1781 → numberFieldDerivationRingHomDef → mvpolyRingHomSubfieldDef → subfieldComplexDef_6 → AuxNs332 → cardDef_35 := by
  intro hK h_step_15831 h_step_10585 h_step_36565 h_step_35767 hSI h_step_22745 h_step_30401 h_step_10213 h_step_50015 h_step_7668 _ K _ A L _ W ι _ _ G δ n 𝒞 g φ x F _ _
    ψ s hψ hx hφ m₀ _ _ _ hm₀ hd c hc
  obtain ⟨u₀, l, Φ, h_step_12015⟩ := 𝒞.equations
  have hn : n ≠ 0 := 𝒞.ne
  obtain ⟨L', _, J', _, θ, θ', h_step_41376, hroots, hdiag⟩ := hd.aux_decl_388 hn fun i => (h_step_12015 i).1
  obtain ⟨⟨w, T, hT⟩, h_step_21589⟩ := h_step_15831 s (Fin G × J')
  obtain ⟨h_step_49196, hwc, hint, h_step_56019⟩ := h_step_21589 w T hT
  have aux_sym_1930 : (n : aux_sym_7787) ≠ 0 := Nat.cast_ne_zero.2 hn
  set u : Fin G → ℂ := fun i => (u₀ i : ℂ) + (n : ℂ) ^ 2 * ∑ j, θ j • T (i, j) with hu
  have h_step_9293 : AlgebraicIndependent aux_sym_7787 fun i : Fin G =>
      ∑ j, algebraMap aux_sym_7787 ℂ (θ j) * T (i, j) := by
    have h := hdiag.aux_lem_282 (fun _ : Unit => 1) h_step_49196 (fun _ _ _ => rfl) fun r r' _ => rfl
    exact h.comp (fun i : Fin G => ((), i)) (fun i i' hii => by simpa using hii)
  have h_step_653 : AlgebraicIndependent aux_sym_7787 u := by
    have h := alg_hom_lem_176 h_step_9293 (fun i => (u₀ i : aux_sym_7787)) (pow_ne_zero 2 aux_sym_1930)
    convert h using 1
    funext i
    simp [u, Algebra.smul_def]
  obtain ⟨b, χ, aux_sym_989, hbu, hχ⟩ := (h_step_50015 K A L W ι G δ n 𝒞).2 u h_step_653
  set y : ι → ℂ := fun i => MvPolynomial.aeval u (l i) * aux_sym_177 𝒞.p 𝒞.f b i with hy
  have aux_sym_5102 : ∀ i, (Φ i).eval₂ (MvPolynomial.aeval u).toRingHom (y i) = 0 := by
    intro i
    have h := (h_step_12015 i).2 b aux_sym_989
    rw [hbu] at h
    exact h
  have h_step_14898 := fun i => h_step_10213 L L' G δ n u₀ (l i) (Φ i) J' θ s w T u (y i) (h_step_12015 i).1 hn h_step_41376
    (hroots i)
    (fun j => (hdiag.aux_sym_545 j).2.1) hT (fun i => rfl) (aux_sym_5102 i)
  have h_step_42972 : s.v (n : aux_sym_7787) ≠ 0 := (Valuation.ne_zero_iff _).2 aux_sym_1930
  have hlu : ∀ i, MvPolynomial.aeval u (l i) ≠ 0 := by
    intro i h
    have h1 := (h_step_14898 i).1
    rw [h, map_zero] at h1
    exact h_step_42972 (le_antisymm h1 zero_le)
  have h_step_28292 : ∀ i, s.v n * w (aux_sym_177 𝒞.p 𝒞.f b i) ≤ 1 := by
    intro i
    calc s.v n * w (aux_sym_177 𝒞.p 𝒞.f b i)
          ≤ w (MvPolynomial.aeval u (l i)) * w (aux_sym_177 𝒞.p 𝒞.f b i) := by
          gcongr; exact (h_step_14898 i).1
      _ = w (y i) := (map_mul w _ _).symm
      _ ≤ 1 := (h_step_14898 i).2.1
  set m : ℕ := m₀ * n ^ (Fintype.card ι * δ) with hm
  have hm0 : (m : aux_sym_7787) ≠ 0 :=
    Nat.cast_ne_zero.2 (mul_ne_zero hm₀ (pow_ne_zero _ hn))
  have h_step_40610 : s.v (m : aux_sym_7787) ≠ 0 := (Valuation.ne_zero_iff _).2 hm0
  set β : ℝ≥0 := (s.v (m : aux_sym_7787) * s.v (n : aux_sym_7787) ^ 2)⁻¹ with hβ
  choose E hE using fun k : Fin G => aux_lem_21649 h_step_10585 h_step_49196
    (fun a : Fin G × J' => if a.1 = k then algebraMap aux_sym_7787 ℂ (θ' a.2 / (n : aux_sym_7787) ^ 2) else 0)
  have h_step_50981 : ∀ k i, E k (u i) = if k = i then 1 else 0 := by
    intro k i
    have h1 : u i = algebraMap aux_sym_7787 ℂ (u₀ i : aux_sym_7787) + ((n : aux_sym_7787) ^ 2) • ∑ j, θ j • T (i, j) := by
      simp [u, Algebra.smul_def]
    rw [h1, map_add, Derivation.map_algebraMap, zero_add, Derivation.map_smul, map_sum]
    simp only [Derivation.map_smul, hE]
    by_cases hki : k = i
    · subst hki
      simp only [ite_true, Algebra.smul_def, ← map_mul, ← map_sum]
      rw [← map_one (algebraMap aux_sym_7787 ℂ)]
      congr 1
      rw [← hdiag.one, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp
    · simp [Ne.symm hki, hki]
  have h_step_23071 : ∀ k a, w (E k (T a)) ≤ β := by
    intro k a
    rw [hE]
    split_ifs
    · rw [hwc, map_div₀, map_pow, hβ, div_eq_mul_inv, mul_inv]
      gcongr
      have h1 : s.v ((m : aux_sym_7787) * θ' a.2) ≤ 1 := hint _ (hdiag.aux_sym_545 a.2).2.2
      rw [map_mul] at h1
      exact (NNReal.le_inv_iff_mul_le h_step_40610).2 (by rwa [mul_comm])
    · simp
  set E₀ : Subfield ℂ := Subfield.closure (Set.range (aux_sym_363 K) ∪ Set.range T) with h_step_35869
  have h_step_42701 : ∀ a, T a ∈ E₀ := fun a => Subfield.subset_closure (Or.inr ⟨a, rfl⟩)
  have h_step_4225 : ∀ c, aux_sym_363 K c ∈ E₀ := fun c => Subfield.subset_closure (Or.inl ⟨c, rfl⟩)
  have h_step_20874 : Countable E₀ := by
    have := of_number_field_lem_80 K
    exact subfield_of_complex_lem ((Set.countable_range _).union (Set.countable_range _))
  have h_step_3958 : ∀ i, u i ∈ adjoin aux_sym_7787 (Set.range T) := fun i =>
    add_mem (_root_.intCast_mem _ _) (mul_mem (pow_mem (_root_.natCast_mem _ _) _)
      (sum_mem fun j _ =>
        IntermediateField.smul_mem _ (subset_adjoin _ _ (Set.mem_range_self (i, j)))))
  have h_step_42039 : ∀ i, auxDef_11208 u (y i) := fun i => of_mvpoly_poly_lem_3 (h_step_12015 i).1.monic (aux_sym_5102 i)
  obtain ⟨Z, h_step_51894, h_step_45072⟩ := aux_sym_4179 L'
  obtain ⟨N, M, I, h_step_29946, h_step_11863, hIN, h_step_45233, hMI, h_step_21160⟩ := h_step_36565 w E₀ (Finset.univ.image y ∪ Z) h_step_20874 (by
    intro z hz
    rcases Finset.mem_union.1 hz with hz | hz
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
      exact of_subfield_complex_lem_15 h_step_42701 (of_complex_lem_700 h_step_3958 (h_step_42039 i))
    · obtain ⟨q, rfl⟩ := h_step_51894 z hz
      exact of_subfield_complex_lem_15 h_step_42701 (aux_lem_28704 (IntermediateField.algebraMap_mem _ q)))
  have hIM : ∀ σ ∈ I, ∀ z ∈ M, σ z = z := fun σ hσ z hz => (hMI z).1 hz σ hσ
  have h_step_8570 : ∀ σ ∈ I, ∀ a, σ (T a) = T a := fun σ hσ a => hIM σ hσ _ (h_step_45233 (h_step_42701 a))
  have hIK : ∀ σ ∈ I, ∀ c, σ (aux_sym_363 K c) = aux_sym_363 K c := fun σ hσ c => hIM σ hσ _ (h_step_45233 (h_step_4225 c))
  have h_step_33445 : ∀ σ ∈ I, ∀ i,
      σ (u i) = (u₀ i : ℂ) + (n : ℂ) ^ 2 * ∑ j, σ (algebraMap aux_sym_7787 ℂ (θ j)) * T (i, j) := by
    intro σ hσ i
    simp [u, map_add, map_mul, map_sum, Algebra.smul_def, h_step_8570 σ hσ]
  have h_step_3502 : ∀ ρ : ℂ ≃+* ℂ, AuxNs5938 ρ L' → AuxNs5938 ρ L := fun ρ h c => h ⟨c, h_step_41376 c.2⟩
  have h_step_43227 : ∀ ρ ∈ I, AuxNs5938 ρ L' → ∀ i, ρ (u i) = u i := by
    intro ρ hρ h_step_33061 i
    rw [h_step_33445 ρ hρ i]
    simp only [u, Algebra.smul_def]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show algebraMap aux_sym_7787 ℂ (θ j) = aux_sym_363 L' ⟨θ j, (hdiag.aux_sym_545 j).1⟩ from rfl, h_step_33061]
  have hPL := hK.aux_sym_2087 K ℂ A (aux_sym_363 K)
  have h_step_12259 : χ.comp (algebraMap K A.auxDef_212) = aux_sym_363 K := (hPL.2.1 _ _ hχ).1
  have h_step_55882 : ∀ ρ ∈ I, AuxNs5938 ρ L' → (ρ : ℂ →+* ℂ).comp χ = χ := by
    intro ρ hρ h_step_33061
    have h_step_52497 : ∀ i, ρ (y i) = y i := fun i => (h_step_14898 i).2.2 N ρ
      (h_step_11863 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
      (h_step_45072 N fun z hz => h_step_11863 _ (Finset.mem_union_right _ hz)) h_step_33061 (h_step_43227 ρ hρ h_step_33061) (hIN ρ hρ)
    have h_step_12771 : ∀ i, ρ (aux_sym_177 𝒞.p 𝒞.f b i) = aux_sym_177 𝒞.p 𝒞.f b i := by
      intro i
      have h1 : aux_sym_177 𝒞.p 𝒞.f b i = y i / MvPolynomial.aeval u (l i) := by
        rw [eq_div_iff (hlu i)]
        simp only [y]
        ring
      rw [h1, map_div₀, h_step_52497 i, mvpoly_aeval_eq_of_ring_hom_lem_11 (h_step_3502 ρ h_step_33061) (h_step_43227 ρ hρ h_step_33061) (h_step_12015 i).1.aux_sym_545.1]
    have hsend : auxDef_8468 𝒞.p ρ b b := by
      refine ⟨ρ (𝒞.p b (𝒞.f none)) / 𝒞.p b (𝒞.f none), funext fun i => ?_⟩
      have h2 : 𝒞.p b i = aux_sym_177 𝒞.p 𝒞.f b i * 𝒞.p b (𝒞.f none) := by
        simp [aux_sym_177, div_mul_cancel₀ _ aux_sym_989]
      rw [Pi.smul_apply, smul_eq_mul, h2, map_mul, h_step_12771 i]
      field_simp
    obtain ⟨h, hh⟩ := 𝒞.fld_118 ρ (h_step_3502 ρ h_step_33061) b b hsend
    have h3 := (hPL.2.2.2 ℂ (ρ : ℂ →+* ℂ) (aux_sym_363 K) h).2 _ _ hχ
    rw [hh] at h3
    exact (hPL.2.1 _ _ hχ).2 _ h3
  have h_step_10930 : ∀ i, auxDef_11208 u (aux_sym_177 𝒞.p 𝒞.f b i) := by
    intro i
    have hl : auxDef_11208 u (MvPolynomial.aeval u (l i)) := aux_lem_28704
      (IntermediateField.algebra_adjoin_le_adjoin aux_sym_7787 _ (by
        rw [← MvPolynomial.aeval_range]; exact ⟨l i, rfl⟩))
    have h1 : aux_sym_177 𝒞.p 𝒞.f b i = y i / MvPolynomial.aeval u (l i) := by
      rw [eq_div_iff (hlu i)]
      simp only [y]
      ring
    rw [h1]
    refine subfield_mem_of_complex_lem (S := {y i, MvPolynomial.aeval u (l i)}) ?_ _
      (div_mem (Subfield.subset_closure (by simp)) (Subfield.subset_closure (by simp)))
    rintro z (rfl | rfl)
    exacts [h_step_42039 i, hl]
  have h_step_22249 : ∀ z, auxDef_11208 u (χ z) := by
    have hBc : Countable (Subfield.closure (Set.range (aux_sym_363 L) ∪
        Set.range fun a : ι × ι => 𝒞.p b a.1 / 𝒞.p b a.2)) := by
      have := of_number_field_lem_80 L
      exact subfield_of_complex_lem ((Set.countable_range _).union (Set.countable_range _))
    have h_step_2212 := (h_step_50015 K A L W ι G δ n 𝒞).1 _ hBc (fun c => Subfield.subset_closure (Or.inl ⟨c, rfl⟩))
      |>.1 b χ hχ (fun i j => Subfield.subset_closure (Or.inr ⟨(i, j), rfl⟩))
    intro z
    refine subfield_mem_of_complex_lem ?_ _ (h_step_2212 z)
    rintro z (⟨c, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
    · exact aux_lem_28704 (IntermediateField.algebraMap_mem _ _)
    · have h1 : 𝒞.p b i / 𝒞.p b j = aux_sym_177 𝒞.p 𝒞.f b i / aux_sym_177 𝒞.p 𝒞.f b j := by
        simp only [aux_sym_177]
        rw [div_div_div_cancel_right₀ aux_sym_989]
      simp only
      rw [h1]
      refine subfield_mem_of_complex_lem (S := {aux_sym_177 𝒞.p 𝒞.f b i, aux_sym_177 𝒞.p 𝒞.f b j}) ?_ _
        (div_mem (Subfield.subset_closure (by simp)) (Subfield.subset_closure (by simp)))
      rintro z (rfl | rfl)
      exacts [h_step_10930 i, h_step_10930 j]
  obtain ⟨R, _, τ, hτ1, h_step_29174, h_step_35740, h_step_35298⟩ := aux_sym_5990 I L'
  set t : Option R → Fin G → ℂ := fun r i => ∑ j, τ r (algebraMap aux_sym_7787 ℂ (θ j)) * T (i, j) with ht
  have h_step_52496 : AlgebraicIndependent aux_sym_7787 (Function.uncurry t) :=
    hdiag.aux_lem_282 τ h_step_49196 (fun r r' => hIK _ (mul_mem (inv_mem (h_step_29174 r')) (h_step_29174 r))) h_step_35740
  set h_step_21777 : Option R → A.auxDef_212 →+* ℂ := fun r => (τ r : ℂ →+* ℂ).comp χ with h_step_40132
  have h_step_22257 : ∀ r, (h_step_21777 r).comp (algebraMap K A.auxDef_212) = aux_sym_363 K := by
    intro r
    rw [h_step_40132, RingHom.comp_assoc, h_step_12259]
    ext c
    exact hIK _ (h_step_29174 r) c
  choose P hP using fun r => (hPL.1 (h_step_21777 r) (h_step_22257 r)).exists
  have h_step_55173 : ∀ r z, auxDef_11208 (t r) (h_step_21777 r z) := by
    intro r z
    refine of_complex_lem_700 (fun i => ?_) (aux_lem_3055 (τ r) (h_step_22249 z))
    rw [h_step_33445 _ (h_step_29174 r) i]
    exact add_mem (_root_.intCast_mem _ _) (mul_mem (pow_mem (_root_.natCast_mem _ _) _)
      (subset_adjoin _ _ (Set.mem_range_self i)))
  obtain ⟨ζ, hζ, aux_sym_1515⟩ := h_step_30401 K A g φ x R (Fin G) t P h_step_21777 hx hφ h_step_52496 (fun r => ⟨hP r, h_step_55173 r⟩)
  have h_step_54588 : ∀ σ ∈ I, ∀ z, σ (ζ z) = ζ z := by
    intro σ hσ z
    obtain ⟨π, hπ⟩ := h_step_35298 σ hσ
    have h_step_45491 : (σ : ℂ →+* ℂ).comp (aux_sym_363 K) = aux_sym_363 K := RingHom.ext (hIK σ hσ)
    have h_step_20619 : ∀ r, A.schemeRingHomDef_20 (σ : ℂ →+* ℂ) h_step_45491 (P r) = P (π r) := by
      intro r
      have h_step_46568 : (τ (π r))⁻¹ * (σ * τ r) ∈ I := mul_mem (inv_mem (h_step_29174 _)) (mul_mem hσ (h_step_29174 r))
      have h_step_5910 := h_step_55882 _ h_step_46568 (hπ r)
      have h1 := (hPL.2.2.2 ℂ (σ : ℂ →+* ℂ) (aux_sym_363 K) h_step_45491).2 _ _ (hP r)
      have h2 : (σ : ℂ →+* ℂ).comp (h_step_21777 r) = h_step_21777 (π r) := by
        ext y
        have h4 := congrArg (fun f => τ (π r) (f y)) h_step_5910
        change σ (τ r (χ y)) = τ (π r) (χ y)
        rw [← h4]
        change σ (τ r (χ y)) = τ (π r) ((τ (π r)).symm (σ (τ r (χ y))))
        rw [RingEquiv.apply_symm_apply]
      rw [h2] at h1
      exact (hPL.1 _ (h_step_22257 (π r))).unique h1 (hP (π r))
    have hsum : A.schemeRingHomDef_20 (σ : ℂ →+* ℂ) h_step_45491 (∑ r, P r) = ∑ r, P r := by
      rw [map_sum]
      simp_rw [h_step_20619]
      exact Equiv.sum_comp π P
    have h3 := (hPL.2.2.2 ℂ (σ : ℂ →+* ℂ) (aux_sym_363 K) h_step_45491).2 _ _ hζ
    rw [hsum] at h3
    exact congrArg (fun f => f z) ((hPL.2.1 _ _ hζ).2 _ h3)
  have h_step_31211 : ∀ k (r : R) i, E k (t (some r) i) = 0 := by
    intro k r i
    have aux_sym_6672 : ¬ AuxNs5938 (τ (some r)) L' := by
      intro h
      have h' := h_step_35740 (some r) none (by rw [hτ1, inv_one, one_mul]; exact h)
      exact Option.some_ne_none r h'
    have h_step_12338 : ∀ j, E k (τ (some r) (algebraMap aux_sym_7787 ℂ (θ j)) * T (i, j)) =
        τ (some r) (algebraMap aux_sym_7787 ℂ (θ j)) * E k (T (i, j)) := by
      intro j
      obtain ⟨q, hq⟩ := alg_hom_eq_lem_7 (τ (some r)) (θ j)
      rw [hq, ← Algebra.smul_def, Derivation.map_smul, Algebra.smul_def]
    simp only [t, map_sum, h_step_12338, hE]
    by_cases hik : i = k
    · subst hik
      simp only [ite_true]
      calc ∑ j, τ (some r) (algebraMap aux_sym_7787 ℂ (θ j)) * algebraMap aux_sym_7787 ℂ (θ' j / (n : aux_sym_7787) ^ 2)
          = (∑ j, τ (some r) (algebraMap aux_sym_7787 ℂ (θ j)) * algebraMap aux_sym_7787 ℂ (θ' j)) *
              algebraMap aux_sym_7787 ℂ ((n : aux_sym_7787) ^ 2)⁻¹ := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [div_eq_mul_inv, map_mul, mul_assoc]
        _ = 0 := by rw [hdiag.zero _ (hIK _ (h_step_29174 _)) aux_sym_6672, zero_mul]
    · simp [hik]
  have h_step_49347 : ∀ z, ζ z ∈ M := fun z => (hMI _).2 fun σ hσ => h_step_54588 σ hσ z
  have h_step_21185 : ζ.comp (algebraMap K A.auxDef_212) = aux_sym_363 K := (hPL.2.1 _ _ hζ).1
  obtain ⟨O, hO, h_step_24275⟩ :=
    hSI K (Fin G × J') s w T E₀ M hT rfl h_step_45233 h_step_21160 A.auxDef_212 g x ζ hx h_step_21185 h_step_49347
  have hreg := hc O hO (fun r => O.algebraMap_mem r)
  have h_step_33038 := fun k => h_step_35767 K (Fin G × J') s w T E₀ M hT rfl h_step_45233 h_step_21160 (E k) β (h_step_23071 k)
  have h_step_20672 : h_step_21777 none = χ := by
    rw [h_step_40132]
    simp only [hτ1]
    rfl
  have hbound : ∀ I' : Fin g → Fin G, s.v (c : aux_sym_7787) * w (aux_sym_42 φ x χ (E ∘ I')) ≤ β ^ g := by
    intro I'
    have h_step_12634 : ∀ k (c' : K), (E ∘ I') k (ζ (algebraMap K A.auxDef_212 c')) = 0 := by
      intro k c'
      rw [← RingHom.comp_apply, h_step_21185]
      exact Derivation.map_algebraMap _ _
    have h1 :=
      ((h_step_22745 K A.auxDef_212 g (algebraMap K A.auxDef_212 c * φ) x ζ (E ∘ I') w β).1 h_step_12634).2
      (O : Set A.auxDef_212) (fun z hz => ⟨h_step_24275 z hz, fun k => h_step_33038 (I' k) _ (h_step_49347 z) (h_step_24275 z hz)⟩)
      (by simpa only [aux_sym_198, mul_smul] using hreg)
    have h2 : aux_sym_42 (algebraMap K A.auxDef_212 c * φ) x ζ (E ∘ I') =
        aux_sym_363 K c * aux_sym_42 φ x ζ (E ∘ I') := by
      simp only [aux_sym_42, map_mul, mul_assoc]
      rw [← RingHom.comp_apply ζ, h_step_21185]
    rw [h2, map_mul, show w (aux_sym_363 K c) = s.v (c : aux_sym_7787) from hwc _] at h1
    rcases aux_sym_1515 (E ∘ I') (fun k r i => h_step_31211 _ r i) with h | h <;> rw [h_step_20672] at h
    · rwa [h] at h1
    · rwa [h, Valuation.map_neg] at h1
  have h_step_37986 := h_step_7668 K A L W ι G δ n 𝒞 g φ x F ψ s hψ hx hφ w b χ E aux_sym_989 (by rw [hbu]; exact h_step_653) hχ
    hwc
    (fun z hz => h_step_56019 z (of_complex_lem_700 h_step_3958 (by rw [hbu] at hz; exact hz))) h_step_28292
    (fun i j => by rw [hbu]; exact h_step_50981 i j)
  set V : ℝ≥0 := Finset.univ.sup fun I' : Fin g → Fin G => w (aux_sym_42 φ x χ (E ∘ I')) with hV
  have h_step_5169 : s.v (c : aux_sym_7787) * V ≤ β ^ g := by
    by_cases hc0 : s.v (c : aux_sym_7787) = 0
    · simp [hc0]
    · rw [mul_comm, ← le_div_iff₀ (pos_iff_ne_zero.2 hc0)]
      exact Finset.sup_le fun I' _ =>
        (le_div_iff₀ (pos_iff_ne_zero.2 hc0)).2 (by rw [mul_comm]; exact hbound I')
  have key : s.v (m : aux_sym_7787) ^ g * s.v (n : aux_sym_7787) ^ (2 * g) * (s.v (c : aux_sym_7787) * V) ≤ 1 := by
    calc _ ≤ s.v (m : aux_sym_7787) ^ g * s.v (n : aux_sym_7787) ^ (2 * g) * β ^ g := by gcongr
      _ = 1 := by
        rw [hβ, inv_pow, pow_mul, ← mul_pow,
          mul_inv_cancel₀ (pow_ne_zero _ (mul_ne_zero h_step_40610 (pow_ne_zero _    h_step_42972)))]
  have hsplit :
      s.v (((m₀ : aux_sym_7787) * (n : aux_sym_7787) ^ (Fintype.card ι * δ + 6)) ^ g * (c : aux_sym_7787)) =
        (s.v (m : aux_sym_7787) ^ g * s.v (n : aux_sym_7787) ^ (2 * g) * s.v (c : aux_sym_7787)) *
          s.v (n : aux_sym_7787) ^ (4 * g) := by
    simp only [hm, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow]
    ring
  rw [hsplit, ENNReal.coe_mul, mul_assoc, ENNReal.coe_pow]
  calc _ ≤ ((s.v (m : aux_sym_7787) ^ g * s.v (n : aux_sym_7787) ^ (2 * g) * s.v (c : aux_sym_7787) : ℝ≥0) : ℝ≥0∞) * V := by
        gcongr
    _ ≤ 1 := by
        rw [← ENNReal.coe_mul, ENNReal.coe_le_one_iff]
        calc _ = s.v (m : aux_sym_7787) ^ g * s.v (n : aux_sym_7787) ^ (2 * g) * (s.v (c : aux_sym_7787) * V) := by ring
          _ ≤ 1 := key

open Module in
theorem aux_sym_280.finrank_log_of_number_field_lem (k : AuxStruct341) [Algebra aux_sym_7787 ℂ] {K L : aux_decl_563} [NumberField K] [NumberField L]
    {A : AuxNs6036 K} {W ι : Type} [AddCommGroup W] [Fintype ι] {G δ n : ℕ} (𝒞 : aux_sym_280 A L W ι G δ n)
    (h0 : A.dim ≠ 0) {m} (hm : m.AuxNs315) {H : ℝ} (hH : auxDef_326 m H) :
    AuxNs5120 K A m (H + A.dim * (finrank ℚ L * (Real.log |(discr L : ℝ)| / finrank ℚ L -
      Real.log |(discr K : ℝ)| / finrank ℚ K) + (Fintype.card ι * δ + 6 : ℕ) * Real.log n)) := by
  have S := aux_sym_7389
  have extend : valuationRingHomComplexDef := S.fld_2290 k
  have aux_sym_3533 : algHomComplexDef_22 := S.fld_1638 k extend
  have basis : algHomComapDef_8 := S.fld_1907 k aux_sym_3533
  have fields : subfieldComplexDef_6 := S.fld_2090 k S.aux_sym_4483
  have hD : cardDef_35 := aux_lem_29611 k aux_sym_3533 S.aux_sym_1170 (S.aux_sym_1321 S.aux_sym_4483 (S.inertia S.decomposition))
    (S.fld_1048 k aux_sym_3533) (S.fld_263 k aux_sym_3533 basis (S.fld_1391 k aux_sym_3533 basis)) S.aux_sym_2805
    (S.fld_2821 k S.aux_sym_1170 S.exchange) (S.fld_2256 aux_sym_3533) fields
    (S.tangent k S.aux_sym_1170 S.exchange S.aux_sym_2805 fields S.fld_1427 (S.aux_sym_10398 k extend) S.fld_2438)
  have hx := ((k.aux_sym_6498 K A.auxDef_212 A.dim).1 m).1
  have : IsLocalization (⊥ : Submonoid (𝓞 K)) (𝓞 K) := IsLocalization.self bot_le
  obtain ⟨m₀, r, θ, θ', hm₀, hd, e⟩ := finrank_log_ne_zero_of_number_field_lem_3 𝒞.le
  obtain ⟨F, _, _, ψ, aux_sym_446, hcov, aux_sym_6778⟩ := S.invariant k S.aux_sym_1170 S.aux_sym_2805 (S.aux_sym_10946 k) K A m hm h0
  have h := S.aux_sym_5225 k K A.auxDef_212 F (algebraMap K aux_sym_7787) ψ aux_sym_446 A.dim m
    ((m₀ * n ^ (Fintype.card ι * δ + 6)) ^ A.dim) H _ (pow_ne_zero _ (mul_ne_zero hm₀ (pow_ne_zero _ 𝒞.ne))) hcov
    (fun c hc s => by
      simpa [Function.comp_def] using hD K A L W ι G δ n 𝒞 A.dim (m.coeff : A.auxDef_212) _ F ψ s aux_sym_446 hx aux_sym_6778 m₀ r θ θ'
        hm₀ hd c hc) hH le_rfl
  rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, Real.log_pow, Real.log_mul (Nat.cast_ne_zero.2 hm₀)
    (pow_ne_zero _ (Nat.cast_ne_zero.2 𝒞.ne)), Real.log_pow, e] at h
  exact ⟨h, fun 𝒩 hN => by rwa [k.aux_sym_6453 K (𝓞 K) ⊥ A 𝒩 (Or.inl hN) A.dim (NumberFieldKaehlerNs.finrank_eq_lem_82 k.aux_sym_7109 hx)]⟩

end aux_sym_5167.aux_sym_6953.AuxNs108
