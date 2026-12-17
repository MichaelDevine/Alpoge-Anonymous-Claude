import Mathlib
import Proofs.Scheme.SchemeDerivationMvpoly

set_option autoImplicit false

namespace aux_sym_2832.aux_sym_2597

variable {κ : Type}

private theorem aux_lem_7677 (x : κ → ℂ) : aux_sym_9078.aux_sym_5591 x x := ⟨1, one_ne_zero, (one_smul ℂ x).symm⟩

private theorem of_complex_lem_831 {a b y z : κ → ℂ} (hy : aux_sym_9078.aux_sym_5591 a y) (hz : aux_sym_9078.aux_sym_5591 b z)
    (hyz : aux_sym_9078.aux_sym_5591 y z) : aux_sym_9078.aux_sym_5591 a b := by
  obtain ⟨s, hs, rfl⟩ := hy
  obtain ⟨t, ht, rfl⟩ := hz
  obtain ⟨u, hu, h⟩ := hyz
  refine ⟨t⁻¹ * u * s, by simp [hs, ht, hu], funext fun c => ?_⟩
  have hc := congrFun h c
  simp only [Pi.smul_apply, smul_eq_mul] at hc ⊢
  calc b c = t⁻¹ * (t * b c) := by field_simp
    _ = t⁻¹ * u * s * a c := by rw [hc]; ring

private theorem of_subfield_complex_lem_16 {E : Subfield ℂ} {d : ℕ} {x y : κ → ℂ} (h : aux_sym_9078.F.AuxNs823 E d x)
    (hp : aux_sym_9078.aux_sym_5591 x y) : aux_sym_9078.F.AuxNs823 E d y := by
  obtain ⟨L, hL, hr, hx⟩ := h
  obtain ⟨s, hs, rfl⟩ := hp
  refine ⟨L, hL, hr, fun c₀ c => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_div_mul_left _ _ hs]
  exact hx c₀ c

private theorem aux_lem_27139 {E : Subfield ℂ} {d D : ℕ} {x : κ → ℂ} (h : aux_sym_9078.F.AuxNs823 E d x)
    (h_step_45764 : d ≤ D) : aux_sym_9078.F.AuxNs823 E D x := by
  obtain ⟨L, hL, hr, hx⟩ := h
  exact ⟨L, hL, hr.trans h_step_45764, hx⟩

private theorem aux_le_lem_9993 (C : ℝ) (c k : ℕ) : ∃ D : ℕ, ∀ d : ℕ,
    (d : ℝ) ≤ C * ((c * d ^ k + 1 : ℕ) : ℝ) ^ (1 / (2 * (k : ℝ) + 2)) → d ≤ D := by
  refine ⟨⌈max C 1 ^ (2 * k + 2) * (c + 1)⌉₊, fun d hd => ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | aux_sym_6653
  · exact Nat.zero_le _
  set T : ℝ := ((c * d ^ k + 1 : ℕ) : ℝ) with h_step_53689
  set y : ℝ := T ^ (1 / (2 * (k : ℝ) + 2)) with h_step_11123
  have hT : 0 ≤ T := Nat.cast_nonneg _
  have hy0 : 0 ≤ y := Real.rpow_nonneg hT _
  have hyT : y ^ (2 * k + 2) = T := by
    rw [h_step_11123, ← Real.rpow_natCast, ← Real.rpow_mul hT]
    have hk : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
    have : 1 / (2 * (k : ℝ) + 2) * ((2 * k + 2 : ℕ) : ℝ) = 1 := by
      push_cast
      field_simp
    rw [this, Real.rpow_one]
  have aux_sym_1538 : (1 : ℝ) ≤ d := by exact_mod_cast aux_sym_6653
  have hM : (0 : ℝ) ≤ max C 1 := le_trans zero_le_one (le_max_right _ _)
  have h1 : (d : ℝ) ≤ max C 1 * y := hd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hy0)
  have h2 : (d : ℝ) ^ (2 * k + 2) ≤ max C 1 ^ (2 * k + 2) * T := by
    rw [← hyT, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h1 _
  have hdk : (1 : ℝ) ≤ (d : ℝ) ^ k := one_le_pow₀ aux_sym_1538
  have h_step_24761 : T ≤ ((c : ℝ) + 1) * (d : ℝ) ^ k := by
    rw [h_step_53689]
    push_cast
    nlinarith
  have h3 : (d : ℝ) ^ k * (d : ℝ) ^ (k + 2) ≤
      (d : ℝ) ^ k * (max C 1 ^ (2 * k + 2) * ((c : ℝ) + 1)) := by
    rw [← pow_add, show k + (k + 2) = 2 * k + 2 by ring]
    calc (d : ℝ) ^ (2 * k + 2) ≤ max C 1 ^ (2 * k + 2) * T := h2
      _ ≤ max C 1 ^ (2 * k + 2) * (((c : ℝ) + 1) * (d : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left h_step_24761 (by positivity)
      _ = (d : ℝ) ^ k * (max C 1 ^ (2 * k + 2) * ((c : ℝ) + 1)) := by ring
  have h4 : (d : ℝ) ^ (k + 2) ≤ max C 1 ^ (2 * k + 2) * ((c : ℝ) + 1) :=
    le_of_mul_le_mul_left h3 (by positivity)
  have h5 : (d : ℝ) ≤ (d : ℝ) ^ (k + 2) := le_self_pow₀ aux_sym_1538 (by omega)
  exact_mod_cast (h5.trans h4).trans (Nat.le_ceil _)

private theorem subset_of_complex_lem_2 {A : Type} {X : Set A} {θ : A → κ → ℂ} {K : Set ℂ} {V : Set A}
    (hV : aux_sym_9078.F.aux_sym_223 X (aux_sym_9078.F.mvpolyComplexCoeffDef_14 θ K) V) : aux_sym_9078.F.aux_sym_223 X (aux_sym_9078.F.aux_sym_4243 θ) V ∧ V ⊆ X := by
  obtain ⟨T, hT, rfl⟩ := hV
  refine ⟨⟨T, fun f hf => ?_, rfl⟩, fun τ hτ => hτ.1⟩
  obtain ⟨k, P, hP, -, rfl⟩ := hT hf
  exact ⟨k, P, hP, fun _ => Set.mem_univ _, rfl⟩

theorem aux_lem_30580 : aux_sym_9078.F.ringHomSubfieldComplexDef_3 → aux_sym_9078.F.aux_sym_7320 → aux_sym_2832.schemeRingHomSubfieldDef := by
  classical
  intro h_step_257 h_step_9506 A κ _ X θ 𝒯 aux_sym_1043 sp AuxStruct232 ζ hM hS hO E hE hζ V hV c k
  obtain ⟨h_step_40298, h_step_39105⟩ := subset_of_complex_lem_2 hV
  obtain ⟨C, hC⟩ := hO V h_step_40298 (1 / (2 * (k : ℝ) + 2)) (by positivity)
  obtain ⟨D, hD⟩ := aux_le_lem_9993 C c k
  refine ((Set.finite_le_nat (c * D ^ k)).biUnion fun N _ => hS.fin N).subset ?_
  rintro _ ⟨p, hpV, halg, hnj, rfl, hcx⟩
  have hpX := h_step_39105 hpV
  obtain ⟨d, σ, h_step_25623, h_step_15412, hpd, h_step_29797⟩ := (h_step_257 E hE).2.2 κ (θ p) (hM.ne p hpX) halg
  have hconj : ∀ i, ∃ q, aux_sym_9078.F.AuxNs39 X θ (σ i) p q ∧
      aux_sym_9078.F.dim X (aux_sym_9078.F.aux_sym_4243 θ) (sp q) = aux_sym_9078.F.dim X (aux_sym_9078.F.aux_sym_4243 θ) (sp p) :=
    fun i => hS.aux_sym_7594 (σ i) (h_step_25623 i ζ hζ) p hpX
  choose q hq h_step_44459 using hconj
  have hqV : ∀ i, q i ∈ V ∧ ¬ aux_sym_9078.F.AuxNs156 X θ sp V (q i) := by
    intro i
    have hσ := ((h_step_9506 A κ X θ 𝒯 aux_sym_1043 sp AuxStruct232 ζ hM hS).2.2 (σ i) (h_step_25623 i ζ hζ)).2 p (q i) (hq i)
    obtain ⟨hmem, h_step_40805⟩ := (hσ.2 (E : Set ℂ) (h_step_25623 i)).2 V hV
    exact ⟨hmem.1 hpV, fun h => hnj (h_step_40805 h)⟩
  have h_step_24903 : ∀ i, ∃ N ≤ c * d ^ k, AuxStruct232 (sp (q i)) N := fun i =>
    ⟨c * d ^ k, le_rfl, hcx (σ i) (h_step_25623 i) (q i) (hq i) d (of_subfield_complex_lem_16 (h_step_15412 i) (hq i).2.2)⟩
  have hinj : ∀ i j, aux_sym_9078.aux_sym_5591 (θ (q i)) (θ (q j)) → i = j := fun i j h =>
    h_step_29797 i j (of_complex_lem_831 (hq i).2.2 (hq j).2.2 h)
  have h_step_26535 : Function.Injective q := fun i j h => hinj i j (by rw [h]; exact aux_lem_7677 _)
  have hcard : (Finset.univ.image q).card = d := by
    rw [Finset.card_image_of_injective _ h_step_26535, Finset.card_univ, Fintype.card_fin]
  have h_step_45764 : d ≤ D := by
    apply hD d
    by_contra hlt
    have h_step_50922 : ∀ p' ∈ Finset.univ.image q, p' ∈ V ∧
        aux_sym_9078.F.dim X (aux_sym_9078.F.aux_sym_4243 θ) (sp p') = aux_sym_9078.F.dim X (aux_sym_9078.F.aux_sym_4243 θ) (sp p) ∧
        ∃ N ≤ c * d ^ k + 1, AuxStruct232 (sp p') N := by
      intro p' hp'
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp'
      obtain ⟨N, hN, h_step_49192⟩ := h_step_24903 i
      exact ⟨(hqV i).1, h_step_44459 i, N, hN.trans (Nat.le_succ _), h_step_49192⟩
    have h_step_55802 : ∀ p' ∈ Finset.univ.image q, ∀ p'' ∈ Finset.univ.image q,
        aux_sym_9078.aux_sym_5591 (θ p') (θ p'') → p' = p'' := by
      intro p' hp' p'' hp'' aux_sym_5649
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp'
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hp''
      rw [hinj i j aux_sym_5649]
    obtain ⟨p', hp', hj⟩ := hC (aux_sym_9078.F.dim X (aux_sym_9078.F.aux_sym_4243 θ) (sp p)) (c * d ^ k + 1) (Finset.univ.image q)
      (Nat.le_add_left 1 _) h_step_50922 h_step_55802 (by rw [hcard]; exact lt_of_not_ge hlt)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp'
    exact (hqV i).2 hj
  have hpc : aux_sym_9078.F.AuxNs39 X θ (RingEquiv.refl ℂ) p p := ⟨hpX, hpX, aux_lem_7677 (θ p)⟩
  have h_step_17141 : AuxStruct232 (sp p) (c * D ^ k) :=
    hcx (RingEquiv.refl ℂ) (fun _ _ => rfl) p hpc D (aux_lem_27139 hpd h_step_45764)
  exact Set.mem_biUnion (show c * D ^ k ∈ {i | i ≤ c * D ^ k} from Set.mem_setOf_eq ▸ le_refl (c * D ^ k))
    ⟨(hS.least p hpX).1.1, h_step_17141⟩

theorem aux_lem_14423 : aux_sym_9078.F.ringHomSubfieldComplexDef_3 → aux_sym_9078.F.aux_sym_7320 → aux_sym_2832.auxDef_8819 → aux_sym_2832.subfieldComplexIUnionDef → aux_sym_2832.aux_sym_8642 → aux_sym_2832.AuxNs5132 → aux_sym_2832.auxDef_1437 → aux_sym_2832.mvpolyFinrankSubmoduleDef →
    aux_sym_2832.schemeRingHomSubfieldDef := fun h_step_257 h_step_9506 _ _ _ _ _ _ => aux_lem_30580 h_step_257 h_step_9506

end aux_sym_2832.aux_sym_2597
