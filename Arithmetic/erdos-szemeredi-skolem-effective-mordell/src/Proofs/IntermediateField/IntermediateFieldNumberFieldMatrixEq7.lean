import Proofs.General.AuxModule50
import Proofs.Scheme.SchemeNumberFieldMatrix6
import Proofs.IntermediateField.IntermediateFieldNumberFieldIdealEq

namespace AuxNs4304

open NumberField SchemeGaloisNs in
theorem eq_of_number_field_alg_hom_lem_9 {K L : AuxStruct297} [NumberField K] [NumberField L] [Algebra K L]
    (hKL : ∀ x : K, (algebraMap K L x : aux_sym_4014) = x) (v : AuxNs5604 L)
    (h : ∀ g, auxDef_11916 (v.under (𝓞 K)) g → ∀ z ∈ L, g.1 z = z) : v.asIdeal.ramificationIdx (𝓞 K) = 1 := by
  obtain ⟨E⟩ := AuxNs372.aux_nonempty_lem_14 v
  obtain ⟨t, ht⟩ := v.valuation_exists_uniformizer L
  obtain ⟨y, hy⟩ := AuxNs1944.AuxNs5077.aux_decl_929 K E.p E.e t fun g hg =>
    h g ⟨⟨E.p, E.e, fun z => (E.above (algebraMap _ _ z)).trans (by rw [← hKL]; rfl)⟩, hg⟩ t t.2
  rw [← hKL] at hy
  have h0 : t ≠ 0 := fun e => WithZero.exp_ne_zero (by rw [← ht, e, map_zero])
  have le {a b : L} (hb : b ≠ 0) (e : ‖E.e a‖ = ‖E.e b‖) : v.valuation L a ≤ v.valuation L b := by
    rw [← div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 hb)), ← map_div₀, AuxNs372.aux_sym_3065.aux_lem_351 E,
      IntermediateField.coe_div, map_div₀, norm_div, e]
    exact div_self_le_one _
  have e := le_antisymm (le h0 hy.symm) (le (fun e => h0 (by simpa [e] using hy)) hy)
  have : v.asIdeal.LiesOver (v.under (𝓞 K)).asIdeal := ⟨rfl⟩
  rw [ht, ← (v.under (𝓞 K)).valuation_liesOver L v y] at e
  replace e := congrArg WithZero.log e
  rw [WithZero.log_pow, WithZero.log_exp, nsmul_eq_mul,
    Ideal.ramificationIdx'_eq_ramificationIdx _ _ (v.under (𝓞 K)).ne_bot] at e
  simpa using Int.eq_one_or_neg_one_of_mul_eq_neg_one e

open AuxNs2092.K AuxNs1944 AuxNs372 aux_sym_2950.T aux_sym_1701 aux_sym_4240 aux_sym_4240.aux_sym_7528 Matrix Module NumberField aux_sym_5167.aux_sym_6953 AuxNs5712

theorem number_field_finrank_iff_lem {K : AuxStruct297} [NumberField K] (B : AuxNs4256 K) {N : ℕ} (N₀ : N ≠ 0) :
    ∃ (L : AuxStruct297) (_ : NumberField L), K ≤ L ∧ finrank ℚ L ≤ (N ^ (2 * AuxNs372.dim B)).factorial * (finrank ℚ K * N) ∧
      (∀ z, z ^ N = 1 → z ∈ L) ∧ ∀ γ : AuxNs181 K, (∀ z ∈ L, γ.1 z = z) ↔
        (∀ z, z ^ N = 1 → γ.1 z = z) ∧ ∀ P : AuxNs372.AuxStruct92 B, N • P = 0 → γ • P = P := by
  have := NeZero.mk N₀
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot aux_sym_4014 N
  obtain ⟨K₁, _, le₁, mem, aux_sym_3360, h_step_46062⟩ := number_field_finrank_le_lem_18 (K := K) N₀ hζ.1
  have fin := aux_sym_2639.aux_lem_4415 aux_sym_1701.aux_sym_199 B N₀
  obtain ⟨L, _, le₂, aux_sym_5474, h_step_37264⟩ := number_field_finrank_iff_of_finset_lem
    ((DistribMulAction.toAddMonoidEnd (AuxNs181 K) (AuxNs372.AuxStruct92 B)).comp (AuxNs1944.aux_sym_81 le₁)) fin (aux_sym_1701.aux_sym_199 _ B _ N₀).2.le
    ((aux_sym_2639.finset_eq_lem_165 fin).imp fun S k γ => k (AuxNs1944.aux_sym_81 le₁ γ))
  have root (z) (h : z ^ N = 1) : z ∈ L := (hζ.eq_pow_of_pow_eq_one h).elim fun i q => q.2 ▸ le₂ (pow_mem mem i)
  exact ⟨L, ‹_›, le₁.trans le₂, aux_sym_5474.trans (Nat.mul_le_mul_left _ aux_sym_3360), root, fun γ =>
    ⟨fun h => ⟨fun z q => h z (root z q), (h_step_37264 ⟨γ.1, fun z m => h z (le₂ m)⟩).1 h⟩,
      fun h => (h_step_37264 ⟨γ.1, h_step_46062 γ (h.1 ζ hζ.1)⟩).2 h.2⟩⟩

theorem aux_lem_10709 : galoisIntermediateFieldNumberFieldDef_8 := by
  intro M hM h_step_21241 g d
  have N₀ : 4 * M ^ 2 ≠ 0 := by positivity
  refine ⟨((4 * M ^ 2) ^ (2 * g)).factorial * (d * (4 * M ^ 2)) + 4 * M ^ 2, by positivity, ?_⟩
  rintro K _ A σ Ω S rfl rfl s ⟨U, t, u, N, x, hN, ker⟩ good
  obtain ⟨e, rfl⟩ : ∃ e : aux_sym_4014 →+* ℂ, e.comp (algebraMap K aux_sym_4014) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ aux_sym_4014 := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K aux_sym_4014 := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : aux_sym_4014 →ₐ[K] ℂ).comp_algebraMap⟩
  let B : AuxNs4256 K := ⟨A.toOver, A.grp, A.proper, A.integral⟩
  replace x : RingHomComplexDerivStruct (X := B) t u := ⟨x.1, x.2, x.3, x.4⟩
  replace s : aux_sym_4990 Ω := s
  obtain ⟨P, hP⟩ := s.aux_lem_29120
  let j : V (Fin A.dim) →+ AuxStruct232 B e := (u.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = u (N *ᵥ aux_sym_5201 Ω a) := by rw [← hP]; rfl
  have principal (l) : j (aux_sym_5846 l) = 0 := (hj _).trans ((ker _).2 ⟨Sum.elim l.1 l.2, complex_eq_of_matrix_lem_102 Ω (Sum.elim l.1 l.2)⟩)
  have tr : aux_sym_1065 B Ω j := ⟨rfl, s, ⟨fun a z => by
    obtain ⟨l, q⟩ := (ker _).1 ((hj a).symm.trans z)
    rw [← complex_eq_of_matrix_lem_102, ← hP] at q
    exact aux_iff_lem_303.2 ⟨_, P.injective q⟩, 1, one_ne_zero, fun l q => (aux_iff_lem_303.1 q).elim fun v q => by
      rw [one_smul, q, principal]⟩, U, t, u, N, x, hN, hj⟩
  obtain ⟨L, _, le, deg, root, fix⟩ := number_field_finrank_iff_lem B N₀
  let _ := (IntermediateField.inclusion le).toRingHom.toAlgebra
  let ι : L →ₐ[K] aux_sym_4014 := ⟨algebraMap L aux_sym_4014, fun _ => rfl⟩
  have emb := aux_lem_1779 s (even_iff_two_dvd.2 (.trans (by decide) h_step_21241)) hM.ne'
  obtain ⟨c₀, n₀⟩ := Function.ne_iff.1 (emb.2 (aux_sym_5201 Ω 0))
  choose y hy using fun c => AuxNs2092.K.aux_mem_lem_2754 1 (e.comp (algebraMap L aux_sym_4014)).fieldRange
    (x := complexDef_561 c * (aux_sym_7047 M Ω (aux_sym_5201 Ω 0) c / aux_sym_7047 M Ω (aux_sym_5201 Ω 0) c₀)) fun τ hτ => by
      have hσ (z) (m : z ∈ K) : τ (e z) = e z := hτ _ ⟨⟨z, le m⟩, rfl⟩
      obtain ⟨γ, hγ⟩ := eq_of_ring_hom_complex_lem_51 e hσ
      obtain ⟨ε, hε⟩ := aux_sym_4240.K.eq_of_ring_hom_complex_lem_32 e
      obtain ⟨phase, k⟩ := eq_of_number_field_lem_28 (hσ := hσ) tr principal hM.ne' h_step_21241 (hτ _ ⟨⟨ε (1 / 8), root _ (e.injective (by
        obtain ⟨k, rfl⟩ := h_step_21241
        rw [map_pow, hε, map_one, ← zpow_natCast, ← eq_of_complex_lem_414,
          aux_sym_6445.eq_of_complex_lem_13 (t := 0) (16 * k ^ 2) (by push_cast; ring), aux_sym_6445.aux_eq_lem_5043]))⟩, (hε _).trans (by simp)⟩) fun Q o => by
        obtain ⟨Q, rfl⟩ := eq_of_ring_hom_alg_hom_lem_50 (aux_lem_16877 aux_sym_1701.aux_sym_199) rfl N₀ o
        exact ((aux_sym_4831.eq_of_ring_hom_lem_227 rfl _ _ (ring_hom_alg_hom_eq_lem_28 hσ) Q).trans (aux_sym_4831.eq_of_ring_hom_lem_227 (RingHom.ext fun z => (hγ z).symm) _ _ _ Q).symm).trans
          (congrArg _ (((fix γ).1 fun z m => e.injective ((hγ z).symm.trans (hτ _ ⟨⟨z, m⟩, rfl⟩))).2 Q
            (injective_of_ring_hom_lem_3 B e rfl (((aux_sym_3628.map B e rfl).map_nsmul _ _).trans (o.trans (map_zero _).symm)))))
      obtain ⟨a, ha⟩ := k 0 0 (by rw [map_zero, map_zero])
      have a₀ : a ≠ 0 := fun o => n₀ (by simpa [o] using congrFun ha c₀)
      rw [map_mul, map_div₀, phase, congrFun ha, congrFun ha]
      exact congrArg _ (mul_div_mul_left _ _ a₀)
  simp only [one_pow, pow_one] at hy
  clear y
  choose y hy using hy
  have := aux_sym_2246.aux_sym_2496 K
  have : IsScalarTower ℚ K L := .of_algebraMap_eq' (Subsingleton.elim _ _)
  have : Normal K ι.fieldRange := IntermediateField.normal_iff_forall_map_le'.2 fun δ => by
    rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    let δ' : AuxNs181 K := ⟨δ.toRingEquiv, fun z m => δ.commutes ⟨z, m⟩⟩
    refine ⟨⟨δ z, AuxNs372.aux_mem_lem_2754 fun γ => δ.symm_apply_eq.1 ((fix (δ'⁻¹ * AuxNs1944.aux_sym_81 le γ * δ')).2
      ⟨fun r q => δ.symm_apply_eq.2 (γ.2 _ (root (δ r) (by rw [← map_pow, q, map_one]))), fun Q q => ?_⟩ z z.2)⟩, rfl⟩
    rw [mul_smul, mul_smul, ((fix (AuxNs1944.aux_sym_81 le γ)).1 γ.2).2 _ (by rw [smul_comm, q, smul_zero]), inv_smul_smul]
  have : Normal K L := .of_algEquiv (show L ≃ₐ[K] ι.fieldRange from .ofInjectiveField ι).symm
  have := NeZero.mk (pow_ne_zero 2 hM.ne')
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot aux_sym_4014 (M ^ 2)
  refine ⟨L, _, ‹_›, _, ι, e.comp (algebraMap L aux_sym_4014), y, ⟨⟩, le_add_right (((Nat.le_mul_of_pos_left _ finrank_pos).trans_eq
    (finrank_mul_finrank ℚ K L)).trans deg), rfl, ⟨aux_sym_7047 M Ω (aux_sym_5201 Ω 0) c₀, funext fun c => ?_⟩,
    ⟨⟨ζ, root _ (by rw [mul_comm, pow_mul, hζ.1, one_pow])⟩, .of_map_of_injective (f := algebraMap L aux_sym_4014) hζ
      Subtype.val_injective⟩, fun γ k q => ((fix ⟨γ.toRingEquiv, fun z m => k ⟨z, m⟩⟩).1 fun z m => q ⟨z, m⟩).2,
    fun w hw hf p _ aux_sym_536 => Ideal.ramificationIdx_eq_one_iff.1 ?_⟩
  · have v := congrFun (s.aux_eq_lem_3278 M 0) c
    simp only [AuxNs2092.K.aux_sym_317, AuxNs2092.K.aux_sym_79, smul_zero, zero_add, sym, Prod.fst_zero, Prod.snd_zero, dotProduct_zero,
      show aux_sym_822 (0 : Fin A.dim → ℝ) = 0 from rfl] at v
    rw [Pi.smul_apply, Function.comp_apply, hy, smul_eq_mul, mul_left_comm, mul_div_cancel₀ _ n₀,
      aux_eq_lem_6215 s.1]
    simpa [aux_sym_6445.aux_eq_lem_5043] using Or.inl v
  let v : SchemeGaloisNs.AuxNs5604 L := ⟨p, ‹_›, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot p⟩
  rw [show w = v.under (𝓞 K) from IsDedekindDomain.HeightOneSpectrum.ext aux_sym_536.1] at hw hf
  have nd : ((4 * M ^ 2 : ℕ) : 𝓞 K) ∉ (v.under (𝓞 K)).asIdeal := fun c => hf
    (Ideal.mem_of_dvd _ (Nat.cast_dvd_cast (Nat.dvd_factorial N₀.bot_lt le_add_self)) c)
  refine eq_of_number_field_alg_hom_lem_9 (fun _ => rfl) v fun γ ⟨F, h⟩ => (fix γ).2
    ⟨fun z => AuxNs119.aux_eq_lem_4481 ⟨F.p, F.e, F.above⟩ (fun c => nd (Int.cast_natCast (R := 𝓞 K) _ ▸ c)) h, fun Q => ?_⟩
  exact good _ hw (.ofRingEquiv (f := γ.1) (map_ratCast γ.1)) (fun z => γ.2 z z.2)
    ⟨F.p, F.prime, F.e, F.above, fun z q => (congrArg (‖F.e <| γ.1 z - ·‖) (pow_one z)).ge.trans_lt (h z q)⟩ _ Q nd

end AuxNs4304
