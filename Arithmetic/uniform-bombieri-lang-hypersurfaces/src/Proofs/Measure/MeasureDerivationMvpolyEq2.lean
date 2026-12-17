module
public import Proofs.Derivation.DerivationMvpolyMatrixEq31
public import Proofs.Derivation.DerivationMvpolyPoly14
public import Proofs.Measure.MeasureMvpolyFinrankEq

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial aux_sym_5167.AuxStruct51 aux_sym_5167.AuxNs256 TensorProduct

variable {g M : ℕ}

theorem finset_sum_eq_of_mvpoly_lem_5 {σ R : Type} [CommSemiring R] (w : σ → ℕ)
    (φ : MvPolynomial σ R) :
    ∃ D : ℕ, φ = ∑ d ∈ Finset.range D, weightedHomogeneousComponent w d φ := by
  refine ⟨weightedTotalDegree w φ + 1, ?_⟩
  conv_lhs => rw [← sum_weightedHomogeneousComponent w φ]
  refine finsum_eq_sum_of_support_subset _ fun d hd => ?_
  rw [Finset.coe_range, Set.mem_Iio, Nat.lt_succ_iff]
  by_contra h
  exact hd (weightedHomogeneousComponent_eq_zero _ φ (not_le.1 h))

def Derivation.derivationAlgHomDef_19 {A R K : Type} [CommRing A] [CommRing R] [CommRing K] [Algebra A K] [Algebra R K]
    (D : Derivation A K K) (h : ∀ r, D (algebraMap R K r) = 0) : Derivation R K K where
  toFun := D
  map_add' := D.map_add
  map_smul' r f := by
    show D (r • f) = r • D f
    rw [Algebra.smul_def, D.leibniz, h, smul_zero, add_zero, smul_eq_mul, Algebra.smul_def]
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' := D.leibniz

theorem aux_lem_8068 (M : ℕ) (e : aux_sym_10374 g M) (j : Fin g) :
    AuxNs6355 1 (auxDef_13853 g * multisetDef_2 {j} M e) :=
  ⟨fun τ => matrixComplexMultisetDef_6 {j} M τ 0 e, fun _ => by
    simp only [pow_one]
    rfl⟩

theorem aux_lem_23989 : AuxNs6355 2 (auxDef_13853 g ^ 2) :=
  ⟨fun _ => 1, fun _ => by
    simp only [mul_one]
    rfl⟩

theorem AuxNs4417.exists_of_ideal_lem_5 {c : ℕ} {B : Type} [CommRing B] [Algebra B (auxDef_9557 g)]
    (T : AuxNs4417 g M c B) (a₀ : aux_sym_10374 g M) {𝔪 : Ideal B} (h_step_53203 : 𝔪 ≠ ⊤) : ∃ t, T.null t ∉ 𝔪 := by
  by_contra aux_sym_3246
  push Not at aux_sym_3246
  refine h_step_53203 (eq_top_iff.2 (T.ideal_fld_2 a₀ ▸ Ideal.span_le.2 ?_))
  rintro _ ⟨a, -, rfl⟩
  exact aux_sym_3246 a

theorem AuxNs4417.alg_hom_exists_of_ideal_lem {c : ℕ} {B : Type} [CommRing B] [Algebra B (auxDef_9557 g)] (hM : 0 < M)
    (T : AuxNs4417 g M c B) (a₀ : aux_sym_10374 g M) {𝔪 : Ideal B} (h_step_53203 : 𝔪 ≠ ⊤) :
    ∃ s : Algebra.adjoin B (Set.range (algHomDef_256 (g := g) M)) →ₐ[B] B,
      s ⟨algHomDef_256 M a₀, Algebra.subset_adjoin ⟨a₀, rfl⟩⟩ ∉ 𝔪 := by
  obtain ⟨t, ht⟩ := T.exists_of_ideal_lem_5 a₀ h_step_53203
  obtain ⟨s, u, hs⟩ := T.aux_sym_8354 hM a₀ t
  refine ⟨s, fun hmem => ht ?_⟩
  rw [hs] at hmem
  simpa using 𝔪.mul_mem_left (↑u⁻¹) hmem

theorem AuxNs4417.ring_hom_alg_hom_eq_lem_38 {c : ℕ} {B : Type} [CommRing B] [Algebra B (auxDef_9557 g)] (hM : 0 < M)
    (T : AuxNs4417 g M c B) (a₀ : aux_sym_10374 g M) {A : Type} [Field A] (x : B →+* A) :
    ∃ e : aux_sym_7565 B (algHomDef_256 (g := g) M) a₀ →+* A, ∀ b, e (algebraMap _ _ b) = x b := by
  obtain ⟨s, hs⟩ := T.alg_hom_exists_of_ideal_lem hM a₀ (RingHom.ker_ne_top x)
  exact aux_sym_5167.aux_sym_6953.ring_hom_alg_hom_eq_lem_38 (aux_ne_zero_lem_680 M) x s a₀ hs
theorem AuxNs1344.of_alg_hom_deriv_lem {B K ι ν : Type} [CommRing B] [Field K] [CharZero K] [Algebra B K]
    (hinj : Function.Injective (algebraMap B K)) {y : ι → K} (P : AuxNs1344 B ν g y)
    (P' : AuxNs1344 (auxDef_3188 B K) ν g y) (hd : ∀ j f, P'.deriv j f = P.deriv j f) (c : ι)
    (hs : Algebra.Smooth B (aux_sym_7565 B y c)) (h : P'.kaehlerDerivSumDef c) : P.kaehlerDerivSumDef c :=
  have : FaithfulSMul B K := (faithfulSMul_iff_algebraMap_injective B K).2 hinj
  P.of_localization_submonoid_lem_3 (Algebra.algebraMapSubmonoid B (nonZeroDivisors ℤ)) P' hd c hs h

namespace AuxNs4691

variable (T : AuxNs4691 g M)

structure aux_decl_738 (N : ℕ) (F : AuxNs4083 T.cone.auxDef_10237 (auxDef_9557 g) g) where
  fld_418 : F.Open ≃ Fin T.r
  den_eq : ∀ i, F.den i = T.aux_decl_360 N (fld_418 i)
  fld_1430 : F.fld_1262 ≃ aux_sym_10374 g M
  aux_sym_4906 : ∀ E, F.minor E = T.cone.aux_sym_4193 (T.D (fld_1430 ∘ E))
  aux_sym_10482 : F.Frame ≃ {f : T.cone.Φ // T.cone.W f ∉ T.cone.I}
  aux_sym_3578 : ∀ f, F.jacobian f = T.cone.aux_sym_4193 (T.cone.W (aux_sym_10482 f))
  aux_sym_7810 : F.Frame → F.Member → T.cone.θ
  frame_eq : ∀ f i, F.frame f i = T.cone.aux_sym_4193 (X (.inl (aux_sym_7810 f i)))
  fld_1443 : ∀ (d : ℕ) (G : aux_sym_765 g), AuxNs6355 d G → F.scale (algHomComplexDef_19 g G) = 2 ^ d * algHomComplexDef_19 g G
  fld_2514 : 0 < F.aux_sym_8494
  fld_1618 : F.fld_2171 = 1
  fld_1669 : F.fld_1433 = 2
  fld_495 : F.fld_1684 = auxDef_4242 g

theorem alg_hom_eq_zero_lem_3 (j : Fin g) (r : T.cone.auxDef_10237) :
    derivationComplexDef_9 j (algebraMap T.cone.auxDef_10237 (auxDef_9557 g) r) = 0 := by
  obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective r
  exact eq_zero_of_localization_lem_2 j _

theorem aux_lt_lem_335 (hS : AuxNs41.mvpolyIdealLocalizationDef_6) (hM : 0 < M) (h2 : 2 ∣ M) (ht : cardDef_86 g M) :
    ∃ (N : ℕ) (F : AuxNs4083 T.cone.auxDef_10237 (auxDef_9557 g) g),
      0 < N ∧ T.N₀ ∣ N ∧ Nonempty (T.aux_decl_738 N F) := by
  classical
  obtain ⟨N, hN, hN2, aux_sym_4595⟩ := T.aux_lt_lem_472 hM h2 ht
  have hN₀ : T.N₀ ∣ N := dvd_trans (dvd_mul_left _ _) hN2
  obtain ⟨σ, h_step_10138, h_step_15412, h_step_52730⟩ := aux_lem_4866 g
  choose B h_step_10170 h_step_8027 using fun k => T.alg_hom_eq_lem_418 hN hN2 k
  have B' := fun k => (T.aux_nonempty_lem_108 hN hN2 k).some
  choose P h_step_28935 hPc h_step_22719 h_step_1237 using fun k => (B k).measure_deriv_eq_lem hM h2
  choose P' h_step_53420 h_step_10619 h_step_3940 h_step_48261 using fun k => (B' k).measure_deriv_eq_lem hM h2
  have h_step_27032 := fun k => T.of_deriv_lem_6 hM h2 ht hN hN2 k (P' k) (h_step_53420 k)
  let c₀ : aux_sym_10374 g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
  let _ : LinearOrder (aux_sym_10374 g M) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have hsum : ∀ r : T.cone.auxDef_10237, ∃ (D : ℕ) (c : ℕ → T.cone.auxDef_10237),
      (∀ d, σ (algebraMap _ (auxDef_9557 g) (c d)) = 2 ^ d * algebraMap _ (auxDef_9557 g) (c d)) ∧
        r = ∑ d ∈ Finset.range D, c d := by
    intro r
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨D, hD⟩ := finset_sum_eq_of_mvpoly_lem_5 T.cone.aux_sym_257 G
    refine ⟨D, fun d => T.cone.aux_sym_4193 (weightedHomogeneousComponent T.cone.aux_sym_257 d G),
      fun d => T.alg_hom_eq_of_mvpoly_ring_hom_lem h_step_52730 (weightedHomogeneousComponent_isWeightedHomogeneous _ _), ?_⟩
    conv_lhs => rw [hD]
    exact map_sum _ _ _
  have h_step_26873 : ∀ k, Ideal.span (Set.range fun a : T.cone.θ =>
      algebraMap T.cone.auxDef_10237 (T.auxDef_8912 N k) (T.cone.aux_sym_4193 (X (.inl a)))) = ⊤ := by
    intro k
    refine eq_top_iff.2 ((B k).ideal_fld_2 c₀ ▸ Ideal.span_mono ?_)
    rintro _ ⟨a, -, rfl⟩
    exact ⟨T.aux_sym_7857.symm a, (h_step_8027 k a).symm⟩
  obtain ⟨n, rk, L, d, N', v, l, hN', h_step_17180, h_step_23906, hrank, aux_sym_6589, hlm, hsplit, hind⟩ :=
    finrank_lin_indep_ne_zero_of_measure_lem (R := T.cone.auxDef_10237) (K := auxDef_9557 g) (ι := aux_sym_10374 g M)
      (κ := Fin T.r) (θ := T.cone.θ) hS T.alg_hom_injective_lem σ hsum (algHomDef_256 M)
      (aux_ne_zero_lem_680 M) (h_step_10138 M) c₀ (T.aux_decl_360 N) (T.aux_ne_zero_lem_28 hN)
      (fun a => T.cone.aux_sym_4193 (X (.inl a)))
      (fun a => by
        have h := T.alg_hom_eq_of_mvpoly_ring_hom_lem h_step_52730 (isWeightedHomogeneous_X ℤ T.cone.aux_sym_257 (Sum.inl a))
        rwa [show T.cone.aux_sym_257 (Sum.inl a) = 1 from rfl, pow_one] at h)
      h_step_26873 P P' (fun k j f => by rw [h_step_53420, h_step_28935]) (fun k => by rw [h_step_10619, hPc]) (fun k => by rw [h_step_3940, h_step_22719])
      (fun k => (h_step_27032 k).2 c₀) aux_sym_4595 (fun k => (h_step_27032 k).1) (fun k => (B k).aux_lem_5652)
      (fun k => (B' k).aux_lem_5652)
      (fun k _ h_step_53203 => (B' k).alg_hom_exists_of_ideal_lem hM c₀ h_step_53203.ne_top)
  let F : AuxNs4083 T.cone.auxDef_10237 (auxDef_9557 g) g :=
    { fld_219 := aux_sym_10374 g M
      fld_1262 := aux_sym_10374 g M
      Open := Fin T.r
      AuxNs781 := Fin L
      Frame := {f : T.cone.Φ // T.cone.W f ∉ T.cone.I}
      Member := optionDef_95 g
      injective := T.alg_hom_injective_lem
      scale := σ
      exists_sum := hsum
      coord := algHomDef_256 M
      aux_sym_9665 := aux_ne_zero_lem_680 M
      fld_817 := h_step_10138 M
      origin := c₀
      den := T.aux_decl_360 N
      den_ne_zero := T.aux_ne_zero_lem_28 hN
      alg_hom_fld_3 := fun k => ⟨4 ^ g, T.alg_hom_eq_of_mvpoly_ring_hom_lem h_step_52730 (by
        simpa using (isWeightedHomogeneous_C T.cone.aux_sym_257 (N : ℤ)).mul (T.fld_1805 k))⟩
      deriv := fun j => Derivation.derivationAlgHomDef_19 (derivationComplexDef_9 j) (T.alg_hom_eq_zero_lem_3 j)
      fld_1612 := auxDef_640 M
      volume := auxDef_5615 g T.c
      minor := fun E => T.cone.aux_sym_4193 (T.D E)
      fld_2171 := 1
      fld_1433 := 2
      deriv_fld := h_step_15412
      fld_593 := fun e j => h_step_52730 1 _ (aux_lem_8068 M e j)
      measure_fld := by
        rw [auxDef_5615, map_mul, map_natCast, h_step_52730 2 _ aux_lem_23989]
        ring
      fld_1200 := P
      deriv_fld_2 := h_step_28935
      fld_2086 := hPc
      measure_fld_2 := h_step_22719
      aux_sym_6143 := fun k E => by rw [h_step_1237]; exact h_step_10170 k E
      smooth := aux_sym_4595
      faithful := fun k a => AuxNs1344.of_alg_hom_deriv_lem Subtype.val_injective (P k) (P' k)
        (fun j f => by rw [h_step_53420, h_step_28935]) a (aux_sym_4595 k a) ((h_step_27032 k).2 a)
      aux_sym_6678 := fun k => (B k).aux_lem_5652
      order := n
      aux_sym_597 := h_step_17180
      rank := rk
      projective := h_step_23906
      finrank_eq := hrank
      aux_sym_530 := v
      aux_sym_4039 := d
      fld_381 := aux_sym_6589
      form := l
      fld_1752 := hlm
      sum_fld_4 := hsplit
      aux_sym_8494 := N'
      independent := hind
      exists_point := fun k _ _ x => (B k).ring_hom_alg_hom_eq_lem_38 hM c₀ x
      frame := fun f i => T.cone.aux_sym_4193 (X (.inl (T.aux_sym_7857.symm (T.aux_sym_3847 f.1 i))))
      jacobian := fun f => T.cone.aux_sym_4193 (T.cone.W f.1)
      fld_1684 := auxDef_4242 g
      alg_hom_fld_29 := fun f i => by
        have h := T.alg_hom_eq_of_mvpoly_ring_hom_lem h_step_52730 (isWeightedHomogeneous_X ℤ T.cone.aux_sym_257 (Sum.inl (T.aux_sym_7857.symm (T.aux_sym_3847 f.1 i))))
        rwa [show T.cone.aux_sym_257 (Sum.inl (T.aux_sym_7857.symm (T.aux_sym_3847 f.1 i))) = 1 from rfl, pow_one] at h
      alg_hom_fld_26 := fun f => by
        have h := T.alg_hom_eq_of_mvpoly_ring_hom_lem h_step_52730 (T.cone.fld_2844 f.1)
        rwa [T.k₁_eq] at h
      fld_2353 := fun k => T.aux_lem_23082 hN hN₀ k
      aux_sym_9004 := fun k f => Classical.choice (T.alg_hom_nonempty_lem_3 hN hN₀ k f.2) }
  exact ⟨N, F, hN, hN₀, ⟨{
    fld_418 := Equiv.refl _
    den_eq := fun _ => rfl
    fld_1430 := Equiv.refl _
    aux_sym_4906 := fun _ => rfl
    aux_sym_10482 := Equiv.refl _
    aux_sym_3578 := fun _ => rfl
    aux_sym_7810 := fun f i => T.aux_sym_7857.symm (T.aux_sym_3847 f.1 i)
    frame_eq := fun _ _ => rfl
    fld_1443 := h_step_52730
    fld_2514 := hN'
    fld_1618 := rfl
    fld_1669 := rfl
    fld_495 := rfl }⟩⟩

end AuxNs4691

end aux_sym_5167.aux_sym_6953
