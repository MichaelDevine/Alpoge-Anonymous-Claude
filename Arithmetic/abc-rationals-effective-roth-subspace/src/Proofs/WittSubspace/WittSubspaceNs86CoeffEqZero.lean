import Proofs.WittSubspace.WittSubspaceNs86CoversWittTeichmullerDeriv
import Proofs.PolynomialRings.PolynomialRingsBoundsNs6BoundsCombinatoricsGraphLePart2
import Proofs.WittSubspace.WittSubspaceWeightsNs12EvaluationWitt96

noncomputable section
namespace ExplicitBounds.WittSubspaceNs86

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial WittSubspaceWeightsNs12 WittSubspaceNs940

theorem coeff_eq_zero_of_witt_mvpoly_lem_2 (hfix : IsWittMvpolyPolyExistsPred20)
    {γ Φ B : Type} [Fintype Φ] {s : ℕ} (𝓜 : ArtinGaloisNs3096 γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (hH : IsMvpolyPolyPropPred122 𝓜 I) (hC : IsMvpolyPolyPropPred108 𝓜 I) (p : ℕ) [Fact p.Prime] (K : Type)
    [Field K] [CharP K p] (n t : ℕ) (c : γ → WittVector p K) (hn : 0 < n)
    (hc : IsMvpolyPolyPropPred66 I c) :
    ∃ ρ : ArtinGaloisNs1088 p Φ (CoreArithmeticNs16 (WittMvpolyPolyStruct12 K n Φ) fun _ : Fin s => n),
      (∀ f, ∀ j < n, ((ρ f).coeff j).coeff 0 = 0 ∧
        ∀ J, ((ρ f).coeff j).coeff J ∈ IsSubmoduleAbsLePred p _ K 1 (mvpolyPolyDef_408 𝓜 * deg_ne_lem p 1 J)) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (T ε : ArtinGaloisNs1088 p (Fin s) A) (Θ : WittVector p A)
        (v : ArtinGaloisNs1088 p Φ A), IsWittSubspacePropPred14 𝓜
            (fun g => WittVector.map (algebraMap K A) (c g)) T Θ v →
        (∀ J : CombinatoricsGraphNs4 fun _ : Fin s => n, t ≤ deg_ne_lem p 1 J → ev K _ ε (monomial J 1) = 0) →
        ∃ (witt_fld : WittVector p A) (v' : ArtinGaloisNs1088 p Φ A),
          IsWittSubspacePropPred14 𝓜
              (fun g => WittVector.map (algebraMap K A) (c g)) (T + ε) witt_fld v' ∧
          ∀ f, IsCoeffWittLtPred n (v' f) (v f * (1 + WittVector.map
            (eval₂Hom (ev K _ v).toRingHom fun x => (ε x.1.1).coeff x.1.2) (ρ f))) := by
  obtain ⟨fa, fa', fb, matrix_det_deriv_eq_lem_18, hC⟩ := hC
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  set h_eq_hyp_2356 := wittSubspaceDef_172 p (fun _ : Φ => m + 1) K (m + 1) Finset.univ
  have h_step_hyp_29972 : Monotone h_eq_hyp_2356.F := WittJetPolynomials.mono_mem_lem_14 _
  set v₀ : ArtinGaloisNs1088 p Φ (WittMvpolyPolyStruct12 K (m + 1) Φ) := threeSiteGhzOrWittVar p (fun _ : Φ => m + 1) K
  set c₀ : γ → WittVector p (WittMvpolyPolyStruct12 K (m + 1) Φ) :=
    fun g => WittVector.map (algebraMap K (WittMvpolyPolyStruct12 K (m + 1) Φ)) (c g) with h_step_hyp_31654
  have hv₀ : ∀ f, v₀ f ∈ (wittDef_96 h_eq_hyp_2356 m).F 1 := fun f =>
    (witt_subspace_mem_lem_172 (p := p) (dep := fun _ : Φ => m + 1) (K := K) (n := m + 1) Finset.univ f m).core_arithmetic_eq_lem_216
      (by simp)
  have hc₀ : ∀ g, c₀ g ∈ (wittDef_96 h_eq_hyp_2356 m).F 1 := fun g =>
    mono_prop_lem_6 h_step_hyp_29972 m zero_le_one (WittJetPolynomials.LinearRecurrenceNs54.IsAbelianHeightsLePred24 (S := WittMvpolyPolyStruct12 K (m + 1) Φ) (fun x => by
      rw [MvPolynomial.algebraMap_eq]; exact WittJetPolynomials.polynomial_rings_mem_lem_514 _ x) (c g))
  have hT₀ : ∀ i, v₀ (𝓜.fr 𝓜.root i) ∈ (wittDef_96 h_eq_hyp_2356 m).F 1 := fun i => hv₀ _
  have h_mem_hyp_3464 : v₀ fa - v₀ fa' ∈ (wittDef_96 h_eq_hyp_2356 m).F 1 := sub_mem (hv₀ fa) (hv₀ fa')
  have h_step_hyp_40776 : ∀ N : MvPolynomial (Unit ⊕ Fin s) (WittVector p (WittMvpolyPolyStruct12 K (m + 1) Φ)),
      N ∈ (mvpolyPolyDef_1098 (wittDef_96 h_eq_hyp_2356 m) 0).F (polyDerivTotDegDef 𝓜) →
        ∀ a, WittJetPolynomials.LinearRecurrenceNs54 h_eq_hyp_2356 (polyDerivTotDegDef 𝓜) m (N.coeff a) := fun N hN a => by
    have := coeff_iff_of_mvpoly_poly_lem.1 hN a
    rwa [AddMonoidHom.zero_apply, add_zero] at this
  obtain ⟨η, hη⟩ := hfix p (WittMvpolyPolyStruct12 K (m + 1) Φ) Unit (Fin s) h_eq_hyp_2356 m (polyDerivTotDegDef 𝓜) t
    (fun _ => mvpolyPolyDerivDef_14 𝓜 c₀ (fun i => v₀ (𝓜.fr 𝓜.root i)) (v₀ fa - v₀ fa') (v₀ matrix_det_deriv_eq_lem_18)) h_step_hyp_29972
    (fun _ => h_step_hyp_40776 _ (witt_subspace_mem_lem_570 𝓜 (wittDef_96 h_eq_hyp_2356 m) (mono_prop_lem_6 h_step_hyp_29972 m) hc₀ hT₀ h_mem_hyp_3464
      (hv₀ matrix_det_deriv_eq_lem_18)))
    (fun _ a ha => witt_subspace_mem_lem_472 𝓜 _ _ _ _ a ha)
  obtain ⟨η', val_fld_128⟩ := hfix p (WittMvpolyPolyStruct12 K (m + 1) Φ) Unit (Fin s) h_eq_hyp_2356 m (polyDerivTotDegDef 𝓜) t
    (fun _ => mvpolyPolyDef_930 𝓜 c₀ (fun i => v₀ (𝓜.fr 𝓜.root i)) (v₀ fb)) h_step_hyp_29972
    (fun _ => h_step_hyp_40776 _ (witt_subspace_mem_lem_410 𝓜 (wittDef_96 h_eq_hyp_2356 m) (mono_prop_lem_6 h_step_hyp_29972 m) hc₀ hT₀
      (hv₀ fb)))
    (fun _ a ha => witt_subspace_mem_lem_318 𝓜 _ _ _ a ha)
  set h_eq_hyp_318 := threeSiteGhzOrWittVar p (fun _ : Fin s => m + 1) (WittMvpolyPolyStruct12 K (m + 1) Φ) with h_step_hyp_56174
  set artinGaloisDef_778 : WittVector p (WittMvpolyPolyStruct12 K (m + 1) Φ) →+*
      WittVector p (CoreArithmeticNs16 (WittMvpolyPolyStruct12 K (m + 1) Φ) fun _ : Fin s => m + 1) :=
    WittVector.map C with h_witt_eq_hyp_4
  set ρ : ArtinGaloisNs1088 p Φ (CoreArithmeticNs16 (WittMvpolyPolyStruct12 K (m + 1) Φ) fun _ : Fin s => m + 1) := fun f =>
    rho 𝓜 (artinGaloisDef_778 ∘ c₀) (fun i => artinGaloisDef_778 (v₀ (𝓜.fr 𝓜.root i))) (artinGaloisDef_778 (v₀ fa - v₀ fa'))
      (artinGaloisDef_778 (v₀ fb)) (artinGaloisDef_778 ∘ v₀) h_eq_hyp_318 (η ()) (η' ()) f with h_step_hyp_18288
  refine ⟨ρ, ?_, ?_⟩
  · set Ψ := mvpolyPolyDef_1098 h_eq_hyp_2356 ((2 * (polyDerivTotDegDef 𝓜 : ℤ)) •
      Finsupp.weight (primeDef_202 p : ConvexMeasureNs106 (fun _ : Fin s => m + 1) → ℤ))
    have hΨ : Monotone Ψ.F := mono_prop_lem_14 h_step_hyp_29972 _
    have hC' : ∀ {w γ'}, w ∈ (wittDef_96 h_eq_hyp_2356 m).F γ' → artinGaloisDef_778 w ∈ (wittDef_96 Ψ m).F γ' :=
        fun hw j hj => by
      change (artinGaloisDef_778 _).coeff j ∈ Ψ.F _
      rw [h_witt_eq_hyp_4, WittVector.map_coeff]; exact combinatorics_graph_mem_lem_356 _ (hw j hj)
    have h_mem_hyp_2464 : ∀ i, h_eq_hyp_318 i ∈ (wittDef_96 Ψ m).F 0 := fun i j hj => by
      have h : (h_eq_hyp_318 i).coeff j = X ⟨(i, j), Nat.lt_succ_of_le hj⟩ := by simp [h_step_hyp_56174, threeSiteGhzOrWittVar, hj]
      change (h_eq_hyp_318 i).coeff j ∈ Ψ.F _
      rw [h, zero_mul]
      refine hΨ (neg_nonpos.2 ?_) (combinatorics_graph_mem_lem_132 _ (neg_add_cancel _))
      rw [AddMonoidHom.smul_apply, smul_eq_mul]
      exact mul_nonneg (by positivity) (polynomial_rings_le_lem_840 _)
    have h_step_hyp_58082 : ∀ ζ : ArtinGaloisNs1088 p Unit (CoreArithmeticNs16 (WittMvpolyPolyStruct12 K (m + 1) Φ) fun _ : Fin s => m + 1),
        (∀ j ≤ m, ∀ J,
          ((ζ ()).coeff j).coeff J ∈ h_eq_hyp_2356.F (2 * (polyDerivTotDegDef 𝓜 : ℤ) * ∑ k, (absDef_436 p J k : ℤ))) →
          ζ () ∈ (wittDef_96 Ψ m).F 0 := fun ζ h j hj J => by
      have hs : (∑ k, (absDef_436 p J k : ℤ)) = Finsupp.weight (primeDef_202 p) J :=
        (sum_eq_lem_894 J).symm
      have := h j hj J
      rw [hs] at this
      simpa using this
    have h_mem_hyp_2664 : ∀ f, ρ f ∈ (wittDef_96 Ψ m).F (1 + (IsMvpolyPolyMonoMemPred (𝓜.el f) + 1)) := fun f =>
      witt_subspace_mem_lem_534 𝓜 (wittDef_96 Ψ m) (mono_prop_lem_6 hΨ m) (fun g => hC' (hc₀ g))
        (fun i => hC' (hT₀ i)) (hC' h_mem_hyp_3464) (hC' (hv₀ fb)) (fun f => hC' (hv₀ f)) h_mem_hyp_2464
        (h_step_hyp_58082 η fun j hj => (hη () j hj).2.1) (h_step_hyp_58082 η' fun j hj => (val_fld_128 () j hj).2.1) f
    set G := wittSubspaceDef_158 p (WittMvpolyPolyStruct12 K (m + 1) Φ) (Fin s) (m + 1) with h_step_hyp_34592
    have htop : ∀ w, w ∈ (wittDef_96 (p := p) G m).F 0 := fun w j _ => by
      simpa using witt_subspace_mem_lem_132 (w.coeff j)
    set h_eq_hyp_9810 := idealDef_30 (wittDef_96 G m) htop (-1)
    have h_mem_hyp_2442 : ∀ i, h_eq_hyp_318 i ∈ h_eq_hyp_9810 := fun i j hj => coeff_mem_lem_70 i hj
    have h_step_hyp_36008 : ∀ ζ : ArtinGaloisNs1088 p Unit (CoreArithmeticNs16 (WittMvpolyPolyStruct12 K (m + 1) Φ) fun _ : Fin s => m + 1),
        (∀ j ≤ m, (ζ ()).coeff j ∈
          IsSubmoduleAbsLePred4 p (fun _ : Fin s => m + 1) (WittMvpolyPolyStruct12 K (m + 1) Φ) 1 ((p : ℝ) ^ j / p ^ m)) →
          ζ () ∈ h_eq_hyp_9810 := fun ζ h j hj => witt_subspace_mem_lem_386 (h j hj)
    have h_mem_hyp_3626 : ∀ f, ρ f ∈ h_eq_hyp_9810 := fun f => witt_subspace_mem_of_ideal_lem_4 𝓜 h_eq_hyp_9810 _ _ _ _ _ h_mem_hyp_2442
      (h_step_hyp_36008 η fun j hj => (hη () j hj).1) (h_step_hyp_36008 η' fun j hj => (val_fld_128 () j hj).1) f
    intro f j hj
    have hj' : j ≤ m := Nat.le_of_lt_succ hj
    have hG : ∀ a ∈ ((ρ f).coeff j).support,
        ((p ^ j : ℕ) : ℤ) ≤ Finsupp.weight (primeDef_202 p) a := by
      have h1 := h_mem_hyp_3626 f j hj'
      have h2 : (ρ f).coeff j ∈ (WittJetPolynomials.mvpolyPolyDef_300 (WittMvpolyPolyStruct12 K (m + 1) Φ)
          fun v : ConvexMeasureNs106 (fun _ : Fin s => m + 1) => -primeDef_202 p v).F (-((p ^ j : ℕ) : ℤ)) := by
        simpa [h_step_hyp_34592, wittSubspaceDef_158] using h1
      intro a ha
      have h3 := WittJetPolynomials.supp_iff_of_mvpoly_poly_lem_8.1 h2 a ha
      simp only [Finsupp.weight_apply, Finsupp.sum, smul_neg, Finset.sum_neg_distrib,
        neg_le_neg_iff] at h3
      simpa [Finsupp.weight_apply, Finsupp.sum] using h3
    have hpj : 0 < p ^ j := pow_pos (Fact.out : p.Prime).pos j
    refine ⟨?_, fun J => ?_⟩
    · by_contra h0
      have := hG 0 (mem_support_iff.2 h0)
      rw [map_zero] at this
      omega
    · by_cases matrix_eq_zero_lem_168 : J ∈ ((ρ f).coeff j).support
      swap
      · rw [notMem_support_iff.1 matrix_eq_zero_lem_168]; exact zero_mem _
      have hw : ((p ^ j : ℕ) : ℤ) ≤ Finsupp.weight (primeDef_202 p) J := hG J matrix_eq_zero_lem_168
      have h_lt_hyp_170 : (IsMvpolyPolyMonoMemPred (𝓜.el f) : ℤ) ≤
          (Finset.univ.sup fun f => IsMvpolyPolyMonoMemPred (𝓜.el f) : ℕ) := by
        exact_mod_cast Finset.le_sup (f := fun f => IsMvpolyPolyMonoMemPred (𝓜.el f)) (Finset.mem_univ f)
      have hmem : ((ρ f).coeff j).coeff J ∈
          h_eq_hyp_2356.F ((mvpolyPolyDef_408 𝓜 : ℤ) * Finsupp.weight (primeDef_202 p) J) := by
        refine h_step_hyp_29972 ?_ (h_mem_hyp_2664 f j hj' J)
        push_cast at hw ⊢
        simp only [mvpolyPolyDef_408, Pi.smul_apply, smul_eq_mul]
        push_cast
        have e1 := mul_le_mul_of_nonneg_left hw
          (by positivity : (0 : ℤ) ≤ (IsMvpolyPolyMonoMemPred (𝓜.el f) : ℤ) + 2)
        have e2 := mul_le_mul_of_nonneg_right
          (by linarith : (IsMvpolyPolyMonoMemPred (𝓜.el f) : ℤ) + 2 ≤
          ((Finset.univ.sup fun f => IsMvpolyPolyMonoMemPred (𝓜.el f) : ℕ) : ℤ) + 2)
          (polynomial_rings_le_lem_840 (p := p) J)
        nlinarith
      have h_val_hyp_170 := WittJetPolynomials.supp_iff_of_mvpoly_poly_lem_8.1 hmem
      rw [IsSubmoduleAbsLePred, mem_restrictSupport_iff]
      intro a ha
      have h1 : (Finsupp.weight (IsWittSubspaceLePred124 p (m + 1) (Finset.univ : Finset Φ)) a : ℝ) ≤
          mvpolyPolyDef_408 𝓜 * (Finsupp.weight (primeDef_202 p) J : ℝ) := by
        have hc : Finsupp.weight (fun v => (IsWittSubspaceLePred124 p (m + 1) (Finset.univ : Finset Φ) v : ℤ)) a =
            (Finsupp.weight (IsWittSubspaceLePred124 p (m + 1) (Finset.univ : Finset Φ)) a : ℤ) := by
          simp [Finsupp.weight_apply, Finsupp.sum]
        exact_mod_cast hc.symm.le.trans (h_val_hyp_170 a (Finset.mem_coe.1 ha))
      have h2 := witt_subspace_eq_lem_3468 (p := p) (dep := fun _ : Φ => m + 1) (n := m + 1) (fun _ => le_rfl)
        Finset.univ a
      rw [show wittSubspaceDef_564 (Finset.univ : Finset Φ) = 1 from funext fun l => by simp [wittSubspaceDef_564]] at h2
      change deg_ne_lem p 1 a ≤ (mvpolyPolyDef_408 𝓜 : ℝ) * deg_ne_lem p 1 J
      refine le_of_mul_le_mul_right ?_ (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) (m + 1))
      rw [← h2, mul_assoc, witt_subspace_eq_of_prime_lem_90, mul_comm (p : ℝ), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg p)
  · intro A _ _ T ε Θ v hP hε
    rcases subsingleton_or_nontrivial A with hA | hA
    · have : Subsingleton (WittVector p A) :=
        ⟨fun x y => WittVector.ext fun _ => Subsingleton.elim _ _⟩
      exact ⟨Θ, v,
        ⟨isUnit_of_subsingleton _, Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩,
        fun _ _ _ => Subsingleton.elim _ _⟩
    have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
    set coreArithmeticDef_2748 : γ → WittVector p A := fun g => WittVector.map (algebraMap K A) (c g) with h_step_hyp_61688
    set polynomial_rings_eq_lem_2052 : WittMvpolyPolyStruct12 K (m + 1) Φ →+* A := (ev K (fun _ : Φ => m + 1) v).toRingHom with h_step_hyp_48806
    set E : (CoreArithmeticNs16 (WittMvpolyPolyStruct12 K (m + 1) Φ) fun _ : Fin s => m + 1) →+* A :=
      eval₂Hom polynomial_rings_eq_lem_2052 fun x => (ε x.1.1).coeff x.1.2 with hE
    set tr : WittVector p A →+* TruncatedWittVector p (m + 1) A := WittVector.truncate (m + 1)
    have h_exists_hyp_278 : IsMvpolyPolyPropPred66 I coreArithmeticDef_2748 := fun q hq => by
      have h := congrArg (WittVector.map (algebraMap K A)) (hc q hq)
      rw [map_zero] at h
      rw [← h, aeval_eq_eval₂Hom, aeval_eq_eval₂Hom, ← RingHom.comp_apply, comp_eval₂Hom,
        RingHom.ext_int ((WittVector.map (algebraMap K A)).comp (algebraMap ℤ _)) (algebraMap ℤ _)]
    obtain ⟨-, hinv, witt_subspace_prop_of_mvpoly_poly_lem_138, -, -⟩ := hH (WittVector p A) coreArithmeticDef_2748 T Θ v h_exists_hyp_278 hP.1 hP.2.1 hP.2.2
    obtain ⟨h_le_hyp_2988, hb, he⟩ := hC (WittVector p A) coreArithmeticDef_2748 T Θ v h_exists_hyp_278 hP.1 hP.2.1 hP.2.2
    have s1 : ∀ w, WittVector.map E (artinGaloisDef_778 w) = WittVector.map polynomial_rings_eq_lem_2052 w := fun w =>
      WittVector.ext fun j => by simp [hE, h_witt_eq_hyp_4, WittVector.map_coeff]
    have s2 : ∀ g, WittVector.map polynomial_rings_eq_lem_2052 (c₀ g) = coreArithmeticDef_2748 g := fun g =>
      WittVector.ext fun j => by simp [h_step_hyp_31654, h_step_hyp_61688, h_step_hyp_48806, WittVector.map_coeff]
    have witt_subspace_eq_lem_2272 : ∀ f, tr (WittVector.map polynomial_rings_eq_lem_2052 (v₀ f)) = tr (v f) := fun f =>
      witt_eq_lem_228 (K := K) (dep := fun _ : Φ => m + 1) v f
    have witt_subspace_eq_lem_3180 : ∀ i, tr (WittVector.map E (h_eq_hyp_318 i)) = tr (ε i) := fun i =>
      witt_coeff_eq_lem_18 polynomial_rings_eq_lem_2052 ε i
    have witt_subspace_le_lem_560 : tr (v fa) - tr (v fa') = tr Θ := by rw [← map_sub, h_le_hyp_2988]
    have h_step_hyp_14332 : ∀ P ∈ IsSubmoduleAbsLePred4 p (fun _ : Fin s => m + 1) (WittMvpolyPolyStruct12 K (m + 1) Φ) 1 t, E P = 0 :=
        fun P hP => by
      rw [P.as_sum, map_sum]
      refine Finset.sum_eq_zero fun J matrix_eq_zero_lem_168 => ?_
      have IsPolyCoeffNatDegLePred6 : (t : ℝ) ≤ deg_ne_lem p 1 J := ((mem_restrictSupport_iff _).1 hP) (Finset.mem_coe.2 matrix_eq_zero_lem_168)
      have h0 := hε J IsPolyCoeffNatDegLePred6
      simp only [ev, aeval_monomial, map_one, one_mul] at h0
      rw [hE, eval₂Hom_monomial, h0, mul_zero]
    have h_step_hyp_17672 : ∀ x : ConvexMeasureNs106 (fun _ : Fin s => m + 1), IsNilpotent ((ε x.1.1).coeff x.1.2) :=
      coeff_prop_lem_26 (K := K) ε hε
    have h_step_hyp_45790 : ∀ P : CoreArithmeticNs16 (WittMvpolyPolyStruct12 K (m + 1) Φ) (fun _ : Fin s => m + 1),
        (∀ a ∈ P.support, a ≠ 0) → IsNilpotent (E P) := fun P hP => by
      have h_mem_hyp_2074 : P ∈ Ideal.span (X '' Set.univ) := mem_ideal_span_X_image.2 fun a ha => by
        obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 (hP a ha)
        exact ⟨i, Set.mem_univ _, by simpa using hi⟩
      have hle : Ideal.span (X '' Set.univ) ≤ (nilradical A).comap E :=
          Ideal.span_le.2 fun _ ⟨x, _, hx⟩ => by
        rw [← hx]
        change E (X x) ∈ nilradical A
        rw [hE, eval₂Hom_X']
        exact mem_nilradical.2 (h_step_hyp_17672 x)
      exact mem_nilradical.1 (hle h_mem_hyp_2074)
    have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have h_step_hyp_27326 : IsNilpotent ((WittVector.map E (η ())).coeff 0) := by
      rw [WittVector.map_coeff]
      refine h_step_hyp_45790 _ fun a ha h0 => ?_
      have h := ((mem_restrictSupport_iff _).1 (hη () 0 (Nat.zero_le m)).1) (Finset.mem_coe.2 ha)
      subst h0
      have core_arithmetic_exists_lem_828 : deg_ne_lem p 1 (0 : CombinatoricsGraphNs4 fun _ : Fin s => m + 1) = 0 := by simp [deg_ne_lem]
      have : (0 : ℝ) < (p : ℝ) ^ 0 / p ^ m := div_pos (by simp) (pow_pos hp0 m)
      simp only [Set.mem_ofPred_eq, core_arithmetic_exists_lem_828] at h
      linarith
    have h_step_hyp_17556 : ∀ (ζ : ArtinGaloisNs1088 p Unit (CoreArithmeticNs16 (WittMvpolyPolyStruct12 K (m + 1) Φ) fun _ : Fin s => m + 1))
        (N : MvPolynomial (Unit ⊕ Fin s) (WittVector p (WittMvpolyPolyStruct12 K (m + 1) Φ))),
        (∀ j ≤ m,
          (ζ () - eval₂ artinGaloisDef_778 (Sum.elim ζ h_eq_hyp_318) N).coeff j ∈ IsSubmoduleAbsLePred4 p _ (WittMvpolyPolyStruct12 K (m + 1) Φ) 1 t) →
          tr (WittVector.map E (ζ ())) =
            eval₂Hom ((tr.comp (WittVector.map E)).comp artinGaloisDef_778)
              (fun i => (tr.comp (WittVector.map E)) (Sum.elim ζ h_eq_hyp_318 i)) N :=
      fun ζ N h => by
        have h1 : tr (WittVector.map E (ζ () - eval₂ artinGaloisDef_778 (Sum.elim ζ h_eq_hyp_318) N)) = tr 0 :=
          WittJetPolynomials.witt_coeff_iff_lem_8.2 fun j hj => by
            rw [WittVector.map_coeff, WittVector.zero_coeff]; exact h_step_hyp_14332 _ (h j hj)
        rw [map_sub, map_sub, map_zero, sub_eq_zero] at h1
        rw [h1, ← comp_eval₂Hom]
        rfl
    have h_step_hyp_22602 : tr (WittVector.map E (η ())) = tr (-v matrix_det_deriv_eq_lem_18 *
        (mvpolyPolyDef_1012 coreArithmeticDef_2748 (fun i => T i + ε i) (Θ + WittVector.map E (η ())) 𝓜.W -
          mvpolyPolyDef_1012 coreArithmeticDef_2748 T Θ 𝓜.W -
          mvpolyPolyDef_1012 coreArithmeticDef_2748 T Θ (Polynomial.derivative 𝓜.W) * WittVector.map E (η ()))) := by
      rw [h_step_hyp_17556 η _ fun j hj => (hη () j hj).2.2, poly_deriv_eq_lem_82]
      simp only [map_mul, map_neg, map_sub, map_add, poly_deriv_eq_of_mvpoly_lem_32, Function.comp_def,
        RingHom.comp_apply, Sum.elim_inl, Sum.elim_inr, s1, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180, witt_subspace_prop_of_mvpoly_poly_lem_138, witt_subspace_le_lem_560]
    have h_step_hyp_37032 : tr (WittVector.map E (η' ())) = tr (-v fb *
        (mvpolyPolyDef_56 coreArithmeticDef_2748 (fun i => T i + ε i) 𝓜.dl - mvpolyPolyDef_56 coreArithmeticDef_2748 T 𝓜.dl) *
          (v fb + WittVector.map E (η' ()))) := by
      rw [h_step_hyp_17556 η' _ fun j hj => (val_fld_128 () j hj).2.2, witt_subspace_eq_lem_444]
      simp only [map_mul, map_neg, map_sub, map_add, deriv_sum_eq_of_mvpoly_poly_lem_70, Function.comp_def,
        RingHom.comp_apply, Sum.elim_inl, Sum.elim_inr, s1, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180, witt_subspace_prop_of_mvpoly_poly_lem_138]
    have h_le_hyp_9082 : ∀ f, tr (WittVector.map E (ρ f)) = tr (rho 𝓜 coreArithmeticDef_2748 T Θ (v fb) v ε
        (WittVector.map E (η ())) (WittVector.map E (η' ())) f) := fun f => by
      simp only [h_step_hyp_18288, witt_subspace_eq_lem_2178, Function.comp_def, s1, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180, witt_subspace_prop_of_mvpoly_poly_lem_138, map_sub, witt_subspace_le_lem_560]
    obtain ⟨witt_fld, v', hP', h_zmod_eq_hyp_14⟩ := witt_subspace_prop_of_witt_poly_lem_2 𝓜 m fb matrix_det_deriv_eq_lem_18 hP hinv hb he
      (fun i => h_step_hyp_17672 ⟨(i, 0), Nat.succ_pos m⟩) h_step_hyp_27326 h_step_hyp_22602 h_step_hyp_37032
    refine ⟨witt_fld, v', hP', fun f => ?_⟩
    have h := h_zmod_eq_hyp_14 f
    rw [witt_iff_lem] at h ⊢
    rw [h, map_mul, map_mul, map_add, map_add, map_one, h_le_hyp_9082]

private theorem witt_subspace_le_of_mvpoly_poly_lem_32 {σ : Type} {g : ℕ}
    {a : Polynomial (MvPolynomial σ ℤ)} (h : Arithmetic2.V.EffectiveForm.PolynomialRingsNs1488 g a) :
    IsMvpolyPolyMonoMemPred a ≤ 2 * g :=
  Finset.sup_le fun k hk => by
    have h1 := (h.2 k).1
    have h2 := Polynomial.le_natDegree_of_mem_supp k hk
    have h3 := h.1
    omega

private theorem poly_deriv_le_of_mvpoly_lem_12 {σ : Type} {g : ℕ}
    {a : Polynomial (MvPolynomial σ ℤ)} (h : Arithmetic2.V.EffectiveForm.PolynomialRingsNs1488 g a) :
    IsMvpolyPolyMonoMemPred (Polynomial.derivative a) ≤ 2 * g :=
  Finset.sup_le fun k hk => by
    have coeff_ne_zero_of_val_lem : a.coeff (k + 1) ≠ 0 := fun h0 => by
      simp [Polynomial.mem_support_iff, Polynomial.coeff_derivative, h0] at hk
    have h1 : ((Polynomial.derivative a).coeff k).totalDegree ≤ g := by
      rw [Polynomial.coeff_derivative]
      refine (totalDegree_mul _ _).trans ?_
      have : ((k : MvPolynomial σ ℤ) + 1) = C ((k : ℤ) + 1) := by simp
      rw [this, totalDegree_C, add_zero]
      exact (h.2 (k + 1)).1
    have h2 := Polynomial.le_natDegree_of_ne_zero coeff_ne_zero_of_val_lem
    have h3 := h.1
    omega

theorem witt_subspace_le_lem_928 {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s g : ℕ}
    {𝓜 : ArtinGaloisNs3096 γ s Φ B} (h : IsWittSubspacePropPred4 g 𝓜) :
    mvpolyPolyDef_408 𝓜 ≤ 6 * g + 6 := by
  obtain ⟨-, hdl, hW, h_le_hyp_4608, -⟩ := h
  have he : Finset.univ.sup (fun f => IsMvpolyPolyMonoMemPred (𝓜.el f)) ≤ 2 * g :=
    Finset.sup_le fun f _ => witt_subspace_le_of_mvpoly_poly_lem_32 (h_le_hyp_4608 f)
  have hf : polyDerivTotDegDef 𝓜 ≤ 2 * g + 2 := by
    have := witt_subspace_le_of_mvpoly_poly_lem_32 hW
    have := poly_deriv_le_of_mvpoly_lem_12 hW
    have := hdl.1
    simp only [polyDerivTotDegDef]
    omega
  simp only [mvpolyPolyDef_408]
  omega

private theorem witt_subspace_le_lem_62 {G G' : ℕ → ℕ} (hG : Arithmetic2.V.EffectiveForm.Lift G G') (g : ℕ) :
    6 * g + 6 ≤ G' g := by
  have h1 := PolynomialRingsBoundsNs6.witt_subspace_le_lem_1242 hG.1 g
  have h2 := PolynomialRingsBoundsNs6.witt_subspace_le_lem_1242 hG.1 (G g)
  have h3 := PolynomialRingsBoundsNs6.combinatorics_graph_le_lem_1586 hG.1 g (by norm_num : 2 ≤ 99)
  nlinarith [hG.2 g, show G^[2] g = G (G g) from rfl]

theorem witt_subspace_eq_lem_642 : IsWittSubspaceEqPred1420 := by
  intro hfix _ G G' hG γ Φ B _ _ _ s 𝓜 I g hH hC hB
  exact ⟨mvpolyPolyDef_408 𝓜, (witt_subspace_le_lem_928 hB).trans (witt_subspace_le_lem_62 hG g),
    coeff_eq_zero_of_witt_mvpoly_lem_2 hfix 𝓜 I hH hC⟩

end ExplicitBounds.WittSubspaceNs86
