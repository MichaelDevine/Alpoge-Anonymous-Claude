import Proofs.MatrixLinear.WittSubspaceNs696DefsWittMvpolyPoly
import Proofs.WittSubspace.WittSubspaceNs696WittSumMem622
import Proofs.WittSubspace.WittSubspaceNs372PrimeEqPred54
import Foundations.WittJets.WittJetPolynomialsPolynomialRingsEq
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section Filtration
variable {σ S : Type} [CommRing S]

private def mvpolyPolyDef_1098 (Φ : WittJetPolynomials.FilteredRingGrading S) : WittJetPolynomials.FilteredRingGrading (MvPolynomial σ S) where
  F x :=
    { carrier := {f | ∀ β, f.coeff β ∈ Φ.F x}
      zero_mem' := fun β => by rw [MvPolynomial.coeff_zero]; exact zero_mem _
      add_mem' := fun hf hg β => by rw [MvPolynomial.coeff_add]; exact add_mem (hf β) (hg β)
      neg_mem' := fun hf β => by rw [coeff_neg]; exact neg_mem (hf β) }
  one := fun β => by
    classical
    rw [coeff_one]
    split_ifs
    exacts [Φ.one, zero_mem _]
  mul := fun hf hg β => by
    classical
    rw [coeff_mul]
    exact sum_mem fun x _ => Φ.mul (hf _) (hg _)

private theorem mono_prop_lem_14 {Φ : WittJetPolynomials.FilteredRingGrading S} (hm : Monotone Φ.F) : Monotone (mvpolyPolyDef_1098 (σ := σ)
    Φ).F :=
  fun _ _ h _ hf β => hm h (hf β)

private theorem witt_mvpoly_poly_prop_lem_2 {p : ℕ} [Fact p.Prime] {Φ : WittJetPolynomials.FilteredRingGrading S} {γ : ℤ} {m : ℕ} {a : WittVector p
    S}
    (ha : WittJetPolynomials.LinearRecurrenceNs54 Φ γ m a) : WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_1098 (σ := σ) Φ) γ m (WittVector.map (C : S →+*
        MvPolynomial σ S) a) :=
  fun j hj β => by
    classical
    rw [WittVector.map_coeff, coeff_C]
    split_ifs
    exacts [ha j hj, zero_mem _]
end Filtration

section Lemmas
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

omit [Fact (Nat.Prime p)] in
private theorem witt_subspace_eq_lem_474 {N m : ℕ} (j₁ j₂ : Fin N) (I : CombinatoricsGraphNs4 fun _ : Fin 2 => m +
    1) :
    deg_ne_lem p 1 (Finsupp.mapDomain (matrixLinearDef_412 m j₁ j₂) I) = deg_ne_lem p 1 I := by
  unfold deg_ne_lem
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by
      simp [add_smul])]
  rfl

private theorem submodule_le_lem_158 {ι : Type} {dep : ι → ℕ} {γ γ' : ℝ} (h : γ ≤
    γ') : IsSubmoduleAbsLePred p dep K 1 γ ≤ IsSubmoduleAbsLePred p dep K 1 γ' :=
  fun _ hQ => supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hQ a ha).trans h

private theorem witt_subspace_le_lem_880 {ι : Type} {dep : ι → ℕ} (γ γ' : ℝ) :
    IsSubmoduleAbsLePred p dep K 1 γ * IsSubmoduleAbsLePred p dep K 1 γ' ≤ IsSubmoduleAbsLePred p dep K 1 (γ + γ') :=
  Submodule.mul_le.2 fun _ ha _ hb => witt_subspace_mem_lem_190 ha hb

private theorem witt_subspace_prop_of_mvpoly_poly_lem_8 {σ τ : Type} {h : MvPolynomial σ K} {δ : ℕ} (hh :
    h.IsHomogeneous δ)
    (g : σ → MvPolynomial τ K) (hg : ∀ i, (g i).IsHomogeneous 1) : (aeval g h).IsHomogeneous δ := by
  rw [h.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  rw [aeval_monomial, Finsupp.prod]
  have IsPolyCoeffNatDegLePred6 : ∑ i ∈ d.support, 1 * d i = δ := by
    have := hh (mem_support_iff.1 hd)
    rw [← this, Finsupp.weight_apply, Finsupp.sum]
    simp
  have h1 := (isHomogeneous_C (σ := τ) (h.coeff d)).mul
    (IsHomogeneous.prod d.support (fun i => g i ^ d i) (fun i => 1 * d i) fun i _ => (hg i).pow (d
        i))
  rw [zero_add, IsPolyCoeffNatDegLePred6] at h1
  simpa [algebraMap_eq] using h1
end Lemmas


section h_step_hyp_62332
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

omit [Fact (Nat.Prime p)] in
private theorem coeff_eq_of_mvpoly_poly_lem_286 {ι S : Type} [CommRing S] [Algebra K S] {m : ℕ} (u : ArtinGaloisNs1088 p ι S) (h :
    MvPolynomial ι K) :
    ev K (fun _ : ι => m + 1) u (IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K h) = aeval (fun l => (u l).coeff 0 ^
        p ^ m) h := by
  rw [IsPolynomialRingsExistsPred102, ← AlgHom.comp_apply, comp_aeval]
  refine congrArg (fun f => aeval f h) (funext fun l => ?_)
  have e : (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K l).coeff 0 = X (⟨(l, 0), Nat.succ_pos m⟩ : ConvexMeasureNs106 fun _ : ι
      => m + 1) := by
    simp [threeSiteGhzOrWittVar]
    rfl
  rw [map_pow, e, Nat.add_sub_cancel]
  exact congrArg (· ^ p ^ m) (ideal_eq_lem_354 (K := K) u _)

private theorem coeff_eq_of_witt_lem_72 {R : Type} [CommRing R] {n : ℕ} {a b : WittVector p R} (c
    : WittVector p R)
    (h : ∀ j < n, a.coeff j = b.coeff j) {k : ℕ} (hk : k < n) : (a * c).coeff k = (b *
        c).coeff k := by
  have ht : WittVector.truncate n a = WittVector.truncate n b := by
    ext i
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    exact h i i.2
  have h2 : WittVector.truncate n (a * c) = WittVector.truncate n (b * c) := by
      rw [map_mul, map_mul, ht]
  have h3 := congrArg (fun x => TruncatedWittVector.coeff (⟨k, hk⟩ : Fin n) x) h2
  simpa only [WittVector.coeff_truncate] using h3
end h_step_hyp_62332

def IsMvpolyPolyPrimeExistsPred64 : Prop :=
  ∀ (m N₁ p : ℕ) [Fact p.Prime], (N₁ + 2 * m + 4) ^ (4 * m + 2) < p → ∀ (K : Type) [Field K]
    [CharP K p] (Q : CoreArithmeticNs16 K fun _ : Fin 2 => m + 1) (γ : ℝ), Q ≠ 0 → Q ∈ submoduleAbsDef_16 p _ K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧
        δ ≤ (N₁ + 2 * m + 4) ^ (4 * m + 2) ∧ IsPolynomialRingsExistsPred102 p _ K h ∈ IsIdealSuppAbsExistsPred p (4 * m + 3) Q

theorem witt_subspace_prop_lem_868 (h_step_hyp_4898 : IsMvpolyPolyPrimeExistsPred64) (hC : IsWittSubmodulePrimeMemPred) (hR : IsPrimeInjLePred2) (hE :
    IsWittMvpolyPolyNePred2) (hI :
    IsPrimeSuppNePred2) : IsPrimeInjNeZeroPred := by
  intro p _ K _ _ _ ι _ _ N m CoreArithmeticNs3580 y hN hy hp P₀ γ hP0 h_mem_hyp_528 hγ PolynomialRingsNs1822 hNN j₁ j₂ hj
  have h_step_hyp_38216 : Monotone (wittSubspaceDef_172 p (fun _ : ι => m + 1) K (m + 1)
      Finset.univ).F := WittSubspaceNs372.mono_mem_lem_16
  obtain ⟨huni, h_step_hyp_3830, h_step_hyp_40868, artin_galois_le_lem_3434⟩ := hR p K ι N m y hN hy
  choose! c h_mem_hyp_3966 h_step_hyp_56272 hc0 using fun j (h : j ≠ j₁) => artin_galois_le_lem_3434 j₁ j h
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  set ξ := wittMvpolyPolyDef_20 p K m y j₁ with hξ
  set t := ξ.coeff 0 with ht
  set h_step_hyp_21938 := wittTeichmullerCoeffDef_2 p (m + 1) ξ with h_step_hyp_62314
  let s : Fin N → WittVector p (MvPolynomial (ConvexMeasureNs106 fun _ : Fin N => m + 1) (CoreArithmeticNs16 K fun _ : ι => m +
      1)) :=
    threeSiteGhzOrWittVar p (fun _ : Fin N => m + 1) (CoreArithmeticNs16 K fun _ : ι => m + 1)
  let h_ne_hyp_76 := Finset.univ.filter fun j : Fin N => j ≠ j₁ ∧ j ≠ j₂
  let polynomialRingsDef_1172 : WittVector p (CoreArithmeticNs16 K fun _ : ι => m + 1) →+*
      WittVector p (MvPolynomial (ConvexMeasureNs106 fun _ : Fin N => m + 1) (CoreArithmeticNs16 K fun _ : ι => m +
          1)) := WittVector.map C
  let a : Fin (N - 1) → WittVector p (MvPolynomial (ConvexMeasureNs106 fun _ : Fin N => m + 1) (CoreArithmeticNs16 K fun _ : ι =>
      m + 1)) :=
    fun b => polynomialRingsDef_1172 (c j₂ b) + ∑ j ∈ h_ne_hyp_76, polynomialRingsDef_1172 h_step_hyp_21938 * s j * polynomialRingsDef_1172 (c j b)
  let z := mvpolyPolyWittDef_10 p K (ConvexMeasureNs106 fun _ : Fin N => m + 1) m N y a
  have hz : ∀ i, z i = polynomialRingsDef_1172 (∑ b, c j₂ b * threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K (y b i)) +
      ∑ j ∈ h_ne_hyp_76, polynomialRingsDef_1172 h_step_hyp_21938 * s j * polynomialRingsDef_1172 (∑ b, c j b * threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K (y b i)) := by
    intro i
    simp only [z, mvpolyPolyWittDef_10, a, polynomialRingsDef_1172, map_sum, map_mul, add_mul, Finset.sum_add_distrib,
        Finset.sum_mul,
      Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => by ring
  have h_ne_hyp_90 : ∀ j ∈ h_ne_hyp_76, j ≠ j₁ ∧ j ≠ j₂ := fun j hj => (Finset.mem_filter.1 hj).2
  have h_step_hyp_60802 : z j₂ = polynomialRingsDef_1172 ξ := by
    rw [hz, h_step_hyp_56272 j₂ hj.symm j₂ hj.symm, if_pos rfl, Finset.sum_eq_zero fun j h_mem_hyp_3294 => ?_, add_zero]
    rw [h_step_hyp_56272 j (h_ne_hyp_90 j h_mem_hyp_3294).1 j₂ hj.symm, if_neg (Ne.symm (h_ne_hyp_90 j h_mem_hyp_3294).2), map_zero, mul_zero]
  have h_coeff_ne_hyp : ∀ i, i ≠ j₁ → i ≠ j₂ → z i = polynomialRingsDef_1172 (ξ * h_step_hyp_21938) * s i := by
    intro i hi1 norm_le_lem_352
    rw [hz, h_step_hyp_56272 j₂ hj.symm i hi1, if_neg norm_le_lem_352, map_zero, zero_add, Finset.sum_eq_single i]
    · rw [h_step_hyp_56272 i hi1 i hi1, if_pos rfl, map_mul]
      ring
    · intro j h_mem_hyp_3294 hji
      rw [h_step_hyp_56272 j (h_ne_hyp_90 j h_mem_hyp_3294).1 i hi1, if_neg (Ne.symm hji), map_zero, mul_zero]
    · intro h_step_hyp_10958
      exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi1, norm_le_lem_352⟩) h_step_hyp_10958
  have hs : ∀ v : ConvexMeasureNs106 (fun _ : Fin N => m + 1), (s v.1.1).coeff v.1.2 = X v := by
    intro v
    simp only [s, threeSiteGhzOrWittVar, WittVector.coeff_mk, dif_pos v.2] <;> rfl
  have deriv_card_coeff_prop_lem : ∀ v : ConvexMeasureNs106 (fun _ : Fin N => m + 1), v.1.1 ≠ j₁ → v.1.1 ≠ j₂ →
      (z v.1.1).coeff v.1.2 = C (t ^ ((m + 1) * p ^ v.1.2)) * X v := by
    intro v h1 h2
    rw [h_coeff_ne_hyp _ h1 h2]
    simp only [polynomialRingsDef_1172]
    rw [coeff_eq_of_witt_lem_72 (b := WittVector.map C (WittVector.teichmuller p t ^ (m + 1))) _
        (fun j hj => ?_) v.2]
    · rw [map_pow, WittVector.map_teichmuller, ← map_pow (WittVector.teichmuller p),
        WittJetPolynomials.witt_teichmuller_coeff_eq_lem_30, hs,
        ← map_pow, ← map_pow, ← pow_mul]
    · rw [WittVector.map_coeff, WittVector.map_coeff]
      exact congrArg C (witt_teichmuller_coeff_eq_zero_lem_8 p _ (m + 1) ξ j hj)
  have h_lt_hyp_1426 : ∀ x, WittVector.map constantCoeff (polynomialRingsDef_1172 x) = x := by
    intro x
    ext n
    simp [polynomialRingsDef_1172, WittVector.map_coeff]
  have hs0 : ∀ j, WittVector.map constantCoeff (s j) = 0 := by
    intro j
    refine WittVector.ext fun n => ?_
    simp only [s, threeSiteGhzOrWittVar, WittVector.map_coeff, WittVector.coeff_mk, WittVector.zero_coeff]
    split_ifs
    · exact constantCoeff_X (R := CoreArithmeticNs16 K fun _ : ι => m + 1) _
    · exact map_zero _
  have h_witt_hyp_22 : WittVector.map constantCoeff (z j₁) = ∑ b, c j₂ b * threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K (y
      b j₁) := by
    rw [hz, map_add, h_lt_hyp_1426, map_sum]
    simp only [map_mul, h_lt_hyp_1426, hs0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  have h_step_hyp_18602 := h_step_hyp_3830 j₁
  have matrix_linear_exists_lem_1318 : t ∈ (wittSubspaceDef_172 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F ((N - 1 : ℕ) : ℤ) := by
    simpa using h_step_hyp_18602 0 (Nat.zero_le _)
  have h_step_hyp_54690 : WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((m : ℤ) * ((N - 1 :
      ℕ) : ℤ)) m h_step_hyp_21938 := by
    rw [h_step_hyp_62314, wittTeichmullerCoeffDef_2]
    refine WittJetPolynomials.LinearRecurrenceNs54.core_arithmetic_prop_lem_8 fun i hi => ?_
    have hi' : i < m + 1 := Finset.mem_range.1 hi
    have h1 := (WittJetPolynomials.LinearRecurrenceNs54.witt_teichmuller_prop_lem_4 (p := p) (m := m) matrix_linear_exists_lem_1318).pow (m + 1 - 1 - i)
    have hsub : WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((N - 1 : ℕ) : ℤ) m
        (ξ - WittVector.teichmuller p t) := by
      rw [sub_eq_add_neg]
      exact h_step_hyp_18602.add (WittJetPolynomials.LinearRecurrenceNs54.witt_teichmuller_prop_lem_4 matrix_linear_exists_lem_1318).mvpoly_poly_eq_lem_14
    have h2 := hsub.mvpoly_poly_eq_lem_14.pow i
    have e : (m + 1 - 1 - i : ℕ) + i = m := by omega
    exact (h1.mul h2).core_arithmetic_eq_lem_216 (by rw [← add_mul, ← Nat.cast_add, e])
  have h_step_hyp_59778 : ∀ j, WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_1098 (σ := ConvexMeasureNs106 fun _ : Fin N => m + 1)
      (wittSubspaceDef_172 p (fun _ : ι => m + 1) K (m + 1) Finset.univ)) 0 m (s j) := by
    have hX1 : ∀ (v : ConvexMeasureNs106 fun _ : Fin N => m + 1) (β : CombinatoricsGraphNs4 fun _ : Fin N => m + 1),
        (X v : MvPolynomial (ConvexMeasureNs106 fun _ : Fin N => m + 1) (CoreArithmeticNs16 K fun _ : ι => m + 1)).coeff β ∈
          (wittSubspaceDef_172 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F 0 := by
      classical
      intro v β
      rw [coeff_X']
      split_ifs
      · exact (wittSubspaceDef_172 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).one
      · exact zero_mem _
    intro j k _
    show ∀ β, _
    intro β
    simp only [s, threeSiteGhzOrWittVar, WittVector.coeff_mk]
    split_ifs with hk
    · simpa using hX1 ⟨(j, k), hk⟩ β
    · simp
  have haI : ∀ b, WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_1098 (σ := ConvexMeasureNs106 fun _ : Fin N => m + 1)
      (wittSubspaceDef_172 p (fun _ : ι => m + 1) K (m + 1) Finset.univ)) (((m + 1) * (N - 1) : ℕ) : ℤ) m (a
          b) := by
    intro b
    have hm' := mono_prop_lem_14 (σ := ConvexMeasureNs106 fun _ : Fin N => m + 1) h_step_hyp_38216
    refine WittJetPolynomials.LinearRecurrenceNs54.add ?_ (WittJetPolynomials.LinearRecurrenceNs54.core_arithmetic_prop_lem_8 fun j h_mem_hyp_3294 => ?_)
    · have h0 : (0 : ℤ) ≤ ((N - 1 : ℕ) : ℤ) := by positivity
      have h1 : (0 : ℤ) ≤ (m : ℤ) := by positivity
      exact (witt_mvpoly_poly_prop_lem_2 (h_mem_hyp_3966 j₂ hj.symm b)).mono hm' (by push_cast; nlinarith)
    · exact (((witt_mvpoly_poly_prop_lem_2 h_step_hyp_54690).mul (h_step_hyp_59778 j)).mul (witt_mvpoly_poly_prop_lem_2 (h_mem_hyp_3966 j (h_ne_hyp_90 j h_mem_hyp_3294).1 b))).core_arithmetic_eq_lem_216 (by
        push_cast; ring)
  obtain ⟨h_le_hyp_14380, hex⟩ := hI p K N m j₁ j₂ hj P₀
  obtain ⟨b₀, h_step_hyp_33138, h_step_hyp_25916, hPb⟩ := hex hP0
  set w := IsPrimeSpectrumIdealNormIdealExistsPred30 m j₁ j₂ p b₀ with hw
  set PolynomialRingsNs1260 := coeffDef_86 m j₁ j₂ K b₀ P₀ with h_step_hyp_51788
  let u : Fin 2 → WittVector p (CoreArithmeticNs16 K fun _ : ι => m + 1) := ![∑ b, c j₂ b * threeSiteGhzOrWittVar p (fun _ : ι => m +
      1) K (y b j₁), ξ]
  have hK1 : ∀ I₂ : CombinatoricsGraphNs4 fun _ : Fin 2 => m + 1, deg_ne_lem p 1 I₂ ≤ 4 * m + 3 →
      t ^ ((m + 1) * w) * ev K (fun _ : Fin 2 => m + 1) u (D p K I₂ PolynomialRingsNs1260) ∈
        PolynomialRingsNs1822 * IsSubmoduleAbsLePred p (fun _ : ι => m + 1) K 1 (((m + 1) * (N - 1) : ℕ) * γ) := by
    intro I₂ hI₂
    have key := hE p K (CoreArithmeticNs16 K fun _ : ι => m + 1) N m j₁ j₂ hj P₀ b₀ h_step_hyp_33138 h_step_hyp_25916 u t z (by
        simpa [u] using h_witt_hyp_22)
      (by simpa [u, polynomialRingsDef_1172] using h_step_hyp_60802) deriv_card_coeff_prop_lem I₂
    rw [← hw, ← h_step_hyp_51788] at key
    rw [← key]
    refine hC p K ι N m y _ γ PolynomialRingsNs1822 ?_ ?_ (ConvexMeasureNs106 fun _ : Fin N => m + 1) ((m + 1) * (N - 1)) a
      (fun b j hj β => haI b j hj β) b₀
    · have h1 := witt_subspace_mem_lem_86 (ω := 1) (Finsupp.mapDomain (matrixLinearDef_412 m j₁ j₂) I₂) h_mem_hyp_528
      refine supp_iff_lem_50.2 fun a' ha' => ?_
      rw [supp_iff_lem_32.1 h1 a' ha']
      have := witt_subspace_le_lem_98 (p := p) (ω := (1 : Fin N → ℝ)) (fun _ => zero_le_one) (Finsupp.mapDomain
          (matrixLinearDef_412 m j₁ j₂) I₂)
      linarith
    · intro a'
      exact hNN a' _ (by rw [witt_subspace_eq_lem_474]; exact hI₂)
  have hγ' := h_le_hyp_14380 b₀ γ h_step_hyp_33138 h_mem_hyp_528
  rw [← hw, ← h_step_hyp_51788] at hγ'
  have h_eq_hyp_7056 : (0 : ℝ) < p := by exact_mod_cast hp0
  have hpne : (p : ℝ) ≠ 0 := h_eq_hyp_7056.ne'
  have h_le_hyp_14758 : 0 ≤ γ - (w : ℝ) * p / (p : ℝ) ^ (m + 1) := by
    obtain ⟨a', ha'⟩ := MvPolynomial.support_nonempty.2 hPb
    rw [← supp_iff_lem_32.1 hγ' a' ha']
    exact witt_subspace_le_lem_98 (fun _ => zero_le_one) a'
  have hw0 : (0 : ℝ) ≤ (w : ℝ) * p / (p : ℝ) ^ (m + 1) := by positivity
  obtain ⟨h₀, δ₀, hh₀, h_step_hyp_11808, hδ₀, h_step_hyp_13472⟩ :=
    h_step_hyp_4898 m CoreArithmeticNs3580 p ((Nat.le_add_right _ _).trans_lt hp) K PolynomialRingsNs1260 _ hPb hγ' (by linarith)
  have hgr := submodule_abs_exists_lem_22 hγ' (witt_subspace_mem_of_mvpoly_poly_lem_142 (fun _ => Nat.le_add_left 1 m) h_step_hyp_11808) h_step_hyp_13472
  have hu : ∀ l, WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((N : ℕ) : ℤ) m (u
      l) := by
    intro l
    fin_cases l
    · show WittJetPolynomials.LinearRecurrenceNs54 _ ((N : ℕ) : ℤ) m (∑ b, c j₂ b * threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K (y b j₁))
      exact WittJetPolynomials.LinearRecurrenceNs54.core_arithmetic_prop_lem_8 fun b _ => ((h_mem_hyp_3966 j₂ hj.symm b).mul (huni _)).core_arithmetic_eq_lem_216
        (show ((N - 1 : ℕ) : ℤ) + 1 = ((N : ℕ) : ℤ) by omega)
    · show WittJetPolynomials.LinearRecurrenceNs54 _ ((N : ℕ) : ℤ) m ξ
      exact h_step_hyp_18602.mono h_step_hyp_38216 (show ((N - 1 : ℕ) : ℤ) ≤ ((N : ℕ) : ℤ) by omega)
  have h_eq_hyp_1326 : t ^ ((m + 1) * w) * ev K (fun _ : Fin 2 => m + 1) u (IsPolynomialRingsExistsPred102 p (fun _ : Fin 2 => m + 1)
      K h₀) ∈
      PolynomialRingsNs1822 * IsSubmoduleAbsLePred p (fun _ : ι => m + 1) K 1 (((m + 1) * (N - 1) : ℕ) * γ + (N : ℝ) * δ₀) := by
    have hsub : Submodule.span K {x | ∃ I : CombinatoricsGraphNs4 fun _ : Fin 2 => m + 1, deg_ne_lem p 1 I ≤ 4 * m + 3 ∧
        ∃ A ∈ IsSubmoduleAbsLePred p (fun _ : Fin 2 => m + 1) K 1 δ₀, x = D p K I PolynomialRingsNs1260 * A} ≤
        Submodule.comap ((LinearMap.mulLeft K (t ^ ((m + 1) * w))).comp (ev K (fun _ : Fin 2 => m
            + 1) u).toLinearMap)
          (PolynomialRingsNs1822 * IsSubmoduleAbsLePred p (fun _ : ι => m + 1) K 1 (((m + 1) * (N - 1) : ℕ) * γ + (N : ℝ) * δ₀)) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨I₂, hI₂, A, hA, rfl⟩
      show t ^ ((m + 1) * w) * ev K (fun _ : Fin 2 => m + 1) u (D p K I₂ PolynomialRingsNs1260 * A) ∈
        PolynomialRingsNs1822 * IsSubmoduleAbsLePred p (fun _ : ι => m + 1) K 1 (((m + 1) * (N - 1) : ℕ) * γ + (N : ℝ) * δ₀)
      rw [map_mul, ← mul_assoc]
      have h1 := hK1 I₂ hI₂
      have h2 : ev K (fun _ : Fin 2 => m + 1) u A ∈ IsSubmoduleAbsLePred p (fun _ : ι => m + 1) K 1 ((N : ℕ) * (δ₀
          : ℝ)) :=
        WittSubspaceNs372.witt_subspace_mem_of_coeff_lem_10 (fun _ => le_rfl) hu hA
      have h3 := Submodule.mul_mem_mul h1 h2
      rw [mul_assoc] at h3
      exact (Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul ha (witt_subspace_le_lem_880 _ _ hb)) h3
    exact hsub hgr
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ev K (fun _ : Fin 2 => m + 1) u (IsPolynomialRingsExistsPred102 p (fun _ : Fin 2 => m + 1) K h₀) =
      aeval ![-IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K (mvpolyPolyMatrixDef_100 K y j₂), IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K (mvpolyPolyMatrixDef_100 K y
          j₁)] h₀ := by
    rw [coeff_eq_of_mvpoly_poly_lem_286]
    refine congrArg (fun f => aeval f h₀) (funext fun l => ?_)
    fin_cases l
    · show (∑ b, c j₂ b * threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 ^ p ^ m =
        -IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K (mvpolyPolyMatrixDef_100 K y j₂)
      rw [hc0 j₂ hj.symm, h_step_hyp_40868 j₂, neg_pow, neg_one_pow_char_pow, neg_one_mul]
    · show ξ.coeff 0 ^ p ^ m = IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K (mvpolyPolyMatrixDef_100 K y j₁)
      rw [h_step_hyp_40868 j₁]
  have hP : 0 < p ^ m := pow_pos hp0 m
  have hdm := Nat.div_add_mod ((m + 1) * w + p ^ m - 1) (p ^ m)
  have absDef_164 := Nat.mod_lt ((m + 1) * w + p ^ m - 1) hP
  set E := ((m + 1) * w + p ^ m - 1) / p ^ m with h_tot_deg_le_hyp_34
  have h_mem_hyp_2902 : w ≤ CoreArithmeticNs3580 * p ^ m := by
    have matrix_linear_eq_lem_7668 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos h_eq_hyp_7056 m
    have e : (w : ℝ) * p / (p : ℝ) ^ (m + 1) = w / (p : ℝ) ^ m := by
      rw [pow_succ]
      field_simp
    have h1 : (w : ℝ) / (p : ℝ) ^ m ≤ CoreArithmeticNs3580 := by linarith
    rw [div_le_iff₀ matrix_linear_eq_lem_7668] at h1
    exact_mod_cast h1
  have h_le_hyp_12308 : (m + 1) * w ≤ (m + 1) * (CoreArithmeticNs3580 * p ^ m) := Nat.mul_le_mul_left _ h_mem_hyp_2902
  have val_fld_2826 : (m + 1) * w ≤ p ^ m * E ∧ p ^ m * E - (m + 1) * w < p ^ m ∧ E ≤ (m + 1) * CoreArithmeticNs3580 := by
    have e : p ^ m * ((m + 1) * CoreArithmeticNs3580 + 1) = (m + 1) * (CoreArithmeticNs3580 * p ^ m) + p ^ m := by ring
    have h3 : p ^ m * E < p ^ m * ((m + 1) * CoreArithmeticNs3580 + 1) := by
      rw [e]
      generalize ((m + 1) * w + p ^ m - 1) % p ^ m = r at hdm absDef_164
      generalize p ^ m * E = MatrixLinearNs776 at hdm ⊢
      generalize (m + 1) * (CoreArithmeticNs3580 * p ^ m) = Y at h_le_hyp_12308 ⊢
      generalize (m + 1) * w = X at hdm h_le_hyp_12308
      generalize p ^ m = P at hdm absDef_164 hP ⊢
      omega
    refine ⟨?_, ?_, Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left h3)⟩
    · generalize ((m + 1) * w + p ^ m - 1) % p ^ m = r at hdm absDef_164
      generalize p ^ m * E = MatrixLinearNs776 at hdm ⊢
      generalize (m + 1) * w = X at hdm ⊢
      generalize p ^ m = P at hdm absDef_164 hP ⊢
      omega
    · generalize ((m + 1) * w + p ^ m - 1) % p ^ m = r at hdm absDef_164
      generalize p ^ m * E = MatrixLinearNs776 at hdm ⊢
      generalize (m + 1) * w = X at hdm ⊢
      generalize p ^ m = P at hdm absDef_164 hP ⊢
      omega
  obtain ⟨val_fld_2826, val_fld_1674, val_fld_2138⟩ := val_fld_2826
  refine ⟨X 0 ^ E * aeval ![-X 1, X 0] h₀, E + δ₀, ?_, ?_, ?_, ?_⟩
  · have hinv : aeval ![(X 1 : MvPolynomial (Fin 2) K), -X 0] (aeval ![(-X 1 : MvPolynomial (Fin
      2) K), X 0] h₀) = h₀ := by
      rw [← AlgHom.comp_apply, comp_aeval]
      have e : (fun i : Fin 2 => aeval ![(X 1 : MvPolynomial (Fin 2) K), -X 0]
          (![(-X 1 : MvPolynomial (Fin 2) K), X 0] i)) = (X : Fin 2 → MvPolynomial (Fin 2) K) := by
        funext i
        fin_cases i <;> simp
      rw [e, aeval_X_left_apply]
    refine mul_ne_zero (pow_ne_zero _ (X_ne_zero _)) fun h0 => hh₀ ?_
    rw [← hinv, h0, map_zero]
  · refine (isHomogeneous_X_pow (0 : Fin 2) E).mul (witt_subspace_prop_of_mvpoly_poly_lem_8 h_step_hyp_11808 _ fun i =>
      ?_)
    fin_cases i
    · simpa using (isHomogeneous_X K (1 : Fin 2)).neg
    · simpa using isHomogeneous_X K (0 : Fin 2)
  · unfold wittSubspaceDef_302
    generalize (CoreArithmeticNs3580 + 2 * m + 4) ^ (4 * m + 2) = B at hδ₀ ⊢
    generalize (m + 1) * CoreArithmeticNs3580 = CoreArithmeticNs3762 at val_fld_2138 ⊢
    omega
  · have matrix_linear_eq_lem_9940 : ∀ H : MvPolynomial (Fin 2) K, IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K (aeval ![mvpolyPolyMatrixDef_100 K y j₁, mvpolyPolyMatrixDef_100
      K y j₂] H) =
        aeval ![IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K (mvpolyPolyMatrixDef_100 K y j₁), IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K (mvpolyPolyMatrixDef_100 K y
            j₂)] H := by
      intro H
      rw [← AlgHom.comp_apply, comp_aeval]
      refine congrArg (fun f => aeval f H) (funext fun i => ?_)
      fin_cases i <;> simp
    have matrix_linear_eq_lem_662 : aeval ![IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K (mvpolyPolyMatrixDef_100 K y j₁), IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K (mvpolyPolyMatrixDef_100
        K y j₂)]
        (aeval ![(-X 1 : MvPolynomial (Fin 2) K), X 0] h₀) =
        aeval ![-IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K (mvpolyPolyMatrixDef_100 K y j₂), IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K (mvpolyPolyMatrixDef_100 K y
            j₁)] h₀ := by
      rw [← AlgHom.comp_apply, comp_aeval]
      refine congrArg (fun f => aeval f h₀) (funext fun i => ?_)
      fin_cases i <;> simp
    rw [matrix_linear_eq_lem_9940, map_mul, map_pow, aeval_X, matrix_linear_eq_lem_662, ← matrix_linear_eq_of_mvpoly_poly_lem_12]
    simp only [Matrix.cons_val_zero]
    rw [h_step_hyp_40868 j₁, ← hξ, ← ht, ← pow_mul, ← Nat.sub_add_cancel val_fld_2826, pow_add, mul_assoc]
    set r := p ^ m * E - (m + 1) * w with hr
    have matrix_linear_mem_lem_1702 : t ^ r ∈ IsSubmoduleAbsLePred p (fun _ : ι => m + 1) K 1 ((r : ℝ) * (((N - 1 : ℕ) : ℝ) * p / (p : ℝ)
        ^ (m + 1))) := by
      have h1 := WittSubspaceNs372.matrix_linear_mem_lem_2724 (fun _ => le_rfl) matrix_linear_exists_lem_1318
      rw [WittSubspaceNs372.witt_subspace_eq_lem_980, Int.cast_natCast] at h1
      exact abs_mem_lem_232 h1 _
    have IsPolyCoeffNatDegLePred6 : (((m + 1) * (N - 1) : ℕ) : ℝ) * γ + (N : ℝ) * δ₀ +
        (r : ℝ) * (((N - 1 : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1)) ≤ (wittSubspaceDef_252 N m CoreArithmeticNs3580 : ℝ) := by
      have matrix_linear_eq_lem_7668 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos h_eq_hyp_7056 m
      have h_eq_hyp_2206 : (r : ℝ) * (((N - 1 : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1)) ≤ ((N - 1 : ℕ) : ℝ) := by
        have e : (r : ℝ) * (((N - 1 : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1)) = ((N - 1 : ℕ) : ℝ) * (r /
            (p : ℝ) ^ m) := by
          rw [pow_succ]
          field_simp
        have h5 : (r : ℝ) / (p : ℝ) ^ m ≤ 1 := by
          rw [div_le_one matrix_linear_eq_lem_7668]
          exact_mod_cast val_fld_1674.le
        rw [e]
        exact mul_le_of_le_one_right (by positivity) h5
      have h_eq_hyp_3928 : (m + 1) * (N - 1) * CoreArithmeticNs3580 + N * wittSubspaceDef_302 m CoreArithmeticNs3580 + (N -
          1) ≤ wittSubspaceDef_252 N m CoreArithmeticNs3580 := by
        unfold wittSubspaceDef_252
        have h3 : N ≤ 4 * N * (m + 1) :=
          (Nat.le_mul_of_pos_left N (by norm_num)).trans (Nat.le_mul_of_pos_right _ m.succ_pos)
        have h2 : (m + 1) * (N - 1) ≤ 4 * N * (m + 1) := by
          rw [mul_comm]
          exact Nat.mul_le_mul_right _
            ((Nat.sub_le N 1).trans (Nat.le_mul_of_pos_left N (by norm_num)))
        have core_arithmetic_eq_lem_23628 : (m + 1) * (N - 1) * CoreArithmeticNs3580 ≤ 4 * N * (m + 1) * CoreArithmeticNs3580 := Nat.mul_le_mul_right _ h2
        have h7 : N * wittSubspaceDef_302 m CoreArithmeticNs3580 ≤ 4 * N * (m +
            1) * wittSubspaceDef_302 m CoreArithmeticNs3580 := Nat.mul_le_mul_right _ h3
        have h_dvd_hyp_98 : N - 1 ≤ 4 * N * (m + 1) := (Nat.sub_le N 1).trans h3
        have e : 4 * N * (m + 1) * (wittSubspaceDef_302 m CoreArithmeticNs3580 + CoreArithmeticNs3580 + 1) =
            4 * N * (m + 1) * wittSubspaceDef_302 m CoreArithmeticNs3580 + 4 * N * (m + 1) * CoreArithmeticNs3580 + 4 * N * (m +
                1) := by ring
        rw [e]
        linarith
      have h_le_hyp_3286 : ((((m + 1) * (N - 1) * CoreArithmeticNs3580 + N * wittSubspaceDef_302 m CoreArithmeticNs3580 + (N - 1) : ℕ)) :
          ℝ) ≤ wittSubspaceDef_252 N m CoreArithmeticNs3580 := by
        exact_mod_cast h_eq_hyp_3928
      have h_le_hyp_6670 : (δ₀ : ℝ) ≤ wittSubspaceDef_302 m CoreArithmeticNs3580 := by
        have : δ₀ ≤ wittSubspaceDef_302 m CoreArithmeticNs3580 := hδ₀.trans (Nat.le_add_right _ _)
        exact_mod_cast this
      have h_lt_hyp_1422 : (((m + 1) * (N - 1) : ℕ) : ℝ) * γ ≤ (((m + 1) * (N - 1) : ℕ) : ℝ) * CoreArithmeticNs3580 :=
        mul_le_mul_of_nonneg_left hγ (by positivity)
      have h_le_hyp_2556 : (N : ℝ) * δ₀ ≤ N * wittSubspaceDef_302 m CoreArithmeticNs3580 := mul_le_mul_of_nonneg_left h_le_hyp_6670 (by
          positivity)
      push_cast at h_le_hyp_3286 h_lt_hyp_1422 ⊢
      linarith
    have hle : PolynomialRingsNs1822 * (IsSubmoduleAbsLePred p (fun _ : ι => m + 1) K 1 ((((m + 1) * (N - 1) : ℕ) : ℝ) * γ + (N : ℝ) *
        δ₀) *
        IsSubmoduleAbsLePred p (fun _ : ι => m + 1) K 1 ((r : ℝ) * (((N - 1 : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1)))) ≤
        PolynomialRingsNs1822 * IsSubmoduleAbsLePred p (fun _ : ι => m + 1) K 1 (wittSubspaceDef_252 N m CoreArithmeticNs3580 : ℝ) :=
      Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul ha (((witt_subspace_le_lem_880 _ _).trans
          (submodule_le_lem_158 IsPolyCoeffNatDegLePred6)) hb)
    have h4 := Submodule.mul_mem_mul h_eq_hyp_1326 matrix_linear_mem_lem_1702
    rw [mul_assoc] at h4
    rw [show t ^ r * (t ^ ((m + 1) * w) * ev K (fun _ : Fin 2 => m + 1) u (IsPolynomialRingsExistsPred102 p (fun _ : Fin 2 =>
        m + 1) K h₀)) =
      t ^ ((m + 1) * w) * ev K (fun _ : Fin 2 => m + 1) u (IsPolynomialRingsExistsPred102 p (fun _ : Fin 2 => m + 1) K
          h₀) * t ^ r from
      mul_comm _ _]
    exact hle h4

end ExplicitBounds.WittSubspaceNs696
