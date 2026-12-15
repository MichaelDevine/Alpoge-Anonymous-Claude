import Proofs.WittSubspace.WittSubspaceNs392DefsWittSubspace748

open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

namespace Arithmetic2.WittSubspaceNs392

variable {p : ℕ} {K : Type} [Field K] {m : ℕ}

private theorem witt_subspace_eq_lem_2940 {σ : Type} (s : ℤ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => s * (w v : ℤ)) a = s * Finsupp.weight w a := by
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]

private theorem witt_subspace_eq_lem_2394 (b : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) :
    Finsupp.weight (fun v : ConvexMeasureNs106 (primeDef_54 2 (m + 1)) => if v.1 = (0, 0) then 1 else 0) b =
      b ⟨(0, 0), Nat.succ_pos m⟩ := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finset.sum_eq_single ⟨(0, 0), Nat.succ_pos m⟩]
  · simp
  · intro v _ core_arithmetic_eq_lem_15176
    rw [ite_eq_right_iff.2 fun h => absurd (Subtype.ext h) core_arithmetic_eq_lem_15176]
    simp
  · intro h
    simp [Finsupp.notMem_support_iff.1 h]

private theorem supp_le_of_coeff_lem_4 {u ω : ConvexMeasureNs106 (primeDef_54 2 (m + 1)) → ℤ}
    {z : ArtinGaloisNs1088 p (Fin 2) (CoreArithmeticNs16 K (primeDef_54 2 (m + 1)))}
    (hz : ∀ v : ConvexMeasureNs106 (primeDef_54 2 (m + 1)), (z v.1.1).coeff v.1.2 ∈ (WittJetPolynomials.mvpolyPolyDef_300 K u).F (ω v))
    (a : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) :
    ∀ b ∈ (ev K _ z (monomial a 1)).support, Finsupp.weight u b ≤ Finsupp.weight ω a := by
  refine WittJetPolynomials.supp_iff_of_mvpoly_poly_lem_8.1 (WittJetPolynomials.FilteredRingGrading.mvpoly_poly_supp_eq_lem _ (fun r => ?_) ω _ _ _ (fun v _ => hz v) fun b hb => ?_)
  · rw [algebraMap_eq]; exact WittJetPolynomials.polynomial_rings_mem_lem_514 u r
  · rw [Finset.mem_singleton.1 (support_monomial_subset hb)]

private theorem coeff_eq_lem_890 :
    (threeSiteGhzOrWittVar p (primeDef_54 2 (m + 1)) K 0).coeff 0 = (X ⟨(0, 0), Nat.succ_pos m⟩ : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))) := by
  simp [threeSiteGhzOrWittVar]

private theorem coeff_mem_lem_102 {u : ConvexMeasureNs106 (primeDef_54 2 (m + 1)) → ℤ} {c : ℕ → ℤ} (h₀ : 0 ≤ c 0)
    (h : ∀ j (hj : j < m + 1), 0 < j → u ⟨(0, j), hj⟩ ≤ c j) (j : ℕ) :
    (WittJetPolynomials.core_arithmetic_eq_lem_7168 p (threeSiteGhzOrWittVar p (primeDef_54 2 (m + 1)) K 0).coeff).coeff j ∈ (WittJetPolynomials.mvpolyPolyDef_300 K u).F (c j) := by
  simp only [WittJetPolynomials.core_arithmetic_eq_lem_7168, threeSiteGhzOrWittVar, WittVector.coeff_mk]
  split_ifs with h₁ h₂
  · subst h₁; exact WittJetPolynomials.mono_mem_lem_14 u h₀ (WittJetPolynomials.mvpolyPolyDef_300 K u).one
  · exact WittJetPolynomials.mono_mem_lem_14 u (h j h₂ (Nat.pos_of_ne_zero h₁)) (WittJetPolynomials.polynomial_rings_mem_lem_580 u _)
  · exact zero_mem _

private theorem coeff_mem_lem_216 {u : ConvexMeasureNs106 (primeDef_54 2 (m + 1)) → ℤ} {c : ℕ → ℤ}
    (h : ∀ j (hj : j < m + 1), u ⟨(1, j), hj⟩ ≤ c j) (j : ℕ) :
    (threeSiteGhzOrWittVar p (primeDef_54 2 (m + 1)) K 1).coeff j ∈ (WittJetPolynomials.mvpolyPolyDef_300 K u).F (c j) := by
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk]
  split_ifs with h₁
  · exact WittJetPolynomials.mono_mem_lem_14 u (h j h₁) (WittJetPolynomials.polynomial_rings_mem_lem_580 u _)
  · exact zero_mem _

private theorem witt_subspace_prop_of_witt_teichmuller_lem [Fact p.Prime] (e : ℕ) {u ω : ConvexMeasureNs106 (primeDef_54 2 (m + 1)) → ℤ}
    (h₀ : ∀ j (hj : j < m + 1),
      (WittVector.teichmuller p (X ⟨(0, 0), Nat.succ_pos m⟩ : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))) *
        WittJetPolynomials.core_arithmetic_eq_lem_7168 p (threeSiteGhzOrWittVar p (primeDef_54 2 (m + 1)) K 0).coeff ^ e).coeff j ∈
        (WittJetPolynomials.mvpolyPolyDef_300 K u).F (ω ⟨(0, j), hj⟩))
    (h₁ : ∀ j (hj : j < m + 1),
      (threeSiteGhzOrWittVar p (primeDef_54 2 (m + 1)) K 1).coeff j ∈ (WittJetPolynomials.mvpolyPolyDef_300 K u).F (ω ⟨(1, j), hj⟩))
    (a : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) :
    ∀ b ∈ (artin_galois_eq_lem_7100 p K m e (monomial a 1)).support, Finsupp.weight u b ≤ Finsupp.weight ω a := by
  rw [artin_galois_eq_lem_7100, coeff_eq_lem_890]
  refine supp_le_of_coeff_lem_4 (fun v => ?_) a
  obtain ⟨⟨l, j⟩, hj⟩ := v
  fin_cases l
  · exact h₀ j hj
  · exact h₁ j hj

private theorem supp_le_of_prime_lem_4 [Fact p.Prime] [CharP K p] (s : ℤ) (e : ℕ)
    (a : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) :
    ∀ b ∈ (artin_galois_eq_lem_7100 p K m e (monomial a 1)).support,
      s * b ⟨(0, 0), Nat.succ_pos m⟩ ≤ s * absDef_436 p a 0 := by
  intro b hb
  let u : ConvexMeasureNs106 (primeDef_54 2 (m + 1)) → ℤ := fun v => s * ((if v.1 = (0, 0) then 1 else 0 : ℕ) : ℤ)
  have hW : WittJetPolynomials.LinearRecurrenceNs54 (WittJetPolynomials.mvpolyPolyDef_300 K u) 0 m (WittJetPolynomials.core_arithmetic_eq_lem_7168 p (threeSiteGhzOrWittVar p (primeDef_54 2 (m + 1)) K 0).coeff) :=
    fun j _ =>
      coeff_mem_lem_102 (m := m) (c := fun j => 0 * (p : ℤ) ^ j) (by simp)
        (fun j hj prop_fld_236 => by simp [u, prop_fld_236.ne']) j
  have hz := (WittJetPolynomials.LinearRecurrenceNs54.witt_teichmuller_prop_lem_4 (m := m) (p := p)
    (WittJetPolynomials.polynomial_rings_mem_lem_580 (R := K) u ⟨(0, 0), Nat.succ_pos m⟩)).mul
    (hW.pow e)
  have := witt_subspace_prop_of_witt_teichmuller_lem (u := u)
    (ω := fun v => s * ((if v.1.1 = 0 then p ^ v.1.2 else 0 : ℕ) : ℤ)) e
    (fun j hj => by simpa [u] using hz j (Nat.lt_succ_iff.mp hj))
    (fun j hj => by
      simpa [u] using
        coeff_mem_lem_216 (m := m) (u := u) (c := fun _ => 0) (fun j hj => by simp [u]) j)
    a b hb
  rwa [witt_subspace_eq_lem_2940, witt_subspace_eq_lem_2940, witt_subspace_eq_lem_2394] at this

private theorem supp_le_of_prime_lem_12 [Fact p.Prime] [CharP K p] (s : ℤ) (e : ℕ)
    (a : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) :
    ∀ b ∈ (artin_galois_eq_lem_7100 p K m e (monomial a 1)).support, s * absDef_436 p b 1 ≤ s * absDef_436 p a 1 := by
  intro b hb
  let u : ConvexMeasureNs106 (primeDef_54 2 (m + 1)) → ℤ := fun v => s * ((if v.1.1 = 1 then p ^ v.1.2 else 0 : ℕ) : ℤ)
  have hW : WittJetPolynomials.LinearRecurrenceNs54 (WittJetPolynomials.mvpolyPolyDef_300 K u) 0 m (WittJetPolynomials.core_arithmetic_eq_lem_7168 p (threeSiteGhzOrWittVar p (primeDef_54 2 (m + 1)) K 0).coeff) :=
    fun j _ =>
      coeff_mem_lem_102 (m := m) (c := fun j => 0 * (p : ℤ) ^ j) (by simp)
        (fun j hj _ => by simp [u]) j
  have hz := (WittJetPolynomials.LinearRecurrenceNs54.witt_teichmuller_prop_lem_4 (m := m) (p := p)
    (WittJetPolynomials.polynomial_rings_mem_lem_580 (R := K) u ⟨(0, 0), Nat.succ_pos m⟩)).mul
    (hW.pow e)
  have := witt_subspace_prop_of_witt_teichmuller_lem (u := u) (ω := u) e
    (fun j hj => by simpa [u] using hz j (Nat.lt_succ_iff.mp hj))
    (fun j hj => by
      simpa [u] using coeff_mem_lem_216 (m := m) (u := u) (c := fun j => s * (p : ℤ) ^ j)
        (fun j hj => by simp [u]) j) a b hb
  rwa [witt_subspace_eq_lem_2940, witt_subspace_eq_lem_2940] at this

private theorem supp_le_of_prime_lem_10 [Fact p.Prime] [CharP K p] (a : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) :
    ∀ b ∈ (artin_galois_eq_lem_7100 p K m 1 (monomial a 1)).support, absDef_436 p b 0 ≤ 2 * absDef_436 p a 0 := by
  intro b hb
  let u : ConvexMeasureNs106 (primeDef_54 2 (m + 1)) → ℤ := fun v => 1 * ((if v.1.1 = 0 then p ^ v.1.2 else 0 : ℕ) : ℤ)
  have hW : WittJetPolynomials.LinearRecurrenceNs54 (WittJetPolynomials.mvpolyPolyDef_300 K u) 1 m (WittJetPolynomials.core_arithmetic_eq_lem_7168 p (threeSiteGhzOrWittVar p (primeDef_54 2 (m + 1)) K 0).coeff) :=
    fun j _ =>
      coeff_mem_lem_102 (m := m) (c := fun j => 1 * (p : ℤ) ^ j) (by simp)
        (fun j hj _ => by simp [u]) j
  have hz := (WittJetPolynomials.LinearRecurrenceNs54.witt_teichmuller_prop_lem_4 (m := m) (p := p)
    (WittJetPolynomials.polynomial_rings_mem_lem_580 (R := K) u ⟨(0, 0), Nat.succ_pos m⟩)).mul
    (hW.pow 1)
  have := witt_subspace_prop_of_witt_teichmuller_lem (u := u)
    (ω := fun v => 2 * ((if v.1.1 = 0 then p ^ v.1.2 else 0 : ℕ) : ℤ)) 1
    (fun j hj => by
      convert hz j (Nat.lt_succ_iff.mp hj) using 2
      simp [u])
    (fun j hj => by
      simpa [u] using
        coeff_mem_lem_216 (m := m) (u := u) (c := fun _ => 0) (fun j hj => by simp [u]) j)
    a b hb
  rw [witt_subspace_eq_lem_2940, witt_subspace_eq_lem_2940, one_mul] at this
  unfold absDef_436
  exact_mod_cast this

private theorem supp_le_of_prime_lem [Fact p.Prime] [CharP K p] (e : ℕ) (a : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) :
    ∀ b ∈ (artin_galois_eq_lem_7100 p K m e (monomial a 1)).support, wittSubspaceDef_368 p m b ≤ wittSubspaceDef_368 p m a := by
  intro b hb
  let u : ConvexMeasureNs106 (primeDef_54 2 (m + 1)) → ℤ := fun v => ((v.1.2 * p ^ v.1.2 : ℕ) : ℤ)
  have hm := WittJetPolynomials.mono_mem_lem_14 (R := K) u
  have hW : WittJetPolynomials.WittSubspaceNs982 (WittJetPolynomials.mvpolyPolyDef_300 K u) 0 m (WittJetPolynomials.core_arithmetic_eq_lem_7168 p (threeSiteGhzOrWittVar p (primeDef_54 2 (m + 1)) K 0).coeff) :=
    fun j _ =>
      coeff_mem_lem_102 (m := m) (c := fun j => (0 + j) * (p : ℤ) ^ j) (by simp)
        (fun j hj _ => by simp [u]) j
  have hT : WittJetPolynomials.WittSubspaceNs982 (WittJetPolynomials.mvpolyPolyDef_300 K u) 0 m
      (WittVector.teichmuller p (X ⟨(0, 0), Nat.succ_pos m⟩ : CoreArithmeticNs16 K (primeDef_54 2 (m + 1)))) :=
    WittJetPolynomials.LinearRecurrenceNs54.toR hm
      (WittJetPolynomials.LinearRecurrenceNs54.witt_teichmuller_prop_lem_4 (by simpa [u] using WittJetPolynomials.polynomial_rings_mem_lem_580 (R := K) u ⟨(0, 0), Nat.succ_pos m⟩))
  have hz := WittJetPolynomials.WittSubspaceNs982.mul hm hT (WittJetPolynomials.WittSubspaceNs982.pow hm hW e)
  have := witt_subspace_prop_of_witt_teichmuller_lem (u := u) (ω := u) e
    (fun j hj => by simpa [u] using hz j (Nat.lt_succ_iff.mp hj))
    (fun j hj => coeff_mem_lem_216 (m := m) (u := u) (c := fun j => ((j * p ^ j : ℕ) : ℤ))
      (fun j hj => le_rfl) j) a b hb
  rw [WittJetPolynomials.supp_sum_mem_lem_52, WittJetPolynomials.supp_sum_mem_lem_52] at this
  exact_mod_cast this

theorem witt_subspace_eq_lem_1044 : IsPrimeSuppLePred := by
  intro p _ K _ _ m e a
  refine ⟨fun b hb => ⟨?_, ?_, supp_le_of_prime_lem e a b hb⟩, fun b hb => ?_⟩
  · have h₁ := supp_le_of_prime_lem_4 1 e a b hb
    have h₂ := supp_le_of_prime_lem_4 (-1) e a b hb
    omega
  · have h₁ := supp_le_of_prime_lem_12 1 e a b hb
    have h₂ := supp_le_of_prime_lem_12 (-1) e a b hb
    omega
  · have h₁ := supp_le_of_prime_lem_4 1 1 a b hb
    have h₂ := supp_le_of_prime_lem_4 (-1) 1 a b hb
    have h₃ := supp_le_of_prime_lem_10 a b hb
    omega

end Arithmetic2.WittSubspaceNs392
