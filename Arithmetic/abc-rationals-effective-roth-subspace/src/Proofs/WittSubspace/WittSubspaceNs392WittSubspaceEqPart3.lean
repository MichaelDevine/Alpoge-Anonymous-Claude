import Proofs.WittSubspace.WittSubspaceNs392WittSubspaceEqPart4
import Proofs.WittSubspace.WittSubspaceNs882WittSubspace22

open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

namespace Arithmetic2.WittSubspaceNs392

variable {p : ℕ} {K : Type} [Field K] {m : ℕ}

private theorem witt_subspace_eq_lem_2478 (b : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) :
    Finsupp.weight (fun v : ConvexMeasureNs106 (primeDef_54 2 (m + 1)) => if v.1 = (0, 0) then 1 else 0) b =
      b ⟨(0, 0), Nat.succ_pos m⟩ := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finset.sum_eq_single ⟨(0, 0), Nat.succ_pos m⟩]
  · simp
  · intro v _ core_arithmetic_eq_lem_15176
    rw [ite_eq_right_iff.2 fun h => absurd (Subtype.ext h) core_arithmetic_eq_lem_15176]
    simp
  · intro h
    simp [Finsupp.notMem_support_iff.1 h]

private theorem coeff_mem_lem_216 {u : ConvexMeasureNs106 (primeDef_54 2 (m + 1)) → ℤ} {c : ℕ → ℤ}
    (hle : ∀ j (hj : j < m + 1), u ⟨(1, j), hj⟩ ≤ c j) (j : ℕ) :
    (threeSiteGhzOrWittVar p (primeDef_54 2 (m + 1)) K 1).coeff j ∈ (WittJetPolynomials.mvpolyPolyDef_300 K u).F (c j) := by
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk]
  split_ifs with hj
  · exact WittJetPolynomials.mono_mem_lem_14 u (hle j hj) (WittJetPolynomials.polynomial_rings_mem_lem_580 u _)
  · exact zero_mem _

private theorem witt_teichmuller_prop_of_prime_lem [Fact p.Prime] (e : ℕ) {u : ConvexMeasureNs106 (primeDef_54 2 (m + 1)) → ℤ} {δ : ℤ}
    (hδ : 0 ≤ δ)
    (hle : ∀ j (hj : j < m + 1), 0 < j → u ⟨(0, j), hj⟩ ≤ δ * (p : ℤ) ^ j) :
    WittJetPolynomials.LinearRecurrenceNs54 (WittJetPolynomials.mvpolyPolyDef_300 K u) (u ⟨(0, 0), Nat.succ_pos m⟩ + e * δ) m
      (WittVector.teichmuller p (X ⟨(0, 0), Nat.succ_pos m⟩ : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))) *
        WittJetPolynomials.core_arithmetic_eq_lem_7168 p (threeSiteGhzOrWittVar p (primeDef_54 2 (m + 1)) K 0).coeff ^ e) :=
  have matrix_linear_le_lem_796 : WittJetPolynomials.LinearRecurrenceNs54 (WittJetPolynomials.mvpolyPolyDef_300 K u) δ m (WittJetPolynomials.core_arithmetic_eq_lem_7168 p (threeSiteGhzOrWittVar p (primeDef_54 2 (m + 1)) K 0).coeff) :=
    fun j _ => coeff_mem_lem_168 0 (c := fun j => δ * (p : ℤ) ^ j) (by simpa using hδ) hle j
  (WittJetPolynomials.LinearRecurrenceNs54.witt_teichmuller_prop_lem_4 (WittJetPolynomials.polynomial_rings_mem_lem_580 u _)).mul (matrix_linear_le_lem_796.pow e)

private theorem witt_subspace_prop_of_witt_teichmuller_lem [Fact p.Prime] (e : ℕ) {u ω : ConvexMeasureNs106 (primeDef_54 2 (m + 1)) → ℤ}
    (h_eq_hyp_6100 : ∀ j (hj : j < m + 1),
      (WittVector.teichmuller p (X ⟨(0, 0), Nat.succ_pos m⟩ : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))) *
        WittJetPolynomials.core_arithmetic_eq_lem_7168 p (threeSiteGhzOrWittVar p (primeDef_54 2 (m + 1)) K 0).coeff ^ e).coeff j ∈
        (WittJetPolynomials.mvpolyPolyDef_300 K u).F (ω ⟨(0, j), hj⟩))
    (h_mem_hyp_2252 : ∀ j (hj : j < m + 1),
      (threeSiteGhzOrWittVar p (primeDef_54 2 (m + 1)) K 1).coeff j ∈ (WittJetPolynomials.mvpolyPolyDef_300 K u).F (ω ⟨(1, j), hj⟩))
    (a : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) :
    ∀ b ∈ (artin_galois_eq_lem_7100 p K m e (monomial a 1)).support, Finsupp.weight u b ≤ Finsupp.weight ω a := by
  rw [artin_galois_eq_lem_7100, WittSubspaceNs882.witt_coeff_eq_lem_34 (dep := primeDef_54 2 (m + 1)) (l := 0) (Nat.succ_pos m)]
  refine supp_le_of_coeff_lem (fun v => ?_) a
  obtain ⟨⟨l, j⟩, hj⟩ := v
  fin_cases l
  · exact h_eq_hyp_6100 j hj
  · exact h_mem_hyp_2252 j hj

private theorem supp_le_of_prime_lem_4 [Fact p.Prime] (s : ℤ) (e : ℕ)
    (a : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) :
    ∀ b ∈ (artin_galois_eq_lem_7100 p K m e (monomial a 1)).support,
      s * b ⟨(0, 0), Nat.succ_pos m⟩ ≤ s * absDef_436 p a 0 := by
  intro b hb
  let u : ConvexMeasureNs106 (primeDef_54 2 (m + 1)) → ℤ := fun v => s * ((if v.1 = (0, 0) then 1 else 0 : ℕ) : ℤ)
  have h_eq_hyp_6100 := witt_teichmuller_prop_of_prime_lem (p := p) (K := K) e (u := u) le_rfl fun j _ prop_fld_236 => by
    simp [u, prop_fld_236.ne']
  have h_step_hyp_44462 := witt_subspace_prop_of_witt_teichmuller_lem (u := u)
    (ω := fun v => s * ((if v.1.1 = 0 then p ^ v.1.2 else 0 : ℕ) : ℤ)) e
    (fun j hj => by simpa [u] using h_eq_hyp_6100 j (Nat.lt_succ_iff.mp hj))
    (fun j hj => by
      simpa [u] using
        coeff_mem_lem_216 (m := m) (u := u) (c := fun _ => 0) (fun j hj => by simp [u]) j)
    a b hb
  rwa [witt_subspace_eq_lem_736, witt_subspace_eq_lem_736, witt_subspace_eq_lem_2478] at h_step_hyp_44462

private theorem supp_le_of_prime_lem_2 [Fact p.Prime] (s : ℤ) (e : ℕ)
    (a : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) :
    ∀ b ∈ (artin_galois_eq_lem_7100 p K m e (monomial a 1)).support, s * absDef_436 p b 1 ≤ s * absDef_436 p a 1 := by
  intro b hb
  let u : ConvexMeasureNs106 (primeDef_54 2 (m + 1)) → ℤ := fun v => s * ((if v.1.1 = 1 then p ^ v.1.2 else 0 : ℕ) : ℤ)
  have h_eq_hyp_6100 := witt_teichmuller_prop_of_prime_lem (p := p) (K := K) e (u := u) le_rfl fun j _ _ => by simp [u]
  have h_step_hyp_44462 := witt_subspace_prop_of_witt_teichmuller_lem (u := u) (ω := u) e
    (fun j hj => by simpa [u] using h_eq_hyp_6100 j (Nat.lt_succ_iff.mp hj))
    (fun j hj => by
      simpa [u] using coeff_mem_lem_216 (m := m) (u := u) (c := fun j => s * (p : ℤ) ^ j)
        (fun j hj => by simp [u]) j) a b hb
  rwa [witt_subspace_eq_lem_736, witt_subspace_eq_lem_736] at h_step_hyp_44462

private theorem supp_le_of_prime_lem_6 [Fact p.Prime] (a : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) :
    ∀ b ∈ (artin_galois_eq_lem_7100 p K m 1 (monomial a 1)).support, absDef_436 p b 0 ≤ 2 * absDef_436 p a 0 := by
  intro b hb
  let u : ConvexMeasureNs106 (primeDef_54 2 (m + 1)) → ℤ := fun v => ((if v.1.1 = 0 then p ^ v.1.2 else 0 : ℕ) : ℤ)
  have h_eq_hyp_6100 := witt_teichmuller_prop_of_prime_lem (p := p) (K := K) 1 (u := u) zero_le_one fun j _ _ => by simp [u]
  have h_step_hyp_44462 := witt_subspace_prop_of_witt_teichmuller_lem (u := u)
    (ω := fun v => 2 * ((if v.1.1 = 0 then p ^ v.1.2 else 0 : ℕ) : ℤ)) 1
    (fun j hj => by simpa [u] using h_eq_hyp_6100 j (Nat.lt_succ_iff.mp hj))
    (fun j hj => by
      simpa [u] using
        coeff_mem_lem_216 (m := m) (u := u) (c := fun _ => 0) (fun j hj => by simp [u]) j)
    a b hb
  rw [witt_subspace_eq_lem_736, WittJetPolynomials.supp_sum_mem_lem_52] at h_step_hyp_44462
  unfold absDef_436
  exact_mod_cast h_step_hyp_44462

private theorem supp_le_of_prime_lem_8 [Fact p.Prime] [CharP K p] (e : ℕ) (a : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) :
    ∀ b ∈ (artin_galois_eq_lem_7100 p K m e (monomial a 1)).support, wittSubspaceDef_368 p m b ≤ wittSubspaceDef_368 p m a := by
  intro b hb
  let u : ConvexMeasureNs106 (primeDef_54 2 (m + 1)) → ℤ := fun v => ((v.1.2 * p ^ v.1.2 : ℕ) : ℤ)
  have hm := WittJetPolynomials.mono_mem_lem_14 (R := K) u
  have matrix_linear_le_lem_796 : WittJetPolynomials.WittSubspaceNs982 (WittJetPolynomials.mvpolyPolyDef_300 K u) 0 m (WittJetPolynomials.core_arithmetic_eq_lem_7168 p (threeSiteGhzOrWittVar p (primeDef_54 2 (m + 1)) K 0).coeff) :=
    fun j _ => by
      simpa using coeff_mem_lem_168 (dep := primeDef_54 2 (m + 1)) 0 (c := fun j => j * (p : ℤ) ^ j)
        (by simp) (fun j hj _ => by simp [u]) j
  have h_step_hyp_15174 : WittJetPolynomials.WittSubspaceNs982 (WittJetPolynomials.mvpolyPolyDef_300 K u) 0 m
      (WittVector.teichmuller p (X ⟨(0, 0), Nat.succ_pos m⟩ : CoreArithmeticNs16 K (primeDef_54 2 (m + 1)))) :=
    WittJetPolynomials.LinearRecurrenceNs54.toR hm
      (WittJetPolynomials.LinearRecurrenceNs54.witt_teichmuller_prop_lem_4 (by simpa [u] using WittJetPolynomials.polynomial_rings_mem_lem_580 (R := K) u ⟨(0, 0), Nat.succ_pos m⟩))
  have h_eq_hyp_6100 := WittJetPolynomials.WittSubspaceNs982.mul hm h_step_hyp_15174 (WittJetPolynomials.WittSubspaceNs982.pow hm matrix_linear_le_lem_796 e)
  have h_step_hyp_44462 := witt_subspace_prop_of_witt_teichmuller_lem (u := u) (ω := u) e
    (fun j hj => by simpa [u] using h_eq_hyp_6100 j (Nat.lt_succ_iff.mp hj))
    (fun j hj => coeff_mem_lem_216 (m := m) (u := u) (c := fun j => ((j * p ^ j : ℕ) : ℤ))
      (fun j hj => le_rfl) j) a b hb
  rw [WittJetPolynomials.supp_sum_mem_lem_52, WittJetPolynomials.supp_sum_mem_lem_52] at h_step_hyp_44462
  exact_mod_cast h_step_hyp_44462

theorem witt_subspace_eq_lem_1044 : IsPrimeSuppLePred := by
  intro p _ K _ _ m e a
  refine ⟨fun b hb => ⟨?_, ?_, supp_le_of_prime_lem_8 e a b hb⟩, fun b hb => ?_⟩
  · have hle := supp_le_of_prime_lem_4 1 e a b hb
    have IsSumExistsPred28 := supp_le_of_prime_lem_4 (-1) e a b hb
    omega
  · have hle := supp_le_of_prime_lem_2 1 e a b hb
    have IsSumExistsPred28 := supp_le_of_prime_lem_2 (-1) e a b hb
    omega
  ·
    have IsSumExistsPred28 := supp_le_of_prime_lem_4 (-1) 1 a b hb
    have h_step_hyp_57022 := supp_le_of_prime_lem_6 a b hb
    omega

end Arithmetic2.WittSubspaceNs392
