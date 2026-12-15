module
public import Proofs.PolynomialRings.AbelianHeightsWittSubspaceNs72

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2

private theorem log_le_lem_1324 (x : ℤ) : 0 ≤ artinGaloisDef x := Real.log_nonneg (le_max_left _ _)

private theorem matrix_linear_le_of_prime_lem_10 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type}
    [CommRing K] {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') : IsSubmoduleAbsLePred p dep K ω γ ≤ IsSubmoduleAbsLePred p dep K ω γ' :=
  fun _ hQ => supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hQ a ha).trans h

private theorem matrix_linear_le_of_prime_lem_36 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ φ : Type} (n : ℕ)
    {k k' : ℕ} (hk : k ≤ k') (r : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 K fun _ : ι => n)) (τ : ι → ℝ) {γ γ' : ℕ → ℝ}
    (hγ : ∀ j, γ j ≤ γ' j) (U : ℕ → φ → CoreArithmeticNs16 K fun _ : ι => n) :
    ∀ j, null p K n k r τ γ U j ≤ null p K n k' r τ γ' U j
  | 0 => le_rfl
  | j + 1 => by
    have hk' : IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 k ≤ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 k' :=
      matrix_linear_le_of_prime_lem_10 (by exact_mod_cast hk)
    have h0 : submoduleAbsDef_20 p K n k r ≤ submoduleAbsDef_20 p K n k' r := by
      unfold submoduleAbsDef_20
      exact Submodule.map_mono (inf_le_inf_left _ (matrix_linear_le_of_prime_lem_10 (by exact_mod_cast hk)))
    have ih := matrix_linear_le_of_prime_lem_36 p K n hk r τ hγ U j
    simp only [null]
    exact sup_le_sup ih (inf_le_inf (inf_le_inf hk' (matrix_linear_le_of_prime_lem_10 (hγ j)))
      (iInf_mono fun f => mul_le_mul' (sup_le_sup (sup_le_sup le_rfl h0) ih) hk'))

private theorem witt_subspace_mem_lem_518 (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (u : ι) :
    IsPolynomialRingsExistsPred102 p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) (X u) ∈
      IsSubmoduleAbsLePred p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) 1 1 := by
  have := Fintype.ofFinite ι
  classical
  have h := witt_subspace_mem_of_mvpoly_poly_lem_142 (p := p) (dep := fun _ : ι => 2) (K := MatrixLinearNs370.AlgClosureLoc6 p)
    (fun _ => by norm_num) (isHomogeneous_X (MatrixLinearNs370.AlgClosureLoc6 p) u)
  exact supp_iff_lem_50.2 fun a ha => by rw [supp_iff_lem_32.1 h a ha]; norm_num

private theorem mvpoly_poly_prop_lem_348 {ι : Type} (K Q : ℕ) (hK : 1 ≤ K) {J : ℝ} (matrix_eq_zero_lem_168 : 0 ≤ J) (u : ι) :
    ArtinGaloisNs60 K Q J (X u : MvPolynomial ι ℤ) := by
  classical
  refine ⟨(totalDegree_X u).le.trans hK, fun m => ?_⟩
  rw [coeff_X]
  split_ifs <;> simpa [artinGaloisDef] using matrix_eq_zero_lem_168

theorem matrix_linear_eq_lem_9238 : IsPolynomialRingsEqPred1272 := by
  intro h_step_hyp_10860 h_step_hyp_36676 h_step_hyp_10462 ι _ _ V k hk η hη
  obtain ⟨T, k₁, p₀, matrix_eq_zero_lem_168⟩ := h_step_hyp_36676 ι V (k + 1)
  obtain ⟨C₀, p₁, hT⟩ := h_step_hyp_10462 ι V (k + 1) T k₁
  set C : ℝ := max C₀ 0 with hC
  set a : ℕ := ⌈(C + 1) / η⌉₊ + 1 with ha
  have ha0 : 0 < a := Nat.succ_pos _
  have h_le_hyp_3042 : C + 1 ≤ a * η := by
    have h1 : (C + 1) / η ≤ a := by
      rw [ha]; push_cast; exact (Nat.le_ceil _).trans (by linarith)
    rwa [div_le_iff₀ hη] at h1
  obtain ⟨k', hk'⟩ := hT a ha0
  set D : ℕ := ∑ i, (V.eqn i).totalDegree with hD
  set K : ℕ := k + k' + a + p₀ + p₁ + Fintype.card ι + Fintype.card V.dependent + D + 2 with h_step_hyp_26958
  obtain ⟨J₀', Q, hQ⟩ := h_step_hyp_10860 ι V.dependent Unit 2 1 K (by omega) (by omega)
    (by simp; omega) (by norm_num) (by omega) (by omega)
  set L : ℝ := ∑ i, ∑ m ∈ (V.eqn i).support, artinGaloisDef ((V.eqn i).coeff m) with hL
  have h_le_hyp_4022 : 0 ≤ L := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun m _ => log_le_lem_1324 _
  refine ⟨max (max (J₀' : ℝ) (Q * L)) 1, ?_⟩
  intro J z τ u γ M hJ₀ hτ hz hzu hγ hM h_sum_hyp_274 h_matrix_hyp_10 hP
  have hJ1 : 1 ≤ J := (le_max_right _ _).trans hJ₀
  have h_lt_hyp_1466 : 0 < J := by linarith
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  by_contra hlt
  push Not at hlt
  have h_step_hyp_30148 : ∀ i, ArtinGaloisNs60 K Q J (V.eqn i) ∧ eval z (V.eqn i) = 0 := by
    intro i
    refine ⟨⟨?_, fun m => ?_⟩, hz i⟩
    · have : (V.eqn i).totalDegree ≤ D :=
        Finset.single_le_sum (f := fun i => (V.eqn i).totalDegree) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
      omega
    · have hm : artinGaloisDef ((V.eqn i).coeff m) ≤ L := by
        by_cases hm : m ∈ (V.eqn i).support
        · calc artinGaloisDef ((V.eqn i).coeff m) ≤ ∑ m ∈ (V.eqn i).support, artinGaloisDef ((V.eqn i).coeff m) :=
                Finset.single_le_sum (f := fun m => artinGaloisDef ((V.eqn i).coeff m))
                  (fun _ _ => log_le_lem_1324 _) hm
            _ ≤ L := Finset.single_le_sum
                (f := fun i => ∑ m ∈ (V.eqn i).support, artinGaloisDef ((V.eqn i).coeff m))
                (fun _ _ => Finset.sum_nonneg fun _ _ => log_le_lem_1324 _) (Finset.mem_univ i)
        · rw [notMem_support_iff.1 hm]; simpa [artinGaloisDef] using h_le_hyp_4022
      calc (Q : ℝ) * artinGaloisDef ((V.eqn i).coeff m) ≤ Q * L :=
            mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
        _ ≤ J := (le_max_right _ _).trans ((le_max_left _ _).trans hJ₀)
  have h_step_hyp_58670 : artinGaloisDef (z u) ≤ J / 4 := by
    have := (hτ u).1
    have := (hτ u).2.2
    nlinarith
  have h_eq_hyp_4880 : a * γ + C + 1 / (K : ℝ) ≤ a * (artinGaloisDef (z u) / J) := by
    have h1 : γ + η < artinGaloisDef (z u) / J := by rw [lt_div_iff₀ h_lt_hyp_1466]; exact hlt
    have h2 : 1 / (K : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hK1
    have h3 : (a : ℝ) * (γ + η) ≤ a * (artinGaloisDef (z u) / J) :=
      mul_le_mul_of_nonneg_left h1.le (Nat.cast_nonneg _)
    nlinarith
  obtain ⟨p, hp, h_not_hyp_164, h_eq_hyp_3408, h_step_hyp_34084⟩ := hQ J z V.eqn (fun _ _ => X u) (fun _ _ => a) τ
    (fun _ => a * γ + C) M ((le_max_left _ _).trans ((le_max_left _ _).trans hJ₀))
    (fun l => ⟨(hτ l).1, (hτ l).2.2⟩) h_step_hyp_30148
    (fun j _ => ⟨fun _ => ⟨mvpoly_poly_prop_lem_348 K Q (by omega) h_lt_hyp_1466.le u, show a ≤ K by omega, by simpa using hzu,
        by simpa using h_step_hyp_58670⟩, fun x y h => (h (Subsingleton.elim x y)).elim,
      by positivity, by simpa using h_eq_hyp_4880⟩)
    hM (h_matrix_hyp_10.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show k ≤ K by omega)) h_lt_hyp_1466.le))
  obtain ⟨P, R, h_mem_hyp_1110, h_mem_hyp_4110, h_mem_hyp_528, hPz, hPR⟩ := hP p (by omega) h_not_hyp_164
  have hA : P - IsPolynomialRingsExistsPred102 p _ _ (X u) * R ∈ IsSubmoduleAbsLePred p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) 1 (k + 1 : ℕ) := by
    refine Submodule.sub_mem _ (matrix_linear_le_of_prime_lem_10 (by push_cast; linarith) h_mem_hyp_1110) ?_
    exact matrix_linear_le_of_prime_lem_10 (by push_cast; linarith) (witt_subspace_mem_lem_190 (witt_subspace_mem_lem_518 p u) h_mem_hyp_4110)
  obtain ⟨B, hB, h_eq_hyp_9552⟩ := matrix_eq_zero_lem_168 p (by omega) _ hA fun S _ _ x hx => by
    rw [map_sub, hPR S x hx, sub_self]
  have hΔ : ¬ (p : ℤ) ∣ eval z V.Δ := fun h => h_not_hyp_164 (h.trans h_sum_hyp_274)
  obtain ⟨P', hP', h_eq_hyp_5210⟩ := hk' p (by omega) τ (fun l => ⟨(hτ l).2.1, by linarith [(hτ l).2.2]⟩)
    u γ P R B (matrix_linear_le_of_prime_lem_10 (by push_cast; linarith) h_mem_hyp_1110)
    (matrix_linear_le_of_prime_lem_10 (by push_cast; linarith) h_mem_hyp_4110) h_mem_hyp_528 hB h_eq_hyp_9552 z hz hΔ hPz
  apply h_eq_hyp_5210
  apply h_step_hyp_34084
  have hmono := matrix_linear_le_of_prime_lem_36 p (MatrixLinearNs370.AlgClosureLoc6 p) 2 (show k' ≤ K by omega) (V.primePrimeDef p) τ
    (γ := fun _ => a * γ + C₀) (γ' := fun _ => a * γ + C)
    (fun _ => by linarith [le_max_left C₀ 0])
    (fun _ (_ : Unit) => IsPolynomialRingsExistsPred102 p (fun _ : ι => 2) (MatrixLinearNs370.AlgClosureLoc6 p) (X u) ^ a) 1 hP'
  simp only [map_X]
  exact hmono

end Arithmetic2.AbelianHeights
