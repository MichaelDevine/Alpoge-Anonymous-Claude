import Proofs.WittSubspace.WittSubspaceDegreeNs4DerivTotDeg
import Proofs.MatrixLinear.WittSubspaceDegreeNs4WittSubspace606
import Proofs.WittSubspace.ExplicitBoundsWittSubspaceNs514
import Proofs.PolynomialRings.ExplicitBoundsMvpolyPoly858

noncomputable section

namespace ExplicitBounds.WittSubspaceDegreeNs4

open MvPolynomial WittJetPolynomials

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

section Ball

variable {S : Type} [CommRing S] {Φ : FilteredRingGrading S} {α m : ℕ}

private theorem witt_teichmuller_coeff_eq_lem_38 (w : WittVector p S) :
    WittVector.teichmuller p (w.coeff 0) + wittDef_62 p 0 (fun k => w.coeff (k + 1)) = w := by
  ext n
  rw [WittVector.coeff_add_of_disjoint]
  · rcases n with _ | n
    · simp [prime_coeff_eq_lem_4]
    · rw [WittVector.teichmuller_coeff_pos _ _ _ n.succ_pos, coeff_eq_lem_166, zero_add]
  · rintro (_ | n)
    · exact Or.inr (prime_coeff_eq_lem_4 _ _)
    · exact Or.inl (WittVector.teichmuller_coeff_pos _ _ _ n.succ_pos)

private theorem coeff_sum_mem_of_witt_mono_lem_2 (hΦ : Monotone Φ.F) {ι : Type} (t : Finset ι)
    (c : ι → WittVector p S) {γ τ : ℤ} {j : ℕ} (hj : j ≤ m)
    (h : ∀ i ∈ t, WittSubspaceNs514 p Φ α γ m (c i)) (hc : ∀ i ∈ t, (c i).coeff j ∈ Φ.F τ)
    (hτ : (γ - α + α * j) * (p : ℤ) ^ j ≤ τ) : (∑ i ∈ t, c i).coeff j ∈ Φ.F τ := by
  simpa using add_mem (hΦ hτ (WittSubspaceNs514.coeff_sum_mem_of_witt_mono_lem hΦ t c h hj)) (sum_mem hc)

private theorem witt_subspace_prop_of_witt_mvpoly_lem_42 [CharP S p] (hΦ : Monotone Φ.F) {Λ σ : Type} [CommRing Λ]
    [Fintype σ] (c : Λ →+* WittVector p S) (hc : ∀ x, WittSubspaceNs514 p Φ α 0 m (c x)) {κ δ g : ℕ}
    {a h : σ → WittVector p S} (ha : ∀ i, WittSubspaceNs514 p Φ α κ m (a i))
    (hh : ∀ i, WittSubspaceNs514 p Φ α (-(δ : ℤ)) m (h i)) (P : MvPolynomial σ Λ) (hP : P.totalDegree ≤ g) :
    WittSubspaceNs514 p Φ α ((κ * g : ℕ) : ℤ) m (eval₂ c a P) ∧
      WittSubspaceNs514 p Φ α ((κ * g : ℕ) - 2 * (δ : ℤ)) m
        (eval₂ c (a + h) P - eval₂ c a P - ∑ i, eval₂ c a (pderiv i P) * h i) := by
  simp only [← witt_subspace_iff_of_mono_lem (p := p) hΦ] at *
  exact deriv_sum_mem_of_mvpoly_poly_lem_4 c _ κ δ g a h P (mono_prop_lem_16 hΦ) hc
    (fun i => ⟨ha i, hh i⟩) hP

end Ball

section ConvexMeasureNs1734

variable {R : Type} [CommRing R] [Algebra K R] {s H m g : ℕ} {Φ : WittSubspaceNs940.FinrankSubmoduleMonoStruct K R s
    H} {y : R}
  {ξ : Fin s → R}

private theorem witt_subspace_prop_of_mono_lem_6 [CharP (WittSubspaceNs940.mvpolyPolyDef_128 R s m) p] (E :
    WittSubspaceNs940.WittSubspaceNs896 p K Φ g y ξ) {α : ℕ}
    (hα : 8 * g ≤ α) {Ψ : FilteredRingGrading (WittSubspaceNs940.mvpolyPolyDef_128 R s m)} (hΨ : Monotone Ψ.F)
    (h_step_hyp_50958 : ∀ (D : ℕ) r, r ∈ Φ.space D → C r ∈ Ψ.F D)
    (h_step_hyp_36062 : ∀ v : Fin s × Fin m,
      X v ∈ Ψ.F ((α * ((v.2 : ℕ) + 1) - wittSubspaceDef_606 g E.i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
    {j : ℕ} (hj : j < m)
    (ih : ∀ k < j, primeCoeffDef_2 p m E k ∈ Ψ.F ((α * (k + 1) - 3 * g : ℤ) * (p : ℤ) ^ (k + 1))) :
    (WittSubspaceNs940.wittWittMvpolyDef_12 p K (wittDef_28 p m y ξ j (primeCoeffDef_2 p m E)) E.P).coeff (j + 1) ∈
      Ψ.F ((α * (j + 1) - 5 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
  classical
  set z := wittDef_28 p m y ξ j (primeCoeffDef_2 p m E)
  set a : Option (Fin s) → WittVector p (WittSubspaceNs940.mvpolyPolyDef_128 R s m) :=
    fun o => WittVector.teichmuller p ((z o).coeff 0) with h_step_hyp_7092
  set h : Option (Fin s) → WittVector p (WittSubspaceNs940.mvpolyPolyDef_128 R s m) :=
    fun o => wittDef_62 p 0 (fun k => (z o).coeff (k + 1)) with h_step_hyp_23056
  have hz : z = a + h := funext fun o => (witt_teichmuller_coeff_eq_lem_38 (z o)).symm
  have h_step_hyp_21172 : ∀ o, (z o).coeff 0 = C (o.elim y ξ) := by rintro (_ | i) <;> rfl
  have hα' : (8 * g : ℤ) ≤ α := by exact_mod_cast hα
  set τ : ℤ := (α * (j + 1) - 5 * g : ℤ) * (p : ℤ) ^ (j + 1)
  have hle : ∀ x : ℤ, x ≤ α * (j + 1) - 5 * g → x * (p : ℤ) ^ (j + 1) ≤ τ :=
    fun x hx => mul_le_mul_of_nonneg_right hx (by positivity)
  have hjm : j + 1 ≤ m := hj
  have hc : ∀ α' x, WittSubspaceNs514 p Ψ α' 0 m (IsAbelianHeightsLePred24 p K (WittSubspaceNs940.mvpolyPolyDef_128 R s m) x) := by
    intro α' x k _
    rw [IsAbelianHeightsLePred24, WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    exact hΨ (by positivity) (h_step_hyp_50958 0 _ (witt_mvpoly_poly_mem_lem Φ _))
  have ha : ∀ α' o, WittSubspaceNs514 p Ψ α' ((1 : ℕ) : ℤ) m (a o) := by
    rintro α' o (_ | k) _
    · simp only [h_step_hyp_7092, WittVector.teichmuller_coeff_zero, h_step_hyp_21172]
      have : o.elim y ξ ∈ Φ.space 1 := by rcases o with _ | i; exacts [E.mem.1, E.mem.2.1 i]
      simpa using h_step_hyp_50958 1 _ this
    · rw [h_step_hyp_7092, WittVector.teichmuller_coeff_pos _ _ _ k.succ_pos]; exact zero_mem _
  have hh : ∀ o, WittSubspaceNs514 p Ψ α (-((3 * g : ℕ) : ℤ)) m (h o) := by
    rintro o (_ | k) hk
    · exact zero_mem _
    rw [h_step_hyp_23056, coeff_eq_lem_166]
    rcases o with _ | i
    · change IsWittSubspaceLtPred30 j (primeCoeffDef_2 p m E) k ∈ _
      by_cases hkj : k < j
      · rw [IsWittSubspaceLtPred30, ite_eq_left hkj]; exact hΨ (le_of_eq (by push_cast; ring)) (ih k hkj)
      · rw [IsWittSubspaceLtPred30, ite_eq_right hkj]; exact zero_mem _
    · change IsWittSubspaceLtPred30 j (IsWittLtPred m R i) k ∈ _
      by_cases hkj : k < j
      · rw [IsWittSubspaceLtPred30, ite_eq_left hkj, IsWittLtPred, dite_eq_left (by omega)]
        refine hΨ ?_ (h_step_hyp_36062 (i, ⟨k, by omega⟩))
        have : (3 * g : ℤ) ≤ wittSubspaceDef_606 g E.i₀ i := by
          unfold wittSubspaceDef_606; split_ifs <;> push_cast <;> omega
        push_cast
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      · rw [IsWittSubspaceLtPred30, ite_eq_right hkj]; exact zero_mem _
  have h_step_hyp_12132 : ∀ o, (h o).coeff (j + 1) = 0 := by
    rintro (_ | i) <;> simp [h_step_hyp_23056, coeff_eq_lem_166, z, wittDef_28, IsWittSubspaceLtPred30]
  have h_tot_deg_le_hyp_60 : E.P.totalDegree ≤ g := E.tot_deg_lt_fld.le
  have IsPolyCoeffNatDegLePred6 : ∀ o, (pderiv o E.P).totalDegree ≤ g :=
    fun o => (deriv_tot_deg_le_of_mvpoly_poly_lem_30 o E.P).trans h_tot_deg_le_hyp_60
  have hI : ∀ Q : MvPolynomial (Option (Fin s)) (WittVector p K), Q.totalDegree ≤ g →
      LinearRecurrenceNs54 Ψ (g : ℤ) m (WittSubspaceNs940.wittWittMvpolyDef_12 p K a Q) := by
    intro Q hQ k hk
    have := (witt_subspace_prop_of_witt_mvpoly_lem_42 hΨ (α := 0) (IsAbelianHeightsLePred24 p K (WittSubspaceNs940.mvpolyPolyDef_128 R s m)) (hc 0) (κ := 1)
        (δ := 0)
      (h := 0) (ha 0) (fun _ => WittSubspaceNs514.mvpoly_poly_eq_lem_20) Q hQ).1 k hk
    simpa [WittSubspaceNs940.wittWittMvpolyDef_12] using this
  have h_coeff_eq_zero_hyp_4 : (WittSubspaceNs940.wittWittMvpolyDef_12 p K a E.P).coeff 0 = 0 := by
    rw [coeff_eq_of_witt_mvpoly_lem_8 (IsScalarTower.toAlgHom K R (WittSubspaceNs940.mvpolyPolyDef_128 R s m)) a
        (fun o => o.elim y ξ)
      (fun o => by simp [h_step_hyp_7092, h_step_hyp_21172, MvPolynomial.algebraMap_eq]) E.P, E.artin_galois_eq_zero_of_mvpoly_poly_lem_94, map_zero]
  have hPa : WittSubspaceNs514 p Ψ α ((g : ℤ) - α) m (WittSubspaceNs940.wittWittMvpolyDef_12 p K a E.P) :=
    WittSubspaceNs514.witt_subspace_prop_of_mono_coeff_lem hΨ (hI _ h_tot_deg_le_hyp_60) h_coeff_eq_zero_hyp_4
  set b : Option (Fin s) → WittVector p (WittSubspaceNs940.mvpolyPolyDef_128 R s m) :=
      fun o => WittSubspaceNs940.wittWittMvpolyDef_12 p K a (pderiv o E.P)
  set tb : Option (Fin s) → WittVector p (WittSubspaceNs940.mvpolyPolyDef_128 R s m) :=
    fun o => WittVector.teichmuller p ((b o).coeff 0) with h_step_hyp_53986
  set vb : Option (Fin s) → WittVector p (WittSubspaceNs940.mvpolyPolyDef_128 R s m) :=
    fun o => wittDef_62 p 0 (fun k => (b o).coeff (k + 1)) with h_step_hyp_39790
  have val_prod_le_lem_4 : ∀ o, WittSubspaceNs514 p Ψ α (g : ℤ) m (tb o) := by
    refine fun o => WittSubspaceNs514.prime_mono_coeff_eq_zero_lem hΨ ?_
    rintro (_ | k) hk
    · simpa [h_step_hyp_53986] using hI _ (IsPolyCoeffNatDegLePred6 o) 0 (Nat.zero_le _)
    · rw [h_step_hyp_53986, WittVector.teichmuller_coeff_pos _ _ _ k.succ_pos]; exact zero_mem _
  have hvb : ∀ o, WittSubspaceNs514 p Ψ α ((g : ℤ) - α) m (vb o) := by
    refine fun o => WittSubspaceNs514.witt_subspace_prop_of_mono_coeff_lem hΨ ?_ (prime_coeff_eq_lem_4 _ _)
    rintro (_ | k) hk
    · rw [h_step_hyp_39790, prime_coeff_eq_lem_4]; exact zero_mem _
    · rw [h_step_hyp_39790, coeff_eq_lem_166]; exact hI _ (IsPolyCoeffNatDegLePred6 o) (k + 1) hk
  set rem := eval₂ (IsAbelianHeightsLePred24 p K (WittSubspaceNs940.mvpolyPolyDef_128 R s m)) (a + h) E.P - eval₂ (IsAbelianHeightsLePred24 p K
      (WittSubspaceNs940.mvpolyPolyDef_128 R s m)) a E.P -
    ∑ o, eval₂ (IsAbelianHeightsLePred24 p K (WittSubspaceNs940.mvpolyPolyDef_128 R s m)) a (pderiv o E.P) * h o
  have hR : WittSubspaceNs514 p Ψ α ((1 * g : ℕ) - 2 * ((3 * g : ℕ) : ℤ)) m rem :=
    (witt_subspace_prop_of_witt_mvpoly_lem_42 hΨ (IsAbelianHeightsLePred24 p K (WittSubspaceNs940.mvpolyPolyDef_128 R s m)) (hc α) (ha α) hh E.P h_tot_deg_le_hyp_60).2
  have hsplit : WittSubspaceNs940.wittWittMvpolyDef_12 p K z E.P = WittSubspaceNs940.wittWittMvpolyDef_12 p K a E.P + ∑ o, tb o * h o + ∑ o,
      vb o * h o + rem := by
    have e : ∀ o, eval₂ (IsAbelianHeightsLePred24 p K (WittSubspaceNs940.mvpolyPolyDef_128 R s m)) a (pderiv o E.P) * h o = tb o * h
        o + vb o * h o :=
      fun o => by rw [← add_mul]; exact congrArg (· * h o) (witt_teichmuller_coeff_eq_lem_38 (b o)).symm
    simp only [rem, e, Finset.sum_add_distrib, hz, WittSubspaceNs940.wittWittMvpolyDef_12]
    abel
  have h2 : WittSubspaceNs514 p Ψ α ((g : ℤ) + -((3 * g : ℕ) : ℤ)) m (∑ o, tb o * h o) :=
    WittSubspaceNs514.core_arithmetic_prop_lem_8 hΨ fun o _ => (val_prod_le_lem_4 o).mul hΨ (hh o)
  have h3 : WittSubspaceNs514 p Ψ α ((g : ℤ) - α + -((3 * g : ℕ) : ℤ)) m (∑ o, vb o * h o) :=
    WittSubspaceNs514.core_arithmetic_prop_lem_8 hΨ fun o _ => (hvb o).mul hΨ (hh o)
  have c2 : (∑ o, tb o * h o).coeff (j + 1) ∈ Ψ.F τ := by
    refine coeff_sum_mem_of_witt_mono_lem_2 hΨ _ _ hjm (fun o _ => (val_prod_le_lem_4 o).mul hΨ (hh o)) (fun o _ => ?_)
      (hle _ (by push_cast; linarith))
    rw [h_step_hyp_53986, witt_teichmuller_coeff_eq_lem_30, h_step_hyp_12132, mul_zero]; exact zero_mem _
  have matrix_linear_eq_lem_12938 : (∑ o, vb o * h o).coeff (j + 1) ∈ Ψ.F τ :=
    hΨ (hle _ (by push_cast; linarith)) (h3 (j + 1) hjm)
  rw [hsplit]
  have := coeff_sum_mem_of_witt_mono_lem_2 hΨ (Finset.univ : Finset (Fin 4))
    ![WittSubspaceNs940.wittWittMvpolyDef_12 p K a E.P, ∑ o, tb o * h o, ∑ o, vb o * h o, rem] (γ := (g : ℤ)) hjm
    (by
      intro i _
      fin_cases i
      · exact hPa.mono hΨ (by linarith)
      · exact h2.mono hΨ (by push_cast; linarith)
      · exact h3.mono hΨ (by push_cast; linarith)
      · exact hR.mono hΨ (by push_cast; linarith))
    (by
      intro i _
      fin_cases i
      · exact hΨ (hle _ (by push_cast; linarith)) (hPa (j + 1) hjm)
      · exact c2
      · exact matrix_linear_eq_lem_12938
      · exact hΨ (hle _ (by push_cast; linarith)) (hR (j + 1) hjm))
    (hle _ (by push_cast; linarith))
  simpa [Fin.sum_univ_four, add_assoc] using this

private theorem witt_subspace_mem_of_mono_lem_2 [CharP (WittSubspaceNs940.mvpolyPolyDef_128 R s m) p] (E : WittSubspaceNs940.WittSubspaceNs896 p K
    Φ g y ξ) {α : ℕ}
    (hα : 8 * g ≤ α) {Ψ : FilteredRingGrading (WittSubspaceNs940.mvpolyPolyDef_128 R s m)} (hΨ : Monotone Ψ.F)
    (h_step_hyp_50958 : ∀ (D : ℕ) r, r ∈ Φ.space D → C r ∈ Ψ.F D)
    (h_step_hyp_36062 : ∀ v : Fin s × Fin m,
      X v ∈ Ψ.F ((α * ((v.2 : ℕ) + 1) - wittSubspaceDef_606 g E.i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
    (hg : 0 < g) (j : ℕ) (hj : j < m) :
    C (E.wittSubspaceDef_692 ^ p ^ (j + 1)) * primeCoeffDef_2 p m E j ∈
        Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) ∧
      primeCoeffDef_2 p m E j ∈ Ψ.F ((α * (j + 1) - 3 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
  induction j using Nat.strong_induction_on with
  | _ j IH =>
  have hT := witt_subspace_prop_of_mono_lem_6 E hα hΨ h_step_hyp_50958 h_step_hyp_36062 hj fun k hk => (IH k hk (by omega)).2
  have polynomial_rings_eq_lem_5442 : ∀ o, mvpolyPolyDerivDef_40 p E o ∈ Φ.space (g - 1) := fun o =>
    Φ.mono (by have := deriv_tot_deg_le_of_mvpoly_poly_lem_30 o E.P; have := E.tot_deg_lt_fld; omega)
      (tot_deg_mem_of_witt_mvpoly_lem Φ p (by rintro (_ | i); exacts [E.mem.1, E.mem.2.1 i]) _)
  have hw : -E.u' ∈ Φ.space 1 := neg_mem E.mem.2.2.2
  have h_det_hyp_42 : E.wittSubspaceDef_692 * E.u = -E.u' := by
    have := E.val_fld_4278
    simp only [WittSubspaceNs940.WittSubspaceNs896.wittSubspaceDef_692]
    linear_combination (-E.u') * this
  set q := p ^ (j + 1) with h_step_hyp_38540
  set S := ∑ i, C (mvpolyPolyDerivDef_40 p E (some i) ^ q) * IsWittLtPred m R i j
  set T := (WittSubspaceNs940.wittWittMvpolyDef_12 p K (wittDef_28 p m y ξ j (primeCoeffDef_2 p m E)) E.P).coeff (j + 1)
  have key : C (E.wittSubspaceDef_692 ^ q) * primeCoeffDef_2 p m E j = -(C ((-E.u') ^ q) * S + C ((-E.u') ^
      q) * T) := by
    rw [witt_subspace_eq_lem_898, coeffAbsSumDef_2, ← h_det_hyp_42, mul_pow, map_mul]; ring
  have hS : C ((-E.u') ^ q) * S ∈ Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
    rw [Finset.mul_sum]
    refine sum_mem fun i _ => ?_
    rw [← mul_assoc, ← map_mul, ← mul_pow, IsWittLtPred, dite_eq_left hj]
    by_cases hi : i = E.i₀
    · subst hi
      have h1 : -E.u' * mvpolyPolyDerivDef_40 p E (some E.i₀) = -1 := by
        have := E.val_fld_6082; simp only [mvpolyPolyDerivDef_40]; linear_combination -this
      rw [h1]
      refine hΨ (le_of_eq ?_) (Ψ.mul (h_step_hyp_50958 _ _ (abs_sum_prod_mem_lem_28 Φ (neg_mem Φ.one_mem) q)) (h_step_hyp_36062 _))
      simp [wittSubspaceDef_606]
    · have hC := h_step_hyp_50958 _ _ (abs_sum_prod_mem_lem_28 Φ
        (Φ.mono (show 1 + (g - 1) ≤ 4 * g by omega) (Φ.mul_mem hw (polynomial_rings_eq_lem_5442 (some i)))) q)
      refine hΨ (le_of_eq ?_) (Ψ.mul hC (h_step_hyp_36062 _))
      simp only [wittSubspaceDef_606, ite_eq_right hi, h_step_hyp_38540]; push_cast; ring
  have h_step_hyp_98 : C ((-E.u') ^ q) * T ∈ Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
    refine hΨ ?_ (Ψ.mul (h_step_hyp_50958 _ _ (abs_sum_prod_mem_lem_28 Φ hw q)) hT)
    have hg' : (1 : ℤ) ≤ g := by exact_mod_cast hg
    have hq : (0 : ℤ) ≤ (p : ℤ) ^ (j + 1) := by positivity
    rw [h_step_hyp_38540]; push_cast; nlinarith
  have h1 : C (E.wittSubspaceDef_692 ^ q) * primeCoeffDef_2 p m E j ∈
      Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
    rw [key]; exact neg_mem (add_mem hS h_step_hyp_98)
  refine ⟨h1, ?_⟩
  have e : primeCoeffDef_2 p m E j = C (E.wittSubspaceDef_162 ^ q) * (C (E.wittSubspaceDef_692 ^ q) * primeCoeffDef_2 p
      m E j) := by
    rw [← mul_assoc, ← map_mul, ← mul_pow, witt_subspace_eq_lem_1378, one_pow, map_one, one_mul]
  rw [e]
  refine hΨ (le_of_eq ?_) (Ψ.mul (h_step_hyp_50958 _ _ (abs_sum_prod_mem_lem_28 Φ (submodule_mem_lem_376 E hg) q)) h1)
  rw [h_step_hyp_38540]; push_cast; ring

end ConvexMeasureNs1734

theorem witt_prop_lem_26 {s g H m : ℕ} {R : Type} [CommRing R] [Algebra K R] {Φ :
    WittSubspaceNs940.FinrankSubmoduleMonoStruct K R s H}
    {y : R} {ξ : Fin s → R} (E : WittSubspaceNs940.WittSubspaceNs896 p K Φ g y ξ) (hg : 0 < g) :
    ∃ η : Fin m → WittSubspaceNs940.mvpolyPolyDef_128 R s m,
      (∀ α ≥ 8 * g, ∀ j : Fin m, IsWittSubspacePropPred2 p K Φ g α E.i₀
        ((α * ((j : ℕ) + 1) - 4 * g : ℤ) * (p : ℤ) ^ ((j : ℕ) + 1))
        (C (E.wittSubspaceDef_692 ^ p ^ ((j : ℕ) + 1)) * η j)) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (Y : WittVector p A)
        (x : Fin s → WittVector p A), Y.coeff 0 = f y → (∀ i, (x i).coeff 0 = f (ξ i)) →
        (∀ j ≤ m, (WittSubspaceNs940.wittWittMvpolyDef_12 p K (fun o : Option (Fin s) => o.elim Y x) E.P).coeff j = 0) →
        ∀ j : Fin m, Y.coeff ((j : ℕ) + 1) =
          eval₂ f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) (η j) := by
  refine ⟨fun j => primeCoeffDef_2 p m E j, fun α hα j => ?_, fun A _ _ f Y x hY hx hP j =>
    coeff_le_of_witt_lem_2 E f Y x hY hx hP (j + 1) j.isLt j (Nat.lt_succ_self _)⟩
  rw [← matrix_linear_iff_lem_134]
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : Subsingleton (WittSubspaceNs940.mvpolyPolyDef_128 R s m) :=
      ⟨fun a b => by ext; exact Subsingleton.elim _ _⟩
    rw [Subsingleton.elim (C _ * _) 0]
    exact zero_mem _
  have : CharP (WittSubspaceNs940.mvpolyPolyDef_128 R s m) p := charP_of_injective_algebraMap' K p
  exact (witt_subspace_mem_of_mono_lem_2 E hα (mono_eq_lem_28 Φ m g α E.i₀) (matrix_linear_mem_lem_1412 Φ m g α E.i₀)
    (matrix_linear_mem_lem_2788 Φ m g α E.i₀) hg j j.isLt).1

end ExplicitBounds.WittSubspaceDegreeNs4
