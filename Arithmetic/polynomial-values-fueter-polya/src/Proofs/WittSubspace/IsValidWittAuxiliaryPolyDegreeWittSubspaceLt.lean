module
public import Proofs.WittSubspace.IsValidWittAuxiliaryPolyWittSubspaceNs514

@[expose] public section

noncomputable section

namespace Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial

namespace WittSubspaceDegreeNs2

open MvPolynomial WittJetPolynomials

section h_step_hyp_25286

def IsWittSubspaceLtPred44 {S : Type} [Zero S] (step : (ℕ → S) → ℕ → S) (j : ℕ) : S :=
  step (fun k => if _h : k < j then IsWittSubspaceLtPred44 step k else 0) j
termination_by j

theorem witt_subspace_eq_lem_2248 {S : Type} [Zero S] (step : (ℕ → S) → ℕ → S)
    (core_arithmetic_exists_lem_630 : ∀ e e' j, (∀ k < j, e k = e' k) → step e j = step e' j) (j : ℕ) :
    IsWittSubspaceLtPred44 step j = step (IsWittSubspaceLtPred44 step) j := by
  rw [IsWittSubspaceLtPred44]
  exact core_arithmetic_exists_lem_630 _ _ _ fun k hk => by simp [hk]

end h_step_hyp_25286

section Degree

variable {K : Type} [Field K] {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}

theorem abs_sum_prod_mem_lem_28 (Φ : PolynomialRingsLemmasNs K R s H) {x : R} {a : ℕ} (hx : x ∈ Φ.F a) (n : ℕ) :
    x ^ n ∈ Φ.F (n * a) := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih => rw [pow_succ, add_mul, one_mul]; exact Φ.mul ih hx

theorem witt_subspace_mem_of_mvpoly_poly_lem_132 (Φ : PolynomialRingsLemmasNs K R s H) {Λ σ : Type} [CommRing Λ] (c : Λ →+* R)
    (hc : ∀ r, c r ∈ Φ.F 0) (x : σ → R) (hx : ∀ v, x v ∈ Φ.F 1) {Q : MvPolynomial σ Λ} {d : ℕ}
    (hQ : Q.totalDegree ≤ d) : eval₂ c x Q ∈ Φ.F d := by
  classical
  rw [eval₂_eq]
  refine Submodule.sum_mem _ fun b hb => ?_
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ t : Finset σ, ∏ v ∈ t, x v ^ b v ∈ Φ.F (∑ v ∈ t, b v) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using Φ.one
    | insert v t core_arithmetic_eq_lem_15176 ih =>
      rw [Finset.prod_insert core_arithmetic_eq_lem_15176, Finset.sum_insert core_arithmetic_eq_lem_15176]
      simpa using Φ.mul (abs_sum_prod_mem_lem_28 Φ (hx v) (b v)) ih
  have hle : ∑ v ∈ b.support, b v ≤ d := (le_totalDegree hb).trans hQ
  exact Φ.mono hle (by simpa using Φ.mul (hc (Q.coeff b)) (mvpoly_poly_tot_deg_le_lem_206 b.support))

theorem deriv_tot_deg_le_of_mvpoly_poly_lem_30 {σ Λ : Type} [CommRing Λ] (i : σ) (Q : MvPolynomial σ Λ) :
    (pderiv i Q).totalDegree ≤ Q.totalDegree := by
  classical
  conv_lhs => rw [Q.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree hb))
  have e := tsub_add_cancel_of_le (tsub_le_self : b - Finsupp.single i 1 ≤ b)
  conv_rhs => rw [← e]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  exact Nat.le_add_left _ _

end Degree

section Basic

theorem coeff_eq_of_witt_mvpoly_lem_8 (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {R : Type} [CommRing R]
    [Algebra K R] {A σ : Type} [CommRing A] [Algebra K A] (f : R →ₐ[K] A)
    (b : σ → WittVector p A) (x : σ → R) (hb : ∀ v, (b v).coeff 0 = f (x v))
    (Q : MvPolynomial σ (WittVector p K)) : (wittWittMvpolyDef p K b Q).coeff 0 = f (wittWittMvpolyDef_10 p K x Q) := by
  change WittVector.constantCoeff (eval₂ (IsAbelianHeightsLePred24 p K A) b Q) = f.toRingHom (eval₂ _ x Q)
  rw [eval₂_comp_left, eval₂_comp_left]
  congr 1
  · ext r
    show (WittVector.map (algebraMap K A) r).coeff 0 = f (algebraMap K R (r.coeff 0))
    rw [WittVector.map_coeff, AlgHom.commutes]
  · funext v
    exact hb v

theorem coeff_le_of_witt_lem {p : ℕ} {S : Type} [CommRing S] (j n : ℕ) (a : WittVector p S) :
    (MatrixLinearNs62.mvpoly_poly_eq_lem_4 j a).coeff n = if n ≤ j then a.coeff n else 0 := rfl

end Basic

section Witt

variable (p : ℕ) {K : Type} [Field K] {R : Type} [CommRing R] [Algebra K R]

variable {s : ℕ}

def wittDef_28 (y : R) (ξ : Fin s → R) (m : ℕ) (e : ℕ → ArtinGaloisNs2104 R s m) (o : Option (Fin s)) :
    WittVector p (ArtinGaloisNs2104 R s m) :=
  o.elim (suppCoeffDef p (C y) fun k : Fin m => e k) fun i => suppCoeffDef p (C (ξ i)) fun k => X (i, k)

theorem coeff_eq_lem_528 (y : R) (ξ : Fin s → R) (m : ℕ) (e : ℕ → ArtinGaloisNs2104 R s m) (o : Option (Fin s)) :
    (wittDef_28 p y ξ m e o).coeff 0 = C (o.elim y ξ) := by
  rcases o with _ | i <;> rfl

theorem coeff_eq_lem_418 (y : R) (ξ : Fin s → R) {m : ℕ} (e : ℕ → ArtinGaloisNs2104 R s m) {n : ℕ}
    (hn : n < m) : (wittDef_28 p y ξ m e none).coeff (n + 1) = e n := by
  show (if h : n < m then e (⟨n, h⟩ : Fin m) else 0) = e n
  simp [hn]

theorem coeff_eq_lem_970 (y : R) (ξ : Fin s → R) {m : ℕ} (e : ℕ → ArtinGaloisNs2104 R s m) (i : Fin s)
    {n : ℕ} (hn : n < m) : (wittDef_28 p y ξ m e (some i)).coeff (n + 1) = X (i, ⟨n, hn⟩) := by
  show (if h : n < m then (X (i, ⟨n, h⟩) : ArtinGaloisNs2104 R s m) else 0) = _
  simp [hn]

theorem witt_subspace_eq_lem_3388 (y : R) (ξ : Fin s → R) {m : ℕ} {e e' : ℕ → ArtinGaloisNs2104 R s m} {j : ℕ}
    (h : ∀ k < j, e k = e' k) (o : Option (Fin s)) :
    MatrixLinearNs62.mvpoly_poly_eq_lem_4 j (wittDef_28 p y ξ m e o) = MatrixLinearNs62.mvpoly_poly_eq_lem_4 j (wittDef_28 p y ξ m e' o) := by
  rcases o with _ | i
  · refine WittVector.ext fun n => ?_
    rw [coeff_le_of_witt_lem, coeff_le_of_witt_lem]
    split_ifs with hn
    · rcases n with _ | n
      · rfl
      · show (if h : n < m then e (⟨n, h⟩ : Fin m) else 0) =
          (if h : n < m then e' (⟨n, h⟩ : Fin m) else 0)
        split_ifs with hm
        · exact h n (by omega)
        · rfl
    · rfl
  · rfl

variable [Fact p.Prime] {H g : ℕ} {Φ : PolynomialRingsLemmasNs K R s H} {y : R} {ξ : Fin s → R}

def derivCoeffSumDef_2 (E : WittSubspaceNs68 p K Φ g y ξ) (m : ℕ) (e : ℕ → ArtinGaloisNs2104 R s m) (j : ℕ) : ArtinGaloisNs2104 R s m :=
  -C (E.u ^ p ^ (j + 1)) *
    (∑ i, C (wittWittMvpolyDef_10 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some i) E.P) ^ p ^ (j + 1)) *
        (wittDef_28 p y ξ m e (some i)).coeff (j + 1) +
      (wittWittMvpolyDef p K (fun o => MatrixLinearNs62.mvpoly_poly_eq_lem_4 j (wittDef_28 p y ξ m e o)) E.P).coeff (j + 1))

def IsWittSubspaceLtPred46 (E : WittSubspaceNs68 p K Φ g y ξ) (m : ℕ) : ℕ → ArtinGaloisNs2104 R s m :=
  IsWittSubspaceLtPred44 (derivCoeffSumDef_2 p E m)

theorem witt_subspace_eq_lem_2250 (E : WittSubspaceNs68 p K Φ g y ξ) (m : ℕ) (e e' : ℕ → ArtinGaloisNs2104 R s m) (j : ℕ)
    (h : ∀ k < j, e k = e' k) : derivCoeffSumDef_2 p E m e j = derivCoeffSumDef_2 p E m e' j := by
  unfold derivCoeffSumDef_2
  have ht : (fun o => MatrixLinearNs62.mvpoly_poly_eq_lem_4 j (wittDef_28 p y ξ m e o)) = fun o => MatrixLinearNs62.mvpoly_poly_eq_lem_4 j (wittDef_28 p y ξ m e' o) :=
    funext (witt_subspace_eq_lem_3388 p y ξ h)
  rw [ht]
  rfl

theorem witt_subspace_eq_lem_1224 (E : WittSubspaceNs68 p K Φ g y ξ) (m j : ℕ) :
    IsWittSubspaceLtPred46 p E m j = derivCoeffSumDef_2 p E m (IsWittSubspaceLtPred46 p E m) j :=
  witt_subspace_eq_lem_2248 _ (witt_subspace_eq_lem_2250 p E m) j

theorem witt_subspace_prop_of_mono_lem_4 (hW : WittMonoCoeffStruct p) (hT : MvpolyPolyDerivStruct32) [CharP R p] (E : WittSubspaceNs68 p K Φ g y ξ)
    {α : ℕ} (hα : 8 * g ≤ α) (hg : 0 < g) {m : ℕ} (Ψ : FilteredRingGrading (ArtinGaloisNs2104 R s m)) (h_mono_hyp_14 : Monotone Ψ.F)
    (hC : ∀ (D : ℕ) r, r ∈ Φ.F D → C r ∈ Ψ.F D)
    (hX : ∀ v : Fin s × Fin m, X v ∈
      Ψ.F ((α * ((v.2 : ℕ) + 1) - wittSubspaceDef_606 g E.i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
    (e : ℕ → ArtinGaloisNs2104 R s m) {j : ℕ} (hj : j < m)
    (he : ∀ k < j, e k ∈ Ψ.F ((α * (k + 1) - 3 * g : ℤ) * (p : ℤ) ^ (k + 1))) :
    (wittWittMvpolyDef p K (fun o => MatrixLinearNs62.mvpoly_poly_eq_lem_4 j (wittDef_28 p y ξ m e o)) E.P).coeff (j + 1) ∈
      Ψ.F ((α * (j + 1) - 4 * g - 1 : ℤ) * (p : ℤ) ^ (j + 1)) := by
  classical
  obtain ⟨⟨Ψ₁, h_step_hyp_39252, h_eq_hyp_8462⟩, hI₁, h_step_hyp_55576⟩ := hW (ArtinGaloisNs2104 R s m) Ψ α (j + 1) h_mono_hyp_14
  obtain ⟨⟨h_eq_hyp_2736, h_step_hyp_49588, h_step_hyp_21684⟩, hI₀, -⟩ := hW (ArtinGaloisNs2104 R s m) Ψ 0 (j + 1) h_mono_hyp_14
  have hp : (0 : ℤ) ≤ (p : ℤ) := Int.natCast_nonneg p
  have h_step_hyp_54992 : ∀ (γ : ℤ) w, LinearRecurrenceNs54 Ψ γ (j + 1) w → w ∈ Ψ₁.F γ := fun γ w h => (h_eq_hyp_8462 γ w).2 (hI₁ γ w h).1
  have h_step_hyp_45884 : ∀ (γ : ℤ) w, LinearRecurrenceNs54 Ψ γ (j + 1) w → w ∈ h_eq_hyp_2736.F γ := fun γ w h => (h_step_hyp_21684 γ w).2 (hI₀ γ w h).1
  have shift : ∀ (γ : ℤ) w, LinearRecurrenceNs54 Ψ γ (j + 1) w → w.coeff 0 = 0 → w ∈ Ψ₁.F (γ - α) :=
    fun γ w h h0 => (h_eq_hyp_8462 _ w).2 ((hI₁ γ w h).2 h0)
  have h_step_hyp_3922 : ∀ (γ : ℤ) w, w ∈ h_eq_hyp_2736.F γ → LinearRecurrenceNs54 Ψ γ (j + 1) w := fun γ w h k hk => by
    simpa using (h_step_hyp_21684 γ w).1 h k hk
  have h_step_hyp_48504 : ∀ (γ : ℤ) (t : ArtinGaloisNs2104 R s m), t ∈ Ψ.F γ →
      LinearRecurrenceNs54 Ψ γ (j + 1) (WittVector.teichmuller p t) := by
    intro γ t ht k _
    rcases k with _ | k
    · simpa using ht
    · simp
  have hcst : ∀ r : WittVector p K, LinearRecurrenceNs54 Ψ 0 (j + 1) (IsAbelianHeightsLePred24 p K (ArtinGaloisNs2104 R s m) r) := by
    intro r k _
    rw [zero_mul, IsAbelianHeightsLePred24, WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    have hr : algebraMap K R (r.coeff k) ∈ Φ.F 0 := by
      rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ Φ.one
    simpa using hC 0 _ hr
  have hc₁ : ∀ r, IsAbelianHeightsLePred24 p K (ArtinGaloisNs2104 R s m) r ∈ Ψ₁.F 0 := fun r => h_step_hyp_54992 0 _ (hcst r)
  have hc₀ : ∀ r, IsAbelianHeightsLePred24 p K (ArtinGaloisNs2104 R s m) r ∈ h_eq_hyp_2736.F 0 := fun r => h_step_hyp_45884 0 _ (hcst r)
  obtain ⟨a, ha⟩ : ∃ a : Option (Fin s) → WittVector p (ArtinGaloisNs2104 R s m),
      ∀ o, a o = WittVector.teichmuller p (C (o.elim y ξ)) := ⟨_, fun _ => rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : Option (Fin s) → WittVector p (ArtinGaloisNs2104 R s m), ∀ o,
      h o = WittVector.mk p fun k => if k = 0 then 0 else (MatrixLinearNs62.mvpoly_poly_eq_lem_4 j (wittDef_28 p y ξ m e o)).coeff k :=
    ⟨_, fun _ => rfl⟩
  have h_step_hyp_33212 : ∀ o, MatrixLinearNs62.mvpoly_poly_eq_lem_4 j (wittDef_28 p y ξ m e o) = a o + h o := by
    intro o
    refine WittVector.ext fun k => ?_
    rw [WittVector.coeff_add_of_disjoint k (a o) (h o) ?_]
    · rcases k with _ | k
      · simp [ha, hh, coeff_le_of_witt_lem, coeff_eq_lem_528]
      · simp [ha, hh]
    · intro n
      rcases n with _ | n
      · right; simp [hh]
      · left; simp [ha]
  have val_fld_5610 : ∀ o : Option (Fin s), C (o.elim y ξ) ∈ Ψ.F ((1 : ℕ) : ℤ) := by
    rintro (_ | i)
    · exact hC 1 y E.mem.1
    · exact hC 1 (ξ i) (E.mem.2.1 i)
  have ha₁ : ∀ o, a o ∈ Ψ₁.F ((1 : ℕ) : ℤ) := fun o => by
    rw [ha]; exact h_step_hyp_54992 _ _ (h_step_hyp_48504 _ _ (val_fld_5610 o))
  have ha₀ : ∀ o, a o ∈ h_eq_hyp_2736.F ((1 : ℕ) : ℤ) := fun o => by
    rw [ha]; exact h_step_hyp_45884 _ _ (h_step_hyp_48504 _ _ (val_fld_5610 o))
  have h_le_hyp_8760 : ∀ (i : Fin s) (n : ℕ) (hn : n < m), (X (i, ⟨n, hn⟩) : ArtinGaloisNs2104 R s m) ∈
      Ψ.F ((α * (n + 1) - 3 * g : ℤ) * (p : ℤ) ^ (n + 1)) := by
    intro i n hn
    have hx := hX (i, ⟨n, hn⟩)
    dsimp only at hx
    refine h_mono_hyp_14 (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp _)) hx
    have : (3 * g : ℤ) ≤ (wittSubspaceDef_606 g E.i₀ i : ℤ) := by
      unfold wittSubspaceDef_606; split_ifs <;> push_cast <;> omega
    linarith
  have hh₁ : ∀ o, h o ∈ Ψ₁.F (-((3 * g : ℕ) : ℤ)) := by
    intro o
    refine (h_eq_hyp_8462 _ _).2 fun k _ => ?_
    rw [hh]
    simp only [WittVector.coeff_mk]
    split_ifs with core_arithmetic_exists_lem_758
    · exact zero_mem _
    · obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
      rw [coeff_le_of_witt_lem]
      split_ifs with hnj
      · have hnm : n < m := by omega
        rcases o with _ | i
        · rw [coeff_eq_lem_418           p y ξ e hnm]
          convert he n (by omega) using 2
          push_cast; ring
        · rw [coeff_eq_lem_970           p y ξ e i hnm]
          convert h_le_hyp_8760 i n hnm using 2
          push_cast; ring
      · exact zero_mem _
  set c := IsAbelianHeightsLePred24 p K (ArtinGaloisNs2104 R s m) with h_step_hyp_13634
  have h_le_hyp_3620 : (8 * g : ℤ) ≤ α := by exact_mod_cast hα
  have h_lt_hyp_1028 : (1 : ℤ) ≤ g := by exact_mod_cast hg
  have hg1 : ((g - 1 : ℕ) : ℤ) = g - 1 := by omega
  have h_eq_hyp_7698 : ((1 * (g - 1) : ℕ) : ℤ) = g - 1 := by omega
  have h3g : ((3 * g : ℕ) : ℤ) = 3 * g := by push_cast; ring
  have IsPolyCoeffNatDegLePred6 : E.P.totalDegree ≤ g - 1 := by have := E.deg; omega
  obtain ⟨-, h_eq_hyp_310⟩ := hT (WittVector p K) (WittVector p (ArtinGaloisNs2104 R s m)) (Option (Fin s)) c Ψ₁ 1 (3 * g)
    (g - 1) a h E.P h_step_hyp_39252 hc₁ (fun o => ⟨ha₁ o, hh₁ o⟩) IsPolyCoeffNatDegLePred6
  have h_step_hyp_59432 : ∀ Q : MvPolynomial (Option (Fin s)) (WittVector p K), Q.totalDegree ≤ g - 1 →
      eval₂ c a Q ∈ h_eq_hyp_2736.F ((g - 1 : ℕ) : ℤ) := by
    intro Q hQ
    have h1 := (hT (WittVector p K) (WittVector p (ArtinGaloisNs2104 R s m)) (Option (Fin s)) c h_eq_hyp_2736 1 0 (g - 1) a 0 Q
      h_step_hyp_49588 hc₀ (fun o => ⟨ha₀ o, by simp⟩) hQ).1
    rwa [one_mul] at h1
  have hP0 : (eval₂ c a E.P).coeff 0 = 0 := by
    have h1 := coeff_eq_of_witt_mvpoly_lem_8 p (IsScalarTower.toAlgHom K R (ArtinGaloisNs2104 R s m)) a (fun o => o.elim y ξ)
      (fun o => by rw [ha]; simp [MvPolynomial.algebraMap_eq]) E.P
    rw [E.zero, map_zero] at h1
    exact h1
  have hPa : eval₂ c a E.P ∈ Ψ₁.F (((g - 1 : ℕ) : ℤ) - α) :=
    shift _ _ (h_step_hyp_3922 _ _ (h_step_hyp_59432 E.P IsPolyCoeffNatDegLePred6)) hP0
  obtain ⟨tt, h_ne_hyp_304⟩ : ∃ tt : Option (Fin s) → WittVector p (ArtinGaloisNs2104 R s m), ∀ o,
      tt o = WittVector.teichmuller p ((eval₂ c a (pderiv o E.P)).coeff 0) := ⟨_, fun _ => rfl⟩
  have h_step_hyp_27410 : ∀ o, (pderiv o E.P).totalDegree ≤ g - 1 := fun o =>
    (deriv_tot_deg_le_of_mvpoly_poly_lem_30 o E.P).trans IsPolyCoeffNatDegLePred6
  have h_step_hyp_21928 : ∀ o, LinearRecurrenceNs54 Ψ ((g - 1 : ℕ) : ℤ) (j + 1) (tt o) := fun o => by
    rw [h_ne_hyp_304]; exact h_step_hyp_48504 _ _ (by simpa using h_step_hyp_3922 _ _ (h_step_hyp_59432 _ (h_step_hyp_27410 o)) 0 (Nat.zero_le _))
  have hd : ∀ o, eval₂ c a (pderiv o E.P) - tt o ∈ Ψ₁.F (((g - 1 : ℕ) : ℤ) - α) := by
    intro o
    refine shift _ _ (h_step_hyp_3922 _ _ (sub_mem (h_step_hyp_59432 _ (h_step_hyp_27410 o)) (h_step_hyp_45884 _ _ (h_step_hyp_21928 o)))) ?_
    show WittVector.constantCoeff (p := p) (eval₂ c a (pderiv o E.P) - tt o) = 0
    rw [map_sub, h_ne_hyp_304]
    exact sub_eq_zero.2 rfl
  obtain ⟨abs_exists_lem_108, hp1, hp2, hp3, h_le_hyp_6776⟩ : ∃ abs_exists_lem_108 : Bool × Option (Option (Fin s)) → WittVector p (ArtinGaloisNs2104 R s m),
      abs_exists_lem_108 (false, none) = eval₂ c a E.P ∧
      abs_exists_lem_108 (true, none) = eval₂ c (a + h) E.P - eval₂ c a E.P - ∑ o, eval₂ c a (pderiv o E.P) * h o ∧
      (∀ o, abs_exists_lem_108 (false, some o) = tt o * h o) ∧
      (∀ o, abs_exists_lem_108 (true, some o) = (eval₂ c a (pderiv o E.P) - tt o) * h o) :=
    ⟨fun x => Option.elim x.2
      (cond x.1 (eval₂ c (a + h) E.P - eval₂ c a E.P - ∑ o, eval₂ c a (pderiv o E.P) * h o)
        (eval₂ c a E.P))
      (fun o => cond x.1 ((eval₂ c a (pderiv o E.P) - tt o) * h o) (tt o * h o)),
      rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  have hsum : eval₂ c (a + h) E.P = ∑ x, abs_exists_lem_108 x := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_option (fun coreArithmeticDef_730 => abs_exists_lem_108 (true, coreArithmeticDef_730)),
      Fintype.sum_option (fun coreArithmeticDef_730 => abs_exists_lem_108 (false, coreArithmeticDef_730)), hp1, hp2]
    simp only [hp3, h_le_hyp_6776]
    have e1 : ∑ o, eval₂ c a (pderiv o E.P) * h o =
        ∑ o, tt o * h o + ∑ o, (eval₂ c a (pderiv o E.P) - tt o) * h o := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun o _ => by ring
    linear_combination e1
  have hball : ∀ x ∈ (Finset.univ : Finset (Bool × Option (Option (Fin s)))),
      WittSubspaceNs514 p Ψ α (-(2 * g : ℤ)) (j + 1) (abs_exists_lem_108 x) := by
    rintro ⟨_ | _, _ | o⟩ _
    · rw [hp1]; exact (h_eq_hyp_8462 _ _).1 (h_step_hyp_39252 (by linarith) hPa)
    · rw [hp3]
      exact (h_eq_hyp_8462 _ _).1 (h_step_hyp_39252 (by linarith) (Ψ₁.mul (h_step_hyp_54992 _ _ (h_step_hyp_21928 o)) (hh₁ o)))
    · rw [hp2]; exact (h_eq_hyp_8462 _ _).1 (h_step_hyp_39252 (by linarith) h_eq_hyp_310)
    · rw [h_le_hyp_6776]; exact (h_eq_hyp_8462 _ _).1 (h_step_hyp_39252 (by linarith) (Ψ₁.mul (hd o) (hh₁ o)))
  have h_eq_hyp_1168 := h_step_hyp_55576 (-(2 * g : ℤ)) _ Finset.univ abs_exists_lem_108 hball (j + 1) (by omega) le_rfl
  have core_arithmetic_eq_of_matrix_lem_476 : ∀ (γ : ℤ) w, w ∈ Ψ₁.F γ → γ ≤ -(4 * g : ℤ) - 1 →
      w.coeff (j + 1) ∈ Ψ.F ((α * (j + 1) - 4 * g - 1 : ℤ) * (p : ℤ) ^ (j + 1)) := by
    intro γ w hw hγ
    refine h_mono_hyp_14 (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp _)) ((h_eq_hyp_8462 γ w).1 hw (j + 1) le_rfl)
    push_cast; linarith
  have h_step_hyp_40776 : ∀ x, (abs_exists_lem_108 x).coeff (j + 1) ∈
      Ψ.F ((α * (j + 1) - 4 * g - 1 : ℤ) * (p : ℤ) ^ (j + 1)) := by
    rintro ⟨_ | _, _ | o⟩
    · rw [hp1]; exact core_arithmetic_eq_of_matrix_lem_476 _ _ hPa (by linarith)
    · rw [hp3, h_ne_hyp_304, WittJetPolynomials.witt_teichmuller_coeff_eq_lem_30]
      simp [hh, coeff_le_of_witt_lem]
    · rw [hp2]; exact core_arithmetic_eq_of_matrix_lem_476 _ _ h_eq_hyp_310 (by linarith)
    · rw [h_le_hyp_6776]; exact core_arithmetic_eq_of_matrix_lem_476 _ _ (Ψ₁.mul (hd o) (hh₁ o)) (by linarith)
  have hle : ((-(2 * g : ℤ)) - α + α * ((j + 1 : ℕ) : ℤ)) * (p : ℤ) ^ (j + 1) ≤
      (α * (j + 1) - 4 * g - 1 : ℤ) * (p : ℤ) ^ (j + 1) :=
    mul_le_mul_of_nonneg_right (by push_cast; linarith) (pow_nonneg hp _)
  have h_sum_hyp_240 : (∑ x, abs_exists_lem_108 x).coeff (j + 1) - ∑ x, (abs_exists_lem_108 x).coeff (j + 1) + ∑ x, (abs_exists_lem_108 x).coeff (j + 1) ∈
      Ψ.F ((α * (j + 1) - 4 * g - 1 : ℤ) * (p : ℤ) ^ (j + 1)) :=
    add_mem (h_mono_hyp_14 hle h_eq_hyp_1168) (sum_mem fun x _ => h_step_hyp_40776 x)
  rw [sub_add_cancel] at h_sum_hyp_240
  show (eval₂ c (fun o => MatrixLinearNs62.mvpoly_poly_eq_lem_4 j (wittDef_28 p y ξ m e o)) E.P).coeff (j + 1) ∈ _
  rw [show (fun o => MatrixLinearNs62.mvpoly_poly_eq_lem_4 j (wittDef_28 p y ξ m e o)) = a + h from funext h_step_hyp_33212, hsum]
  exact h_sum_hyp_240

theorem witt_subspace_mem_of_mono_lem (hW : WittMonoCoeffStruct p) (hT : MvpolyPolyDerivStruct32) [CharP R p] (E : WittSubspaceNs68 p K Φ g y ξ)
    (hg : 0 < g) {α : ℕ} (hα : 8 * g ≤ α) {m : ℕ} (Ψ : FilteredRingGrading (ArtinGaloisNs2104 R s m)) (h_mono_hyp_14 : Monotone Ψ.F)
    (hC : ∀ (D : ℕ) r, r ∈ Φ.F D → C r ∈ Ψ.F D)
    (hX : ∀ v : Fin s × Fin m, X v ∈
      Ψ.F ((α * ((v.2 : ℕ) + 1) - wittSubspaceDef_606 g E.i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
    (j : ℕ) (hj : j < m) :
    C (E.M' ^ p ^ (j + 1)) * IsWittSubspaceLtPred46 p E m j ∈
      Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  have hp : (0 : ℤ) ≤ (p : ℤ) := Int.natCast_nonneg p
  have hc0 : ∀ r, ((algebraMap K R).comp (WittVector.constantCoeff (p := p) (R := K))) r ∈ Φ.F 0 := by
    intro r
    rw [RingHom.comp_apply, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ Φ.one
  have matrix_linear_exists_lem_288 : ∀ o : Option (Fin s), o.elim y ξ ∈ Φ.F 1 := by
    rintro (_ | i)
    exacts [E.mem.1, E.mem.2.1 i]
  have IsPolyCoeffNatDegLePred6 : E.P.totalDegree ≤ g - 1 := by have := E.deg; omega
  have h_eq_hyp_4996 : ∀ o, wittWittMvpolyDef_10 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv o E.P) ∈ Φ.F (g - 1) :=
    fun o => witt_subspace_mem_of_mvpoly_poly_lem_132 Φ _ hc0 _ matrix_linear_exists_lem_288 ((deriv_tot_deg_le_of_mvpoly_poly_lem_30 o E.P).trans IsPolyCoeffNatDegLePred6)
  have hg' : 1 + (g - 1) = g := by omega
  have hM : E.M ∈ Φ.F g := by
    have := Φ.mul E.mem.2.2.1 (h_eq_hyp_4996 (some E.i₀))
    rw [hg'] at this
    exact neg_mem this
  have h_le_hyp_6800 : E.M * E.M' = 1 := by
    simp only [WittSubspaceNs68.M, WittSubspaceNs68.M']
    linear_combination
      (E.u' * wittWittMvpolyDef_10 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some E.i₀) E.P)) * E.hu + E.hu'
  have he : ∀ k < j, IsWittSubspaceLtPred46 p E m k ∈ Ψ.F ((α * (k + 1) - 3 * g : ℤ) * (p : ℤ) ^ (k + 1)) := by
    intro k hk
    have h3 := Ψ.mul (hC _ _ (abs_sum_prod_mem_lem_28 Φ hM (p ^ (k + 1)))) (ih k hk (by omega))
    rw [← mul_assoc, ← map_mul, ← mul_pow, h_le_hyp_6800, one_pow, map_one, one_mul] at h3
    refine h_mono_hyp_14 (le_of_eq ?_) h3
    push_cast; ring
  have hr := witt_subspace_prop_of_mono_lem_4 p hW hT E hα hg Ψ h_mono_hyp_14 hC hX (IsWittSubspaceLtPred46 p E m) hj he
  have h_eq_hyp_322 : E.M' ^ p ^ (j + 1) * E.u ^ p ^ (j + 1) = (-E.u') ^ p ^ (j + 1) := by
    rw [← mul_pow]
    congr 1
    simp only [WittSubspaceNs68.M']
    linear_combination (-E.u') * E.hu
  rw [witt_subspace_eq_lem_1224, derivCoeffSumDef_2, ← mul_assoc, mul_neg, ← map_mul, h_eq_hyp_322,
    mul_add (-C ((-E.u') ^ p ^ (j + 1))), Finset.mul_sum]
  refine add_mem (sum_mem fun i _ => ?_) ?_
  · rw [coeff_eq_lem_970 p y ξ _ i hj, neg_mul, ← mul_assoc, ← map_mul, ← mul_pow]
    refine neg_mem ?_
    have hx := hX (i, ⟨j, hj⟩)
    dsimp only at hx
    by_cases hi : i = E.i₀
    · have h1 : -E.u' * wittWittMvpolyDef_10 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some i) E.P) = -1 := by
        rw [hi, neg_mul, E.hu']
      rw [h1]
      have h_step_hyp_51420 : wittSubspaceDef_606 g E.i₀ i = 4 * g := by simp [wittSubspaceDef_606, hi]
      rw [h_step_hyp_51420] at hx
      refine h_mono_hyp_14 (le_of_eq ?_) (Ψ.mul (hC _ _ (abs_sum_prod_mem_lem_28 Φ (neg_mem Φ.one) (p ^ (j + 1)))) hx)
      push_cast; ring
    · have h1 : -E.u' * wittWittMvpolyDef_10 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some i) E.P) ∈ Φ.F g := by
        have := Φ.mul (neg_mem E.mem.2.2.2) (h_eq_hyp_4996 (some i))
        rwa [hg'] at this
      have h_step_hyp_8184 : wittSubspaceDef_606 g E.i₀ i = 8 * g := by simp [wittSubspaceDef_606, hi]
      rw [h_step_hyp_8184] at hx
      refine h_mono_hyp_14 ?_ (Ψ.mul (hC _ _ (abs_sum_prod_mem_lem_28 Φ h1 (p ^ (j + 1)))) hx)
      push_cast
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ g by positivity) (pow_nonneg hp (j + 1))]
  · rw [neg_mul]
    refine neg_mem (h_mono_hyp_14 (le_of_eq ?_)
      (Ψ.mul (hC _ _ (abs_sum_prod_mem_lem_28 Φ (neg_mem E.mem.2.2.2) (p ^ (j + 1)))) hr))
    push_cast; ring

theorem coeff_eq_of_witt_lem_96 [CharP K p] (hL : WittMvpolyPolyStruct26 p) (E : WittSubspaceNs68 p K Φ g y ξ) {m : ℕ} {A : Type}
    [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (Y : WittVector p A) (x : Fin s → WittVector p A)
    (hY : Y.coeff 0 = f y) (hx : ∀ i, (x i).coeff 0 = f (ξ i))
    (hrel : ∀ j ≤ m, (wittWittMvpolyDef p K (fun o : Option (Fin s) => o.elim Y x) E.P).coeff j = 0)
    (j : ℕ) (hj : j < m) :
    Y.coeff (j + 1) = eval₂ f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) (IsWittSubspaceLtPred46 p E m j) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  obtain ⟨φ, hφ⟩ : ∃ φ : ArtinGaloisNs2104 R s m →+* A,
      φ = eval₂Hom f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) := ⟨_, rfl⟩
  have h_step_hyp_4032 : ∀ Q, eval₂ f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) Q = φ Q := by
    intro Q; rw [hφ, coe_eval₂Hom]
  have h_step_hyp_47476 : ∀ r, φ (C r) = f r := fun r => by rw [← h_step_hyp_4032, eval₂_C]; rfl
  have h_step_hyp_15812 : ∀ v, φ (X v) = (x v.1).coeff ((v.2 : ℕ) + 1) := fun v => by rw [← h_step_hyp_4032, eval₂_X]
  have mvpoly_poly_coeff_eq_lem_106 : ∀ w : WittVector p K, WittVector.map φ (IsAbelianHeightsLePred24 p K (ArtinGaloisNs2104 R s m) w) = IsAbelianHeightsLePred24 p K A w := by
    intro w; refine WittVector.ext fun n => ?_
    rw [IsAbelianHeightsLePred24, IsAbelianHeightsLePred24, WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff,
      MvPolynomial.algebraMap_apply, h_step_hyp_47476, AlgHom.commutes]
  have polynomial_rings_eq_lem_496 : ∀ o : Option (Fin s), (o.elim Y x).coeff 0 = f (o.elim y ξ) := by
    rintro (_ | i)
    exacts [hY, hx i]
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  have h_step_hyp_48690 : ∀ o, MatrixLinearNs62.mvpoly_poly_eq_lem_4 j (o.elim Y x) =
      WittVector.map φ (MatrixLinearNs62.mvpoly_poly_eq_lem_4 j (wittDef_28 p y ξ m (IsWittSubspaceLtPred46 p E m) o)) := by
    intro o; refine WittVector.ext fun n => ?_
    rw [WittVector.map_coeff, coeff_le_of_witt_lem, coeff_le_of_witt_lem]
    split_ifs with hn
    · rcases n with _ | n
      · rw [coeff_eq_lem_528, h_step_hyp_47476, polynomial_rings_eq_lem_496]
      · have hnm : n < m := by omega
        rcases o with _ | i
        · rw [coeff_eq_lem_418           p y ξ _ hnm, ← h_step_hyp_4032]
          exact ih n (by omega) hnm
        · rw [coeff_eq_lem_970           p y ξ _ i hnm, h_step_hyp_15812]
          rfl
    · rw [map_zero]
  have matrixLinearDef_1242 := hL (WittVector p K) A (Option (Fin s)) (IsAbelianHeightsLePred24 p K A) (fun o => o.elim Y x) E.P j
  beta_reduce at matrixLinearDef_1242
  rw [show (eval₂ (IsAbelianHeightsLePred24 p K A) (fun o => o.elim Y x) E.P).coeff (j + 1) = 0 from hrel (j + 1) hj] at matrixLinearDef_1242
  have matrix_linear_mem_lem_1702 : eval₂ (IsAbelianHeightsLePred24 p K A) (fun o => MatrixLinearNs62.mvpoly_poly_eq_lem_4 j (o.elim Y x)) E.P = WittVector.map φ
      (eval₂ (IsAbelianHeightsLePred24 p K (ArtinGaloisNs2104 R s m)) (fun o => MatrixLinearNs62.mvpoly_poly_eq_lem_4 j (wittDef_28 p y ξ m (IsWittSubspaceLtPred46 p E m) o)) E.P) := by
    rw [eval₂_comp_left]
    congr 1
    · exact (RingHom.ext mvpoly_poly_coeff_eq_lem_106).symm
    · funext o; exact h_step_hyp_48690 o
  have h_step_hyp_24042 : ∀ o, (eval₂ (IsAbelianHeightsLePred24 p K A) (fun o => o.elim Y x) (pderiv o E.P)).coeff 0 =
      f (wittWittMvpolyDef_10 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv o E.P)) := fun o =>
    coeff_eq_of_witt_mvpoly_lem_8 p f _ _ polynomial_rings_eq_lem_496 _
  rw [matrix_linear_mem_lem_1702, WittVector.map_coeff, Fintype.sum_option] at matrixLinearDef_1242
  simp only [h_step_hyp_24042, Option.elim_none, Option.elim_some] at matrixLinearDef_1242
  have hq : (f E.u * f (wittWittMvpolyDef_10 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv none E.P))) ^
      p ^ (j + 1) = 1 := by
    rw [← map_mul, E.hu, map_one, one_pow]
  rw [witt_subspace_eq_lem_1224, derivCoeffSumDef_2, h_step_hyp_4032]
  unfold wittWittMvpolyDef
  simp only [map_mul, map_neg, map_add, map_sum, map_pow, h_step_hyp_47476]
  simp only [coeff_eq_lem_970 p y ξ _ _ hj, h_step_hyp_15812]
  linear_combination (-(f E.u) ^ p ^ (j + 1)) * matrixLinearDef_1242 + (-Y.coeff (j + 1)) * hq

end Witt

end WittSubspaceDegreeNs2

open MvPolynomial WittSubspaceDegreeNs2 in
theorem prime_abs_eq_lem_8 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], WittSubspaceConstructionNs p K := by
  intro p _ K _ _ hW hT hL hC s g H m R _ _ Φ y ξ E hg
  refine ⟨fun j => IsWittSubspaceLtPred46 p E m j, fun α hα j => ?_, fun A _ _ f Y x hY hx hrel j =>
    coeff_eq_of_witt_lem_96 p hL E f Y x hY hx hrel j j.2⟩
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro b
    refine ⟨fun _ => Subsingleton.elim _ _, ?_⟩
    convert zero_mem (Φ.F _) using 2
  have : CharP R p := charP_of_injective_algebraMap (algebraMap K R).injective p
  obtain ⟨Ψ, h_mono_hyp_14, hΨ, h_step_hyp_50958, h_step_hyp_36062⟩ := hC s H m g α R Φ E.i₀
  exact (hΨ _ _).1 (witt_subspace_mem_of_mono_lem p hW hT E hg hα Ψ h_mono_hyp_14 h_step_hyp_50958 h_step_hyp_36062 j j.2)

end Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial
