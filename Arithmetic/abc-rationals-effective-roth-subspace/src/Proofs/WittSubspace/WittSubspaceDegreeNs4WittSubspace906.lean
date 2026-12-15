import Proofs.WittSubspace.WittSubspaceDegreeNs4DegreeAbsSumProd

noncomputable section

namespace ExplicitBounds.WittSubspaceDegreeNs4

open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

variable {s m : ℕ}

def wittSubspaceDef_906 (a : Fin s × Fin m →₀ ℕ) (k : Fin s → ℕ) : ConvexMeasureNs106 (fun _ : Fin s => m + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v =>
    if h : v.1.2 = 0 then k v.1.1 else
      a (v.1.1, ⟨v.1.2 - 1, by have := v.2; simp only at this; omega⟩)

private theorem witt_subspace_eq_lem_124 (a : Fin s × Fin m →₀ ℕ) (k : Fin s → ℕ) (i : Fin s) :
    wittSubspaceDef_906 a k ⟨(i, 0), Nat.succ_pos m⟩ = k i := by
  simp [wittSubspaceDef_906]

private theorem witt_subspace_eq_lem_3166 (a : Fin s × Fin m →₀ ℕ) (k : Fin s → ℕ) (i : Fin s) (j : Fin m) :
    wittSubspaceDef_906 a k ⟨(i, (j : ℕ) + 1), Nat.succ_lt_succ j.isLt⟩ = a (i, j) := by
  simp [wittSubspaceDef_906]

private theorem witt_subspace_eq_of_inj_lem_20 :
    Function.Injective fun x : (Fin s × Fin m →₀ ℕ) × (Fin s → ℕ) => wittSubspaceDef_906 x.1 x.2 := by
  rintro ⟨a, k⟩ ⟨a', k'⟩ h
  have hk : k = k' := funext fun i => by
    simpa only [witt_subspace_eq_lem_124] using DFunLike.congr_fun h ⟨(i, 0), Nat.succ_pos m⟩
  have ha : a = a' := Finsupp.ext fun v => by
    simpa only [witt_subspace_eq_lem_3166] using
      DFunLike.congr_fun h ⟨(v.1, (v.2 : ℕ) + 1), Nat.succ_lt_succ v.2.isLt⟩
  rw [hk, ha]

private def wittSubspaceDef_310 (s m : ℕ) : Fin s × Fin (m + 1) ≃ ConvexMeasureNs106 (fun _ : Fin s => m + 1) where
  toFun x := ⟨(x.1, x.2), x.2.isLt⟩
  invFun v := (v.1.1, ⟨v.1.2, v.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem prod_prop_lem_22 {M : Type} [CommMonoid M] (φ : ConvexMeasureNs106 (fun _ : Fin s => m + 1) → M) :
    ∏ v, φ v = ∏ i : Fin s, (φ ⟨(i, 0), Nat.succ_pos m⟩ *
      ∏ j : Fin m, φ ⟨(i, (j : ℕ) + 1), Nat.succ_lt_succ j.isLt⟩) := by
  rw [← (wittSubspaceDef_310 s m).prod_comp, Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun i _ => Fin.prod_univ_succ _

private theorem sum_prop_lem_36 {M : Type} [AddCommMonoid M] (φ : ConvexMeasureNs106 (fun _ : Fin s => m + 1) → M) :
    ∑ v, φ v = ∑ i : Fin s, (φ ⟨(i, 0), Nat.succ_pos m⟩ +
      ∑ j : Fin m, φ ⟨(i, (j : ℕ) + 1), Nat.succ_lt_succ j.isLt⟩) :=
  prod_prop_lem_22 (M := Multiplicative M) φ

private theorem witt_subspace_prop_of_sum_lem_12 (p : ℕ) (i : Fin s) (a : Fin s × Fin m →₀ ℕ) :
    Finsupp.weight (WittSubspaceNs940.IsWittPrimeMonoLePred p i) a = ∑ j : Fin m, a (i, j) * p ^ ((j : ℕ) + 1) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [WittSubspaceNs940.IsWittPrimeMonoLePred, mul_ite]

private theorem witt_subspace_le_of_prime_lem_34 (p : ℕ) [Fact p.Prime] (a : Fin s × Fin m →₀ ℕ) (k : Fin s → ℕ) {d : ℕ}
    (hk : ∀ i, k i ≤ p ^ m) (ha : ∀ i, Finsupp.weight (WittSubspaceNs940.IsWittPrimeMonoLePred p i) a ≤ d * p ^ m) :
    deg_ne_lem p (1 : Fin s → ℝ) (wittSubspaceDef_906 a k) ≤ ((s * (d + 1) : ℕ) : ℝ) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have key : deg_ne_lem p (1 : Fin s → ℝ) (wittSubspaceDef_906 a k) =
      (∑ v, (wittSubspaceDef_906 a k v : ℝ) * (p : ℝ) ^ (v.1.2 + 1)) / (p : ℝ) ^ (m + 1) := by
    rw [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [val_iff_lem_160, Pi.one_apply, one_mul, nsmul_eq_mul]
    ring
  rw [key, div_le_iff₀ (pow_pos hp _), sum_prop_lem_36]
  simp only [witt_subspace_eq_lem_124, witt_subspace_eq_lem_3166]
  calc ∑ i : Fin s, ((k i : ℝ) * (p : ℝ) ^ (0 + 1) +
        ∑ j : Fin m, (a (i, j) : ℝ) * (p : ℝ) ^ ((j : ℕ) + 1 + 1))
      ≤ ∑ _i : Fin s, ((p : ℝ) ^ m * p + p * (d * (p : ℝ) ^ m)) := by
        refine Finset.sum_le_sum fun i _ => add_le_add ?_ ?_
        · rw [zero_add, pow_one]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk i) hp.le
        · have hw : ∑ j : Fin m, (a (i, j) : ℝ) * (p : ℝ) ^ ((j : ℕ) + 1 + 1) =
              p * (Finsupp.weight (WittSubspaceNs940.IsWittPrimeMonoLePred p i) a : ℝ) := by
            rw [witt_subspace_prop_of_sum_lem_12]
            push_cast
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
          rw [hw]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast ha i) hp.le
    _ = ((s * (d + 1) : ℕ) : ℝ) * (p : ℝ) ^ (m + 1) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

variable (K : Type) [Field K]

def wittSubspaceDef_184 (A : Finset (Fin s × Fin m →₀ ℕ)) (n : ℕ) :
    (A × (Fin s → Fin (n + 1)) → K) →ₗ[K] CoreArithmeticNs16 K (fun _ : Fin s => m + 1) :=
  Fintype.linearCombination K fun x => monomial (wittSubspaceDef_906 x.1.1 fun i => (x.2 i : ℕ)) 1

def prodDef_158 {R : Type} [CommRing R] [Algebra K R] (A : Finset (Fin s × Fin m →₀ ℕ)) (n : ℕ)
    (ξ : Fin s → R) : (A × (Fin s → Fin (n + 1)) → K) →ₗ[K] WittSubspaceNs940.mvpolyPolyDef_128 R s m :=
  Fintype.linearCombination K fun x => monomial x.1.1 (∏ i, ξ i ^ (x.2 i : ℕ))

private theorem coeff_eq_lem_860 (A : Finset (Fin s × Fin m →₀ ℕ)) (n : ℕ)
    (u : A × (Fin s → Fin (n + 1)) → K) (x : A × (Fin s → Fin (n + 1))) :
    (wittSubspaceDef_184 K A n u).coeff (wittSubspaceDef_906 x.1.1 fun i => (x.2 i : ℕ)) = u x := by
  rw [wittSubspaceDef_184, Fintype.linearCombination_apply, coeff_sum]
  simp only [coeff_smul, coeff_monomial]
  rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ x) fun y _ hy => ?_]
  · simp
  refine smul_eq_zero_of_right _ (ite_eq_right fun h => hy ?_)
  have h' := witt_subspace_eq_of_inj_lem_20 (a₁ := (y.1.1, fun i => (y.2 i : ℕ)))
    (a₂ := (x.1.1, fun i => (x.2 i : ℕ))) h
  simp only [Prod.mk.injEq] at h'
  exact Prod.ext (Subtype.ext h'.1) (funext fun i => Fin.ext (congr_fun h'.2 i))

theorem witt_subspace_ne_zero_lem_46 (A : Finset (Fin s × Fin m →₀ ℕ)) (n : ℕ)
    {u : A × (Fin s → Fin (n + 1)) → K} (hu : u ≠ 0) : wittSubspaceDef_184 K A n u ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hu
  intro h
  exact hx (by simpa [h] using (coeff_eq_lem_860 K A n u x).symm)

theorem witt_subspace_mem_of_prime_lem_16 (p : ℕ) [Fact p.Prime] {A : Finset (Fin s × Fin m →₀ ℕ)} {d : ℕ}
    (hA : ∀ a ∈ A, ∀ i, Finsupp.weight (WittSubspaceNs940.IsWittPrimeMonoLePred p i) a ≤ d * p ^ m)
    (u : A × (Fin s → Fin (p ^ m + 1)) → K) :
    wittSubspaceDef_184 K A (p ^ m) u ∈ IsSubmoduleAbsLePred p (fun _ : Fin s => m + 1) K 1 ((s * (d + 1) : ℕ) : ℝ) := by
  rw [wittSubspaceDef_184, Fintype.linearCombination_apply]
  refine Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ ?_
  refine (mem_restrictSupport_iff K).2 fun b hb => ?_
  rw [Set.mem_ofPred_eq, Finset.mem_singleton.1 (support_monomial_subset (Finset.mem_coe.1 hb))]
  exact witt_subspace_le_of_prime_lem_34 p _ _ (fun i => Nat.lt_succ_iff.1 (x.2 i).isLt) (hA _ x.1.2)

theorem coeff_eq_of_witt_prime_lem_6 (p : ℕ) [Fact p.Prime] {R A : Type} [CommRing R] [Algebra K R] [CommRing A]
    [Algebra K A] (B : Finset (Fin s × Fin m →₀ ℕ)) (n : ℕ) (ξ : Fin s → R) (f : R →ₐ[K] A)
    (x : Fin s → WittVector p A) (hx : ∀ i, (x i).coeff 0 = f (ξ i))
    (u : B × (Fin s → Fin (n + 1)) → K) :
    ev K (fun _ : Fin s => m + 1) x (wittSubspaceDef_184 K B n u) =
      eval₂ f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) (prodDef_158 K B n ξ u) := by
  rw [wittSubspaceDef_184, prodDef_158, Fintype.linearCombination_apply, Fintype.linearCombination_apply,
    map_sum, eval₂_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_smul, smul_monomial, eval₂_monomial, ev, aeval_monomial, map_one, one_mul,
    Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp), prod_prop_lem_22,
    Fintype.prod_prod_type, Finset.prod_mul_distrib]
  simp only [witt_subspace_eq_lem_124, witt_subspace_eq_lem_3166, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_smul, map_prod,
    map_pow, ← hx, smul_mul_assoc]

theorem coeff_eq_zero_lem_194 {R : Type} [CommRing R] [Algebra K R] {H : ℕ} (Φ : WittSubspaceNs940.FinrankSubmoduleMonoStruct
    K R s H)
    (A : Finset (Fin s × Fin m →₀ ℕ)) (n : ℕ) {ξ : Fin s → R} (hξ : ∀ i, ξ i ∈ Φ.space 1)
    (u : A × (Fin s → Fin (n + 1)) → K) (b : Fin s × Fin m →₀ ℕ) :
    (prodDef_158 K A n ξ u).coeff b ∈ Φ.space (s * n) ∧ (b ∉ A → (prodDef_158 K A n ξ u).coeff b = 0) :=
        by
  rw [prodDef_158, Fintype.linearCombination_apply, coeff_sum]
  simp only [coeff_smul, coeff_monomial]
  refine ⟨Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ ?_, fun hb => ?_⟩
  · split_ifs
    · refine Φ.mono ?_ (sum_prod_mem_lem_202 Φ _ _ _ fun i _ => by simpa using abs_sum_prod_mem_lem_28 Φ (hξ i) _)
      calc ∑ i, (x.2 i : ℕ) ≤ ∑ _i : Fin s, n :=
            Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.1 (x.2 i).isLt
        _ = s * n := by simp
    · exact zero_mem _
  · refine Finset.sum_eq_zero fun x _ => ?_
    exact smul_eq_zero_of_right _ <|
      ite_eq_right fun h : (x.1 : Fin s × Fin m →₀ ℕ) = b => hb (h ▸ x.1.2)

end ExplicitBounds.WittSubspaceDegreeNs4
