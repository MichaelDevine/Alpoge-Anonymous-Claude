import Proofs.PolynomialRings.WittSubspaceDegreeNs4WittSubspace10
import Proofs.LinearRecurrence.WittSubspaceNs940ArtinGaloisNs2150

noncomputable section

namespace ExplicitBounds.WittSubspaceDegreeNs4

open MvPolynomial WittSubspaceNs940

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

def IsAbsPropPred46 {R : Type} [CommRing R] [Algebra K R] {s H g m : ℕ}
    {Φ : FinrankSubmoduleMonoStruct K R s H} {B : Type} [DecidableEq B] (𝒯 : WittSubspaceNs724 p K Φ g B)
    (η : B → Fin m → mvpolyPolyDef_128 R s m) (N : ℕ) (Q₀ : mvpolyPolyDef_128 R s m) :
    ℕ → B → mvpolyPolyDef_128 R s m
  | 0, _ => Q₀
  | n + 1, β => if h : β = 𝒯.root then Q₀ else
      wittSubspaceDef_10 (𝒯.pos β) (η β) (𝒯.exchange β h).wittSubspaceDef_692 N
        (IsAbsPropPred46 𝒯 η N Q₀ n (𝒯.parent β))

variable {p K} {R : Type} [CommRing R] [Algebra K R] {s H g m : ℕ}
  {Φ : FinrankSubmoduleMonoStruct K R s H} {B : Type} [DecidableEq B] (𝒯 : WittSubspaceNs724 p K Φ g B)
  (η : B → Fin m → mvpolyPolyDef_128 R s m) (N : ℕ)

omit [CharP K p] [DecidableEq B] in
private theorem witt_subspace_eq_lem_3532 {β : B} (h : 𝒯.depth β = 0) : β = 𝒯.root := by
  by_contra hβ
  have := (𝒯.step β hβ).1
  omega

omit [CharP K p] in
theorem witt_subspace_ne_lem_46 (Q₀ : mvpolyPolyDef_128 R s m) (n : ℕ) :
    IsAbsPropPred46 p K 𝒯 η N Q₀ n 𝒯.root = Q₀ := by
  cases n <;> simp [IsAbsPropPred46]

omit [CharP K p] in
private theorem witt_subspace_eq_lem_1588 (Q₀ : mvpolyPolyDef_128 R s m) (n : ℕ) {β : B}
    (h : β ≠ 𝒯.root) :
    IsAbsPropPred46 p K 𝒯 η N Q₀ (n + 1) β =
      wittSubspaceDef_10 (𝒯.pos β) (η β) (𝒯.exchange β h).wittSubspaceDef_692 N
        (IsAbsPropPred46 p K 𝒯 η N Q₀ n (𝒯.parent β)) := by
  simp [IsAbsPropPred46, h]

omit [CharP K p] in
theorem witt_subspace_eq_lem_1890 (n : ℕ) (β : B) :
    ∃ L : mvpolyPolyDef_128 R s m →ₗ[R] mvpolyPolyDef_128 R s m, ∀ Q₀,
      IsAbsPropPred46 p K 𝒯 η N Q₀ n β = L Q₀ := by
  induction n generalizing β with
  | zero => exact ⟨LinearMap.id, fun _ => rfl⟩
  | succ n ih =>
    by_cases h : β = 𝒯.root
    · exact ⟨LinearMap.id, fun Q₀ => by rw [h, witt_subspace_ne_lem_46]; rfl⟩
    obtain ⟨L, hL⟩ := ih (𝒯.parent β)
    refine ⟨LinearMap.mulLeft R (C ((𝒯.exchange β h).wittSubspaceDef_692 ^ N)) ∘ₗ
      (aeval fun v : Fin s × Fin m => if v.1 = 𝒯.pos β then η β v.2 else X v).toLinearMap ∘ₗ L,
      fun Q₀ => ?_⟩
    rw [witt_subspace_eq_lem_1588 𝒯 η N Q₀ n h, hL]
    rfl

omit [CharP K p] in
private theorem witt_subspace_eq_lem_966 (Q₀ : mvpolyPolyDef_128 R s m) {n n' : ℕ} {β : B}
    (hn : 𝒯.depth β ≤ n) (hn' : 𝒯.depth β ≤ n') :
    IsAbsPropPred46 p K 𝒯 η N Q₀ n β = IsAbsPropPred46 p K 𝒯 η N Q₀ n' β := by
  induction n generalizing n' β with
  | zero =>
    rw [witt_subspace_eq_lem_3532 𝒯 (Nat.le_zero.1 hn)]
    cases n' <;> simp [IsAbsPropPred46]
  | succ n ih =>
    by_cases h : β = 𝒯.root
    · subst h
      cases n' <;> simp [IsAbsPropPred46]
    have hlt := (𝒯.step β h).1
    obtain ⟨k, rfl⟩ : ∃ k, n' = k + 1 := ⟨n' - 1, by omega⟩
    rw [witt_subspace_eq_lem_1588 𝒯 η N Q₀ n h, witt_subspace_eq_lem_1588 𝒯 η N Q₀ k h,
      ih (n' := k) (β := 𝒯.parent β) (by omega) (by omega)]

omit [CharP K p] in
theorem witt_subspace_eq_lem_750 (Q₀ : mvpolyPolyDef_128 R s m) {β : B} (h : β ≠ 𝒯.root) :
    IsAbsPropPred46 p K 𝒯 η N Q₀ (𝒯.depth β) β =
      wittSubspaceDef_10 (𝒯.pos β) (η β) (𝒯.exchange β h).wittSubspaceDef_692 N
      (IsAbsPropPred46 p K 𝒯 η N Q₀ (𝒯.depth (𝒯.parent β)) (𝒯.parent β)) := by
  have hlt := (𝒯.step β h).1
  obtain ⟨r, hr⟩ : ∃ r, 𝒯.depth β = r + 1 := ⟨𝒯.depth β - 1, by omega⟩
  rw [hr, witt_subspace_eq_lem_1588 𝒯 η N Q₀ r h,
    witt_subspace_eq_lem_966 𝒯 η N Q₀ (n := r) (n' := 𝒯.depth (𝒯.parent β)) (by omega) le_rfl]

theorem witt_subspace_prop_of_witt_coeff_lem_26
    (hη : ∀ β (h : β ≠ 𝒯.root) (A : Type) [CommRing A] [Algebra K A] (f : R →ₐ[K] A)
      (Y : WittVector p A) (x : Fin s → WittVector p A),
      Y.coeff 0 = f (𝒯.ξ (𝒯.parent β) (𝒯.pos β)) →
      (∀ i, (x i).coeff 0 = f (𝒯.ξ β i)) →
      (∀ j ≤ m, (wittWittMvpolyDef_12 p K
          (fun o : Option (Fin s) => o.elim Y x) (𝒯.exchange β h).P).coeff j = 0) →
      ∀ j : Fin m, Y.coeff ((j : ℕ) + 1) =
        eval₂ f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) (η β j))
    (Q₀ : mvpolyPolyDef_128 R s m) (A : Type) [CommRing A] [Algebra K A]
    (z : 𝒯.ArtinGaloisNs1010 p K m A) (β : B) :
    eval₂ z.f.toRingHom (fun v => (z.x 𝒯.root v.1).coeff ((v.2 : ℕ) + 1)) Q₀ =
      z.f (𝒯.jac β) ^ N * eval₂ z.f.toRingHom (fun v => (z.x β v.1).coeff ((v.2 : ℕ) + 1))
        (IsAbsPropPred46 p K 𝒯 η N Q₀ (𝒯.depth β) β) := by
  induction hn : 𝒯.depth β using Nat.strong_induction_on generalizing β with
  | _ n ih =>
  subst hn
  by_cases hr : β = 𝒯.root
  · subst hr
    simp [witt_subspace_ne_lem_46, 𝒯.prod_eq_lem_36]
  have h_step_hyp_39224 : (fun v : Fin s × Fin m => eval₂ z.f.toRingHom
      (fun v => (z.x β v.1).coeff ((v.2 : ℕ) + 1))
      (if v.1 = 𝒯.pos β then η β v.2 else X v)) =
      fun v => (z.x (𝒯.parent β) v.1).coeff ((v.2 : ℕ) + 1) := by
    funext v
    split_ifs with core_arithmetic_eq_lem_15176
    · rw [core_arithmetic_eq_lem_15176]
      exact (hη β hr A z.f _ _ (z.coeff_zero _ _) (z.coeff_zero β) (z.prop_fld_2360 β hr)
          v.2).symm
    · rw [eval₂_X]
      exact (z.coeff_eq β hr v.1 core_arithmetic_eq_lem_15176 _ v.2.isLt).symm
  have h_le_hyp_6800 : z.f (𝒯.exchange β hr).wittSubspaceDef_162 ^ N * z.f (𝒯.exchange β hr).wittSubspaceDef_692 ^ N
      = 1 := by
    rw [← mul_pow, ← map_mul, witt_subspace_eq_lem_1378, map_one, one_pow]
  have h_step_hyp_21046 := eval₂Hom_bind₁ z.f.toRingHom (fun v => (z.x β v.1).coeff ((v.2 : ℕ) + 1))
    (fun v : Fin s × Fin m => if v.1 = 𝒯.pos β then η β v.2 else X v)
    (IsAbsPropPred46 p K 𝒯 η N Q₀ (𝒯.depth (𝒯.parent β)) (𝒯.parent β))
  simp only [coe_eval₂Hom] at h_step_hyp_21046
  rw [witt_subspace_eq_lem_750 𝒯 η N Q₀ hr, wittSubspaceDef_10, eval₂_mul, eval₂_C, aeval_eq_bind₁, h_step_hyp_21046, h_step_hyp_39224,
    𝒯.prod_eq_lem_146 β hr, map_mul, mul_pow,
    ih _ (𝒯.step β hr).1 (𝒯.parent β) rfl, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow]
  linear_combination (-(z.f (𝒯.jac (𝒯.parent β)) ^ N * eval₂ (z.f : R →+* A)
    (fun v => (z.x (𝒯.parent β) v.1).coeff ((v.2 : ℕ) + 1))
    (IsAbsPropPred46 p K 𝒯 η N Q₀ (𝒯.depth (𝒯.parent β)) (𝒯.parent β)))) * h_le_hyp_6800

end ExplicitBounds.WittSubspaceDegreeNs4
