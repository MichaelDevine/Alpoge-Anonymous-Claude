import Proofs.MvPolynomial.MvpolyPrimeFinset13
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyDefs6

noncomputable section

namespace aux_sym_4781.AuxNs3761

open MvPolynomial aux_sym_8528

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

def auxDef_11088 {R : Type} [CommRing R] [Algebra K R] {s H g m : ℕ}
    {Φ : FinrankSubmoduleStruct K R s H} {B : Type} [DecidableEq B] (𝒯 : AuxNs4274 p K Φ g B)
    (η : B → Fin m → mvpolyDef_24 R s m) (N : ℕ) (Q₀ : mvpolyDef_24 R s m) :
    ℕ → B → mvpolyDef_24 R s m
  | 0, _ => Q₀
  | n + 1, β => if h : β = 𝒯.root then Q₀ else
      aux_decl_98 (𝒯.pos β) (η β) (𝒯.exchange β h).mvpolyOptionDef_17 N
        (auxDef_11088 𝒯 η N Q₀ n (𝒯.parent β))

variable {p K} {R : Type} [CommRing R] [Algebra K R] {s H g m : ℕ}
  {Φ : FinrankSubmoduleStruct K R s H} {B : Type} [DecidableEq B] (𝒯 : AuxNs4274 p K Φ g B)
  (η : B → Fin m → mvpolyDef_24 R s m) (N : ℕ)

omit [CharP K p] [DecidableEq B] in
private theorem aux_eq_lem_16483 {β : B} (h : 𝒯.depth β = 0) : β = 𝒯.root := by
  by_contra hβ
  have := (𝒯.step β hβ).1
  omega

omit [CharP K p] in
theorem aux_eq_lem_14191 (Q₀ : mvpolyDef_24 R s m) (n : ℕ) :
    auxDef_11088 p K 𝒯 η N Q₀ n 𝒯.root = Q₀ := by
  cases n <;> simp [auxDef_11088]

omit [CharP K p] in
private theorem aux_lem_14948 (Q₀ : mvpolyDef_24 R s m) (n : ℕ) {β : B}
    (h : β ≠ 𝒯.root) :
    auxDef_11088 p K 𝒯 η N Q₀ (n + 1) β =
      aux_decl_98 (𝒯.pos β) (η β) (𝒯.exchange β h).mvpolyOptionDef_17 N
        (auxDef_11088 p K 𝒯 η N Q₀ n (𝒯.parent β)) := by
  simp [auxDef_11088, h]

omit [CharP K p] in
theorem linear_map_eq_lem_32 (n : ℕ) (β : B) :
    ∃ L : mvpolyDef_24 R s m →ₗ[R] mvpolyDef_24 R s m, ∀ Q₀,
      auxDef_11088 p K 𝒯 η N Q₀ n β = L Q₀ := by
  induction n generalizing β with
  | zero => exact ⟨LinearMap.id, fun _ => rfl⟩
  | succ n ih =>
    by_cases h : β = 𝒯.root
    · exact ⟨LinearMap.id, fun Q₀ => by rw [h, aux_eq_lem_14191]; rfl⟩
    obtain ⟨L, hL⟩ := ih (𝒯.parent β)
    refine ⟨LinearMap.mulLeft R (C ((𝒯.exchange β h).mvpolyOptionDef_17 ^ N)) ∘ₗ
      (aeval fun v : Fin s × Fin m => if v.1 = 𝒯.pos β then η β v.2 else X v).toLinearMap ∘ₗ L,
      fun Q₀ => ?_⟩
    rw [aux_lem_14948 𝒯 η N Q₀ n h, hL]
    rfl

omit [CharP K p] in
private theorem aux_eq_lem_4630 (Q₀ : mvpolyDef_24 R s m) {n n' : ℕ} {β : B}
    (hn : 𝒯.depth β ≤ n) (hn' : 𝒯.depth β ≤ n') :
    auxDef_11088 p K 𝒯 η N Q₀ n β = auxDef_11088 p K 𝒯 η N Q₀ n' β := by
  induction n generalizing n' β with
  | zero =>
    rw [aux_eq_lem_16483 𝒯 (Nat.le_zero.1 hn)]
    cases n' <;> simp [auxDef_11088]
  | succ n ih =>
    by_cases h : β = 𝒯.root
    · subst h
      cases n' <;> simp [auxDef_11088]
    have hlt := (𝒯.step β h).1
    obtain ⟨k, rfl⟩ : ∃ k, n' = k + 1 := ⟨n' - 1, by omega⟩
    rw [aux_lem_14948 𝒯 η N Q₀ n h, aux_lem_14948 𝒯 η N Q₀ k h,
      ih (n' := k) (β := 𝒯.parent β) (by omega) (by omega)]

omit [CharP K p] in
theorem aux_lem_7272 (Q₀ : mvpolyDef_24 R s m) {β : B} (h : β ≠ 𝒯.root) :
    auxDef_11088 p K 𝒯 η N Q₀ (𝒯.depth β) β =
      aux_decl_98 (𝒯.pos β) (η β) (𝒯.exchange β h).mvpolyOptionDef_17 N
      (auxDef_11088 p K 𝒯 η N Q₀ (𝒯.depth (𝒯.parent β)) (𝒯.parent β)) := by
  have hlt := (𝒯.step β h).1
  obtain ⟨r, hr⟩ : ∃ r, 𝒯.depth β = r + 1 := ⟨𝒯.depth β - 1, by omega⟩
  rw [hr, aux_lem_14948 𝒯 η N Q₀ r h,
    aux_eq_lem_4630 𝒯 η N Q₀ (n := r) (n' := 𝒯.depth (𝒯.parent β)) (by omega) le_rfl]

theorem coeff_eval_of_witt_lem_3
    (hη : ∀ β (h : β ≠ 𝒯.root) (A : Type) [CommRing A] [Algebra K A] (f : R →ₐ[K] A)
      (Y : WittVector p A) (x : Fin s → WittVector p A),
      Y.coeff 0 = f (𝒯.ξ (𝒯.parent β) (𝒯.pos β)) →
      (∀ i, (x i).coeff 0 = f (𝒯.ξ β i)) →
      (∀ j ≤ m, (wittMvpolyEvalDef_6 p K
          (fun o : Option (Fin s) => o.elim Y x) (𝒯.exchange β h).P).coeff j = 0) →
      ∀ j : Fin m, Y.coeff ((j : ℕ) + 1) =
        eval₂ f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) (η β j))
    (Q₀ : mvpolyDef_24 R s m) (A : Type) [CommRing A] [Algebra K A]
    (z : 𝒯.AuxNs2342 p K m A) (β : B) :
    eval₂ z.f.toRingHom (fun v => (z.x 𝒯.root v.1).coeff ((v.2 : ℕ) + 1)) Q₀ =
      z.f (𝒯.jac β) ^ N * eval₂ z.f.toRingHom (fun v => (z.x β v.1).coeff ((v.2 : ℕ) + 1))
        (auxDef_11088 p K 𝒯 η N Q₀ (𝒯.depth β) β) := by
  induction hn : 𝒯.depth β using Nat.strong_induction_on generalizing β with
  | _ n ih =>
  subst hn
  by_cases hr : β = 𝒯.root
  · subst hr
    simp [aux_eq_lem_14191, 𝒯.aux_sym_1200]
  have h_step_34666 : (fun v : Fin s × Fin m => eval₂ z.f.toRingHom
      (fun v => (z.x β v.1).coeff ((v.2 : ℕ) + 1))
      (if v.1 = 𝒯.pos β then η β v.2 else X v)) =
      fun v => (z.x (𝒯.parent β) v.1).coeff ((v.2 : ℕ) + 1) := by
    funext v
    split_ifs with aux_sym_6589
    · rw [aux_sym_6589]
      exact (hη β hr A z.f _ _ (z.coeff_zero _ _) (z.coeff_zero β) (z.fld_2944 β hr)
          v.2).symm
    · rw [eval₂_X]
      exact (z.coeff_eq β hr v.1 aux_sym_6589 _ v.2.isLt).symm
  have h_step_24407 : z.f (𝒯.exchange β hr).mvpolyOptionDef_6 ^ N * z.f (𝒯.exchange β hr).mvpolyOptionDef_17 ^ N
      = 1 := by
    rw [← mul_pow, ← map_mul, aux_eq_lem_6484, map_one, one_pow]
  have h_step_18622 := eval₂Hom_bind₁ z.f.toRingHom (fun v => (z.x β v.1).coeff ((v.2 : ℕ) + 1))
    (fun v : Fin s × Fin m => if v.1 = 𝒯.pos β then η β v.2 else X v)
    (auxDef_11088 p K 𝒯 η N Q₀ (𝒯.depth (𝒯.parent β)) (𝒯.parent β))
  simp only [coe_eval₂Hom] at h_step_18622
  rw [aux_lem_7272 𝒯 η N Q₀ hr, aux_decl_98, eval₂_mul, eval₂_C, aeval_eq_bind₁, h_step_18622, h_step_34666,
    𝒯.aux_sym_3320 β hr, map_mul, mul_pow,
    ih _ (𝒯.step β hr).1 (𝒯.parent β) rfl, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow]
  linear_combination (-(z.f (𝒯.jac (𝒯.parent β)) ^ N * eval₂ (z.f : R →+* A)
    (fun v => (z.x (𝒯.parent β) v.1).coeff ((v.2 : ℕ) + 1))
    (auxDef_11088 p K 𝒯 η N Q₀ (𝒯.depth (𝒯.parent β)) (𝒯.parent β)))) * h_step_24407

end aux_sym_4781.AuxNs3761
