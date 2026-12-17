import Proofs.WittVector.WittMvpolySubmoduleMem24
import Proofs.WittVector.WittMvpolyAlgHom5

section

noncomputable section

namespace aux_sym_4781.AuxNs2318

open aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_4781.aux_sym_9450
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

theorem mvpoly_aeval_lem_8 (K : Type) [Field K] (d r : ℕ) (h : MvPolynomial (Fin 2) K)
    (i : Fin d) :
    mvpolyAevalDef_27 K d r h i =
      rename (fun y => (y, i))
        (aeval (![X aux_sym_5167.aux_sym_349.AuxStruct24.a, X aux_sym_5167.aux_sym_349.AuxStruct24.c - X aux_sym_5167.aux_sym_349.AuxStruct24.a]  :
          Fin 2 → MvPolynomial (aux_sym_5167.aux_sym_349.AuxStruct24 r) K)
          h) := by
  rw [mvpolyAevalDef_27, comp_aeval_apply]
  exact congrArg (fun f => aeval f h) (funext fun j => by fin_cases j <;> simp)

section h_step_3307

variable {p : ℕ} {K : Type} [Field K] {r m : ℕ}

private def mvpolyDef_308 (K : Type) [Field K] (r : ℕ) : Fin 2 → MvPolynomial (aux_sym_5167.aux_sym_349.AuxStruct24 r) K :=
  ![X aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274 ^ r * X aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275, X aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246 ^ r * X
      aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389]

private theorem aux_lem_25201 (y : aux_sym_5167.aux_sym_349.AuxStruct24 r) :
    aux_sym_2528 p (auxDef_10575 r m) K (X y) = (aux_sym_3790 p (auxDef_10575 r m) K y).coeff 0 ^ p ^ m := by
  rw [aux_sym_2528, aeval_X, Nat.add_sub_cancel]

private theorem coeff_eq_lem_109 {ι S : Type} [CommRing S] [Algebra K S] (ζ : aux_sym_3628 p ι S) (x : ι) :
    ev K (fun _ : ι => m + 1) ζ (aux_sym_2528 p (fun _ : ι => m + 1) K (X x)) = (ζ x).coeff 0 ^ p ^ m := by
  have : (aux_sym_3790 p (fun _ : ι => m + 1) K x).coeff 0 = X ⟨(x, 0), Nat.succ_pos m⟩ := by
    simp [aux_sym_3790, WittVector.coeff_mk]
  rw [aux_sym_2528, aeval_X, this, map_pow, Nat.add_sub_cancel]
  exact congrArg (· ^ p ^ m) (aux_lem_23598 (K := K) (dep := fun _ : ι => m + 1) ζ ⟨(x, 0), Nat.succ_pos m⟩)

private theorem aeval_of_mvpoly_prime_lem [Fact p.Prime] (h : MvPolynomial (Fin 2) K) :
    ev K (auxDef_2553 2 (m + 1)) (auxDef_13196 p K r m) (aux_sym_2528 p (auxDef_2553 2 (m + 1)) K h) =
      aux_sym_2528 p (auxDef_10575 r m) K (aeval (mvpolyDef_308 K r) h) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  congr 1
  refine algHom_ext fun i => ?_
  rw [AlgHom.comp_apply, AlgHom.comp_apply, aeval_X, coeff_eq_lem_109]
  fin_cases i <;>
    simp only [auxDef_13196, mvpolyDef_308, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, map_mul, map_pow, aux_lem_25201,
      ← WittVector.constantCoeff_apply] <;>
    ring

private theorem mvpoly_mem_of_prime_lem_3 [Fact p.Prime] (j : Fin 2) :
    aux_sym_2528 p (auxDef_10575 r m) K ((![X aux_sym_5167.aux_sym_349.AuxStruct24.a, X aux_sym_5167.aux_sym_349.AuxStruct24.c - X aux_sym_5167.aux_sym_349.AuxStruct24.a] :
            Fin 2 → MvPolynomial (aux_sym_5167.aux_sym_349.AuxStruct24 r) K) j) ∈
      submoduleDef_45 p (auxDef_10575 r m) K 1 1 := by
  have hj : ((![X aux_sym_5167.aux_sym_349.AuxStruct24.a, X aux_sym_5167.aux_sym_349.AuxStruct24.c - X aux_sym_5167.aux_sym_349.AuxStruct24.a] : Fin 2 →
      MvPolynomial (aux_sym_5167.aux_sym_349.AuxStruct24 r) K) j).IsHomogeneous 1 := by
    fin_cases j
    · exact isHomogeneous_X K _
    · exact (isHomogeneous_X K _).sub (isHomogeneous_X K _)
  simpa using mem_of_mvpoly_lem_95 (p := p) (fun _ => Nat.le_add_left 1 m) hj

private theorem mem_of_prime_lem_38 [Fact p.Prime] (j : Fin 2) :
    aux_sym_2528 p (auxDef_10575 r m) K (mvpolyDef_308 K r j) ∈ submoduleDef_45 p (auxDef_10575 r m) K 1 ((r : ℝ) + 1) := by
  have hj : (mvpolyDef_308 K r j).IsHomogeneous (1 * r + 1) := by
    fin_cases j <;> exact ((isHomogeneous_X K _).pow r).mul (isHomogeneous_X K _)
  simpa using mem_of_mvpoly_lem_95 (p := p) (fun _ => Nat.le_add_left 1 m) hj

private theorem mvpoly_aeval_mem_of_prime_lem_2 [Fact p.Prime] {k : ℕ} (hk : 1 ≤ k)
    (h : MvPolynomial (Fin 2) (aux_sym_7932 p)) {δ : ℕ} (hh : h.totalDegree ≤ δ) :
    aux_sym_2528 p (auxDef_10575 r m) _
              (aeval (![X aux_sym_5167.aux_sym_349.AuxStruct24.a, X aux_sym_5167.aux_sym_349.AuxStruct24.c - X aux_sym_5167.aux_sym_349.AuxStruct24.a] : Fin 2 →
                  MvPolynomial (aux_sym_5167.aux_sym_349.AuxStruct24 r) (aux_sym_7932 p)) h) -
            aux_sym_2528 p (auxDef_10575 r m) _ (aeval (mvpolyDef_308 (aux_sym_7932 p) r) h) ∈
      submoduleDef_66 p (aux_sym_7932 p) r m k * submoduleDef_45 p (auxDef_10575 r m) _ 1 (δ * ((r : ℝ) + 1)) := by
  have e₀ : (![X aux_sym_5167.aux_sym_349.AuxStruct24.a, X aux_sym_5167.aux_sym_349.AuxStruct24.c - X aux_sym_5167.aux_sym_349.AuxStruct24.a] 0 : MvPolynomial
      (aux_sym_5167.aux_sym_349.AuxStruct24 r) (aux_sym_7932 p)) - mvpolyDef_308 (aux_sym_7932 p) r 0 =
      map (Int.castRingHom _) (aux_sym_5167.aux_sym_349.rel r 2) := by
    simp [aux_sym_5167.aux_sym_349.rel, mvpolyDef_308]
  have e₁ : (![X aux_sym_5167.aux_sym_349.AuxStruct24.a, X aux_sym_5167.aux_sym_349.AuxStruct24.c - X aux_sym_5167.aux_sym_349.AuxStruct24.a] 1 : MvPolynomial
      (aux_sym_5167.aux_sym_349.AuxStruct24 r) (aux_sym_7932 p)) - mvpolyDef_308 (aux_sym_7932 p) r 1 =
      map (Int.castRingHom _) (aux_sym_5167.aux_sym_349.rel r 4) + map (Int.castRingHom _) (aux_sym_5167.aux_sym_349.rel r 3) :=
          by
    simp [aux_sym_5167.aux_sym_349.rel, mvpolyDef_308]
    ring
  rw [comp_aeval_apply, comp_aeval_apply]
  refine aeval_mem_lem_20 _ (by positivity) _ _
    (fun j => aux_sym_3449 (mvpoly_mem_of_prime_lem_3 j) (le_add_of_nonneg_left r.cast_nonneg))
    mem_of_prime_lem_38 (Fin.forall_fin_two.2 ⟨?_, ?_⟩) h δ hh <;>
    refine mem_of_submodule_lem_94 _ ?_ <;> rw [← map_sub]
  · rw [e₀]
    exact mem_of_prime_lem_2 p r m k 2 hk
  · rw [e₁, map_add]
    exact add_mem (mem_of_prime_lem_2 p r m k 4 hk)
      (mem_of_prime_lem_2 p r m k 3 hk)

private theorem mem_of_prime_lem_23 [Fact p.Prime] {Q : AuxStruct4 K (auxDef_10575 r m)}
    (τ : aux_sym_5167.aux_sym_349.AuxStruct24 r → ℝ) (hτ : ∀ x, 0 ≤ τ x) {A B : ℝ}
    (h₁ : Q ∈ submoduleDef_45 p (auxDef_10575 r m) K (aux_sym_5845 {aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275}) A)
    (h₂ : Q ∈ submoduleDef_45 p (auxDef_10575 r m) K (aux_sym_5845 {aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389}) A)
    (h₃ : Q ∈ submoduleDef_45 p (auxDef_10575 r m) K (aux_sym_5845 {aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274}) B)
    (h₄ : Q ∈ submoduleDef_45 p (auxDef_10575 r m) K (aux_sym_5845 {aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246}) B)
    (h₅ : Q ∈ submoduleDef_45 p (auxDef_10575 r m) K (aux_sym_5845 ({aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275, aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389,
        aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274, aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246}ᶜ)) 0) :
    Q ∈ submoduleDef_45 p (auxDef_10575 r m) K τ (τ aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275 * A + τ aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389 * A + τ
        aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274 * B + τ aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246 * B) := by
  set S := ∑ y, τ y
  have hS : 0 ≤ S := Finset.sum_nonneg fun y _ => hτ y
  set w : aux_sym_5167.aux_sym_349.AuxStruct24 r → ℝ :=
      fun x => τ aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275 * aux_sym_5845 {aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275} x + τ aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389 * aux_sym_5845 {aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389} x +
    τ aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274 * aux_sym_5845 {aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274} x + τ aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246 * aux_sym_5845 {aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246}
        x + S * aux_sym_5845 {aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275, aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389, aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274, aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246}ᶜ x
    with hw
  have hle : ∀ x, τ x ≤ w x := by
    intro x
    by_cases h : x ∈ ({aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275, aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389, aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274,
        aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246} : Finset (aux_sym_5167.aux_sym_349.AuxStruct24 r))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl <;> simp [hw, aux_sym_5845]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
      obtain ⟨h₁, h₂, h₃, h₄⟩ := h
      have hx : τ x ≤ S := Finset.single_le_sum (fun y _ => hτ y) (Finset.mem_univ x)
      simpa [hw, aux_sym_5845, h₁, h₂, h₃, h₄] using hx
  refine aux_sym_6919.2 fun a ha => (aux_lem_31732 hle a).trans ?_
  have e : aux_sym_377 p w a = τ aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275 * aux_sym_377 p (aux_sym_5845 {aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275}) a + τ
      aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389 * aux_sym_377 p (aux_sym_5845 {aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389}) a +
      τ aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274 * aux_sym_377 p (aux_sym_5845 {aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274}) a + τ aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246 * aux_sym_377 p (aux_sym_5845
          {aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246}) a +
      S * aux_sym_377 p (aux_sym_5845 ({aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275, aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389, aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274,
          aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246}ᶜ)) a := by
    simp only [hw, sum_eq_lem_382, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e]
  linarith [mul_le_mul_of_nonneg_left (aux_sym_6919.1 h₁ a ha) (hτ aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275),
    mul_le_mul_of_nonneg_left (aux_sym_6919.1 h₂ a ha) (hτ aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389),
    mul_le_mul_of_nonneg_left (aux_sym_6919.1 h₃ a ha) (hτ aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274),
    mul_le_mul_of_nonneg_left (aux_sym_6919.1 h₄ a ha) (hτ aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246),
    mul_le_mul_of_nonneg_left (aux_sym_6919.1 h₅ a ha) hS]

private theorem aux_lem_20976 [Fact p.Prime] (j : Fin 2) :
    aux_sym_6310.aux_sym_3264 (auxDef_1737 p (auxDef_10575 r m) (aux_sym_7932 p) (m + 1) Finset.univ) ((r + 1 : ℕ) : ℤ) m
      (auxDef_13196 p (aux_sym_7932 p) r m j) := by
  have hu (y : aux_sym_5167.aux_sym_349.AuxStruct24 r) : aux_sym_6310.aux_sym_3264 (auxDef_1737 p (auxDef_10575 r m) (aux_sym_7932 p) (m + 1) Finset.univ) 1 m
      (aux_sym_3790 p (auxDef_10575 r m) (aux_sym_7932 p) y) :=
    (mem_of_finset_lem_39 Finset.univ y m).aux_lem_439 (by simp)
  fin_cases j
  · exact (((hu aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_274).pow r).mul (hu aux_sym_5167.aux_sym_349.AuxStruct24.aux_decl_275)).aux_lem_439 (by push_cast; ring)
  · exact (((hu aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_246).pow r).mul (hu aux_sym_5167.aux_sym_349.AuxStruct24.aux_sym_3389)).aux_lem_439 (by push_cast; ring)

private theorem submodule_mem_of_prime_lem_4 [Fact p.Prime] {s l k : ℕ} (hr : 2 ≤ r)
    (hl : 2 * s + 1 ≤ l) (hp : r ^ 2 < p) (hk : auxDef_6229 r s l m ≤ k) (τ : aux_sym_5167.aux_sym_349.AuxStruct24 r → ℝ)
    (hτ : ∀ x, 0 ≤ τ x) (δ : ℕ) {x : AuxStruct4 (aux_sym_7932 p) (auxDef_2553 2 (m + 1))}
    (hx : x ∈ submoduleDef_110 p (aux_sym_7932 p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ) :
    ev (aux_sym_7932 p) (auxDef_2553 2 (m + 1)) (auxDef_13196 p _ r m) x ∈
      Submodule.span (aux_sym_7932 p) (submoduleDef_68 p r s l m k τ) *
        submoduleDef_45 p (auxDef_10575 r m) _ 1 (2 * auxDef_9942 r s l m + ((r : ℝ) + 1) * δ) := by
  suffices submoduleDef_110 p (aux_sym_7932 p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ ≤
      (Submodule.span (aux_sym_7932 p) (submoduleDef_68 p r s l m k τ) *
        submoduleDef_45 p (auxDef_10575 r m) _ 1 (2 * auxDef_9942 r s l m + ((r : ℝ) + 1) * δ)).comap
        (ev (aux_sym_7932 p) (auxDef_2553 2 (m + 1)) (auxDef_13196 p _ r m)).toLinearMap from this hx
  refine Submodule.span_le.2 ?_
  rintro _ ⟨P, hP, A, hA, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_mul]
  obtain ⟨aux_sym_3628, hE, h₁, h₂, h₃, h₄, h₅⟩ := mem_of_prime_lem_68 p r s l m P hr hl hp hP
  have aux_sym_8921 : (r + 1) * (2 * aux_sym_5167.aux_sym_349.aux_sym_4230 m * (l + s)) ≤ auxDef_6229 r s l m :=
    Nat.mul_le_mul_right _ (by have := Nat.le_self_pow (by norm_num : 4 ≠ 0) r; omega)
  have h_step_26073 : aux_sym_3628 ∈ submoduleDef_68 p r s l m k τ :=
    ⟨submodule_mem_of_prime_lem p r s l m k P aux_sym_3628 hr hl hp hk hP hE,
      aux_sym_3449 (mem_of_prime_lem_42 p r s l m aux_sym_3628 hr hl h₁ h₂ h₃ h₄ h₅).1
        (by exact_mod_cast aux_sym_8921),
      mem_of_prime_lem_23 τ hτ h₁ h₂ h₃ h₄ h₅⟩
  have hX (y : aux_sym_5167.aux_sym_349.AuxStruct24 r) : auxDef_6301 p (aux_sym_7932 p) r m y ∈ submoduleDef_45 p (auxDef_10575 r m) (aux_sym_7932 p) 1 1 :=
      by
    unfold auxDef_6301
    simpa using mem_of_mvpoly_lem_95 (p := p) (fun _ => Nat.le_add_left 1 m)
      (isHomogeneous_X (aux_sym_7932 p) y)
  have h_step_22370 := AuxNs2270.aux_mem_lem_1242 (fun _ => le_rfl) (aux_lem_20976 (r := r)) hA
  rw [hE, mul_assoc, mul_left_comm]
  refine Submodule.mul_mem_mul (Submodule.subset_span h_step_26073)
    (aux_sym_3449 (aux_sym_3570 (aux_mem_lem_1507 (aux_sym_3570 (hX _) (hX _)) _) h_step_22370) (le_of_eq ?_))
  push_cast
  ring

end h_step_3307

theorem mvpoly_aeval_mem_of_prime_lem (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)
    (h : MvPolynomial (Fin 2) K) (δ : ℕ) (hh : h.totalDegree ≤ δ) :
    aux_sym_2528 p (auxDef_10575 r m) K (aeval (![X aux_sym_5167.aux_sym_349.AuxStruct24.a, X aux_sym_5167.aux_sym_349.AuxStruct24.c - X
            aux_sym_5167.aux_sym_349.AuxStruct24.a] : Fin 2 → MvPolynomial (aux_sym_5167.aux_sym_349.AuxStruct24 r) K)
            h) ∈
      submoduleDef_45 p (auxDef_10575 r m) K 1 δ := by
  rw [comp_aeval_apply]
  simpa using aeval_mem_lem_6 zero_le_one _ mvpoly_mem_of_prime_lem_3 h δ hh

theorem mvpoly_submodule_mem_of_prime_lem (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (hr : 2 ≤ r)
    (hl : 2 * s + 1 ≤ l) (hp : r ^ 2 < p) (hk : auxDef_6229 r s l m ≤ k) (τ : aux_sym_5167.aux_sym_349.AuxStruct24 r → ℝ)
    (hτ : ∀ x, 0 ≤ τ x) (h : MvPolynomial (Fin 2) (aux_sym_7932 p)) (δ : ℕ) (hh : h.totalDegree ≤ δ)
    (h_step_35614 : aux_sym_2528 p _ (aux_sym_7932 p) h ∈ submoduleDef_110 p (aux_sym_7932 p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ) :
    aux_sym_2528 p (auxDef_10575 r m) _
            (aeval (![X aux_sym_5167.aux_sym_349.AuxStruct24.a, X aux_sym_5167.aux_sym_349.AuxStruct24.c - X aux_sym_5167.aux_sym_349.AuxStruct24.a] : Fin 2 →
                MvPolynomial (aux_sym_5167.aux_sym_349.AuxStruct24 r) (aux_sym_7932 p)) h) ∈
      Submodule.span _ (submoduleDef_68 p r s l m k τ) *
          submoduleDef_45 p (auxDef_10575 r m) _ 1 (2 * auxDef_9942 r s l m + ((r : ℝ) + 1) * δ) ⊔
        submoduleDef_66 p _ r m k * submoduleDef_45 p (auxDef_10575 r m) _ 1 (δ * ((r : ℝ) + 1)) := by
  have hk₁ : 1 ≤ k := le_trans (Nat.mul_pos (by positivity) (Nat.mul_pos
    (by unfold aux_sym_5167.aux_sym_349.aux_sym_4230; positivity) (by omega))) hk
  have hE := submodule_mem_of_prime_lem_4 hr hl hp hk τ hτ δ h_step_35614
  rw [aeval_of_mvpoly_prime_lem] at hE
  have hsum := add_mem (Submodule.mem_sup_right (mvpoly_aeval_mem_of_prime_lem_2 hk₁ h hh))
    (Submodule.mem_sup_left hE)
  rwa [sub_add_cancel] at hsum

end aux_sym_4781.AuxNs2318
