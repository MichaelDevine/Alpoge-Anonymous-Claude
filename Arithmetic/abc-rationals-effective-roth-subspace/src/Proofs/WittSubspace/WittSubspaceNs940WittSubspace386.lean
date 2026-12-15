import Proofs.WittSubspace.WittSubspaceNs940CoreArithmeticNs1198
import Proofs.WittSubspace.WittSubspaceDegreeNs4WittEq98

noncomputable section

namespace ExplicitBounds.WittSubspaceNs940

open MvPolynomial WittJetPolynomials PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

section IsArtinGaloisExistsPred464

variable (p : ℕ) [Fact p.Prime]

private abbrev wittSubspaceDef_386 (s m : ℕ) := Option (Fin s) × Fin m

private def wittSubspaceDef_50 {s m : ℕ} (v : wittSubspaceDef_386 s m) : ℕ :=
  ((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1)

private def wittDef_42 {s m : ℕ} (v : wittSubspaceDef_386 s m) : ℕ := p ^ ((v.2 : ℕ) + 1)

private def wittDef_116 {A : Type} [CommRing A] {s m : ℕ} (y : wittSubspaceDef_386 s m → A) (n : ℕ)
    (i : Fin s) : WittVector p A :=
  IsWittAbsLtPred p 1 (fun j => y (none, j)) ^ n * IsWittAbsLtPred p 1 (fun j => y (some i, j))

private def mvpolyPolyDef_614 (R : Type) [CommRing R] {s m : ℕ} (e : Fin s → ℤ) (v : Fin s × Fin m) :
    MvPolynomial (wittSubspaceDef_386 s m) R :=
  (wittDef_116 p (X : wittSubspaceDef_386 s m → MvPolynomial (wittSubspaceDef_386 s m) R)
    (e v.1 % (p : ℤ) ^ m).toNat v.1).coeff ((v.2 : ℕ) + 1)

private def coeffAbsWittDef_2 (R : Type) [CommRing R] {s m : ℕ} :
    wittSubspaceDef_386 s m → MvPolynomial (primeDef_282 s m) R
  | (none, j) => X (Sum.inl (none, j.succ))
  | (some i, j) => X (Sum.inr i) ^ p ^ ((j : ℕ) + 1) * X (Sum.inl (some i, j.succ))

private def mvpolyPolyWittDef_6 {A : Type} [CommRing A] {s m : ℕ} (u : WittVector p A)
    (u' : Fin s → WittVector p A) (a : A) (c : Fin s → A) : wittSubspaceDef_386 s m → A
  | (none, j) => a ^ p ^ ((j : ℕ) + 1) * u.coeff ((j : ℕ) + 1)
  | (some i, j) => c i ^ p ^ ((j : ℕ) + 1) * (u' i).coeff ((j : ℕ) + 1)

private def mvpolyPolyDef_1072 (R : Type) [CommRing R] {s m : ℕ} (W : ℕ) (e : Fin s → ℤ)
    (q : mvpolyPolyDef_128 R s m) : MvPolynomial (primeDef_282 s m) R :=
  ∑ b ∈ (aeval (mvpolyPolyDef_614 p R e) q).support, C ((aeval (mvpolyPolyDef_614 p R e) q).coeff b) *
    X (Sum.inl (none, 0)) ^ (W - Finsupp.weight (wittDef_42 p) b) *
      ∏ v ∈ b.support, coeffAbsWittDef_2 p R v ^ b v

omit [Fact p.Prime] in
private theorem coeff_lt_lem_44 {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) :
    (IsWittAbsLtPred p x₀ y).coeff 0 = x₀ := by
  simp [IsWittAbsLtPred]

omit [Fact p.Prime] in
private theorem coeff_eq_lem_102 {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) {j : ℕ}
    (h : j < m) : (IsWittAbsLtPred p x₀ y).coeff (j + 1) = y ⟨j, h⟩ := by
  simp [IsWittAbsLtPred, h]

private theorem coeff_eq_of_witt_prime_lem_8 {A : Type} [CommRing A] (x : WittVector p A) (n : ℕ) :
    (x ^ n).coeff 0 = x.coeff 0 ^ n := by
  simp only [← WittVector.constantCoeff_apply, map_pow]

private theorem witt_eq_lem_120 {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) {s m : ℕ}
    (y : wittSubspaceDef_386 s m → A) (n : ℕ) (i : Fin s) :
    WittVector.map g (wittDef_116 p y n i) = wittDef_116 p (fun v => g (y v)) n i := by
  simp [wittDef_116, WittSubspaceDegreeNs4.witt_eq_lem_98]

omit [Fact p.Prime] in
private theorem witt_subspace_prop_lem_810 {R : Type} [CommRing R] {s m : ℕ} (c : Option (Fin s)) :
    WittSubspaceNs982 (mvpolyPolyDef_166 (R := R) (wittSubspaceDef_50 p (s := s) (m := m))) 0 m
      (IsWittAbsLtPred p (A := MvPolynomial (wittSubspaceDef_386 s m) R) 1 fun j => X (c, j)) := by
  intro j _
  rcases j with _ | j
  · simpa [IsWittAbsLtPred] using (mvpolyPolyDef_166 (R := R) (wittSubspaceDef_50 p (s := s) (m := m))).one
  · simp only [IsWittAbsLtPred, WittVector.coeff_mk]
    split_ifs with h
    · refine mvpoly_poly_mono_iff_lem _ (le_of_eq ?_) (mvpoly_poly_supp_mem_lem_4 (R := R) (wittSubspaceDef_50 p) (c, ⟨j,
        h⟩))
      simp only [wittSubspaceDef_50]
      push_cast
      ring
    · exact zero_mem _

private theorem witt_subspace_mem_of_mvpoly_poly_lem_86 {R : Type} [CommRing R] {s m : ℕ}
    [CharP (MvPolynomial (wittSubspaceDef_386 s m) R) p] (e : Fin s → ℤ) (v : Fin s × Fin m) :
    mvpolyPolyDef_614 p R e v ∈ mvpolyPolyDef_922 (wittSubspaceDef_50 p) (wittSubspaceDef_150 p v : ℤ) := by
  have hm := mvpoly_poly_mono_iff_lem (R := R) (wittSubspaceDef_50 p (s := s) (m := m))
  have h : WittSubspaceNs982 (mvpolyPolyDef_166 (R := R) (wittSubspaceDef_50 p (s := s) (m := m))) 0 m
      (wittDef_116 p (X : wittSubspaceDef_386 s m → MvPolynomial (wittSubspaceDef_386 s m) R)
        (e v.1 % (p : ℤ) ^ m).toNat v.1) := by
    simpa only [wittDef_116, add_zero] using
      WittSubspaceNs982.mul hm (WittSubspaceNs982.pow hm (witt_subspace_prop_lem_810 p none) _) (witt_subspace_prop_lem_810 p (some v.1))
  refine hm (le_of_eq ?_) (h ((v.2 : ℕ) + 1) (by omega))
  simp only [wittSubspaceDef_150]
  push_cast
  ring

private theorem witt_subspace_prop_lem_784 (K : Type) [Field K] [CharP K p] {R : Type} [CommRing R]
    [Algebra K R] {s m W : ℕ} (e : Fin s → ℤ) (q : mvpolyPolyDef_128 R s m)
    (hq : PolynomialRingsNs1934 (wittSubspaceDef_150 p) W q) : PolynomialRingsNs1934 (wittSubspaceDef_50 p) W (aeval (mvpolyPolyDef_614 p R e) q) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro b hb
    exact absurd (Subsingleton.elim _ _) (mem_support_iff.mp hb)
  · have : CharP (MvPolynomial (wittSubspaceDef_386 s m) R) p :=
      charP_of_injective_algebraMap
        (algebraMap K (MvPolynomial (wittSubspaceDef_386 s m) R)).injective p
    rw [← polynomial_rings_iff_of_mvpoly_poly_lem_32] at hq ⊢
    exact polynomial_rings_mem_of_mvpoly_poly_lem_82 _ _ _ (fun v => witt_subspace_mem_of_mvpoly_poly_lem_86 p e v) hq

omit [Fact p.Prime] in
private theorem witt_subspace_le_lem_986 {s m : ℕ} (b : wittSubspaceDef_386 s m →₀ ℕ) :
    Finsupp.weight (wittDef_42 p) b ≤ Finsupp.weight (wittSubspaceDef_50 p) b := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, wittDef_42, wittSubspaceDef_50]
  exact Finset.sum_le_sum fun v _ =>
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

private theorem witt_subspace_prop_of_mvpoly_poly_lem_350 {K R σ : Type} [Field K] [CommRing R] [Algebra K R]
    (V : Submodule K R) {r : R} (hr : r ∈ V)
    {P : MvPolynomial σ R} (hP : P ∈ (MvPolynomial.map (σ := σ) (algebraMap K R)).range)
    (a : σ →₀ ℕ) : (C r * P).coeff a ∈ V := by
  obtain ⟨P', rfl⟩ := RingHom.mem_range.1 hP
  rw [coeff_C_mul, coeff_map, mul_comm, ← Algebra.smul_def]
  exact V.smul_mem _ hr

private theorem coeff_mem_of_submodule_lem_2 {K R : Type} [Field K] [CommRing R] [Algebra K R]
    {s m : ℕ} (e : Fin s → ℤ) (q : mvpolyPolyDef_128 R s m) (V : Submodule K R)
    (hq : ∀ b, q.coeff b ∈ V) (b : wittSubspaceDef_386 s m →₀ ℕ) :
    (aeval (mvpolyPolyDef_614 p R e) q).coeff b ∈ V := by
  classical
  have hφ : ∀ v : Fin s × Fin m,
      mvpolyPolyDef_614 p R e v ∈ (MvPolynomial.map (σ := wittSubspaceDef_386 s m) (algebraMap K R)).range :=
    fun v => RingHom.mem_range.2 ⟨mvpolyPolyDef_614 p K e v, by
      rw [mvpolyPolyDef_614, mvpolyPolyDef_614, ← WittVector.map_coeff, witt_eq_lem_120]
      simp [map_X]⟩
  rw [q.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun c _ => ?_
  rw [aeval_monomial, algebraMap_eq]
  exact witt_subspace_prop_of_mvpoly_poly_lem_350 V (hq c) (prod_mem fun v _ => pow_mem (hφ v) _) b

omit [Fact p.Prime] in
private theorem witt_subspace_mem_lem_384 {R : Type} [CommRing R] {s m : ℕ} (v : wittSubspaceDef_386 s m) :
    coeffAbsWittDef_2 p R v ∈ mvpolyPolyDef_922 (logDef_18 p) ((2 * wittDef_42 p v : ℕ) : ℤ) := by
  obtain ⟨_ | i, j⟩ := v
  · refine mvpoly_poly_mono_iff_lem _ (Nat.cast_le.2 ?_)
      (mvpoly_poly_supp_mem_lem_4 (R := R) (logDef_18 p) (Sum.inl (none, j.succ)))
    simp only [logDef_18, wittDef_42, Sum.elim_inl, Fin.val_succ]
    exact Nat.le_mul_of_pos_left _ two_pos
  · have h := (mvpolyPolyDef_166 (R := R) (logDef_18 p (s := s) (m := m))).mul
      (ExplicitBounds.witt_subspace_mem_lem_530 (mvpolyPolyDef_166 (R := R) (logDef_18 p (s := s) (m := m)))
        (mvpoly_poly_supp_mem_lem_4 (R := R) (logDef_18 p) (Sum.inr i)) (p ^ ((j : ℕ) + 1)))
      (mvpoly_poly_supp_mem_lem_4 (R := R) (logDef_18 p) (Sum.inl (some i, j.succ)))
    refine mvpoly_poly_mono_iff_lem _ (le_of_eq ?_) h
    simp only [logDef_18, wittDef_42, Sum.elim_inl, Sum.elim_inr, Fin.val_succ]
    push_cast
    ring

private theorem witt_subspace_prop_lem_454 (K : Type) [Field K] [CharP K p] {R : Type} [CommRing R]
    [Algebra K R] {s m W : ℕ} (e : Fin s → ℤ) (q : mvpolyPolyDef_128 R s m)
    (hq : PolynomialRingsNs1934 (wittSubspaceDef_150 p) W q) : PolynomialRingsNs1934 (logDef_18 p) (2 * W) (mvpolyPolyDef_1072 p R W e q) := by
  classical
  rw [← polynomial_rings_iff_of_mvpoly_poly_lem_32]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  have hdb : Finsupp.weight (wittDef_42 p) b ≤ W :=
    (witt_subspace_le_lem_986 p b).trans (witt_subspace_prop_lem_784 p K e q hq b hb)
  have hG := polynomial_rings_mem_of_mvpoly_poly_lem_104 (fun v => 2 * wittDef_42 p v) (logDef_18 p) (coeffAbsWittDef_2 p R)
    (witt_subspace_mem_lem_384 p) b
  rw [Finsupp.prod] at hG
  have h := (mvpolyPolyDef_166 (logDef_18 p)).mul ((mvpolyPolyDef_166 (logDef_18 p)).mul
    (mvpoly_poly_supp_mem_lem_76 (logDef_18 p) ((aeval (mvpolyPolyDef_614 p R e) q).coeff b))
    (ExplicitBounds.witt_subspace_mem_lem_530 (mvpolyPolyDef_166 (logDef_18 p))
      (mvpoly_poly_supp_mem_lem_4 (R := R) (logDef_18 p) (Sum.inl (none, 0) : primeDef_282 s m))
      (W - Finsupp.weight (wittDef_42 p) b))) hG
  refine mvpoly_poly_mono_iff_lem (logDef_18 p) ?_ h
  have h2 : Finsupp.weight (fun v => 2 * wittDef_42 p v) b =
      2 * Finsupp.weight (wittDef_42 p) b := by
    simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  have h1 : logDef_18 p (Sum.inl (none, 0) : primeDef_282 s m) = 1 := by simp [logDef_18]
  rw [h2, h1]
  push_cast [Nat.cast_sub hdb]
  have h_abs_le_hyp_52 : (Finsupp.weight (wittDef_42 p) b : ℤ) ≤ W := Nat.cast_le.2 hdb
  linarith

private theorem coeff_mem_of_submodule_lem_6 {K R : Type} [Field K] [CommRing R] [Algebra K R] {s m W : ℕ}
    (e : Fin s → ℤ) (q : mvpolyPolyDef_128 R s m) (V : Submodule K R) (hq : ∀ b, q.coeff b ∈ V)
    (a : primeDef_282 s m →₀ ℕ) : (mvpolyPolyDef_1072 p R W e q).coeff a ∈ V := by
  classical
  have hX : ∀ v : primeDef_282 s m, (X v : MvPolynomial (primeDef_282 s m) R) ∈
      (MvPolynomial.map (σ := primeDef_282 s m) (algebraMap K R)).range :=
    fun v => RingHom.mem_range.2 ⟨X v, map_X _ _⟩
  have hG : ∀ v : wittSubspaceDef_386 s m,
      coeffAbsWittDef_2 p R v ∈ (MvPolynomial.map (σ := primeDef_282 s m) (algebraMap K R)).range := by
    rintro ⟨_ | i, j⟩
    · exact hX _
    · exact mul_mem (pow_mem (hX _) _) (hX _)
  rw [mvpolyPolyDef_1072, coeff_sum]
  refine Submodule.sum_mem _ fun b _ => ?_
  rw [mul_assoc]
  exact witt_subspace_prop_of_mvpoly_poly_lem_350 V (coeff_mem_of_submodule_lem_2 p e q V hq b)
    (mul_mem (pow_mem (hX _) _) (prod_mem fun v _ => pow_mem (hG v) _)) a

private theorem coeff_eq_lem_94 {R A : Type} [CommRing R] [CommRing A] {s m : ℕ}
    (e : Fin s → ℤ) (q : mvpolyPolyDef_128 R s m) (f : R →+* A) (y : wittSubspaceDef_386 s m → A) :
    eval₂ f y (aeval (mvpolyPolyDef_614 p R e) q) = eval₂ f (fun v =>
      (wittDef_116 p y (e v.1 % (p : ℤ) ^ m).toNat v.1).coeff ((v.2 : ℕ) + 1)) q := by
  have hk : (eval₂Hom f y).comp (algebraMap R (MvPolynomial (wittSubspaceDef_386 s m) R)) = f :=
    RingHom.ext fun r => by simp
  change eval₂Hom f y (aeval (mvpolyPolyDef_614 p R e) q) = _
  rw [aeval_def, eval₂_comp_left, hk]
  congr 1
  funext v
  simp only [Function.comp_apply, mvpolyPolyDef_614]
  rw [← WittVector.map_coeff, witt_eq_lem_120]
  simp

private theorem witt_subspace_eq_lem_3554 {A : Type} [CommRing A] {x₀ x' u₀ h_step_hyp_3822 a t : A} {k₁ k₂ : ℕ}
    (hx : x₀ * x' = 1) (ha : u₀ * a = 1) (ht : t * h_step_hyp_3822 = u₀ ^ 1)
    (h0 : x₀ * u₀ ^ k₁ = u₀ ^ k₂ * h_step_hyp_3822) : x' * u₀ ^ k₂ * a ^ k₁ = t * a := by
  have haux : a ^ k₁ * u₀ ^ k₁ = 1 := by rw [← mul_pow, mul_comm, ha, one_pow]
  linear_combination (-(x' * u₀ ^ k₂ * a ^ k₁)) * ha - x' * u₀ ^ k₂ * a ^ k₁ * a * ht -
    t * a * x' * a ^ k₁ * h0 + t * a * a ^ k₁ * u₀ ^ k₁ * hx + t * a * haux

private theorem witt_teichmuller_eq_of_coeff_lem {A : Type} [CommRing A] {m : ℕ} (w : WittVector p A)
    (c : A) (y : Fin m → A) (hc : c * w.coeff 0 = 1)
    (hy : ∀ j : Fin m, y j = c ^ p ^ ((j : ℕ) + 1) * w.coeff ((j : ℕ) + 1)) :
    WittVector.truncate (m + 1) (IsWittAbsLtPred p 1 y) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p c * w) := by
  rw [WittJetPolynomials.witt_coeff_iff_lem_8]
  intro j hj
  rw [WittJetPolynomials.witt_teichmuller_coeff_eq_lem_30]
  rcases j with _ | j
  · rw [coeff_lt_lem_44, pow_zero, pow_one, hc]
  · rw [coeff_eq_lem_102 p _ _ (by omega : j < m), hy]

private theorem witt_subspace_prop_of_witt_coeff_lem_6 {A : Type} [CommRing A] [CharP A p]
    (h_eq_zero_hyp_4 : WittTeichmullerCoeffStruct2 p) {s m : ℕ} (e : Fin s → ℤ) (x u' : Fin s → WittVector p A)
    (u : WittVector p A) (x' t : Fin s → A) (a : A) (hx : ∀ i, (x i).coeff 0 * x' i = 1)
    (ha : u.coeff 0 * a = 1) (ht : ∀ i, t i * (u' i).coeff 0 = u.coeff 0 ^ 1)
    (hrel : ∀ i, ∀ j ≤ m, (x i * u ^ (-e i).toNat).coeff j = (u ^ (e i).toNat * u' i).coeff j)
    (i : Fin s) {n : ℕ} (hn : n ≤ m) :
    (wittDef_116 p (mvpolyPolyWittDef_6 p (m := m) u u' a fun i => t i * a)
      (e i % (p : ℤ) ^ m).toNat i).coeff n = x' i ^ p ^ n * (x i).coeff n := by
  have matrix_linear_mem_lem_1702 : WittVector.truncate (m + 1)
      (wittDef_116 p (mvpolyPolyWittDef_6 p (m := m) u u' a fun i => t i * a) (e i % (p : ℤ) ^ m).toNat i) =
      WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ (e i % (p : ℤ) ^ m).toNat *
        (WittVector.teichmuller p (t i * a) * u' i)) := by
    rw [wittDef_116, map_mul, map_pow,
      witt_teichmuller_eq_of_coeff_lem p u a (fun j => mvpolyPolyWittDef_6 p u u' a (fun i => t i * a) (none, j))
        (by rw [mul_comm, ha]) fun _ => rfl,
      witt_teichmuller_eq_of_coeff_lem p (u' i) (t i * a)
        (fun j => mvpolyPolyWittDef_6 p u u' a (fun i => t i * a) (some i, j))
        (by linear_combination a * ht i + ha) fun _ => rfl, ← map_pow, ← map_mul]
  have h0 : (x i).coeff 0 * u.coeff 0 ^ (-e i).toNat =
      u.coeff 0 ^ (e i).toNat * (u' i).coeff 0 := by
    have h := hrel i 0 (Nat.zero_le _)
    rwa [WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, coeff_eq_of_witt_prime_lem_8, coeff_eq_of_witt_prime_lem_8] at h
  rw [WittJetPolynomials.witt_coeff_iff_lem_8.1 matrix_linear_mem_lem_1702 n hn, ← witt_subspace_eq_lem_3554 (hx i) ha (ht i) h0,
    ← h_eq_zero_hyp_4 A m (e i) (x i) u (u' i) (x' i) a (hx i) ha (hrel i) n hn, WittJetPolynomials.witt_teichmuller_coeff_eq_lem_30]

omit [Fact p.Prime] in
private theorem witt_subspace_prop_of_witt_coeff_lem {R A : Type} [CommRing R] [CommRing A] (f : R →+* A) {s m : ℕ}
    (u : WittVector p A) (u' : Fin s → WittVector p A) (t : Fin s → A) (a : A)
    (ha : u.coeff 0 * a = 1) (v : wittSubspaceDef_386 s m) :
    logValue p (m := m) u u' t (Sum.inl (none, 0)) ^ wittDef_42 p v *
        mvpolyPolyWittDef_6 p u u' a (fun i => t i * a) v =
      eval₂ f (logValue p u u' t) (coeffAbsWittDef_2 p R v) := by
  have h (k : ℕ) : (u.coeff 0 * a) ^ k = 1 := by rw [ha, one_pow]
  obtain ⟨_ | i, j⟩ := v
  · simp only [coeffAbsWittDef_2, mvpolyPolyWittDef_6, wittDef_42, eval₂_X, logValue, Sum.elim_inl,
      Option.elim_none, Fin.val_zero, Fin.val_succ]
    linear_combination u.coeff ((j : ℕ) + 1) * h (p ^ ((j : ℕ) + 1))
  · simp only [coeffAbsWittDef_2, mvpolyPolyWittDef_6, wittDef_42, eval₂_mul, eval₂_pow, eval₂_X, logValue,
      Sum.elim_inl, Sum.elim_inr, Option.elim_none, Option.elim_some, Fin.val_zero, Fin.val_succ]
    linear_combination t i ^ p ^ ((j : ℕ) + 1) * (u' i).coeff ((j : ℕ) + 1) * h (p ^ ((j : ℕ) + 1))

end IsArtinGaloisExistsPred464

theorem prime_prop_lem_16 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    IsWittSubspaceEqPred26 p K := by
  intro p _ K _ _ h_eq_zero_hyp_4 h_le_hyp_12802 R _ _ s m W V q hV hW e
  refine ⟨mvpolyPolyDef_1072 p R W e q, coeff_mem_of_submodule_lem_6 p e q V hV, witt_subspace_prop_lem_454 p K e q hW, ?_⟩
  intro A _ _ f x u' u x' t hx hu ht hrel
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  obtain ⟨a, ha⟩ := hu.exists_right_inv
  have key := h_le_hyp_12802 R A (wittSubspaceDef_386 s m) (primeDef_282 s m) f.toRingHom (wittDef_42 p) W
    (aeval (mvpolyPolyDef_614 p R e) q) (mvpolyPolyWittDef_6 p u u' a fun i => t i * a) (coeffAbsWittDef_2 p R)
    (logValue p u u' t) (Sum.inl (none, 0))
    (fun b hb => (witt_subspace_le_lem_986 p b).trans (witt_subspace_prop_lem_784 p K e q hW b hb))
    (witt_subspace_prop_of_witt_coeff_lem p f.toRingHom u u' t a ha)
  refine Eq.trans ?_ key
  rw [coeff_eq_lem_94]
  congr 2
  funext v
  rw [witt_subspace_prop_of_witt_coeff_lem_6 p h_eq_zero_hyp_4 e x u' u x' t a hx ha ht hrel v.1 v.2.isLt, mul_comm]

end ExplicitBounds.WittSubspaceNs940
