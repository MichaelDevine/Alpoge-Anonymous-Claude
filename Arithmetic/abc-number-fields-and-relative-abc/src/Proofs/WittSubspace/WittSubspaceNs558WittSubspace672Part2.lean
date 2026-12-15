import Proofs.WittSubspace.WittSubspaceWeightsNs4WittSubspaceNs1086Part2
import Proofs.WittSubspace.IsValidWittAuxiliaryPolyWeightCoreArithmeticEq

section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4.WittSubspaceNs558
open MvPolynomial WittJetPolynomials Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.WittSubspaceWeightNs

variable (p : ℕ) [Fact p.Prime]

abbrev wittSubspaceDef_672 (s m : ℕ) := Option (Fin s) × Fin m

def wittSubspaceDef_740 {s m : ℕ} (v : wittSubspaceDef_672 s m) : ℕ := ((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1)

def wittDef_12 {s m : ℕ} (v : wittSubspaceDef_672 s m) : ℕ := p ^ ((v.2 : ℕ) + 1)

def wittDef_104 {A : Type} [CommRing A] {s m : ℕ} (y : wittSubspaceDef_672 s m → A) (n : ℕ) (i : Fin s) :
    WittVector p A :=
  suppCoeffDef p 1 (fun j => y (none, j)) ^ n * suppCoeffDef p 1 (fun j => y (some i, j))

def mvpolyPolyDef_1120 (R : Type) [CommRing R] {s m : ℕ} (e : Fin s → ℤ) (v : Fin s × Fin m) :
    MvPolynomial (wittSubspaceDef_672 s m) R :=
  (wittDef_104 p (X : wittSubspaceDef_672 s m → MvPolynomial (wittSubspaceDef_672 s m) R)
      (e v.1 % (p : ℤ) ^ m).toNat v.1).coeff
    ((v.2 : ℕ) + 1)

def coeffAbsWittDef (R : Type) [CommRing R] {s m : ℕ} : wittSubspaceDef_672 s m → MvPolynomial (primeDef_180 s m) R
  | (none, j) => X (Sum.inl (none, j.succ))
  | (some i, j) => X (Sum.inr i) ^ p ^ ((j : ℕ) + 1) * X (Sum.inl (some i, j.succ))

def mvpolyPolyWittDef {A : Type} [CommRing A] {s m : ℕ} (u : WittVector p A)
    (u' : Fin s → WittVector p A) (a : A)
    (c : Fin s → A) : wittSubspaceDef_672 s m → A
  | (none, j) => a ^ p ^ ((j : ℕ) + 1) * u.coeff ((j : ℕ) + 1)
  | (some i, j) => c i ^ p ^ ((j : ℕ) + 1) * (u' i).coeff ((j : ℕ) + 1)

def mvpolyPolyDef_1072 (R : Type) [CommRing R] {s m : ℕ} (W : ℕ) (e : Fin s → ℤ) (q : ArtinGaloisNs2104 R s m) :
    MvPolynomial (primeDef_180 s m) R :=
  ∑ b ∈ (aeval (mvpolyPolyDef_1120 p R e) q).support, C ((aeval (mvpolyPolyDef_1120 p R e) q).coeff b) *
    X (Sum.inl (none, 0)) ^ (W - Finsupp.weight (wittDef_12 p) b) * ∏ v ∈ b.support,
        coeffAbsWittDef p R v ^ b v

theorem coeff_lt_lem_44 {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) :
    (suppCoeffDef p x₀ y).coeff 0 = x₀ := by
  simp [suppCoeffDef]

theorem coeff_eq_lem_102 {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) {j : ℕ}
    (h : j < m) :
    (suppCoeffDef p x₀ y).coeff (j + 1) = y ⟨j, h⟩ := by
  simp [suppCoeffDef, h]

theorem coeff_eq_of_witt_prime_lem_8 {A : Type} [CommRing A] (x : WittVector p A) (n : ℕ) : (x ^ n).coeff 0 =
    x.coeff 0 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, WittVector.mul_coeff_zero, ih, pow_succ]

theorem witt_eq_lem_134 {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) {s m : ℕ}
    (y : wittSubspaceDef_672 s m → A)
    (n : ℕ) (i : Fin s) : WittVector.map g (wittDef_104 p y n i) =
        wittDef_104 p (fun v => g (y v)) n i := by
  simp [wittDef_104, witt_eq_lem_98]

theorem witt_subspace_prop_lem_854 {R : Type} [CommRing R] {s m : ℕ} (c : Option (Fin s)) :
    WittSubspaceNs982 (mvpolyPolyDef_1304 (R := R) (wittSubspaceDef_740 p (s := s) (m := m))) 0 m
      (suppCoeffDef p (A := MvPolynomial (wittSubspaceDef_672 s m) R) 1 fun j => X (c, j)) := by
  intro j _
  rcases j with _ | j
  · simpa [suppCoeffDef] using (mvpolyPolyDef_1304 (R := R) (wittSubspaceDef_740 p (s := s) (m := m))).one
  · simp only [suppCoeffDef, WittVector.coeff_mk]
    split_ifs with h
    · refine mvpoly_poly_mono_iff_lem_2 _ (le_of_eq ?_)
          (mvpoly_poly_supp_mem_lem_96 (R := R) (wittSubspaceDef_740 p (s := s) (m := m)) (c, ⟨j, h⟩))
      simp only [wittSubspaceDef_740]
      push_cast
      ring
    · exact zero_mem _

theorem witt_subspace_mem_of_mvpoly_poly_lem_106 {R : Type} [CommRing R] {s m : ℕ} [CharP (MvPolynomial (wittSubspaceDef_672 s m) R) p]
    (e : Fin s → ℤ) (v : Fin s × Fin m) : mvpolyPolyDef_1120 p R e v ∈ mvpolyPolyDef_600 (wittSubspaceDef_740 p) (wittMvpolyPolyDef_78 p v : ℤ) := by
  have hm := mvpoly_poly_mono_iff_lem_2 (R := R) (wittSubspaceDef_740 p (s := s) (m := m))
  have h : WittSubspaceNs982 (mvpolyPolyDef_1304 (R := R) (wittSubspaceDef_740 p (s := s) (m := m))) 0 m
      (wittDef_104 p (X : wittSubspaceDef_672 s m → MvPolynomial (wittSubspaceDef_672 s m) R)
          (e v.1 % (p : ℤ) ^ m).toNat v.1) := by
    unfold wittDef_104
    simpa only [add_zero] using
      WittSubspaceNs982.mul hm (WittSubspaceNs982.pow hm (witt_subspace_prop_lem_854 p none) _) (witt_subspace_prop_lem_854 p (some v.1))
  have core_arithmetic_eq_lem_15176 := v.2.isLt
  refine hm (le_of_eq ?_) (h ((v.2 : ℕ) + 1) (by omega))
  simp only [wittMvpolyPolyDef_78]
  push_cast
  ring

theorem witt_subspace_prop_lem_882 (K : Type) [Field K] [CharP K p] {R : Type} [CommRing R] [Algebra K R] {s m W : ℕ}
    (e : Fin s → ℤ) (q : ArtinGaloisNs2104 R s m) (hq : PolynomialRingsNs1934 (wittMvpolyPolyDef_78 p) W q) :
        PolynomialRingsNs1934 (wittSubspaceDef_740 p) W (aeval (mvpolyPolyDef_1120 p R e) q) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro b hb
    exact absurd (Subsingleton.elim _ _) (mem_support_iff.mp hb)
  · haveI : CharP (MvPolynomial (wittSubspaceDef_672 s m) R) p :=
      charP_of_injective_algebraMap (algebraMap K (MvPolynomial (wittSubspaceDef_672 s m) R)).injective p
    rw [← witt_subspace_iff_of_mvpoly_poly_lem] at hq ⊢
    exact witt_subspace_mem_of_mvpoly_poly_lem_12 _ _ _ (fun v => witt_subspace_mem_of_mvpoly_poly_lem_106 p e v) hq

theorem witt_subspace_le_lem_1298 {s m : ℕ} (b : wittSubspaceDef_672 s m →₀ ℕ) :
    Finsupp.weight (wittDef_12 p) b ≤ Finsupp.weight (wittSubspaceDef_740 p) b := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, wittDef_12, wittSubspaceDef_740]
  exact Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem witt_subspace_prop_of_mvpoly_poly_lem_350 {K R σ : Type} [Field K] [CommRing R] [Algebra K R]
    (V : Submodule K R) {r : R}
    (hr : r ∈ V) {P : MvPolynomial σ R} (hP :
        P ∈ (MvPolynomial.map (σ := σ) (algebraMap K R)).range)
    (a : σ →₀ ℕ) : (C r * P).coeff a ∈ V := by
  obtain ⟨P', rfl⟩ := RingHom.mem_range.1 hP
  rw [coeff_C_mul, coeff_map, mul_comm, ← Algebra.smul_def]
  exact V.smul_mem _ hr

theorem coeff_mem_of_submodule_lem_8 {K R : Type} [Field K] [CommRing R] [Algebra K R] {s m : ℕ} (e : Fin s → ℤ)
    (q : ArtinGaloisNs2104 R s m) (V : Submodule K R) (hq : ∀ b, q.coeff b ∈ V) (b : wittSubspaceDef_672 s m →₀ ℕ) :
    (aeval (mvpolyPolyDef_1120 p R e) q).coeff b ∈ V := by
  classical
  have hφ : ∀ v : Fin s × Fin m,
      mvpolyPolyDef_1120 p R e v ∈ (MvPolynomial.map (σ := wittSubspaceDef_672 s m) (algebraMap K R)).range := fun v =>
    RingHom.mem_range.2 ⟨mvpolyPolyDef_1120 p K e v, by
      unfold mvpolyPolyDef_1120
      rw [← WittVector.map_coeff, witt_eq_lem_134]
      simp [map_X]⟩
  rw [q.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun c _ => ?_
  rw [aeval_monomial, algebraMap_eq]
  have mvpoly_poly_tot_deg_le_lem_206 : (c.prod fun v k => mvpolyPolyDef_1120 p R e v ^ k) ∈
      (MvPolynomial.map (σ := wittSubspaceDef_672 s m) (algebraMap K R)).range :=
    (prod_mem fun v _ => pow_mem (hφ v) _ : (∏ v ∈ c.support, mvpolyPolyDef_1120 p R e v ^ c v) ∈ _)
  exact witt_subspace_prop_of_mvpoly_poly_lem_350 V (hq c) mvpoly_poly_tot_deg_le_lem_206 b

theorem witt_subspace_mem_lem_428 {R : Type} [CommRing R] {s m : ℕ} (v : wittSubspaceDef_672 s m) :
    coeffAbsWittDef p R v ∈ mvpolyPolyDef_600 (logDef_18 p) ((2 * wittDef_12 p v : ℕ) : ℤ) := by
  obtain ⟨_ | i, j⟩ := v
  · refine mvpoly_poly_mono_iff_lem_2 _ (Nat.cast_le.2 ?_)
        (mvpoly_poly_supp_mem_lem_96 (R := R) (logDef_18 p) (Sum.inl (none, j.succ)))
    simp only [logDef_18, wittDef_12, Sum.elim_inl, Fin.val_succ]
    exact Nat.le_mul_of_pos_left _ two_pos
  · have h := (mvpolyPolyDef_1304 (R := R) (logDef_18 p (s := s) (m := m))).mul
      (witt_subspace_mem_lem_530 (mvpolyPolyDef_1304 (R := R) (logDef_18 p (s := s) (m := m)))
        (mvpoly_poly_supp_mem_lem_96 (R := R) (logDef_18 p) (Sum.inr i)) (p ^ ((j : ℕ) + 1)))
      (mvpoly_poly_supp_mem_lem_96 (R := R) (logDef_18 p) (Sum.inl (some i, j.succ)))
    refine mvpoly_poly_mono_iff_lem_2 _ (le_of_eq ?_) h
    simp only [logDef_18, wittDef_12, Sum.elim_inl, Sum.elim_inr, Fin.val_succ]
    push_cast
    ring

theorem witt_subspace_prop_lem_454 (K : Type) [Field K] [CharP K p] {R : Type} [CommRing R] [Algebra K R]
    {s m W : ℕ}
    (e : Fin s → ℤ) (q : ArtinGaloisNs2104 R s m) (hq : PolynomialRingsNs1934 (wittMvpolyPolyDef_78 p) W q) :
        PolynomialRingsNs1934 (logDef_18 p) (2 * W) (mvpolyPolyDef_1072 p R W e q) := by
  classical
  have hq'' := witt_subspace_prop_lem_882 p K e q hq
  rw [← witt_subspace_iff_of_mvpoly_poly_lem]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  have hdb : Finsupp.weight (wittDef_12 p) b ≤ W := (witt_subspace_le_lem_1298 p b).trans (hq'' b hb)
  have hG := witt_subspace_mem_of_mvpoly_poly_lem_110 (fun v => 2 * wittDef_12 p v) (logDef_18 p) (coeffAbsWittDef p R)
      (witt_subspace_mem_lem_428 p) b
  rw [Finsupp.prod] at hG
  have h := (mvpolyPolyDef_1304 (logDef_18 p)).mul ((mvpolyPolyDef_1304 (logDef_18 p)).mul
    (mvpoly_poly_supp_mem_lem_88 (logDef_18 p) ((aeval (mvpolyPolyDef_1120 p R e) q).coeff b))
    (witt_subspace_mem_lem_530 (mvpolyPolyDef_1304 (logDef_18 p))
        (mvpoly_poly_supp_mem_lem_96 (R := R) (logDef_18 p) (Sum.inl (none, 0) : primeDef_180 s m))
      (W - Finsupp.weight (wittDef_12 p) b))) hG
  refine mvpoly_poly_mono_iff_lem_2 (logDef_18 p) ?_ h
  have h2 : Finsupp.weight (fun v => 2 * wittDef_12 p v) b = 2 * Finsupp.weight (wittDef_12 p) b := by
    simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  have h1 : logDef_18 p (Sum.inl (none, 0) : primeDef_180 s m) = 1 := by simp [logDef_18]
  have h_abs_le_hyp_52 : (Finsupp.weight (wittDef_12 p) b : ℤ) ≤ W := Nat.cast_le.2 hdb
  rw [h2, h1]
  push_cast [Nat.cast_sub hdb]
  linarith

theorem coeff_mem_of_submodule_lem_6 {K R : Type} [Field K] [CommRing R] [Algebra K R] {s m W : ℕ}
    (e : Fin s → ℤ)
    (q : ArtinGaloisNs2104 R s m) (V : Submodule K R) (hq : ∀ b, q.coeff b ∈ V) (a : primeDef_180 s m →₀ ℕ) :
    (mvpolyPolyDef_1072 p R W e q).coeff a ∈ V := by
  classical
  have hX : ∀ v : primeDef_180 s m,
      (X v : MvPolynomial (primeDef_180 s m) R) ∈
          (MvPolynomial.map (σ := primeDef_180 s m) (algebraMap K R)).range :=
    fun v => RingHom.mem_range.2 ⟨X v, map_X _ _⟩
  have hG : ∀ v : wittSubspaceDef_672 s m,
      coeffAbsWittDef p R v ∈ (MvPolynomial.map (σ := primeDef_180 s m) (algebraMap K R)).range := by
    rintro ⟨_ | i, j⟩
    · simp only [coeffAbsWittDef]
      exact hX _
    · simp only [coeffAbsWittDef]
      exact mul_mem (pow_mem (hX _) _) (hX _)
  rw [mvpolyPolyDef_1072, coeff_sum]
  refine Submodule.sum_mem _ fun b _ => ?_
  rw [mul_assoc]
  exact witt_subspace_prop_of_mvpoly_poly_lem_350 V (coeff_mem_of_submodule_lem_8 p e q V hq b)
    (mul_mem (pow_mem (hX _) _) (prod_mem fun v _ => pow_mem (hG v) _)) a

theorem coeff_eq_lem_804 {R A : Type} [CommRing R] [CommRing A] {s m : ℕ} (e : Fin s → ℤ) (q : ArtinGaloisNs2104 R s m)
    (f : R →+* A) (y : wittSubspaceDef_672 s m → A) :
    eval₂ f y (aeval (mvpolyPolyDef_1120 p R e) q) =
      eval₂ f (fun v => (wittDef_104 p y (e v.1 % (p : ℤ) ^ m).toNat v.1).coeff
          ((v.2 : ℕ) + 1)) q := by
  have hk : (eval₂Hom f y).comp (algebraMap R (MvPolynomial (wittSubspaceDef_672 s m) R)) = f :=
    RingHom.ext fun r => by simp
  show eval₂Hom f y (aeval (mvpolyPolyDef_1120 p R e) q) = _
  rw [aeval_def, eval₂_comp_left, hk]
  congr 1
  funext v
  simp only [Function.comp_apply, mvpolyPolyDef_1120]
  rw [← WittVector.map_coeff, witt_eq_lem_134]
  simp

theorem witt_subspace_eq_lem_2852 {A : Type} [CommRing A] {x₀ x' u₀ h_step_hyp_3822 a t : A} {k₁ k₂ : ℕ} (hx : x₀ * x' = 1)
    (ha : u₀ * a = 1) (ht : t * h_step_hyp_3822 = u₀ ^ 1) (h0 : x₀ * u₀ ^ k₁ = u₀ ^ k₂ * h_step_hyp_3822) :
    x' * u₀ ^ k₂ * a ^ k₁ = t * a := by
  have haux : a ^ k₁ * u₀ ^ k₁ = 1 := by rw [← mul_pow, mul_comm, ha, one_pow]
  linear_combination (-(x' * u₀ ^ k₂ * a ^ k₁)) * ha - x' * u₀ ^ k₂ * a ^ k₁ * a * ht -
    t * a * x' * a ^ k₁ * h0 + t * a * a ^ k₁ * u₀ ^ k₁ * hx + t * a * haux

theorem witt_subspace_prop_of_witt_coeff_lem_12 {A : Type} [CommRing A] [CharP A p] (h_eq_zero_hyp_4 : WittTeichmullerCoeffStruct p) {s m : ℕ}
    (e : Fin s → ℤ)
    (x u' : Fin s → WittVector p A) (u : WittVector p A) (x' t : Fin s → A) (a : A)
    (hx : ∀ i, (x i).coeff 0 * x' i = 1) (ha : u.coeff 0 * a = 1)
    (ht : ∀ i, t i * (u' i).coeff 0 = u.coeff 0 ^ 1)
    (hrel : ∀ i, ∀ j ≤ m, (x i * u ^ (-e i).toNat).coeff j = (u ^ (e i).toNat * u' i).coeff j)
    (i : Fin s) {n : ℕ} (hn : n ≤ m) :
    (wittDef_104 p (mvpolyPolyWittDef p (m := m) u u' a fun i => t i * a) (e i % (p : ℤ) ^ m).toNat i).coeff n =
      x' i ^ p ^ n * (x i).coeff n := by
  have hα : WittVector.truncate (m + 1) (suppCoeffDef p 1 fun j =>
      mvpolyPolyWittDef p (m := m) u u' a (fun i => t i * a) (none, j)) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p a * u) := by
    rw [WittJetPolynomials.witt_coeff_iff_lem_8]
    intro j hj
    rw [WittJetPolynomials.witt_teichmuller_coeff_eq_lem_30]
    rcases j with _ | j
    · rw [coeff_lt_lem_44, pow_zero, pow_one]
      linear_combination -ha
    · rw [coeff_eq_lem_102 p _ _ (by omega : j < m)]
      rfl
  have hβ : WittVector.truncate (m + 1)
      (suppCoeffDef p 1 fun j => mvpolyPolyWittDef p (m := m) u u' a (fun i => t i * a) (some i, j)) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p (t i * a) * u' i) := by
    rw [WittJetPolynomials.witt_coeff_iff_lem_8]
    intro j hj
    rw [WittJetPolynomials.witt_teichmuller_coeff_eq_lem_30]
    rcases j with _ | j
    · rw [coeff_lt_lem_44, pow_zero, pow_one]
      linear_combination -ha - a * ht i
    · rw [coeff_eq_lem_102 p _ _ (by omega : j < m)]
      rfl
  have matrix_linear_mem_lem_1702 : WittVector.truncate (m + 1)
      (wittDef_104 p (mvpolyPolyWittDef p (m := m) u u' a fun i => t i * a) (e i % (p : ℤ) ^ m).toNat i) =
      WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ (e i % (p : ℤ) ^ m).toNat *
        (WittVector.teichmuller p (t i * a) * u' i)) := by
    rw [wittDef_104, map_mul, map_pow, hα, hβ, ← map_pow, ← map_mul]
  have h0 : (x i).coeff 0 * u.coeff 0 ^ (-e i).toNat =
      u.coeff 0 ^ (e i).toNat * (u' i).coeff 0 := by
    have h := hrel i 0 (Nat.zero_le _)
    rwa [WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, coeff_eq_of_witt_prime_lem_8, coeff_eq_of_witt_prime_lem_8] at h
  have hc : x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat = t i * a :=
      witt_subspace_eq_lem_2852 (hx i) ha (ht i) h0
  rw [WittJetPolynomials.witt_coeff_iff_lem_8.1 matrix_linear_mem_lem_1702 n hn, ← hc,
      ← h_eq_zero_hyp_4 A m (e i) (x i) u (u' i) (x' i) a (hx i) ha (hrel i) n hn,
    WittJetPolynomials.witt_teichmuller_coeff_eq_lem_30]

theorem witt_subspace_prop_of_witt_coeff_lem_24 {R A : Type} [CommRing R] [CommRing A] (f : R →+* A) {s m : ℕ}
    (u : WittVector p A)
    (u' : Fin s → WittVector p A) (t : Fin s → A) (a : A) (ha : u.coeff 0 * a = 1)
    (v : wittSubspaceDef_672 s m) :
    wittDef_70 p (m := m) u u' t (Sum.inl (none, 0)) ^ wittDef_12 p v * mvpolyPolyWittDef p u u' a
        (fun i => t i * a) v =
      eval₂ f (wittDef_70 p u u' t) (coeffAbsWittDef p R v) := by
  obtain ⟨_ | i, j⟩ := v
  · have h : (u.coeff 0 * a) ^ p ^ ((j : ℕ) + 1) = 1 := by rw [ha, one_pow]
    simp only [coeffAbsWittDef, mvpolyPolyWittDef, wittDef_12, eval₂_X, wittDef_70, Sum.elim_inl, Option.elim_none,
        Fin.val_zero,
      Fin.val_succ]
    linear_combination u.coeff ((j : ℕ) + 1) * h
  · have h : (u.coeff 0 * a) ^ p ^ ((j : ℕ) + 1) = 1 := by rw [ha, one_pow]
    simp only [coeffAbsWittDef, mvpolyPolyWittDef, wittDef_12, eval₂_mul, eval₂_pow, eval₂_X, wittDef_70, Sum.elim_inl,
        Sum.elim_inr,
      Option.elim_none, Option.elim_some, Fin.val_zero, Fin.val_succ]
    linear_combination t i ^ p ^ ((j : ℕ) + 1) * (u' i).coeff ((j : ℕ) + 1) * h

end Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4.WittSubspaceNs558

open MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4.WittSubspaceNs558 in
theorem Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4.prime_prop_lem_16 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4.IsWittSubspaceEqPred26 p K := by
  intro p _ K _ _ h_eq_zero_hyp_4 h_le_hyp_12802 R _ _ s m W V q hV hW e
  unfold Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4.IsSubmodulePropPred8
  refine ⟨mvpolyPolyDef_1072 p R W e q, coeff_mem_of_submodule_lem_6 p e q V hV, witt_subspace_prop_lem_454 p K e q hW, ?_⟩
  intro A _ _ f x u' u x' t hx hu ht hrel
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  haveI : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  obtain ⟨a, ha⟩ := hu.exists_right_inv
  have hz : Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4.wittDef_70 p u u' t (Sum.inl (none, 0) : Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4.primeDef_180 s m) =
      u.coeff 0 := by
    simp [Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4.wittDef_70]
  have key := h_le_hyp_12802 R A (wittSubspaceDef_672 s m) (Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4.primeDef_180 s m) f.toRingHom (wittDef_12 p) W
    (aeval (mvpolyPolyDef_1120 p R e) q) (mvpolyPolyWittDef p u u' a fun i => t i * a) (coeffAbsWittDef p R)
        (Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4.wittDef_70 p u u' t)
    (Sum.inl (none, 0)) (fun b hb => (witt_subspace_le_lem_1298 p b).trans (witt_subspace_prop_lem_882 p K e q hW b hb))
    (witt_subspace_prop_of_witt_coeff_lem_24 p f.toRingHom u u' t a ha)
  rw [hz] at key
  rw [mvpolyPolyDef_1072]
  refine Eq.trans ?_ key
  rw [coeff_eq_lem_804]
  congr 2
  funext v
  rw [witt_subspace_prop_of_witt_coeff_lem_12 p h_eq_zero_hyp_4 e x u' u x' t a hx ha ht hrel v.1 (Nat.succ_le_of_lt v.2.isLt),
      mul_comm]
