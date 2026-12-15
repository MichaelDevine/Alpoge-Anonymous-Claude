import Proofs.WittSubspace.WittSubspaceNs138Poly94

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
open MvPolynomial WittJetPolynomials PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open Fintype (card)

private theorem witt_subspace_prop_of_mvpoly_poly_lem_248 {σ R : Type} [CommSemiring R] {w : σ → ℕ} {a b : ℕ} {P : MvPolynomial σ R}
    (h : PolynomialRingsNs1934 w a P) (hab : a ≤ b) : PolynomialRingsNs1934 w b P := fun d hd => (h d hd).trans hab

private theorem witt_subspace_prop_of_mvpoly_poly_lem_246 {σ R : Type} [CommSemiring R] {w : σ → ℕ} {a b : ℕ} {P Q : MvPolynomial σ R}
    (hP : PolynomialRingsNs1934 w a P) (hQ : PolynomialRingsNs1934 w b Q) : PolynomialRingsNs1934 w (a + b) (P * Q) := by
  classical
  intro d hd
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (support_mul P Q hd)
  rw [map_add]
  exact Nat.add_le_add (hP x hx) (hQ y hy)

private theorem mvpoly_poly_prop_lem_64 {σ R : Type} [CommSemiring R] (w : σ → ℕ) (v : σ) :
    PolynomialRingsNs1934 w (w v) (X v : MvPolynomial σ R) := by
  intro d hd
  have hd' : d ∈ (monomial (Finsupp.single v 1) (1 : R)).support := hd
  rw [Finset.mem_singleton.mp (support_monomial_subset hd')]
  simp [Finsupp.weight_apply]

private theorem mvpoly_poly_prop_lem_332 {σ R : Type} [CommSemiring R] (w : σ → ℕ) (r : R) :
    PolynomialRingsNs1934 w 0 (C r : MvPolynomial σ R) := by
  intro d hd
  rw [C_apply] at hd
  rw [Finset.mem_singleton.mp (support_monomial_subset hd)]
  simp

private theorem witt_subspace_prop_of_mvpoly_poly_lem_16 {σ R : Type} [CommSemiring R] {w : σ → ℕ} {a : ℕ} {P : MvPolynomial σ R}
    (h : PolynomialRingsNs1934 w a P) (k : ℕ) : PolynomialRingsNs1934 w (k * a) (P ^ k) := by
  induction k with
  | zero => simpa using mvpoly_poly_prop_lem_332 (R := R) w 1
  | succ k ih => exact witt_subspace_prop_of_mvpoly_poly_lem_248 (by rw [pow_succ]; exact witt_subspace_prop_of_mvpoly_poly_lem_246 ih h) (by rw [Nat.succ_mul])

private theorem sum_prod_mem_of_mvpoly_poly_lem_36 {σ R α : Type} [CommSemiring R] {w : σ → ℕ} {s : Finset α} {f : α → ℕ}
    {g : α → MvPolynomial σ R} (h : ∀ i ∈ s, PolynomialRingsNs1934 w (f i) (g i)) :
    PolynomialRingsNs1934 w (∑ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvpoly_poly_prop_lem_332 (R := R) w 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact witt_subspace_prop_of_mvpoly_poly_lem_246 (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private abbrev wittSubspaceDef_350 (ι : Type) (m : ℕ) : Option ι ⊕ ι → ℕ := fun _ => m + 1

private def absDef_204 {ι : Type} (m : ℕ) (o : Option ι) : ConvexMeasureNs106 (wittSubspaceDef_350 ι m) :=
  ⟨(Sum.inl o, 0), Nat.succ_pos m⟩

private def absDef_194 {ι : Type} {n m : ℕ} (e : ι ≃ Fin n) : WittSubspaceNs940.primeDef_282 n m → ConvexMeasureNs106
    (wittSubspaceDef_350 ι m)
  | Sum.inl v => ⟨(Sum.inl (v.1.map e.symm), (v.2 : ℕ)), v.2.isLt⟩
  | Sum.inr i => ⟨(Sum.inr (e.symm i), 0), Nat.succ_pos m⟩

private def wittSubspaceDef_860 (p : ℕ) {κ : Type} {dep : κ → ℕ} (v : ConvexMeasureNs106 dep) : ℕ := p ^ v.1.2

private theorem witt_subspace_eq_lem_150 (p : ℕ) {ι : Type} {n m : ℕ} (e : ι ≃ Fin n) (v :
    WittSubspaceNs940.primeDef_282 n m) :
    wittSubspaceDef_860 p (absDef_194 e v) = WittSubspaceNs940.logDef_18 p v := by
  rcases v with v | i
  · rfl
  · simp [wittSubspaceDef_860, absDef_194, WittSubspaceNs940.logDef_18]

private theorem witt_subspace_eq_of_prime_lem_44 {p : ℕ} [Fact p.Prime] {ι : Type} {m : ℕ} (a : CombinatoricsGraphNs4 (wittSubspaceDef_350 ι m)) :
    deg_ne_lem p (1 : Option ι ⊕ ι → ℝ) a = (Finsupp.weight (wittSubspaceDef_860 p) a : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [deg_ne_lem, val_iff_lem_160, wittSubspaceDef_860, wittSubspaceDef_350, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul,
    smul_eq_mul, Pi.one_apply, one_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

private theorem ideal_eq_lem_354 {p : ℕ} {K : Type} [Field K] {κ A : Type} [CommRing A] [Algebra K A]
    {dep : κ → ℕ} (z : ArtinGaloisNs1088 p κ A) (v : ConvexMeasureNs106 dep) : ev K dep z (X v) = (z v.1.1).coeff v.1.2 := by
  rw [PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.ev, aeval_X]

private theorem matrix_linear_eq_lem_2896 {p : ℕ} {K : Type} [Field K] {κ A : Type} [CommRing A] [Algebra K A]
    {dep : κ → ℕ} (z : ArtinGaloisNs1088 p κ A) (r : K) : ev K dep z (C r) = algebraMap K A r := by
  rw [PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.ev, aeval_C]

private theorem mvpoly_poly_eq_of_prime_lem_14 {p : ℕ} {K : Type} [Field K] {κ A τ : Type} [CommRing A]
    [Algebra K A] {dep : κ → ℕ} (z : ArtinGaloisNs1088 p κ A) (g : τ → ConvexMeasureNs106 dep) (r : MvPolynomial τ K) :
    ev K dep z (rename g r) = aeval (fun i => (z (g i).1.1).coeff (g i).1.2) r := by
  rw [PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.ev, aeval_rename]
  rfl

private theorem witt_teichmuller_eq_of_prime_lem_6 {p : ℕ} [Fact p.Prime] {A ι : Type} [CommRing A] {n m : ℕ}
    (e : ι ≃ Fin n) (u : WittVector p A) (u' : ι → WittVector p A) (t : ι → A) (v :
        WittSubspaceNs940.primeDef_282 n m) :
    ((Sum.elim (fun o : Option ι => o.elim u u') fun l => WittVector.teichmuller p (t l))
      (absDef_194 e v).1.1).coeff (absDef_194 e v).1.2 =
      WittSubspaceNs940.logValue p u (fun i => u' (e.symm i)) (fun i => t (e.symm i)) v := by
  rcases v with ⟨o, j⟩ | i
  · cases o <;> rfl
  · simp [absDef_194, WittSubspaceNs940.logValue, WittVector.teichmuller_coeff_zero]

private theorem coeff_eq_of_witt_prime_lem_8 {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] (x : WittVector p A)
    (k : ℕ) :
    (x ^ k).coeff 0 = x.coeff 0 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, WittVector.mul_coeff_zero, ih, pow_succ]

private def IsWittSubspaceLePred206 (P : ℕ) (c : ℤ) (k : ℕ) : ℕ := c.toNat * (P + k) + (-c).toNat * (P - k)

private theorem witt_subspace_le_lem_858 {P k : ℕ} (c : ℤ) (hk : k ≤ P) : IsWittSubspaceLePred206 P c k ≤ 2 * P * c.natAbs := by
  rw [IsWittSubspaceLePred206, ← Int.toNat_add_toNat_neg_eq_natAbs]
  calc c.toNat * (P + k) + (-c).toNat * (P - k) ≤ c.toNat * (2 * P) + (-c).toNat * (2 * P) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))
    _ = 2 * P * (c.toNat + (-c).toNat) := by ring

private theorem witt_subspace_eq_lem_1630 {A : Type} [CommRing A] (a x b : A) (c : ℤ) {P k : ℕ} (hk : k ≤ P)
    (h : x * a ^ (-c).toNat = a ^ c.toNat * b) :
    a ^ (P * c.natAbs) * x ^ k = a ^ IsWittSubspaceLePred206 P c k * b ^ k := by
  rw [← Int.toNat_add_toNat_neg_eq_natAbs, IsWittSubspaceLePred206]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left]
  rcases le_total 0 c with hc | hc
  · have h0 : (-c).toNat = 0 := by omega
    rw [h0, pow_zero, mul_one] at h
    rw [h0, h]
    ring
  · have h0 : c.toNat = 0 := by omega
    rw [h0, pow_zero, one_mul] at h
    rw [h0, ← h]
    ring

private def primeCoeffDef (K : Type) [Field K] {ι : Type} {n : ℕ} (m P : ℕ) (e : ι ≃ Fin n)
    (c : Fin n → ℤ) (r : MvPolynomial (Fin n) K) : CoreArithmeticNs16 K (wittSubspaceDef_350 ι m) :=
  ∑ a ∈ r.support, C (r.coeff a) * ∏ i, X (absDef_204 m none) ^ IsWittSubspaceLePred206 P (c i) (a i) *
    X (absDef_204 m (some (e.symm i))) ^ a i

private theorem coeff_eq_of_prime_lem_10 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι A : Type}
    [CommRing A] [Algebra K A] {n : ℕ} (m : ℕ) (e : ι ≃ Fin n) (c : Fin n → ℤ)
    (r : MvPolynomial (Fin n) K)
    (hr : r ∈ IsWittMvpolyPolyLePred30 p K n m) (u : WittVector p A) (u' : ι → WittVector p A) (t : ι → A)
    (x : Fin n → A)
    (h : ∀ i, x i * u.coeff 0 ^ (-c i).toNat = u.coeff 0 ^ (c i).toNat * (u' (e.symm i)).coeff 0) :
    ev K (wittSubspaceDef_350 ι m)
        (Sum.elim (fun o : Option ι => o.elim u u') fun l => WittVector.teichmuller p (t l))
      (primeCoeffDef K m (p ^ m) e c r) = u.coeff 0 ^ (p ^ m * ∑ i, (c i).natAbs) * aeval x r := by
  have hsupp : ∀ a ∈ r.support, ∀ i, a i ≤ p ^ m := fun a ha => hr (Finset.mem_coe.mpr ha)
  conv_rhs => rw [r.as_sum]
  rw [map_sum, Finset.mul_sum, primeCoeffDef, map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  simp only [map_mul, map_prod, map_pow, ideal_eq_lem_354, matrix_linear_eq_lem_2896, aeval_monomial]
  simp only [absDef_204, Sum.elim_inl, Option.elim_none, Option.elim_some]
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _), Finset.mul_sum,
    ← Finset.prod_pow_eq_pow_sum, mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun i _ => (witt_subspace_eq_lem_1630 _ _ _ _ (hsupp a ha i) (h i)).symm

private theorem sum_prop_of_mvpoly_poly_lem_10 {p : ℕ} {K : Type} [Field K] {ι : Type} {n : ℕ} (m : ℕ)
    (e : ι ≃ Fin n) (c : Fin n → ℤ) (r : MvPolynomial (Fin n) K)
    (hr : r ∈ IsWittMvpolyPolyLePred30 p K n m) :
    PolynomialRingsNs1934 (wittSubspaceDef_860 p) (2 * (p ^ m * ∑ i, (c i).natAbs) + n * p ^ m)
      (primeCoeffDef K m (p ^ m) e c r) := by
  have hsupp : ∀ a ∈ r.support, ∀ i, a i ≤ p ^ m := fun a ha => hr (Finset.mem_coe.mpr ha)
  have hsum : ∑ i : Fin n, (2 * p ^ m * (c i).natAbs + p ^ m) =
      2 * (p ^ m * ∑ i, (c i).natAbs) + n * p ^ m := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    ring
  refine PolynomialRingsNs1934.core_arithmetic_prop_lem_8 fun a ha => ?_
  refine witt_subspace_prop_of_mvpoly_poly_lem_248 (witt_subspace_prop_of_mvpoly_poly_lem_246 (mvpoly_poly_prop_lem_332 _ _) (sum_prod_mem_of_mvpoly_poly_lem_36 (f := fun i => 2 * p ^ m * (c i).natAbs + p ^ m)
    fun i _ => ?_)) (by rw [zero_add, hsum])
  refine witt_subspace_prop_of_mvpoly_poly_lem_248 (witt_subspace_prop_of_mvpoly_poly_lem_246 (witt_subspace_prop_of_mvpoly_poly_lem_16 (mvpoly_poly_prop_lem_64 _ _) _) (witt_subspace_prop_of_mvpoly_poly_lem_16 (mvpoly_poly_prop_lem_64 _ _) _)) ?_
  simp only [wittSubspaceDef_860, absDef_204, pow_zero, mul_one]
  exact Nat.add_le_add (witt_subspace_le_lem_858 _ (hsupp a ha i)) (hsupp a ha i)

private def mvpolyPolyDef_1110 (K : Type) [Field K] {ι : Type} {n : ℕ} (m P N₀ : ℕ) (e : ι ≃ Fin n)
    (c : Fin n → ℤ) (IsAbsExistsPred146 : MvPolynomial (WittSubspaceNs940.primeDef_282 n m) (MvPolynomial (Fin n) K)) :
    CoreArithmeticNs16 K (wittSubspaceDef_350 ι m) :=
  X (absDef_204 m none) ^ N₀ * ∑ b ∈ IsAbsExistsPred146.support, primeCoeffDef K m P e c (IsAbsExistsPred146.coeff b) *
    ∏ v ∈ b.support, X (absDef_194 e v) ^ b v

private theorem witt_subspace_prop_of_witt_mvpoly_lem_10 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι A : Type}
    [CommRing A] [Algebra K A] {n m : ℕ} (N₀ : ℕ) (e : ι ≃ Fin n) (c : Fin n → ℤ)
    (IsAbsExistsPred146 : MvPolynomial (WittSubspaceNs940.primeDef_282 n m) (MvPolynomial (Fin n) K))
    (h_poly_hyp_88 : ∀ b, IsAbsExistsPred146.coeff b ∈ IsWittMvpolyPolyLePred30 p K n m)
    (u : WittVector p A) (u' : ι → WittVector p A) (t : ι → A) (x : Fin n → A)
    (h : ∀ i, x i * u.coeff 0 ^ (-c i).toNat = u.coeff 0 ^ (c i).toNat * (u' (e.symm i)).coeff 0) :
    ev K (wittSubspaceDef_350 ι m)
        (Sum.elim (fun o : Option ι => o.elim u u') fun l => WittVector.teichmuller p (t l))
      (mvpolyPolyDef_1110 K m (p ^ m) N₀ e c IsAbsExistsPred146) = u.coeff 0 ^ (N₀ + p ^ m * ∑ i, (c i).natAbs) *
        eval₂ (aeval x).toRingHom
          (WittSubspaceNs940.logValue p u (fun i => u' (e.symm i)) fun i => t (e.symm i)) IsAbsExistsPred146 := by
  rw [mvpolyPolyDef_1110, map_mul, map_pow, ideal_eq_lem_354, map_sum, eval₂_eq, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul, coeff_eq_of_prime_lem_10 m e c _ (h_poly_hyp_88 b) u u' t x h, map_prod]
  simp only [map_pow, ideal_eq_lem_354, witt_teichmuller_eq_of_prime_lem_6, absDef_204, Sum.elim_inl, Option.elim_none,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  ring

private theorem sum_prop_of_mvpoly_poly_lem_12 {p : ℕ} {K : Type} [Field K] {ι : Type} {n m : ℕ} (N₀ κ : ℕ)
    (e : ι ≃ Fin n) (c : Fin n → ℤ) (IsAbsExistsPred146 : MvPolynomial (WittSubspaceNs940.primeDef_282 n m) (MvPolynomial
        (Fin n) K))
    (h_poly_hyp_88 : ∀ b, IsAbsExistsPred146.coeff b ∈ IsWittMvpolyPolyLePred30 p K n m) (hW : PolynomialRingsNs1934 (WittSubspaceNs940.logDef_18 p) κ IsAbsExistsPred146) :
    PolynomialRingsNs1934 (wittSubspaceDef_860 p) (N₀ + (2 * (p ^ m * ∑ i, (c i).natAbs) + n * p ^ m + κ))
      (mvpolyPolyDef_1110 K m (p ^ m) N₀ e c IsAbsExistsPred146) := by
  refine witt_subspace_prop_of_mvpoly_poly_lem_246 (witt_subspace_prop_of_mvpoly_poly_lem_248 (witt_subspace_prop_of_mvpoly_poly_lem_16 (mvpoly_poly_prop_lem_64 _ _) N₀) (by simp [wittSubspaceDef_860, absDef_204])) ?_
  refine PolynomialRingsNs1934.core_arithmetic_prop_lem_8 fun b hb => witt_subspace_prop_of_mvpoly_poly_lem_246 (sum_prop_of_mvpoly_poly_lem_10 m e c _ (h_poly_hyp_88 b)) ?_
  refine witt_subspace_prop_of_mvpoly_poly_lem_248 (sum_prod_mem_of_mvpoly_poly_lem_36 fun v _ => witt_subspace_prop_of_mvpoly_poly_lem_16 (mvpoly_poly_prop_lem_64 _ _) (b v)) ?_
  refine le_of_eq_of_le ?_ (hW b hb)
  simp only [witt_subspace_eq_lem_150, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]

private theorem supp_prod_mem_lem_10 {p : ℕ} {A : Type} [CommRing A] {n m : ℕ} (y : Fin n → A)
    (b : Fin n × Fin m →₀ ℕ) :
    ∏ v ∈ b.support, (y v.1 ^ p ^ (v.2 + 1 : ℕ)) ^ b v = ∏ i, y i ^ Finsupp.weight
        (WittSubspaceNs940.IsWittPrimeMonoLePred p i) b := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_eq_single v.1
      (fun i _ hi => by simp [WittSubspaceNs940.IsWittPrimeMonoLePred, Ne.symm hi]) (by simp)]
  simp only [WittSubspaceNs940.IsWittPrimeMonoLePred, ↓reduceIte]
  rw [← pow_mul, mul_comm]

private theorem coeff_prod_eq_of_mvpoly_poly_lem_2 {p : ℕ} {K : Type} [Field K] {ι A : Type} [Fintype ι]
    [CommRing A] [Algebra K A] {n : ℕ} (e : ι ≃ Fin n) (m D : ℕ)
    (q : WittSubspaceNs940.mvpolyPolyDef_128 (MvPolynomial (Fin n) K) n m)
    (hD : ∀ b ∈ q.support, ∀ i, Finsupp.weight (WittSubspaceNs940.IsWittPrimeMonoLePred p i) b ≤ D * p ^ m) (x : ArtinGaloisNs1088 p
        ι A)
    (x' : Fin n → A) (hx : ∀ i, (x (e.symm i)).coeff 0 * x' i = 1) :
    ev K (fun _ : ι => m + 1) x (mvpolyPolyDef_234 p K e m D q) = (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
      eval₂ (aeval fun i => (x (e.symm i)).coeff 0).toRingHom
        (fun v => (x (e.symm v.1)).coeff (v.2 + 1) * x' v.1 ^ p ^ (v.2 + 1 : ℕ)) q := by
  rw [mvpolyPolyDef_234, map_sum, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have key : (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
      ∏ v ∈ b.support, (x' v.1 ^ p ^ (v.2 + 1 : ℕ)) ^ b v =
      ∏ i, (x (e.symm i)).coeff 0 ^ (D * p ^ m - Finsupp.weight (WittSubspaceNs940.IsWittPrimeMonoLePred p i) b) := by
    rw [supp_prod_mem_lem_10, ← e.symm.prod_comp (fun l => (x l).coeff 0), ← Finset.prod_pow,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hD b hb i)
    rw [hd, Nat.add_sub_cancel_left, pow_add, mul_right_comm, ← mul_pow, hx, one_pow, one_mul]
  simp only [map_mul, map_prod, map_pow, ideal_eq_lem_354, mvpoly_poly_eq_of_prime_lem_14]
  simp only [polyDef_94, mvpolyPolyDef_342, mul_pow, Finset.prod_mul_distrib, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe]
  rw [← key]
  ring

private theorem witt_subspace_prop_of_mvpoly_poly_lem_54 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}
    [Fintype ι] (e : ι ≃ Fin (card ι)) (m D k : ℕ)
    (q : WittSubspaceNs940.mvpolyPolyDef_128 (MvPolynomial (Fin (card ι)) K) (card ι) m)
    (hD : ∀ b ∈ q.support, ∀ i, Finsupp.weight (WittSubspaceNs940.IsWittPrimeMonoLePred p i) b ≤ D * p ^ m) (c : ι →
        ℤ) (ε N κ N' N₀ : ℕ)
    (hC : WittSubspaceNs940.IsSubmodulePropPred8 p K (IsWittMvpolyPolyLePred30 p K (card ι) m) κ q (fun i => c (e.symm i)) ε N')
    (hN : N * p ^ m = N₀ + p ^ m * ∑ l, (c l).natAbs + N')
    (hk : κ + N₀ + 2 * (p ^ m * ∑ l, (c l).natAbs) + card ι * p ^ m ≤ k * p ^ m) :
    IsWittCoeffProdExistsPred p m K (mvpolyPolyDef_234 p K e m D q) D k c ε N := by
  obtain ⟨IsAbsExistsPred146, h_step_hyp_36148, h_step_hyp_12618, h_poly_hyp_88⟩ := hC
  have hsum : ∑ i, (c (e.symm i)).natAbs = ∑ l, (c l).natAbs :=
    e.symm.sum_comp fun l => (c l).natAbs
  refine ⟨mvpolyPolyDef_1110 K m (p ^ m) N₀ e (fun i => c (e.symm i)) IsAbsExistsPred146, ?_, ?_⟩
  · have hW := sum_prop_of_mvpoly_poly_lem_12 N₀ κ e (fun i => c (e.symm i)) IsAbsExistsPred146 h_step_hyp_36148 h_step_hyp_12618
    rw [hsum] at hW
    intro a ha
    have hp : (0 : ℝ) < (p : ℝ) ^ m := by
      have := (Fact.out : p.Prime).pos
      positivity
    change deg_ne_lem p 1 a ≤ _
    rw [witt_subspace_eq_of_prime_lem_44, div_le_iff₀ hp]
    exact_mod_cast (hW a (Finset.mem_coe.mp ha)).trans (by omega)
  · intro A _ _ x u' u t hx hu ht hxu
    have hx' : ∀ i, (x (e.symm i)).coeff 0 * ↑(hx (e.symm i)).unit⁻¹ = 1 :=
      fun i => (hx (e.symm i)).mul_val_inv
    have h_step_hyp_24042 : ∀ l, (x l).coeff 0 * u.coeff 0 ^ (-c l).toNat =
        u.coeff 0 ^ (c l).toNat * (u' l).coeff 0 := by
      intro l
      have h0 := hxu l 0 (Nat.succ_pos m)
      rwa [WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, coeff_eq_of_witt_prime_lem_8,
        coeff_eq_of_witt_prime_lem_8] at h0
    have sumDef_264 := h_poly_hyp_88 A (aeval fun i => (x (e.symm i)).coeff 0) (fun i => x (e.symm i))
      (fun i => u' (e.symm i)) u (fun i => ↑(hx (e.symm i)).unit⁻¹) (fun i => t (e.symm i)) hx' hu
      (fun i => ht (e.symm i)) (fun i j hj => hxu (e.symm i) j (Nat.lt_succ_of_le hj))
    rw [coeff_prod_eq_of_mvpoly_poly_lem_2 e m D q hD x _ hx',
      witt_subspace_prop_of_witt_mvpoly_lem_10 N₀ e (fun i => c (e.symm i)) IsAbsExistsPred146 h_step_hyp_36148 u u' t _ (fun i => h_step_hyp_24042 (e.symm i)),
      ← sumDef_264, hsum, hN]
    ring

theorem witt_subspace_eq_lem_3120 : IsMvpolyPolyPrimeLePred40 := by
  intro p _ K _ _ hC ι _ _ e l _g m D W q _ h_le_hyp_15032 h_step_hyp_54628 hV h_le_hyp_12776 hqW h_step_hyp_260 e' ε N hK
  obtain ⟨IsConvexMeasureExistsPred82, hF, h_mem_hyp_258⟩ := hC
  have hsum : ∑ i, (e' (e.symm i)).natAbs = ∑ l, (e' l).natAbs :=
    e.symm.sum_comp fun l => (e' l).natAbs
  have h_le_hyp_10786 : card ι * p ^ m ≤ W * p ^ m := Nat.mul_le_mul_right _ h_step_hyp_54628
  rcases hK with ⟨rfl, rfl, rfl⟩ | ⟨⟨l₀, hl₀⟩, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine witt_subspace_prop_of_mvpoly_poly_lem_54 e m D _ q h_le_hyp_12776 0 0 0 (2 * (W * p ^ m)) 0 0
      (IsConvexMeasureExistsPred82 _ _ _ _ _ q hV hqW) (by simp) ?_
    simp only [Pi.zero_apply, Int.natAbs_zero, Finset.sum_const_zero, mul_zero, add_zero]
    have e1 : (5 * W + D) * p ^ m = 5 * (W * p ^ m) + D * p ^ m := by ring
    omega
  · have hcF : ¬ (p : ℤ) ∣ e' (e.symm (e l₀)) := by simpa using hl₀
    have h_eq_hyp_8116 := hF _ _ _ _ _ q hV hqW (fun i => e' (e.symm i)) (e l₀) _ hcF (h_step_hyp_260 _ _)
    rw [hsum] at h_eq_hyp_8116
    generalize hM : min ((l + 10 * card ι + 10 + ∑ l, (e' l).natAbs) * p ^ m) (W * p ^ m) = M at h_eq_hyp_8116
    have h1 : M ≤ (D + ∑ l, (e' l).natAbs) * p ^ m := by
      rw [← hM]
      exact (min_le_left _ _).trans (Nat.mul_le_mul_right _ (by omega))
    obtain ⟨N₀, hN₀⟩ := Nat.exists_eq_add_of_le (show M + p ^ m * ∑ l, (e' l).natAbs ≤
        (D + 2 * ∑ l, (e' l).natAbs) * p ^ m by
      generalize ∑ l, (e' l).natAbs = S at h1 ⊢
      have e2 : (D + 2 * S) * p ^ m = (D + S) * p ^ m + p ^ m * S := by ring
      omega)
    refine witt_subspace_prop_of_mvpoly_poly_lem_54 e m D _ q h_le_hyp_12776 e' 0            _ _ _ N₀ h_eq_hyp_8116 ?_ ?_
    · rw [hN₀]
      ring
    · generalize ∑ l, (e' l).natAbs = S at h1 hN₀ ⊢
      have e1 : (5 * W + D + 3 * S) * p ^ m =
          5 * (W * p ^ m) + (D + S) * p ^ m + 2 * (p ^ m * S) := by
        ring
      have e2 : (D + 2 * S) * p ^ m = (D + S) * p ^ m + p ^ m * S := by ring
      omega
  · refine witt_subspace_prop_of_mvpoly_poly_lem_54 e m D _ q h_le_hyp_12776 e' 1 _ _ _ 0 (h_mem_hyp_258 _ _ _ _ _ q hV hqW _) (by ring) ?_
    generalize ∑ l, (e' l).natAbs = S
    have e1 : (5 * W + D + 3 * S) * p ^ m = 5 * (W * p ^ m) + D * p ^ m + 3 * (p ^ m * S) := by ring
    omega

end ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
