import Proofs.WittVector.WittMvpolyMatrix63

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs896
open MvPolynomial aux_sym_6310 aux_sym_4249.AuxNs4096.aux_sym_9450
open Fintype (card)

private theorem of_mvpoly_lem_324 {σ R : Type} [CommSemiring R] {w : σ → ℕ} {a b : ℕ} {P : MvPolynomial σ R}
    (h : AuxNs5760 w a P) (hab : a ≤ b) : AuxNs5760 w b P := fun d hd => (h d hd).trans hab

private theorem of_mvpoly_lem_322 {σ R : Type} [CommSemiring R] {w : σ → ℕ} {a b : ℕ} {P Q : MvPolynomial σ R}
    (hP : AuxNs5760 w a P) (hQ : AuxNs5760 w b Q) : AuxNs5760 w (a + b) (P * Q) := by
  classical
  intro d hd
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (support_mul P Q hd)
  rw [map_add]
  exact Nat.add_le_add (hP x hx) (hQ y hy)

private theorem mvpoly_lem_47 {σ R : Type} [CommSemiring R] (w : σ → ℕ) (v : σ) :
    AuxNs5760 w (w v) (X v : MvPolynomial σ R) := by
  intro d hd
  have hd' : d ∈ (monomial (Finsupp.single v 1) (1 : R)).support := hd
  rw [Finset.mem_singleton.mp (support_monomial_subset hd')]
  simp [Finsupp.weight_apply]

private theorem mvpoly_lem_271 {σ R : Type} [CommSemiring R] (w : σ → ℕ) (r : R) :
    AuxNs5760 w 0 (C r : MvPolynomial σ R) := by
  intro d hd
  rw [C_apply] at hd
  rw [Finset.mem_singleton.mp (support_monomial_subset hd)]
  simp

private theorem of_mvpoly_lem_35 {σ R : Type} [CommSemiring R] {w : σ → ℕ} {a : ℕ} {P : MvPolynomial σ R}
    (h : AuxNs5760 w a P) (k : ℕ) : AuxNs5760 w (k * a) (P ^ k) := by
  induction k with
  | zero => simpa using mvpoly_lem_271 (R := R) w 1
  | succ k ih => exact of_mvpoly_lem_324 (by rw [pow_succ]; exact of_mvpoly_lem_322 ih h) (by rw [Nat.succ_mul])

private theorem sum_prod_mem_of_mvpoly_lem_15 {σ R α : Type} [CommSemiring R] {w : σ → ℕ} {s : Finset α} {f : α → ℕ}
    {g : α → MvPolynomial σ R} (h : ∀ i ∈ s, AuxNs5760 w (f i) (g i)) :
    AuxNs5760 w (∑ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvpoly_lem_271 (R := R) w 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact of_mvpoly_lem_322 (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private abbrev optionDef_44 (ι : Type) (m : ℕ) : Option ι ⊕ ι → ℕ := fun _ => m + 1

private def optionDef_51 {ι : Type} (m : ℕ) (o : Option ι) : aux_sym_384 (optionDef_44 ι m) :=
  ⟨(Sum.inl o, 0), Nat.succ_pos m⟩

private def auxDef_4410 {ι : Type} {n m : ℕ} (e : ι ≃ Fin n) : aux_sym_8528.optionDef_147 n m → aux_sym_384
    (optionDef_44 ι m)
  | Sum.inl v => ⟨(Sum.inl (v.1.map e.symm), (v.2 : ℕ)), v.2.isLt⟩
  | Sum.inr i => ⟨(Sum.inr (e.symm i), 0), Nat.succ_pos m⟩

private def auxDef_11608 (p : ℕ) {κ : Type} {dep : κ → ℕ} (v : aux_sym_384 dep) : ℕ := p ^ v.1.2

private theorem aux_eq_lem_886 (p : ℕ) {ι : Type} {n m : ℕ} (e : ι ≃ Fin n) (v :
    aux_sym_8528.optionDef_147 n m) :
    auxDef_11608 p (auxDef_4410 e v) = aux_sym_8528.aux_sym_1565 p v := by
  rcases v with v | i
  · rfl
  · simp [auxDef_11608, auxDef_4410, aux_sym_8528.aux_sym_1565]

private theorem finsupp_option_eq_of_prime_lem {p : ℕ} [Fact p.Prime] {ι : Type} {m : ℕ} (a : aux_sym_87 (optionDef_44 ι m)) :
    aux_sym_377 p (1 : Option ι ⊕ ι → ℝ) a = (Finsupp.weight (auxDef_11608 p) a : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [aux_sym_377, aux_sym_3308, auxDef_11608, optionDef_44, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul,
    smul_eq_mul, Pi.one_apply, one_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

private theorem aux_lem_23598 {p : ℕ} {K : Type} [Field K] {κ A : Type} [CommRing A] [Algebra K A]
    {dep : κ → ℕ} (z : aux_sym_3628 p κ A) (v : aux_sym_384 dep) : ev K dep z (X v) = (z v.1.1).coeff v.1.2 := by
  rw [aux_sym_4249.AuxNs4096.aux_sym_9450.ev, aeval_X]

private theorem aux_lem_6943 {p : ℕ} {K : Type} [Field K] {κ A : Type} [CommRing A] [Algebra K A]
    {dep : κ → ℕ} (z : aux_sym_3628 p κ A) (r : K) : ev K dep z (C r) = algebraMap K A r := by
  rw [aux_sym_4249.AuxNs4096.aux_sym_9450.ev, aeval_C]

private theorem aux_lem_13604 {p : ℕ} {K : Type} [Field K] {κ A τ : Type} [CommRing A]
    [Algebra K A] {dep : κ → ℕ} (z : aux_sym_3628 p κ A) (g : τ → aux_sym_384 dep) (r : MvPolynomial τ K) :
    ev K dep z (rename g r) = aeval (fun i => (z (g i).1.1).coeff (g i).1.2) r := by
  rw [aux_sym_4249.AuxNs4096.aux_sym_9450.ev, aeval_rename]
  rfl

private theorem witt_coeff_of_prime_lem_2 {p : ℕ} [Fact p.Prime] {A ι : Type} [CommRing A] {n m : ℕ}
    (e : ι ≃ Fin n) (u : WittVector p A) (u' : ι → WittVector p A) (t : ι → A) (v :
        aux_sym_8528.optionDef_147 n m) :
    ((Sum.elim (fun o : Option ι => o.elim u u') fun l => WittVector.teichmuller p (t l))
      (auxDef_4410 e v).1.1).coeff (auxDef_4410 e v).1.2 =
      aux_sym_8528.auxDef_5937 p u (fun i => u' (e.symm i)) (fun i => t (e.symm i)) v := by
  rcases v with ⟨o, j⟩ | i
  · cases o <;> rfl
  · simp [auxDef_4410, aux_sym_8528.auxDef_5937, WittVector.teichmuller_coeff_zero]

private theorem coeff_of_witt_lem_6 {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] (x : WittVector p A)
    (k : ℕ) :
    (x ^ k).coeff 0 = x.coeff 0 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, WittVector.mul_coeff_zero, ih, pow_succ]

private def auxDef_13877 (P : ℕ) (c : ℤ) (k : ℕ) : ℕ := c.toNat * (P + k) + (-c).toNat * (P - k)

private theorem aux_le_lem_6720 {P k : ℕ} (c : ℤ) (hk : k ≤ P) : auxDef_13877 P c k ≤ 2 * P * c.natAbs := by
  rw [auxDef_13877, ← Int.toNat_add_toNat_neg_eq_natAbs]
  calc c.toNat * (P + k) + (-c).toNat * (P - k) ≤ c.toNat * (2 * P) + (-c).toNat * (2 * P) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))
    _ = 2 * P * (c.toNat + (-c).toNat) := by ring

private theorem aux_eq_lem_7592 {A : Type} [CommRing A] (a x b : A) (c : ℤ) {P k : ℕ} (hk : k ≤ P)
    (h : x * a ^ (-c).toNat = a ^ c.toNat * b) :
    a ^ (P * c.natAbs) * x ^ k = a ^ auxDef_13877 P c k * b ^ k := by
  rw [← Int.toNat_add_toNat_neg_eq_natAbs, auxDef_13877]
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

private def auxDef_2366 (K : Type) [Field K] {ι : Type} {n : ℕ} (m P : ℕ) (e : ι ≃ Fin n)
    (c : Fin n → ℤ) (r : MvPolynomial (Fin n) K) : AuxStruct4 K (optionDef_44 ι m) :=
  ∑ a ∈ r.support, C (r.coeff a) * ∏ i, X (optionDef_51 m none) ^ auxDef_13877 P (c i) (a i) *
    X (optionDef_51 m (some (e.symm i))) ^ a i

private theorem coeff_aeval_eq_of_prime_lem {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι A : Type}
    [CommRing A] [Algebra K A] {n : ℕ} (m : ℕ) (e : ι ≃ Fin n) (c : Fin n → ℤ)
    (r : MvPolynomial (Fin n) K)
    (hr : r ∈ mvpolySubmoduleDef_2 p K n m) (u : WittVector p A) (u' : ι → WittVector p A) (t : ι → A)
    (x : Fin n → A)
    (h : ∀ i, x i * u.coeff 0 ^ (-c i).toNat = u.coeff 0 ^ (c i).toNat * (u' (e.symm i)).coeff 0) :
    ev K (optionDef_44 ι m)
        (Sum.elim (fun o : Option ι => o.elim u u') fun l => WittVector.teichmuller p (t l))
      (auxDef_2366 K m (p ^ m) e c r) = u.coeff 0 ^ (p ^ m * ∑ i, (c i).natAbs) * aeval x r := by
  have hsupp : ∀ a ∈ r.support, ∀ i, a i ≤ p ^ m := fun a ha => hr (Finset.mem_coe.mpr ha)
  conv_rhs => rw [r.as_sum]
  rw [map_sum, Finset.mul_sum, auxDef_2366, map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  simp only [map_mul, map_prod, map_pow, aux_lem_23598, aux_lem_6943, aeval_monomial]
  simp only [optionDef_51, Sum.elim_inl, Option.elim_none, Option.elim_some]
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _), Finset.mul_sum,
    ← Finset.prod_pow_eq_pow_sum, mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun i _ => (aux_eq_lem_7592 _ _ _ _ (hsupp a ha i) (h i)).symm

private theorem sum_of_mvpoly_lem_3 {p : ℕ} {K : Type} [Field K] {ι : Type} {n : ℕ} (m : ℕ)
    (e : ι ≃ Fin n) (c : Fin n → ℤ) (r : MvPolynomial (Fin n) K)
    (hr : r ∈ mvpolySubmoduleDef_2 p K n m) :
    AuxNs5760 (auxDef_11608 p) (2 * (p ^ m * ∑ i, (c i).natAbs) + n * p ^ m)
      (auxDef_2366 K m (p ^ m) e c r) := by
  have hsupp : ∀ a ∈ r.support, ∀ i, a i ≤ p ^ m := fun a ha => hr (Finset.mem_coe.mpr ha)
  have hsum : ∑ i : Fin n, (2 * p ^ m * (c i).natAbs + p ^ m) =
      2 * (p ^ m * ∑ i, (c i).natAbs) + n * p ^ m := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    ring
  refine AuxNs5760.aux_sym_39 fun a ha => ?_
  refine of_mvpoly_lem_324 (of_mvpoly_lem_322 (mvpoly_lem_271 _ _) (sum_prod_mem_of_mvpoly_lem_15 (f := fun i => 2 * p ^ m * (c i).natAbs + p ^ m)
    fun i _ => ?_)) (by rw [zero_add, hsum])
  refine of_mvpoly_lem_324 (of_mvpoly_lem_322 (of_mvpoly_lem_35 (mvpoly_lem_47 _ _) _) (of_mvpoly_lem_35 (mvpoly_lem_47 _ _) _)) ?_
  simp only [auxDef_11608, optionDef_51, pow_zero, mul_one]
  exact Nat.add_le_add (aux_le_lem_6720 _ (hsupp a ha i)) (hsupp a ha i)

private def mvpolyCoeffSumDef_26 (K : Type) [Field K] {ι : Type} {n : ℕ} (m P N₀ : ℕ) (e : ι ≃ Fin n)
    (c : Fin n → ℤ) (aux_sym_4259 : MvPolynomial (aux_sym_8528.optionDef_147 n m) (MvPolynomial (Fin n) K)) :
    AuxStruct4 K (optionDef_44 ι m) :=
  X (optionDef_51 m none) ^ N₀ * ∑ b ∈ aux_sym_4259.support, auxDef_2366 K m P e c (aux_sym_4259.coeff b) *
    ∏ v ∈ b.support, X (auxDef_4410 e v) ^ b v

private theorem witt_coeff_eq_of_mvpoly_lem {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι A : Type}
    [CommRing A] [Algebra K A] {n m : ℕ} (N₀ : ℕ) (e : ι ≃ Fin n) (c : Fin n → ℤ)
    (aux_sym_4259 : MvPolynomial (aux_sym_8528.optionDef_147 n m) (MvPolynomial (Fin n) K))
    (h_step_50592 : ∀ b, aux_sym_4259.coeff b ∈ mvpolySubmoduleDef_2 p K n m)
    (u : WittVector p A) (u' : ι → WittVector p A) (t : ι → A) (x : Fin n → A)
    (h : ∀ i, x i * u.coeff 0 ^ (-c i).toNat = u.coeff 0 ^ (c i).toNat * (u' (e.symm i)).coeff 0) :
    ev K (optionDef_44 ι m)
        (Sum.elim (fun o : Option ι => o.elim u u') fun l => WittVector.teichmuller p (t l))
      (mvpolyCoeffSumDef_26 K m (p ^ m) N₀ e c aux_sym_4259) = u.coeff 0 ^ (N₀ + p ^ m * ∑ i, (c i).natAbs) *
        eval₂ (aeval x).toRingHom
          (aux_sym_8528.auxDef_5937 p u (fun i => u' (e.symm i)) fun i => t (e.symm i)) aux_sym_4259 := by
  rw [mvpolyCoeffSumDef_26, map_mul, map_pow, aux_lem_23598, map_sum, eval₂_eq, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul, coeff_aeval_eq_of_prime_lem m e c _ (h_step_50592 b) u u' t x h, map_prod]
  simp only [map_pow, aux_lem_23598, witt_coeff_of_prime_lem_2, optionDef_51, Sum.elim_inl, Option.elim_none,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  ring

private theorem sum_of_mvpoly_coeff_lem {p : ℕ} {K : Type} [Field K] {ι : Type} {n m : ℕ} (N₀ κ : ℕ)
    (e : ι ≃ Fin n) (c : Fin n → ℤ) (aux_sym_4259 : MvPolynomial (aux_sym_8528.optionDef_147 n m) (MvPolynomial
        (Fin n) K))
    (h_step_50592 : ∀ b, aux_sym_4259.coeff b ∈ mvpolySubmoduleDef_2 p K n m) (hW : AuxNs5760 (aux_sym_8528.aux_sym_1565 p) κ aux_sym_4259) :
    AuxNs5760 (auxDef_11608 p) (N₀ + (2 * (p ^ m * ∑ i, (c i).natAbs) + n * p ^ m + κ))
      (mvpolyCoeffSumDef_26 K m (p ^ m) N₀ e c aux_sym_4259) := by
  refine of_mvpoly_lem_322 (of_mvpoly_lem_324 (of_mvpoly_lem_35 (mvpoly_lem_47 _ _) N₀) (by simp [auxDef_11608, optionDef_51])) ?_
  refine AuxNs5760.aux_sym_39 fun b hb => of_mvpoly_lem_322 (sum_of_mvpoly_lem_3 m e c _ (h_step_50592 b)) ?_
  refine of_mvpoly_lem_324 (sum_prod_mem_of_mvpoly_lem_15 fun v _ => of_mvpoly_lem_35 (mvpoly_lem_47 _ _) (b v)) ?_
  refine le_of_eq_of_le ?_ (hW b hb)
  simp only [aux_eq_lem_886, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]

private theorem finsupp_prod_eq_lem_4 {p : ℕ} {A : Type} [CommRing A] {n m : ℕ} (y : Fin n → A)
    (b : Fin n × Fin m →₀ ℕ) :
    ∏ v ∈ b.support, (y v.1 ^ p ^ (v.2 + 1 : ℕ)) ^ b v = ∏ i, y i ^ Finsupp.weight
        (aux_sym_8528.auxDef_4189 p i) b := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_eq_single v.1
      (fun i _ hi => by simp [aux_sym_8528.auxDef_4189, Ne.symm hi]) (by simp)]
  simp only [aux_sym_8528.auxDef_4189, ↓reduceIte]
  rw [← pow_mul, mul_comm]

private theorem coeff_aeval_eq_of_mvpoly_lem_17 {p : ℕ} {K : Type} [Field K] {ι A : Type} [Fintype ι]
    [CommRing A] [Algebra K A] {n : ℕ} (e : ι ≃ Fin n) (m D : ℕ)
    (q : aux_sym_8528.mvpolyDef_24 (MvPolynomial (Fin n) K) n m)
    (hD : ∀ b ∈ q.support, ∀ i, Finsupp.weight (aux_sym_8528.auxDef_4189 p i) b ≤ D * p ^ m) (x : aux_sym_3628 p
        ι A)
    (x' : Fin n → A) (hx : ∀ i, (x (e.symm i)).coeff 0 * x' i = 1) :
    ev K (fun _ : ι => m + 1) x (mvpolyCoeffFinsuppDef_2 p K e m D q) = (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
      eval₂ (aeval fun i => (x (e.symm i)).coeff 0).toRingHom
        (fun v => (x (e.symm v.1)).coeff (v.2 + 1) * x' v.1 ^ p ^ (v.2 + 1 : ℕ)) q := by
  rw [mvpolyCoeffFinsuppDef_2, map_sum, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have key : (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
      ∏ v ∈ b.support, (x' v.1 ^ p ^ (v.2 + 1 : ℕ)) ^ b v =
      ∏ i, (x (e.symm i)).coeff 0 ^ (D * p ^ m - Finsupp.weight (aux_sym_8528.auxDef_4189 p i) b) := by
    rw [finsupp_prod_eq_lem_4, ← e.symm.prod_comp (fun l => (x l).coeff 0), ← Finset.prod_pow,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hD b hb i)
    rw [hd, Nat.add_sub_cancel_left, pow_add, mul_right_comm, ← mul_pow, hx, one_pow, one_mul]
  simp only [map_mul, map_prod, map_pow, aux_lem_23598, aux_lem_13604]
  simp only [auxDef_8925, auxDef_3207, mul_pow, Finset.prod_mul_distrib, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe]
  rw [← key]
  ring

private theorem of_mvpoly_prime_lem_3 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}
    [Fintype ι] (e : ι ≃ Fin (card ι)) (m D k : ℕ)
    (q : aux_sym_8528.mvpolyDef_24 (MvPolynomial (Fin (card ι)) K) (card ι) m)
    (hD : ∀ b ∈ q.support, ∀ i, Finsupp.weight (aux_sym_8528.auxDef_4189 p i) b ≤ D * p ^ m) (c : ι →
        ℤ) (ε N κ N' N₀ : ℕ)
    (hC : aux_sym_8528.wittMvpolySubmoduleDef_23 p K (mvpolySubmoduleDef_2 p K (card ι) m) κ q (fun i => c (e.symm i)) ε N')
    (hN : N * p ^ m = N₀ + p ^ m * ∑ l, (c l).natAbs + N')
    (hk : κ + N₀ + 2 * (p ^ m * ∑ l, (c l).natAbs) + card ι * p ^ m ≤ k * p ^ m) :
    wittCoeffOptionDef_2 p m K (mvpolyCoeffFinsuppDef_2 p K e m D q) D k c ε N := by
  obtain ⟨aux_sym_4259, h_step_31881, h_step_11146, h_step_50592⟩ := hC
  have hsum : ∑ i, (c (e.symm i)).natAbs = ∑ l, (c l).natAbs :=
    e.symm.sum_comp fun l => (c l).natAbs
  refine ⟨mvpolyCoeffSumDef_26 K m (p ^ m) N₀ e (fun i => c (e.symm i)) aux_sym_4259, ?_, ?_⟩
  · have hW := sum_of_mvpoly_coeff_lem N₀ κ e (fun i => c (e.symm i)) aux_sym_4259 h_step_31881 h_step_11146
    rw [hsum] at hW
    intro a ha
    have hp : (0 : ℝ) < (p : ℝ) ^ m := by
      have := (Fact.out : p.Prime).pos
      positivity
    change aux_sym_377 p 1 a ≤ _
    rw [finsupp_option_eq_of_prime_lem, div_le_iff₀ hp]
    exact_mod_cast (hW a (Finset.mem_coe.mp ha)).trans (by omega)
  · intro A _ _ x u' u t hx hu ht hxu
    have hx' : ∀ i, (x (e.symm i)).coeff 0 * ↑(hx (e.symm i)).unit⁻¹ = 1 :=
      fun i => (hx (e.symm i)).mul_val_inv
    have h_step_21305 : ∀ l, (x l).coeff 0 * u.coeff 0 ^ (-c l).toNat =
        u.coeff 0 ^ (c l).toNat * (u' l).coeff 0 := by
      intro l
      have h0 := hxu l 0 (Nat.succ_pos m)
      rwa [WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, coeff_of_witt_lem_6,
        coeff_of_witt_lem_6] at h0
    have aux_sym_4336 := h_step_50592 A (aeval fun i => (x (e.symm i)).coeff 0) (fun i => x (e.symm i))
      (fun i => u' (e.symm i)) u (fun i => ↑(hx (e.symm i)).unit⁻¹) (fun i => t (e.symm i)) hx' hu
      (fun i => ht (e.symm i)) (fun i j hj => hxu (e.symm i) j (Nat.lt_succ_of_le hj))
    rw [coeff_aeval_eq_of_mvpoly_lem_17 e m D q hD x _ hx',
      witt_coeff_eq_of_mvpoly_lem N₀ e (fun i => c (e.symm i)) aux_sym_4259 h_step_31881 u u' t _ (fun i => h_step_21305 (e.symm i)),
      ← aux_sym_4336, hsum, hN]
    ring

theorem aux_lem_29148 : mvpolyPrimeCardDef_10 := by
  intro p _ K _ _ hC ι _ _ e l _g m D W q _ h_step_54600 h_step_48380 hV h_step_45902 hqW h_step_206 e' ε N hK
  obtain ⟨aux_sym_5944, hF, h_step_2826⟩ := hC
  have hsum : ∑ i, (e' (e.symm i)).natAbs = ∑ l, (e' l).natAbs :=
    e.symm.sum_comp fun l => (e' l).natAbs
  have h_step_38524 : card ι * p ^ m ≤ W * p ^ m := Nat.mul_le_mul_right _ h_step_48380
  rcases hK with ⟨rfl, rfl, rfl⟩ | ⟨⟨l₀, hl₀⟩, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine of_mvpoly_prime_lem_3 e m D _ q h_step_45902 0 0 0 (2 * (W * p ^ m)) 0 0
      (aux_sym_5944 _ _ _ _ _ q hV hqW) (by simp) ?_
    simp only [Pi.zero_apply, Int.natAbs_zero, Finset.sum_const_zero, mul_zero, add_zero]
    have e1 : (5 * W + D) * p ^ m = 5 * (W * p ^ m) + D * p ^ m := by ring
    omega
  · have hcF : ¬ (p : ℤ) ∣ e' (e.symm (e l₀)) := by simpa using hl₀
    have h_step_46593 := hF _ _ _ _ _ q hV hqW (fun i => e' (e.symm i)) (e l₀) _ hcF (h_step_206 _ _)
    rw [hsum] at h_step_46593
    generalize hM : min ((l + 10 * card ι + 10 + ∑ l, (e' l).natAbs) * p ^ m) (W * p ^ m) = M at h_step_46593
    have h1 : M ≤ (D + ∑ l, (e' l).natAbs) * p ^ m := by
      rw [← hM]
      exact (min_le_left _ _).trans (Nat.mul_le_mul_right _ (by omega))
    obtain ⟨N₀, hN₀⟩ := Nat.exists_eq_add_of_le (show M + p ^ m * ∑ l, (e' l).natAbs ≤
        (D + 2 * ∑ l, (e' l).natAbs) * p ^ m by
      generalize ∑ l, (e' l).natAbs = S at h1 ⊢
      have e2 : (D + 2 * S) * p ^ m = (D + S) * p ^ m + p ^ m * S := by ring
      omega)
    refine of_mvpoly_prime_lem_3 e m D _ q h_step_45902 e' 0            _ _ _ N₀ h_step_46593 ?_ ?_
    · rw [hN₀]
      ring
    · generalize ∑ l, (e' l).natAbs = S at h1 hN₀ ⊢
      have e1 : (5 * W + D + 3 * S) * p ^ m =
          5 * (W * p ^ m) + (D + S) * p ^ m + 2 * (p ^ m * S) := by
        ring
      have e2 : (D + 2 * S) * p ^ m = (D + S) * p ^ m + p ^ m * S := by ring
      omega
  · refine of_mvpoly_prime_lem_3 e m D _ q h_step_45902 e' 1 _ _ _ 0 (h_step_2826 _ _ _ _ _ q hV hqW _) (by ring) ?_
    generalize ∑ l, (e' l).natAbs = S
    have e1 : (5 * W + D + 3 * S) * p ^ m = 5 * (W * p ^ m) + D * p ^ m + 3 * (p ^ m * S) := by ring
    omega

end aux_sym_4781.aux_sym_9190.AuxNs896
