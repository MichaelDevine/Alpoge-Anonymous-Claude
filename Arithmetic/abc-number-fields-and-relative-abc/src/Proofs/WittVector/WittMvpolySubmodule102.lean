import Proofs.WittVector.WittMvpolySubmoduleDefs5
import Proofs.WittVector.WittMvpolySubmoduleEq57

section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs5246.AuxNs3368
open MvPolynomial aux_sym_6310 aux_sym_5167.aux_sym_10678.AuxNs27 aux_sym_5167.aux_sym_10678.AuxNs27.AuxNs542

variable (p : ℕ) [Fact p.Prime]

abbrev optionDef_96 (s m : ℕ) := Option (Fin s) × Fin m

def auxDef_9694 {s m : ℕ} (v : optionDef_96 s m) : ℕ := ((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1)

def auxDef_2892 {s m : ℕ} (v : optionDef_96 s m) : ℕ := p ^ ((v.2 : ℕ) + 1)

def wittDef_31 {A : Type} [CommRing A] {s m : ℕ} (y : optionDef_96 s m → A) (n : ℕ) (i : Fin s) :
    WittVector p A :=
  aux_sym_317 p 1 (fun j => y (none, j)) ^ n * aux_sym_317 p 1 (fun j => y (some i, j))

def mvpolyCoeffDef_17 (R : Type) [CommRing R] {s m : ℕ} (e : Fin s → ℤ) (v : Fin s × Fin m) :
    MvPolynomial (optionDef_96 s m) R :=
  (wittDef_31 p (X : optionDef_96 s m → MvPolynomial (optionDef_96 s m) R)
      (e v.1 % (p : ℤ) ^ m).toNat v.1).coeff
    ((v.2 : ℕ) + 1)

def mvpolyDef_232 (R : Type) [CommRing R] {s m : ℕ} : optionDef_96 s m → MvPolynomial (optionDef_101 s m) R
  | (none, j) => X (Sum.inl (none, j.succ))
  | (some i, j) => X (Sum.inr i) ^ p ^ ((j : ℕ) + 1) * X (Sum.inl (some i, j.succ))

def wittCoeffDef_2 {A : Type} [CommRing A] {s m : ℕ} (u : WittVector p A)
    (u' : Fin s → WittVector p A) (a : A)
    (c : Fin s → A) : optionDef_96 s m → A
  | (none, j) => a ^ p ^ ((j : ℕ) + 1) * u.coeff ((j : ℕ) + 1)
  | (some i, j) => c i ^ p ^ ((j : ℕ) + 1) * (u' i).coeff ((j : ℕ) + 1)

def mvpolyCoeffFinsuppDef_9 (R : Type) [CommRing R] {s m : ℕ} (W : ℕ) (e : Fin s → ℤ) (q : aux_sym_7179 R s m) :
    MvPolynomial (optionDef_101 s m) R :=
  ∑ b ∈ (aeval (mvpolyCoeffDef_17 p R e) q).support, C ((aeval (mvpolyCoeffDef_17 p R e) q).coeff b) *
    X (Sum.inl (none, 0)) ^ (W - Finsupp.weight (auxDef_2892 p) b) * ∏ v ∈ b.support,
        mvpolyDef_232 p R v ^ b v

theorem coeff_eq_lem_121 {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) :
    (aux_sym_317 p x₀ y).coeff 0 = x₀ := by
  simp [aux_sym_317]

theorem coeff_eq_lem_21 {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) {j : ℕ}
    (h : j < m) :
    (aux_sym_317 p x₀ y).coeff (j + 1) = y ⟨j, h⟩ := by
  simp [aux_sym_317, h]

theorem coeff_of_witt_lem_6 {A : Type} [CommRing A] (x : WittVector p A) (n : ℕ) : (x ^ n).coeff 0 =
    x.coeff 0 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, WittVector.mul_coeff_zero, ih, pow_succ]

theorem witt_of_ring_hom_lem {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) {s m : ℕ}
    (y : optionDef_96 s m → A)
    (n : ℕ) (i : Fin s) : WittVector.map g (wittDef_31 p y n i) =
        wittDef_31 p (fun v => g (y v)) n i := by
  simp [wittDef_31, witt_eq_of_ring_hom_lem_8]

theorem mvpoly_of_option_lem_2 {R : Type} [CommRing R] {s m : ℕ} (c : Option (Fin s)) :
    AuxNs5581 (auxDef_12672 (R := R) (auxDef_9694 p (s := s) (m := m))) 0 m
      (aux_sym_317 p (A := MvPolynomial (optionDef_96 s m) R) 1 fun j => X (c, j)) := by
  intro j _
  rcases j with _ | j
  · simpa [aux_sym_317] using (auxDef_12672 (R := R) (auxDef_9694 p (s := s) (m := m))).one
  · simp only [aux_sym_317, WittVector.coeff_mk]
    split_ifs with h
    · refine aux_mono_lem_131 _ (le_of_eq ?_)
          (mvpoly_mem_lem_32 (R := R) (auxDef_9694 p (s := s) (m := m)) (c, ⟨j, h⟩))
      simp only [auxDef_9694]
      push_cast
      ring
    · exact zero_mem _

theorem mem_of_mvpoly_lem_81 {R : Type} [CommRing R] {s m : ℕ} [CharP (MvPolynomial (optionDef_96 s m) R) p]
    (e : Fin s → ℤ) (v : Fin s × Fin m) : mvpolyCoeffDef_17 p R e v ∈ aux_sym_4555 (auxDef_9694 p) (aux_sym_10461 p v : ℤ) := by
  have hm := aux_mono_lem_131 (R := R) (auxDef_9694 p (s := s) (m := m))
  have h : AuxNs5581 (auxDef_12672 (R := R) (auxDef_9694 p (s := s) (m := m))) 0 m
      (wittDef_31 p (X : optionDef_96 s m → MvPolynomial (optionDef_96 s m) R)
          (e v.1 % (p : ℤ) ^ m).toNat v.1) := by
    unfold wittDef_31
    simpa only [add_zero] using
      AuxNs5581.mul hm (AuxNs5581.pow hm (mvpoly_of_option_lem_2 p none) _) (mvpoly_of_option_lem_2 p (some v.1))
  have aux_sym_6589 := v.2.isLt
  refine hm (le_of_eq ?_) (h ((v.2 : ℕ) + 1) (by omega))
  simp only [aux_sym_10461]
  push_cast
  ring

theorem aeval_lem_69 (K : Type) [Field K] [CharP K p] {R : Type} [CommRing R] [Algebra K R] {s m W : ℕ}
    (e : Fin s → ℤ) (q : aux_sym_7179 R s m) (hq : AuxNs5760 (aux_sym_10461 p) W q) :
        AuxNs5760 (auxDef_9694 p) W (aeval (mvpolyCoeffDef_17 p R e) q) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro b hb
    exact absurd (Subsingleton.elim _ _) (mem_support_iff.mp hb)
  · haveI : CharP (MvPolynomial (optionDef_96 s m) R) p :=
      charP_of_injective_algebraMap (algebraMap K (MvPolynomial (optionDef_96 s m) R)).injective p
    rw [← iff_of_mvpoly_lem_4] at hq ⊢
    exact aeval_mem_of_mvpoly_lem_6 _ _ _ (fun v => mem_of_mvpoly_lem_81 p e v) hq

theorem finsupp_le_lem_31 {s m : ℕ} (b : optionDef_96 s m →₀ ℕ) :
    Finsupp.weight (auxDef_2892 p) b ≤ Finsupp.weight (auxDef_9694 p) b := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, auxDef_2892, auxDef_9694]
  exact Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem coeff_mem_of_mvpoly_submodule_lem_2 {K R σ : Type} [Field K] [CommRing R] [Algebra K R]
    (V : Submodule K R) {r : R}
    (hr : r ∈ V) {P : MvPolynomial σ R} (hP :
        P ∈ (MvPolynomial.map (σ := σ) (algebraMap K R)).range)
    (a : σ →₀ ℕ) : (C r * P).coeff a ∈ V := by
  obtain ⟨P', rfl⟩ := RingHom.mem_range.1 hP
  rw [coeff_C_mul, coeff_map, mul_comm, ← Algebra.smul_def]
  exact V.smul_mem _ hr

theorem coeff_aeval_mem_of_submodule_lem_2 {K R : Type} [Field K] [CommRing R] [Algebra K R] {s m : ℕ} (e : Fin s → ℤ)
    (q : aux_sym_7179 R s m) (V : Submodule K R) (hq : ∀ b, q.coeff b ∈ V) (b : optionDef_96 s m →₀ ℕ) :
    (aeval (mvpolyCoeffDef_17 p R e) q).coeff b ∈ V := by
  classical
  have hφ : ∀ v : Fin s × Fin m,
      mvpolyCoeffDef_17 p R e v ∈ (MvPolynomial.map (σ := optionDef_96 s m) (algebraMap K R)).range := fun v =>
    RingHom.mem_range.2 ⟨mvpolyCoeffDef_17 p K e v, by
      unfold mvpolyCoeffDef_17
      rw [← WittVector.map_coeff, witt_of_ring_hom_lem]
      simp [map_X]⟩
  rw [q.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun c _ => ?_
  rw [aeval_monomial, algebraMap_eq]
  have aux_sym_8200 : (c.prod fun v k => mvpolyCoeffDef_17 p R e v ^ k) ∈
      (MvPolynomial.map (σ := optionDef_96 s m) (algebraMap K R)).range :=
    (prod_mem fun v _ => pow_mem (hφ v) _ : (∏ v ∈ c.support, mvpolyCoeffDef_17 p R e v ^ c v) ∈ _)
  exact coeff_mem_of_mvpoly_submodule_lem_2 V (hq c) aux_sym_8200 b

theorem aux_mem_lem_1760 {R : Type} [CommRing R] {s m : ℕ} (v : optionDef_96 s m) :
    mvpolyDef_232 p R v ∈ aux_sym_4555 (aux_sym_1565 p) ((2 * auxDef_2892 p v : ℕ) : ℤ) := by
  obtain ⟨_ | i, j⟩ := v
  · refine aux_mono_lem_131 _ (Nat.cast_le.2 ?_)
        (mvpoly_mem_lem_32 (R := R) (aux_sym_1565 p) (Sum.inl (none, j.succ)))
    simp only [aux_sym_1565, auxDef_2892, Sum.elim_inl, Fin.val_succ]
    exact Nat.le_mul_of_pos_left _ two_pos
  · have h := (auxDef_12672 (R := R) (aux_sym_1565 p (s := s) (m := m))).mul
      (aux_mem_lem_2247 (auxDef_12672 (R := R) (aux_sym_1565 p (s := s) (m := m)))
        (mvpoly_mem_lem_32 (R := R) (aux_sym_1565 p) (Sum.inr i)) (p ^ ((j : ℕ) + 1)))
      (mvpoly_mem_lem_32 (R := R) (aux_sym_1565 p) (Sum.inl (some i, j.succ)))
    refine aux_mono_lem_131 _ (le_of_eq ?_) h
    simp only [aux_sym_1565, auxDef_2892, Sum.elim_inl, Sum.elim_inr, Fin.val_succ]
    push_cast
    ring

theorem aux_lem_15196 (K : Type) [Field K] [CharP K p] {R : Type} [CommRing R] [Algebra K R]
    {s m W : ℕ}
    (e : Fin s → ℤ) (q : aux_sym_7179 R s m) (hq : AuxNs5760 (aux_sym_10461 p) W q) :
        AuxNs5760 (aux_sym_1565 p) (2 * W) (mvpolyCoeffFinsuppDef_9 p R W e q) := by
  classical
  have hq'' := aeval_lem_69 p K e q hq
  rw [← iff_of_mvpoly_lem_4]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  have hdb : Finsupp.weight (auxDef_2892 p) b ≤ W := (finsupp_le_lem_31 p b).trans (hq'' b hb)
  have hG := finsupp_prod_mem_of_mvpoly_lem_3 (fun v => 2 * auxDef_2892 p v) (aux_sym_1565 p) (mvpolyDef_232 p R)
      (aux_mem_lem_1760 p) b
  rw [Finsupp.prod] at hG
  have h := (auxDef_12672 (aux_sym_1565 p)).mul ((auxDef_12672 (aux_sym_1565 p)).mul
    (aux_mem_lem_2065 (aux_sym_1565 p) ((aeval (mvpolyCoeffDef_17 p R e) q).coeff b))
    (aux_mem_lem_2247 (auxDef_12672 (aux_sym_1565 p))
        (mvpoly_mem_lem_32 (R := R) (aux_sym_1565 p) (Sum.inl (none, 0) : optionDef_101 s m))
      (W - Finsupp.weight (auxDef_2892 p) b))) hG
  refine aux_mono_lem_131 (aux_sym_1565 p) ?_ h
  have h2 : Finsupp.weight (fun v => 2 * auxDef_2892 p v) b = 2 * Finsupp.weight (auxDef_2892 p) b := by
    simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  have h1 : aux_sym_1565 p (Sum.inl (none, 0) : optionDef_101 s m) = 1 := by simp [aux_sym_1565]
  have h_step_8920 : (Finsupp.weight (auxDef_2892 p) b : ℤ) ≤ W := Nat.cast_le.2 hdb
  rw [h2, h1]
  push_cast [Nat.cast_sub hdb]
  linarith

theorem coeff_mem_of_submodule_lem_4 {K R : Type} [Field K] [CommRing R] [Algebra K R] {s m W : ℕ}
    (e : Fin s → ℤ)
    (q : aux_sym_7179 R s m) (V : Submodule K R) (hq : ∀ b, q.coeff b ∈ V) (a : optionDef_101 s m →₀ ℕ) :
    (mvpolyCoeffFinsuppDef_9 p R W e q).coeff a ∈ V := by
  classical
  have hX : ∀ v : optionDef_101 s m,
      (X v : MvPolynomial (optionDef_101 s m) R) ∈
          (MvPolynomial.map (σ := optionDef_101 s m) (algebraMap K R)).range :=
    fun v => RingHom.mem_range.2 ⟨X v, map_X _ _⟩
  have hG : ∀ v : optionDef_96 s m,
      mvpolyDef_232 p R v ∈ (MvPolynomial.map (σ := optionDef_101 s m) (algebraMap K R)).range := by
    rintro ⟨_ | i, j⟩
    · simp only [mvpolyDef_232]
      exact hX _
    · simp only [mvpolyDef_232]
      exact mul_mem (pow_mem (hX _) _) (hX _)
  rw [mvpolyCoeffFinsuppDef_9, coeff_sum]
  refine Submodule.sum_mem _ fun b _ => ?_
  rw [mul_assoc]
  exact coeff_mem_of_mvpoly_submodule_lem_2 V (coeff_aeval_mem_of_submodule_lem_2 p e q V hq b)
    (mul_mem (pow_mem (hX _) _) (prod_mem fun v _ => pow_mem (hG v) _)) a

theorem coeff_aeval_of_ring_hom_lem {R A : Type} [CommRing R] [CommRing A] {s m : ℕ} (e : Fin s → ℤ) (q : aux_sym_7179 R s m)
    (f : R →+* A) (y : optionDef_96 s m → A) :
    eval₂ f y (aeval (mvpolyCoeffDef_17 p R e) q) =
      eval₂ f (fun v => (wittDef_31 p y (e v.1 % (p : ℤ) ^ m).toNat v.1).coeff
          ((v.2 : ℕ) + 1)) q := by
  have hk : (eval₂Hom f y).comp (algebraMap R (MvPolynomial (optionDef_96 s m) R)) = f :=
    RingHom.ext fun r => by simp
  show eval₂Hom f y (aeval (mvpolyCoeffDef_17 p R e) q) = _
  rw [aeval_def, eval₂_comp_left, hk]
  congr 1
  funext v
  simp only [Function.comp_apply, mvpolyCoeffDef_17]
  rw [← WittVector.map_coeff, witt_of_ring_hom_lem]
  simp

theorem aux_eq_lem_13343 {A : Type} [CommRing A] {x₀ x' u₀ h_step_3362 a t : A} {k₁ k₂ : ℕ} (hx : x₀ * x' = 1)
    (ha : u₀ * a = 1) (ht : t * h_step_3362 = u₀ ^ 1) (h0 : x₀ * u₀ ^ k₁ = u₀ ^ k₂ * h_step_3362) :
    x' * u₀ ^ k₂ * a ^ k₁ = t * a := by
  have haux : a ^ k₁ * u₀ ^ k₁ = 1 := by rw [← mul_pow, mul_comm, ha, one_pow]
  linear_combination (-(x' * u₀ ^ k₂ * a ^ k₁)) * ha - x' * u₀ ^ k₂ * a ^ k₁ * a * ht -
    t * a * x' * a ^ k₁ * h0 + t * a * a ^ k₁ * u₀ ^ k₁ * hx + t * a * haux

theorem coeff_of_witt_lem_7 {A : Type} [CommRing A] [CharP A p] (h_step_208 : wittCoeffDef p) {s m : ℕ}
    (e : Fin s → ℤ)
    (x u' : Fin s → WittVector p A) (u : WittVector p A) (x' t : Fin s → A) (a : A)
    (hx : ∀ i, (x i).coeff 0 * x' i = 1) (ha : u.coeff 0 * a = 1)
    (ht : ∀ i, t i * (u' i).coeff 0 = u.coeff 0 ^ 1)
    (hrel : ∀ i, ∀ j ≤ m, (x i * u ^ (-e i).toNat).coeff j = (u ^ (e i).toNat * u' i).coeff j)
    (i : Fin s) {n : ℕ} (hn : n ≤ m) :
    (wittDef_31 p (wittCoeffDef_2 p (m := m) u u' a fun i => t i * a) (e i % (p : ℤ) ^ m).toNat i).coeff n =
      x' i ^ p ^ n * (x i).coeff n := by
  have hα : WittVector.truncate (m + 1) (aux_sym_317 p 1 fun j =>
      wittCoeffDef_2 p (m := m) u u' a (fun i => t i * a) (none, j)) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p a * u) := by
    rw [aux_sym_6310.witt_coeff_iff_lem_4]
    intro j hj
    rw [aux_sym_6310.witt_coeff_eq_lem_31]
    rcases j with _ | j
    · rw [coeff_eq_lem_121, pow_zero, pow_one]
      linear_combination -ha
    · rw [coeff_eq_lem_21 p _ _ (by omega : j < m)]
      rfl
  have hβ : WittVector.truncate (m + 1)
      (aux_sym_317 p 1 fun j => wittCoeffDef_2 p (m := m) u u' a (fun i => t i * a) (some i, j)) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p (t i * a) * u' i) := by
    rw [aux_sym_6310.witt_coeff_iff_lem_4]
    intro j hj
    rw [aux_sym_6310.witt_coeff_eq_lem_31]
    rcases j with _ | j
    · rw [coeff_eq_lem_121, pow_zero, pow_one]
      linear_combination -ha - a * ht i
    · rw [coeff_eq_lem_21 p _ _ (by omega : j < m)]
      rfl
  have aux_sym_6778 : WittVector.truncate (m + 1)
      (wittDef_31 p (wittCoeffDef_2 p (m := m) u u' a fun i => t i * a) (e i % (p : ℤ) ^ m).toNat i) =
      WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ (e i % (p : ℤ) ^ m).toNat *
        (WittVector.teichmuller p (t i * a) * u' i)) := by
    rw [wittDef_31, map_mul, map_pow, hα, hβ, ← map_pow, ← map_mul]
  have h0 : (x i).coeff 0 * u.coeff 0 ^ (-e i).toNat =
      u.coeff 0 ^ (e i).toNat * (u' i).coeff 0 := by
    have h := hrel i 0 (Nat.zero_le _)
    rwa [WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, coeff_of_witt_lem_6, coeff_of_witt_lem_6] at h
  have hc : x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat = t i * a :=
      aux_eq_lem_13343 (hx i) ha (ht i) h0
  rw [aux_sym_6310.witt_coeff_iff_lem_4.1 aux_sym_6778 n hn, ← hc,
      ← h_step_208 A m (e i) (x i) u (u' i) (x' i) a (hx i) ha (hrel i) n hn,
    aux_sym_6310.witt_coeff_eq_lem_31]

theorem eval_of_witt_ring_hom_lem_2 {R A : Type} [CommRing R] [CommRing A] (f : R →+* A) {s m : ℕ}
    (u : WittVector p A)
    (u' : Fin s → WittVector p A) (t : Fin s → A) (a : A) (ha : u.coeff 0 * a = 1)
    (v : optionDef_96 s m) :
    wittCoeffDef_9 p (m := m) u u' t (Sum.inl (none, 0)) ^ auxDef_2892 p v * wittCoeffDef_2 p u u' a
        (fun i => t i * a) v =
      eval₂ f (wittCoeffDef_9 p u u' t) (mvpolyDef_232 p R v) := by
  obtain ⟨_ | i, j⟩ := v
  · have h : (u.coeff 0 * a) ^ p ^ ((j : ℕ) + 1) = 1 := by rw [ha, one_pow]
    simp only [mvpolyDef_232, wittCoeffDef_2, auxDef_2892, eval₂_X, wittCoeffDef_9, Sum.elim_inl, Option.elim_none,
        Fin.val_zero,
      Fin.val_succ]
    linear_combination u.coeff ((j : ℕ) + 1) * h
  · have h : (u.coeff 0 * a) ^ p ^ ((j : ℕ) + 1) = 1 := by rw [ha, one_pow]
    simp only [mvpolyDef_232, wittCoeffDef_2, auxDef_2892, eval₂_mul, eval₂_pow, eval₂_X, wittCoeffDef_9, Sum.elim_inl,
        Sum.elim_inr,
      Option.elim_none, Option.elim_some, Fin.val_zero, Fin.val_succ]
    linear_combination t i ^ p ^ ((j : ℕ) + 1) * (u' i).coeff ((j : ℕ) + 1) * h

end aux_sym_5167.aux_sym_10678.AuxNs5246.AuxNs3368

open MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs5246.AuxNs3368 in
theorem aux_sym_5167.aux_sym_10678.AuxNs5246.prime_lem_12 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    aux_sym_5167.aux_sym_10678.AuxNs5246.auxDef_529 p K := by
  intro p _ K _ _ h_step_208 h_step_45991 R _ _ s m W V q hV hW e
  unfold aux_sym_5167.aux_sym_10678.AuxNs5246.wittMvpolySubmoduleDef_23
  refine ⟨mvpolyCoeffFinsuppDef_9 p R W e q, coeff_mem_of_submodule_lem_4 p e q V hV, aux_lem_15196 p K e q hW, ?_⟩
  intro A _ _ f x u' u x' t hx hu ht hrel
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  haveI : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  obtain ⟨a, ha⟩ := hu.exists_right_inv
  have hz : aux_sym_5167.aux_sym_10678.AuxNs5246.wittCoeffDef_9 p u u' t (Sum.inl (none, 0) : aux_sym_5167.aux_sym_10678.AuxNs5246.optionDef_101 s m) =
      u.coeff 0 := by
    simp [aux_sym_5167.aux_sym_10678.AuxNs5246.wittCoeffDef_9]
  have key := h_step_45991 R A (optionDef_96 s m) (aux_sym_5167.aux_sym_10678.AuxNs5246.optionDef_101 s m) f.toRingHom (auxDef_2892 p) W
    (aeval (mvpolyCoeffDef_17 p R e) q) (wittCoeffDef_2 p u u' a fun i => t i * a) (mvpolyDef_232 p R)
        (aux_sym_5167.aux_sym_10678.AuxNs5246.wittCoeffDef_9 p u u' t)
    (Sum.inl (none, 0)) (fun b hb => (finsupp_le_lem_31 p b).trans (aeval_lem_69 p K e q hW b hb))
    (eval_of_witt_ring_hom_lem_2 p f.toRingHom u u' t a ha)
  rw [hz] at key
  rw [mvpolyCoeffFinsuppDef_9]
  refine Eq.trans ?_ key
  rw [coeff_aeval_of_ring_hom_lem]
  congr 2
  funext v
  rw [coeff_of_witt_lem_7 p h_step_208 e x u' u x' t a hx ha ht hrel v.1 (Nat.succ_le_of_lt v.2.isLt),
      mul_comm]
