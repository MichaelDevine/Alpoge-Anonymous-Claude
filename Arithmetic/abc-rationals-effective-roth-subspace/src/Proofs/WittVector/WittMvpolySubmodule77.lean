import Proofs.WittVector.WittMvpolySubmoduleDefs3
import Proofs.WittVector.WittMvpolySubmoduleEq44

noncomputable section

namespace aux_sym_4781.aux_sym_8528

open MvPolynomial aux_sym_6310 aux_sym_4249.AuxNs4096.aux_sym_9450

section auxDef_11366

variable (p : ℕ) [Fact p.Prime]

private abbrev optionDef_50 (s m : ℕ) := Option (Fin s) × Fin m

private def auxDef_601 {s m : ℕ} (v : optionDef_50 s m) : ℕ :=
  ((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1)

private def auxDef_5260 {s m : ℕ} (v : optionDef_50 s m) : ℕ := p ^ ((v.2 : ℕ) + 1)

private def wittDef_35 {A : Type} [CommRing A] {s m : ℕ} (y : optionDef_50 s m → A) (n : ℕ)
    (i : Fin s) : WittVector p A :=
  wittDef p 1 (fun j => y (none, j)) ^ n * wittDef p 1 (fun j => y (some i, j))

private def mvpolyCoeffDef_9 (R : Type) [CommRing R] {s m : ℕ} (e : Fin s → ℤ) (v : Fin s × Fin m) :
    MvPolynomial (optionDef_50 s m) R :=
  (wittDef_35 p (X : optionDef_50 s m → MvPolynomial (optionDef_50 s m) R)
    (e v.1 % (p : ℤ) ^ m).toNat v.1).coeff ((v.2 : ℕ) + 1)

private def mvpolyDef_342 (R : Type) [CommRing R] {s m : ℕ} :
    optionDef_50 s m → MvPolynomial (optionDef_147 s m) R
  | (none, j) => X (Sum.inl (none, j.succ))
  | (some i, j) => X (Sum.inr i) ^ p ^ ((j : ℕ) + 1) * X (Sum.inl (some i, j.succ))

private def wittCoeffDef_12 {A : Type} [CommRing A] {s m : ℕ} (u : WittVector p A)
    (u' : Fin s → WittVector p A) (a : A) (c : Fin s → A) : optionDef_50 s m → A
  | (none, j) => a ^ p ^ ((j : ℕ) + 1) * u.coeff ((j : ℕ) + 1)
  | (some i, j) => c i ^ p ^ ((j : ℕ) + 1) * (u' i).coeff ((j : ℕ) + 1)

private def mvpolyCoeffFinsuppDef_9 (R : Type) [CommRing R] {s m : ℕ} (W : ℕ) (e : Fin s → ℤ)
    (q : mvpolyDef_24 R s m) : MvPolynomial (optionDef_147 s m) R :=
  ∑ b ∈ (aeval (mvpolyCoeffDef_9 p R e) q).support, C ((aeval (mvpolyCoeffDef_9 p R e) q).coeff b) *
    X (Sum.inl (none, 0)) ^ (W - Finsupp.weight (auxDef_5260 p) b) *
      ∏ v ∈ b.support, mvpolyDef_342 p R v ^ b v

omit [Fact p.Prime] in
private theorem coeff_eq_lem_121 {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) :
    (wittDef p x₀ y).coeff 0 = x₀ := by
  simp [wittDef]

omit [Fact p.Prime] in
private theorem coeff_eq_lem_21 {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) {j : ℕ}
    (h : j < m) : (wittDef p x₀ y).coeff (j + 1) = y ⟨j, h⟩ := by
  simp [wittDef, h]

private theorem coeff_of_witt_lem_6 {A : Type} [CommRing A] (x : WittVector p A) (n : ℕ) :
    (x ^ n).coeff 0 = x.coeff 0 ^ n := by
  simp only [← WittVector.constantCoeff_apply, map_pow]

private theorem witt_eq_of_ring_hom_lem_12 {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) {s m : ℕ}
    (y : optionDef_50 s m → A) (n : ℕ) (i : Fin s) :
    WittVector.map g (wittDef_35 p y n i) = wittDef_35 p (fun v => g (y v)) n i := by
  simp [wittDef_35, AuxNs3761.witt_eq_of_ring_hom_lem_8]

omit [Fact p.Prime] in
private theorem aux_lem_26990 {R : Type} [CommRing R] {s m : ℕ} (c : Option (Fin s)) :
    AuxNs5581 (mvpolyFinsetDef (R := R) (auxDef_601 p (s := s) (m := m))) 0 m
      (wittDef p (A := MvPolynomial (optionDef_50 s m) R) 1 fun j => X (c, j)) := by
  intro j _
  rcases j with _ | j
  · simpa [wittDef] using (mvpolyFinsetDef (R := R) (auxDef_601 p (s := s) (m := m))).one
  · simp only [wittDef, WittVector.coeff_mk]
    split_ifs with h
    · refine aux_mono_lem_91 _ (le_of_eq ?_) (mvpoly_mem_lem_4 (R := R) (auxDef_601 p) (c, ⟨j,
        h⟩))
      simp only [auxDef_601]
      push_cast
      ring
    · exact zero_mem _

private theorem mem_of_mvpoly_lem_66 {R : Type} [CommRing R] {s m : ℕ}
    [CharP (MvPolynomial (optionDef_50 s m) R) p] (e : Fin s → ℤ) (v : Fin s × Fin m) :
    mvpolyCoeffDef_9 p R e v ∈ auxDef_8765 (auxDef_601 p) (auxDef_1566 p v : ℤ) := by
  have hm := aux_mono_lem_91 (R := R) (auxDef_601 p (s := s) (m := m))
  have h : AuxNs5581 (mvpolyFinsetDef (R := R) (auxDef_601 p (s := s) (m := m))) 0 m
      (wittDef_35 p (X : optionDef_50 s m → MvPolynomial (optionDef_50 s m) R)
        (e v.1 % (p : ℤ) ^ m).toNat v.1) := by
    simpa only [wittDef_35, add_zero] using
      AuxNs5581.mul hm (AuxNs5581.pow hm (aux_lem_26990 p none) _) (aux_lem_26990 p (some v.1))
  refine hm (le_of_eq ?_) (h ((v.2 : ℕ) + 1) (by omega))
  simp only [auxDef_1566]
  push_cast
  ring

private theorem aeval_lem_61 (K : Type) [Field K] [CharP K p] {R : Type} [CommRing R]
    [Algebra K R] {s m W : ℕ} (e : Fin s → ℤ) (q : mvpolyDef_24 R s m)
    (hq : AuxNs5760 (auxDef_1566 p) W q) : AuxNs5760 (auxDef_601 p) W (aeval (mvpolyCoeffDef_9 p R e) q) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro b hb
    exact absurd (Subsingleton.elim _ _) (mem_support_iff.mp hb)
  · have : CharP (MvPolynomial (optionDef_50 s m) R) p :=
      charP_of_injective_algebraMap
        (algebraMap K (MvPolynomial (optionDef_50 s m) R)).injective p
    rw [← iff_of_mvpoly_lem_7] at hq ⊢
    exact aeval_mem_of_mvpoly_lem_23 _ _ _ (fun v => mem_of_mvpoly_lem_66 p e v) hq

omit [Fact p.Prime] in
private theorem finsupp_le_lem_25 {s m : ℕ} (b : optionDef_50 s m →₀ ℕ) :
    Finsupp.weight (auxDef_5260 p) b ≤ Finsupp.weight (auxDef_601 p) b := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, auxDef_5260, auxDef_601]
  exact Finset.sum_le_sum fun v _ =>
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

private theorem coeff_mem_of_mvpoly_submodule_lem_2 {K R σ : Type} [Field K] [CommRing R] [Algebra K R]
    (V : Submodule K R) {r : R} (hr : r ∈ V)
    {P : MvPolynomial σ R} (hP : P ∈ (MvPolynomial.map (σ := σ) (algebraMap K R)).range)
    (a : σ →₀ ℕ) : (C r * P).coeff a ∈ V := by
  obtain ⟨P', rfl⟩ := RingHom.mem_range.1 hP
  rw [coeff_C_mul, coeff_map, mul_comm, ← Algebra.smul_def]
  exact V.smul_mem _ hr

private theorem coeff_aeval_mem_of_submodule_lem {K R : Type} [Field K] [CommRing R] [Algebra K R]
    {s m : ℕ} (e : Fin s → ℤ) (q : mvpolyDef_24 R s m) (V : Submodule K R)
    (hq : ∀ b, q.coeff b ∈ V) (b : optionDef_50 s m →₀ ℕ) :
    (aeval (mvpolyCoeffDef_9 p R e) q).coeff b ∈ V := by
  classical
  have hφ : ∀ v : Fin s × Fin m,
      mvpolyCoeffDef_9 p R e v ∈ (MvPolynomial.map (σ := optionDef_50 s m) (algebraMap K R)).range :=
    fun v => RingHom.mem_range.2 ⟨mvpolyCoeffDef_9 p K e v, by
      rw [mvpolyCoeffDef_9, mvpolyCoeffDef_9, ← WittVector.map_coeff, witt_eq_of_ring_hom_lem_12]
      simp [map_X]⟩
  rw [q.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun c _ => ?_
  rw [aeval_monomial, algebraMap_eq]
  exact coeff_mem_of_mvpoly_submodule_lem_2 V (hq c) (prod_mem fun v _ => pow_mem (hφ v) _) b

omit [Fact p.Prime] in
private theorem aux_mem_lem_1618 {R : Type} [CommRing R] {s m : ℕ} (v : optionDef_50 s m) :
    mvpolyDef_342 p R v ∈ auxDef_8765 (aux_sym_1565 p) ((2 * auxDef_5260 p v : ℕ) : ℤ) := by
  obtain ⟨_ | i, j⟩ := v
  · refine aux_mono_lem_91 _ (Nat.cast_le.2 ?_)
      (mvpoly_mem_lem_4 (R := R) (aux_sym_1565 p) (Sum.inl (none, j.succ)))
    simp only [aux_sym_1565, auxDef_5260, Sum.elim_inl, Fin.val_succ]
    exact Nat.le_mul_of_pos_left _ two_pos
  · have h := (mvpolyFinsetDef (R := R) (aux_sym_1565 p (s := s) (m := m))).mul
      (aux_sym_4781.aux_mem_lem_2247 (mvpolyFinsetDef (R := R) (aux_sym_1565 p (s := s) (m := m)))
        (mvpoly_mem_lem_4 (R := R) (aux_sym_1565 p) (Sum.inr i)) (p ^ ((j : ℕ) + 1)))
      (mvpoly_mem_lem_4 (R := R) (aux_sym_1565 p) (Sum.inl (some i, j.succ)))
    refine aux_mono_lem_91 _ (le_of_eq ?_) h
    simp only [aux_sym_1565, auxDef_5260, Sum.elim_inl, Sum.elim_inr, Fin.val_succ]
    push_cast
    ring

private theorem aux_lem_15196 (K : Type) [Field K] [CharP K p] {R : Type} [CommRing R]
    [Algebra K R] {s m W : ℕ} (e : Fin s → ℤ) (q : mvpolyDef_24 R s m)
    (hq : AuxNs5760 (auxDef_1566 p) W q) : AuxNs5760 (aux_sym_1565 p) (2 * W) (mvpolyCoeffFinsuppDef_9 p R W e q) := by
  classical
  rw [← iff_of_mvpoly_lem_7]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  have hdb : Finsupp.weight (auxDef_5260 p) b ≤ W :=
    (finsupp_le_lem_25 p b).trans (aeval_lem_61 p K e q hq b hb)
  have hG := finsupp_prod_mem_of_mvpoly_lem (fun v => 2 * auxDef_5260 p v) (aux_sym_1565 p) (mvpolyDef_342 p R)
    (aux_mem_lem_1618 p) b
  rw [Finsupp.prod] at hG
  have h := (mvpolyFinsetDef (aux_sym_1565 p)).mul ((mvpolyFinsetDef (aux_sym_1565 p)).mul
    (aux_mem_lem_1647 (aux_sym_1565 p) ((aeval (mvpolyCoeffDef_9 p R e) q).coeff b))
    (aux_sym_4781.aux_mem_lem_2247 (mvpolyFinsetDef (aux_sym_1565 p))
      (mvpoly_mem_lem_4 (R := R) (aux_sym_1565 p) (Sum.inl (none, 0) : optionDef_147 s m))
      (W - Finsupp.weight (auxDef_5260 p) b))) hG
  refine aux_mono_lem_91 (aux_sym_1565 p) ?_ h
  have h2 : Finsupp.weight (fun v => 2 * auxDef_5260 p v) b =
      2 * Finsupp.weight (auxDef_5260 p) b := by
    simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  have h1 : aux_sym_1565 p (Sum.inl (none, 0) : optionDef_147 s m) = 1 := by simp [aux_sym_1565]
  rw [h2, h1]
  push_cast [Nat.cast_sub hdb]
  have h_step_8920 : (Finsupp.weight (auxDef_5260 p) b : ℤ) ≤ W := Nat.cast_le.2 hdb
  linarith

private theorem coeff_mem_of_submodule_lem_4 {K R : Type} [Field K] [CommRing R] [Algebra K R] {s m W : ℕ}
    (e : Fin s → ℤ) (q : mvpolyDef_24 R s m) (V : Submodule K R) (hq : ∀ b, q.coeff b ∈ V)
    (a : optionDef_147 s m →₀ ℕ) : (mvpolyCoeffFinsuppDef_9 p R W e q).coeff a ∈ V := by
  classical
  have hX : ∀ v : optionDef_147 s m, (X v : MvPolynomial (optionDef_147 s m) R) ∈
      (MvPolynomial.map (σ := optionDef_147 s m) (algebraMap K R)).range :=
    fun v => RingHom.mem_range.2 ⟨X v, map_X _ _⟩
  have hG : ∀ v : optionDef_50 s m,
      mvpolyDef_342 p R v ∈ (MvPolynomial.map (σ := optionDef_147 s m) (algebraMap K R)).range := by
    rintro ⟨_ | i, j⟩
    · exact hX _
    · exact mul_mem (pow_mem (hX _) _) (hX _)
  rw [mvpolyCoeffFinsuppDef_9, coeff_sum]
  refine Submodule.sum_mem _ fun b _ => ?_
  rw [mul_assoc]
  exact coeff_mem_of_mvpoly_submodule_lem_2 V (coeff_aeval_mem_of_submodule_lem p e q V hq b)
    (mul_mem (pow_mem (hX _) _) (prod_mem fun v _ => pow_mem (hG v) _)) a

private theorem coeff_aeval_eq_of_ring_hom_lem {R A : Type} [CommRing R] [CommRing A] {s m : ℕ}
    (e : Fin s → ℤ) (q : mvpolyDef_24 R s m) (f : R →+* A) (y : optionDef_50 s m → A) :
    eval₂ f y (aeval (mvpolyCoeffDef_9 p R e) q) = eval₂ f (fun v =>
      (wittDef_35 p y (e v.1 % (p : ℤ) ^ m).toNat v.1).coeff ((v.2 : ℕ) + 1)) q := by
  have hk : (eval₂Hom f y).comp (algebraMap R (MvPolynomial (optionDef_50 s m) R)) = f :=
    RingHom.ext fun r => by simp
  change eval₂Hom f y (aeval (mvpolyCoeffDef_9 p R e) q) = _
  rw [aeval_def, eval₂_comp_left, hk]
  congr 1
  funext v
  simp only [Function.comp_apply, mvpolyCoeffDef_9]
  rw [← WittVector.map_coeff, witt_eq_of_ring_hom_lem_12]
  simp

private theorem aux_eq_lem_16585 {A : Type} [CommRing A] {x₀ x' u₀ h_step_3362 a t : A} {k₁ k₂ : ℕ}
    (hx : x₀ * x' = 1) (ha : u₀ * a = 1) (ht : t * h_step_3362 = u₀ ^ 1)
    (h0 : x₀ * u₀ ^ k₁ = u₀ ^ k₂ * h_step_3362) : x' * u₀ ^ k₂ * a ^ k₁ = t * a := by
  have haux : a ^ k₁ * u₀ ^ k₁ = 1 := by rw [← mul_pow, mul_comm, ha, one_pow]
  linear_combination (-(x' * u₀ ^ k₂ * a ^ k₁)) * ha - x' * u₀ ^ k₂ * a ^ k₁ * a * ht -
    t * a * x' * a ^ k₁ * h0 + t * a * a ^ k₁ * u₀ ^ k₁ * hx + t * a * haux

private theorem witt_of_coeff_lem {A : Type} [CommRing A] {m : ℕ} (w : WittVector p A)
    (c : A) (y : Fin m → A) (hc : c * w.coeff 0 = 1)
    (hy : ∀ j : Fin m, y j = c ^ p ^ ((j : ℕ) + 1) * w.coeff ((j : ℕ) + 1)) :
    WittVector.truncate (m + 1) (wittDef p 1 y) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p c * w) := by
  rw [aux_sym_6310.witt_coeff_iff_lem_4]
  intro j hj
  rw [aux_sym_6310.witt_coeff_eq_lem_31]
  rcases j with _ | j
  · rw [coeff_eq_lem_121, pow_zero, pow_one, hc]
  · rw [coeff_eq_lem_21 p _ _ (by omega : j < m), hy]

private theorem coeff_eq_of_witt_lem_14 {A : Type} [CommRing A] [CharP A p]
    (h_step_208 : wittCoeffDef_7 p) {s m : ℕ} (e : Fin s → ℤ) (x u' : Fin s → WittVector p A)
    (u : WittVector p A) (x' t : Fin s → A) (a : A) (hx : ∀ i, (x i).coeff 0 * x' i = 1)
    (ha : u.coeff 0 * a = 1) (ht : ∀ i, t i * (u' i).coeff 0 = u.coeff 0 ^ 1)
    (hrel : ∀ i, ∀ j ≤ m, (x i * u ^ (-e i).toNat).coeff j = (u ^ (e i).toNat * u' i).coeff j)
    (i : Fin s) {n : ℕ} (hn : n ≤ m) :
    (wittDef_35 p (wittCoeffDef_12 p (m := m) u u' a fun i => t i * a)
      (e i % (p : ℤ) ^ m).toNat i).coeff n = x' i ^ p ^ n * (x i).coeff n := by
  have aux_sym_6778 : WittVector.truncate (m + 1)
      (wittDef_35 p (wittCoeffDef_12 p (m := m) u u' a fun i => t i * a) (e i % (p : ℤ) ^ m).toNat i) =
      WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ (e i % (p : ℤ) ^ m).toNat *
        (WittVector.teichmuller p (t i * a) * u' i)) := by
    rw [wittDef_35, map_mul, map_pow,
      witt_of_coeff_lem p u a (fun j => wittCoeffDef_12 p u u' a (fun i => t i * a) (none, j))
        (by rw [mul_comm, ha]) fun _ => rfl,
      witt_of_coeff_lem p (u' i) (t i * a)
        (fun j => wittCoeffDef_12 p u u' a (fun i => t i * a) (some i, j))
        (by linear_combination a * ht i + ha) fun _ => rfl, ← map_pow, ← map_mul]
  have h0 : (x i).coeff 0 * u.coeff 0 ^ (-e i).toNat =
      u.coeff 0 ^ (e i).toNat * (u' i).coeff 0 := by
    have h := hrel i 0 (Nat.zero_le _)
    rwa [WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, coeff_of_witt_lem_6, coeff_of_witt_lem_6] at h
  rw [aux_sym_6310.witt_coeff_iff_lem_4.1 aux_sym_6778 n hn, ← aux_eq_lem_16585 (hx i) ha (ht i) h0,
    ← h_step_208 A m (e i) (x i) u (u' i) (x' i) a (hx i) ha (hrel i) n hn, aux_sym_6310.witt_coeff_eq_lem_31]

omit [Fact p.Prime] in
private theorem eval_of_witt_ring_hom_lem {R A : Type} [CommRing R] [CommRing A] (f : R →+* A) {s m : ℕ}
    (u : WittVector p A) (u' : Fin s → WittVector p A) (t : Fin s → A) (a : A)
    (ha : u.coeff 0 * a = 1) (v : optionDef_50 s m) :
    auxDef_5937 p (m := m) u u' t (Sum.inl (none, 0)) ^ auxDef_5260 p v *
        wittCoeffDef_12 p u u' a (fun i => t i * a) v =
      eval₂ f (auxDef_5937 p u u' t) (mvpolyDef_342 p R v) := by
  have h (k : ℕ) : (u.coeff 0 * a) ^ k = 1 := by rw [ha, one_pow]
  obtain ⟨_ | i, j⟩ := v
  · simp only [mvpolyDef_342, wittCoeffDef_12, auxDef_5260, eval₂_X, auxDef_5937, Sum.elim_inl,
      Option.elim_none, Fin.val_zero, Fin.val_succ]
    linear_combination u.coeff ((j : ℕ) + 1) * h (p ^ ((j : ℕ) + 1))
  · simp only [mvpolyDef_342, wittCoeffDef_12, auxDef_5260, eval₂_mul, eval₂_pow, eval₂_X, auxDef_5937,
      Sum.elim_inl, Sum.elim_inr, Option.elim_none, Option.elim_some, Fin.val_zero, Fin.val_succ]
    linear_combination t i ^ p ^ ((j : ℕ) + 1) * (u' i).coeff ((j : ℕ) + 1) * h (p ^ ((j : ℕ) + 1))

end auxDef_11366

theorem prime_lem_12 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    auxDef_529 p K := by
  intro p _ K _ _ h_step_208 h_step_45991 R _ _ s m W V q hV hW e
  refine ⟨mvpolyCoeffFinsuppDef_9 p R W e q, coeff_mem_of_submodule_lem_4 p e q V hV, aux_lem_15196 p K e q hW, ?_⟩
  intro A _ _ f x u' u x' t hx hu ht hrel
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  obtain ⟨a, ha⟩ := hu.exists_right_inv
  have key := h_step_45991 R A (optionDef_50 s m) (optionDef_147 s m) f.toRingHom (auxDef_5260 p) W
    (aeval (mvpolyCoeffDef_9 p R e) q) (wittCoeffDef_12 p u u' a fun i => t i * a) (mvpolyDef_342 p R)
    (auxDef_5937 p u u' t) (Sum.inl (none, 0))
    (fun b hb => (finsupp_le_lem_25 p b).trans (aeval_lem_61 p K e q hW b hb))
    (eval_of_witt_ring_hom_lem p f.toRingHom u u' t a ha)
  refine Eq.trans ?_ key
  rw [coeff_aeval_eq_of_ring_hom_lem]
  congr 2
  funext v
  rw [coeff_eq_of_witt_lem_14 p h_step_208 e x u' u x' t a hx ha ht hrel v.1 v.2.isLt, mul_comm]

end aux_sym_4781.aux_sym_8528
