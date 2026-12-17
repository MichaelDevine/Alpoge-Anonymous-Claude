import Proofs.WittVector.WittMvpolySubmoduleDefs5
import Proofs.WittVector.WittMvpolySubmoduleEq57
import Foundations.WittVector.WittMvpolyPolyEq

section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs5246.AuxNs3370
open MvPolynomial aux_sym_6310 aux_sym_5167.aux_sym_10678.AuxNs27 aux_sym_5167.aux_sym_10678.AuxNs27.AuxNs542

section Universal

variable (p : ℕ) [Fact p.Prime] (L : Type) [CommRing L] {s m : ℕ}

def wittMvpolyDef_15 (i : Fin s) : WittVector p (MvPolynomial (optionDef_101 s m) L) :=
  aux_sym_317 p 1 fun j : Fin m => X (Sum.inr i) ^ p ^ ((j : ℕ) + 1) * X (Sum.inl (some i, j.succ))

def wittMvpolyDef_13 : WittVector p (MvPolynomial (optionDef_101 s m) L) :=
  aux_sym_317 p (X (Sum.inl (none, 0))) fun j : Fin m => X (Sum.inl (none, j.succ))

def auxDef_8968 (i₀ : Fin s) (e' : ℕ) (aux_sym_4369 : Fin s → ℕ) (v : Fin s × Fin m) :
    MvPolynomial (optionDef_101 s m) L :=
  if v.1 = i₀ then (wittMvpolyDef_13 p L * wittMvpolyDef_15 p L i₀ ^ e').coeff ((v.2 : ℕ) + 1)
  else (wittMvpolyDef_15 p L v.1 * (wittMvpolyDef_15 p L i₀ ^ e') ^ (p ^ m - aux_sym_4369 v.1)).coeff ((v.2 : ℕ) + 1)

end Universal

section Weights

variable {σ R : Type} [CommRing R]

def mvpolyDef_95 (w : σ → ℕ) : aux_sym_6440 (MvPolynomial σ R) where
  F r := aux_sym_4555 w (2 * r)
  one := by
    show (1 : MvPolynomial σ R) ∈ aux_sym_4555 w (2 * 0)
    rw [mul_zero]
    exact (auxDef_12672 (R := R) w).one
  mul := by
    intro x y a b ha hb
    show a * b ∈ aux_sym_4555 w (2 * (x + y))
    rw [mul_add]
    exact (auxDef_12672 (R := R) w).mul ha hb

theorem iff_of_mvpoly_lem_18 (w : σ → ℕ) {r : ℤ} {P : MvPolynomial σ R} :
    P ∈ (mvpolyDef_95 (R := R) w).F r ↔ P ∈ aux_sym_4555 w (2 * r) := Iff.rfl

theorem aux_mono_lem_87 (w : σ → ℕ) : Monotone (mvpolyDef_95 (R := R) w).F := fun _ _ h =>
  aux_mono_lem_131 (R := R) w (by omega)

variable (p : ℕ) [Fact p.Prime] (L : Type) [CommRing L] {s m : ℕ}

theorem aux_lem_28659 (i : Fin s) :
    AuxNs5581 (mvpolyDef_95 (R := L) (aux_sym_1565 p (s := s) (m := m))) 0 m (wittMvpolyDef_15 p L i) := by
  intro j hj
  rw [iff_of_mvpoly_lem_18]
  rcases j with _ | j
  · simp only [wittMvpolyDef_15, aux_sym_317, WittVector.coeff_mk, Nat.cast_zero, zero_add, pow_zero, mul_one,
        mul_zero]
    exact (auxDef_12672 (R := L) _).one
  · simp only [wittMvpolyDef_15, aux_sym_317, WittVector.coeff_mk]
    rw [dif_pos (show j < m by omega)]
    refine aux_mono_lem_131 _ ?_ ((auxDef_12672 _).mul
      (aux_mem_lem_2247 (auxDef_12672 _) (mvpoly_mem_lem_32 _ (Sum.inr i)) _) (mvpoly_mem_lem_32 _ _))
    have hq : (0 : ℤ) ≤ (p : ℤ) ^ (j + 1) := by positivity
    simp only [aux_sym_1565, Sum.elim_inr, Sum.elim_inl, Fin.val_succ]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg j : (0 : ℤ) ≤ j) hq]

theorem aux_lem_25770 : aux_sym_3264 (auxDef_12672 (R := L) (aux_sym_1565 p (s := s) (m := m))) 1 m (wittMvpolyDef_13 p L) := by
  intro j hj
  rcases j with _ | j
  · simp only [wittMvpolyDef_13, aux_sym_317, WittVector.coeff_mk]
    refine aux_mono_lem_131 _ (le_of_eq ?_) (mvpoly_mem_lem_32 _ _)
    simp [aux_sym_1565]
  · simp only [wittMvpolyDef_13, aux_sym_317, WittVector.coeff_mk]
    rw [dif_pos (show j < m by omega)]
    refine aux_mono_lem_131 _ (le_of_eq ?_) (mvpoly_mem_lem_32 _ _)
    simp [aux_sym_1565]

theorem mem_of_mvpoly_lem_84 [CharP (MvPolynomial (optionDef_101 s m) L) p] (i₀ : Fin s) (e' : ℕ) (aux_sym_4369 : Fin s → ℕ)
    (v : Fin s × Fin m) :
    auxDef_8968 p L i₀ e' aux_sym_4369 v ∈ aux_sym_4555 (aux_sym_1565 p (s := s) (m := m)) ((3 * aux_sym_10461 p v : ℕ) : ℤ) := by
  have aux_sym_3668 := aux_mono_lem_87 (R := L) (aux_sym_1565 p (s := s) (m := m))
  have hε : AuxNs5581 (mvpolyDef_95 (R := L) (aux_sym_1565 p (s := s) (m := m))) 0 m (wittMvpolyDef_15 p L i₀ ^ e') :=
    AuxNs5581.pow aux_sym_3668 (aux_lem_28659 p L i₀) e'
  have hk : (v.2 : ℕ) + 1 ≤ m := v.2.isLt
  have hq : (0 : ℤ) ≤ (p : ℤ) ^ ((v.2 : ℕ) + 1) := by positivity
  have aux_sym_6589 : (0 : ℤ) ≤ ((v.2 : ℕ) : ℤ) := Nat.cast_nonneg _
  unfold auxDef_8968
  split_ifs with h
  · have h_step_20299 : aux_sym_3264 (auxDef_12672 (R := L) (aux_sym_1565 p (s := s) (m := m)))
        ((2 * ((v.2 : ℕ) + 1) : ℕ) : ℤ)
        ((v.2 : ℕ) + 1) (wittMvpolyDef_15 p L i₀ ^ e') := by
      intro j hj
      have h1 := AuxNs5581.toI aux_sym_3668 (fun j' hj' => hε j' (hj'.trans hk) :
        AuxNs5581 (mvpolyDef_95 (R := L) (aux_sym_1565 p (s := s) (m := m))) 0 ((v.2 : ℕ) + 1) _) j hj
      rw [iff_of_mvpoly_lem_18] at h1
      refine aux_mono_lem_131 _ (le_of_eq ?_) h1
      push_cast
      ring
    have hu : aux_sym_3264 (auxDef_12672 (R := L) (aux_sym_1565 p (s := s) (m := m))) 1 ((v.2 : ℕ) + 1)
        (wittMvpolyDef_13 p L) :=
      fun j hj => aux_lem_25770 p L j (hj.trans hk)
    refine aux_mono_lem_131 _ ?_ (aux_sym_3264.mul hu h_step_20299 ((v.2 : ℕ) + 1) le_rfl)
    simp only [aux_sym_10461]
    push_cast
    nlinarith [mul_nonneg aux_sym_6589 hq]
  · have h1 := AuxNs5581.mul aux_sym_3668 (aux_lem_28659 p L v.1) (AuxNs5581.pow aux_sym_3668 hε (p ^ m - aux_sym_4369 v.1))
        ((v.2 : ℕ) + 1) hk
    rw [iff_of_mvpoly_lem_18] at h1
    refine aux_mono_lem_131 _ ?_ h1
    simp only [aux_sym_10461]
    push_cast
    nlinarith [mul_nonneg aux_sym_6589 hq]

end Weights

section Lemmas

variable (p : ℕ) [Fact p.Prime]

theorem aux_lem_32331 (m : ℕ) (e : ℤ) (he : ¬ (p : ℤ) ∣ e) :
    ∃ e' : ℕ, e' * (e % (p : ℤ) ^ m).toNat % p ^ m = 1 % p ^ m := by
  have hp := (Fact.out : p.Prime)
  have aux_sym_6094 : (0 : ℤ) < (p : ℤ) ^ m := pow_pos (by exact_mod_cast hp.pos) m
  have het : (((e % (p : ℤ) ^ m).toNat : ℕ) : ℤ) = e % (p : ℤ) ^ m :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ aux_sym_6094.ne')
  have hcop : Nat.Coprime (e % (p : ℤ) ^ m).toNat (p ^ m) := by
    rcases m with _ | m
    · simp
    · apply Nat.Coprime.pow_right
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro h
      apply he
      have h1 : (p : ℤ) ∣ e % (p : ℤ) ^ (m + 1) := by rw [← het]; exact_mod_cast h
      have h2 : (p : ℤ) ∣ (p : ℤ) ^ (m + 1) := dvd_pow_self _ (Nat.succ_ne_zero m)
      have h3 : e = e % (p : ℤ) ^ (m + 1) + (p : ℤ) ^ (m + 1) * (e / (p : ℤ) ^ (m + 1)) := by
        rw [Int.emod_def]; ring
      rw [h3]
      exact dvd_add h1 (dvd_mul_of_dvd_left h2 _)
  haveI : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  refine ⟨((ZMod.unitOfCoprime _ hcop)⁻¹ : (ZMod (p ^ m))ˣ).val.val, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff']
  push_cast
  rw [ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime _ hcop, Units.inv_mul]

theorem finsupp_le_lem_17 {s m : ℕ} (i₀ : Fin s) (b : Fin s × Fin m →₀ ℕ) :
    Finsupp.weight (aux_sym_1715 p i₀) b ≤ Finsupp.weight (aux_sym_10461 p) b := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  refine Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ ?_
  unfold aux_sym_1715 aux_sym_10461
  split_ifs
  · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  · exact Nat.zero_le _

theorem finsupp_eq_lem_40 {s m : ℕ} (b : Fin s × Fin m →₀ ℕ) :
    Finsupp.weight (fun v => 3 * aux_sym_10461 p v) b = 3 * Finsupp.weight (aux_sym_10461 p) b := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem mem_of_mvpoly_ring_hom_lem_4 {σ L R : Type} [CommRing L] [CommRing R] (g : L →+* R) (w : σ → ℕ) {x : ℤ}
    {P : MvPolynomial σ L} (h : P ∈ aux_sym_4555 w x) : map g P ∈ aux_sym_4555 w x :=
  (finsupp_iff_of_mvpoly_lem_2 w).2 fun b hb => (finsupp_iff_of_mvpoly_lem_2 w).1 h b (support_map_subset g P hb)

theorem coeff_eq_of_witt_lem_31 {A : Type} [CommRing A] {m : ℕ} {a b : WittVector p A}
    (h : WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b) {k : ℕ} (hk : k ≤ m) :
    a.coeff k = b.coeff k := by
  have := congrArg (fun c => TruncatedWittVector.coeff (⟨k, by omega⟩ : Fin (m + 1)) c) h
  simpa [WittVector.coeff_truncate] using this

theorem witt_eq_of_coeff_lem_5 {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) (w : WittVector p A)
    (h0 : w.coeff 0 = x₀) (hy : ∀ j : Fin m, y j = w.coeff ((j : ℕ) + 1)) :
    WittVector.truncate (m + 1) (aux_sym_317 p x₀ y) = WittVector.truncate (m + 1) w := by
  refine TruncatedWittVector.ext fun k => ?_
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
  rcases k with ⟨_ | k, hk⟩
  · simp [aux_sym_317, h0]
  · simp only [aux_sym_317, WittVector.coeff_mk]
    rw [dif_pos (show k < m by omega), hy]

end Lemmas

end aux_sym_5167.aux_sym_10678.AuxNs5246.AuxNs3370

open MvPolynomial aux_sym_6310 aux_sym_5167.aux_sym_10678.AuxNs27 aux_sym_5167.aux_sym_10678.AuxNs27.AuxNs542 aux_sym_5167.aux_sym_10678.AuxNs5246.AuxNs3370 in
theorem aux_sym_5167.aux_sym_10678.AuxNs5246.prime_lem_25 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    aux_sym_5167.aux_sym_10678.AuxNs5246.auxDef_10530 p K := by
  intro p _ K _ _
  unfold aux_sym_5167.aux_sym_10678.AuxNs5246.auxDef_10530 aux_sym_5167.aux_sym_10678.AuxNs5246.AuxNs3370 aux_sym_5167.aux_sym_10678.AuxNs5246.wittMvpolySubmoduleDef_23
  intro h_step_208 h_step_40869 R _ _ s m W V q hqV hqW e i₀ N he h_step_23624
  obtain ⟨hc1, aux_sym_514, hc3⟩ := aux_sym_5167.aux_sym_10678.AuxNs27.aux_decl_568 p K s m R e i₀ q
  have h_step_4602 : AuxNs5760 (aux_sym_10461 p) W (wittAlgHomCoeffDef_2 p R m e i₀ q) := hc1 W hqW
  have h_step_43795 : AuxNs5760 (aux_sym_1715 p i₀) (min N W) (wittAlgHomCoeffDef_2 p R m e i₀ q) := fun b hb =>
    le_min (h_step_23624 b hb) ((finsupp_le_lem_17 p i₀ b).trans (h_step_4602 b hb))
  obtain ⟨aux_sym_4369, het⟩ : ∃ aux_sym_4369 : Fin s → ℕ, ∀ i, aux_sym_4369 i = (e i % (p : ℤ) ^ m).toNat := ⟨_, fun _ => rfl⟩
  obtain ⟨e', aux_sym_7719⟩ := aux_lem_32331 p m (e i₀) he
  rw [← het] at aux_sym_7719
  haveI : CharP (MvPolynomial (optionDef_101 s m) K) p :=
    charP_of_injective_algebraMap (algebraMap K _).injective p
  obtain ⟨G, hG⟩ : ∃ G : Fin s × Fin m → MvPolynomial (optionDef_101 s m) R,
      ∀ v, G v = map (algebraMap K R) (auxDef_8968 p K i₀ e' aux_sym_4369 v) := ⟨_, fun _ => rfl⟩
  refine ⟨∑ b ∈ (wittAlgHomCoeffDef_2 p R m e i₀ q).support, C ((wittAlgHomCoeffDef_2 p R m e i₀ q).coeff b) *
      X (Sum.inl (none, 0) : optionDef_101 s m) ^ (min N W - Finsupp.weight (aux_sym_1715 p i₀) b) *
        ∏ v ∈ b.support, G v ^ b v, ?_, ?_, ?_⟩
  · intro a
    rw [coeff_sum]
    refine Submodule.sum_mem _ fun b _ => ?_
    have h_step_12338 : C ((wittAlgHomCoeffDef_2 p R m e i₀ q).coeff b) *
        X (Sum.inl (none, 0) : optionDef_101 s m) ^ (min N W - Finsupp.weight (aux_sym_1715 p i₀) b) *
          ∏ v ∈ b.support, G v ^ b v =
        C ((wittAlgHomCoeffDef_2 p R m e i₀ q).coeff b) * map (algebraMap K R)
          (X (Sum.inl (none, 0) : optionDef_101 s m) ^ (min N W - Finsupp.weight (aux_sym_1715 p i₀) b) *
            ∏ v ∈ b.support, auxDef_8968 p K i₀ e' aux_sym_4369 v ^ b v) := by
      simp only [hG, map_mul, map_pow, map_X, map_prod, mul_assoc]
    rw [h_step_12338, coeff_C_mul, coeff_map, mul_comm ((wittAlgHomCoeffDef_2 p R m e i₀ q).coeff b), ← Algebra.smul_def]
    exact V.smul_mem _ (aux_sym_514 V hqV b)
  · rw [← iff_of_mvpoly_lem_4]
    refine AddSubgroup.sum_mem _ fun b hb => ?_
    have h_step_40784 : ∀ v, G v ∈ aux_sym_4555 (aux_sym_1565 p (s := s) (m := m)) ((3 * aux_sym_10461 p v : ℕ) : ℤ) :=
        fun v => by
      rw [hG]
      exact mem_of_mvpoly_ring_hom_lem_4 (algebraMap K R) _ (mem_of_mvpoly_lem_84 p K i₀ e' aux_sym_4369 v)
    have aux_sym_8200 := finsupp_prod_mem_of_mvpoly_lem_3 (fun v => 3 * aux_sym_10461 p v) (aux_sym_1565 p (s := s) (m := m)) G h_step_40784 b
    have hX := aux_mem_lem_2247 (auxDef_12672 (R := R) (aux_sym_1565 p (s := s) (m := m)))
      (mvpoly_mem_lem_32 (R := R) (aux_sym_1565 p (s := s) (m := m)) (Sum.inl (none, 0)))
      (min N W - Finsupp.weight (aux_sym_1715 p i₀) b)
    have h := (auxDef_12672 (R := R) _).mul ((auxDef_12672 (R := R) _).mul
      (aux_mem_lem_2065 (aux_sym_1565 p (s := s) (m := m)) ((wittAlgHomCoeffDef_2 p R m e i₀ q).coeff b)) hX) aux_sym_8200
    refine aux_mono_lem_131 _ ?_ h
    have h2 := h_step_4602 b hb
    have h3 : min N W - Finsupp.weight (aux_sym_1715 p i₀) b ≤ W := (Nat.sub_le _ _).trans (min_le_right _ _)
    have h4 : aux_sym_1565 p (s := s) (m := m) (Sum.inl (none, 0)) = 1 := by simp [aux_sym_1565]
    rw [finsupp_eq_lem_40 p b, h4]
    push_cast
    omega
  · intro A _ _ f x u' u x' t hx hu ht hxu
    rcases subsingleton_or_nontrivial A with hA | hA
    · exact Subsingleton.elim _ _
    haveI : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
    obtain ⟨a, ha⟩ := hu.exists_right_inv
    have aux_sym_799 : ∀ i, t i * (u' i).coeff 0 = 1 := fun i => by simpa using ht i
    have aux_sym_6094 : (0 : ℤ) < (p : ℤ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
    have hlt : ∀ i, aux_sym_4369 i < p ^ m := fun i => by
      have h1 := Int.emod_lt_of_pos (e i) aux_sym_6094
      have h2 := Int.emod_nonneg (e i) aux_sym_6094.ne'
      have h3 : ((aux_sym_4369 i : ℕ) : ℤ) < ((p ^ m : ℕ) : ℤ) := by
        rw [het i, Int.toNat_of_nonneg h2]
        push_cast
        exact h1
      exact_mod_cast h3
    obtain ⟨φ, hφ⟩ : ∃ φ : MvPolynomial (optionDef_101 s m) K →+* A,
        φ = eval₂Hom (f.toRingHom.comp (algebraMap K R)) (wittCoeffDef_9 p u u' t) := ⟨_, rfl⟩
    obtain ⟨n, hn⟩ : ∃ n : Fin s → WittVector p A,
        ∀ i, n i = WittVector.teichmuller p (t i) * u' i := ⟨_, fun _ => rfl⟩
    have aux_sym_1930 : ∀ i, (n i).coeff 0 = 1 := fun i => by
      rw [hn, witt_coeff_eq_lem_31, pow_zero, pow_one, aux_sym_799]
    have hε0 : (n i₀ ^ e').coeff 0 = 1 := by rw [WittMvpolyNs24.aux_sym_1579, aux_sym_1930, one_pow]
    have h_step_23455 : (WittVector.teichmuller p a * u).coeff 0 = 1 := by
      rw [witt_coeff_eq_lem_31, pow_zero, pow_one, mul_comm, ha]
    have h_step_18726 : wittCoeffDef_9 p (m := m) u u' t (Sum.inl (none, 0)) = u.coeff 0 := by simp [wittCoeffDef_9]
    have h_step_73 : WittVector.truncate (m + 1) (WittVector.map φ (wittMvpolyDef_13 p K (s := s) (m := m))) =
        WittVector.truncate (m + 1) u := by
      simp only [wittMvpolyDef_13, witt_eq_of_ring_hom_lem_8]
      refine witt_eq_of_coeff_lem_5 p _ _ u ?_ fun j => ?_
      · rw [hφ]; simp [wittCoeffDef_9]
      · rw [hφ]; simp [wittCoeffDef_9]
    have h_step_30236 : ∀ i, WittVector.truncate (m + 1) (WittVector.map φ (wittMvpolyDef_15 p K (m := m) i)) =
        WittVector.truncate (m + 1) (n i) := fun i => by
      simp only [wittMvpolyDef_15, witt_eq_of_ring_hom_lem_8]
      refine witt_eq_of_coeff_lem_5 p _ _ (n i) ?_ fun j => ?_
      · rw [aux_sym_1930, map_one]
      · rw [hn, witt_coeff_eq_lem_31, hφ]; simp [wittCoeffDef_9]
    have h_step_26864 : ∀ v : Fin s × Fin m, φ (auxDef_8968 p K i₀ e' aux_sym_4369 v) =
        if v.1 = i₀ then (u * n i₀ ^ e').coeff ((v.2 : ℕ) + 1)
        else (n v.1 * (n i₀ ^ e') ^ (p ^ m - aux_sym_4369 v.1)).coeff ((v.2 : ℕ) + 1) := fun v => by
      have hk : (v.2 : ℕ) + 1 ≤ m := v.2.isLt
      unfold auxDef_8968
      split_ifs with h
      · rw [← WittVector.map_coeff]
        refine coeff_eq_of_witt_lem_31 p ?_ hk
        simp only [map_mul, map_pow, h_step_73, h_step_30236]
      · rw [← WittVector.map_coeff]
        refine coeff_eq_of_witt_lem_31 p ?_ hk
        simp only [map_mul, map_pow, h_step_30236]
    obtain ⟨y, hy⟩ : ∃ y : Fin s × Fin m → A, ∀ v, y v =
        if v.1 = i₀ then a ^ p ^ ((v.2 : ℕ) + 1) * φ (auxDef_8968 p K i₀ e' aux_sym_4369 v)
        else φ (auxDef_8968 p K i₀ e' aux_sym_4369 v) := ⟨_, fun _ => rfl⟩
    have h_step_22868 : ∀ v, eval₂ f.toRingHom (wittCoeffDef_9 p u u' t) (G v) = φ (auxDef_8968 p K i₀ e' aux_sym_4369 v) :=
        fun v => by
      rw [hG, hφ, eval₂_map, coe_eval₂Hom]
    have h_step_17485 : ∀ v, wittCoeffDef_9 p (m := m) u u' t (Sum.inl (none, 0)) ^ aux_sym_1715 p i₀ v * y v =
        eval₂ f.toRingHom (wittCoeffDef_9 p u u' t) (G v) := fun v => by
      rw [h_step_22868, h_step_18726, hy]
      by_cases h : v.1 = i₀
      · rw [if_pos h, aux_sym_1715, if_pos h, ← mul_assoc, ← mul_pow, ha, one_pow, one_mul]
      · rw [if_neg h, aux_sym_1715, if_neg h, pow_zero, one_mul]
    have hH := h_step_40869 R A (Fin s × Fin m) (optionDef_101 s m) f.toRingHom (aux_sym_1715 p i₀) (min N W)
      (wittAlgHomCoeffDef_2 p R m e i₀ q) y G (wittCoeffDef_9 p u u' t) (Sum.inl (none, 0)) h_step_43795 h_step_17485
    rw [h_step_18726] at hH
    rw [← hH, hc3 A f.toRingHom y]
    refine congrArg (fun c => u.coeff 0 ^ min N W * c)
        (congrArg (fun g => eval₂ f.toRingHom g q) (funext fun v => ?_))
    obtain ⟨i, j⟩ := v
    have hk : (j : ℕ) + 1 ≤ m := j.isLt
    have hV0 : WittVector.truncate (m + 1) (aux_sym_317 p 1 fun j' => y (i₀, j')) =
        WittVector.truncate (m + 1) (WittVector.teichmuller p a * u * n i₀ ^ e') := by
      refine witt_eq_of_coeff_lem_5 p _ _ _ ?_ fun j' => ?_
      · rw [WittVector.mul_coeff_zero, h_step_23455, hε0, one_mul]
      · show y (i₀, j') = _
        rw [hy, if_pos rfl, h_step_26864, if_pos rfl, mul_assoc, witt_coeff_eq_lem_31]
    have h_step_1174 : ∀ i', i' ≠ i₀ → WittVector.truncate (m + 1) (aux_sym_317 p 1 fun j' => y (i', j')) =
        WittVector.truncate (m + 1) (n i' * (n i₀ ^ e') ^ (p ^ m - aux_sym_4369 i')) := fun i' hi' => by
      refine witt_eq_of_coeff_lem_5 p _ _ _ ?_ fun j' => ?_
      · rw [WittVector.mul_coeff_zero, aux_sym_1930, WittMvpolyNs24.aux_sym_1579, hε0, one_pow, one_mul]
      · show y (i', j') = _
        rw [hy, if_neg hi', h_step_26864, if_neg hi']
    rw [← het i]
    have hT : WittVector.truncate (m + 1) ((aux_sym_317 p 1 fun j' => y (i₀, j')) ^ aux_sym_4369 i *
          (if i = i₀ then 1 else aux_sym_317 p 1 fun j' => y (i, j'))) =
        WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ aux_sym_4369 i * n i) := by
      by_cases hi : i = i₀
      · rw [if_pos hi, hi, mul_one]
        calc WittVector.truncate (m + 1) ((aux_sym_317 p 1 fun j' => y (i₀, j')) ^ aux_sym_4369 i₀)
            = WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ aux_sym_4369 i₀) *
                WittVector.truncate (m + 1) (n i₀ ^ (e' * aux_sym_4369 i₀)) := by
              rw [map_pow, hV0, ← map_pow, mul_pow (WittVector.teichmuller p a * u), ← pow_mul,
                  map_mul]
          _ = WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ aux_sym_4369 i₀) *
                WittVector.truncate (m + 1) (n i₀) := by
              rw [WittMvpolyNs24.witt_eq_of_coeff_lem_4 (aux_sym_1930 i₀) (e' * aux_sym_4369 i₀), aux_sym_7719,
                  ← WittMvpolyNs24.witt_eq_of_coeff_lem_4 (aux_sym_1930 i₀) 1,
                pow_one]
          _ = _ := (map_mul _ _ _).symm
      · rw [if_neg hi]
        have hP : p ^ m = aux_sym_4369 i + (p ^ m - aux_sym_4369 i) := (Nat.add_sub_cancel' (hlt i).le).symm
        calc WittVector.truncate (m + 1)
              ((aux_sym_317 p 1 fun j' => y (i₀, j')) ^ aux_sym_4369 i * aux_sym_317 p 1 fun j' => y (i, j'))
            = WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u * n i₀ ^ e') ^ aux_sym_4369 i *
                (n i * (n i₀ ^ e') ^ (p ^ m - aux_sym_4369 i))) := by
              simp only [map_mul, map_pow, hV0, h_step_1174 i hi]
          _ = WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ aux_sym_4369 i * n i *
                (n i₀ ^ e') ^ (aux_sym_4369 i + (p ^ m - aux_sym_4369 i))) := by
              congr 1
              ring
          _ = _ := by
              rw [← hP, map_mul (WittVector.truncate (m + 1))
                  ((WittVector.teichmuller p a * u) ^ aux_sym_4369 i * n i),
                witt_eq_of_coeff_lem_2 hε0, mul_one]
    have hN := h_step_208 A m (e i) (x i) u (u' i) (x' i) a (hx i) ha (hxu i)
    rw [← het i] at hN
    have hc : (x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat) * (u' i).coeff 0 = 1 := by
      have h0 := hN 0 (Nat.zero_le _)
      rw [witt_coeff_eq_lem_31, WittVector.mul_coeff_zero, witt_coeff_eq_lem_31, WittMvpolyNs24.aux_sym_1579,
          h_step_23455] at h0
      simp only [pow_zero, pow_one, one_pow, one_mul] at h0
      rw [← h0, mul_comm, hx i]
    have hct : x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat = t i := by
      linear_combination (-(x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat)) * aux_sym_799 i + t i * hc
    calc (x i).coeff ((j : ℕ) + 1) * x' i ^ p ^ ((j : ℕ) + 1)
        = (WittVector.teichmuller p (x' i) * x i).coeff ((j : ℕ) + 1) := by
          rw [witt_coeff_eq_lem_31, mul_comm]
      _ = ((WittVector.teichmuller p a * u) ^ aux_sym_4369 i * n i).coeff ((j : ℕ) + 1) := by
          rw [hN ((j : ℕ) + 1) hk, hct, ← hn]
      _ = _ := (coeff_eq_of_witt_lem_31 p hT hk).symm
