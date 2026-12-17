import Proofs.WittVector.WittMvpolySubmoduleDefs3
import Foundations.WittVector.WittMvpolyPolyEq
import Proofs.WittVector.WittMvpolySubmoduleEq44

noncomputable section

namespace aux_sym_4781.aux_sym_8528

open MvPolynomial aux_sym_6310 aux_sym_4249.AuxNs4096.aux_sym_9450

section Helpers

variable {p : ℕ} [Fact p.Prime]

private theorem witt_eq_of_ring_hom_lem_5 {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) {m : ℕ}
    (x₀ : A) (y : Fin m → A) :
    WittVector.map g (wittDef p x₀ y) = wittDef p (g x₀) (fun j => g (y j)) := by
  ext (_ | j)
  · simp [wittDef]
  · simp only [WittVector.map_coeff, wittDef, WittVector.coeff_mk]
    split_ifs <;> simp

private theorem coeff_eq_of_witt_lem_43 {A : Type} [CommRing A] {m : ℕ} {a b : WittVector p A}
    (h : WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b) {k : ℕ} (hk : k ≤ m) :
    a.coeff k = b.coeff k := by
  simpa [WittVector.coeff_truncate] using
    congrArg (TruncatedWittVector.coeff (⟨k, by omega⟩ : Fin (m + 1))) h

private theorem witt_eq_of_coeff_lem_12 {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A)
    (w : WittVector p A) (h0 : w.coeff 0 = x₀) (hy : ∀ j : Fin m, y j = w.coeff (j + 1)) :
    WittVector.truncate (m + 1) (wittDef p x₀ y) = WittVector.truncate (m + 1) w := by
  refine TruncatedWittVector.ext fun ⟨k, hk⟩ => ?_
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
  rcases k with _ | k
  · simp [wittDef, h0]
  · simp [wittDef, show k < m by omega, hy]

variable (p)

private theorem aux_eq_lem_11284 (m : ℕ) {e : ℤ} (he : ¬ (p : ℤ) ∣ e) :
    ∃ e' : ℕ, e' * (e % (p : ℤ) ^ m).toNat % p ^ m = 1 % p ^ m := by
  have aux_sym_6094 : (0 : ℤ) < (p : ℤ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  have hcop : Nat.Coprime (e % (p : ℤ) ^ m).toNat (p ^ m) := by
    rw [← Nat.isCoprime_iff_coprime, Int.toNat_of_nonneg (Int.emod_nonneg _ aux_sym_6094.ne'),
      Int.isCoprime_iff_gcd_eq_one, Nat.cast_pow, Int.gcd_emod, ← Int.isCoprime_iff_gcd_eq_one]
    exact ((Nat.prime_iff_prime_int.mp Fact.out).coprime_iff_not_dvd.2 he).pow_left.symm
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  refine ⟨((ZMod.unitOfCoprime _ hcop)⁻¹ : (ZMod (p ^ m))ˣ).val.val, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_mul, ZMod.natCast_zmod_val,
    ← ZMod.coe_unitOfCoprime _ hcop, Units.inv_mul, Nat.cast_one]

variable (L : Type) [CommRing L] {s m : ℕ}

private def wittMvpolyDef_8 (i : Fin s) : WittVector p (MvPolynomial (optionDef_147 s m) L) :=
  wittDef p 1 fun j : Fin m =>
    X (Sum.inr i) ^ p ^ (j + 1 : ℕ) * X (Sum.inl (some i, j.succ))

private def wittMvpolyDef_14 : WittVector p (MvPolynomial (optionDef_147 s m) L) :=
  wittDef p (X (Sum.inl (none, 0))) fun j : Fin m => X (Sum.inl (none, j.succ))

private def aux_sym_3112 (i₀ : Fin s) (e' : ℕ) (aux_sym_4369 : Fin s → ℕ) (v : Fin s × Fin m) :
    MvPolynomial (optionDef_147 s m) L :=
  if v.1 = i₀ then (wittMvpolyDef_14 p L * wittMvpolyDef_8 p L i₀ ^ e').coeff (v.2 + 1)
  else
    (wittMvpolyDef_8 p L v.1 * (wittMvpolyDef_8 p L i₀ ^ e') ^ (p ^ m - aux_sym_4369 v.1)).coeff (v.2 + 1)

end Helpers

section Weights


variable {σ R : Type} [CommRing R]

private def mvpolyDef_177 (w : σ → ℕ) : aux_sym_6440 (MvPolynomial σ R) where
  F r := auxDef_8765 w (2 * r)
  one := by
    rw [mul_zero]
    exact (mvpolyFinsetDef (R := R) w).one
  mul {x y _ _} ha hb := by
    change _ ∈ auxDef_8765 w (2 * (x + y))
    rw [mul_add]
    exact (mvpolyFinsetDef (R := R) w).mul ha hb

private theorem aux_mono_lem_19 (w : σ → ℕ) :
    Monotone (mvpolyDef_177 (R := R) w).F := fun _ _ h =>
  aux_mono_lem_91 (R := R) w (by omega)

private theorem mem_of_mvpoly_ring_hom_lem_4 {L : Type} [CommRing L] (g : L →+* R) (w : σ → ℕ) {x : ℤ}
    {P : MvPolynomial σ L} (h : P ∈ auxDef_8765 w x) : map g P ∈ auxDef_8765 w x :=
  (finsupp_iff_of_mvpoly_lem w).2 fun b hb => (finsupp_iff_of_mvpoly_lem w).1 h b (support_map_subset g P hb)

variable (p : ℕ) [Fact p.Prime] (L : Type) [CommRing L] {s m : ℕ}

omit [Fact p.Prime] in
private theorem aux_lem_27979 (i : Fin s) :
    AuxNs5581 (mvpolyDef_177 (R := L) (aux_sym_1565 p (s := s) (m := m))) 0 m
      (wittMvpolyDef_8 p L i) := by
  rintro (_ | j) hj
  · simp only [wittMvpolyDef_8, wittDef, WittVector.coeff_mk]
    exact (mvpolyFinsetDef (R := L) _).one
  · simp only [wittMvpolyDef_8, wittDef, WittVector.coeff_mk, show j < m by omega,
      dite_true]
    refine aux_mono_lem_91 _ ?_ ((mvpolyFinsetDef _).mul
      (aux_sym_4781.aux_mem_lem_2247 (mvpolyFinsetDef _) (mvpoly_mem_lem_4 _ (Sum.inr i)) _) (mvpoly_mem_lem_4 _ _))
    have hq : (0 : ℤ) ≤ (p : ℤ) ^ (j + 1) := by positivity
    simp only [aux_sym_1565, Sum.elim_inr, Sum.elim_inl, Fin.val_succ]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg j : (0 : ℤ) ≤ j) hq]

omit [Fact p.Prime] in
private theorem aux_lem_29708 :
    aux_sym_3264 (mvpolyFinsetDef (R := L) (aux_sym_1565 p (s := s) (m := m))) 1 m (wittMvpolyDef_14 p L) := by
  rintro (_ | j) hj <;>
  · simp only [wittMvpolyDef_14, wittDef, WittVector.coeff_mk]
    try simp only [show j < m by omega, dite_true]
    exact aux_mono_lem_91 _ (le_of_eq (by simp [aux_sym_1565])) (mvpoly_mem_lem_4 _ _)

private theorem mem_of_mvpoly_lem_77 [CharP (MvPolynomial (optionDef_147 s m) L) p] (i₀ : Fin s) (e' : ℕ)
    (aux_sym_4369 : Fin s → ℕ) (v : Fin s × Fin m) :
    aux_sym_3112 p L i₀ e' aux_sym_4369 v ∈
      auxDef_8765 (aux_sym_1565 p (s := s) (m := m)) (3 * auxDef_1566 p v : ℕ) := by
  have hmono := aux_mono_lem_19 (R := L) (aux_sym_1565 p (s := s) (m := m))
  have hε := AuxNs5581.pow hmono (aux_lem_27979 p L i₀) e'
  have hk : (v.2 : ℕ) + 1 ≤ m := v.2.isLt
  have hq : (0 : ℤ) ≤ (p : ℤ) ^ ((v.2 : ℕ) + 1) := by positivity
  have aux_sym_6589 : (0 : ℤ) ≤ ((v.2 : ℕ) : ℤ) := Nat.cast_nonneg _
  unfold aux_sym_3112
  split_ifs
  · have h_step_20299 : aux_sym_3264 (mvpolyFinsetDef (R := L) (aux_sym_1565 p (s := s) (m := m))) (2 * ((v.2 : ℕ) + 1))
        ((v.2 : ℕ) + 1) (wittMvpolyDef_8 p L i₀ ^ e') := fun j hj => by
      have h1 := AuxNs5581.toI hmono (fun j' hj' => hε j' (hj'.trans hk) :
        AuxNs5581 (mvpolyDef_177 (R := L) (aux_sym_1565 p (s := s) (m := m))) 0 ((v.2 : ℕ) + 1)
          _) j hj
      exact aux_mono_lem_91 _ (le_of_eq (by push_cast; ring)) h1
    refine aux_mono_lem_91 _ ?_ (aux_sym_3264.mul
        (fun j hj => aux_lem_29708 p L j (hj.trans hk)) h_step_20299
      ((v.2 : ℕ) + 1) le_rfl)
    simp only [auxDef_1566]
    push_cast
    nlinarith [mul_nonneg aux_sym_6589 hq]
  · have h1 := AuxNs5581.mul hmono (aux_lem_27979 p L v.1)
      (AuxNs5581.pow hmono hε (p ^ m - aux_sym_4369 v.1)) ((v.2 : ℕ) + 1) hk
    refine aux_mono_lem_91 _ ?_ h1
    simp only [auxDef_1566]
    push_cast
    nlinarith [mul_nonneg aux_sym_6589 hq]

end Weights

theorem prime_lem_25 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    auxDef_10530 p K := by
  intro p _ K _ _ h_step_208 h_step_40869 R _ _ s m W V q hqV hqW e i₀ N he h_step_23624
  have h_step_206 := AuxNs3761.witt_submodule_eq_of_prime_lem p K s m R e i₀ q
  have h_step_4602 : AuxNs5760 (auxDef_1566 p) W (aux_decl_568 p R m e i₀ q) := h_step_206.1 W hqW
  have h_step_8959 : ∀ b, (aux_decl_568 p R m e i₀ q).coeff b ∈ V := h_step_206.2.1 V hqV
  have h_step_43795 : AuxNs5760 (auxDef_4189 p i₀) (min N W) (aux_decl_568 p R m e i₀ q) := fun b hb => by
    refine le_min (h_step_23624 b hb) (le_trans ?_ (h_step_4602 b hb))
    simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
    refine Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ ?_
    unfold auxDef_4189 auxDef_1566
    split_ifs
    exacts [Nat.le_mul_of_pos_left _ (Nat.succ_pos _), Nat.zero_le _]
  set aux_sym_4369 : Fin s → ℕ := fun i => (e i % (p : ℤ) ^ m).toNat with het
  obtain ⟨e', aux_sym_7719⟩ := aux_eq_lem_11284 p m he
  have : CharP (MvPolynomial (optionDef_147 s m) K) p :=
    charP_of_injective_algebraMap (algebraMap K _).injective p
  set G : Fin s × Fin m → MvPolynomial (optionDef_147 s m) R :=
    fun v => map (algebraMap K R) (aux_sym_3112 p K i₀ e' aux_sym_4369 v) with hG
  refine ⟨∑ b ∈ (aux_decl_568 p R m e i₀ q).support, C ((aux_decl_568 p R m e i₀ q).coeff b) *
      X (Sum.inl (none, 0) : optionDef_147 s m) ^ (min N W - Finsupp.weight (auxDef_4189 p i₀) b) *
        ∏ v ∈ b.support, G v ^ b v, fun a => ?_, ?_, ?_⟩
  ·
    rw [coeff_sum]
    refine Submodule.sum_mem _ fun b _ => ?_
    have h_step_12338 : C ((aux_decl_568 p R m e i₀ q).coeff b) *
        X (Sum.inl (none, 0) : optionDef_147 s m) ^ (min N W - Finsupp.weight (auxDef_4189 p i₀) b) *
          ∏ v ∈ b.support, G v ^ b v =
        C ((aux_decl_568 p R m e i₀ q).coeff b) * map (algebraMap K R)
          (X (Sum.inl (none, 0)) ^ (min N W - Finsupp.weight (auxDef_4189 p i₀) b) *
            ∏ v ∈ b.support, aux_sym_3112 p K i₀ e' aux_sym_4369 v ^ b v) := by
      simp only [hG, map_mul, map_pow, map_X, map_prod, mul_assoc]
    rw [h_step_12338, coeff_C_mul, coeff_map, mul_comm, ← Algebra.smul_def]
    exact V.smul_mem _ (h_step_8959 b)
  ·
    rw [← iff_of_mvpoly_lem_7]
    refine AddSubgroup.sum_mem _ fun b hb => ?_
    have aux_sym_8200 := finsupp_prod_mem_of_mvpoly_lem (fun v => 3 * auxDef_1566 p v) (aux_sym_1565 p) G
      (fun v => mem_of_mvpoly_ring_hom_lem_4 _ _ (mem_of_mvpoly_lem_77 p K i₀ e' aux_sym_4369 v)) b
    have hX := aux_sym_4781.aux_mem_lem_2247 (mvpolyFinsetDef (R := R) (aux_sym_1565 p))
      (mvpoly_mem_lem_4 (R := R) (aux_sym_1565 p (s := s) (m := m)) (Sum.inl (none, 0)))
      (min N W - Finsupp.weight (auxDef_4189 p i₀) b)
    refine aux_mono_lem_91 _ ?_ ((mvpolyFinsetDef _).mul ((mvpolyFinsetDef _).mul
      (aux_mem_lem_1647 _ ((aux_decl_568 p R m e i₀ q).coeff b)) hX) aux_sym_8200)
    have h2 := h_step_4602 b hb
    have h3 : min N W - Finsupp.weight (auxDef_4189 p i₀) b ≤ W :=
      (Nat.sub_le _ _).trans (min_le_right _ _)
    have hw : Finsupp.weight (fun v => 3 * auxDef_1566 p v) b =
        3 * Finsupp.weight (auxDef_1566 p) b := by
      simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [hw, show aux_sym_1565 p (Sum.inl (none, 0) : optionDef_147 s m) = 1 by simp [aux_sym_1565]]
    push_cast
    omega
  ·
    intro A _ _ f x u' u x' t hx hu ht hxu
    rcases subsingleton_or_nontrivial A with hA | hA
    · exact Subsingleton.elim _ _
    have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
    obtain ⟨a, ha⟩ := hu.exists_right_inv
    have aux_sym_799 : ∀ i, t i * (u' i).coeff 0 = 1 := fun i => by simpa using ht i
    have aux_sym_6094 : (0 : ℤ) < (p : ℤ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
    have hlt : ∀ i, aux_sym_4369 i < p ^ m := fun i => by
      have h1 := Int.emod_lt_of_pos (e i) aux_sym_6094
      have h2 := Int.emod_nonneg (e i) aux_sym_6094.ne'
      zify [h2]
      simpa [het, Int.toNat_of_nonneg h2] using h1
    set φ : MvPolynomial (optionDef_147 s m) K →+* A :=
      eval₂Hom (f.toRingHom.comp (algebraMap K R)) (auxDef_5937 p u u' t) with hφ
    set n : Fin s → WittVector p A := fun i => WittVector.teichmuller p (t i) * u' i with hn
    have aux_sym_1930 : ∀ i, (n i).coeff 0 = 1 := fun i => by
      rw [hn, witt_coeff_eq_lem_31, pow_zero, pow_one, aux_sym_799]
    have hε0 : (n i₀ ^ e').coeff 0 = 1 := by rw [WittMvpolyNs24.aux_sym_1579, aux_sym_1930, one_pow]
    have h_step_23455 : (WittVector.teichmuller p a * u).coeff 0 = 1 := by
      rw [witt_coeff_eq_lem_31, pow_zero, pow_one, mul_comm, ha]
    have h_step_18726 : auxDef_5937 p (m := m) u u' t (Sum.inl (none, 0)) = u.coeff 0 := by simp [auxDef_5937]
    have h_step_73 : WittVector.truncate (m + 1) (WittVector.map φ (wittMvpolyDef_14 p K)) =
        WittVector.truncate (m + 1) u := by
      simp only [wittMvpolyDef_14, witt_eq_of_ring_hom_lem_5]
      exact witt_eq_of_coeff_lem_12 _ _ u (by simp [hφ, auxDef_5937]) fun j => by
        simp [hφ, auxDef_5937]
    have h_step_30236 : ∀ i, WittVector.truncate (m + 1)
        (WittVector.map φ (wittMvpolyDef_8 p K i)) = WittVector.truncate (m + 1) (n i) :=
      fun i => by
      simp only [wittMvpolyDef_8, witt_eq_of_ring_hom_lem_5]
      refine witt_eq_of_coeff_lem_12 _ _ (n i) (by rw [aux_sym_1930, map_one]) fun j => ?_
      rw [hn, witt_coeff_eq_lem_31]
      simp [hφ, auxDef_5937]
    have h_step_26864 : ∀ v : Fin s × Fin m, φ (aux_sym_3112 p K i₀ e' aux_sym_4369 v) =
        if v.1 = i₀ then (u * n i₀ ^ e').coeff (v.2 + 1)
        else (n v.1 * (n i₀ ^ e') ^ (p ^ m - aux_sym_4369 v.1)).coeff (v.2 + 1) := fun v => by
      unfold aux_sym_3112
      split_ifs <;>
      · rw [← WittVector.map_coeff]
        refine coeff_eq_of_witt_lem_43 ?_ v.2.isLt
        simp only [map_mul, map_pow, h_step_73, h_step_30236]
    set y : Fin s × Fin m → A := fun v =>
      if v.1 = i₀ then a ^ p ^ (v.2 + 1 : ℕ) * φ (aux_sym_3112 p K i₀ e' aux_sym_4369 v)
      else φ (aux_sym_3112 p K i₀ e' aux_sym_4369 v) with hy
    have h_step_17485 : ∀ v, auxDef_5937 p (m := m) u u' t (Sum.inl (none, 0)) ^ auxDef_4189 p i₀ v * y v =
        eval₂ f.toRingHom (auxDef_5937 p u u' t) (G v) := fun v => by
      simp only [hG, hy, h_step_18726, eval₂_map]
      by_cases h : v.1 = i₀
      · simp only [h, ↓reduceIte, auxDef_4189, ← mul_assoc, ← mul_pow, ha, one_pow, one_mul]
        rfl
      · simp only [h, ↓reduceIte, auxDef_4189, pow_zero, one_mul]
        rfl
    have hH := h_step_40869 R A (Fin s × Fin m) (optionDef_147 s m) f.toRingHom (auxDef_4189 p i₀) (min N W)
      (aux_decl_568 p R m e i₀ q) y G (auxDef_5937 p u u' t) (Sum.inl (none, 0)) h_step_43795 h_step_17485
    rw [h_step_18726] at hH
    have h_step_28004 : eval₂ f.toRingHom y (aux_decl_568 p R m e i₀ q) = _ :=
      h_step_206.2.2 A f.toRingHom y
    rw [← hH, h_step_28004]
    congr 2
    funext ⟨i, j⟩
    have hk : (j : ℕ) + 1 ≤ m := j.isLt
    have hV0 : WittVector.truncate (m + 1) (wittDef p 1 fun j' => y (i₀, j')) =
        WittVector.truncate (m + 1) (WittVector.teichmuller p a * u * n i₀ ^ e') := by
      refine witt_eq_of_coeff_lem_12 _ _ _ ?_ fun j' => ?_
      · rw [WittVector.mul_coeff_zero, h_step_23455, hε0, one_mul]
      · simp only [hy, h_step_26864, ↓reduceIte, mul_assoc, witt_coeff_eq_lem_31]
    have h_step_1174 : ∀ i' ≠ i₀,
        WittVector.truncate (m + 1) (wittDef p 1 fun j' => y (i', j')) =
          WittVector.truncate (m + 1) (n i' * (n i₀ ^ e') ^ (p ^ m - aux_sym_4369 i')) := fun i' hi' => by
      refine witt_eq_of_coeff_lem_12 _ _ _ ?_ fun j' => ?_
      · rw [WittVector.mul_coeff_zero, aux_sym_1930, WittMvpolyNs24.aux_sym_1579, hε0, one_pow, one_mul]
      · simp only [hy, h_step_26864, hi', ↓reduceIte]
    have hT : WittVector.truncate (m + 1) ((wittDef p 1 fun j' => y (i₀, j')) ^ aux_sym_4369 i *
          (if i = i₀ then 1 else wittDef p 1 fun j' => y (i, j'))) =
        WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ aux_sym_4369 i * n i) := by
      by_cases hi : i = i₀
      · subst hi
        simp only [↓reduceIte, mul_one]
        rw [map_pow, hV0, ← map_pow, mul_pow, ← pow_mul, map_mul,
          map_mul, WittMvpolyNs24.witt_eq_of_coeff_lem_4 (aux_sym_1930 i) (e' * aux_sym_4369 i), aux_sym_7719,
          ← WittMvpolyNs24.witt_eq_of_coeff_lem_4 (aux_sym_1930 i) 1, pow_one]
      · simp only [hi, ↓reduceIte]
        rw [map_mul, map_pow, hV0, h_step_1174 i hi, ← map_pow, ← map_mul]
        calc WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u * n i₀ ^ e') ^ aux_sym_4369 i *
              (n i * (n i₀ ^ e') ^ (p ^ m - aux_sym_4369 i)))
            = WittVector.truncate (m + 1) ((WittVector.teichmuller p a * u) ^ aux_sym_4369 i * n i *
                (n i₀ ^ e') ^ p ^ m) := by
              conv_rhs => rw [← Nat.add_sub_cancel' (hlt i).le, pow_add]
              ring
          _ = _ := by rw [map_mul _ (_ * n i), witt_eq_of_coeff_lem_2 hε0, mul_one]
    have hN := h_step_208 A m (e i) (x i) u (u' i) (x' i) a (hx i) ha (hxu i)
    have hct : x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat = t i := by
      have h0 := hN 0 (Nat.zero_le _)
      rw [witt_coeff_eq_lem_31, WittVector.mul_coeff_zero, witt_coeff_eq_lem_31, WittMvpolyNs24.aux_sym_1579, h_step_23455]
        at h0
      simp only [pow_zero, pow_one, one_pow, one_mul] at h0
      have hc : (x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat) * (u' i).coeff 0 = 1 := by
        rw [← h0, mul_comm, hx i]
      linear_combination (-(x' i * u.coeff 0 ^ (e i).toNat * a ^ (-e i).toNat)) * aux_sym_799 i + t i * hc
    calc (x i).coeff ((j : ℕ) + 1) * x' i ^ p ^ ((j : ℕ) + 1)
        = (WittVector.teichmuller p (x' i) * x i).coeff ((j : ℕ) + 1) := by
          rw [witt_coeff_eq_lem_31, mul_comm]
      _ = ((WittVector.teichmuller p a * u) ^ aux_sym_4369 i * n i).coeff ((j : ℕ) + 1) := by
          rw [hN _ hk, hct]
      _ = _ := (coeff_eq_of_witt_lem_43 hT hk).symm

end aux_sym_4781.aux_sym_8528
