import Proofs.WittVector.WittMvpolySubmoduleMem17
import Proofs.WittVector.WittMvpolyIdealMem

noncomputable section

namespace aux_sym_4781.AuxNs3761

open MvPolynomial aux_sym_6310

theorem aux_sym_6705 {σ R : Type} [CommRing R] (i : σ) (P : MvPolynomial σ R) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans ((?_ : _ ≤ _).trans (le_totalDegree hd))
  exact Finsupp.sum_le_sum_index tsub_le_self (fun _ _ => monotone_id) (fun _ _ => rfl)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {R : Type} [CommRing R]
  [Algebra K R] {s H : ℕ}

omit [CharP K p] in
theorem coeff_eq_of_witt_mvpoly_lem {A σ : Type} [CommRing A] [Algebra K A] (f : R →ₐ[K] A)
    (z : σ → WittVector p A) (w : σ → R) (hz : ∀ i, (z i).coeff 0 = f (w i))
    (Q : MvPolynomial σ (WittVector p K)) :
    (aux_sym_8528.wittMvpolyEvalDef_6 p K z Q).coeff 0 = f (aux_sym_8528.wittMvpolyAlgHomDef_4 p K w Q) := by
  change WittVector.constantCoeff (aux_sym_8528.wittMvpolyEvalDef_6 p K z Q) = f.toRingHom
      (aux_sym_8528.wittMvpolyAlgHomDef_4 p K w Q)
  rw [aux_sym_8528.wittMvpolyEvalDef_6, eval₂_comp_left, aux_sym_8528.wittMvpolyAlgHomDef_4, eval₂_comp_left]
  congr 1
  · ext c
    simp [aux_sym_2745, WittVector.map_coeff]
  · funext i
    simp [hz]

omit [CharP K p] in
private theorem witt_eq_of_mvpoly_ring_hom_lem {A B σ : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (φ : A →+* B) (hφ : ∀ c, φ (algebraMap K A c) = algebraMap K B c) (z : σ → WittVector p A)
    (Q : MvPolynomial σ (WittVector p K)) :
    WittVector.map φ (aux_sym_8528.wittMvpolyEvalDef_6 p K z Q) = aux_sym_8528.wittMvpolyEvalDef_6 p K
        (fun i => WittVector.map φ (z i)) Q := by
  rw [aux_sym_8528.wittMvpolyEvalDef_6, eval₂_comp_left, aux_sym_8528.wittMvpolyEvalDef_6]
  congr 1
  ext c n
  simp [aux_sym_2745, WittVector.map_coeff, hφ]

variable (p) (m : ℕ)

def aux_decl_783 {S : Type} [CommRing S] (x₀ : S) (v : ℕ → S) : WittVector p S :=
  WittVector.mk p fun k => Nat.casesOn k x₀ v

def aux_sym_6673 {S : Type} [Zero S] (n : ℕ) (v : ℕ → S) : ℕ → S := fun k => if k < n then v k else 0

def aux_sym_2296 (R : Type) [CommRing R] (i : Fin s) (n : ℕ) : aux_sym_8528.mvpolyDef_24 R s m :=
  if h : n < m then X (i, ⟨n, h⟩) else 0

variable {Φ : aux_sym_8528.FinrankSubmoduleStruct K R s H} {g : ℕ} {y : R} {ξ : Fin s → R}

def aux_sym_3654 (y : R) (ξ : Fin s → R) (n : ℕ) (v : ℕ → aux_sym_8528.mvpolyDef_24 R s m) :
    Option (Fin s) → WittVector p (aux_sym_8528.mvpolyDef_24 R s m) :=
  fun o => o.elim (aux_decl_783 p (C y) (aux_sym_6673 n v)) fun i =>
    aux_decl_783 p (C (ξ i)) (aux_sym_6673 n (aux_sym_2296 m R i))

def mvpolyDef_165 (E : aux_sym_8528.AuxNs5180 p K Φ g y ξ) (o : Option (Fin s)) : R :=
  aux_sym_8528.wittMvpolyAlgHomDef_4 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv o E.P)

def coeffSumDef_9 (E : aux_sym_8528.AuxNs5180 p K Φ g y ξ) (n : ℕ) (v : ℕ → aux_sym_8528.mvpolyDef_24 R s m) :
    aux_sym_8528.mvpolyDef_24 R s m :=
  -C (E.u ^ p ^ (n + 1)) * (∑ i, C (mvpolyDef_165 p E (some i) ^ p ^ (n + 1)) * aux_sym_2296 m R i n +
    (aux_sym_8528.wittMvpolyEvalDef_6 p K (aux_sym_3654 p m y ξ n v) E.P).coeff (n + 1))

def auxDef_9667 (E : aux_sym_8528.AuxNs5180 p K Φ g y ξ) : ℕ → ℕ → aux_sym_8528.mvpolyDef_24 R s m
  | 0 => fun _ => 0
  | n + 1 => fun k => if k = n then coeffSumDef_9 p m E n (auxDef_9667 E n) else auxDef_9667 E n k

def auxDef_3198 (E : aux_sym_8528.AuxNs5180 p K Φ g y ξ) (k : ℕ) : aux_sym_8528.mvpolyDef_24 R s m :=
  auxDef_9667 p m E (k + 1) k

variable {p m}

omit [Fact p.Prime] in
theorem coeff_eq_lem_55 {S : Type} [CommRing S] (x₀ : S) (v : ℕ → S) :
    (aux_decl_783 p x₀ v).coeff 0 = x₀ :=
  rfl

omit [Fact p.Prime] in
theorem aux_sym_1673 {S : Type} [CommRing S] (x₀ : S) (v : ℕ → S) (k : ℕ) :
    (aux_decl_783 p x₀ v).coeff (k + 1) = v k :=
  rfl

private theorem aux_eq_lem_15467 {S : Type} [Zero S] (n : ℕ) (v : ℕ → S) :
    aux_sym_6673 n (aux_sym_6673 n v) = aux_sym_6673 n v := by
  funext k
  simp only [aux_sym_6673]
  split_ifs <;> rfl

omit [CharP K p] in
private theorem aux_eq_lem_7731 (E : aux_sym_8528.AuxNs5180 p K Φ g y ξ) (n : ℕ)
    (v : ℕ → aux_sym_8528.mvpolyDef_24 R s m) :
    coeffSumDef_9 p m E n (aux_sym_6673 n v) = coeffSumDef_9 p m E n v := by
  have e : aux_sym_3654 p m y ξ n (aux_sym_6673 n v) = aux_sym_3654 p m y ξ n v := by
    funext o
    simp only [aux_sym_3654, aux_eq_lem_15467]
  simp only [coeffSumDef_9, e]

omit [CharP K p] in
private theorem aux_eq_lem_12877 (E : aux_sym_8528.AuxNs5180 p K Φ g y ξ) (n : ℕ) :
    auxDef_9667 p m E n = aux_sym_6673 n (auxDef_3198 p m E) := by
  induction n with
  | zero => funext k; simp [auxDef_9667, aux_sym_6673]
  | succ n ih =>
    funext k
    rcases lt_trichotomy k n with h | rfl | h
    · simp [auxDef_9667, ih, aux_sym_6673, h, h.ne, h.trans n.lt_succ_self]
    · simp [auxDef_9667, aux_sym_6673, auxDef_3198]
    · simp [auxDef_9667, ih, aux_sym_6673, h.ne', show ¬k < n by omega, show ¬k < n + 1 by omega]

omit [CharP K p] in
theorem aux_eq_lem_4222 (E : aux_sym_8528.AuxNs5180 p K Φ g y ξ) (n : ℕ) :
    auxDef_3198 p m E n = coeffSumDef_9 p m E n (auxDef_3198 p m E) := by
  rw [← aux_eq_lem_7731, ← aux_eq_lem_12877]
  simp [auxDef_3198, auxDef_9667]

theorem coeff_eval_le_of_witt_lem (E : aux_sym_8528.AuxNs5180 p K Φ g y ξ) {A : Type} [CommRing A]
    [Algebra K A] (f : R →ₐ[K] A) (Y : WittVector p A) (x : Fin s → WittVector p A)
    (hY : Y.coeff 0 = f y) (hx : ∀ i, (x i).coeff 0 = f (ξ i))
    (hP : ∀ j ≤ m,
      (aux_sym_8528.wittMvpolyEvalDef_6 p K (fun o : Option (Fin s) => o.elim Y x) E.P).coeff j = 0) :
    ∀ n ≤ m, ∀ k < n, Y.coeff (k + 1) =
      eval₂ f.toRingHom (fun v : Fin s × Fin m => (x v.1).coeff (v.2 + 1)) (auxDef_3198 p m E k) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · intros
    exact Subsingleton.elim _ _
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  set z : Option (Fin s) → WittVector p A := fun o => o.elim Y x
  set φ : aux_sym_8528.mvpolyDef_24 R s m →+* A :=
    eval₂Hom f.toRingHom fun v : Fin s × Fin m => (x v.1).coeff (v.2 + 1)
  have h_step_41970 : ∀ r, φ (C r) = f r := fun r => by simp [φ]
  have h_step_15997 : ∀ c, φ (algebraMap K (aux_sym_8528.mvpolyDef_24 R s m) c) = algebraMap K A c := by
    intro c
    rw [MvPolynomial.algebraMap_apply, h_step_41970]
    exact f.commutes c
  have h_step_13949 : ∀ i n, n < m → φ (aux_sym_2296 m R i n) = (x i).coeff (n + 1) := by
    intro i n h
    simp [aux_sym_2296, h, φ]
  have h_step_44231 : ∀ o, (aux_sym_8528.wittMvpolyEvalDef_6 p K z (pderiv o E.P)).coeff 0 = f (mvpolyDef_165 p E o) :=
    fun o => coeff_eq_of_witt_mvpoly_lem f _ _ (by rintro (_ | i) <;> simp [z, hY, hx]) _
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro hn k hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact ih (by omega) k hk
    have aux_sym_6778 : ∀ o, AuxNs199.aux_sym_79 k (z o) = WittVector.map φ (aux_sym_3654 p m y ξ k (auxDef_3198 p m E) o) := by
      rintro (_ | i) <;> ext (_ | j)
      · simp [z, AuxNs199.aux_sym_79, WittVector.map_coeff, aux_sym_3654, coeff_eq_lem_55, hY, h_step_41970]
      · simp only [z, AuxNs199.aux_sym_79, WittVector.coeff_mk, WittVector.map_coeff, aux_sym_3654, Option.elim,
          aux_sym_1673, aux_sym_6673]
        by_cases h : j < k
        · rw [ite_eq_left (by omega), ite_eq_left h, ih (by omega) j h]
          rfl
        · rw [ite_eq_right (by omega), ite_eq_right h, map_zero]
      · simp [z, AuxNs199.aux_sym_79, WittVector.map_coeff, aux_sym_3654, coeff_eq_lem_55, hx, h_step_41970]
      · simp only [z, AuxNs199.aux_sym_79, WittVector.coeff_mk, WittVector.map_coeff, aux_sym_3654, Option.elim,
          aux_sym_1673, aux_sym_6673]
        by_cases h : j < k
        · rw [ite_eq_left (by omega), ite_eq_left h, h_step_13949 i j (by omega)]
        · rw [ite_eq_right (by omega), ite_eq_right h, map_zero]
    have hT := aux_sym_4781.mvpoly_coeff_of_witt_lem p (aux_sym_2745 p K A) z E.P k
    change (aux_sym_8528.wittMvpolyEvalDef_6 p K z E.P).coeff (k + 1) =
      ∑ o, (aux_sym_8528.wittMvpolyEvalDef_6 p K z (pderiv o E.P)).coeff 0 ^ p ^ (k + 1) * (z o).coeff (k + 1) +
        (aux_sym_8528.wittMvpolyEvalDef_6 p K (fun o => AuxNs199.aux_sym_79 k (z o)) E.P).coeff (k + 1) at hT
    rw [hP _ hn, funext aux_sym_6778, ← witt_eq_of_mvpoly_ring_hom_lem φ h_step_15997, WittVector.map_coeff, Fintype.sum_option] at hT
    simp only [h_step_44231, z, Option.elim_none, Option.elim_some] at hT
    have hu : (f E.u * f (mvpolyDef_165 p E none)) ^ p ^ (k + 1) = 1 := by
      rw [← map_mul, mvpolyDef_165, E.mvpoly_option_fld, map_one, one_pow]
    change Y.coeff (k + 1) = φ (auxDef_3198 p m E k)
    rw [aux_eq_lem_4222, coeffSumDef_9]
    simp only [map_mul, map_neg, map_add, map_sum, map_pow, h_step_41970, h_step_13949 _ _ (show k < m by omega)]
    linear_combination (-f E.u ^ p ^ (k + 1)) * hT - Y.coeff (k + 1) * hu

end aux_sym_4781.AuxNs3761
