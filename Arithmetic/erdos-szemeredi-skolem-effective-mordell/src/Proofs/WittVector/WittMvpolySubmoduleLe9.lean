module
public import Proofs.WittVector.WittMvpolyFinrank

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs27
open MvPolynomial aux_sym_6310

namespace AuxNs1111

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem aux_sym_6705 {σ R : Type} [CommRing R] [DecidableEq σ] (i : σ) (P : MvPolynomial σ R) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans ((?_ : _ ≤ _).trans (le_totalDegree hd))
  exact Finsupp.sum_le_sum_index tsub_le_self (fun _ _ => monotone_id) (fun _ _ => rfl)

variable {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}

theorem aux_mem_lem_2779 (Φ : AuxNs6552 K R s H) {x : R} {a : ℕ} (hx : x ∈ Φ.F a) (n : ℕ) : x ^ n ∈ Φ.F (a * n) := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact Φ.mul ih hx

theorem mvpoly_mem_of_witt_lem {σ : Type} [Fintype σ] (Φ : AuxNs6552 K R s H) {x : σ → R} (hx : ∀ i, x i ∈ Φ.F 1)
    (Q : MvPolynomial σ (WittVector p K)) : aux_sym_8264 p K x Q ∈ Φ.F Q.totalDegree := by
  classical
  rw [aux_sym_8264, eval₂_eq']
  refine Submodule.sum_mem _ fun d hd => ?_
  have hc : ((algebraMap K R).comp WittVector.constantCoeff) (Q.coeff d) ∈ Φ.F 0 := by
    rw [RingHom.comp_apply, Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ Φ.one
  have aux_sym_8200 : ∀ t : Finset σ, ∏ i ∈ t, x i ^ d i ∈ Φ.F (∑ i ∈ t, d i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using Φ.one
    | insert j t hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj]
      exact Φ.mul (by simpa using aux_mem_lem_2779 Φ (hx j) (d j)) ih
  have hd' : ∑ i, d i ≤ Q.totalDegree := by
    have := le_totalDegree hd
    rwa [Finsupp.sum_fintype _ _ (by simp)] at this
  exact Φ.mono hd' (by simpa using Φ.mul hc (aux_sym_8200 Finset.univ))

theorem coeff_eq_of_witt_mvpoly_lem {A σ : Type} [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (z : σ → WittVector p A)
    (w : σ → R) (hz : ∀ i, (z i).coeff 0 = f (w i)) (Q : MvPolynomial σ (WittVector p K)) :
    (aux_sym_1036 p K z Q).coeff 0 = f (aux_sym_8264 p K w Q) := by
  change WittVector.constantCoeff (aux_sym_1036 p K z Q) = f.toRingHom (aux_sym_8264 p K w Q)
  rw [aux_sym_1036, eval₂_comp_left, aux_sym_8264, eval₂_comp_left]
  congr 1
  · ext c
    simp [aux_sym_2745, WittVector.map_coeff]
  · funext i; simp [hz]

theorem witt_eq_of_mvpoly_ring_hom_lem {A B σ : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] (φ : A →+* B)
    (hφ : ∀ c, φ (algebraMap K A c) = algebraMap K B c) (z : σ → WittVector p A)
    (Q : MvPolynomial σ (WittVector p K)) :
    WittVector.map φ (aux_sym_1036 p K z Q) = aux_sym_1036 p K (fun i => WittVector.map φ (z i)) Q := by
  rw [aux_sym_1036, eval₂_comp_left, aux_sym_1036]
  congr 1
  ext c n
  simp [aux_sym_2745, WittVector.map_coeff, hφ]


section Construction
variable (p) (m : ℕ)

def aux_decl_783 {S : Type} [CommRing S] (x₀ : S) (v : ℕ → S) : WittVector p S :=
  WittVector.mk p fun k => Nat.casesOn k x₀ v

def aux_sym_6673 {S : Type} [Zero S] (n : ℕ) (v : ℕ → S) : ℕ → S := fun k => if k < n then v k else 0

def aux_sym_2296 (R : Type) [CommRing R] (i : Fin s) (n : ℕ) : aux_sym_7179 R s m :=
  if h : n < m then X (i, ⟨n, h⟩) else 0

variable {Φ : AuxNs6552 K R s H} {g : ℕ} {y : R} {ξ : Fin s → R}

def aux_sym_3654 (y : R) (ξ : Fin s → R) (n : ℕ) (v : ℕ → aux_sym_7179 R s m) :
    Option (Fin s) → WittVector p (aux_sym_7179 R s m) :=
  fun o => o.elim (aux_decl_783 p (C y) (aux_sym_6673 n v)) fun i => aux_decl_783 p (C (ξ i)) (aux_sym_6673 n (aux_sym_2296 m R i))

def mvpolyDef_165 (E : AuxNs419 p K Φ g y ξ) (o : Option (Fin s)) : R :=
  aux_sym_8264 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv o E.P)

def coeffSumDef_9 (E : AuxNs419 p K Φ g y ξ) (n : ℕ) (v : ℕ → aux_sym_7179 R s m) : aux_sym_7179 R s m :=
  -C (E.u ^ p ^ (n + 1)) * (∑ i, C (mvpolyDef_165 p E (some i) ^ p ^ (n + 1)) * aux_sym_2296 m R i n +
    (aux_sym_1036 p K (aux_sym_3654 p m y ξ n v) E.P).coeff (n + 1))

def auxDef_9667 (E : AuxNs419 p K Φ g y ξ) : ℕ → ℕ → aux_sym_7179 R s m
  | 0 => fun _ => 0
  | n + 1 => fun k => if k = n then coeffSumDef_9 p m E n (auxDef_9667 E n) else auxDef_9667 E n k

def auxDef_3198 (E : AuxNs419 p K Φ g y ξ) (k : ℕ) : aux_sym_7179 R s m := auxDef_9667 p m E (k + 1) k

variable {p m}

omit [Fact p.Prime] in
theorem coeff_eq_lem_55 {S : Type} [CommRing S] (x₀ : S) (v : ℕ → S) : (aux_decl_783 p x₀ v).coeff 0 = x₀ := rfl

omit [Fact p.Prime] in
theorem aux_sym_1673 {S : Type} [CommRing S] (x₀ : S) (v : ℕ → S) (k : ℕ) :
    (aux_decl_783 p x₀ v).coeff (k + 1) = v k := rfl

theorem aux_eq_lem_15467 {S : Type} [Zero S] (n : ℕ) (v : ℕ → S) : aux_sym_6673 n (aux_sym_6673 n v) = aux_sym_6673 n v := by
  funext k; simp only [aux_sym_6673]; split_ifs <;> rfl

theorem aux_eq_lem_7731 (E : AuxNs419 p K Φ g y ξ) (n : ℕ) (v : ℕ → aux_sym_7179 R s m) :
    coeffSumDef_9 p m E n (aux_sym_6673 n v) = coeffSumDef_9 p m E n v := by
  have e : aux_sym_3654 p m y ξ n (aux_sym_6673 n v) = aux_sym_3654 p m y ξ n v := by
    funext o; simp only [aux_sym_3654, aux_eq_lem_15467]
  simp only [coeffSumDef_9, e]

theorem aux_eq_lem_12877 (E : AuxNs419 p K Φ g y ξ) (n : ℕ) : auxDef_9667 p m E n = aux_sym_6673 n (auxDef_3198 p m E) := by
  induction n with
  | zero => funext k; simp [auxDef_9667, aux_sym_6673]
  | succ n ih =>
    funext k
    by_cases hk : k = n
    · subst hk; simp [auxDef_9667, aux_sym_6673, auxDef_3198]
    · have e : auxDef_9667 p m E (n + 1) k = auxDef_9667 p m E n k := by simp [auxDef_9667, hk]
      rw [e, ih]; simp only [aux_sym_6673]
      by_cases h : k < n
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega)]

theorem aux_eq_lem_4222 (E : AuxNs419 p K Φ g y ξ) (n : ℕ) : auxDef_3198 p m E n = coeffSumDef_9 p m E n (auxDef_3198 p m E) := by
  have e : auxDef_3198 p m E n = coeffSumDef_9 p m E n (auxDef_9667 p m E n) := by simp [auxDef_3198, auxDef_9667]
  rw [e, aux_eq_lem_12877, aux_eq_lem_7731]

theorem coeff_eval_le_of_witt_lem [CharP K p] (hTop : wittMvpolyRingHomDef_7 p) (E : AuxNs419 p K Φ g y ξ) {A : Type}
    [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (Y : WittVector p A) (x : Fin s → WittVector p A)
    (hY : Y.coeff 0 = f y) (hx : ∀ i, (x i).coeff 0 = f (ξ i))
    (hP : ∀ j ≤ m, (aux_sym_1036 p K (fun o : Option (Fin s) => o.elim Y x) E.P).coeff j = 0) :
    ∀ n ≤ m, ∀ k < n, Y.coeff (k + 1) =
      eval₂ f.toRingHom (fun v : Fin s × Fin m => (x v.1).coeff (v.2 + 1)) (auxDef_3198 p m E k) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · intros; exact Subsingleton.elim _ _
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  set φ : aux_sym_7179 R s m →+* A := eval₂Hom f.toRingHom (fun v : Fin s × Fin m => (x v.1).coeff (v.2 + 1)) with hφ
  have h_step_41970 : ∀ r, φ (C r) = f r := fun r => by simp [φ]
  have h_step_15997 : ∀ c, φ (algebraMap K (aux_sym_7179 R s m) c) = algebraMap K A c := fun c => by
    rw [MvPolynomial.algebraMap_apply, h_step_41970]; exact f.commutes c
  have h_step_13949 : ∀ i n, n < m → φ (aux_sym_2296 m R i n) = (x i).coeff (n + 1) := by
    intro i n h; simp [aux_sym_2296, h, φ]
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro hn k hk
    have ih' := ih (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact ih' k hk
    have aux_sym_6778 : ∀ o, AuxNs199.aux_sym_79 k ((fun o : Option (Fin s) => o.elim Y x) o) =
        WittVector.map φ (aux_sym_3654 p m y ξ k (auxDef_3198 p m E) o) := by
      intro o
      ext j
      rcases o with _ | i <;> rcases j with _ | j
      · simp [AuxNs199.aux_sym_79, WittVector.map_coeff, aux_sym_3654, coeff_eq_lem_55, hY, h_step_41970]
      · simp only [AuxNs199.aux_sym_79, WittVector.coeff_mk, WittVector.map_coeff, aux_sym_3654, Option.elim, aux_sym_1673, aux_sym_6673]
        by_cases h : j < k
        · rw [ite_eq_left (by omega), ite_eq_left h, ih' j h]; rfl
        · rw [ite_eq_right (by omega), ite_eq_right h, map_zero]
      · simp [AuxNs199.aux_sym_79, WittVector.map_coeff, aux_sym_3654, coeff_eq_lem_55, hx, h_step_41970]
      · simp only [AuxNs199.aux_sym_79, WittVector.coeff_mk, WittVector.map_coeff, aux_sym_3654, Option.elim, aux_sym_1673, aux_sym_6673]
        by_cases h : j < k
        · rw [ite_eq_left (by omega), ite_eq_left h, h_step_13949 i j (by omega)]
        · rw [ite_eq_right (by omega), ite_eq_right h, map_zero]
    have hT := hTop (WittVector p K) A (Option (Fin s)) (aux_sym_2745 p K A) (fun o => o.elim Y x) E.P k
    change (aux_sym_1036 p K _ E.P).coeff (k + 1) = ∑ o, (aux_sym_1036 p K _ (pderiv o E.P)).coeff 0 ^ p ^ (k + 1) * _ +
      (aux_sym_1036 p K (fun o => AuxNs199.aux_sym_79 k _) E.P).coeff (k + 1) at hT
    rw [hP _ hn, funext aux_sym_6778, ← witt_eq_of_mvpoly_ring_hom_lem φ h_step_15997, WittVector.map_coeff, Fintype.sum_option] at hT
    have h_step_21305 : ∀ o, (aux_sym_1036 p K (fun o : Option (Fin s) => o.elim Y x) (pderiv o E.P)).coeff 0 = f (mvpolyDef_165 p E o) :=
      fun o => coeff_eq_of_witt_mvpoly_lem f _ _ (by rintro (_ | i) <;> simp [hY, hx]) _
    simp only [h_step_21305, Option.elim_none, Option.elim_some] at hT
    have hu : f E.u * f (mvpolyDef_165 p E none) = 1 := by rw [← map_mul, mvpolyDef_165, E.hu, map_one]
    change Y.coeff (k + 1) = φ (auxDef_3198 p m E k)
    rw [aux_eq_lem_4222, coeffSumDef_9, map_mul, map_neg, h_step_41970, map_add, map_sum]
    simp only [map_mul, h_step_41970, map_pow, h_step_13949 _ _ (show k < m by omega)]
    have hq : f E.u ^ p ^ (k + 1) * f (mvpolyDef_165 p E none) ^ p ^ (k + 1) = 1 := by rw [← mul_pow, hu, one_pow]
    linear_combination (-f E.u ^ p ^ (k + 1)) * hT - Y.coeff (k + 1) * hq

end Construction

section Ball
variable {S : Type} [CommRing S] {Φ : aux_sym_6440 S}

omit [Fact p.Prime] in
theorem of_witt_lem_12 (hΦ : Monotone Φ.F) {α m : ℕ} {γ γ' : ℤ} (h : γ ≤ γ') {a : WittVector p S}
    (ha : AuxNs3116 p Φ α γ m a) : AuxNs3116 p Φ α γ' m a := fun j hj =>
  hΦ (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (ha j hj)

theorem aux_sym_8870 (w : WittVector p S) :
    WittVector.teichmuller p (w.coeff 0) + aux_decl_783 p 0 (fun k => w.coeff (k + 1)) = w := by
  ext n
  rw [WittVector.coeff_add_of_disjoint]
  · rcases n with _ | n
    · simp [coeff_eq_lem_55]
    · rw [WittVector.teichmuller_coeff_pos _ _ _ (by omega), aux_sym_1673, zero_add]
  · rintro (_ | n)
    · right; rfl
    · left; exact WittVector.teichmuller_coeff_pos _ _ _ (by omega)

variable [CharP S p]

theorem of_witt_lem_58 (hW : wittFinsetCoeffDef p) (hΦ : Monotone Φ.F) {α m : ℕ} {γ δ : ℤ} {a b : WittVector p S}
    (ha : AuxNs3116 p Φ α γ m a) (hb : AuxNs3116 p Φ α δ m b) : AuxNs3116 p Φ α (γ + δ) m (a * b) := by
  obtain ⟨B, -, hB⟩ := (hW S Φ α m hΦ).1
  exact (hB _ _).1 (B.mul ((hB _ _).2 ha) ((hB _ _).2 hb))

theorem sum_mem_of_witt_finset_lem_4 (hW : wittFinsetCoeffDef p) (hΦ : Monotone Φ.F) {α m : ℕ} {γ : ℤ} {ι : Type} (t : Finset ι)
    {a : ι → WittVector p S} (ha : ∀ i ∈ t, AuxNs3116 p Φ α γ m (a i)) : AuxNs3116 p Φ α γ m (∑ i ∈ t, a i) := by
  obtain ⟨B, -, hB⟩ := (hW S Φ α m hΦ).1
  exact (hB _ _).1 (AddSubgroup.sum_mem _ fun i hi => (hB _ _).2 (ha i hi))

theorem coeff_sum_mem_of_witt_lem_2 (hW : wittFinsetCoeffDef p) (hΦ : Monotone Φ.F) {α m : ℕ} {ι : Type} (t : Finset ι)
    (a : ι → WittVector p S) {γ τ : ℤ} {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m)
    (ha : ∀ i ∈ t, AuxNs3116 p Φ α γ m (a i)) (hc : ∀ i ∈ t, (a i).coeff j ∈ Φ.F τ)
    (hτ : (γ - α + α * j) * (p : ℤ) ^ j ≤ τ) : (∑ i ∈ t, a i).coeff j ∈ Φ.F τ := by
  have h1 := hΦ hτ ((hW S Φ α m hΦ).2.2 γ ι t a ha j hj1 hjm)
  have h2 : ∑ i ∈ t, (a i).coeff j ∈ Φ.F τ := AddSubgroup.sum_mem _ hc
  simpa using add_mem h1 h2

theorem mvpoly_eval_of_witt_lem (hW : wittFinsetCoeffDef p) (hT : mvpolyRingHomEvalDef_12) (hΦ : Monotone Φ.F) {α m : ℕ}
    {Λ σ : Type} [CommRing Λ] [Fintype σ] [DecidableEq σ] (c : Λ →+* WittVector p S)
    (hc : ∀ x, AuxNs3116 p Φ α 0 m (c x)) {κ δ g : ℕ} {a h : σ → WittVector p S}
    (ha : ∀ i, AuxNs3116 p Φ α κ m (a i)) (hh : ∀ i, AuxNs3116 p Φ α (-(δ : ℤ)) m (h i))
    (P : MvPolynomial σ Λ) (hP : P.totalDegree ≤ g) :
    AuxNs3116 p Φ α ((κ * g : ℕ) : ℤ) m (eval₂ c a P) ∧
      AuxNs3116 p Φ α ((κ * g : ℕ) - 2 * (δ : ℤ)) m
        (eval₂ c (a + h) P - eval₂ c a P - ∑ i, eval₂ c a (pderiv i P) * h i) := by
  obtain ⟨B, aux_sym_6184, hB⟩ := (hW S Φ α m hΦ).1
  have := hT Λ (WittVector p S) σ c B κ δ g a h P aux_sym_6184 (fun x => (hB _ _).2 (hc x))
    (fun i => ⟨(hB _ _).2 (ha i), (hB _ _).2 (hh i)⟩) hP
  exact ⟨(hB _ _).1 this.1, (hB _ _).1 this.2⟩

end Ball

section AuxNs5434
variable {m g : ℕ} {Φ : AuxNs6552 K R s H} {y : R} {ξ : Fin s → R}

theorem coeff_mem_lem_64 [CharP (aux_sym_7179 R s m) p] (hW : wittFinsetCoeffDef p) (h_step_3364 : mvpolyRingHomEvalDef_12)
    (E : AuxNs419 p K Φ g y ξ) {α : ℕ} (hα : 8 * g ≤ α) {Ψ : aux_sym_6440 (aux_sym_7179 R s m)} (hΨ : Monotone Ψ.F)
    (h_step_45121 : ∀ (D : ℕ) r, r ∈ Φ.F D → C r ∈ Ψ.F D)
    (h_step_31809 : ∀ v : Fin s × Fin m,
      X v ∈ Ψ.F ((α * ((v.2 : ℕ) + 1) - auxDef_8027 g E.i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
    {j : ℕ} (hj : j < m)
    (ih : ∀ k < j, auxDef_3198 p m E k ∈ Ψ.F ((α * (k + 1) - 3 * g : ℤ) * (p : ℤ) ^ (k + 1))) :
    (aux_sym_1036 p K (aux_sym_3654 p m y ξ j (auxDef_3198 p m E)) E.P).coeff (j + 1) ∈
      Ψ.F ((α * (j + 1) - 5 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
  classical
  set z := aux_sym_3654 p m y ξ j (auxDef_3198 p m E) with h_step_4499
  set a : Option (Fin s) → WittVector p (aux_sym_7179 R s m) := fun o => WittVector.teichmuller p ((z o).coeff 0)
    with h_step_39045
  set h : Option (Fin s) → WittVector p (aux_sym_7179 R s m) := fun o => aux_decl_783 p 0 (fun k => (z o).coeff (k + 1))
    with h_step_41166
  have hz : z = a + h := funext fun o => (aux_sym_8870 (z o)).symm
  have h_step_18726 : ∀ o, (z o).coeff 0 = C (o.elim y ξ) := by rintro (_ | i) <;> rfl
  have hα' : (8 * g : ℤ) ≤ α := by exact_mod_cast hα
  have hq : (0 : ℤ) ≤ (p : ℤ) ^ (j + 1) := by positivity
  set τ : ℤ := (α * (j + 1) - 5 * g : ℤ) * (p : ℤ) ^ (j + 1) with h_step_20118
  have hle : ∀ X : ℤ, X ≤ α * (j + 1) - 5 * g → X * (p : ℤ) ^ (j + 1) ≤ τ :=
    fun X hX => mul_le_mul_of_nonneg_right hX hq
  have hj1 : 1 ≤ j + 1 := by omega
  have hjm : j + 1 ≤ m := by omega
  have hc : ∀ α' x, AuxNs3116 p Ψ α' 0 m (aux_sym_2745 p K (aux_sym_7179 R s m) x) := by
    intro α' x k _
    rw [aux_sym_2745, WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    refine hΨ (by positivity) (h_step_45121 0 _ ?_)
    rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ Φ.one
  have ha : ∀ α' o, AuxNs3116 p Ψ α' ((1 : ℕ) : ℤ) m (a o) := by
    intro α' o k _
    rcases k with _ | k
    · simp only [h_step_39045, WittVector.teichmuller_coeff_zero, h_step_18726]
      have : o.elim y ξ ∈ Φ.F 1 := by rcases o with _ | i; exacts [E.mem.1, E.mem.2.1 i]
      simpa using h_step_45121 1 _ this
    · rw [h_step_39045, WittVector.teichmuller_coeff_pos _ _ _ (by omega)]; exact zero_mem _
  have hh : ∀ o, AuxNs3116 p Ψ α (-((3 * g : ℕ) : ℤ)) m (h o) := by
    intro o k hk
    rcases k with _ | k
    · exact zero_mem _
    rw [h_step_41166, aux_sym_1673]
    rcases o with _ | i
    · change aux_sym_6673 j (auxDef_3198 p m E) k ∈ _
      simp only [aux_sym_6673]
      split_ifs with hkj
      · exact hΨ (le_of_eq (by push_cast; ring)) (ih k hkj)
      · exact zero_mem _
    · change aux_sym_6673 j (aux_sym_2296 m R i) k ∈ _
      simp only [aux_sym_6673]
      split_ifs with hkj
      · have hX := h_step_31809 (i, ⟨k, by omega⟩)
        rw [show aux_sym_2296 m R i k = X (i, ⟨k, by omega⟩) by simp [aux_sym_2296, show k < m by omega]]
        refine hΨ ?_ hX
        have : (3 * g : ℤ) ≤ auxDef_8027 g E.i₀ i := by
          unfold auxDef_8027; split_ifs <;> push_cast <;> omega
        push_cast
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      · exact zero_mem _
  have h_step_10693 : ∀ o, (h o).coeff (j + 1) = 0 := by
    intro o
    rw [h_step_41166, aux_sym_1673]
    rcases o with _ | i
    · change aux_sym_6673 j (auxDef_3198 p m E) j = 0; simp [aux_sym_6673]
    · change aux_sym_6673 j (aux_sym_2296 m R i) j = 0; simp [aux_sym_6673]
  have h_step_38128 : E.P.totalDegree ≤ g := E.deg.le
  have aux_sym_8921 : ∀ o, (pderiv o E.P).totalDegree ≤ g := fun o => (aux_sym_6705 o E.P).trans h_step_38128
  have hI : ∀ Q : MvPolynomial (Option (Fin s)) (WittVector p K), Q.totalDegree ≤ g →
      aux_sym_3264 Ψ (g : ℤ) m (aux_sym_1036 p K a Q) := by
    intro Q hQ k hk
    have := (mvpoly_eval_of_witt_lem hW h_step_3364 hΨ (α := 0) (aux_sym_2745 p K (aux_sym_7179 R s m)) (hc 0) (κ := 1) (δ := 0)
      (h := 0) (ha 0) (fun _ k _ => by simp) Q hQ).1 k hk
    simpa [aux_sym_1036] using this
  have hball := (hW (aux_sym_7179 R s m) Ψ α m hΨ).2.1
  have h_step_10330 : (aux_sym_1036 p K a E.P).coeff 0 = 0 := by
    rw [coeff_eq_of_witt_mvpoly_lem (IsScalarTower.toAlgHom K R (aux_sym_7179 R s m)) a (fun o => o.elim y ξ)
      (fun o => by simp [h_step_39045, h_step_18726, MvPolynomial.algebraMap_eq]) E.P, E.zero, map_zero]
  have hPa : AuxNs3116 p Ψ α ((g : ℤ) - α) m (aux_sym_1036 p K a E.P) := (hball _ _ (hI _ h_step_38128)).2 h_step_10330
  set b : Option (Fin s) → WittVector p (aux_sym_7179 R s m) := fun o => aux_sym_1036 p K a (pderiv o E.P) with h_step_48490
  set tb : Option (Fin s) → WittVector p (aux_sym_7179 R s m) := fun o => WittVector.teichmuller p ((b o).coeff 0)
    with h_step_5072
  set vb : Option (Fin s) → WittVector p (aux_sym_7179 R s m) := fun o => aux_decl_783 p 0 (fun k => (b o).coeff (k + 1))
    with h_step_17622
  have aux_sym_8993 : ∀ o, AuxNs3116 p Ψ α (g : ℤ) m (tb o) := by
    intro o
    refine (hball _ _ fun k hk => ?_).1
    rcases k with _ | k
    · simpa [h_step_5072] using hI _ (aux_sym_8921 o) 0 (Nat.zero_le _)
    · rw [h_step_5072, WittVector.teichmuller_coeff_pos _ _ _ (by omega)]; exact zero_mem _
  have hvb : ∀ o, AuxNs3116 p Ψ α ((g : ℤ) - α) m (vb o) := by
    intro o
    refine (hball _ _ (fun k hk => ?_)).2 rfl
    rcases k with _ | k
    · exact zero_mem _
    · rw [h_step_17622, aux_sym_1673]; exact hI _ (aux_sym_8921 o) (k + 1) hk
  have hR := (mvpoly_eval_of_witt_lem hW h_step_3364 hΨ (α := α) (aux_sym_2745 p K (aux_sym_7179 R s m)) (hc α) (κ := 1) (δ := 3 * g)
    (ha α) hh E.P h_step_38128).2
  have hsplit : aux_sym_1036 p K z E.P = aux_sym_1036 p K a E.P + ∑ o, tb o * h o + ∑ o, vb o * h o +
      (eval₂ (aux_sym_2745 p K (aux_sym_7179 R s m)) (a + h) E.P - eval₂ (aux_sym_2745 p K (aux_sym_7179 R s m)) a E.P -
        ∑ o, eval₂ (aux_sym_2745 p K (aux_sym_7179 R s m)) a (pderiv o E.P) * h o) := by
    have e : ∀ o, eval₂ (aux_sym_2745 p K (aux_sym_7179 R s m)) a (pderiv o E.P) * h o = tb o * h o + vb o * h o := by
      intro o; rw [← add_mul]; exact congrArg (· * h o) (aux_sym_8870 (b o)).symm
    rw [Finset.sum_congr rfl fun o _ => e o, Finset.sum_add_distrib, hz]
    simp only [aux_sym_1036]
    abel
  rw [hsplit]
  have aux_sym_9572 : AuxNs3116 p Ψ α (g : ℤ) m (aux_sym_1036 p K a E.P) := of_witt_lem_12 hΨ (by linarith) hPa
  have aux_sym_10464 : AuxNs3116 p Ψ α ((g : ℤ) + -((3 * g : ℕ) : ℤ)) m (∑ o, tb o * h o) :=
    sum_mem_of_witt_finset_lem_4 hW hΨ _ fun o _ => of_witt_lem_58 hW hΨ (aux_sym_8993 o) (hh o)
  have aux_sym_9278 : AuxNs3116 p Ψ α (((g : ℤ) - α) + -((3 * g : ℕ) : ℤ)) m (∑ o, vb o * h o) :=
    sum_mem_of_witt_finset_lem_4 hW hΨ _ fun o _ => of_witt_lem_58 hW hΨ (hvb o) (hh o)
  have c1 : (aux_sym_1036 p K a E.P).coeff (j + 1) ∈ Ψ.F τ :=
    hΨ (hle _ (by push_cast; linarith)) (hPa (j + 1) hjm)
  have c2 : (∑ o, tb o * h o).coeff (j + 1) ∈ Ψ.F τ := by
    refine coeff_sum_mem_of_witt_lem_2 hW hΨ _ _ (γ := (g : ℤ) + -((3 * g : ℕ) : ℤ)) hj1 hjm
      (fun o _ => of_witt_lem_58 hW hΨ (aux_sym_8993 o) (hh o)) (fun o _ => ?_) (hle _ (by push_cast; linarith))
    rw [h_step_5072, witt_coeff_eq_lem_31, h_step_10693, mul_zero]; exact zero_mem _
  have aux_sym_10146 : (∑ o, vb o * h o).coeff (j + 1) ∈ Ψ.F τ :=
    coeff_sum_mem_of_witt_lem_2 hW hΨ _ _ (γ := ((g : ℤ) - α) + -((3 * g : ℕ) : ℤ)) hj1 hjm
      (fun o _ => of_witt_lem_58 hW hΨ (hvb o) (hh o))
      (fun o _ => hΨ (hle _ (by push_cast; linarith)) (of_witt_lem_58 hW hΨ (hvb o) (hh o) (j + 1) hjm))
      (hle _ (by push_cast; linarith))
  have aux_sym_10046 := hΨ (hle _ (by push_cast; linarith)) (hR (j + 1) hjm)
  have aux_sym_2708 := of_witt_lem_12 hΨ (γ' := (g : ℤ)) (by push_cast; linarith) hR
  have := coeff_sum_mem_of_witt_lem_2 hW hΨ (Finset.univ : Finset (Fin 4)) ![aux_sym_1036 p K a E.P, ∑ o, tb o * h o,
      ∑ o, vb o * h o, eval₂ (aux_sym_2745 p K (aux_sym_7179 R s m)) (a + h) E.P - eval₂ (aux_sym_2745 p K (aux_sym_7179 R s m)) a E.P -
        ∑ o, eval₂ (aux_sym_2745 p K (aux_sym_7179 R s m)) a (pderiv o E.P) * h o] (γ := (g : ℤ)) hj1 hjm
    (by intro i _; fin_cases i
        · exact aux_sym_9572
        · exact of_witt_lem_12 hΨ (by push_cast; linarith) aux_sym_10464
        · exact of_witt_lem_12 hΨ (by push_cast; linarith) aux_sym_9278
        · exact aux_sym_2708)
    (by intro i _; fin_cases i
        · exact c1
        · exact c2
        · exact aux_sym_10146
        · exact aux_sym_10046)
    (hle _ (by push_cast; linarith))
  simpa [Fin.sum_univ_four, add_assoc] using this

theorem aux_mem_lem_1345 [CharP (aux_sym_7179 R s m) p] (hW : wittFinsetCoeffDef p) (h_step_3364 : mvpolyRingHomEvalDef_12)
    (E : AuxNs419 p K Φ g y ξ) {α : ℕ} (hα : 8 * g ≤ α) {Ψ : aux_sym_6440 (aux_sym_7179 R s m)} (hΨ : Monotone Ψ.F)
    (h_step_45121 : ∀ (D : ℕ) r, r ∈ Φ.F D → C r ∈ Ψ.F D)
    (h_step_31809 : ∀ v : Fin s × Fin m,
      X v ∈ Ψ.F ((α * ((v.2 : ℕ) + 1) - auxDef_8027 g E.i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
    (hg : 0 < g) (j : ℕ) (hj : j < m) :
    C (E.M' ^ p ^ (j + 1)) * auxDef_3198 p m E j ∈ Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) ∧
      auxDef_3198 p m E j ∈ Ψ.F ((α * (j + 1) - 3 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
  induction j using Nat.strong_induction_on with
  | _ j IH =>
  have hT := coeff_mem_lem_64 hW h_step_3364 E hα hΨ h_step_45121 h_step_31809 hj fun k hk => (IH k hk (by omega)).2
  have hx1 : ∀ o : Option (Fin s), o.elim y ξ ∈ Φ.F 1 := by
    rintro (_ | i); exacts [E.mem.1, E.mem.2.1 i]
  have aux_sym_8119 : ∀ o, mvpolyDef_165 p E o ∈ Φ.F (g - 1) := fun o =>
    Φ.mono (by have := aux_sym_6705 o E.P; have := E.deg; omega) (mvpoly_mem_of_witt_lem Φ hx1 _)
  have hM : E.M ∈ Φ.F g := neg_mem (Φ.mono (by omega) (Φ.mul E.mem.2.2.1 (aux_sym_8119 (some E.i₀))))
  have hw : -E.u' ∈ Φ.F 1 := neg_mem E.mem.2.2.2
  have h_step_19339 : E.M' * E.u = -E.u' := by
    have := E.hu; simp only [AuxNs419.M']; linear_combination (-E.u') * this
  have h_step_24407 : E.M * E.M' = 1 := by
    have h1 := E.hu; have h2 := E.hu'; simp only [AuxNs419.M, AuxNs419.M']
    linear_combination (E.u' * aux_sym_8264 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some E.i₀) E.P)) * h1 + h2
  set q := p ^ (j + 1) with h_step_4024
  have hq : (0 : ℤ) ≤ (p : ℤ) ^ (j + 1) := by positivity
  set S := ∑ i, C (mvpolyDef_165 p E (some i) ^ q) * aux_sym_2296 m R i j
  set T := (aux_sym_1036 p K (aux_sym_3654 p m y ξ j (auxDef_3198 p m E)) E.P).coeff (j + 1)
  have key : C (E.M' ^ q) * auxDef_3198 p m E j = -(C ((-E.u') ^ q) * (S + T)) := by
    rw [aux_eq_lem_4222, coeffSumDef_9, ← h_step_19339, mul_pow, map_mul]; ring
  have hS : C ((-E.u') ^ q) * S ∈ Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
    rw [Finset.mul_sum]
    refine AddSubgroup.sum_mem _ fun i _ => ?_
    rw [← mul_assoc, ← map_mul, ← mul_pow]
    have hX := h_step_31809 (i, ⟨j, hj⟩)
    rw [show aux_sym_2296 m R i j = X (i, ⟨j, hj⟩) by simp [aux_sym_2296, hj]]
    by_cases hi : i = E.i₀
    · subst hi
      have h1 : -E.u' * mvpolyDef_165 p E (some E.i₀) = -1 := by
        have := E.hu'; simp only [mvpolyDef_165]; linear_combination -this
      rw [h1]
      have hC := h_step_45121 _ _ (aux_mem_lem_2779 Φ (neg_mem Φ.one) q)
      refine hΨ (le_of_eq ?_) (Ψ.mul hC hX)
      simp [auxDef_8027]
    · have hC := h_step_45121 _ _ (aux_mem_lem_2779 Φ (Φ.mono (show 1 + (g - 1) ≤ 4 * g by omega) (Φ.mul hw (aux_sym_8119 (some i)))) q)
      refine hΨ (le_of_eq ?_) (Ψ.mul hC hX)
      simp only [auxDef_8027, ite_eq_right hi, h_step_4024]; push_cast; ring
  have h_step_73 : C ((-E.u') ^ q) * T ∈ Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
    have hC := h_step_45121 _ _ (aux_mem_lem_2779 Φ hw q)
    refine hΨ ?_ (Ψ.mul hC hT)
    have hg' : (1 : ℤ) ≤ g := by exact_mod_cast hg
    rw [h_step_4024]; push_cast; nlinarith
  have h1 : C (E.M' ^ q) * auxDef_3198 p m E j ∈ Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
    have := add_mem hS h_step_73
    rw [← mul_add] at this
    rw [key]; exact neg_mem this
  refine ⟨h1, ?_⟩
  have e : auxDef_3198 p m E j = C (E.M ^ q) * (C (E.M' ^ q) * auxDef_3198 p m E j) := by
    rw [← mul_assoc, ← map_mul, ← mul_pow, h_step_24407, one_pow, map_one, one_mul]
  rw [e]
  refine hΨ (le_of_eq ?_) (Ψ.mul (h_step_45121 _ _ (aux_mem_lem_2779 Φ hM q)) h1)
  rw [h_step_4024]; push_cast; ring

end AuxNs5434

end AuxNs1111

open AuxNs1111 in
theorem of_prime_lem_4 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] : AuxNs1111 p K := by
  intro hW h_step_3364 hTop h_step_38138 s g H m R _ _ Φ y ξ E hg
  refine ⟨fun j => auxDef_3198 p m E j, fun α hα j => ?_, fun A _ _ f Y x hY hx hP j =>
    coeff_eval_le_of_witt_lem hTop E f Y x hY hx hP (j + 1) j.isLt j (Nat.lt_succ_self _)⟩
  obtain ⟨Ψ, h_step_24514, hΨ, h_step_45121, h_step_31809⟩ := h_step_38138 s H m g α R Φ E.i₀
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : Subsingleton (aux_sym_7179 R s m) := ⟨fun a b => by ext; exact Subsingleton.elim _ _⟩
    exact (hΨ _ _).1 (by rw [Subsingleton.elim (C _ * _) 0]; exact zero_mem _)
  have : CharP (aux_sym_7179 R s m) p := charP_of_injective_algebraMap (algebraMap K (aux_sym_7179 R s m)).injective p
  exact (hΨ _ _).1 (aux_mem_lem_1345 hW h_step_3364 E hα h_step_24514 h_step_45121 h_step_31809 hg j j.isLt).1

end aux_sym_5167.aux_sym_10678.AuxNs27
