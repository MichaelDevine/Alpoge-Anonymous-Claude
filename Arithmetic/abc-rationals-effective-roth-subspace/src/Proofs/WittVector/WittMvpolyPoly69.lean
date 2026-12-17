import Proofs.WittVector.WittNumberFieldPlaceDefs4
import Proofs.MvPolynomial.MvpolyFinsetCoeff25

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs896
open aux_sym_5167 aux_sym_5167.V aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.V.aux_sym_7037
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

section AuxNs6858
variable {σ : Type}

private def mvpolyCoeffSumDef_22 (q : Polynomial (MvPolynomial σ ℤ)) : ℕ := ∑ k ∈ q.support, mvpolyCoeffSumDef_18 (q.coeff k)

private theorem coeff_sum_eq_of_mvpoly_lem_5 {q : Polynomial (MvPolynomial σ ℤ)} {t : Finset ℕ}
    (h : q.support ⊆ t) : mvpolyCoeffSumDef_22 q = ∑ k ∈ t, mvpolyCoeffSumDef_18 (q.coeff k) := by
  unfold mvpolyCoeffSumDef_22
  refine Finset.sum_subset h fun k _ hk => ?_
  rw [Polynomial.notMem_support_iff.1 hk, mvpoly_eq_zero_lem_60]

private theorem coeff_le_of_mvpoly_lem_21 (q : Polynomial (MvPolynomial σ ℤ)) (k : ℕ) :
    mvpolyCoeffSumDef_18 (q.coeff k) ≤ mvpolyCoeffSumDef_22 q := by
  by_cases hk : k ∈ q.support
  · exact Finset.single_le_sum (f := fun k => mvpolyCoeffSumDef_18 (q.coeff k)) (fun _ _ => Nat.zero_le _) hk
  · rw [Polynomial.notMem_support_iff.1 hk, mvpoly_eq_zero_lem_60]
    exact Nat.zero_le _

private theorem le_of_mvpoly_lem_175 (p q : Polynomial (MvPolynomial σ ℤ)) :
    mvpolyCoeffSumDef_22 (p + q) ≤ mvpolyCoeffSumDef_22 p + mvpolyCoeffSumDef_22 q := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_5 (Polynomial.support_add : (p + q).support ⊆ p.support ∪ q.support),
    coeff_sum_eq_of_mvpoly_lem_5 (Finset.subset_union_left : p.support ⊆ p.support ∪ q.support),
    coeff_sum_eq_of_mvpoly_lem_5 (Finset.subset_union_right : q.support ⊆ p.support ∪ q.support),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => by rw [Polynomial.coeff_add]; exact le_of_mvpoly_lem_32 _ _

private theorem sum_le_of_mvpoly_finset_lem_10 {ι : Type} (t : Finset ι) (f : ι → Polynomial (MvPolynomial σ ℤ)) :
    mvpolyCoeffSumDef_22 (∑ i ∈ t, f i) ≤ ∑ i ∈ t, mvpolyCoeffSumDef_22 (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [mvpolyCoeffSumDef_22]
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (le_of_mvpoly_lem_175 _ _).trans (Nat.add_le_add_left ih _)

private theorem aux_lem_17249 (n : ℕ) (P : MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (Polynomial.monomial n P) ≤ mvpolyCoeffSumDef_18 P := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_5 (Polynomial.support_monomial_subset n P), Finset.sum_singleton,
    Polynomial.coeff_monomial_same]

private theorem le_of_mvpoly_lem_62 (p q : Polynomial (MvPolynomial σ ℤ)) :
    mvpolyCoeffSumDef_22 (p * q) ≤ mvpolyCoeffSumDef_22 p * mvpolyCoeffSumDef_22 q := by
  calc mvpolyCoeffSumDef_22 (p * q)
      ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, mvpolyCoeffSumDef_18 (p.coeff i) * mvpolyCoeffSumDef_18 (q.coeff j) := by
        rw [Polynomial.mul_eq_sum_sum]
        refine (sum_le_of_mvpoly_finset_lem_10 _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [Polynomial.sum_def]
        refine (sum_le_of_mvpoly_finset_lem_10 _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        exact (aux_lem_17249 _ _).trans (le_of_mvpoly_lem_131 _ _)
    _ = mvpolyCoeffSumDef_22 p * mvpolyCoeffSumDef_22 q := by unfold mvpolyCoeffSumDef_22; rw [Finset.sum_mul_sum]

private def AuxNs302 (d t w : ℕ) (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ d ∧ (∀ k, (q.coeff k).totalDegree ≤ t) ∧ mvpolyCoeffSumDef_22 q ≤ 2 ^ w

private theorem AuxNs302.mono {d t w d' t' w' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : AuxNs302 d t
    w q)
    (hd : d ≤ d') (ht : t ≤ t') (hw : w ≤ w') : AuxNs302 d' t' w' q :=
  ⟨h.1.trans hd, fun k => (h.2.1 k).trans ht, h.2.2.trans (Nat.pow_le_pow_right two_pos hw)⟩

private theorem AuxNs302.mul {d t w d' t' w' : ℕ} {p q : Polynomial (MvPolynomial σ ℤ)} (h : AuxNs302 d t
    w p)
    (h' : AuxNs302 d' t' w' q) : AuxNs302 (d + d') (t + t') (w + w') (p * q) := by
  refine ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add h.1 h'.1), fun k => ?_, ?_⟩
  · rw [Polynomial.coeff_mul]
    exact totalDegree_finsetSum_le fun x _ =>
      (totalDegree_mul _ _).trans (Nat.add_le_add (h.2.1 _) (h'.2.1 _))
  · rw [pow_add]
    exact (le_of_mvpoly_lem_62 p q).trans (Nat.mul_le_mul h.2.2 h'.2.2)

private theorem of_mvpoly_lem_200 {t w : ℕ} {P : MvPolynomial σ ℤ} (ht : P.totalDegree ≤ t) (hw : mvpolyCoeffSumDef_18 P ≤
    2 ^ w) :
    AuxNs302 0 t w (Polynomial.C P) := by
  refine ⟨(Polynomial.natDegree_C P).le, fun k => ?_, ?_⟩
  · rw [Polynomial.coeff_C]
    split_ifs
    exacts [ht, by simp]
  · rw [← Polynomial.monomial_zero_left]
    exact (aux_lem_17249 0 P).trans hw

private theorem AuxNs302.pow {d t w : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : AuxNs302 d t w q) (n :
    ℕ) :
    AuxNs302 (n * d) (n * t) (n * w) (q ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, ← Polynomial.C_1]
    simpa using of_mvpoly_lem_200 (σ := σ) (t := 0) (w := 0) (P := 1) (by simp) (by rw [mvpoly_eq_lem_190]; simp)
  | succ n ih =>
    rw [pow_succ]
    exact (ih.mul h).mono (Nat.succ_mul n d).ge (Nat.succ_mul n t).ge (Nat.succ_mul n w).ge

private theorem of_mvpoly_poly_lem_108 {g : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : AuxNs4315 g
    q) :
    AuxNs302 g g (2 * g) q := by
  refine ⟨h.1, fun k => (h.2 k).1, ?_⟩
  calc mvpolyCoeffSumDef_22 q = ∑ k ∈ Finset.range (g + 1), mvpolyCoeffSumDef_18 (q.coeff k) :=
        coeff_sum_eq_of_mvpoly_lem_5 fun k hk => Finset.mem_range.2
          (Nat.lt_succ_of_le ((Polynomial.le_natDegree_of_mem_supp k hk).trans h.1))
    _ ≤ ∑ _k ∈ Finset.range (g + 1), 2 ^ g := Finset.sum_le_sum fun k _ => (h.2 k).2
    _ = (g + 1) * 2 ^ g := by simp
    _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
    _ = 2 ^ (2 * g) := by rw [two_mul, pow_add]

private theorem AuxNs302.of_mvpoly_poly_lem_29 {d t w B : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : AuxNs302 d t
    w q)
    (hd : d ≤ B) (ht : t ≤ B) (hw : w ≤ B) : AuxNs4315 B q :=
  ⟨h.1.trans hd, fun k => ⟨(h.2.1 k).trans ht,
    ((coeff_le_of_mvpoly_lem_21 q k).trans h.2.2).trans (Nat.pow_le_pow_right two_pos hw)⟩⟩

private theorem le_of_mvpoly_lem_15 {α β : Type} (f : α → β) (P : MvPolynomial α ℤ) :
    mvpolyCoeffSumDef_18 (rename f P) ≤ mvpolyCoeffSumDef_18 P := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine (sum_le_of_mvpoly_finset_lem_16 _ _).trans ?_
  change _ ≤ ∑ a ∈ P.support, (P.coeff a).natAbs
  exact Finset.sum_le_sum fun a _ => by rw [rename_monomial, aux_lem_10125]

private theorem AuxNs302.of_mvpoly_poly_lem {τ : Type} (e : σ → τ) {d t w : ℕ} {q : Polynomial (MvPolynomial σ
    ℤ)}
    (h : AuxNs302 d t w q) : AuxNs302 d t w (q.map (rename e).toRingHom) := by
  refine ⟨Polynomial.natDegree_map_le.trans h.1, fun k => ?_, ?_⟩
  · rw [Polynomial.coeff_map]
    exact (totalDegree_rename_le _ _).trans (h.2.1 k)
  · refine le_trans ?_ h.2.2
    rw [coeff_sum_eq_of_mvpoly_lem_5 (Polynomial.support_map_subset _ q)]
    exact Finset.sum_le_sum fun k _ => by rw [Polynomial.coeff_map]; exact le_of_mvpoly_lem_15 _ _

private theorem mvpoly_eq_lem_168 (i : σ) : mvpolyCoeffSumDef_18 (X i : MvPolynomial σ ℤ) = 1 := by
  rw [X, aux_lem_10125]
  rfl

end AuxNs6858

section Construction
variable {γ Φ η ψ ζ : Type} [Fintype η] {s : ℕ}

private def auxDef_2838 (η : Type) : γ ⊕ Fin s → γ ⊕ (Fin s ⊕ η) := Sum.map id Sum.inl

private def mvpolyDef_127 (η : Type) (q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ) :=
  q.map (rename (auxDef_2838 η)).toRingHom

private def mvpolyProdDef_16 (k : η → ℕ) : MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ := ∏ j, X (Sum.inr (Sum.inr j))
    ^ k j

private def mvpolyDef_87 (η : Type) [Fintype η] (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (g : ℕ) :
    MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ :=
  rename (auxDef_2838 η) dl ^ (g + 2) * mvpolyProdDef_16 (fun _ => g * g + g + 1)

private def aux_sym_1845 (𝓜 : aux_sym_8528.AuxNs6735 γ s Φ Unit) (g : ℕ) (φ₁ : Φ) (a₁ : ℕ) (φ₂ : Φ) (a₂ : ℕ)
    (k : η → ℤ) :
    Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ) :=
  mvpolyDef_127 η (𝓜.el φ₁) ^ a₁ * mvpolyDef_127 η (𝓜.el φ₂) ^ a₂ *
    Polynomial.C (rename (auxDef_2838 η) 𝓜.dl ^ (g + 2 - a₁ - a₂) *
      mvpolyProdDef_16 fun j => (k j + (g * g + g + 1 : ℕ)).toNat)

private def optionDef_63 (𝓜 : aux_sym_8528.AuxNs6735 γ s Φ Unit) (𝒞 : AuxNs471 Φ η ψ ζ) (b D g : ℕ)
    :
    AuxNs3197 γ (Fin s ⊕ η) (ζ ⊕ Option Φ) (ψ × Φ) where
  D := mvpolyDef_87 η 𝓜.dl g
  W := mvpolyDef_127 η 𝓜.W
  z f := Sum.elim (fun i => (𝒞.z f.1 i).elim 0 fun μ => aux_sym_1845 𝓜 g μ.1 1 μ.1 0 μ.2)
    fun o => o.elim (aux_sym_1845 𝓜 g (𝓜.inv f.2) 1 (𝓜.inv f.2) 0 0) fun φ => aux_sym_1845 𝓜 g φ 1 (𝓜.inv f.2) 1 0
  β f := aux_sym_1845 𝓜 g (𝒞.β f.1).1 b f.2 D fun j => (b : ℤ) * (𝒞.β f.1).2 j
  monic := 𝓜.monic.1.map _

section Values
variable {S : Type} [CommRing S] (c : γ → S) (x : Fin s ⊕ η → S)

omit [Fintype η] in
private theorem eq_of_mvpoly_lem_197 (P : MvPolynomial (γ ⊕ Fin s) ℤ) :
    aux_sym_416 c x (rename (auxDef_2838 η) P) = aux_sym_416 c (fun l => x (.inl l)) P := by
  have h : Sum.elim c x ∘ auxDef_2838 η = Sum.elim c fun l => x (.inl l) := by
    funext i
    rcases i with i | i <;> rfl
  simp only [aux_sym_416, coe_eval₂Hom, eval₂_rename, h]

omit [Fintype η] in
private theorem eq_of_mvpoly_poly_lem_25 (Θ : S) (q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    mvpolyPolyEvalDef_8 c x Θ (mvpolyDef_127 η q) = mvpolyPolyEvalDef_8 c (fun l => x (.inl l)) Θ q := by
  unfold mvpolyPolyEvalDef_8 mvpolyDef_127
  rw [Polynomial.eval₂_map, show (aux_sym_416 c x).comp (rename (auxDef_2838 η)).toRingHom =
    aux_sym_416 c (fun l => x (.inl l)) from RingHom.ext fun P => eq_of_mvpoly_lem_197 c x P]

private theorem prod_eq_lem_51 (k : η → ℕ) : aux_sym_416 c x (mvpolyProdDef_16 k) = ∏ j, x (.inr j) ^ k
    j := by
  simp only [mvpolyProdDef_16, map_prod, map_pow, aux_sym_416, eval₂Hom_X', Sum.elim_inr]

private theorem prod_of_mvpoly_lem_3 (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (g : ℕ) :
    aux_sym_416 c x (mvpolyDef_87 η dl g) =
      aux_sym_416 c (fun l => x (.inl l)) dl ^ (g + 2) * ∏ j, x (.inr j) ^ (g * g + g + 1) := by
  rw [mvpolyDef_87, map_mul, map_pow, eq_of_mvpoly_lem_197, prod_eq_lem_51]

omit [Fintype η] in
private theorem eq_of_mvpoly_poly_lem_15 (Θ : S) (p q : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ)) :
    mvpolyPolyEvalDef_8 c x Θ (p * q) = mvpolyPolyEvalDef_8 c x Θ p * mvpolyPolyEvalDef_8 c x Θ q :=
        Polynomial.eval₂_mul _ _

omit [Fintype η] in
private theorem eq_of_mvpoly_poly_lem_23 (Θ : S) (p : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ)) (n : ℕ) :
    mvpolyPolyEvalDef_8 c x Θ (p ^ n) = mvpolyPolyEvalDef_8 c x Θ p ^ n := Polynomial.eval₂_pow _ _ _

omit [Fintype η] in
private theorem eq_of_mvpoly_lem_127 (Θ : S) (P : MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ) :
    mvpolyPolyEvalDef_8 c x Θ (Polynomial.C P) = aux_sym_416 c x P := Polynomial.eval₂_C _ _

variable (u : η → Sˣ) (hx : ∀ j, x (.inr j) = u j) (Θ : S) (v : Φ → S)
include hx

omit [Fintype η] in
private theorem aux_eq_lem_6355 {M : ℕ} (k : η → ℤ) (hk : ∀ j, 0 ≤ k j + M) (j : η) :
    ((u j ^ k j : Sˣ) : S) * x (.inr j) ^ M = x (.inr j) ^ (k j + M).toNat := by
  rw [hx, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast,
    ← zpow_natCast, ← zpow_add, Int.toNat_of_nonneg (hk j)]

private theorem aux_lem_5882 (𝓜 : aux_sym_8528.AuxNs6735 γ s Φ Unit) (g : ℕ)
    (aux_sym_6589 : ∀ f, aux_sym_416 c
             (fun l => x (.inl l)) 𝓜.dl * v f = mvpolyPolyEvalDef_8 c (fun l => x (.inl l)) Θ (𝓜.el
             f))
    (φ₁ : Φ) (a₁ : ℕ) (φ₂ : Φ) (a₂ : ℕ) (k : η → ℤ) (ha : a₁ + a₂ ≤ g + 2)
    (hk : ∀ j, 0 ≤ k j + (g * g + g + 1 : ℕ)) :
    mvpolyPolyEvalDef_8 c x Θ (aux_sym_1845 𝓜 g φ₁ a₁ φ₂ a₂ k) =
      aux_sym_416 c x (mvpolyDef_87 η 𝓜.dl g) * (v φ₁ ^ a₁ * v φ₂ ^ a₂ * ((∏ j, u j ^ k j : Sˣ) :
          S)) := by
  have aux_sym_8200 : ∏ j, x (.inr j) ^ (k j + (g * g + g + 1 : ℕ)).toNat =
      ((∏ j, u j ^ k j : Sˣ) : S) * ∏ j, x (.inr j) ^ (g * g + g + 1) := by
    rw [Units.coe_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => (aux_eq_lem_6355 x u hx k hk j).symm
  have hK : aux_sym_416 c (fun l => x (.inl l)) 𝓜.dl ^ (g + 2) =
      aux_sym_416 c (fun l => x (.inl l)) 𝓜.dl ^ (g + 2 - a₁ - a₂) *
        aux_sym_416 c
            (fun l => x (.inl l)) 𝓜.dl ^ a₁ * aux_sym_416 c (fun l => x (.inl l)) 𝓜.dl ^ a₂ := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  rw [aux_sym_1845, eq_of_mvpoly_poly_lem_15, eq_of_mvpoly_poly_lem_15, eq_of_mvpoly_poly_lem_23, eq_of_mvpoly_poly_lem_23, eq_of_mvpoly_lem_127, eq_of_mvpoly_poly_lem_25,
    eq_of_mvpoly_poly_lem_25, map_mul, map_pow, eq_of_mvpoly_lem_197, prod_eq_lem_51, prod_of_mvpoly_lem_3, ←
        aux_sym_6589, ← aux_sym_6589,
    aux_sym_8200, hK]
  ring

variable [Fintype ψ] [Fintype ζ]

private theorem aux_lem_16766 (𝓜 : aux_sym_8528.AuxNs6735 γ s Φ Unit) (𝒞 : AuxNs471 Φ η ψ ζ) {b D
    g : ℕ} (h𝒞 :
    𝒞.AuxNs32 g)
    (h_step_34884 : b + D ≤ g)
    (aux_sym_6589 : ∀ f, aux_sym_416 c
             (fun l => x (.inl l)) 𝓜.dl * v f = mvpolyPolyEvalDef_8 c (fun l => x (.inl l)) Θ (𝓜.el
             f))
    (f : ψ × Φ) :
    mvpolyPolyEvalDef_8 c x Θ ((optionDef_63 𝓜 𝒞 b D g).β f) =
      aux_sym_416 c x (mvpolyDef_87 η 𝓜.dl g) * 𝒞.auxDef_10592 b D v u f := by
  have hk : ∀ j, 0 ≤ (b : ℤ) * (𝒞.β f.1).2 j + (g * g + g + 1 : ℕ) := by
    intro j
    have h1 := (h𝒞.2 f.1 j).1
    have h2 : ((b : ℤ) * (𝒞.β f.1).2 j).natAbs ≤ g * g := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul (by omega) h1
    omega
  have aux_sym_5406 : ((∏ j, u j ^ (𝒞.β f.1).2 j : Sˣ) ^ b) = ∏ j, u j ^ ((b : ℤ) * (𝒞.β f.1).2 j) := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← zpow_natCast, ← zpow_mul, mul_comm]
  change mvpolyPolyEvalDef_8 c x Θ (aux_sym_1845 𝓜 g (𝒞.β f.1).1 b f.2 D
      fun j => (b : ℤ) * (𝒞.β f.1).2 j) = _
  rw [aux_lem_5882 c x u hx Θ v 𝓜 g aux_sym_6589 _ _ _ _ _ (by omega) hk]
  unfold AuxNs471.auxDef_10592 AuxNs471.aux_sym_5421 prodDef_66
  rw [mul_pow, ← Units.val_pow_eq_pow_val, aux_sym_5406]
  ring

private theorem of_option_lem_36 (𝓜 : aux_sym_8528.AuxNs6735 γ s Φ Unit) (𝒞 : AuxNs471 Φ η ψ ζ) {b D g :
    ℕ} (h𝒞 :
    𝒞.AuxNs32 g)
    (aux_sym_6589 : ∀ f, aux_sym_416 c
             (fun l => x (.inl l)) 𝓜.dl * v f = mvpolyPolyEvalDef_8 c (fun l => x (.inl l)) Θ (𝓜.el
             f))
    (f : ψ × Φ) (i : ζ ⊕ Option Φ) :
    mvpolyPolyEvalDef_8 c x Θ ((optionDef_63 𝓜 𝒞 b D g).z f i) =
      aux_sym_416 c x (mvpolyDef_87 η 𝓜.dl g) * 𝒞.optionDef_88 𝓜.inv v u f i := by
  have h0 : ∀ j, 0 ≤ (0 : η → ℤ) j + (g * g + g + 1 : ℕ) := fun j => by
    rw [Pi.zero_apply, zero_add]
    exact Int.natCast_nonneg _
  rcases i with i | o
  · change mvpolyPolyEvalDef_8 c x Θ ((𝒞.z f.1 i).elim 0
      fun μ => aux_sym_1845 𝓜 g μ.1 1 μ.1 0 μ.2) = _ * 𝒞.aux_sym_201 v u
      f.1 i
    unfold AuxNs471.aux_sym_201
    cases hz : 𝒞.z f.1 i with
    | none => simp [mvpolyPolyEvalDef_8]
    | some μ =>
      have hk : ∀ j, 0 ≤ μ.2 j + (g * g + g + 1 : ℕ) := by
        intro j
        have := (h𝒞.2 f.1 j).2 i μ hz
        have : g ≤ g * g + g + 1 := by omega
        omega
      simp only [Option.elim]
      rw [aux_lem_5882 c x u hx Θ v 𝓜 g aux_sym_6589 _ _ _ _ _ (by omega) hk, prodDef_66]
      ring
  · cases o with
    | none =>
      change mvpolyPolyEvalDef_8 c x Θ (aux_sym_1845 𝓜 g (𝓜.inv f.2) 1 (𝓜.inv f.2) 0 0) = _ * (1 * v (𝓜.inv
          f.2))
      rw [aux_lem_5882 c x u hx Θ v 𝓜 g aux_sym_6589 _ _ _ _ _ (by omega) h0]
      simp
    | some φ =>
      change mvpolyPolyEvalDef_8 c x Θ (aux_sym_1845 𝓜 g φ 1 (𝓜.inv f.2) 1 0) = _ * (v φ * v (𝓜.inv f.2))
      rw [aux_lem_5882 c x u hx Θ v 𝓜 g aux_sym_6589 _ _ _ _ _ (by omega) h0]
      simp

end Values
end Construction

section Bounds
variable {γ Φ η ψ ζ : Type} [Fintype γ] [Fintype Φ] [Fintype η] {s : ℕ}

omit [Fintype γ] [Fintype Φ] in
private theorem mvpoly_sum_le_lem_9 (k : η → ℕ) :
    (mvpolyProdDef_16 (γ := γ) (s := s) k).totalDegree ≤ ∑ j, k j :=
  (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun j _ =>
    (totalDegree_pow _ _).trans (by rw [totalDegree_X, mul_one]))

omit [Fintype γ] [Fintype Φ] in
private theorem aux_le_lem_10242 (k : η → ℕ) : mvpolyCoeffSumDef_18 (mvpolyProdDef_16 (γ := γ) (s := s) k) ≤ 1 :=
  (prod_le_of_mvpoly_finset_lem_3 _ _).trans ((Finset.prod_le_prod fun j _ =>
    (le_of_mvpoly_lem_84 _ _).trans (by rw [mvpoly_eq_lem_168, one_pow])).trans (by rw [Finset.prod_const_one]))

private theorem mvpoly_sum_le_lem_12 (𝓜 : aux_sym_8528.AuxNs6735 γ s Φ Unit) {g : ℕ} (h_step_55611 :
    AuxNs508.cardDef_18 g 𝓜) (r : ℕ) (k : η → ℕ)
    :
    (rename (auxDef_2838 η) 𝓜.dl ^ r * mvpolyProdDef_16 k).totalDegree ≤ r * g + ∑ j, k j ∧
      mvpolyCoeffSumDef_18 (rename (auxDef_2838 η) 𝓜.dl ^ r * mvpolyProdDef_16 k) ≤ 2 ^ (r * g) := by
  refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add ((totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left _ ((totalDegree_rename_le _ _).trans h_step_55611.2.1.1))) (mvpoly_sum_le_lem_9
        k)), ?_⟩
  calc _ ≤ mvpolyCoeffSumDef_18 (rename (auxDef_2838 η) 𝓜.dl ^ r) * mvpolyCoeffSumDef_18 (mvpolyProdDef_16 (γ := γ) (s := s) k) :=
      le_of_mvpoly_lem_131 _ _
    _ ≤ (2 ^ g) ^ r * 1 := Nat.mul_le_mul ((le_of_mvpoly_lem_84 _ _).trans
        (Nat.pow_le_pow_left ((le_of_mvpoly_lem_15 _ _).trans h_step_55611.2.1.2) r)) (aux_le_lem_10242 k)
    _ = 2 ^ (r * g) := by rw [mul_one, ← pow_mul, mul_comm]

private theorem sum_lem_113 (𝓜 : aux_sym_8528.AuxNs6735 γ s Φ Unit) {g : ℕ} (h_step_55611 :
    AuxNs508.cardDef_18 g 𝓜) (φ₁ : Φ) (a₁ : ℕ)
    (φ₂ : Φ) (a₂ : ℕ) (k : η → ℤ) :
    AuxNs302 (a₁ * g + a₂ * g + 0)
      (a₁ * g + a₂ * g + ((g + 2 - a₁ - a₂) * g + ∑ j, (k j + (g * g + g + 1 : ℕ)).toNat))
      (a₁ * (2 * g) + a₂ * (2 * g) + (g + 2 - a₁ - a₂) * g) (aux_sym_1845 𝓜 g φ₁ a₁ φ₂ a₂ k) := by
  have h_step_16731 : ∀ f, AuxNs302 g g (2 * g) (mvpolyDef_127 η (𝓜.el f)) := fun f =>
    (of_mvpoly_poly_lem_108 (h_step_55611.2.2.2.1 f)).of_mvpoly_poly_lem _
  have hC := mvpoly_sum_le_lem_12 𝓜 h_step_55611 (g + 2 - a₁ - a₂) fun j => (k j + (g * g + g + 1 : ℕ)).toNat
  exact (((h_step_16731 φ₁).pow a₁).mul ((h_step_16731 φ₂).pow a₂)).mul (of_mvpoly_lem_200 hC.1 hC.2)

private theorem of_card_lem_55 (𝓜 : aux_sym_8528.AuxNs6735 γ s Φ Unit) {g : ℕ} (h_step_55611 :
    AuxNs508.cardDef_18 g 𝓜)
    (hη : Fintype.card η ≤ g) (φ₁ : Φ) (a₁ : ℕ) (φ₂ : Φ) (a₂ : ℕ) (k : η → ℤ) (ha : a₁ + a₂ ≤ g + 2)
    (hk : ∀ j, (k j).natAbs ≤ g * g + g + 1) :
    AuxNs4315 (8 * (g + 2) ^ 3) (aux_sym_1845 𝓜 g φ₁ a₁ φ₂ a₂ k) := by
  have hsum : ∑ j, (k j + (g * g + g + 1 : ℕ)).toNat ≤ g * (2 * (g * g + g + 1)) :=
    calc _ ≤ ∑ _j : η, 2 * (g * g + g + 1) := Finset.sum_le_sum fun j _ => by have := hk j; omega
      _ = Fintype.card η * (2 * (g * g + g + 1)) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hη
  have hA : a₁ * g + a₂ * g ≤ (g + 2) * g := by rw [← add_mul]; exact Nat.mul_le_mul_right _ ha
  have hR : (g + 2 - a₁ - a₂) * g ≤ (g + 2) * g := Nat.mul_le_mul_right _ (by omega)
  have hA2 : a₁ * (2 * g) + a₂ * (2 * g) = 2 * (a₁ * g + a₂ * g) := by ring
  have hP : (g + 2) * g + (g + 2) * g + g * (2 * (g * g + g + 1)) ≤ 8 * (g + 2) ^ 3 := by
    nlinarith [Nat.zero_le (g * g), Nat.zero_le (g * g * g)]
  have hP' : 3 * ((g + 2) * g) ≤ 8 * (g + 2) ^ 3 := by
    nlinarith [Nat.zero_le (g * g), Nat.zero_le (g * g * g)]
  refine (sum_lem_113 𝓜 h_step_55611 φ₁ a₁ φ₂ a₂ k).of_mvpoly_poly_lem_29 ?_ ?_ ?_ <;> omega

private theorem of_card_lem_13 (𝓜 : aux_sym_8528.AuxNs6735 γ s Φ Unit) {g : ℕ} (h_step_55611 :
    AuxNs508.cardDef_18 g 𝓜)
    (hη : Fintype.card η ≤ g) : aux_sym_388 (8 * (g + 2) ^ 3) (mvpolyDef_87 η 𝓜.dl g) := by
  have h := mvpoly_sum_le_lem_12 (η := η) 𝓜 h_step_55611 (g + 2) fun _ => g * g + g + 1
  have hsum : ∑ _j : η, (g * g + g + 1) ≤ g * (g * g + g + 1) := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hη
  have hP : (g + 2) * g + g * (g * g + g + 1) ≤ 8 * (g + 2) ^ 3 := by
    nlinarith [Nat.zero_le (g * g), Nat.zero_le (g * g * g)]
  exact ⟨h.1.trans (by omega), h.2.trans (Nat.pow_le_pow_right two_pos (by nlinarith))⟩

end Bounds

private theorem of_mvpoly_poly_lem_7 {σ : Type} {a b : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h :
    AuxNs4315 a q)
    (hab : a ≤ b) : AuxNs4315 b q :=
  ⟨h.1.trans hab, fun k => ⟨(h.2 k).1.trans hab, (h.2 k).2.trans (Nat.pow_le_pow_right two_pos
      hab)⟩⟩

private theorem aux_lem_1077 {a : ℕ} {G G' : ℕ → ℕ} (h : AuxNs57 a G G') (g : ℕ) : 8 * (g + 2) ^ 3 ≤ G' g
    := by
  obtain ⟨⟨hmono, h_step_19720⟩, h_step_25556⟩ := h
  have aux_sym_6294 : ∀ y, y ≤ G y := fun y =>
    le_trans (by unfold aux_sym_6031; exact le_trans (by omega) (Nat.le_self_pow (by positivity) (a + y +
        2)))
      (h_step_19720 y)
  have aux_sym_6565 : ∀ n y, y ≤ G^[n] y := by
    intro n y
    induction n with
    | zero => exact le_rfl
    | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (aux_sym_6294 _)
  have h_step_21241 : 8 ≤ (g + 2) ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 2 ≤ g + 2 by
      omega) 3)
  have aux_sym_10106 : 6 ≤ (a + 10) ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 10 ≤ a + 10 by
      omega) 2)
  calc 8 * (g + 2) ^ 3 ≤ (g + 2) ^ 3 * (g + 2) ^ 3 := Nat.mul_le_mul_right _ h_step_21241
    _ = (g + 2) ^ 6 := by ring
    _ ≤ (g + 2) ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right (by omega) aux_sym_10106
    _ ≤ aux_sym_6031 a g := Nat.pow_le_pow_left (by omega) _
    _ ≤ G g := h_step_19720 g
    _ ≤ G (G^[8] g) := hmono (aux_sym_6565 8 g)
    _ = G^[9] g := (Function.iterate_succ_apply' G 8 g).symm
    _ ≤ G' g := h_step_25556 g

theorem aux_lem_13810 : AuxNs3273 wittPrimeOptionDef_2 := by
  intro a G G' aux_sym_5024 γ Φ η ψ ζ _ _ _ _ _ s 𝓜 𝒞 b D g h_step_55611 h𝒞 h_step_34884
  have hN := aux_lem_1077 aux_sym_5024 g
  have hη : Fintype.card η ≤ g := by have := h𝒞.1; omega
  refine ⟨optionDef_63 𝓜 𝒞 b D g, ⟨?_, ?_, fun f i => ?_, fun f => ?_⟩, ?_, ?_, ?_⟩
  · have h := of_card_lem_13 𝓜 h_step_55611 hη
    exact ⟨h.1.trans hN, h.2.trans (Nat.pow_le_pow_right two_pos hN)⟩
  · have hg : 2 * g ≤ G' g :=
      le_trans (by have := Nat.le_self_pow (n := 3) (by norm_num) (g + 2); omega) hN
    exact ((of_mvpoly_poly_lem_108 h_step_55611.2.2.1).of_mvpoly_poly_lem _).of_mvpoly_poly_lem_29 (by omega) (by omega) hg
  · refine of_mvpoly_poly_lem_7 ?_ hN
    rcases i with i | _ | φ
    · change AuxNs4315 _ ((𝒞.z f.1 i).elim 0 fun μ => aux_sym_1845 𝓜 g μ.1 1 μ.1 0 μ.2)
      cases hz : 𝒞.z f.1 i with
      | none => exact ⟨by simp, fun k => ⟨by simp, by simp⟩⟩
      | some μ =>
        refine of_card_lem_55 𝓜 h_step_55611 hη _ _ _ _ _ (by omega) fun j => ?_
        have := (h𝒞.2 f.1 j).2 i μ hz
        omega
    · exact of_card_lem_55 𝓜 h_step_55611 hη _ _ _ _ _ (by omega) fun j => by simp
    · exact of_card_lem_55 𝓜 h_step_55611 hη _ _ _ _ _ (by omega) fun j => by simp
  · refine of_mvpoly_poly_lem_7 (of_card_lem_55 𝓜 h_step_55611 hη _ _ _ _ _ (by omega) fun j => ?_) hN
    have h1 := (h𝒞.2 f.1 j).1
    have h2 : ((b : ℤ) * (𝒞.β f.1).2 j).natAbs ≤ g * g := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul (by omega) h1
    omega
  · intro I hI S _ c x Θ hc hD hW
    have hdl : aux_sym_416 c (fun l => x (.inl l)) 𝓜.dl ≠ 0 := by
      intro h0
      apply hD
      change aux_sym_416 c x (mvpolyDef_87 η 𝓜.dl g) = 0
      rw [prod_of_mvpoly_lem_3, h0, zero_pow (by omega), zero_mul]
    have hW' : mvpolyPolyEvalDef_8 c (fun l => x (.inl l)) Θ 𝓜.W = 0 := (eq_of_mvpoly_poly_lem_25 c x Θ
        𝓜.W).symm.trans hW
    obtain ⟨h1, -⟩ := hI S c _ Θ (fun f => mvpolyPolyEvalDef_8 c (fun l => x (.inl l)) Θ (𝓜.el f) /
      aux_sym_416 c (fun l => x (.inl l)) 𝓜.dl) hc (isUnit_iff_ne_zero.2 hdl) hW' fun f =>
          mul_div_cancel₀ _ hdl
    change mvpolyPolyEvalDef_8 c x Θ (Polynomial.derivative (mvpolyDef_127 η 𝓜.W)) ≠ 0
    rw [mvpolyDef_127, Polynomial.derivative_map, ← mvpolyDef_127, eq_of_mvpoly_poly_lem_25]
    exact h1.ne_zero
  · intro p _ n e c aux_sym_9871
    obtain ⟨m, A, P, h, hh, aux_sym_8921, h_step_14678, hsum⟩ := aux_sym_9871
    choose R hR h_step_33053 using fun i => (h_step_14678 i).2
    refine ⟨m, A, R, h, hh, aux_sym_8921, fun i => ⟨(h_step_14678 i).1, hR i⟩, ?_⟩
    intro S _ _ _ x Θ β Z c' hD hW aux_sym_5944 hβ
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (aux_sym_7932 p) S).injective p
    have h_step_32482 : IsUnit (aux_sym_416 c' x (mvpolyDef_87 η 𝓜.dl g)) :=
        WittVector.isUnit_of_coeff_zero_ne_zero
        _ hD
    have h_step_52837 := h_step_32482
    rw [prod_of_mvpoly_lem_3] at h_step_52837
    have hdl : IsUnit (aux_sym_416 c' (fun l => x (.inl l)) 𝓜.dl) :=
      isUnit_of_dvd_unit (dvd_mul_of_dvd_left (dvd_pow_self _ (show g + 2 ≠ 0 by omega)) _) h_step_52837
    have hxu : ∀ j, IsUnit (x (.inr j)) := fun j => isUnit_of_dvd_unit (dvd_mul_of_dvd_right
      ((dvd_pow_self (x (.inr j)) (show g * g + g + 1 ≠ 0 by omega)).trans (Finset.dvd_prod_of_mem
          (fun j => x (.inr j) ^ (g * g + g + 1)) (Finset.mem_univ j))) _) h_step_52837
    let u : η → (WittVector p S)ˣ := fun j => (hxu j).unit
    have hx : ∀ j, x (.inr j) = u j := fun j => (hxu j).unit_spec.symm
    let v : aux_sym_3628 p Φ S :=
        fun f => ↑hdl.unit⁻¹ * mvpolyPolyEvalDef_8 c' (fun l => x (.inl l)) Θ (𝓜.el f)
    have aux_sym_6589 : ∀ f, aux_sym_416 c' (fun l => x (.inl l)) 𝓜.dl * v f =
        mvpolyPolyEvalDef_8 c' (fun l => x (.inl l)) Θ (𝓜.el f) := fun f => by
      simp only [v]
      rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]
    have aux_sym_2202 : AuxNs2342 𝓜 p c (fun l => x (.inl l)) Θ v :=
      ⟨hdl, (eq_of_mvpoly_poly_lem_25 c' x Θ 𝓜.W).symm.trans hW, aux_sym_6589⟩
    refine ⟨fun i => ev (aux_sym_7932 p) _ v (P i), fun i f => ?_, hsum S _ Θ v aux_sym_2202⟩
    change ev (aux_sym_7932 p) _ v (P i) = _
    rw [h_step_33053 i f S _ Θ v u aux_sym_2202]
    have h_step_23073 : β f = 𝒞.auxDef_10592 b D v u f :=
      h_step_32482.mul_left_cancel ((hβ f).trans (aux_lem_16766 c' x u hx Θ v 𝓜 𝒞 h𝒞 h_step_34884 aux_sym_6589 f))
    have h_step_12450 : ∀ i, Z f i = 𝒞.optionDef_88 𝓜.inv v u f i := fun i => by
      have h1 : aux_sym_416 c' x (mvpolyDef_87 η 𝓜.dl g) * Z f i = mvpolyPolyEvalDef_8 c' x Θ
          ((optionDef_63 𝓜 𝒞 b D
          g).z f i) :=
        aux_sym_5944 f i
      rw [of_option_lem_36 c' x u hx Θ v 𝓜 𝒞 h𝒞 aux_sym_6589 f i] at h1
      exact h_step_32482.mul_left_cancel h1
    have h_step_10056 : Z f = 𝒞.optionDef_88 𝓜.inv v u f := funext h_step_12450
    rw [h_step_23073, h_step_10056]
  · intro F _ c t ϑ v u hP x
    have hdl : aux_sym_416 c t 𝓜.dl ≠ 0 := hP.1.ne_zero
    have hx : ∀ j, x (.inr j) = u j := fun j => rfl
    have aux_sym_6589 : ∀ f, aux_sym_416 c (fun l => x (.inl l)) 𝓜.dl * v f =
        mvpolyPolyEvalDef_8 c (fun l => x (.inl l)) ϑ (𝓜.el f) := hP.2.2
    have hD0 : aux_sym_416 c x (mvpolyDef_87 η 𝓜.dl g) ≠ 0 := by
      rw [prod_of_mvpoly_lem_3]
      exact mul_ne_zero (pow_ne_zero _ hdl)
        (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (by rw [hx]; exact (u j).ne_zero))
    refine ⟨hD0, (eq_of_mvpoly_poly_lem_25 c x ϑ 𝓜.W).trans hP.2.1, fun f i => ?_, fun f => ?_⟩
    · rw [of_option_lem_36 c x u hx ϑ v 𝓜 𝒞 h𝒞 aux_sym_6589 f i]
      exact mul_div_cancel_left₀ _ hD0
    · rw [aux_lem_16766 c x u hx ϑ v 𝓜 𝒞 h𝒞 h_step_34884 aux_sym_6589 f]
      exact mul_div_cancel_left₀ _ hD0

end aux_sym_4781.aux_sym_9190.AuxNs896
