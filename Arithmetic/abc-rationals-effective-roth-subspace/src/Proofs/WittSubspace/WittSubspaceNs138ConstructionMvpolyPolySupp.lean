import Proofs.WittSubspace.WittSubspaceNs138AtPrimeWittSubspaceAt
import Proofs.PolynomialRings.ExplicitBoundsMvpolyPolySupp

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
open Arithmetic2 Arithmetic2.V PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.V.EffectiveForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

section ConvexMeasureNs2232
variable {σ : Type}

private def IsMvpolyPolySuppLePred22 (q : Polynomial (MvPolynomial σ ℤ)) : ℕ := ∑ k ∈ q.support, mvpolyPolySuppDef_48 (q.coeff k)

private theorem coeff_sum_mem_of_mvpoly_poly_lem_2 {q : Polynomial (MvPolynomial σ ℤ)} {t : Finset ℕ}
    (h : q.support ⊆ t) : IsMvpolyPolySuppLePred22 q = ∑ k ∈ t, mvpolyPolySuppDef_48 (q.coeff k) := by
  unfold IsMvpolyPolySuppLePred22
  refine Finset.sum_subset h fun k _ hk => ?_
  rw [Polynomial.notMem_support_iff.1 hk, mvpoly_poly_eq_zero_lem_252]

private theorem coeff_le_of_mvpoly_poly_lem_38 (q : Polynomial (MvPolynomial σ ℤ)) (k : ℕ) :
    mvpolyPolySuppDef_48 (q.coeff k) ≤ IsMvpolyPolySuppLePred22 q := by
  by_cases hk : k ∈ q.support
  · exact Finset.single_le_sum (f := fun k => mvpolyPolySuppDef_48 (q.coeff k)) (fun _ _ => Nat.zero_le _) hk
  · rw [Polynomial.notMem_support_iff.1 hk, mvpoly_poly_eq_zero_lem_252]
    exact Nat.zero_le _

private theorem combinatorics_graph_le_of_mvpoly_poly_lem_62 (p q : Polynomial (MvPolynomial σ ℤ)) :
    IsMvpolyPolySuppLePred22 (p + q) ≤ IsMvpolyPolySuppLePred22 p + IsMvpolyPolySuppLePred22 q := by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem_2 (Polynomial.support_add : (p + q).support ⊆ p.support ∪ q.support),
    coeff_sum_mem_of_mvpoly_poly_lem_2 (Finset.subset_union_left : p.support ⊆ p.support ∪ q.support),
    coeff_sum_mem_of_mvpoly_poly_lem_2 (Finset.subset_union_right : q.support ⊆ p.support ∪ q.support),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => by rw [Polynomial.coeff_add]; exact mvpoly_poly_supp_le_lem_46 _ _

private theorem sum_le_of_mvpoly_poly_lem_34 {ι : Type} (t : Finset ι) (f : ι → Polynomial (MvPolynomial σ ℤ)) :
    IsMvpolyPolySuppLePred22 (∑ i ∈ t, f i) ≤ ∑ i ∈ t, IsMvpolyPolySuppLePred22 (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [IsMvpolyPolySuppLePred22]
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (combinatorics_graph_le_of_mvpoly_poly_lem_62 _ _).trans (Nat.add_le_add_left ih _)

private theorem mvpoly_poly_supp_le_lem_102 (n : ℕ) (P : MvPolynomial σ ℤ) :
    IsMvpolyPolySuppLePred22 (Polynomial.monomial n P) ≤ mvpolyPolySuppDef_48 P := by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem_2 (Polynomial.support_monomial_subset n P), Finset.sum_singleton,
    Polynomial.coeff_monomial_same]

private theorem combinatorics_graph_le_of_mvpoly_poly_lem_26 (p q : Polynomial (MvPolynomial σ ℤ)) :
    IsMvpolyPolySuppLePred22 (p * q) ≤ IsMvpolyPolySuppLePred22 p * IsMvpolyPolySuppLePred22 q := by
  calc IsMvpolyPolySuppLePred22 (p * q)
      ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, mvpolyPolySuppDef_48 (p.coeff i) * mvpolyPolySuppDef_48 (q.coeff j) := by
        rw [Polynomial.mul_eq_sum_sum]
        refine (sum_le_of_mvpoly_poly_lem_34 _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [Polynomial.sum_def]
        refine (sum_le_of_mvpoly_poly_lem_34 _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        exact (mvpoly_poly_supp_le_lem_102 _ _).trans (mvpoly_poly_le_lem_272 _ _)
    _ = IsMvpolyPolySuppLePred22 p * IsMvpolyPolySuppLePred22 q := by unfold IsMvpolyPolySuppLePred22; rw [Finset.sum_mul_sum]

private def Sized2 (d t w : ℕ) (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ d ∧ (∀ k, (q.coeff k).totalDegree ≤ t) ∧ IsMvpolyPolySuppLePred22 q ≤ 2 ^ w

private theorem Sized2.mono {d t w d' t' w' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : Sized2 d t
    w q)
    (hd : d ≤ d') (ht : t ≤ t') (hw : w ≤ w') : Sized2 d' t' w' q :=
  ⟨h.1.trans hd, fun k => (h.2.1 k).trans ht, h.2.2.trans (Nat.pow_le_pow_right two_pos hw)⟩

private theorem Sized2.mul {d t w d' t' w' : ℕ} {p q : Polynomial (MvPolynomial σ ℤ)} (h : Sized2 d t
    w p)
    (h' : Sized2 d' t' w' q) : Sized2 (d + d') (t + t') (w + w') (p * q) := by
  refine ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add h.1 h'.1), fun k => ?_, ?_⟩
  · rw [Polynomial.coeff_mul]
    exact totalDegree_finsetSum_le fun x _ =>
      (totalDegree_mul _ _).trans (Nat.add_le_add (h.2.1 _) (h'.2.1 _))
  · rw [pow_add]
    exact (combinatorics_graph_le_of_mvpoly_poly_lem_26 p q).trans (Nat.mul_le_mul h.2.2 h'.2.2)

private theorem poly_prop_of_mvpoly_lem_16 {t w : ℕ} {P : MvPolynomial σ ℤ} (ht : P.totalDegree ≤ t) (hw : mvpolyPolySuppDef_48 P ≤
    2 ^ w) :
    Sized2 0 t w (Polynomial.C P) := by
  refine ⟨(Polynomial.natDegree_C P).le, fun k => ?_, ?_⟩
  · rw [Polynomial.coeff_C]
    split_ifs
    exacts [ht, by simp]
  · rw [← Polynomial.monomial_zero_left]
    exact (mvpoly_poly_supp_le_lem_102 0 P).trans hw

private theorem Sized2.pow {d t w : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : Sized2 d t w q) (n :
    ℕ) :
    Sized2 (n * d) (n * t) (n * w) (q ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, ← Polynomial.C_1]
    simpa using poly_prop_of_mvpoly_lem_16 (σ := σ) (t := 0) (w := 0) (P := 1) (by simp) (by rw [mvpoly_poly_prod_le_lem_10]; simp)
  | succ n ih =>
    rw [pow_succ]
    exact (ih.mul h).mono (Nat.succ_mul n d).ge (Nat.succ_mul n t).ge (Nat.succ_mul n w).ge

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_990 {g : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : PolynomialRingsNs1488 g
    q) :
    Sized2 g g (2 * g) q := by
  refine ⟨h.1, fun k => (h.2 k).1, ?_⟩
  calc IsMvpolyPolySuppLePred22 q = ∑ k ∈ Finset.range (g + 1), mvpolyPolySuppDef_48 (q.coeff k) :=
        coeff_sum_mem_of_mvpoly_poly_lem_2 fun k hk => Finset.mem_range.2
          (Nat.lt_succ_of_le ((Polynomial.le_natDegree_of_mem_supp k hk).trans h.1))
    _ ≤ ∑ _k ∈ Finset.range (g + 1), 2 ^ g := Finset.sum_le_sum fun k _ => (h.2 k).2
    _ = (g + 1) * 2 ^ g := by simp
    _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
    _ = 2 ^ (2 * g) := by rw [two_mul, pow_add]

private theorem Sized2.witt_subspace_prop_of_mvpoly_poly_lem_90 {d t w B : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : Sized2 d t
    w q)
    (hd : d ≤ B) (ht : t ≤ B) (hw : w ≤ B) : PolynomialRingsNs1488 B q :=
  ⟨h.1.trans hd, fun k => ⟨(h.2.1 k).trans ht,
    ((coeff_le_of_mvpoly_poly_lem_38 q k).trans h.2.2).trans (Nat.pow_le_pow_right two_pos hw)⟩⟩

private theorem mvpoly_poly_supp_le_lem_30 {α β : Type} (f : α → β) (P : MvPolynomial α ℤ) :
    mvpolyPolySuppDef_48 (rename f P) ≤ mvpolyPolySuppDef_48 P := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine (sum_le_of_mvpoly_poly_lem_54 _ _).trans ?_
  change _ ≤ ∑ a ∈ P.support, (P.coeff a).natAbs
  exact Finset.sum_le_sum fun a _ => by rw [rename_monomial, mvpoly_poly_supp_eq_zero_lem_6]

private theorem Sized2.witt_subspace_prop_of_mvpoly_poly_lem {τ : Type} (e : σ → τ) {d t w : ℕ} {q : Polynomial (MvPolynomial σ
    ℤ)}
    (h : Sized2 d t w q) : Sized2 d t w (q.map (rename e).toRingHom) := by
  refine ⟨Polynomial.natDegree_map_le.trans h.1, fun k => ?_, ?_⟩
  · rw [Polynomial.coeff_map]
    exact (totalDegree_rename_le _ _).trans (h.2.1 k)
  · refine le_trans ?_ h.2.2
    rw [coeff_sum_mem_of_mvpoly_poly_lem_2 (Polynomial.support_map_subset _ q)]
    exact Finset.sum_le_sum fun k _ => by rw [Polynomial.coeff_map]; exact mvpoly_poly_supp_le_lem_30 _ _

private theorem mvpoly_poly_matrix_le_lem_12 (i : σ) : mvpolyPolySuppDef_48 (X i : MvPolynomial σ ℤ) = 1 := by
  rw [X, mvpoly_poly_supp_eq_zero_lem_6]
  rfl

end ConvexMeasureNs2232

section Construction
variable {γ Φ η ψ ζ : Type} [Fintype η] {s : ℕ}

private def wittSubspaceDef_236 (η : Type) : γ ⊕ Fin s → γ ⊕ (Fin s ⊕ η) := Sum.map id Sum.inl

private def mvpolyPolyDef_554 (η : Type) (q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ) :=
  q.map (rename (wittSubspaceDef_236 η)).toRingHom

private def mvpolyPolyProdDef_46 (k : η → ℕ) : MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ := ∏ j, X (Sum.inr (Sum.inr j))
    ^ k j

private def mvpolyPolyMvpolyDef_94 (η : Type) [Fintype η] (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (g : ℕ) :
    MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ :=
  rename (wittSubspaceDef_236 η) dl ^ (g + 2) * mvpolyPolyProdDef_46 (fun _ => g * g + g + 1)

private def coreArithmeticDef_472 (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ Unit) (g : ℕ) (φ₁ : Φ) (a₁ : ℕ) (φ₂ : Φ) (a₂ : ℕ)
    (k : η → ℤ) :
    Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ) :=
  mvpolyPolyDef_554 η (𝓜.el φ₁) ^ a₁ * mvpolyPolyDef_554 η (𝓜.el φ₂) ^ a₂ *
    Polynomial.C (rename (wittSubspaceDef_236 η) 𝓜.dl ^ (g + 2 - a₁ - a₂) *
      mvpolyPolyProdDef_46 fun j => (k j + (g * g + g + 1 : ℕ)).toNat)

private def wittSubspaceDef_426 (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ Unit) (𝒞 : WittSubspaceAtPrimeNs Φ η ψ ζ) (b D g : ℕ)
    :
    WittSubspaceNs526 γ (Fin s ⊕ η) (ζ ⊕ Option Φ) (ψ × Φ) where
  D := mvpolyPolyMvpolyDef_94 η 𝓜.dl g
  W := mvpolyPolyDef_554 η 𝓜.W
  z f := Sum.elim (fun i => (𝒞.z f.1 i).elim 0 fun μ => coreArithmeticDef_472 𝓜 g μ.1 1 μ.1 0 μ.2)
    fun o => o.elim (coreArithmeticDef_472 𝓜 g (𝓜.inv f.2) 1 (𝓜.inv f.2) 0 0) fun φ => coreArithmeticDef_472 𝓜 g φ 1 (𝓜.inv f.2) 1 0
  β f := coreArithmeticDef_472 𝓜 g (𝒞.β f.1).1 b f.2 D fun j => (b : ℤ) * (𝒞.β f.1).2 j
  monic := 𝓜.monic.1.map _

section Values
variable {S : Type} [CommRing S] (c : γ → S) (x : Fin s ⊕ η → S)

omit [Fintype η] in
private theorem witt_subspace_eq_of_mvpoly_poly_lem_282 (P : MvPolynomial (γ ⊕ Fin s) ℤ) :
    mvpolyPolyDef_56 c x (rename (wittSubspaceDef_236 η) P) = mvpolyPolyDef_56 c (fun l => x (.inl l)) P := by
  have h : Sum.elim c x ∘ wittSubspaceDef_236 η = Sum.elim c fun l => x (.inl l) := by
    funext i
    rcases i with i | i <;> rfl
  simp only [mvpolyPolyDef_56, coe_eval₂Hom, eval₂_rename, h]

omit [Fintype η] in
private theorem witt_subspace_eq_of_mvpoly_poly_lem_182 (Θ : S) (q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    mvpolyPolyDef_1012 c x Θ (mvpolyPolyDef_554 η q) = mvpolyPolyDef_1012 c (fun l => x (.inl l)) Θ q := by
  unfold mvpolyPolyDef_1012 mvpolyPolyDef_554
  rw [Polynomial.eval₂_map, show (mvpolyPolyDef_56 c x).comp (rename (wittSubspaceDef_236 η)).toRingHom =
    mvpolyPolyDef_56 c (fun l => x (.inl l)) from RingHom.ext fun P => witt_subspace_eq_of_mvpoly_poly_lem_282 c x P]

private theorem mvpoly_poly_prod_eq_lem_14 (k : η → ℕ) : mvpolyPolyDef_56 c x (mvpolyPolyProdDef_46 k) = ∏ j, x (.inr j) ^ k
    j := by
  simp only [mvpolyPolyProdDef_46, map_prod, map_pow, mvpolyPolyDef_56, eval₂Hom_X', Sum.elim_inr]

private theorem prod_eq_of_mvpoly_poly_lem_32 (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (g : ℕ) :
    mvpolyPolyDef_56 c x (mvpolyPolyMvpolyDef_94 η dl g) =
      mvpolyPolyDef_56 c (fun l => x (.inl l)) dl ^ (g + 2) * ∏ j, x (.inr j) ^ (g * g + g + 1) := by
  rw [mvpolyPolyMvpolyDef_94, map_mul, map_pow, witt_subspace_eq_of_mvpoly_poly_lem_282, mvpoly_poly_prod_eq_lem_14]

omit [Fintype η] in
private theorem polynomial_rings_eq_of_mvpoly_poly_lem_388 (Θ : S) (p q : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ)) :
    mvpolyPolyDef_1012 c x Θ (p * q) = mvpolyPolyDef_1012 c x Θ p * mvpolyPolyDef_1012 c x Θ q :=
        Polynomial.eval₂_mul _ _

omit [Fintype η] in
private theorem witt_subspace_eq_of_mvpoly_poly_lem_180 (Θ : S) (p : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ)) (n : ℕ) :
    mvpolyPolyDef_1012 c x Θ (p ^ n) = mvpolyPolyDef_1012 c x Θ p ^ n := Polynomial.eval₂_pow _ _ _

omit [Fintype η] in
private theorem polynomial_rings_eq_of_mvpoly_poly_lem_576 (Θ : S) (P : MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ) :
    mvpolyPolyDef_1012 c x Θ (Polynomial.C P) = mvpolyPolyDef_56 c x P := Polynomial.eval₂_C _ _

variable (u : η → Sˣ) (hx : ∀ j, x (.inr j) = u j) (Θ : S) (v : Φ → S)
include hx

omit [Fintype η] in
private theorem witt_subspace_eq_lem_1334 {M : ℕ} (k : η → ℤ) (hk : ∀ j, 0 ≤ k j + M) (j : η) :
    ((u j ^ k j : Sˣ) : S) * x (.inr j) ^ M = x (.inr j) ^ (k j + M).toNat := by
  rw [hx, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast,
    ← zpow_natCast, ← zpow_add, Int.toNat_of_nonneg (hk j)]

private theorem witt_subspace_eq_of_mvpoly_poly_lem_84 (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ Unit) (g : ℕ)
    (core_arithmetic_eq_lem_15176 : ∀ f, mvpolyPolyDef_56 c
             (fun l => x (.inl l)) 𝓜.dl * v f = mvpolyPolyDef_1012 c (fun l => x (.inl l)) Θ (𝓜.el
             f))
    (φ₁ : Φ) (a₁ : ℕ) (φ₂ : Φ) (a₂ : ℕ) (k : η → ℤ) (ha : a₁ + a₂ ≤ g + 2)
    (hk : ∀ j, 0 ≤ k j + (g * g + g + 1 : ℕ)) :
    mvpolyPolyDef_1012 c x Θ (coreArithmeticDef_472 𝓜 g φ₁ a₁ φ₂ a₂ k) =
      mvpolyPolyDef_56 c x (mvpolyPolyMvpolyDef_94 η 𝓜.dl g) * (v φ₁ ^ a₁ * v φ₂ ^ a₂ * ((∏ j, u j ^ k j : Sˣ) :
          S)) := by
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ j, x (.inr j) ^ (k j + (g * g + g + 1 : ℕ)).toNat =
      ((∏ j, u j ^ k j : Sˣ) : S) * ∏ j, x (.inr j) ^ (g * g + g + 1) := by
    rw [Units.coe_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => (witt_subspace_eq_lem_1334 x u hx k hk j).symm
  have hK : mvpolyPolyDef_56 c (fun l => x (.inl l)) 𝓜.dl ^ (g + 2) =
      mvpolyPolyDef_56 c (fun l => x (.inl l)) 𝓜.dl ^ (g + 2 - a₁ - a₂) *
        mvpolyPolyDef_56 c
            (fun l => x (.inl l)) 𝓜.dl ^ a₁ * mvpolyPolyDef_56 c (fun l => x (.inl l)) 𝓜.dl ^ a₂ := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  rw [coreArithmeticDef_472, polynomial_rings_eq_of_mvpoly_poly_lem_388, polynomial_rings_eq_of_mvpoly_poly_lem_388, witt_subspace_eq_of_mvpoly_poly_lem_180, witt_subspace_eq_of_mvpoly_poly_lem_180, polynomial_rings_eq_of_mvpoly_poly_lem_576, witt_subspace_eq_of_mvpoly_poly_lem_182,
    witt_subspace_eq_of_mvpoly_poly_lem_182, map_mul, map_pow, witt_subspace_eq_of_mvpoly_poly_lem_282, mvpoly_poly_prod_eq_lem_14, prod_eq_of_mvpoly_poly_lem_32, ←
        core_arithmetic_eq_lem_15176, ← core_arithmetic_eq_lem_15176,
    mvpoly_poly_tot_deg_le_lem_206, hK]
  ring

variable [Fintype ψ] [Fintype ζ]

private theorem witt_subspace_eq_lem_1800 (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ Unit) (𝒞 : WittSubspaceAtPrimeNs Φ η ψ ζ) {b D
    g : ℕ} (h𝒞 :
    𝒞.PolynomialRingsNs10 g)
    (h_step_hyp_39484 : b + D ≤ g)
    (core_arithmetic_eq_lem_15176 : ∀ f, mvpolyPolyDef_56 c
             (fun l => x (.inl l)) 𝓜.dl * v f = mvpolyPolyDef_1012 c (fun l => x (.inl l)) Θ (𝓜.el
             f))
    (f : ψ × Φ) :
    mvpolyPolyDef_1012 c x Θ ((wittSubspaceDef_426 𝓜 𝒞 b D g).β f) =
      mvpolyPolyDef_56 c x (mvpolyPolyMvpolyDef_94 η 𝓜.dl g) * 𝒞.wittSubspaceDef_800 b D v u f := by
  have hk : ∀ j, 0 ≤ (b : ℤ) * (𝒞.β f.1).2 j + (g * g + g + 1 : ℕ) := by
    intro j
    have h1 := (h𝒞.2 f.1 j).1
    have h2 : ((b : ℤ) * (𝒞.β f.1).2 j).natAbs ≤ g * g := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul (by omega) h1
    omega
  have deriv_coeff_nat_deg_le_lem_6 : ((∏ j, u j ^ (𝒞.β f.1).2 j : Sˣ) ^ b) = ∏ j, u j ^ ((b : ℤ) * (𝒞.β f.1).2 j) := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← zpow_natCast, ← zpow_mul, mul_comm]
  change mvpolyPolyDef_1012 c x Θ (coreArithmeticDef_472 𝓜 g (𝒞.β f.1).1 b f.2 D
      fun j => (b : ℤ) * (𝒞.β f.1).2 j) = _
  rw [witt_subspace_eq_of_mvpoly_poly_lem_84 c x u hx Θ v 𝓜 g core_arithmetic_eq_lem_15176 _ _ _ _ _ (by omega) hk]
  unfold WittSubspaceAtPrimeNs.wittSubspaceDef_800 WittSubspaceAtPrimeNs.wittSubspaceDef_534 prodDef_142
  rw [mul_pow, ← Units.val_pow_eq_pow_val, deriv_coeff_nat_deg_le_lem_6]
  ring

private theorem witt_subspace_eq_lem_2448 (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ Unit) (𝒞 : WittSubspaceAtPrimeNs Φ η ψ ζ) {b D g :
    ℕ} (h𝒞 :
    𝒞.PolynomialRingsNs10 g)
    (core_arithmetic_eq_lem_15176 : ∀ f, mvpolyPolyDef_56 c
             (fun l => x (.inl l)) 𝓜.dl * v f = mvpolyPolyDef_1012 c (fun l => x (.inl l)) Θ (𝓜.el
             f))
    (f : ψ × Φ) (i : ζ ⊕ Option Φ) :
    mvpolyPolyDef_1012 c x Θ ((wittSubspaceDef_426 𝓜 𝒞 b D g).z f i) =
      mvpolyPolyDef_56 c x (mvpolyPolyMvpolyDef_94 η 𝓜.dl g) * 𝒞.wittPrimeDef_16 𝓜.inv v u f i := by
  have h0 : ∀ j, 0 ≤ (0 : η → ℤ) j + (g * g + g + 1 : ℕ) := fun j => by
    rw [Pi.zero_apply, zero_add]
    exact Int.natCast_nonneg _
  rcases i with i | o
  · change mvpolyPolyDef_1012 c x Θ ((𝒞.z f.1 i).elim 0
      fun μ => coreArithmeticDef_472 𝓜 g μ.1 1 μ.1 0 μ.2) = _ * 𝒞.wittSubspaceDef_20 v u
      f.1 i
    unfold WittSubspaceAtPrimeNs.wittSubspaceDef_20
    cases hz : 𝒞.z f.1 i with
    | none => simp [mvpolyPolyDef_1012]
    | some μ =>
      have hk : ∀ j, 0 ≤ μ.2 j + (g * g + g + 1 : ℕ) := by
        intro j
        have := (h𝒞.2 f.1 j).2 i μ hz
        have : g ≤ g * g + g + 1 := by omega
        omega
      simp only [Option.elim]
      rw [witt_subspace_eq_of_mvpoly_poly_lem_84 c x u hx Θ v 𝓜 g core_arithmetic_eq_lem_15176 _ _ _ _ _ (by omega) hk, prodDef_142]
      ring
  · cases o with
    | none =>
      change mvpolyPolyDef_1012 c x Θ (coreArithmeticDef_472 𝓜 g (𝓜.inv f.2) 1 (𝓜.inv f.2) 0 0) = _ * (1 * v (𝓜.inv
          f.2))
      rw [witt_subspace_eq_of_mvpoly_poly_lem_84 c x u hx Θ v 𝓜 g core_arithmetic_eq_lem_15176 _ _ _ _ _ (by omega) h0]
      simp
    | some φ =>
      change mvpolyPolyDef_1012 c x Θ (coreArithmeticDef_472 𝓜 g φ 1 (𝓜.inv f.2) 1 0) = _ * (v φ * v (𝓜.inv f.2))
      rw [witt_subspace_eq_of_mvpoly_poly_lem_84 c x u hx Θ v 𝓜 g core_arithmetic_eq_lem_15176 _ _ _ _ _ (by omega) h0]
      simp

end Values
end Construction

section Bounds
variable {γ Φ η ψ ζ : Type} [Fintype γ] [Fintype Φ] [Fintype η] {s : ℕ}

omit [Fintype γ] [Fintype Φ] in
private theorem witt_subspace_prop_lem_414 (k : η → ℕ) :
    (mvpolyPolyProdDef_46 (γ := γ) (s := s) k).totalDegree ≤ ∑ j, k j :=
  (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun j _ =>
    (totalDegree_pow _ _).trans (by rw [totalDegree_X, mul_one]))

omit [Fintype γ] [Fintype Φ] in
private theorem tot_deg_sum_le_lem_16 (k : η → ℕ) : mvpolyPolySuppDef_48 (mvpolyPolyProdDef_46 (γ := γ) (s := s) k) ≤ 1 :=
  (prod_le_of_mvpoly_poly_lem_6 _ _).trans ((Finset.prod_le_prod fun j _ =>
    (mvpoly_poly_le_lem_182 _ _).trans (by rw [mvpoly_poly_matrix_le_lem_12, one_pow])).trans (by rw [Finset.prod_const_one]))

private theorem tot_deg_sum_le_lem_8 (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ Unit) {g : ℕ} (h_step_hyp_62824 :
    WittSubspaceNs86.IsWittSubspacePropPred4 g 𝓜) (r : ℕ) (k : η → ℕ)
    :
    (rename (wittSubspaceDef_236 η) 𝓜.dl ^ r * mvpolyPolyProdDef_46 k).totalDegree ≤ r * g + ∑ j, k j ∧
      mvpolyPolySuppDef_48 (rename (wittSubspaceDef_236 η) 𝓜.dl ^ r * mvpolyPolyProdDef_46 k) ≤ 2 ^ (r * g) := by
  refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add ((totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left _ ((totalDegree_rename_le _ _).trans h_step_hyp_62824.2.1.1))) (witt_subspace_prop_lem_414
        k)), ?_⟩
  calc _ ≤ mvpolyPolySuppDef_48 (rename (wittSubspaceDef_236 η) 𝓜.dl ^ r) * mvpolyPolySuppDef_48 (mvpolyPolyProdDef_46 (γ := γ) (s := s) k) :=
      mvpoly_poly_le_lem_272 _ _
    _ ≤ (2 ^ g) ^ r * 1 := Nat.mul_le_mul ((mvpoly_poly_le_lem_182 _ _).trans
        (Nat.pow_le_pow_left ((mvpoly_poly_supp_le_lem_30 _ _).trans h_step_hyp_62824.2.1.2) r)) (tot_deg_sum_le_lem_16 k)
    _ = 2 ^ (r * g) := by rw [mul_one, ← pow_mul, mul_comm]

private theorem sum_prop_lem_44 (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ Unit) {g : ℕ} (h_step_hyp_62824 :
    WittSubspaceNs86.IsWittSubspacePropPred4 g 𝓜) (φ₁ : Φ) (a₁ : ℕ)
    (φ₂ : Φ) (a₂ : ℕ) (k : η → ℤ) :
    Sized2 (a₁ * g + a₂ * g + 0)
      (a₁ * g + a₂ * g + ((g + 2 - a₁ - a₂) * g + ∑ j, (k j + (g * g + g + 1 : ℕ)).toNat))
      (a₁ * (2 * g) + a₂ * (2 * g) + (g + 2 - a₁ - a₂) * g) (coreArithmeticDef_472 𝓜 g φ₁ a₁ φ₂ a₂ k) := by
  have h_le_hyp_4608 : ∀ f, Sized2 g g (2 * g) (mvpolyPolyDef_554 η (𝓜.el f)) := fun f =>
    (polynomial_rings_prop_of_mvpoly_poly_lem_990 (h_step_hyp_62824.2.2.2.1 f)).witt_subspace_prop_of_mvpoly_poly_lem _
  have hC := tot_deg_sum_le_lem_8 𝓜 h_step_hyp_62824 (g + 2 - a₁ - a₂) fun j => (k j + (g * g + g + 1 : ℕ)).toNat
  exact (((h_le_hyp_4608 φ₁).pow a₁).mul ((h_le_hyp_4608 φ₂).pow a₂)).mul (poly_prop_of_mvpoly_lem_16 hC.1 hC.2)

private theorem witt_subspace_prop_of_card_lem_2 (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ Unit) {g : ℕ} (h_step_hyp_62824 :
    WittSubspaceNs86.IsWittSubspacePropPred4 g 𝓜)
    (hη : Fintype.card η ≤ g) (φ₁ : Φ) (a₁ : ℕ) (φ₂ : Φ) (a₂ : ℕ) (k : η → ℤ) (ha : a₁ + a₂ ≤ g + 2)
    (hk : ∀ j, (k j).natAbs ≤ g * g + g + 1) :
    PolynomialRingsNs1488 (8 * (g + 2) ^ 3) (coreArithmeticDef_472 𝓜 g φ₁ a₁ φ₂ a₂ k) := by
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
  refine (sum_prop_lem_44 𝓜 h_step_hyp_62824 φ₁ a₁ φ₂ a₂ k).witt_subspace_prop_of_mvpoly_poly_lem_90 ?_ ?_ ?_ <;> omega

private theorem witt_subspace_prop_of_card_lem (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ Unit) {g : ℕ} (h_step_hyp_62824 :
    WittSubspaceNs86.IsWittSubspacePropPred4 g 𝓜)
    (hη : Fintype.card η ≤ g) : Bounded2 (8 * (g + 2) ^ 3) (mvpolyPolyMvpolyDef_94 η 𝓜.dl g) := by
  have h := tot_deg_sum_le_lem_8 (η := η) 𝓜 h_step_hyp_62824 (g + 2) fun _ => g * g + g + 1
  have hsum : ∑ _j : η, (g * g + g + 1) ≤ g * (g * g + g + 1) := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hη
  have hP : (g + 2) * g + g * (g * g + g + 1) ≤ 8 * (g + 2) ^ 3 := by
    nlinarith [Nat.zero_le (g * g), Nat.zero_le (g * g * g)]
  exact ⟨h.1.trans (by omega), h.2.trans (Nat.pow_le_pow_right two_pos (by nlinarith))⟩

end Bounds

private theorem witt_subspace_prop_of_mvpoly_poly_lem_18 {σ : Type} {a b : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h :
    PolynomialRingsNs1488 a q)
    (hab : a ≤ b) : PolynomialRingsNs1488 b q :=
  ⟨h.1.trans hab, fun k => ⟨(h.2 k).1.trans hab, (h.2 k).2.trans (Nat.pow_le_pow_right two_pos
      hab)⟩⟩

private theorem polynomial_rings_le_lem_68 {a : ℕ} {G G' : ℕ → ℕ} (h : CoreArithmeticNs24 a G G') (g : ℕ) : 8 * (g + 2) ^ 3 ≤ G' g
    := by
  obtain ⟨⟨hmono, h_le_hyp_5482⟩, h_step_hyp_28920⟩ := h
  have ideal_mem_lem_130 : ∀ y, y ≤ G y := fun y =>
    le_trans (by unfold coreArithmeticDef_1626; exact le_trans (by omega) (Nat.le_self_pow (by positivity) (a + y +
        2)))
      (h_le_hyp_5482 y)
  have core_arithmetic_le_of_exp_norm_lem : ∀ n y, y ≤ G^[n] y := by
    intro n y
    induction n with
    | zero => exact le_rfl
    | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (ideal_mem_lem_130 _)
  have h_dvd_hyp_98 : 8 ≤ (g + 2) ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 2 ≤ g + 2 by
      omega) 3)
  have core_arithmetic_eq_lem_23628 : 6 ≤ (a + 10) ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 10 ≤ a + 10 by
      omega) 2)
  calc 8 * (g + 2) ^ 3 ≤ (g + 2) ^ 3 * (g + 2) ^ 3 := Nat.mul_le_mul_right _ h_dvd_hyp_98
    _ = (g + 2) ^ 6 := by ring
    _ ≤ (g + 2) ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right (by omega) core_arithmetic_eq_lem_23628
    _ ≤ coreArithmeticDef_1626 a g := Nat.pow_le_pow_left (by omega) _
    _ ≤ G g := h_le_hyp_5482 g
    _ ≤ G (G^[8] g) := hmono (core_arithmetic_le_of_exp_norm_lem 8 g)
    _ = G^[9] g := (Function.iterate_succ_apply' G 8 g).symm
    _ ≤ G' g := h_step_hyp_28920 g

theorem witt_subspace_eq_lem_1462 : MatrixLinearNs1300 IsWittPrimeExistsPred := by
  intro a G G' core_arithmetic_exists_lem_630 γ Φ η ψ ζ _ _ _ _ _ s 𝓜 𝒞 b D g h_step_hyp_62824 h𝒞 h_step_hyp_39484
  have hN := polynomial_rings_le_lem_68 core_arithmetic_exists_lem_630 g
  have hη : Fintype.card η ≤ g := by have := h𝒞.1; omega
  refine ⟨wittSubspaceDef_426 𝓜 𝒞 b D g, ⟨?_, ?_, fun f i => ?_, fun f => ?_⟩, ?_, ?_, ?_⟩
  · have h := witt_subspace_prop_of_card_lem 𝓜 h_step_hyp_62824 hη
    exact ⟨h.1.trans hN, h.2.trans (Nat.pow_le_pow_right two_pos hN)⟩
  · have hg : 2 * g ≤ G' g :=
      le_trans (by have := Nat.le_self_pow (n := 3) (by norm_num) (g + 2); omega) hN
    exact ((polynomial_rings_prop_of_mvpoly_poly_lem_990 h_step_hyp_62824.2.2.1).witt_subspace_prop_of_mvpoly_poly_lem _).witt_subspace_prop_of_mvpoly_poly_lem_90 (by omega) (by omega) hg
  · refine witt_subspace_prop_of_mvpoly_poly_lem_18 ?_ hN
    rcases i with i | _ | φ
    · change PolynomialRingsNs1488 _ ((𝒞.z f.1 i).elim 0 fun μ => coreArithmeticDef_472 𝓜 g μ.1 1 μ.1 0 μ.2)
      cases hz : 𝒞.z f.1 i with
      | none => exact ⟨by simp, fun k => ⟨by simp, by simp⟩⟩
      | some μ =>
        refine witt_subspace_prop_of_card_lem_2 𝓜 h_step_hyp_62824 hη _ _ _ _ _ (by omega) fun j => ?_
        have := (h𝒞.2 f.1 j).2 i μ hz
        omega
    · exact witt_subspace_prop_of_card_lem_2 𝓜 h_step_hyp_62824 hη _ _ _ _ _ (by omega) fun j => by simp
    · exact witt_subspace_prop_of_card_lem_2 𝓜 h_step_hyp_62824 hη _ _ _ _ _ (by omega) fun j => by simp
  · refine witt_subspace_prop_of_mvpoly_poly_lem_18 (witt_subspace_prop_of_card_lem_2 𝓜 h_step_hyp_62824 hη _ _ _ _ _ (by omega) fun j => ?_) hN
    have h1 := (h𝒞.2 f.1 j).1
    have h2 : ((b : ℤ) * (𝒞.β f.1).2 j).natAbs ≤ g * g := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul (by omega) h1
    omega
  · intro I hI S _ c x Θ hc hD hW
    have hdl : mvpolyPolyDef_56 c (fun l => x (.inl l)) 𝓜.dl ≠ 0 := by
      intro h0
      apply hD
      change mvpolyPolyDef_56 c x (mvpolyPolyMvpolyDef_94 η 𝓜.dl g) = 0
      rw [prod_eq_of_mvpoly_poly_lem_32, h0, zero_pow (by omega), zero_mul]
    have hW' : mvpolyPolyDef_1012 c (fun l => x (.inl l)) Θ 𝓜.W = 0 := (witt_subspace_eq_of_mvpoly_poly_lem_182 c x Θ
        𝓜.W).symm.trans hW
    obtain ⟨h1, -⟩ := hI S c _ Θ (fun f => mvpolyPolyDef_1012 c (fun l => x (.inl l)) Θ (𝓜.el f) /
      mvpolyPolyDef_56 c (fun l => x (.inl l)) 𝓜.dl) hc (isUnit_iff_ne_zero.2 hdl) hW' fun f =>
          mul_div_cancel₀ _ hdl
    change mvpolyPolyDef_1012 c x Θ (Polynomial.derivative (mvpolyPolyDef_554 η 𝓜.W)) ≠ 0
    rw [mvpolyPolyDef_554, Polynomial.derivative_map, ← mvpolyPolyDef_554, witt_subspace_eq_of_mvpoly_poly_lem_182]
    exact h1.ne_zero
  · intro p _ n e c sumDef_588
    obtain ⟨m, A, P, h, hh, IsPolyCoeffNatDegLePred6, h_eq_hyp_2550, hsum⟩ := sumDef_588
    choose R hR h_step_hyp_37434 using fun i => (h_eq_hyp_2550 i).2
    refine ⟨m, A, R, h, hh, IsPolyCoeffNatDegLePred6, fun i => ⟨(h_eq_hyp_2550 i).1, hR i⟩, ?_⟩
    intro S _ _ _ x Θ β Z c' hD hW IsConvexMeasureExistsPred82 hβ
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (AlgClosureLoc6 p) S).injective p
    have h_step_hyp_36800 : IsUnit (mvpolyPolyDef_56 c' x (mvpolyPolyMvpolyDef_94 η 𝓜.dl g)) :=
        WittVector.isUnit_of_coeff_zero_ne_zero
        _ hD
    have h_step_hyp_59710 := h_step_hyp_36800
    rw [prod_eq_of_mvpoly_poly_lem_32] at h_step_hyp_59710
    have hdl : IsUnit (mvpolyPolyDef_56 c' (fun l => x (.inl l)) 𝓜.dl) :=
      isUnit_of_dvd_unit (dvd_mul_of_dvd_left (dvd_pow_self _ (show g + 2 ≠ 0 by omega)) _) h_step_hyp_59710
    have hxu : ∀ j, IsUnit (x (.inr j)) := fun j => isUnit_of_dvd_unit (dvd_mul_of_dvd_right
      ((dvd_pow_self (x (.inr j)) (show g * g + g + 1 ≠ 0 by omega)).trans (Finset.dvd_prod_of_mem
          (fun j => x (.inr j) ^ (g * g + g + 1)) (Finset.mem_univ j))) _) h_step_hyp_59710
    let u : η → (WittVector p S)ˣ := fun j => (hxu j).unit
    have hx : ∀ j, x (.inr j) = u j := fun j => (hxu j).unit_spec.symm
    let v : ArtinGaloisNs1088 p Φ S :=
        fun f => ↑hdl.unit⁻¹ * mvpolyPolyDef_1012 c' (fun l => x (.inl l)) Θ (𝓜.el f)
    have core_arithmetic_eq_lem_15176 : ∀ f, mvpolyPolyDef_56 c' (fun l => x (.inl l)) 𝓜.dl * v f =
        mvpolyPolyDef_1012 c' (fun l => x (.inl l)) Θ (𝓜.el f) := fun f => by
      simp only [v]
      rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]
    have matrix_linear_exists_lem_288 : ArtinGaloisNs1010 𝓜 p c (fun l => x (.inl l)) Θ v :=
      ⟨hdl, (witt_subspace_eq_of_mvpoly_poly_lem_182 c' x Θ 𝓜.W).symm.trans hW, core_arithmetic_eq_lem_15176⟩
    refine ⟨fun i => ev (AlgClosureLoc6 p) _ v (P i), fun i f => ?_, hsum S _ Θ v matrix_linear_exists_lem_288⟩
    change ev (AlgClosureLoc6 p) _ v (P i) = _
    rw [h_step_hyp_37434 i f S _ Θ v u matrix_linear_exists_lem_288]
    have h_eq_hyp_4084 : β f = 𝒞.wittSubspaceDef_800 b D v u f :=
      h_step_hyp_36800.mul_left_cancel ((hβ f).trans (witt_subspace_eq_lem_1800 c' x u hx Θ v 𝓜 𝒞 h𝒞 h_step_hyp_39484 core_arithmetic_eq_lem_15176 f))
    have h_step_hyp_14122 : ∀ i, Z f i = 𝒞.wittPrimeDef_16 𝓜.inv v u f i := fun i => by
      have h1 : mvpolyPolyDef_56 c' x (mvpolyPolyMvpolyDef_94 η 𝓜.dl g) * Z f i = mvpolyPolyDef_1012 c' x Θ
          ((wittSubspaceDef_426 𝓜 𝒞 b D
          g).z f i) :=
        IsConvexMeasureExistsPred82 f i
      rw [witt_subspace_eq_lem_2448 c' x u hx Θ v 𝓜 𝒞 h𝒞 core_arithmetic_eq_lem_15176 f i] at h1
      exact h_step_hyp_36800.mul_left_cancel h1
    have h_step_hyp_11460 : Z f = 𝒞.wittPrimeDef_16 𝓜.inv v u f := funext h_step_hyp_14122
    rw [h_eq_hyp_4084, h_step_hyp_11460]
  · intro F _ c t ϑ v u hP x
    have hdl : mvpolyPolyDef_56 c t 𝓜.dl ≠ 0 := hP.1.ne_zero
    have hx : ∀ j, x (.inr j) = u j := fun j => rfl
    have core_arithmetic_eq_lem_15176 : ∀ f, mvpolyPolyDef_56 c (fun l => x (.inl l)) 𝓜.dl * v f =
        mvpolyPolyDef_1012 c (fun l => x (.inl l)) ϑ (𝓜.el f) := hP.2.2
    have hD0 : mvpolyPolyDef_56 c x (mvpolyPolyMvpolyDef_94 η 𝓜.dl g) ≠ 0 := by
      rw [prod_eq_of_mvpoly_poly_lem_32]
      exact mul_ne_zero (pow_ne_zero _ hdl)
        (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (by rw [hx]; exact (u j).ne_zero))
    refine ⟨hD0, (witt_subspace_eq_of_mvpoly_poly_lem_182 c x ϑ 𝓜.W).trans hP.2.1, fun f i => ?_, fun f => ?_⟩
    · rw [witt_subspace_eq_lem_2448 c x u hx ϑ v 𝓜 𝒞 h𝒞 core_arithmetic_eq_lem_15176 f i]
      exact mul_div_cancel_left₀ _ hD0
    · rw [witt_subspace_eq_lem_1800 c x u hx ϑ v 𝓜 𝒞 h𝒞 h_step_hyp_39484 core_arithmetic_eq_lem_15176 f]
      exact mul_div_cancel_left₀ _ hD0

end ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
