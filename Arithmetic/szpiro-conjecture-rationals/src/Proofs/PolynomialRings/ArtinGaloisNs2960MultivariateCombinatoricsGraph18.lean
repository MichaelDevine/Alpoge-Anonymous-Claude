module
public import Proofs.PolynomialRings.ArtinGaloisNs2960Specialise

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
open Arithmetic2.WittSubspaceWeightNs10.Core Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs38 MvPolynomial
namespace PolynomialRingsMultivariateNs

section Multivariate
variable {γ ι : Type} [Fintype ι] [DecidableEq ι] {b : ℕ}

def combinatoricsGraphDef_18 (γ : Type) (a : ι → Fin (b + 1)) : γ ⊕ ι →₀ ℕ := ∑ i, Finsupp.single (.inr i) (a i : ℕ)

omit [DecidableEq ι] in
theorem mvpoly_poly_prod_eq_lem_34 (a : ι → Fin (b + 1)) (j : ι) : combinatoricsGraphDef_18 γ a (.inr j) = a j := by
  classical
  simp [combinatoricsGraphDef_18, Finsupp.single_apply]

omit [DecidableEq ι] in
theorem mvpoly_poly_prod_eq_lem_18 (a : ι → Fin (b + 1)) :
    (monomial (combinatoricsGraphDef_18 γ a) 1 : MvPolynomial (γ ⊕ ι) ℤ) = ∏ i, X (.inr i) ^ (a i : ℕ) := by
  rw [combinatoricsGraphDef_18, monomial_sum_one]
  exact Finset.prod_congr rfl fun i _ => X_pow_eq_monomial.symm

def IsMvpolyPolyCoeffLtPred2 (e : (ι → Fin (b + 1)) → γ) : MvPolynomial (γ ⊕ ι) ℤ :=
  ∑ a, X (.inl (e a)) * ∏ i, X (.inr i) ^ (a i : ℕ)

theorem card_sum_le_lem_158 {σ α : Type} [Fintype α] (m : α → σ →₀ ℕ) :
    mvpolyPolySuppDef_48 (∑ a, monomial (m a) (1 : ℤ)) ≤ Fintype.card α := by
  classical
  calc mvpolyPolySuppDef_48 (∑ a, monomial (m a) (1 : ℤ))
      = ∑ v ∈ (∑ a, monomial (m a) (1 : ℤ)).support, ∑ a, if m a = v then 1 else 0 := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [coeff_sum]
        simp [coeff_monomial]
    _ = ∑ a, ∑ v ∈ (∑ a, monomial (m a) (1 : ℤ)).support, if m a = v then 1 else 0 := Finset.sum_comm
    _ ≤ ∑ _a : α, 1 := Finset.sum_le_sum fun a _ => by
        rw [Finset.sum_ite_eq]
        split_ifs <;> omega
    _ = Fintype.card α := by simp

theorem polynomial_rings_prop_of_card_lem_28 {n : ℕ} (hn : Fintype.card ι ≤ n) (e : (ι → Fin (b + 1)) → γ) :
    Bounded2 (n * b + 1) (IsMvpolyPolyCoeffLtPred2 e) := by
  constructor
  · refine totalDegree_finsetSum_le fun a _ => (totalDegree_mul _ _).trans ?_
    have h : (∏ i, X (.inr i) ^ (a i : ℕ) : MvPolynomial (γ ⊕ ι) ℤ).totalDegree ≤ n * b := by
      refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ b fun i _ => ?_).trans ?_)
      · rw [totalDegree_X_pow]
        exact Nat.lt_succ_iff.1 (a i).2
      · rw [smul_eq_mul]
        exact Nat.mul_le_mul_right b hn
    rw [totalDegree_X]
    omega
  · have h : IsMvpolyPolyCoeffLtPred2 e = ∑ a, monomial (Finsupp.single (.inl (e a)) 1 + combinatoricsGraphDef_18 γ a) (1 : ℤ) :=
      Finset.sum_congr rfl fun a _ => by rw [monomial_single_add, pow_one, mvpoly_poly_prod_eq_lem_18]
    rw [h]
    refine (card_sum_le_lem_158 _).trans ?_
    rw [Fintype.card_fun, Fintype.card_fin]
    calc (b + 1) ^ Fintype.card ι ≤ (2 ^ b) ^ n :=
          (Nat.pow_le_pow_left (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := b))) _).trans
            (Nat.pow_le_pow_right (Nat.two_pow_pos b) hn)
      _ ≤ 2 ^ (n * b + 1) := by
          rw [← pow_mul, mul_comm]
          exact Nat.pow_le_pow_right two_pos (Nat.le_succ _)

theorem polynomial_rings_eq_of_mvpoly_poly_lem_422 (e : (ι → Fin (b + 1)) → γ) {c : γ → ℤ} {P : MvPolynomial (Empty ⊕ ι) ℤ}
    (hP : P.totalDegree ≤ b) (hc : ∀ a, c (e a) = P.coeff (combinatoricsGraphDef_18 Empty a)) :
    specialise c (IsMvpolyPolyCoeffLtPred2 e) = P := by
  classical
  have inj : Function.Injective (combinatoricsGraphDef_18 Empty : (ι → Fin (b + 1)) → _) := fun a a' h =>
    funext fun j => Fin.ext (by rw [← mvpoly_poly_prod_eq_lem_34 (γ := Empty) a j, h, mvpoly_poly_prod_eq_lem_34])
  have sub : P.support ⊆ Finset.univ.image (combinatoricsGraphDef_18 Empty : (ι → Fin (b + 1)) → _) := fun v core_arithmetic_eq_lem_15176 => by
    refine Finset.mem_image.2 ⟨fun j => ⟨v (.inr j), Nat.lt_succ_of_le
      (((monomial_le_degreeOf _ core_arithmetic_eq_lem_15176).trans (degreeOf_le_totalDegree _ _)).trans hP)⟩, Finset.mem_univ _, ?_⟩
    ext (x | j)
    · exact x.elim
    · exact mvpoly_poly_prod_eq_lem_34 _ j
  calc specialise c (IsMvpolyPolyCoeffLtPred2 e)
      = ∑ a : ι → Fin (b + 1), monomial (combinatoricsGraphDef_18 Empty a) (P.coeff (combinatoricsGraphDef_18 Empty a)) := by
        rw [IsMvpolyPolyCoeffLtPred2, map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← hc, ← mul_one (c (e a)), ← C_mul_monomial, mvpoly_poly_prod_eq_lem_18]
        simp [specialise]
    _ = ∑ v ∈ Finset.univ.image (combinatoricsGraphDef_18 Empty : (ι → Fin (b + 1)) → _), monomial v (P.coeff v) :=
        (Finset.sum_image (f := fun v => monomial v (P.coeff v)) inj.injOn).symm
    _ = ∑ v ∈ P.support, monomial v (P.coeff v) :=
        (Finset.sum_subset sub fun v _ core_arithmetic_eq_lem_15176 => by rw [notMem_support_iff.1 core_arithmetic_eq_lem_15176, map_zero]).symm
    _ = P := support_sum_monomial_coeff P

end Multivariate

theorem coeff_le_of_mvpoly_poly_lem_60 {σ : Type} {X b : ℕ} {P : MvPolynomial σ ℤ} (h : ConvexMeasurePermNs X b P) (v : σ →₀ ℕ) :
    (P.coeff v).natAbs ≤ X ^ b := by
  by_cases core_arithmetic_eq_lem_15176 : v ∈ P.support
  · exact (Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _) core_arithmetic_eq_lem_15176).trans h.2
  · rw [notMem_support_iff.1 core_arithmetic_eq_lem_15176]
    exact Nat.zero_le _

section Univariate
variable {R S : Type} [CommRing R] [CommRing S]

def matrixMvpolyPolyDef (g : ℕ → R) (n : ℕ) : Polynomial R := ∑ k ∈ Finset.range n, Polynomial.C (g k) * Polynomial.X ^ k

theorem coeff_sum_mem_lem_10 (g : ℕ → R) (n k : ℕ) : (matrixMvpolyPolyDef g n).coeff k = if k < n then g k else 0 := by
  simp only [matrixMvpolyPolyDef, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]

theorem poly_coeff_deg_lt_lem (g : ℕ → R) (n : ℕ) : (Polynomial.X ^ n + matrixMvpolyPolyDef g n).Monic :=
  Polynomial.monic_X_pow_add ((Polynomial.degree_lt_iff_coeff_zero _ _).2 fun m hm => by
    rw [coeff_sum_mem_lem_10, if_neg (not_lt.2 hm)])

theorem polynomial_rings_eq_lem_2572 (f : R →+* S) {g : ℕ → R} {g' : ℕ → S} {n : ℕ} (h : ∀ k < n, f (g k) = g' k) :
    (matrixMvpolyPolyDef g n).map f = matrixMvpolyPolyDef g' n := by
  ext k
  rw [Polynomial.coeff_map, coeff_sum_mem_lem_10, coeff_sum_mem_lem_10]
  split_ifs with hk
  · exact h k hk
  · exact map_zero f

variable {σ : Type} {g : ℕ → MvPolynomial σ ℤ} {n m : ℕ}

theorem poly_coeff_nat_deg_le_lem_26 (hg : ∀ k, Bounded2 m (g k)) (h : n ≤ m) : PolynomialRingsNs1488 m (matrixMvpolyPolyDef g (n + 1)) := by
  refine ⟨Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_, fun k => ?_⟩
  · rw [coeff_sum_mem_lem_10, if_neg (by omega)]
  · rw [coeff_sum_mem_lem_10]
    split_ifs
    · exact hg k
    · exact ⟨by simp, by simp⟩

theorem poly_prop_lem_6 (hg : ∀ k, Bounded2 m (g k)) (h : n ≤ m) :
    PolynomialRingsNs1488 m (Polynomial.X ^ n + matrixMvpolyPolyDef g n) := by
  have e : Polynomial.X ^ n + matrixMvpolyPolyDef g n = matrixMvpolyPolyDef (fun k => if k < n then g k else 1) (n + 1) := by
    ext1 k
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, coeff_sum_mem_lem_10, coeff_sum_mem_lem_10]
    split_ifs <;> first | omega | simp
  rw [e]
  refine poly_coeff_nat_deg_le_lem_26 (fun k => ?_) h
  change Bounded2 m (if k < n then g k else 1)
  split_ifs
  · exact hg k
  · have one : mvpolyPolySuppDef_48 (∑ _a : Unit, monomial (0 : σ →₀ ℕ) (1 : ℤ)) ≤ Fintype.card Unit :=
      card_sum_le_lem_158 fun _ => 0
    rw [Fintype.sum_unique, Fintype.card_unit, ← C_apply, C_1] at one
    exact ⟨by simp, one.trans Nat.one_le_two_pow⟩

end Univariate

structure WittSubspaceNs8 (Φ B : Type) (s b : ℕ) where
  inv : Φ → Φ
  fr : B → Fin s → Φ
  root : B
  par : B → B
  pos : B → Fin s
  u : B → Φ
  u' : B → Φ
  absDef_232 : B → Φ
  rk : B → Fin (s + 1)
  val_fld_826 : Fin (b + 1)
  val_fld_6174 : Φ → Fin (b + 1)
  nat_deg_prop_of_poly_coeff_lem_2 : (rk root : ℕ) = 0
  step : ∀ β ≠ root, (rk (par β) : ℕ) < rk β ∧ ∀ i ≠ pos β, fr (par β) i = fr β i

variable {Φ B : Type} {s b : ℕ}

theorem polynomial_rings_eq_lem_394 [Finite Φ] [Finite B] : Finite (WittSubspaceNs8 Φ B s b) := by
  refine Finite.of_injective
    (fun σ => (σ.inv, σ.fr, σ.root, σ.par, σ.pos, σ.u, σ.u', σ.absDef_232, σ.rk, σ.val_fld_826, σ.val_fld_6174)) ?_
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩ e
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
  rfl

def mvpolyPolyDef_1068 (B : Type) (s b : ℕ) (j : Bool ⊕ Φ × Bool) (k : ℕ) : MvPolynomial (ConvexMeasureStruct Φ B s b ⊕ Fin s) ℤ :=
  IsMvpolyPolyCoeffLtPred2 fun a => .inl (j, ⟨k % (b + 1), Nat.mod_lt k b.succ_pos⟩, a)

def WittSubspaceNs8.convexMeasureDef_26 (σ : WittSubspaceNs8 Φ B s b) : ArtinGaloisNs80 (ConvexMeasureStruct Φ B s b) s Φ B where
  dl := mvpolyPolyDef_1068 B s b (.inl false) 0
  W := Polynomial.X ^ (σ.val_fld_826 : ℕ) + matrixMvpolyPolyDef (mvpolyPolyDef_1068 B s b (.inl true)) σ.val_fld_826
  el f := matrixMvpolyPolyDef (mvpolyPolyDef_1068 B s b (.inr (f, false))) (b + 1)
  mp f := Polynomial.X ^ (σ.val_fld_6174 f : ℕ) + matrixMvpolyPolyDef (mvpolyPolyDef_1068 B s b (.inr (f, true))) (σ.val_fld_6174 f)
  inv := σ.inv
  fr := σ.fr
  root := σ.root
  par := σ.par
  rk β := σ.rk β
  pos := σ.pos
  P β := IsMvpolyPolyCoeffLtPred2 fun a => .inr (β, a)
  u := σ.u
  u' := σ.u'
  absDef_232 := σ.absDef_232
  monic := ⟨poly_coeff_deg_lt_lem _ _, fun _ => poly_coeff_deg_lt_lem _ _⟩
  finrank_le_lem_280 β := Nat.lt_succ_iff.1 (σ.rk β).2
  nat_deg_prop_of_poly_coeff_lem_2 := σ.nat_deg_prop_of_poly_coeff_lem_2
  step := σ.step

theorem WittSubspaceNs8.coeff_eq_lem_484 (σ : WittSubspaceNs8 Φ B s b) : PolynomialRingsNs1628 ((s + 1) * b + 1) σ.convexMeasureDef_26 := by
  have coeff : ∀ j k, Bounded2 ((s + 1) * b + 1) (mvpolyPolyDef_1068 (Φ := Φ) B s b j k) := fun j k =>
    polynomial_rings_prop_of_card_lem_28 (by simp) _
  have hb : b ≤ (s + 1) * b + 1 := (Nat.le_mul_of_pos_left b s.succ_pos).trans (Nat.le_succ _)
  exact ⟨coeff _ _, poly_prop_lem_6 (coeff _) ((Nat.lt_succ_iff.1 σ.val_fld_826.2).trans hb),
    fun _ => poly_coeff_nat_deg_le_lem_26 (coeff _) hb,
    fun f => poly_prop_lem_6 (coeff _) ((Nat.lt_succ_iff.1 (σ.val_fld_6174 f).2).trans hb),
    fun _ => polynomial_rings_prop_of_card_lem_28 (by simp) _⟩

def IsCoreArithmeticMemPred22 (𝓜 : ArtinGaloisNs80 Empty s Φ B) : Bool ⊕ Φ × Bool → Polynomial (MvPolynomial (Empty ⊕ Fin s) ℤ)
  | .inl false => Polynomial.C 𝓜.dl
  | .inl true => 𝓜.W
  | .inr (f, false) => 𝓜.el f
  | .inr (f, true) => 𝓜.mp f

def core_arithmetic_eq_lem_288 (b : ℕ) (𝓜 : ArtinGaloisNs80 Empty s Φ B) : ConvexMeasureStruct Φ B s b → ℤ :=
  Sum.elim (fun q => ((IsCoreArithmeticMemPred22 𝓜 q.1).coeff q.2.1).coeff (combinatoricsGraphDef_18 Empty q.2.2))
    fun q => (𝓜.P q.1).coeff (combinatoricsGraphDef_18 Empty q.2)

variable {X : ℕ} {𝓜 : ArtinGaloisNs80 Empty s Φ B}

theorem poly_coeff_abs_lt_lem_2 (h : IsLinearRecurrenceEqPred38 X b 𝓜) (j : Bool ⊕ Φ × Bool) (k : ℕ) : ConvexMeasurePermNs X b ((IsCoreArithmeticMemPred22 𝓜 j).coeff k) := by
  rcases j with (_ | _) | ⟨f, _ | _⟩
  · rw [IsCoreArithmeticMemPred22, Polynomial.coeff_C]
    split_ifs
    · exact h.1
    · exact ⟨by simp, by simp [mvpolyPolySuppDef_48]⟩
  · exact h.2.1.2 k
  · exact (h.2.2.1 f).1.2 k
  · exact (h.2.2.1 f).2.2 k

theorem coeff_eq_lem_486 (h : IsLinearRecurrenceEqPred38 X b 𝓜) (j : Bool ⊕ Φ × Bool) {k : ℕ} (hk : k < b + 1) :
    specialise (core_arithmetic_eq_lem_288 b 𝓜) (mvpolyPolyDef_1068 B s b j k) = (IsCoreArithmeticMemPred22 𝓜 j).coeff k :=
  polynomial_rings_eq_of_mvpoly_poly_lem_422 _ (poly_coeff_abs_lt_lem_2 h j k).1 fun a => by
    simp only [core_arithmetic_eq_lem_288, Sum.elim_inl, Nat.mod_eq_of_lt hk]

theorem poly_nat_deg_eq_lem_30 (h : IsLinearRecurrenceEqPred38 X b 𝓜) (j : Bool ⊕ Φ × Bool) (hm : (IsCoreArithmeticMemPred22 𝓜 j).Monic)
    (hd : (IsCoreArithmeticMemPred22 𝓜 j).natDegree ≤ b) :
    (Polynomial.X ^ (IsCoreArithmeticMemPred22 𝓜 j).natDegree + matrixMvpolyPolyDef (mvpolyPolyDef_1068 B s b j) (IsCoreArithmeticMemPred22 𝓜 j).natDegree).map
      (specialise (core_arithmetic_eq_lem_288 b 𝓜)) = IsCoreArithmeticMemPred22 𝓜 j := by
  rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
    polynomial_rings_eq_lem_2572 _ (g := mvpolyPolyDef_1068 B s b j) (g' := fun k => (IsCoreArithmeticMemPred22 𝓜 j).coeff k) (n := (IsCoreArithmeticMemPred22 𝓜 j).natDegree)
      fun k hk => coeff_eq_lem_486 h j (hk.trans (Nat.lt_succ_of_le hd))]
  exact hm.as_sum.symm

def polynomial_rings_eq_lem_6976 (h : IsLinearRecurrenceEqPred38 X b 𝓜) : WittSubspaceNs8 Φ B s b where
  inv := 𝓜.inv
  fr := 𝓜.fr
  root := 𝓜.root
  par := 𝓜.par
  pos := 𝓜.pos
  u := 𝓜.u
  u' := 𝓜.u'
  absDef_232 := 𝓜.absDef_232
  rk β := ⟨𝓜.rk β, Nat.lt_succ_of_le (𝓜.finrank_le_lem_280 β)⟩
  val_fld_826 := ⟨𝓜.W.natDegree, Nat.lt_succ_of_le h.2.1.1⟩
  val_fld_6174 f := ⟨(𝓜.mp f).natDegree, Nat.lt_succ_of_le (h.2.2.1 f).2.1⟩
  nat_deg_prop_of_poly_coeff_lem_2 := 𝓜.nat_deg_prop_of_poly_coeff_lem_2
  step := 𝓜.step

theorem polynomial_rings_prop_lem_1490 (h : IsLinearRecurrenceEqPred38 X b 𝓜) : Specialises (polynomial_rings_eq_lem_6976 h).convexMeasureDef_26 (core_arithmetic_eq_lem_288 b 𝓜) 𝓜 where
  tree := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  poly := ⟨(coeff_eq_lem_486 h (.inl false) b.succ_pos).trans Polynomial.coeff_C_zero,
    poly_nat_deg_eq_lem_30 h (.inl true) 𝓜.monic.1 h.2.1.1,
    fun f => ⟨(polynomial_rings_eq_lem_2572 _ (g := mvpolyPolyDef_1068 B s b (.inr (f, false))) (g' := fun k => (𝓜.el f).coeff k)
        fun _ hk => coeff_eq_lem_486 h (.inr (f, false)) hk).trans
        (Polynomial.as_sum_range_C_mul_X_pow' (𝓜.el f) (Nat.lt_succ_of_le (h.2.2.1 f).1.1)).symm,
      poly_nat_deg_eq_lem_30 h (.inr (f, true)) (𝓜.monic.2 f) (h.2.2.1 f).2.1⟩,
    fun β => polynomial_rings_eq_of_mvpoly_poly_lem_422 _ (h.2.2.2 β).1 fun _ => rfl⟩

end PolynomialRingsMultivariateNs
open PolynomialRingsMultivariateNs

theorem polynomial_rings_eq_lem_5884 : PolynomialRingsStruct464 := by
  intro Φ B _ _ s b
  haveI := polynomial_rings_eq_lem_394 (Φ := Φ) (B := B) (s := s) (b := b)
  refine ⟨Set.range WittSubspaceNs8.convexMeasureDef_26, Set.finite_range _, ?_, fun X 𝓜 h =>
    ⟨_, ⟨polynomial_rings_eq_lem_6976 h, rfl⟩, core_arithmetic_eq_lem_288 b 𝓜, polynomial_rings_prop_lem_1490 h, ?_⟩⟩
  · rintro _ ⟨σ, rfl⟩
    exact σ.coeff_eq_lem_484
  · rintro (q | q)
    · exact coeff_le_of_mvpoly_poly_lem_60 (poly_coeff_abs_lt_lem_2 h q.1 q.2.1) _
    · exact coeff_le_of_mvpoly_poly_lem_60 (h.2.2.2 q.1) _

end Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
