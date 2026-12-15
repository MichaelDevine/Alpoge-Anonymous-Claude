module
public import Proofs.WittSubspace.AbelianHeightsMvpolyPoly220
public import Proofs.PolynomialRings.AbelianHeightsMvpolyPolySupp

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial SharpForm

section WittSubspaceNs138

def polynomialRingsDef_764 (u : ℕ) : ℕ := (u + 2) ^ (2 * u + 2)

def IsPolynomialRingsLePred142 (M k : ℕ) : ℕ := polynomialRingsDef_764^[k] M

private theorem polynomial_rings_le_lem_208 {u e : ℕ} (he : e ≤ 2 * u + 2) : (u + 2) ^ e ≤ polynomialRingsDef_764 u :=
  Nat.pow_le_pow_right (by omega) he

private theorem polynomial_rings_le_lem_1554 (u : ℕ) : u ≤ polynomialRingsDef_764 u :=
  le_trans (by rw [pow_one]; omega) (polynomial_rings_le_lem_208 (u := u) (e := 1) (by omega))

private theorem polynomial_rings_eq_lem_4402 (M : ℕ) : IsPolynomialRingsLePred142 M 0 = M := rfl

private theorem polynomial_rings_le_lem_890 (M k : ℕ) : IsPolynomialRingsLePred142 M (k + 1) = polynomialRingsDef_764 (IsPolynomialRingsLePred142 M k) :=
  Function.iterate_succ_apply' polynomialRingsDef_764 k M

private theorem polynomial_rings_le_lem_1088 (M : ℕ) {k k' : ℕ} (h : k ≤ k') : IsPolynomialRingsLePred142 M k ≤ IsPolynomialRingsLePred142 M k' :=
  (monotone_nat_of_le_succ fun j => by rw [polynomial_rings_le_lem_890]; exact polynomial_rings_le_lem_1554 _) h

private theorem polynomial_rings_le_lem_992 (M k : ℕ) : M ≤ IsPolynomialRingsLePred142 M k :=
  polynomial_rings_le_lem_1088 M (Nat.zero_le k)

private theorem polynomial_rings_le_lem_1866 {s t u : ℕ} (hs : s ≤ u) (ht : t ≤ u) : s + t ≤ polynomialRingsDef_764 u :=
  le_trans (by nlinarith) (polynomial_rings_le_lem_208 (u := u) (e := 2) (by omega))

private theorem polynomial_rings_le_lem_40 {s t u : ℕ} (hs : s ≤ u) (ht : t ≤ u) :
    (s + 1) * (t + 1) ≤ polynomialRingsDef_764 u :=
  le_trans (by nlinarith [Nat.mul_le_mul hs ht]) (polynomial_rings_le_lem_208 (u := u) (e := 2) (by omega))

private theorem polynomial_rings_le_lem_144 {s t u : ℕ} (hs : s ≤ u) (ht : t ≤ u) : s * t ≤ polynomialRingsDef_764 u :=
  le_trans (by nlinarith) (polynomial_rings_le_lem_40 hs ht)

private theorem polynomial_rings_le_lem_418 {s t u : ℕ} (hs : s ≤ u) (ht : t ≤ u) : s ^ t ≤ polynomialRingsDef_764 u :=
  (Nat.pow_le_pow_left (by omega) t).trans (polynomial_rings_le_lem_208 (by omega))

private theorem polynomial_rings_le_lem_1410 {s t r u : ℕ} (hs : s ≤ u) (ht : t ≤ u) (hr : r ≤ u) :
    s * (t + 1) ^ r ≤ polynomialRingsDef_764 u :=
  calc s * (t + 1) ^ r ≤ (u + 2) * (u + 2) ^ u :=
        Nat.mul_le_mul (by omega)
          ((Nat.pow_le_pow_left (by omega) r).trans (Nat.pow_le_pow_right (by omega) hr))
    _ = (u + 2) ^ (u + 1) := by ring
    _ ≤ polynomialRingsDef_764 u := polynomial_rings_le_lem_208 (by omega)

private theorem polynomial_rings_le_lem_904 {s t u : ℕ} (hs : s ≤ u) (ht : t ≤ u) :
    t.factorial * s ^ t ≤ polynomialRingsDef_764 u :=
  calc t.factorial * s ^ t ≤ (u + 2) ^ u * (u + 2) ^ u :=
        Nat.mul_le_mul ((Nat.factorial_le_pow t).trans ((Nat.pow_le_pow_left (by omega) t).trans
          (Nat.pow_le_pow_right (by omega) ht)))
          ((Nat.pow_le_pow_left (by omega) t).trans (Nat.pow_le_pow_right (by omega) ht))
    _ = (u + 2) ^ (2 * u) := by ring
    _ ≤ polynomialRingsDef_764 u := polynomial_rings_le_lem_208 (by omega)

private theorem polynomial_rings_eq_lem_3006 : Primrec polynomialRingsDef_764 := by
  have deriv_coeff_nat_deg_le_lem_6 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact (deriv_coeff_nat_deg_le_lem_6.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 2))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
      (Primrec.const 2))).of_eq fun u => rfl

private theorem mvpoly_poly_abs_eq_lem_70 (k : ℕ) : Primrec (polynomialRingsDef_764^[k]) := by
  induction k with
  | zero => rw [Function.iterate_zero]; exact Primrec.id
  | succ k ih => rw [Function.iterate_succ']; exact polynomial_rings_eq_lem_3006.comp ih

end WittSubspaceNs138

section h_step_hyp_11732

variable {σ : Type*} {M k : ℕ}

private def PolynomialRingsElementsNs (M k : ℕ) (p : MvPolynomial σ ℤ) : Prop :=
  CombinatoricsGraphNs1108 (IsPolynomialRingsLePred142 M k) (IsPolynomialRingsLePred142 M k) p

private def PolynomialRingsElementsNs2 (M k : ℕ) (P : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  PolynomialRingsNs2288 (IsPolynomialRingsLePred142 M k) (IsPolynomialRingsLePred142 M k) P

private theorem PolynomialRingsElementsNs.mono {p : MvPolynomial σ ℤ} (h : PolynomialRingsElementsNs M k p) {k' : ℕ} (hk : k ≤ k') :
    PolynomialRingsElementsNs M k' p :=
  CombinatoricsGraphNs1108.mono h (polynomial_rings_le_lem_1088 M hk) (polynomial_rings_le_lem_1088 M hk)

private theorem PolynomialRingsElementsNs2.mono {P : Polynomial (MvPolynomial σ ℤ)} (h : PolynomialRingsElementsNs2 M k P) {k' : ℕ}
    (hk : k ≤ k') : PolynomialRingsElementsNs2 M k' P :=
  PolynomialRingsNs2288.mono h (polynomial_rings_le_lem_1088 M hk) (polynomial_rings_le_lem_1088 M hk)

private theorem PolynomialRingsElementsNs.X (hM : 2 ≤ M) (i : σ) : PolynomialRingsElementsNs M 0 (MvPolynomial.X i : MvPolynomial σ ℤ) :=
  (CombinatoricsGraphNs1108.X i).mono (by rw [polynomial_rings_eq_lem_4402]; omega) (by rw [polynomial_rings_eq_lem_4402]; omega)

private theorem PolynomialRingsElementsNs.mvpoly_poly_eq_lem (hM : 2 ≤ M) : PolynomialRingsElementsNs M k (1 : MvPolynomial σ ℤ) :=
  (CombinatoricsGraphNs1108.mvpoly_poly_eq_lem _).mono le_rfl ((by omega : 1 ≤ M).trans (polynomial_rings_le_lem_992 M k))

private theorem PolynomialRingsElementsNs.add {p q : MvPolynomial σ ℤ} (hp : PolynomialRingsElementsNs M k p) (hq : PolynomialRingsElementsNs M k q) :
    PolynomialRingsElementsNs M (k + 1) (p + q) := by
  unfold PolynomialRingsElementsNs at *; rw [polynomial_rings_le_lem_890]
  exact (hp.add hq).mono (max_le (polynomial_rings_le_lem_1554 _) (polynomial_rings_le_lem_1554 _)) (polynomial_rings_le_lem_1866 le_rfl le_rfl)

private theorem PolynomialRingsElementsNs.core_arithmetic_prop_lem_12 {p q : MvPolynomial σ ℤ} (hp : PolynomialRingsElementsNs M k p) (hq : PolynomialRingsElementsNs M k q) :
    PolynomialRingsElementsNs M (k + 1) (p - q) := by
  unfold PolynomialRingsElementsNs at *; rw [polynomial_rings_le_lem_890]
  exact (hp.core_arithmetic_prop_lem_12 hq).mono (max_le (polynomial_rings_le_lem_1554 _) (polynomial_rings_le_lem_1554 _)) (polynomial_rings_le_lem_1866 le_rfl le_rfl)

private theorem PolynomialRingsElementsNs.mul {p q : MvPolynomial σ ℤ} (hp : PolynomialRingsElementsNs M k p) (hq : PolynomialRingsElementsNs M k q) :
    PolynomialRingsElementsNs M (k + 1) (p * q) := by
  unfold PolynomialRingsElementsNs at *; rw [polynomial_rings_le_lem_890]
  exact (hp.mul hq).mono (polynomial_rings_le_lem_1866 le_rfl le_rfl) (polynomial_rings_le_lem_144 le_rfl le_rfl)

private theorem PolynomialRingsElementsNs.pow {p : MvPolynomial σ ℤ} (hp : PolynomialRingsElementsNs M k p) {n : ℕ}
    (hn : n ≤ IsPolynomialRingsLePred142 M k) : PolynomialRingsElementsNs M (k + 1) (p ^ n) := by
  unfold PolynomialRingsElementsNs at *; rw [polynomial_rings_le_lem_890]
  exact (hp.pow n).mono (polynomial_rings_le_lem_144 hn le_rfl) (polynomial_rings_le_lem_418 le_rfl hn)

private theorem PolynomialRingsElementsNs.sum_prod_mem_of_mvpoly_poly_lem {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hs : s.card ≤ IsPolynomialRingsLePred142 M k) (h : ∀ i ∈ s, PolynomialRingsElementsNs M k (f i)) :
    PolynomialRingsElementsNs M (k + 1) (∏ i ∈ s, f i) := by
  unfold PolynomialRingsElementsNs at *; rw [polynomial_rings_le_lem_890]
  exact (CombinatoricsGraphNs1108.sum_prod_mem_of_mvpoly_poly_lem s f h).mono (polynomial_rings_le_lem_144 hs le_rfl) (polynomial_rings_le_lem_418 le_rfl hs)

private theorem PolynomialRingsElementsNs.det {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n (MvPolynomial σ ℤ))
    (hn : Fintype.card n ≤ IsPolynomialRingsLePred142 M k) (h : ∀ i j, PolynomialRingsElementsNs M k (A i j)) :
    PolynomialRingsElementsNs M (k + 1) A.det := by
  unfold PolynomialRingsElementsNs at *; rw [polynomial_rings_le_lem_890]
  exact (CombinatoricsGraphNs1108.det A h).mono (polynomial_rings_le_lem_144 hn le_rfl)
    (polynomial_rings_le_lem_904 le_rfl hn)

private theorem PolynomialRingsElementsNs.combinatorics_graph_prop_of_mvpoly_poly_lem_94 {ι : Type} (T : ι → Prop) [DecidablePred T] (n : ι)
    {E : MvPolynomial ι ℤ} (h : PolynomialRingsElementsNs M k E) : PolynomialRingsElementsNs M (k + 1) (combinatorics_graph_prop_of_mvpoly_poly_lem_94 T n E) := by
  unfold PolynomialRingsElementsNs at *; rw [polynomial_rings_le_lem_890]
  exact (h.combinatorics_graph_prop_of_mvpoly_poly_lem_94 T n).mono (by rw [two_mul]; exact polynomial_rings_le_lem_1866 le_rfl le_rfl) (polynomial_rings_le_lem_1554 _)

private theorem PolynomialRingsElementsNs.combinatorics_graph_prop_of_mvpoly_poly_lem_138 {ι : Type} (T : ι → Prop) [DecidablePred T] (n : ι) {K : ℕ}
    {E : MvPolynomial ι ℤ} (h : PolynomialRingsElementsNs M k E) (hK : K ≤ IsPolynomialRingsLePred142 M k) :
    PolynomialRingsElementsNs M (k + 1) (combinatorics_graph_prop_of_mvpoly_poly_lem_138 T n K E) := by
  unfold PolynomialRingsElementsNs at *; rw [polynomial_rings_le_lem_890]
  exact (h.combinatorics_graph_prop_of_mvpoly_poly_lem_138 T n K).mono (polynomial_rings_le_lem_1866 le_rfl hK) (polynomial_rings_le_lem_1554 _)

private theorem PolynomialRingsElementsNs2.coeff {P : Polynomial (MvPolynomial σ ℤ)} (h : PolynomialRingsElementsNs2 M k P) (n : ℕ) :
    PolynomialRingsElementsNs M k (P.coeff n) :=
  PolynomialRingsNs2288.coeff h n

private theorem PolynomialRingsElementsNs2.C {p : MvPolynomial σ ℤ} (h : PolynomialRingsElementsNs M k p) : PolynomialRingsElementsNs2 M k (Polynomial.C p) :=
  PolynomialRingsNs2288.C h

private theorem PolynomialRingsElementsNs2.X (hM : 2 ≤ M) : PolynomialRingsElementsNs2 M k (Polynomial.X : Polynomial (MvPolynomial σ ℤ)) :=
  PolynomialRingsNs2288.X.mono ((by omega : 1 ≤ M).trans (polynomial_rings_le_lem_992 M k))
    ((by omega : 1 ≤ M).trans (polynomial_rings_le_lem_992 M k))

private theorem PolynomialRingsElementsNs2.mvpoly_poly_coeff_exists_lem (hM : 2 ≤ M) {n : ℕ} (hn : n ≤ IsPolynomialRingsLePred142 M k) :
    PolynomialRingsElementsNs2 M k (Polynomial.X ^ n : Polynomial (MvPolynomial σ ℤ)) :=
  (PolynomialRingsNs2288.X.pow n).mono (by rw [mul_one]; exact hn)
    (by rw [one_pow]; exact (by omega : 1 ≤ M).trans (polynomial_rings_le_lem_992 M k))

private theorem PolynomialRingsElementsNs2.add {P Q : Polynomial (MvPolynomial σ ℤ)} (hP : PolynomialRingsElementsNs2 M k P)
    (hQ : PolynomialRingsElementsNs2 M k Q) : PolynomialRingsElementsNs2 M (k + 1) (P + Q) := by
  unfold PolynomialRingsElementsNs2 at *; rw [polynomial_rings_le_lem_890]
  exact (hP.add hQ).mono (max_le (polynomial_rings_le_lem_1554 _) (polynomial_rings_le_lem_1554 _)) (polynomial_rings_le_lem_1866 le_rfl le_rfl)

private theorem PolynomialRingsElementsNs2.core_arithmetic_prop_lem_12 {P Q : Polynomial (MvPolynomial σ ℤ)} (hP : PolynomialRingsElementsNs2 M k P)
    (hQ : PolynomialRingsElementsNs2 M k Q) : PolynomialRingsElementsNs2 M (k + 1) (P - Q) := by
  unfold PolynomialRingsElementsNs2 at *; rw [polynomial_rings_le_lem_890]
  exact (hP.core_arithmetic_prop_lem_12 hQ).mono (max_le (polynomial_rings_le_lem_1554 _) (polynomial_rings_le_lem_1554 _)) (polynomial_rings_le_lem_1866 le_rfl le_rfl)

private theorem PolynomialRingsElementsNs2.mul {P Q : Polynomial (MvPolynomial σ ℤ)} (hP : PolynomialRingsElementsNs2 M k P)
    (hQ : PolynomialRingsElementsNs2 M k Q) : PolynomialRingsElementsNs2 M (k + 1) (P * Q) := by
  unfold PolynomialRingsElementsNs2 at *; rw [polynomial_rings_le_lem_890]
  exact (hP.mul hQ).mono (polynomial_rings_le_lem_1866 le_rfl le_rfl) (polynomial_rings_le_lem_144 le_rfl le_rfl)

private theorem PolynomialRingsElementsNs2.pow {P : Polynomial (MvPolynomial σ ℤ)} (hP : PolynomialRingsElementsNs2 M k P) {n : ℕ}
    (hn : n ≤ IsPolynomialRingsLePred142 M k) : PolynomialRingsElementsNs2 M (k + 1) (P ^ n) := by
  unfold PolynomialRingsElementsNs2 at *; rw [polynomial_rings_le_lem_890]
  exact (hP.pow n).mono (polynomial_rings_le_lem_144 hn le_rfl) (polynomial_rings_le_lem_418 le_rfl hn)

private theorem PolynomialRingsElementsNs2.core_arithmetic_prop_lem_8 {ι : Type*} (s : Finset ι) (f : ι → Polynomial (MvPolynomial σ ℤ))
    (hs : s.card ≤ IsPolynomialRingsLePred142 M k) (h : ∀ i ∈ s, PolynomialRingsElementsNs2 M k (f i)) :
    PolynomialRingsElementsNs2 M (k + 1) (∑ i ∈ s, f i) := by
  unfold PolynomialRingsElementsNs2 at *; rw [polynomial_rings_le_lem_890]
  exact (PolynomialRingsNs2288.core_arithmetic_prop_lem_8 s f h).mono (polynomial_rings_le_lem_1554 _) (polynomial_rings_le_lem_144 hs le_rfl)

private theorem PolynomialRingsElementsNs2.mvpoly_poly_deriv_mem_lem {P : Polynomial (MvPolynomial σ ℤ)} (hP : PolynomialRingsElementsNs2 M k P) :
    PolynomialRingsElementsNs2 M (k + 1) (Polynomial.derivative P) := by
  unfold PolynomialRingsElementsNs2 at *; rw [polynomial_rings_le_lem_890]
  exact hP.mvpoly_poly_deriv_mem_lem.mono (polynomial_rings_le_lem_1554 _) (polynomial_rings_le_lem_144 le_rfl le_rfl)

private theorem PolynomialRingsElementsNs2.comp {P Q : Polynomial (MvPolynomial σ ℤ)} (hP : PolynomialRingsElementsNs2 M k P)
    (hQ : PolynomialRingsElementsNs2 M k Q) : PolynomialRingsElementsNs2 M (k + 1) (P.comp Q) := by
  unfold PolynomialRingsElementsNs2 at *; rw [polynomial_rings_le_lem_890]
  exact (hP.comp hQ).mono (le_trans (by nlinarith) (polynomial_rings_le_lem_40 le_rfl le_rfl))
    (polynomial_rings_le_lem_1410 le_rfl le_rfl le_rfl)

private theorem PolynomialRingsElementsNs2.matrix_linear_prop_of_nat_deg_lem {P c : Polynomial (MvPolynomial σ ℤ)} (hc : c.Monic)
    (hcs : PolynomialRingsElementsNs2 M k c) (hP : PolynomialRingsElementsNs2 M k P) : PolynomialRingsElementsNs2 M (k + 1) (P %ₘ c) := by
  unfold PolynomialRingsElementsNs2 at *; rw [polynomial_rings_le_lem_890]
  exact (PolynomialRingsNs2288.matrix_linear_prop_of_nat_deg_lem hc hcs hP).mono (polynomial_rings_le_lem_40 le_rfl le_rfl)
    (polynomial_rings_le_lem_1410 le_rfl le_rfl le_rfl)

private theorem PolynomialRingsElementsNs2.aeval {τ : Type*} [Finite τ] {G : MvPolynomial τ ℤ}
    {x : τ → Polynomial (MvPolynomial σ ℤ)} (hG : PolynomialRingsElementsNs M k G) (hx : ∀ v, PolynomialRingsElementsNs2 M k (x v)) :
    PolynomialRingsElementsNs2 M (k + 1) (MvPolynomial.aeval x G) := by
  have := Fintype.ofFinite τ
  unfold PolynomialRingsElementsNs2 PolynomialRingsElementsNs at *; rw [polynomial_rings_le_lem_890]
  exact (PolynomialRingsNs2288.aeval G x hx).mono (polynomial_rings_le_lem_144 hG.1 le_rfl)
    (polynomial_rings_le_lem_1410 hG.2 le_rfl hG.1)

private theorem PolynomialRingsElementsNs.polynomial_rings_prop_of_finrank_lem {p : MvPolynomial σ ℤ} (h : PolynomialRingsElementsNs M k p) :
    p.totalDegree ≤ IsPolynomialRingsLePred142 M k ∧ ∀ m, |p.coeff m| ≤ (IsPolynomialRingsLePred142 M k : ℤ) :=
  ⟨h.1, fun m => CombinatoricsGraphNs1108.mvpoly_poly_coeff_le_lem_82 h m⟩

end h_step_hyp_11732

section Elements

variable {𝒞 : Cone} {d₀ d' M : ℕ}

private theorem poly_sum_prop_of_mvpoly_lem_2 {σ : Type*} {n : ℕ} (hn : n ≤ M)
    (v : Fin n → MvPolynomial σ ℤ) (core_arithmetic_eq_lem_15176 : ∀ i, PolynomialRingsElementsNs M 0 (v i)) :
    PolynomialRingsElementsNs2 M 1 (∑ i : Fin n, Polynomial.C (v i) * Polynomial.X ^ (i : ℕ)) := by
  refine PolynomialRingsElementsNs2.core_arithmetic_prop_lem_8 _ _ (by rw [Finset.card_univ, Fintype.card_fin, polynomial_rings_eq_lem_4402]; exact hn)
    fun i _ => ?_
  exact (PolynomialRingsNs2288.poly_prop_of_mvpoly_lem_26 (core_arithmetic_eq_lem_15176 i) i).mono
    (max_le le_rfl (by rw [polynomial_rings_eq_lem_4402]; have := i.2; omega)) le_rfl

private theorem polynomial_rings_eq_lem_5844 (hM : 2 ≤ M) (hd' : d' ≤ M) (f : Fin d' → SharpForm 𝒞 d₀ d') :
    PolynomialRingsElementsNs2 M 1 (polySumDef_16 fun k => (X (f k) : mvpolyPolyDef_678 𝒞 d₀ d')) :=
  poly_sum_prop_of_mvpoly_lem_2 hd' _ fun _ => PolynomialRingsElementsNs.X hM _

private theorem polynomial_rings_prop_lem_1288 (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (c : Bool) :
    PolynomialRingsElementsNs2 M 2 (polySumDef_8 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) :=
  ((PolynomialRingsElementsNs2.mvpoly_poly_coeff_exists_lem hM (by rw [polynomial_rings_eq_lem_4402]; exact hd₀)).mono (by norm_num)).add
    (poly_sum_prop_of_mvpoly_lem_2 hd₀ _ fun _ => PolynomialRingsElementsNs.X hM _)

private theorem polynomial_rings_prop_lem_1374 (hM : 2 ≤ M) (hd' : d' ≤ M) (c : Bool) :
    PolynomialRingsElementsNs2 M 2 (polySumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) :=
  ((PolynomialRingsElementsNs2.mvpoly_poly_coeff_exists_lem hM (by rw [polynomial_rings_eq_lem_4402]; exact hd')).mono (by norm_num)).add
    (poly_sum_prop_of_mvpoly_lem_2 hd' _ fun _ => PolynomialRingsElementsNs.X hM _)

private theorem witt_subspace_prop_lem_532 (c : Bool) : (polySumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic :=
  Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

private theorem polynomial_rings_eq_lem_4590 (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M) (c : Bool)
    (f : Fin d₀ → SharpForm 𝒞 d₀ d') :
    PolynomialRingsElementsNs2 M 4 (polySumDef_4 c fun k => (X (f k) : mvpolyPolyDef_678 𝒞 d₀ d')) := by
  refine PolynomialRingsElementsNs2.core_arithmetic_prop_lem_8 _ _ ?_ fun k _ => ?_
  · rw [Finset.card_univ, Fintype.card_fin]; exact hd₀.trans (polynomial_rings_le_lem_992 M 3)
  · exact ((PolynomialRingsElementsNs2.C (PolynomialRingsElementsNs.X hM _)).mono (by norm_num)).mul
      ((polynomial_rings_eq_lem_5844 hM hd' _).pow ((le_of_lt k.2).trans (hd₀.trans (polynomial_rings_le_lem_992 M 1))))

private theorem polynomial_rings_prop_lem_796 (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M) (c : Bool)
    (v : 𝒞.θ ⊕ 𝒞.η) : PolynomialRingsElementsNs2 M 4 (mvpolyPolyDef_974 (d₀ := d₀) (d' := d') c v) := by
  rcases v with a | j
  · exact polynomial_rings_eq_lem_4590 hM hd₀ hd' c _
  · exact (polynomial_rings_eq_lem_5844 hM hd' _).mono (by norm_num)

private theorem polynomial_rings_prop_of_poly_lem (hM : 2 ≤ M) (hd' : d' ≤ M) {k : ℕ} (hk : 2 ≤ k) (c : Bool)
    {h : Polynomial (mvpolyPolyDef_678 𝒞 d₀ d')} (hh : PolynomialRingsElementsNs2 M k h) (i : Fin d') :
    PolynomialRingsElementsNs M (k + 1) (polyDef_26 c h i) :=
  (PolynomialRingsElementsNs2.matrix_linear_prop_of_nat_deg_lem (witt_subspace_prop_lem_532 c) ((polynomial_rings_prop_lem_1374 hM hd' c).mono hk) hh).coeff i

private theorem polynomial_rings_prop_lem_1654 {k : ℕ} {E : mvpolyPolyDef_678 𝒞 d₀ d'} (hE : PolynomialRingsElementsNs M k E) :
    PolynomialRingsElementsNs M (k + 3) (wittSubspaceDef_208 E) :=
  ((hE.combinatorics_graph_prop_of_mvpoly_poly_lem_94 _ _).combinatorics_graph_prop_of_mvpoly_poly_lem_94 _ _).combinatorics_graph_prop_of_mvpoly_poly_lem_94 _ _

private theorem polynomial_rings_prop_of_poly_lem_14 (hM : 2 ≤ M) (hd' : d' ≤ M) {k : ℕ} (hk : 2 ≤ k) (c : Bool)
    {h : Polynomial (mvpolyPolyDef_678 𝒞 d₀ d')} (hh : PolynomialRingsElementsNs2 M k h) :
    PolynomialRingsElementsNs M (k + 3) (detDef_34 (polySumDef c) d' h) := by
  refine PolynomialRingsElementsNs.det _ ?_ fun i j => ?_
  · rw [Fintype.card_fin]; exact hd'.trans (polynomial_rings_le_lem_992 M _)
  · exact (PolynomialRingsElementsNs2.matrix_linear_prop_of_nat_deg_lem (witt_subspace_prop_lem_532 c) ((polynomial_rings_prop_lem_1374 hM hd' c).mono (by omega))
      ((PolynomialRingsElementsNs2.mvpoly_poly_coeff_exists_lem hM ((le_of_lt j.2).trans (hd'.trans (polynomial_rings_le_lem_992 M k)))).mul hh)).coeff i

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_1086 {τ : Type*} [Fintype τ] {N : ℕ} (hM : 2 ≤ M) (hN : N ≤ M)
    (hτ : Fintype.card τ ≤ 2 * M) {p : MvPolynomial τ ℤ} (hD : p.totalDegree ≤ N)
    (hB : ∀ m, |p.coeff m| ≤ (N : ℤ)) : PolynomialRingsElementsNs M 3 p := by
  have h := CombinatoricsGraphNs1108.card_prop_of_coeff_tot_deg_lem hD hB
  have h1 : N + 1 ≤ IsPolynomialRingsLePred142 M 1 := by
    rw [polynomial_rings_le_lem_890, polynomial_rings_eq_lem_4402]; exact polynomial_rings_le_lem_1866 hN (by omega)
  have h2 : Fintype.card τ ≤ IsPolynomialRingsLePred142 M 1 := by
    rw [polynomial_rings_le_lem_890, polynomial_rings_eq_lem_4402, two_mul] at *
    exact hτ.trans (polynomial_rings_le_lem_1866 le_rfl le_rfl)
  have h3 : (N + 1) ^ Fintype.card τ ≤ IsPolynomialRingsLePred142 M 2 := by
    rw [polynomial_rings_le_lem_890]; exact polynomial_rings_le_lem_418 h1 h2
  have h4 : N ≤ IsPolynomialRingsLePred142 M 2 := hN.trans (polynomial_rings_le_lem_992 M 2)
  refine h.mono (hN.trans (polynomial_rings_le_lem_992 M 3)) ?_
  rw [polynomial_rings_le_lem_890]; exact polynomial_rings_le_lem_144 h3 h4

end Elements

section PolynomialRingsNs504

variable {𝒞 : Cone} {d₀ d' M : ℕ}

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_756 (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M) {g : ℕ}
    (hg : g ≤ M) (hΦ : Fintype.card 𝒞.Φ ≤ M) {complex_analytic_eq_lem_98 : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)}
    (h_ideal_mem_hyp_38 : ∀ G ∈ complex_analytic_eq_lem_98, PolynomialRingsElementsNs M 4 G) (hW : ∀ f, PolynomialRingsElementsNs M 4 (𝒞.W f)) (c : Bool)
    (i : mvpolyPolyDef_220 𝒞 d' complex_analytic_eq_lem_98) :
    PolynomialRingsElementsNs M 10 (absMvpolyPolyDef (d₀ := d₀) complex_analytic_eq_lem_98 g c i) := by
  rcases i with k | ⟨G, k⟩ | k
  · exact (polynomial_rings_prop_of_poly_lem hM hd' (by norm_num) c
      ((polynomial_rings_prop_lem_1288 hM hd₀ c).comp ((polynomial_rings_eq_lem_5844 hM hd' _).mono (by norm_num))) k).mono
      (by norm_num)
  · exact (polynomial_rings_prop_of_poly_lem hM hd' (by norm_num) c
      (PolynomialRingsElementsNs2.aeval (h_ideal_mem_hyp_38 G.1 G.2) (polynomial_rings_prop_lem_796 hM hd₀ hd' c)) k).mono (by norm_num)
  · refine polynomial_rings_prop_of_poly_lem hM hd' (by norm_num) c (PolynomialRingsElementsNs2.core_arithmetic_prop_lem_12 ?_ ?_) k
    · refine PolynomialRingsElementsNs2.core_arithmetic_prop_lem_8 _ _ ?_ fun f _ => ?_
      · rw [Finset.card_univ]; exact hΦ.trans (polynomial_rings_le_lem_992 M 7)
      · exact ((polynomial_rings_eq_lem_5844 hM hd' _).mono (by norm_num)).mul
          ((PolynomialRingsElementsNs2.aeval (hW f) (polynomial_rings_prop_lem_796 hM hd₀ hd' c)).pow (hg.trans (polynomial_rings_le_lem_992 M 5)))
    · exact ((polynomial_rings_eq_lem_5844 hM hd' _).pow (hg.trans (polynomial_rings_le_lem_992 M 1))).mono (by norm_num)

private theorem polynomial_rings_prop_lem_1432 (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M)
    (hwt : ∀ v, 𝒞.mvpolyPolyIdealDef v ≤ M) (i : wittSubspaceDef_218 𝒞 d') :
    PolynomialRingsElementsNs M 8 (polyAbsDef_2 (d₀ := d₀) i) := by
  rcases i with k | k | ⟨v, k⟩
  · exact (polynomial_rings_prop_of_poly_lem hM hd' (by norm_num) true
      ((polynomial_rings_prop_lem_1374 hM hd' false).comp ((polynomial_rings_eq_lem_5844 hM hd' _).mono (by norm_num))) k).mono
      (by norm_num)
  · exact (polynomial_rings_prop_of_poly_lem hM hd' (by norm_num) true
      (((polynomial_rings_eq_lem_5844 hM hd' _).comp (polynomial_rings_eq_lem_5844 hM hd' _)).core_arithmetic_prop_lem_12
        ((PolynomialRingsElementsNs2.X hM).mono le_rfl)) k).mono (by norm_num)
  · refine polynomial_rings_prop_of_poly_lem hM hd' (by norm_num) true (PolynomialRingsElementsNs2.core_arithmetic_prop_lem_12 ?_ ?_) k
    · exact ((polynomial_rings_prop_lem_796 hM hd₀ hd' false v).comp
        ((polynomial_rings_eq_lem_5844 hM hd' _).mono (by norm_num))).mono (by norm_num)
    · exact ((polynomial_rings_eq_lem_4590 hM hd₀ hd' true _).pow
        ((hwt v).trans (polynomial_rings_le_lem_992 M 4))).mul
        ((polynomial_rings_prop_lem_796 hM hd₀ hd' true v).mono (by norm_num))

private theorem polynomial_rings_prop_lem_1502 (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M) {g a : ℕ}
    (hga : g * a ≤ IsPolynomialRingsLePred142 M 5) (c : Bool) :
    PolynomialRingsElementsNs M 9 (polyDerivDef_6 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g a c) :=
  polynomial_rings_prop_of_poly_lem_14 hM hd' (by norm_num) c
    (((((polynomial_rings_prop_lem_1288 hM hd₀ c).mvpoly_poly_deriv_mem_lem).comp ((polynomial_rings_eq_lem_5844 hM hd' _).mono (by norm_num))).mul
      ((polynomial_rings_eq_lem_5844 hM hd' _).mono (by norm_num))).pow hga)

private theorem polynomial_rings_prop_lem_534 (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M) :
    PolynomialRingsElementsNs M 7 (wittSubspaceDef_412 (𝒞 := 𝒞) (d₀ := d₀) (d' := d')) :=
  polynomial_rings_prop_of_poly_lem_14 hM hd' (by norm_num) true (polynomial_rings_eq_lem_4590 hM hd₀ hd' true _)

private theorem polynomial_rings_prop_lem_322 {k : ℕ} {E E' : mvpolyPolyDef_678 𝒞 d₀ d'} (hE : PolynomialRingsElementsNs M k E)
    (h_exp_le_hyp_114 : PolynomialRingsElementsNs M k E') : PolynomialRingsElementsNs M (k + 3) (wittSubspaceDef_590 E E') := by
  have hK : ∀ (T : SharpForm 𝒞 d₀ d' → Prop) [DecidablePred T] j, k ≤ j →
      max (suppMvpolyPolyDef_2 T E) (suppMvpolyPolyDef_2 T E') ≤ IsPolynomialRingsLePred142 M j := fun T _ j hj =>
    max_le ((tot_deg_le_of_mvpoly_poly_lem_260 T E).trans (hE.1.trans (polynomial_rings_le_lem_1088 M hj)))
      ((tot_deg_le_of_mvpoly_poly_lem_260 T E').trans (h_exp_le_hyp_114.1.trans (polynomial_rings_le_lem_1088 M hj)))
  exact ((hE.combinatorics_graph_prop_of_mvpoly_poly_lem_138 _ _ (hK _ k le_rfl)).combinatorics_graph_prop_of_mvpoly_poly_lem_138 _ _ (hK _ (k + 1) (by omega))).combinatorics_graph_prop_of_mvpoly_poly_lem_138 _ _
    (hK _ (k + 2) (by omega))

private theorem polynomial_rings_prop_lem_1310 (𝒞 : Cone) (g e a : ℕ) :
    (mvpolyPolyDef_838 (𝒞 := 𝒞) g e a).toNat ≤ a * e + 1 ∧
      (-(mvpolyPolyDef_838 (𝒞 := 𝒞) g e a)).toNat ≤ a * g * 𝒞.k₁ := by
  unfold mvpolyPolyDef_838
  have h1 : (0 : ℤ) ≤ a * g * 𝒞.k₁ := by positivity
  have h2 : (0 : ℤ) ≤ a * e := by positivity
  constructor <;> (rw [Int.toNat_le]; push_cast; nlinarith)

private theorem polynomial_rings_prop_lem_1104 (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M) {g e a a' : ℕ}
    (hg : g ≤ M) (he : e ≤ M) (ha : a ≤ M) (ha' : a' ≤ M) (hk₁ : 𝒞.k₁ ≤ M) (i : Fin 3) :
    PolynomialRingsElementsNs M 16 (absAbsDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) := by
  have hga : g * a ≤ IsPolynomialRingsLePred142 M 5 := by
    refine le_trans ?_ (polynomial_rings_le_lem_1088 M (by norm_num : 1 ≤ 5))
    rw [polynomial_rings_le_lem_890, polynomial_rings_eq_lem_4402]; exact polynomial_rings_le_lem_144 hg ha
  have h2 : IsPolynomialRingsLePred142 M 1 ≤ IsPolynomialRingsLePred142 M 7 := polynomial_rings_le_lem_1088 M (by norm_num)
  have h_le_hyp_8424 : a * g ≤ IsPolynomialRingsLePred142 M 1 := by
    rw [polynomial_rings_le_lem_890, polynomial_rings_eq_lem_4402]; exact polynomial_rings_le_lem_144 ha hg
  have hw := polynomial_rings_prop_lem_1310 𝒞 g e a
  have hneg : (-(mvpolyPolyDef_838 (𝒞 := 𝒞) g e a)).toNat ≤ IsPolynomialRingsLePred142 M 7 := by
    refine hw.2.trans (le_trans ?_ (polynomial_rings_le_lem_1088 M (by norm_num : 2 ≤ 7)))
    rw [polynomial_rings_le_lem_890]; exact polynomial_rings_le_lem_144 h_le_hyp_8424 (hk₁.trans (polynomial_rings_le_lem_992 M 1))
  have hpos : (mvpolyPolyDef_838 (𝒞 := 𝒞) g e a).toNat ≤ IsPolynomialRingsLePred142 M 7 := by
    refine hw.1.trans (le_trans ?_ (polynomial_rings_le_lem_1088 M (by norm_num : 2 ≤ 7)))
    have : a * e ≤ IsPolynomialRingsLePred142 M 1 := by
      rw [polynomial_rings_le_lem_890, polynomial_rings_eq_lem_4402]; exact polynomial_rings_le_lem_144 ha he
    rw [polynomial_rings_le_lem_890]; exact polynomial_rings_le_lem_1866 this ((by omega : 1 ≤ M).trans (polynomial_rings_le_lem_992 M 1))
  have hnum : PolynomialRingsElementsNs M 11 (wittSubspaceDef_272 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a') :=
    ((((PolynomialRingsElementsNs.X hM _).pow (by rw [polynomial_rings_eq_lem_4402]; exact ha')).mono (by norm_num)).mul
      (polynomial_rings_prop_lem_1502 hM hd₀ hd' hga true)).mul
      (((polynomial_rings_prop_lem_534 hM hd₀ hd').pow hneg).mono (by norm_num))
  have hden : PolynomialRingsElementsNs M 11 (wittSubspaceDef_70 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a') :=
    ((((PolynomialRingsElementsNs.X hM _).pow (by rw [polynomial_rings_eq_lem_4402]; exact ha')).mono (by norm_num)).mul
      (polynomial_rings_prop_lem_1502 hM hd₀ hd' hga false)).mul
      (((polynomial_rings_prop_lem_534 hM hd₀ hd').pow hpos).mono (by norm_num))
  fin_cases i
  · exact (((PolynomialRingsElementsNs.X hM _).mono (k' := 14) (by norm_num)).mul (polynomial_rings_prop_lem_322 hden hnum)).core_arithmetic_prop_lem_12
      (((PolynomialRingsElementsNs.X hM _).mono (k' := 14) (by norm_num)).mul (polynomial_rings_prop_lem_322 hnum hden))
  · exact (((PolynomialRingsElementsNs.X hM _).mono (k' := 1) (by norm_num)).core_arithmetic_prop_lem_12
      ((PolynomialRingsElementsNs.X hM _).mul (PolynomialRingsElementsNs.X hM _))).mono (by norm_num)
  · exact ((((PolynomialRingsElementsNs.X hM _).mul (PolynomialRingsElementsNs.X hM _)).add ((PolynomialRingsElementsNs.X hM _).mul (PolynomialRingsElementsNs.X hM _))).core_arithmetic_prop_lem_12
      (PolynomialRingsElementsNs.mvpoly_poly_eq_lem hM)).mono (by norm_num)

private theorem polynomial_rings_prop_lem_192 (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M) (a₀ : 𝒞.θ) (α : 𝒞.A)
    (hΔ : PolynomialRingsElementsNs M 4 (𝒞.Δ α)) :
    PolynomialRingsElementsNs M 17 (polyDerivProdDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α) := by
  have hX : PolynomialRingsElementsNs M 2 (X (den true) * X (den false) * X wittSubspaceDef_268 : mvpolyPolyDef_678 𝒞 d₀ d') :=
    ((PolynomialRingsElementsNs.X hM _).mul (PolynomialRingsElementsNs.X hM _)).mul ((PolynomialRingsElementsNs.X hM _).mono (by norm_num))
  have mvpoly_poly_tot_deg_le_lem_206 : PolynomialRingsElementsNs M 13 (∏ c : Bool,
      wittSubspaceDef_208 (detDef_34 (polySumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) d'
        (Polynomial.derivative (polySumDef c))) *
      wittSubspaceDef_208 (detDef_34 (polySumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) d'
        ((Polynomial.derivative (polySumDef_8 c)).comp (polyDef_12 c))) *
      wittSubspaceDef_208 (detDef_34 (polySumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) d' (polyDef_16 c))) := by
    refine PolynomialRingsElementsNs.sum_prod_mem_of_mvpoly_poly_lem _ _ ?_ fun c _ => ?_
    · rw [Finset.card_univ, Fintype.card_bool]; exact (by omega : 2 ≤ M).trans (polynomial_rings_le_lem_992 M 12)
    · exact (((polynomial_rings_prop_lem_1654 (polynomial_rings_prop_of_poly_lem_14 hM hd' (by norm_num) c
          (polynomial_rings_prop_lem_1374 hM hd' c).mvpoly_poly_deriv_mem_lem)).mono (by norm_num)).mul
        (polynomial_rings_prop_lem_1654 (polynomial_rings_prop_of_poly_lem_14 hM hd' (by norm_num) c
          ((polynomial_rings_prop_lem_1288 hM hd₀ c).mvpoly_poly_deriv_mem_lem.comp
            ((polynomial_rings_eq_lem_5844 hM hd' _).mono (k' := 3) (by norm_num)))))).mul
        ((polynomial_rings_prop_lem_1654 (polynomial_rings_prop_of_poly_lem_14 hM hd' (by norm_num) c
          ((polynomial_rings_eq_lem_5844 hM hd' _).mono (k' := 2) (by norm_num)))).mono (by norm_num))
  exact ((((hX.mono (by norm_num)).mul mvpoly_poly_tot_deg_le_lem_206).mul
    ((polynomial_rings_prop_lem_1654 (polynomial_rings_prop_of_poly_lem_14 hM hd' (by norm_num) true
      (polynomial_rings_prop_lem_796 hM hd₀ hd' true (Sum.inl a₀)))).mono (by norm_num))).mul
    ((polynomial_rings_prop_lem_1654 (polynomial_rings_prop_of_poly_lem_14 hM hd' (by norm_num) true
      (PolynomialRingsElementsNs2.aeval hΔ (polynomial_rings_prop_lem_796 hM hd₀ hd' true)))).mono (by norm_num))).mul
    ((polynomial_rings_prop_lem_1654 (polynomial_rings_prop_lem_534 hM hd₀ hd')).mono (by norm_num))

end PolynomialRingsNs504

section Final

variable {𝒞 : Cone} {d₀ d' M : ℕ}

private theorem polynomial_rings_le_lem_618 (hM : 2 ≤ M) : 16 ≤ IsPolynomialRingsLePred142 M 1 := by
  rw [polynomial_rings_le_lem_890, polynomial_rings_eq_lem_4402]
  calc 16 ≤ (M + 2) ^ 2 := by nlinarith
    _ ≤ polynomialRingsDef_764 M := polynomial_rings_le_lem_208   (by omega)

private theorem polynomial_rings_le_lem_1618 (hM : 2 ≤ M) {x : ℕ} (hx : x ≤ 16 * (M * M)) :
    x ≤ IsPolynomialRingsLePred142 M 2 := by
  refine hx.trans ?_
  rw [polynomial_rings_le_lem_890]
  exact polynomial_rings_le_lem_144 (polynomial_rings_le_lem_618 hM)
    (by rw [polynomial_rings_le_lem_890, polynomial_rings_eq_lem_4402]; exact polynomial_rings_le_lem_144 le_rfl le_rfl)

private theorem card_le_lem_940 (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M)
    (hθ : Fintype.card 𝒞.θ ≤ M) (hη : Fintype.card 𝒞.η ≤ M) (hΦ : Fintype.card 𝒞.Φ ≤ M) :
    Fintype.card (SharpForm 𝒞 d₀ d') ≤ IsPolynomialRingsLePred142 M 2 := by
  refine polynomial_rings_le_lem_1618 hM ?_
  simp only [SharpForm, wittSubspaceDef_858, wittSubspaceDef_770, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_unit, Fintype.card_fin]
  nlinarith [Nat.mul_le_mul hθ hd₀, Nat.mul_le_mul hη hd', Nat.mul_le_mul hΦ hd']

private theorem card_le_of_mvpoly_poly_lem (hM : 2 ≤ M) (hd' : d' ≤ M)
    (hθ : Fintype.card 𝒞.θ ≤ M) (hη : Fintype.card 𝒞.η ≤ M)
    {complex_analytic_eq_lem_98 : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)} (matrix_linear_mem_lem_2216 : complex_analytic_eq_lem_98.card ≤ M) :
    Fintype.card (mvpolyPolyDef_1442 𝒞 d' complex_analytic_eq_lem_98) ≤ IsPolynomialRingsLePred142 M 2 := by
  refine polynomial_rings_le_lem_1618 hM ?_
  simp only [mvpolyPolyDef_1442, mvpolyPolyDef_220, wittSubspaceDef_218, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_coe]
  nlinarith [Nat.mul_le_mul matrix_linear_mem_lem_2216 hd', Nat.mul_le_mul hθ hd', Nat.mul_le_mul hη hd']

def computableDef_36 (N a a' : ℕ) : ℕ := IsPolynomialRingsLePred142 (N + a + a' + 2) 20

private theorem computable_eq_lem_1284 :
    Computable (fun x : ℕ × ℕ × ℕ => computableDef_36 x.1 x.2.1 x.2.2) :=
  ((mvpoly_poly_abs_eq_lem_70 20).comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.nat_add.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)) (Primrec.const 2))).to_comp

theorem polynomial_rings_eq_lem_5228 : IsMvpolyPolyCardLePred8 computableDef_36 := by
  intro 𝒞 N d₀ d' g e a a' a₀ α complex_analytic_eq_lem_98 matrix_linear_mem_lem_2216 h_ideal_mem_hyp_38 hθ hη hΦ hk₁ hwt hW h_nat_deg_le_hyp_90 h_eq_hyp_666 hd₀ hd' hg he
  set M := N + a + a' + 2 with h_step_hyp_22732
  have hM : 2 ≤ M := by omega
  have hN : N ≤ M := by omega
  have hτ : Fintype.card (𝒞.θ ⊕ 𝒞.η) ≤ 2 * M := by rw [Fintype.card_sum]; omega
  have h_mem_hyp_600 : ∀ G ∈ complex_analytic_eq_lem_98, PolynomialRingsElementsNs M 4 G := fun G hG =>
    (polynomial_rings_prop_of_mvpoly_poly_lem_1086 hM hN hτ (h_ideal_mem_hyp_38 G hG).1 (h_ideal_mem_hyp_38 G hG).2).mono (by norm_num)
  have hW' : ∀ f, PolynomialRingsElementsNs M 4 (𝒞.W f) := fun f =>
    (polynomial_rings_prop_of_mvpoly_poly_lem_1086 hM hN hτ (hW f).1 (hW f).2).mono (by norm_num)
  have hΔ : PolynomialRingsElementsNs M 4 (𝒞.Δ α) := (polynomial_rings_prop_of_mvpoly_poly_lem_1086 hM hN hτ h_nat_deg_le_hyp_90 h_eq_hyp_666).mono (by norm_num)
  have h_le_hyp_1834 : ∀ v, 𝒞.mvpolyPolyIdealDef v ≤ M := by
    intro v; rcases v with _ | y
    · change 1 ≤ M; omega
    · exact (hwt y).trans hN
  have hU := (polynomial_rings_prop_lem_192 (d₀ := d₀) (d' := d') hM (hd₀.trans hN) (hd'.trans hN) a₀ α hΔ).mono
    (k' := 20) (by norm_num)
  refine ⟨⟨(card_le_lem_940 hM (hd₀.trans hN) (hd'.trans hN) (hθ.trans hN) (hη.trans hN)
    (hΦ.trans hN)).trans (polynomial_rings_le_lem_1088 M (by norm_num)),
    (card_le_of_mvpoly_poly_lem hM (hd'.trans hN) (hθ.trans hN) (hη.trans hN)
      (matrix_linear_mem_lem_2216.trans hN)).trans (polynomial_rings_le_lem_1088 M (by norm_num)), fun j => ?_⟩,
    hU.polynomial_rings_prop_of_finrank_lem.1, hU.polynomial_rings_prop_of_finrank_lem.2⟩
  rcases j with ⟨c, i⟩ | i | i
  · exact ((polynomial_rings_prop_lem_1654 (polynomial_rings_prop_of_mvpoly_poly_lem_756 hM (hd₀.trans hN) (hd'.trans hN) (hg.trans hN)
      (hΦ.trans hN) h_mem_hyp_600 hW' c i)).mono (by norm_num)).polynomial_rings_prop_of_finrank_lem
  · exact ((polynomial_rings_prop_lem_1654 (polynomial_rings_prop_lem_1432 hM (hd₀.trans hN) (hd'.trans hN) h_le_hyp_1834 i)).mono
      (by norm_num)).polynomial_rings_prop_of_finrank_lem
  · exact ((polynomial_rings_prop_lem_1104 hM (hd₀.trans hN) (hd'.trans hN) (hg.trans hN) (he.trans hN)
      (by omega) (by omega) (hk₁.trans hN) i).mono (by norm_num)).polynomial_rings_prop_of_finrank_lem

end Final

theorem polynomial_rings_eq_lem_2494 : IsComputableExistsPred8 :=
  ⟨computableDef_36, computable_eq_lem_1284, polynomial_rings_eq_lem_5228⟩

end Arithmetic2.AbelianHeights
