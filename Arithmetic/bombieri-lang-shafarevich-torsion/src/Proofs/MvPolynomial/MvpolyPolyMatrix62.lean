module
public import Proofs.WittVector.WittIntermediateFieldNumberField
public import Proofs.MvPolynomial.MvpolyPolyAlgHom4

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial AuxNs1303

section AuxNs896

def auxDef_8440 (u : ℕ) : ℕ := (u + 2) ^ (2 * u + 2)

def auxDef_9949 (M k : ℕ) : ℕ := auxDef_8440^[k] M

private theorem aux_le_lem_1008 {u e : ℕ} (he : e ≤ 2 * u + 2) : (u + 2) ^ e ≤ auxDef_8440 u :=
  Nat.pow_le_pow_right (by omega) he

private theorem aux_le_lem_8504 (u : ℕ) : u ≤ auxDef_8440 u :=
  le_trans (by rw [pow_one]; omega) (aux_le_lem_1008 (u := u) (e := 1) (by omega))

private theorem aux_eq_lem_9929 (M : ℕ) : auxDef_9949 M 0 = M := rfl

private theorem aux_eq_lem_7576 (M k : ℕ) : auxDef_9949 M (k + 1) = auxDef_8440 (auxDef_9949 M k) :=
  Function.iterate_succ_apply' auxDef_8440 k M

private theorem aux_le_lem_5925 (M : ℕ) {k k' : ℕ} (h : k ≤ k') : auxDef_9949 M k ≤ auxDef_9949 M k' :=
  (monotone_nat_of_le_succ fun j => by rw [aux_eq_lem_7576]; exact aux_le_lem_8504 _) h

private theorem aux_le_lem_5383 (M k : ℕ) : M ≤ auxDef_9949 M k :=
  aux_le_lem_5925 M (Nat.zero_le k)

private theorem aux_le_lem_10123 {s t u : ℕ} (hs : s ≤ u) (ht : t ≤ u) : s + t ≤ auxDef_8440 u :=
  le_trans (by nlinarith) (aux_le_lem_1008 (u := u) (e := 2) (by omega))

private theorem aux_le_lem_204 {s t u : ℕ} (hs : s ≤ u) (ht : t ≤ u) :
    (s + 1) * (t + 1) ≤ auxDef_8440 u :=
  le_trans (by nlinarith [Nat.mul_le_mul hs ht]) (aux_le_lem_1008 (u := u) (e := 2) (by omega))

private theorem aux_le_lem_699 {s t u : ℕ} (hs : s ≤ u) (ht : t ≤ u) : s * t ≤ auxDef_8440 u :=
  le_trans (by nlinarith) (aux_le_lem_204 hs ht)

private theorem aux_le_lem_2312 {s t u : ℕ} (hs : s ≤ u) (ht : t ≤ u) : s ^ t ≤ auxDef_8440 u :=
  (Nat.pow_le_pow_left (by omega) t).trans (aux_le_lem_1008 (by omega))

private theorem aux_le_lem_7789 {s t r u : ℕ} (hs : s ≤ u) (ht : t ≤ u) (hr : r ≤ u) :
    s * (t + 1) ^ r ≤ auxDef_8440 u :=
  calc s * (t + 1) ^ r ≤ (u + 2) * (u + 2) ^ u :=
        Nat.mul_le_mul (by omega)
          ((Nat.pow_le_pow_left (by omega) r).trans (Nat.pow_le_pow_right (by omega) hr))
    _ = (u + 2) ^ (u + 1) := by ring
    _ ≤ auxDef_8440 u := aux_le_lem_1008 (by omega)

private theorem aux_le_lem_4907 {s t u : ℕ} (hs : s ≤ u) (ht : t ≤ u) :
    t.factorial * s ^ t ≤ auxDef_8440 u :=
  calc t.factorial * s ^ t ≤ (u + 2) ^ u * (u + 2) ^ u :=
        Nat.mul_le_mul ((Nat.factorial_le_pow t).trans ((Nat.pow_le_pow_left (by omega) t).trans
          (Nat.pow_le_pow_right (by omega) ht)))
          ((Nat.pow_le_pow_left (by omega) t).trans (Nat.pow_le_pow_right (by omega) ht))
    _ = (u + 2) ^ (2 * u) := by ring
    _ ≤ auxDef_8440 u := aux_le_lem_1008 (by omega)

private theorem computable_lem_346 : Primrec auxDef_8440 := by
  have aux_sym_5406 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact (aux_sym_5406.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 2))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
      (Primrec.const 2))).of_eq fun u => rfl

private theorem computable_lem_815 (k : ℕ) : Primrec (auxDef_8440^[k]) := by
  induction k with
  | zero => rw [Function.iterate_zero]; exact Primrec.id
  | succ k ih => rw [Function.iterate_succ']; exact computable_lem_346.comp ih

end AuxNs896

section h_step_10325

variable {σ : Type*} {M k : ℕ}

private def AuxNs2563 (M k : ℕ) (p : MvPolynomial σ ℤ) : Prop :=
  AuxNs6900 (auxDef_9949 M k) (auxDef_9949 M k) p

private def AuxNs2644 (M k : ℕ) (P : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  AuxNs6738 (auxDef_9949 M k) (auxDef_9949 M k) P

private theorem AuxNs2563.mono {p : MvPolynomial σ ℤ} (h : AuxNs2563 M k p) {k' : ℕ} (hk : k ≤ k') :
    AuxNs2563 M k' p :=
  AuxNs6900.mono h (aux_le_lem_5925 M hk) (aux_le_lem_5925 M hk)

private theorem AuxNs2644.mono {P : Polynomial (MvPolynomial σ ℤ)} (h : AuxNs2644 M k P) {k' : ℕ}
    (hk : k ≤ k') : AuxNs2644 M k' P :=
  AuxNs6738.mono h (aux_le_lem_5925 M hk) (aux_le_lem_5925 M hk)

private theorem AuxNs2563.X (hM : 2 ≤ M) (i : σ) : AuxNs2563 M 0 (MvPolynomial.X i : MvPolynomial σ ℤ) :=
  (AuxNs6900.X i).mono (by rw [aux_eq_lem_9929]; omega) (by rw [aux_eq_lem_9929]; omega)

private theorem AuxNs2563.aux_sym_62 (hM : 2 ≤ M) : AuxNs2563 M k (1 : MvPolynomial σ ℤ) :=
  (AuxNs6900.aux_sym_62 _).mono le_rfl ((by omega : 1 ≤ M).trans (aux_le_lem_5383 M k))

private theorem AuxNs2563.add {p q : MvPolynomial σ ℤ} (hp : AuxNs2563 M k p) (hq : AuxNs2563 M k q) :
    AuxNs2563 M (k + 1) (p + q) := by
  unfold AuxNs2563 at *; rw [aux_eq_lem_7576]
  exact (hp.add hq).mono (max_le (aux_le_lem_8504 _) (aux_le_lem_8504 _)) (aux_le_lem_10123 le_rfl le_rfl)

private theorem AuxNs2563.aux_sym_60 {p q : MvPolynomial σ ℤ} (hp : AuxNs2563 M k p) (hq : AuxNs2563 M k q) :
    AuxNs2563 M (k + 1) (p - q) := by
  unfold AuxNs2563 at *; rw [aux_eq_lem_7576]
  exact (hp.aux_sym_60 hq).mono (max_le (aux_le_lem_8504 _) (aux_le_lem_8504 _)) (aux_le_lem_10123 le_rfl le_rfl)

private theorem AuxNs2563.mul {p q : MvPolynomial σ ℤ} (hp : AuxNs2563 M k p) (hq : AuxNs2563 M k q) :
    AuxNs2563 M (k + 1) (p * q) := by
  unfold AuxNs2563 at *; rw [aux_eq_lem_7576]
  exact (hp.mul hq).mono (aux_le_lem_10123 le_rfl le_rfl) (aux_le_lem_699 le_rfl le_rfl)

private theorem AuxNs2563.pow {p : MvPolynomial σ ℤ} (hp : AuxNs2563 M k p) {n : ℕ}
    (hn : n ≤ auxDef_9949 M k) : AuxNs2563 M (k + 1) (p ^ n) := by
  unfold AuxNs2563 at *; rw [aux_eq_lem_7576]
  exact (hp.pow n).mono (aux_le_lem_699 hn le_rfl) (aux_le_lem_2312 le_rfl hn)

private theorem AuxNs2563.aux_decl_100 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hs : s.card ≤ auxDef_9949 M k) (h : ∀ i ∈ s, AuxNs2563 M k (f i)) :
    AuxNs2563 M (k + 1) (∏ i ∈ s, f i) := by
  unfold AuxNs2563 at *; rw [aux_eq_lem_7576]
  exact (AuxNs6900.aux_decl_100 s f h).mono (aux_le_lem_699 hs le_rfl) (aux_le_lem_2312 le_rfl hs)

private theorem AuxNs2563.det {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n (MvPolynomial σ ℤ))
    (hn : Fintype.card n ≤ auxDef_9949 M k) (h : ∀ i j, AuxNs2563 M k (A i j)) :
    AuxNs2563 M (k + 1) A.det := by
  unfold AuxNs2563 at *; rw [aux_eq_lem_7576]
  exact (AuxNs6900.det A h).mono (aux_le_lem_699 hn le_rfl)
    (aux_le_lem_4907 le_rfl hn)

private theorem AuxNs2563.mvpoly_aux_3 {ι : Type} (T : ι → Prop) [DecidablePred T] (n : ι)
    {E : MvPolynomial ι ℤ} (h : AuxNs2563 M k E) : AuxNs2563 M (k + 1) (mvpoly_aux_3 T n E) := by
  unfold AuxNs2563 at *; rw [aux_eq_lem_7576]
  exact (h.mvpoly_aux_3 T n).mono (by rw [two_mul]; exact aux_le_lem_10123 le_rfl le_rfl) (aux_le_lem_8504 _)

private theorem AuxNs2563.mvpoly_aux_4 {ι : Type} (T : ι → Prop) [DecidablePred T] (n : ι) {K : ℕ}
    {E : MvPolynomial ι ℤ} (h : AuxNs2563 M k E) (hK : K ≤ auxDef_9949 M k) :
    AuxNs2563 M (k + 1) (mvpoly_aux_4 T n K E) := by
  unfold AuxNs2563 at *; rw [aux_eq_lem_7576]
  exact (h.mvpoly_aux_4 T n K).mono (aux_le_lem_10123 le_rfl hK) (aux_le_lem_8504 _)

private theorem AuxNs2644.coeff {P : Polynomial (MvPolynomial σ ℤ)} (h : AuxNs2644 M k P) (n : ℕ) :
    AuxNs2563 M k (P.coeff n) :=
  AuxNs6738.coeff h n

private theorem AuxNs2644.C {p : MvPolynomial σ ℤ} (h : AuxNs2563 M k p) : AuxNs2644 M k (Polynomial.C p) :=
  AuxNs6738.C h

private theorem AuxNs2644.X (hM : 2 ≤ M) : AuxNs2644 M k (Polynomial.X : Polynomial (MvPolynomial σ ℤ)) :=
  AuxNs6738.X.mono ((by omega : 1 ≤ M).trans (aux_le_lem_5383 M k))
    ((by omega : 1 ≤ M).trans (aux_le_lem_5383 M k))

private theorem AuxNs2644.aux_lem_139 (hM : 2 ≤ M) {n : ℕ} (hn : n ≤ auxDef_9949 M k) :
    AuxNs2644 M k (Polynomial.X ^ n : Polynomial (MvPolynomial σ ℤ)) :=
  (AuxNs6738.X.pow n).mono (by rw [mul_one]; exact hn)
    (by rw [one_pow]; exact (by omega : 1 ≤ M).trans (aux_le_lem_5383 M k))

private theorem AuxNs2644.add {P Q : Polynomial (MvPolynomial σ ℤ)} (hP : AuxNs2644 M k P)
    (hQ : AuxNs2644 M k Q) : AuxNs2644 M (k + 1) (P + Q) := by
  unfold AuxNs2644 at *; rw [aux_eq_lem_7576]
  exact (hP.add hQ).mono (max_le (aux_le_lem_8504 _) (aux_le_lem_8504 _)) (aux_le_lem_10123 le_rfl le_rfl)

private theorem AuxNs2644.aux_sym_60 {P Q : Polynomial (MvPolynomial σ ℤ)} (hP : AuxNs2644 M k P)
    (hQ : AuxNs2644 M k Q) : AuxNs2644 M (k + 1) (P - Q) := by
  unfold AuxNs2644 at *; rw [aux_eq_lem_7576]
  exact (hP.aux_sym_60 hQ).mono (max_le (aux_le_lem_8504 _) (aux_le_lem_8504 _)) (aux_le_lem_10123 le_rfl le_rfl)

private theorem AuxNs2644.mul {P Q : Polynomial (MvPolynomial σ ℤ)} (hP : AuxNs2644 M k P)
    (hQ : AuxNs2644 M k Q) : AuxNs2644 M (k + 1) (P * Q) := by
  unfold AuxNs2644 at *; rw [aux_eq_lem_7576]
  exact (hP.mul hQ).mono (aux_le_lem_10123 le_rfl le_rfl) (aux_le_lem_699 le_rfl le_rfl)

private theorem AuxNs2644.pow {P : Polynomial (MvPolynomial σ ℤ)} (hP : AuxNs2644 M k P) {n : ℕ}
    (hn : n ≤ auxDef_9949 M k) : AuxNs2644 M (k + 1) (P ^ n) := by
  unfold AuxNs2644 at *; rw [aux_eq_lem_7576]
  exact (hP.pow n).mono (aux_le_lem_699 hn le_rfl) (aux_le_lem_2312 le_rfl hn)

private theorem AuxNs2644.aux_sym_39 {ι : Type*} (s : Finset ι) (f : ι → Polynomial (MvPolynomial σ ℤ))
    (hs : s.card ≤ auxDef_9949 M k) (h : ∀ i ∈ s, AuxNs2644 M k (f i)) :
    AuxNs2644 M (k + 1) (∑ i ∈ s, f i) := by
  unfold AuxNs2644 at *; rw [aux_eq_lem_7576]
  exact (AuxNs6738.aux_sym_39 s f h).mono (aux_le_lem_8504 _) (aux_le_lem_699 hs le_rfl)

private theorem AuxNs2644.aux_lem_224 {P : Polynomial (MvPolynomial σ ℤ)} (hP : AuxNs2644 M k P) :
    AuxNs2644 M (k + 1) (Polynomial.derivative P) := by
  unfold AuxNs2644 at *; rw [aux_eq_lem_7576]
  exact hP.aux_lem_224.mono (aux_le_lem_8504 _) (aux_le_lem_699 le_rfl le_rfl)

private theorem AuxNs2644.comp {P Q : Polynomial (MvPolynomial σ ℤ)} (hP : AuxNs2644 M k P)
    (hQ : AuxNs2644 M k Q) : AuxNs2644 M (k + 1) (P.comp Q) := by
  unfold AuxNs2644 at *; rw [aux_eq_lem_7576]
  exact (hP.comp hQ).mono (le_trans (by nlinarith) (aux_le_lem_204 le_rfl le_rfl))
    (aux_le_lem_7789 le_rfl le_rfl le_rfl)

private theorem AuxNs2644.of_poly_lem_4 {P c : Polynomial (MvPolynomial σ ℤ)} (hc : c.Monic)
    (hcs : AuxNs2644 M k c) (hP : AuxNs2644 M k P) : AuxNs2644 M (k + 1) (P %ₘ c) := by
  unfold AuxNs2644 at *; rw [aux_eq_lem_7576]
  exact (AuxNs6738.of_poly_lem_4 hc hcs hP).mono (aux_le_lem_204 le_rfl le_rfl)
    (aux_le_lem_7789 le_rfl le_rfl le_rfl)

private theorem AuxNs2644.aeval {τ : Type*} [Finite τ] {G : MvPolynomial τ ℤ}
    {x : τ → Polynomial (MvPolynomial σ ℤ)} (hG : AuxNs2563 M k G) (hx : ∀ v, AuxNs2644 M k (x v)) :
    AuxNs2644 M (k + 1) (MvPolynomial.aeval x G) := by
  have := Fintype.ofFinite τ
  unfold AuxNs2644 AuxNs2563 at *; rw [aux_eq_lem_7576]
  exact (AuxNs6738.aeval G x hx).mono (aux_le_lem_699 hG.1 le_rfl)
    (aux_le_lem_7789 hG.2 le_rfl hG.1)

private theorem AuxNs2563.aux_sym_5639 {p : MvPolynomial σ ℤ} (h : AuxNs2563 M k p) :
    p.totalDegree ≤ auxDef_9949 M k ∧ ∀ m, |p.coeff m| ≤ (auxDef_9949 M k : ℤ) :=
  ⟨h.1, fun m => AuxNs6900.coeff_le_lem_30 h m⟩

end h_step_10325

section Elements

variable {𝒞 : Cone} {d₀ d' M : ℕ}

private theorem poly_sum_of_mvpoly_lem_2 {σ : Type*} {n : ℕ} (hn : n ≤ M)
    (v : Fin n → MvPolynomial σ ℤ) (aux_sym_6589 : ∀ i, AuxNs2563 M 0 (v i)) :
    AuxNs2644 M 1 (∑ i : Fin n, Polynomial.C (v i) * Polynomial.X ^ (i : ℕ)) := by
  refine AuxNs2644.aux_sym_39 _ _ (by rw [Finset.card_univ, Fintype.card_fin, aux_eq_lem_9929]; exact hn)
    fun i _ => ?_
  exact (AuxNs6738.poly_of_mvpoly_lem_19 (aux_sym_6589 i) i).mono
    (max_le le_rfl (by rw [aux_eq_lem_9929]; have := i.2; omega)) le_rfl

private theorem aux_lem_26006 (hM : 2 ≤ M) (hd' : d' ≤ M) (f : Fin d' → AuxNs1303 𝒞 d₀ d') :
    AuxNs2644 M 1 (polySumDef_26 fun k => (X (f k) : mvpolyDef_152 𝒞 d₀ d')) :=
  poly_sum_of_mvpoly_lem_2 hd' _ fun _ => AuxNs2563.X hM _

private theorem aux_lem_20917 (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (c : Bool) :
    AuxNs2644 M 2 (polySumDef_16 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) :=
  ((AuxNs2644.aux_lem_139 hM (by rw [aux_eq_lem_9929]; exact hd₀)).mono (by norm_num)).add
    (poly_sum_of_mvpoly_lem_2 hd₀ _ fun _ => AuxNs2563.X hM _)

private theorem aux_lem_22380 (hM : 2 ≤ M) (hd' : d' ≤ M) (c : Bool) :
    AuxNs2644 M 2 (polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) :=
  ((AuxNs2644.aux_lem_139 hM (by rw [aux_eq_lem_9929]; exact hd')).mono (by norm_num)).add
    (poly_sum_of_mvpoly_lem_2 hd' _ fun _ => AuxNs2563.X hM _)

private theorem poly_lem_93 (c : Bool) : (polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic :=
  Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

private theorem aux_lem_20825 (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M) (c : Bool)
    (f : Fin d₀ → AuxNs1303 𝒞 d₀ d') :
    AuxNs2644 M 4 (polySumDef_10 c fun k => (X (f k) : mvpolyDef_152 𝒞 d₀ d')) := by
  refine AuxNs2644.aux_sym_39 _ _ ?_ fun k _ => ?_
  · rw [Finset.card_univ, Fintype.card_fin]; exact hd₀.trans (aux_le_lem_5383 M 3)
  · exact ((AuxNs2644.C (AuxNs2563.X hM _)).mono (by norm_num)).mul
      ((aux_lem_26006 hM hd' _).pow ((le_of_lt k.2).trans (hd₀.trans (aux_le_lem_5383 M 1))))

private theorem aux_lem_12660 (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M) (c : Bool)
    (v : 𝒞.θ ⊕ 𝒞.η) : AuxNs2644 M 4 (auxDef_9411 (d₀ := d₀) (d' := d') c v) := by
  rcases v with a | j
  · exact aux_lem_20825 hM hd₀ hd' c _
  · exact (aux_lem_26006 hM hd' _).mono (by norm_num)

private theorem of_poly_lem_18 (hM : 2 ≤ M) (hd' : d' ≤ M) {k : ℕ} (hk : 2 ≤ k) (c : Bool)
    {h : Polynomial (mvpolyDef_152 𝒞 d₀ d')} (hh : AuxNs2644 M k h) (i : Fin d') :
    AuxNs2563 M (k + 1) (polyDef_49 c h i) :=
  (AuxNs2644.of_poly_lem_4 (poly_lem_93 c) ((aux_lem_22380 hM hd' c).mono hk) hh).coeff i

private theorem aux_lem_27378 {k : ℕ} {E : mvpolyDef_152 𝒞 d₀ d'} (hE : AuxNs2563 M k E) :
    AuxNs2563 M (k + 3) (auxDef_2382 E) :=
  ((hE.mvpoly_aux_3 _ _).mvpoly_aux_3 _ _).mvpoly_aux_3 _ _

private theorem of_poly_lem_125 (hM : 2 ≤ M) (hd' : d' ≤ M) {k : ℕ} (hk : 2 ≤ k) (c : Bool)
    {h : Polynomial (mvpolyDef_152 𝒞 d₀ d')} (hh : AuxNs2644 M k h) :
    AuxNs2563 M (k + 3) (aux_sym_9797 (polySumDef_4 c) d' h) := by
  refine AuxNs2563.det _ ?_ fun i j => ?_
  · rw [Fintype.card_fin]; exact hd'.trans (aux_le_lem_5383 M _)
  · exact (AuxNs2644.of_poly_lem_4 (poly_lem_93 c) ((aux_lem_22380 hM hd' c).mono (by omega))
      ((AuxNs2644.aux_lem_139 hM ((le_of_lt j.2).trans (hd'.trans (aux_le_lem_5383 M k)))).mul hh)).coeff i

private theorem of_mvpoly_card_lem_21 {τ : Type*} [Fintype τ] {N : ℕ} (hM : 2 ≤ M) (hN : N ≤ M)
    (hτ : Fintype.card τ ≤ 2 * M) {p : MvPolynomial τ ℤ} (hD : p.totalDegree ≤ N)
    (hB : ∀ m, |p.coeff m| ≤ (N : ℤ)) : AuxNs2563 M 3 p := by
  have h := AuxNs6900.card_of_mvpoly_coeff_lem_2 hD hB
  have h1 : N + 1 ≤ auxDef_9949 M 1 := by
    rw [aux_eq_lem_7576, aux_eq_lem_9929]; exact aux_le_lem_10123 hN (by omega)
  have h2 : Fintype.card τ ≤ auxDef_9949 M 1 := by
    rw [aux_eq_lem_7576, aux_eq_lem_9929, two_mul] at *
    exact hτ.trans (aux_le_lem_10123 le_rfl le_rfl)
  have h3 : (N + 1) ^ Fintype.card τ ≤ auxDef_9949 M 2 := by
    rw [aux_eq_lem_7576]; exact aux_le_lem_2312 h1 h2
  have h4 : N ≤ auxDef_9949 M 2 := hN.trans (aux_le_lem_5383 M 2)
  refine h.mono (hN.trans (aux_le_lem_5383 M 3)) ?_
  rw [aux_eq_lem_7576]; exact aux_le_lem_699 h3 h4

end Elements

section AuxNs1574

variable {𝒞 : Cone} {d₀ d' M : ℕ}

private theorem of_mvpoly_finset_lem_17 (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M) {g : ℕ}
    (hg : g ≤ M) (hΦ : Fintype.card 𝒞.Φ ≤ M) {aux_sym_1281 : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)}
    (h_step_27057 : ∀ G ∈ aux_sym_1281, AuxNs2563 M 4 G) (hW : ∀ f, AuxNs2563 M 4 (𝒞.W f)) (c : Bool)
    (i : mvpolyFinsetDef_3 𝒞 d' aux_sym_1281) :
    AuxNs2563 M 10 (mvpolyFinsetAevalDef_4 (d₀ := d₀) aux_sym_1281 g c i) := by
  rcases i with k | ⟨G, k⟩ | k
  · exact (of_poly_lem_18 hM hd' (by norm_num) c
      ((aux_lem_20917 hM hd₀ c).comp ((aux_lem_26006 hM hd' _).mono (by norm_num))) k).mono
      (by norm_num)
  · exact (of_poly_lem_18 hM hd' (by norm_num) c
      (AuxNs2644.aeval (h_step_27057 G.1 G.2) (aux_lem_12660 hM hd₀ hd' c)) k).mono (by norm_num)
  · refine of_poly_lem_18 hM hd' (by norm_num) c (AuxNs2644.aux_sym_60 ?_ ?_) k
    · refine AuxNs2644.aux_sym_39 _ _ ?_ fun f _ => ?_
      · rw [Finset.card_univ]; exact hΦ.trans (aux_le_lem_5383 M 7)
      · exact ((aux_lem_26006 hM hd' _).mono (by norm_num)).mul
          ((AuxNs2644.aeval (hW f) (aux_lem_12660 hM hd₀ hd' c)).pow (hg.trans (aux_le_lem_5383 M 5)))
    · exact ((aux_lem_26006 hM hd' _).pow (hg.trans (aux_le_lem_5383 M 1))).mono (by norm_num)

private theorem aux_lem_23469 (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M)
    (hwt : ∀ v, 𝒞.aux_sym_257 v ≤ M) (i : auxDef_2512 𝒞 d') :
    AuxNs2563 M 8 (polyDef_206 (d₀ := d₀) i) := by
  rcases i with k | k | ⟨v, k⟩
  · exact (of_poly_lem_18 hM hd' (by norm_num) true
      ((aux_lem_22380 hM hd' false).comp ((aux_lem_26006 hM hd' _).mono (by norm_num))) k).mono
      (by norm_num)
  · exact (of_poly_lem_18 hM hd' (by norm_num) true
      (((aux_lem_26006 hM hd' _).comp (aux_lem_26006 hM hd' _)).aux_sym_60
        ((AuxNs2644.X hM).mono le_rfl)) k).mono (by norm_num)
  · refine of_poly_lem_18 hM hd' (by norm_num) true (AuxNs2644.aux_sym_60 ?_ ?_) k
    · exact ((aux_lem_12660 hM hd₀ hd' false v).comp
        ((aux_lem_26006 hM hd' _).mono (by norm_num))).mono (by norm_num)
    · exact ((aux_lem_20825 hM hd₀ hd' true _).pow
        ((hwt v).trans (aux_le_lem_5383 M 4))).mul
        ((aux_lem_12660 hM hd₀ hd' true v).mono (by norm_num))

private theorem aux_lem_24642 (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M) {g a : ℕ}
    (hga : g * a ≤ auxDef_9949 M 5) (c : Bool) :
    AuxNs2563 M 9 (polyDef_207 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g a c) :=
  of_poly_lem_125 hM hd' (by norm_num) c
    (((((aux_lem_20917 hM hd₀ c).aux_lem_224).comp ((aux_lem_26006 hM hd' _).mono (by norm_num))).mul
      ((aux_lem_26006 hM hd' _).mono (by norm_num))).pow hga)

private theorem aux_lem_8437 (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M) :
    AuxNs2563 M 7 (auxDef_4775 (𝒞 := 𝒞) (d₀ := d₀) (d' := d')) :=
  of_poly_lem_125 hM hd' (by norm_num) true (aux_lem_20825 hM hd₀ hd' true _)

private theorem aux_lem_5182 {k : ℕ} {E E' : mvpolyDef_152 𝒞 d₀ d'} (hE : AuxNs2563 M k E)
    (h_step_42058 : AuxNs2563 M k E') : AuxNs2563 M (k + 3) (auxDef_7822 E E') := by
  have hK : ∀ (T : AuxNs1303 𝒞 d₀ d' → Prop) [DecidablePred T] j, k ≤ j →
      max (mvpolyDef_199 T E) (mvpolyDef_199 T E') ≤ auxDef_9949 M j := fun T _ j hj =>
    max_le ((mvpoly_le_lem_236 T E).trans (hE.1.trans (aux_le_lem_5925 M hj)))
      ((mvpoly_le_lem_236 T E').trans (h_step_42058.1.trans (aux_le_lem_5925 M hj)))
  exact ((hE.mvpoly_aux_4 _ _ (hK _ k le_rfl)).mvpoly_aux_4 _ _ (hK _ (k + 1) (by omega))).mvpoly_aux_4 _ _
    (hK _ (k + 2) (by omega))

private theorem aux_le_lem_6843 (𝒞 : Cone) (g e a : ℕ) :
    (auxDef_7992 (𝒞 := 𝒞) g e a).toNat ≤ a * e + 1 ∧
      (-(auxDef_7992 (𝒞 := 𝒞) g e a)).toNat ≤ a * g * 𝒞.k₁ := by
  unfold auxDef_7992
  have h1 : (0 : ℤ) ≤ a * g * 𝒞.k₁ := by positivity
  have h2 : (0 : ℤ) ≤ a * e := by positivity
  constructor <;> (rw [Int.toNat_le]; push_cast; nlinarith)

private theorem aux_lem_17888 (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M) {g e a a' : ℕ}
    (hg : g ≤ M) (he : e ≤ M) (ha : a ≤ M) (ha' : a' ≤ M) (hk₁ : 𝒞.k₁ ≤ M) (i : Fin 3) :
    AuxNs2563 M 16 (auxDef_5003 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) := by
  have hga : g * a ≤ auxDef_9949 M 5 := by
    refine le_trans ?_ (aux_le_lem_5925 M (by norm_num : 1 ≤ 5))
    rw [aux_eq_lem_7576, aux_eq_lem_9929]; exact aux_le_lem_699 hg ha
  have h2 : auxDef_9949 M 1 ≤ auxDef_9949 M 7 := aux_le_lem_5925 M (by norm_num)
  have h_step_30175 : a * g ≤ auxDef_9949 M 1 := by
    rw [aux_eq_lem_7576, aux_eq_lem_9929]; exact aux_le_lem_699 ha hg
  have hw := aux_le_lem_6843 𝒞 g e a
  have hneg : (-(auxDef_7992 (𝒞 := 𝒞) g e a)).toNat ≤ auxDef_9949 M 7 := by
    refine hw.2.trans (le_trans ?_ (aux_le_lem_5925 M (by norm_num : 2 ≤ 7)))
    rw [aux_eq_lem_7576]; exact aux_le_lem_699 h_step_30175 (hk₁.trans (aux_le_lem_5383 M 1))
  have hpos : (auxDef_7992 (𝒞 := 𝒞) g e a).toNat ≤ auxDef_9949 M 7 := by
    refine hw.1.trans (le_trans ?_ (aux_le_lem_5925 M (by norm_num : 2 ≤ 7)))
    have : a * e ≤ auxDef_9949 M 1 := by
      rw [aux_eq_lem_7576, aux_eq_lem_9929]; exact aux_le_lem_699 ha he
    rw [aux_eq_lem_7576]; exact aux_le_lem_10123 this ((by omega : 1 ≤ M).trans (aux_le_lem_5383 M 1))
  have hnum : AuxNs2563 M 11 (auxDef_3161 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a') :=
    ((((AuxNs2563.X hM _).pow (by rw [aux_eq_lem_9929]; exact ha')).mono (by norm_num)).mul
      (aux_lem_24642 hM hd₀ hd' hga true)).mul
      (((aux_lem_8437 hM hd₀ hd').pow hneg).mono (by norm_num))
  have hden : AuxNs2563 M 11 (auxDef_788 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a') :=
    ((((AuxNs2563.X hM _).pow (by rw [aux_eq_lem_9929]; exact ha')).mono (by norm_num)).mul
      (aux_lem_24642 hM hd₀ hd' hga false)).mul
      (((aux_lem_8437 hM hd₀ hd').pow hpos).mono (by norm_num))
  fin_cases i
  · exact (((AuxNs2563.X hM _).mono (k' := 14) (by norm_num)).mul (aux_lem_5182 hden hnum)).aux_sym_60
      (((AuxNs2563.X hM _).mono (k' := 14) (by norm_num)).mul (aux_lem_5182 hnum hden))
  · exact (((AuxNs2563.X hM _).mono (k' := 1) (by norm_num)).aux_sym_60
      ((AuxNs2563.X hM _).mul (AuxNs2563.X hM _))).mono (by norm_num)
  · exact ((((AuxNs2563.X hM _).mul (AuxNs2563.X hM _)).add ((AuxNs2563.X hM _).mul (AuxNs2563.X hM _))).aux_sym_60
      (AuxNs2563.aux_sym_62 hM)).mono (by norm_num)

private theorem aux_lem_3208 (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M) (a₀ : 𝒞.θ) (α : 𝒞.A)
    (hΔ : AuxNs2563 M 4 (𝒞.Δ α)) :
    AuxNs2563 M 17 (polyAevalProdDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α) := by
  have hX : AuxNs2563 M 2 (X (den true) * X (den false) * X auxDef_3142 : mvpolyDef_152 𝒞 d₀ d') :=
    ((AuxNs2563.X hM _).mul (AuxNs2563.X hM _)).mul ((AuxNs2563.X hM _).mono (by norm_num))
  have aux_sym_8200 : AuxNs2563 M 13 (∏ c : Bool,
      auxDef_2382 (aux_sym_9797 (polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) d'
        (Polynomial.derivative (polySumDef_4 c))) *
      auxDef_2382 (aux_sym_9797 (polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) d'
        ((Polynomial.derivative (polySumDef_16 c)).comp (polyDef_29 c))) *
      auxDef_2382 (aux_sym_9797 (polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) d' (polyDef_33 c))) := by
    refine AuxNs2563.aux_decl_100 _ _ ?_ fun c _ => ?_
    · rw [Finset.card_univ, Fintype.card_bool]; exact (by omega : 2 ≤ M).trans (aux_le_lem_5383 M 12)
    · exact (((aux_lem_27378 (of_poly_lem_125 hM hd' (by norm_num) c
          (aux_lem_22380 hM hd' c).aux_lem_224)).mono (by norm_num)).mul
        (aux_lem_27378 (of_poly_lem_125 hM hd' (by norm_num) c
          ((aux_lem_20917 hM hd₀ c).aux_lem_224.comp
            ((aux_lem_26006 hM hd' _).mono (k' := 3) (by norm_num)))))).mul
        ((aux_lem_27378 (of_poly_lem_125 hM hd' (by norm_num) c
          ((aux_lem_26006 hM hd' _).mono (k' := 2) (by norm_num)))).mono (by norm_num))
  exact ((((hX.mono (by norm_num)).mul aux_sym_8200).mul
    ((aux_lem_27378 (of_poly_lem_125 hM hd' (by norm_num) true
      (aux_lem_12660 hM hd₀ hd' true (Sum.inl a₀)))).mono (by norm_num))).mul
    ((aux_lem_27378 (of_poly_lem_125 hM hd' (by norm_num) true
      (AuxNs2644.aeval hΔ (aux_lem_12660 hM hd₀ hd' true)))).mono (by norm_num))).mul
    ((aux_lem_27378 (aux_lem_8437 hM hd₀ hd')).mono (by norm_num))

end AuxNs1574

section Final

variable {𝒞 : Cone} {d₀ d' M : ℕ}

private theorem aux_le_lem_3331 (hM : 2 ≤ M) : 16 ≤ auxDef_9949 M 1 := by
  rw [aux_eq_lem_7576, aux_eq_lem_9929]
  calc 16 ≤ (M + 2) ^ 2 := by nlinarith
    _ ≤ auxDef_8440 M := aux_le_lem_1008   (by omega)

private theorem aux_le_lem_8822 (hM : 2 ≤ M) {x : ℕ} (hx : x ≤ 16 * (M * M)) :
    x ≤ auxDef_9949 M 2 := by
  refine hx.trans ?_
  rw [aux_eq_lem_7576]
  exact aux_le_lem_699 (aux_le_lem_3331 hM)
    (by rw [aux_eq_lem_7576, aux_eq_lem_9929]; exact aux_le_lem_699 le_rfl le_rfl)

private theorem card_le_lem_327 (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M)
    (hθ : Fintype.card 𝒞.θ ≤ M) (hη : Fintype.card 𝒞.η ≤ M) (hΦ : Fintype.card 𝒞.Φ ≤ M) :
    Fintype.card (AuxNs1303 𝒞 d₀ d') ≤ auxDef_9949 M 2 := by
  refine aux_le_lem_8822 hM ?_
  simp only [AuxNs1303, auxDef_11577, auxDef_10097, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_unit, Fintype.card_fin]
  nlinarith [Nat.mul_le_mul hθ hd₀, Nat.mul_le_mul hη hd', Nat.mul_le_mul hΦ hd']

private theorem card_le_of_mvpoly_finset_lem (hM : 2 ≤ M) (hd' : d' ≤ M)
    (hθ : Fintype.card 𝒞.θ ≤ M) (hη : Fintype.card 𝒞.η ≤ M)
    {aux_sym_1281 : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)} (aux_sym_8786 : aux_sym_1281.card ≤ M) :
    Fintype.card (mvpolyFinsetDef_22 𝒞 d' aux_sym_1281) ≤ auxDef_9949 M 2 := by
  refine aux_le_lem_8822 hM ?_
  simp only [mvpolyFinsetDef_22, mvpolyFinsetDef_3, auxDef_2512, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_coe]
  nlinarith [Nat.mul_le_mul aux_sym_8786 hd', Nat.mul_le_mul hθ hd', Nat.mul_le_mul hη hd']

def auxDef_10541 (N a a' : ℕ) : ℕ := auxDef_9949 (N + a + a' + 2) 20

private theorem computable_lem_842 :
    Computable (fun x : ℕ × ℕ × ℕ => auxDef_10541 x.1 x.2.1 x.2.2) :=
  ((computable_lem_815 20).comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.nat_add.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)) (Primrec.const 2))).to_comp

theorem aux_lem_23432 : mvpolyFinsetCardDef_2 auxDef_10541 := by
  intro 𝒞 N d₀ d' g e a a' a₀ α aux_sym_1281 aux_sym_8786 h_step_27057 hθ hη hΦ hk₁ hwt hW h_step_42885 h_step_4067 hd₀ hd' hg he
  set M := N + a + a' + 2 with h_step_20107
  have hM : 2 ≤ M := by omega
  have hN : N ≤ M := by omega
  have hτ : Fintype.card (𝒞.θ ⊕ 𝒞.η) ≤ 2 * M := by rw [Fintype.card_sum]; omega
  have h_step_7451 : ∀ G ∈ aux_sym_1281, AuxNs2563 M 4 G := fun G hG =>
    (of_mvpoly_card_lem_21 hM hN hτ (h_step_27057 G hG).1 (h_step_27057 G hG).2).mono (by norm_num)
  have hW' : ∀ f, AuxNs2563 M 4 (𝒞.W f) := fun f =>
    (of_mvpoly_card_lem_21 hM hN hτ (hW f).1 (hW f).2).mono (by norm_num)
  have hΔ : AuxNs2563 M 4 (𝒞.Δ α) := (of_mvpoly_card_lem_21 hM hN hτ h_step_42885 h_step_4067).mono (by norm_num)
  have h_step_6816 : ∀ v, 𝒞.aux_sym_257 v ≤ M := by
    intro v; rcases v with _ | y
    · change 1 ≤ M; omega
    · exact (hwt y).trans hN
  have hU := (aux_lem_3208 (d₀ := d₀) (d' := d') hM (hd₀.trans hN) (hd'.trans hN) a₀ α hΔ).mono
    (k' := 20) (by norm_num)
  refine ⟨⟨(card_le_lem_327 hM (hd₀.trans hN) (hd'.trans hN) (hθ.trans hN) (hη.trans hN)
    (hΦ.trans hN)).trans (aux_le_lem_5925 M (by norm_num)),
    (card_le_of_mvpoly_finset_lem hM (hd'.trans hN) (hθ.trans hN) (hη.trans hN)
      (aux_sym_8786.trans hN)).trans (aux_le_lem_5925 M (by norm_num)), fun j => ?_⟩,
    hU.aux_sym_5639.1, hU.aux_sym_5639.2⟩
  rcases j with ⟨c, i⟩ | i | i
  · exact ((aux_lem_27378 (of_mvpoly_finset_lem_17 hM (hd₀.trans hN) (hd'.trans hN) (hg.trans hN)
      (hΦ.trans hN) h_step_7451 hW' c i)).mono (by norm_num)).aux_sym_5639
  · exact ((aux_lem_27378 (aux_lem_23469 hM (hd₀.trans hN) (hd'.trans hN) h_step_6816 i)).mono
      (by norm_num)).aux_sym_5639
  · exact ((aux_lem_17888 hM (hd₀.trans hN) (hd'.trans hN) (hg.trans hN) (he.trans hN)
      (by omega) (by omega) (hk₁.trans hN) i).mono (by norm_num)).aux_sym_5639

end Final

theorem aux_lem_11413 : computableDef_6 :=
  ⟨auxDef_10541, computable_lem_842, aux_lem_23432⟩

end aux_sym_5167.aux_sym_6953
