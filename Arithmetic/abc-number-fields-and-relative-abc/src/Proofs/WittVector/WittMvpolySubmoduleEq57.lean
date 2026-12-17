import Proofs.WittVector.WittMvpolyFinrank2
import Foundations.MvPolynomial.MvpolyPolyEnnrealLe2
import Foundations.WittVector.WittMvpolyPoly4

section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs27
open scoped ENNReal

theorem finsupp_eq_lem_47 (p : ℕ) {s m : ℕ} (a : Fin s × Fin (m + 1) → ℕ) :
    Finsupp.weight (aux_sym_10461 p) (Finsupp.equivFunOnFinite.symm a) = p * aux_sym_6310.aux_sym_87.wt (aux_sym_6310.aux_sym_6277 p) a := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ (fun v c => c • aux_sym_10461 p v) (fun _ => zero_smul ℕ _),
      aux_sym_6310.aux_sym_87.wt,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul, aux_sym_10461, aux_sym_6310.aux_sym_6277, pow_succ]
  ring

theorem finsupp_lem_31 (p : ℕ) {s m : ℕ} (i : Fin s)
    (a : Fin s × Fin (m + 1) → ℕ) :
    Finsupp.weight (aux_sym_1715 p i) (Finsupp.equivFunOnFinite.symm a) =
        p * aux_sym_6310.aux_sym_87.wt (aux_sym_6310.aux_sym_6729 p i) a := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ (fun v c => c • aux_sym_1715 p i v)
      (fun _ => zero_smul ℕ _), aux_sym_6310.aux_sym_87.wt,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul, aux_sym_1715, aux_sym_6310.aux_sym_6729]
  split_ifs <;> ring

theorem finsupp_of_ennreal_nnreal_lem (p : ℕ) [Fact p.Prime] {s m : ℕ} (x : ℝ≥0∞)
    (A : (Fin s × Fin (m + 1) →₀ ℕ) → Prop) :
    ennrealFinsuppSumDef p (m := m + 1) x A =
      aux_sym_6310.aux_sym_127 (n := s) (m := m) (x ^ p) (aux_sym_6310.aux_sym_6277 p)
          (fun a => A (Finsupp.equivFunOnFinite.symm a)) := by
  unfold ennrealFinsuppSumDef aux_sym_6310.aux_sym_127
  rw [← (Finsupp.equivFunOnFinite (α := Fin s × Fin (m + 1)) (M := ℕ)).symm.tsum_eq]
  congr 1
  funext a
  by_cases h : A (Finsupp.equivFunOnFinite.symm a)
  · simp only [h, ↓reduceIte, finsupp_eq_lem_47, pow_mul]
  · simp only [h, ↓reduceIte]

theorem finsupp_le_of_ennreal_nnreal_lem_3 (p : ℕ) [Fact p.Prime] {s m h u K : ℕ} (hh : m + 1 ≤ 4 ^ h)
    {z : ℝ≥0∞} (hz : z ^ (2 * p ^ (m + 1)) = 2⁻¹) (i : Fin s) (hK : 2 * u * p ^ (m + 1) ≤ K) :
    2 ^ u * ennrealFinsuppSumDef p (m := m + 1) (z ^ 2) (fun b => K < Finsupp.weight (aux_sym_1715 p i) b) ≤
      2 * 2 ^ h * ennrealFinsuppSumDef p (s := s) (m := m + 1) (z ^ 2) (fun _ => True) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hz' : (z ^ p) ^ (2 * p ^ m) = 2⁻¹ := by
    rw [← pow_mul, ← hz]; congr 1; ring
  rw [finsupp_of_ennreal_nnreal_lem, finsupp_of_ennreal_nnreal_lem, ← pow_mul, mul_comm 2 p, pow_mul]
  calc 2 ^ u * aux_sym_6310.aux_sym_127 ((z ^ p) ^ 2) (aux_sym_6310.aux_sym_6277 p)
        (fun a => K < Finsupp.weight (aux_sym_1715 p i) (Finsupp.equivFunOnFinite.symm a))
      ≤ 2 ^ u * aux_sym_6310.aux_sym_127 ((z ^ p) ^ 2) (aux_sym_6310.aux_sym_6277 p)
          (fun a => 2 * u * p ^ m < a.wt (aux_sym_6310.aux_sym_6729 p i)) := by
        gcongr
        refine aux_sym_6310.AuxNs20.aux_sym_6856 _ _ fun a ha => ?_
        rw [finsupp_lem_31] at ha
        refine Nat.lt_of_mul_lt_mul_left (a := p) ?_
        calc p * (2 * u * p ^ m) = 2 * u * p ^ (m + 1) := by ring
          _ ≤ K := hK
          _ < _ := ha
    _ ≤ _ := aux_sym_6310.aux_lem_12908 hp hz' hh i

theorem finsupp_le_of_prime_ennreal_lem (p : ℕ) [Fact p.Prime] {s m l y : ℕ} (hm : m ≠ 0)
    (hh : m ≤ 4 ^ ((l + 1) / 2)) {x : ℝ≥0∞} (hx : x ^ p ^ m = 2⁻¹) (i : Fin s) :
    2 ^ (y / 2) * ennrealFinsuppSumDef p (m := m) x (fun b => (l + y) * p ^ m < Finsupp.weight (aux_sym_1715 p i) b) ≤
      4 * ennrealFinsuppSumDef p (s := s) (m := m) x (fun _ => True) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  set z : ℝ≥0∞ := x ^ ((2 : ℝ)⁻¹) with h_step_4499
  have hz2 : z ^ 2 = x := by
    rw [h_step_4499, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have hz : z ^ (2 * p ^ (m + 1)) = 2⁻¹ := by rw [pow_mul, hz2, hx]
  have key := finsupp_le_of_ennreal_nnreal_lem_3 p (s := s) (u := (l + y) / 2) (K := (l + y) * p ^ (m + 1))
    hh hz i (Nat.mul_le_mul_right _ (by omega))
  rw [hz2] at key
  set A := ennrealFinsuppSumDef p (m := m + 1) x (fun b => (l + y) * p ^ (m + 1) < Finsupp.weight (aux_sym_1715 p i) b)
  set Z := ennrealFinsuppSumDef p (s := s) (m := m + 1) x (fun _ => True)
  have h2 : ((2 : ℝ≥0∞) ^ ((l + 1) / 2)) * 2 ^ (y / 2) ≤ 2 * 2 ^ ((l + y) / 2) := by
    rw [← pow_add, ← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have aux_sym_8036 : (2 : ℝ≥0∞) ^ ((l + 1) / 2) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hnt : (2 : ℝ≥0∞) ^ ((l + 1) / 2) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  refine (ENNReal.mul_le_mul_iff_right aux_sym_8036 hnt).1 ?_
  calc 2 ^ ((l + 1) / 2) * (2 ^ (y / 2) * A) = (2 ^ ((l + 1) / 2) * 2 ^ (y / 2)) * A := by ring
    _ ≤ (2 * 2 ^ ((l + y) / 2)) * A := by gcongr
    _ = 2 * (2 ^ ((l + y) / 2) * A) := by ring
    _ ≤ 2 * (2 * 2 ^ ((l + 1) / 2) * Z) := by gcongr
    _ = 2 ^ ((l + 1) / 2) * (4 * Z) := by ring

end aux_sym_5167.aux_sym_10678.AuxNs27

theorem aux_sym_5167.aux_sym_10678.AuxNs27.prime_lem_11 : ∀ (p : ℕ) [Fact p.Prime], aux_sym_5167.aux_sym_10678.AuxNs27.ennrealFinsuppDef p := by
  intro p _ s l x _ _ _ hx i y
  refine aux_sym_5167.aux_sym_10678.AuxNs27.finsupp_le_of_prime_ennreal_lem p (pow_ne_zero _ two_ne_zero) ?_ hx i
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

end

end

section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs27.AuxNs542
open MvPolynomial aux_sym_6310

section Weight

variable {σ R : Type} [CommRing R] (w : σ → ℕ)

def aux_sym_4555 (x : ℤ) : AddSubgroup (MvPolynomial σ R) where
  carrier := {P | ∀ b ∈ P.support, (Finsupp.weight w b : ℤ) ≤ x}
  add_mem' := by
    classical
    intro P Q hP hQ b hb
    rcases Finset.mem_union.mp (support_add hb) with h | h
    exacts [hP b h, hQ b h]
  zero_mem' := by
    intro b hb
    simp at hb
  neg_mem' := by
    intro P hP b hb
    exact hP b (by rwa [support_neg] at hb)

theorem finsupp_iff_of_mvpoly_lem_2 {x : ℤ} {P : MvPolynomial σ R} :
    P ∈ aux_sym_4555 w x ↔ ∀ b ∈ P.support, (Finsupp.weight w b : ℤ) ≤ x := Iff.rfl

theorem aux_mem_lem_2065 (a : R) : C a ∈ aux_sym_4555 (σ := σ) w 0 := (finsupp_iff_of_mvpoly_lem_2 w).2 fun b hb => by
  rw [C_apply] at hb
  rw [Finset.mem_singleton.mp (support_monomial_subset hb)]
  simp

theorem mvpoly_mem_lem_32 (v : σ) : (X v : MvPolynomial σ R) ∈ aux_sym_4555 w (w v) :=
  (finsupp_iff_of_mvpoly_lem_2 w).2 fun b hb => by
    change b ∈ (monomial (Finsupp.single v 1) (1 : R)).support at hb
    rw [Finset.mem_singleton.mp (support_monomial_subset hb)]
    simp [Finsupp.weight_apply, Finsupp.sum_single_index]

def auxDef_12672 : aux_sym_6440 (MvPolynomial σ R) where
  F := aux_sym_4555 w
  one := C_1 (R := R) ▸ aux_mem_lem_2065 w 1
  mul := by
    classical
    intro x y P Q hP hQ b hb
    obtain ⟨c, hc, d, hd, rfl⟩ := Finset.mem_add.mp (support_mul P Q hb)
    rw [map_add, Nat.cast_add]
    exact add_le_add (hP c hc) (hQ d hd)

theorem aux_mono_lem_131 : Monotone (auxDef_12672 (R := R) w).F := fun _ _ hxy _ hP =>
  (finsupp_iff_of_mvpoly_lem_2 w).2 fun b hb => ((finsupp_iff_of_mvpoly_lem_2 w).1 hP b hb).trans hxy

theorem iff_of_mvpoly_lem_4 {N : ℕ} {P : MvPolynomial σ R} :
    P ∈ aux_sym_4555 w (N : ℤ) ↔ AuxNs5760 w N P := by
  simp only [finsupp_iff_of_mvpoly_lem_2, AuxNs5760, Nat.cast_le]

theorem aux_mem_lem_2247 {S : Type} [CommRing S] (Φ : aux_sym_6440 S) {a : S} {x : ℤ} (h : a ∈ Φ.F x) (k : ℕ) :
    a ^ k ∈ Φ.F (k * x) := by
  induction k with
  | zero => simpa using Φ.one
  | succ k ih =>
    rw [pow_succ]
    convert Φ.mul ih h using 2
    push_cast
    ring

theorem finsupp_prod_mem_of_mvpoly_lem_3 {τ : Type} (w' : τ → ℕ) (φ : σ → MvPolynomial τ R)
    (hφ : ∀ v, φ v ∈ aux_sym_4555 w' (w v)) (b : σ →₀ ℕ) :
    (b.prod fun v k => φ v ^ k) ∈ aux_sym_4555 w' (Finsupp.weight w b) := by
  classical
  have key : ∀ t : Finset σ, (∏ v ∈ t, φ v ^ b v) ∈ aux_sym_4555 w' ((∑ v ∈ t, b v * w v : ℕ) : ℤ) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty, Nat.cast_zero]
      exact (auxDef_12672 w').one
    | insert v t aux_sym_6589 ih =>
      rw [Finset.prod_insert aux_sym_6589, Finset.sum_insert aux_sym_6589, Nat.cast_add]
      have h1 := aux_mem_lem_2247 (auxDef_12672 w') (hφ v) (b v)
      rw [← Nat.cast_mul] at h1
      exact (auxDef_12672 w').mul h1 ih
  have hw : Finsupp.weight w b = ∑ v ∈ b.support, b v * w v := by
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [hw]
  exact key b.support

theorem aeval_mem_of_mvpoly_lem_6 {τ : Type} (w' : τ → ℕ) (φ : σ → MvPolynomial τ R)
    (hφ : ∀ v, φ v ∈ aux_sym_4555 w' (w v)) {x : ℤ} {Q : MvPolynomial σ R} (hQ : Q ∈ aux_sym_4555 w x) :
    aeval φ Q ∈ aux_sym_4555 w' x := by
  classical
  rw [Q.as_sum, map_sum]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  rw [aeval_monomial, algebraMap_eq]
  have h := (auxDef_12672 w').mul (aux_mem_lem_2065 w' (Q.coeff b)) (finsupp_prod_mem_of_mvpoly_lem_3 w w' φ hφ b)
  rw [zero_add] at h
  exact aux_mono_lem_131 w' ((finsupp_iff_of_mvpoly_lem_2 w).1 hQ b hb) h

end Weight

variable (p : ℕ) [Fact p.Prime]

theorem witt_eq_of_ring_hom_lem_8 {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) {m : ℕ} (x₀ : A)
    (y : Fin m → A) :
    WittVector.map g (aux_sym_317 p x₀ y) = aux_sym_317 p (g x₀) (fun j => g (y j)) := by
  ext j
  rw [WittVector.map_coeff]
  rcases j with _ | j
  · simp [aux_sym_317]
  · simp only [aux_sym_317, WittVector.coeff_mk]
    split_ifs <;> simp

def wittDef_8 {A : Type} [CommRing A] {s m : ℕ} (y : Fin s × Fin m → A) (n : ℕ) (i₀ i : Fin s) :
    WittVector p A :=
  aux_sym_317 p 1 (fun j => y (i₀, j)) ^ n * (if i = i₀ then 1 else aux_sym_317 p 1 fun j => y (i, j))

theorem witt_eq_of_ring_hom_lem_2 {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) {s m : ℕ}
    (y : Fin s × Fin m → A) (n : ℕ) (i₀ i : Fin s) :
    WittVector.map g (wittDef_8 p y n i₀ i) = wittDef_8 p (fun v => g (y v)) n i₀ i := by
  unfold wittDef_8
  split_ifs <;> simp [witt_eq_of_ring_hom_lem_8]

def coeffDef_32 (R : Type) [CommRing R] {s : ℕ} (m : ℕ) (e : Fin s → ℤ) (i₀ : Fin s)
    (v : Fin s × Fin m) :
    aux_sym_7179 R s m :=
  (wittDef_8 p (X : Fin s × Fin m → aux_sym_7179 R s m) (e v.1 % (p : ℤ) ^ m).toNat i₀ v.1).coeff (v.2 + 1)

theorem aeval_eq_lem_12 (R : Type) [CommRing R] {s : ℕ} (m : ℕ) (e : Fin s → ℤ) (i₀ : Fin s) :
    wittAlgHomCoeffDef_2 p R m e i₀ = aeval (coeffDef_32 p R m e i₀) :=
  rfl

theorem aux_lem_26990 {R : Type} [CommRing R] {s m : ℕ} (i : Fin s) :
    AuxNs5581 (auxDef_12672 (R := R) (aux_sym_10461 p (s := s) (m := m))) 0 m
            (aux_sym_317 p (A := aux_sym_7179 R s m) 1 fun j => X (i, j)) := by
  intro j _
  rcases j with _ | j
  · simpa [aux_sym_317] using (auxDef_12672 (R := R) (aux_sym_10461 p (s := s) (m := m))).one
  · simp only [aux_sym_317, WittVector.coeff_mk]
    split_ifs with h
    · refine aux_mono_lem_131 _ (le_of_eq ?_)
          (mvpoly_mem_lem_32 (R := R) (aux_sym_10461 p (s := s) (m := m)) (i, ⟨j, h⟩))
      simp only [aux_sym_10461]
      push_cast
      ring
    · exact zero_mem _

theorem coeff_mem_lem_65 {R : Type} [CommRing R] {s m : ℕ} [CharP (aux_sym_7179 R s m) p] (n : ℕ)
    (i₀ : Fin s)
    (v : Fin s × Fin m) :
    (wittDef_8 p (X : Fin s × Fin m → aux_sym_7179 R s m) n i₀ v.1).coeff (v.2 + 1) ∈
      aux_sym_4555 (aux_sym_10461 p) (aux_sym_10461 p v : ℤ) := by
  have hm := aux_mono_lem_131 (R := R) (aux_sym_10461 p (s := s) (m := m))
  have h1 : AuxNs5581 (auxDef_12672 (R := R) (aux_sym_10461 p (s := s) (m := m))) 0 m
      (if v.1 = i₀ then 1 else aux_sym_317 p (A := aux_sym_7179 R s m) 1 fun j => X (v.1, j)) := by
    split_ifs
    · exact aux_sym_3264.toR hm aux_sym_3264.aux_sym_62
    · exact aux_lem_26990 p v.1
  have h : AuxNs5581 (auxDef_12672 (R := R) (aux_sym_10461 p (s := s) (m := m))) 0 m
      (wittDef_8 p (X : Fin s × Fin m → aux_sym_7179 R s m) n i₀ v.1) := by
    unfold wittDef_8
    simpa only [add_zero] using AuxNs5581.mul hm (AuxNs5581.pow hm (aux_lem_26990 p i₀) n) h1
  have aux_sym_6589 := v.2.isLt
  refine hm (le_of_eq ?_) (h ((v.2 : ℕ) + 1) (by omega))
  simp only [aux_sym_10461]
  push_cast
  ring

variable (K : Type) [Field K] [CharP K p]

theorem aux_lem_27723 {s m : ℕ} {R : Type} [CommRing R] [Algebra K R] (e : Fin s → ℤ) (i₀ : Fin s)
    (Q : aux_sym_7179 R s m) (N : ℕ) (hQ : AuxNs5760 (aux_sym_10461 p) N Q) : AuxNs5760 (aux_sym_10461 p) N (wittAlgHomCoeffDef_2 p R m e i₀ Q) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro b hb
    exact absurd (Subsingleton.elim _ _) (mem_support_iff.mp hb)
  · haveI : CharP (aux_sym_7179 R s m) p :=
      charP_of_injective_algebraMap (algebraMap K (aux_sym_7179 R s m)).injective p
    rw [← iff_of_mvpoly_lem_4] at hQ ⊢
    rw [aeval_eq_lem_12]
    exact aeval_mem_of_mvpoly_lem_6 _ _ _ (fun v => coeff_mem_lem_65 p _ i₀ v) hQ

theorem coeff_mem_of_submodule_lem {s m : ℕ} {R : Type} [CommRing R] [Algebra K R] (e : Fin s → ℤ)
    (i₀ : Fin s)
    (Q : aux_sym_7179 R s m) (V : Submodule K R) (hQ : ∀ b, Q.coeff b ∈ V) (b : Fin s × Fin m →₀ ℕ) :
    (wittAlgHomCoeffDef_2 p R m e i₀ Q).coeff b ∈ V := by
  classical
  have hφ : ∀ v : Fin s × Fin m,
      coeffDef_32 p R m e i₀ v ∈ (MvPolynomial.map (σ := Fin s × Fin m) (algebraMap K R)).range :=
          fun v =>
    RingHom.mem_range.2 ⟨coeffDef_32 p K m e i₀ v, by
      unfold coeffDef_32
      rw [← WittVector.map_coeff, witt_eq_of_ring_hom_lem_2]
      simp [map_X]⟩
  rw [aeval_eq_lem_12, Q.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun c _ => ?_
  rw [aeval_monomial, algebraMap_eq, coeff_C_mul]
  have aux_sym_8200 : (c.prod fun v k => coeffDef_32 p R m e i₀ v ^ k) ∈
      (MvPolynomial.map (σ := Fin s × Fin m) (algebraMap K R)).range :=
    (prod_mem fun v _ => pow_mem (hφ v) _ : (∏ v ∈ c.support, coeffDef_32 p R m e i₀ v ^ c v) ∈ _)
  obtain ⟨P, hP⟩ := RingHom.mem_range.1 aux_sym_8200
  rw [← hP, coeff_map, mul_comm, ← Algebra.smul_def]
  exact V.smul_mem _ (hQ c)

theorem coeff_eval_of_ring_hom_lem {s m : ℕ} {R : Type} [CommRing R] (e : Fin s → ℤ) (i₀ : Fin s) (Q : aux_sym_7179 R s m)
    {A : Type} [CommRing A] (f : R →+* A) (v' : Fin s × Fin m → A) :
    eval₂ f v' (wittAlgHomCoeffDef_2 p R m e i₀ Q) =
      eval₂ f (fun v => (wittDef_8 p v' (e v.1 % (p : ℤ) ^ m).toNat i₀ v.1).coeff (v.2 + 1)) Q := by
  have hk : (eval₂Hom f v').comp (algebraMap R (aux_sym_7179 R s m)) = f := RingHom.ext fun r => by simp
  show eval₂Hom f v' (wittAlgHomCoeffDef_2 p R m e i₀ Q) = _
  rw [aeval_eq_lem_12, aeval_def, eval₂_comp_left, hk]
  congr 1
  funext v
  simp only [Function.comp_apply, coeffDef_32]
  rw [← WittVector.map_coeff, witt_eq_of_ring_hom_lem_2]
  simp

end aux_sym_5167.aux_sym_10678.AuxNs27.AuxNs542

open aux_sym_5167.aux_sym_10678.AuxNs27.AuxNs542 in
theorem aux_sym_5167.aux_sym_10678.AuxNs27.aux_decl_568 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    aux_sym_5167.aux_sym_10678.AuxNs27.wittSubmoduleRingHomDef p K := by
  intro p _ K _ _ s m R _ _ e i₀ Q
  exact ⟨fun N hN => aux_lem_27723 p K e i₀ Q N hN, fun V hV b => coeff_mem_of_submodule_lem p K e i₀ Q V hV b,
    fun A _ f v' => coeff_eval_of_ring_hom_lem p e i₀ Q f v'⟩

end

end
