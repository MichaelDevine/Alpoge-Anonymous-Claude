import Proofs.WittVector.WittMvpolyMatrix70
import Proofs.WittVector.WittMvpolyPoly12
import Foundations.WittVector.WittMvpolyPoly6
import Foundations.WittVector.WittMvpolyPoly5
import Foundations.WittVector.WittMvpolyPoly2
import Proofs.WittVector.WittMvpolyRingHom7
import Proofs.Finset.EnnrealNnrealFinset4
section

namespace aux_sym_4781.AuxNs4098
open MvPolynomial aux_sym_6310 aux_sym_6310.WittMvpolyNs27 in
private theorem exists_of_witt_matrix_lem {n q c m l : ℕ} (h : EnnrealNnrealNs.ennrealNnrealSumDef_3 n (q + 1) c m
    l) (p
    : ℕ) [Fact p.Prime]
    (T : ℕ) (hT : (m + 1) * (m + 2) * p ^ m ≤ T) (k : Type) [Field k] [CharP k p]
    (B' : Fin q → Matrix (Fin n) (Fin n) (WittVector p k)) :
    ∃ P, AuxNs27 B' m (l * T) ((l + c) * T) T P ∧
      ∀ b i, AuxNs3256 (aux_sym_6729 p i) (l * T) (aux_sym_6310.ev k (aux_sym_47 (B' b) (aux_sym_6310.aux_sym_3790 p k)) P) := by
  classical
  obtain ⟨x, hx0, hx1, hx⟩ := h p (Fact.out : p.Prime).pos T hT
  obtain ⟨u, hu0, hu⟩ := aux_ne_zero_lem_853 (A := aux_sym_6310.aux_sym_87 n m) (C := Option (Fin q) × auxDef_12854 p n m l c T)
    (k := k) (fun a => a.wt (aux_sym_6277 p)) (fun cc => aux_sym_5807 p n m l c T cc.2) hx0 hx1
    (by rw [ennreal_nnreal_le_lem_43]; simpa [aux_sym_127] using hx)
    (fun cc a' => aux_decl_68 p n m l c T (cc.1.elim 1 B') cc.2 a')
    (fun cc a' h => le_of_witt_matrix_lem _ cc.2 a' h)
  have hnone : ∀ cc, (u.sum fun a t => t * aux_decl_68 p n m l c T (1 : Matrix (Fin n) (Fin n)
      (WittVector p k)) cc a) = 0 := fun cc => hu (none, cc)
  have hsome : ∀ b cc, (u.sum fun a t => t * aux_decl_68 p n m l c T (B' b) cc a) = 0 :=
    fun b cc => hu (some b, cc)
  refine ⟨aux_decl_80 u, ⟨aux_ne_zero_lem_347 hu0, aux_le_lem_1059 u, ?_, fun b i => aux_lem_30840 (hsome b) i,
    fun b e i0 i => mvpoly_of_witt_matrix_lem_2 (B' b) e i0 i (aux_lem_16412 (hsome b) i),
    fun b e i0 => aux_lem_6988 (hsome b) e i0⟩, fun b i => aux_lem_16412 (hsome b) i⟩
  intro d hd
  obtain ⟨a, rfl⟩ := eq_of_mvpoly_lem_88 (aux_le_lem_1059 u) hd
  have aux_sym_10764 : ∀ i, a.wt (aux_sym_6729 p i) ≤ (l + c) * T := fun i => by
    have := aux_lem_30840 hnone i (aux_sym_240 a) (by rwa [aux_sym_324, aux_eq_lem_5603])
    rwa [finsupp_eq_lem_157] at this
  rw [finsupp_eq_lem_157, sum_eq_lem_634]
  calc ∑ i, a.wt (aux_sym_6729 p i) ≤ ∑ _i : Fin n, (l + c) * T := Finset.sum_le_sum fun i _ => aux_sym_10764 i
    _ = n * ((l + c) * T) := by simp

end aux_sym_4781.AuxNs4098

noncomputable section
namespace aux_sym_4781.AuxNs4098
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

section Grading
variable {σ τ K : Type} [CommRing K] {M : Type} [AddCommMonoid M]

private theorem aeval_of_mvpoly_lem_73 {w : σ → M} {w' : τ → M} {g : σ → MvPolynomial τ K}
    (hg : ∀ v, (g v).IsWeightedHomogeneous w' (w v)) {R : MvPolynomial σ K} {n : M}
    (hR : R.IsWeightedHomogeneous w n) : (aeval g R).IsWeightedHomogeneous w' n := by
  classical
  rw [R.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun a ha => ?_
  rw [aeval_monomial, algebraMap_eq, ← hR (mem_support_iff.1 ha), Finsupp.weight_apply, Finsupp.sum]
  refine IsWeightedHomogeneous.C_mul ?_ _
  rw [Finsupp.prod]
  exact IsWeightedHomogeneous.prod _ _ _ fun v _ => (hg v).pow _

private theorem aeval_eq_of_mvpoly_lem_36 {w : σ → M} {w' : τ → M} {g : σ → MvPolynomial
    τ K}
    (hg : ∀ v, (g v).IsWeightedHomogeneous w' (w v)) (n : M) (R : MvPolynomial σ K) :
    aeval g (weightedHomogeneousComponent w n R) = weightedHomogeneousComponent w' n (aeval g
        R) := by
  classical
  refine MvPolynomial.induction_on' R (fun a c => ?_) (fun R S hR hS => ?_)
  · have h₁ := isWeightedHomogeneous_monomial w a c (rfl : Finsupp.weight w a = _)
    have h₂ := aeval_of_mvpoly_lem_73 hg h₁
    rw [weightedHomogeneousComponent_of_mem h₁, weightedHomogeneousComponent_of_mem h₂]
    split_ifs <;> simp
  · simp only [map_add, hR, hS]

private theorem subset_of_mvpoly_lem_2 (w : σ → M) (n : M) (R : MvPolynomial
    σ K) :
    (weightedHomogeneousComponent w n R).support ⊆ R.support := by
  classical
  rw [support_weightedHomogeneousComponent]
  exact Finset.filter_subset _ _

variable (K) in
private def mvpolyDef_134 (w : σ → ℤ) : aux_sym_6310.aux_sym_6440 (MvPolynomial σ K) where
  F z := (weightedHomogeneousSubmodule K w z).toAddSubgroup
  one := isWeightedHomogeneous_one K w
  mul ha hb := IsWeightedHomogeneous.mul ha hb

private theorem iff_of_mvpoly_lem_23 {w : σ → ℤ} {z : ℤ} {R : MvPolynomial σ K} :
    R ∈ (mvpolyDef_134 K w).F z ↔ R.IsWeightedHomogeneous w z := Iff.rfl
end Grading

section Frames
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private def auxDef_11608 (p : ℕ) {ι : Type} {dep : ι → ℕ} : aux_sym_384 dep → ℤ := fun v => (p : ℤ) ^ v.1.2

private def auxDef_8596 (p : ℕ) {N : ℕ} {dep : Fin (N + 1) → ℕ} : aux_sym_384 dep → ℤ :=
  fun v => if v.1.1 = 0 then 0 else (p : ℤ) ^ v.1.2

private theorem eq_of_witt_matrix_lem_4 (m N : ℕ) (aux_sym_2554 : Matrix (Fin N) (Fin N) (WittVector p K)) :
    wittMatrixRingHomDef_4 p K m N aux_sym_2554 = aux_sym_6310.aux_sym_47 aux_sym_2554 (aux_sym_3790 p (fun _ : Fin N => m + 1) K) := by
  funext i
  simp only [wittMatrixRingHomDef_4, aux_sym_6310.aux_sym_47, Matrix.mulVec, dotProduct, Matrix.map_apply, aux_sym_6310.aux_sym_2745, algebraMap_eq]

omit [Fact (Nat.Prime p)] in
private theorem aux_lem_9889 (m N : ℕ) (l : Fin N) :
    aux_sym_6310.aux_sym_3264 (mvpolyDef_134 K (auxDef_11608 p (dep := fun _ : Fin N => m + 1))) 1 m (aux_sym_3790 p (fun _ : Fin N => m
        + 1) K l) := by
  intro j hj
  simp only [aux_sym_3790, WittVector.coeff_mk, dif_pos (Nat.lt_succ_of_le hj), iff_of_mvpoly_lem_23, one_mul]
  exact isWeightedHomogeneous_X K _ _

private theorem coeff_of_witt_matrix_lem (m N : ℕ) (aux_sym_2554 : Matrix (Fin N) (Fin N) (WittVector p
    K))
    (v : aux_sym_384 fun _ : Fin N => m + 1) :
    ((wittMatrixRingHomDef_4 p K m N aux_sym_2554 v.1.1).coeff v.1.2).IsWeightedHomogeneous (auxDef_11608 p) (auxDef_11608 p v) := by
  have h := aux_sym_6310.aux_sym_3264.aux_sym_47 (Φ := mvpolyDef_134 K (auxDef_11608 p)) (k := K) (fun c => isWeightedHomogeneous_C _
      c) aux_sym_2554
    (fun l => aux_lem_9889 m N l) v.1.1 v.1.2 (Nat.le_of_lt_succ v.2)
  rw [iff_of_mvpoly_lem_23, one_mul] at h
  rw [eq_of_witt_matrix_lem_4]
  exact h

omit [Fact (Nat.Prime p)] in
private theorem aux_lem_19587 (m N : ℕ) :
    aux_sym_6310.aux_sym_3264 (mvpolyDef_134 K (auxDef_8596 p (dep := fun _ : Fin (N + 1) => m + 1))) 0 m
      (aux_sym_3790 p (fun _ : Fin (N + 1) => m + 1) K 0) := by
  intro j hj
  simp only [aux_sym_3790, WittVector.coeff_mk, dif_pos (Nat.lt_succ_of_le hj), iff_of_mvpoly_lem_23, zero_mul]
  have h := isWeightedHomogeneous_X K (auxDef_8596 p (dep := fun _ : Fin (N + 1) => m + 1))
    ⟨(0, j), Nat.lt_succ_of_le hj⟩
  simpa [auxDef_8596] using h

omit [Fact (Nat.Prime p)] in
private theorem aux_lem_26430 (m N : ℕ) (i : Fin N) :
    aux_sym_6310.aux_sym_3264 (mvpolyDef_134 K (auxDef_8596 p (dep := fun _ : Fin (N + 1) => m + 1))) 1 m
      (aux_sym_3790 p (fun _ : Fin (N + 1) => m + 1) K i.succ) := by
  intro j hj
  simp only [aux_sym_3790, WittVector.coeff_mk, dif_pos (Nat.lt_succ_of_le hj), iff_of_mvpoly_lem_23, one_mul]
  have h := isWeightedHomogeneous_X K (auxDef_8596 p (dep := fun _ : Fin (N + 1) => m + 1))
    ⟨(i.succ, j), Nat.lt_succ_of_le hj⟩
  simpa [auxDef_8596, Fin.succ_ne_zero] using h

private theorem coeff_lem_40 (m N : ℕ) (e : Fin N → ℕ) (v : aux_sym_384 fun _ : Fin N =>
    m + 1) :
    ((auxDef_7157 p K m N e v.1.1).coeff v.1.2).IsWeightedHomogeneous (auxDef_8596 p) (auxDef_11608 p v) := by
  have h := ((aux_lem_19587 (K := K) (p := p) m N).pow (e v.1.1)).mul (aux_lem_26430 m N v.1.1)
    v.1.2 (Nat.le_of_lt_succ v.2)
  rw [iff_of_mvpoly_lem_23, mul_zero, zero_add, one_mul] at h
  exact h

private theorem of_witt_matrix_lem_7 (m N : ℕ) (aux_sym_2554 : Matrix (Fin N) (Fin N) (WittVector p K)) (n :
    ℤ)
    (R : AuxStruct4 K fun _ : Fin N => m + 1) :
    ev K _ (wittMatrixRingHomDef_4 p K m N aux_sym_2554) (weightedHomogeneousComponent (auxDef_11608 p) n R) =
      weightedHomogeneousComponent (auxDef_11608 p) n (ev K _ (wittMatrixRingHomDef_4 p K m N aux_sym_2554) R) :=
  aeval_eq_of_mvpoly_lem_36 (coeff_of_witt_matrix_lem m N aux_sym_2554) n R

private theorem aux_lem_17134 (m N : ℕ) (e : Fin N → ℕ) (n : ℤ) (R : AuxStruct4 K fun _ : Fin N => m
    + 1) :
    ev K _ (auxDef_7157 p K m N e) (weightedHomogeneousComponent (auxDef_11608 p) n R) =
      weightedHomogeneousComponent (auxDef_8596 p) n (ev K _ (auxDef_7157 p K m N e) R) :=
  aeval_eq_of_mvpoly_lem_36 (coeff_lem_40 m N e) n R
end Frames

section Points
open scoped Polynomial
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m N : ℕ}

private theorem of_witt_matrix_lem_5 {S : Type} [CommRing S] [Algebra K S] (φ : (AuxStruct4 K fun _ : Fin N => m
    + 1) →ₐ[K] S)
    (z : Fin N → WittVector p S) (hz : ∀ i j (hj : j < m + 1), φ (X ⟨(i, j), hj⟩) = (z i).coeff j)
    (aux_sym_2554 : Matrix (Fin N) (Fin N) (WittVector p K)) (Q : AuxStruct4 K fun _ : Fin N => m + 1) :
    φ (ev K _ (wittMatrixRingHomDef_4 p K m N aux_sym_2554) Q) =
      aux_sym_6310.ev K (aux_sym_6310.aux_sym_47 aux_sym_2554 z) (rename (fun v : aux_sym_384 (fun _ : Fin N => m + 1) => v.1) Q) := by
  rw [aux_eq_lem_16167, AuxNs2445.aux_lem_13604]
  refine DFunLike.congr_fun (aux_eq_lem_8218 fun l => ?_) Q
  rw [eq_of_witt_matrix_lem_4]
  change WittVector.truncate (m + 1) (WittVector.map (φ : (AuxStruct4 K fun _ : Fin N => m + 1) →+* S)
    (aux_sym_6310.aux_sym_47 aux_sym_2554 (aux_sym_3790 p (fun _ : Fin N => m + 1) K) l)) = _
  rw [aux_sym_6310.aux_lem_148 φ aux_sym_2554 (aux_sym_3790 p (fun _ : Fin N => m + 1) K) l]
  refine aux_sym_6310.witt_eq_of_matrix_lem aux_sym_2554 (fun i => AuxNs5079.witt_coeff_iff_lem_4.2 fun j hj => ?_) l
  rw [WittVector.map_coeff]
  simp only [aux_sym_3790, WittVector.coeff_mk, dif_pos hj, AlgHom.coe_toRingHom]
  exact hz i j hj

private theorem poly_sum_of_witt_lem [CharP K p] {k : Type} [Field k] [Algebra K k] {q μ₁ μ₂ T : ℕ}
    {B' : Fin q → Matrix (Fin N) (Fin N) (WittVector p K)} {P : MvPolynomial (aux_sym_6310.V N) K}
    (hP : aux_sym_6310.AuxNs27 B' m μ₁ μ₂ T P) (b : Fin q) {e : Fin N → ℕ} {i0 : Fin N} (he : ¬ p ∣ e i0)
    {u : WittVector p k[X]} {y : Fin N → WittVector p k[X]} (hu : u.coeff 0 = Polynomial.X)
    (hy : ∀ i, ((y i).coeff 0).eval 0 ≠ 0) :
    Polynomial.X ^ (μ₁ * ∑ i, e i - (μ₂ + 2 * T * ∑ i, e i)) ∣
      aux_sym_6310.ev K (aux_sym_6310.aux_sym_47 (B' b) fun i => u ^ e i * y i) P := by
  by_cases hM : μ₂ + 2 * T * ∑ i, e i ≤ μ₁ * ∑ i, e i
  swap
  · rw [Nat.sub_eq_zero_of_le (by omega), pow_zero]; exact one_dvd _
  obtain ⟨Φ, hΦ, aux_sym_8159, hunit, hdvd⟩ := aux_sym_6310.aux_lem_24541 (0 : k)
  simp only [map_zero, sub_zero] at hΦ hdvd
  apply hdvd
  have : CharP (RatFunc k) p := charP_of_injective_algebraMap (algebraMap K (RatFunc k)).injective p
  have hk : ∀ x : K, algebraMap K (RatFunc k) x ∈ Φ.F 0 := fun x => by
    rw [IsScalarTower.algebraMap_apply K k[X] (RatFunc k)]; exact aux_sym_8159 _
  set φ : k[X] →ₐ[K] RatFunc k := IsScalarTower.toAlgHom K k[X] (RatFunc k) with hφ
  set W : WittVector p k[X] →+* WittVector p (RatFunc k) := WittVector.map (φ : k[X] →+* RatFunc
      k) with hW
  have h_step_16388 : ∀ a j, (W a).coeff j = algebraMap k[X] (RatFunc k) (a.coeff j) := fun a j => rfl
  have h_step_39144 : ∀ a, aux_sym_6310.aux_sym_3264 Φ 0 m (W a) := fun a j _ => by rw [h_step_16388, zero_mul]; exact aux_sym_8159 _
  have hE : ∀ i, e i + m + 1 ≤ ∑ i, e i + m + 1 := fun i => by
    have := Finset.single_le_sum (f := e) (fun j _ => Nat.zero_le (e j)) (Finset.mem_univ i)
    omega
  have key := aux_sym_6310.WittMvpolyNs23.aux_sym_110 (Z := W u) (S := fun i => W (y i)) (η := fun _ =>
      0) hΦ hk hP b he hE (h_step_39144 u)
    (by rw [h_step_16388, hu]) (fun i => h_step_39144 _) (fun i => hunit _ (hy i)) (fun _ => aux_sym_6310.aux_sym_3264.aux_sym_256) hM
  have aux_sym_2202 : (fun i => W (aux_sym_6310.aux_sym_47 (B' b) (fun i => u ^ e i * y i) i)) =
      aux_sym_6310.aux_sym_47 (B' b) (fun i => W u ^ e i * W (y i) + (fun _ => (0 : WittVector p (RatFunc k)))
          i) := by
    funext i
    rw [hW, aux_sym_6310.aux_lem_148]
    congr 2
    funext i
    simp
  rw [← aux_sym_2202, ← aux_sym_6310.aux_eq_lem_16167 φ] at key
  exact key

variable (m N) in
private def aux_sym_4107 : aux_sym_384 fun _ : Fin (N + 1) => m + 1 := ⟨(0, 0), Nat.succ_pos m⟩

variable (K m N) in
private def aux_decl_955 : (AuxStruct4 K fun _ : Fin (N + 1) => m + 1) →ₐ[K] (AuxStruct4 K fun _ : Fin (N + 1) => m + 1)[X] :=
  aeval fun v => if v = aux_sym_4107 m N then Polynomial.X else Polynomial.C (X v)

private theorem eval_eq_lem_92 (Q : AuxStruct4 K fun _ : Fin (N + 1) => m + 1) : (aux_decl_955 K m N Q).eval (X (aux_sym_4107 m
    N)) = Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [aux_decl_955]
  | add Q R hQ hR => rw [map_add, Polynomial.eval_add, hQ, hR]
  | mul_X Q v hQ =>
    rw [map_mul, Polynomial.eval_mul, hQ, aux_decl_955, aeval_X]
    split_ifs with h
    · rw [h, Polynomial.eval_X]
    · rw [Polynomial.eval_C]

private theorem le_of_poly_lem_59 {Q : AuxStruct4 K fun _ : Fin (N + 1) => m + 1} {M : ℕ} (h :
    Polynomial.X ^ M ∣ aux_decl_955 K m N Q)
    {a : aux_sym_87 fun _ : Fin (N + 1) => m + 1} (ha : a ∈ Q.support) : M ≤ a (aux_sym_4107 m N) := by
  obtain ⟨R, hR⟩ := h
  have hQ : Q = X (aux_sym_4107 m N) ^ M * R.eval (X (aux_sym_4107 m N)) := by
    rw [← eval_eq_lem_92 Q, hR, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  rw [mem_support_iff, hQ, X_pow_eq_monomial, coeff_monomial_mul'] at ha
  have hle : Finsupp.single (aux_sym_4107 m N) M ≤ a := by
    by_contra hn
    exact ha (ite_eq_right hn)
  exact Finsupp.single_le_iff.1 hle

variable (K m N) in
private abbrev localizationDef_2 : Type := FractionRing (AuxStruct4 K fun _ : Fin (N + 1) => m + 1)

variable (K m N) in
private def polyAlgHomDef_20 : (AuxStruct4 K fun _ : Fin (N + 1) => m + 1) →ₐ[K] (localizationDef_2 K m N)[X] :=
  (Polynomial.mapAlgHom (IsScalarTower.toAlgHom K (AuxStruct4 K fun _ : Fin (N + 1) => m + 1) (localizationDef_2 K m
      N))).comp
    (aux_decl_955 K m N)

private theorem alg_hom_eq_lem_141 (Q : AuxStruct4 K fun _ : Fin (N + 1) => m + 1) :
    polyAlgHomDef_20 K m N Q = (aux_decl_955 K m N Q).map (algebraMap _ (localizationDef_2 K m N)) := rfl

private theorem le_of_poly_lem_87 {Q : AuxStruct4 K fun _ : Fin (N + 1) => m + 1} {M : ℕ}
    (h : Polynomial.X ^ M ∣ polyAlgHomDef_20 K m N Q) {a : aux_sym_87 fun _ : Fin (N + 1) => m + 1} (ha : a ∈
        Q.support) :
    M ≤ a (aux_sym_4107 m N) := by
  refine le_of_poly_lem_59 ?_ ha
  rw [← Polynomial.map_dvd_map (algebraMap _ (localizationDef_2 K m N)) (IsFractionRing.injective _ _)
    (Polynomial.monic_X_pow M), Polynomial.map_pow, Polynomial.map_X]
  exact h

private theorem poly_eq_lem_13 : polyAlgHomDef_20 K m N (X (aux_sym_4107 m N)) = Polynomial.X := by
  rw [alg_hom_eq_lem_141, aux_decl_955, aeval_X, ite_eq_left rfl, Polynomial.map_X]

private theorem eval_ne_zero_lem_10 {v : aux_sym_384 fun _ : Fin (N + 1) => m + 1} (aux_sym_6589 : v ≠ aux_sym_4107 m N) :
    (polyAlgHomDef_20 K m N (X v)).eval 0 ≠ 0 := by
  rw [alg_hom_eq_lem_141, aux_decl_955, aeval_X, ite_eq_right aux_sym_6589, Polynomial.map_C, Polynomial.eval_C]
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero v)

private theorem witt_coeff_eq_of_ring_hom_lem {S : Type} [CommRing S] (φ : (AuxStruct4 K fun _ : Fin (N + 1) => m
    + 1) →+* S)
    (l : Fin (N + 1)) :
    (WittVector.map φ (aux_sym_3790 p (fun _ : Fin (N + 1) => m + 1) K l)).coeff 0 = φ (X ⟨(l, 0),
        Nat.succ_pos m⟩) := by
  rw [WittVector.map_coeff, aux_sym_3790, WittVector.coeff_mk, dif_pos (Nat.succ_pos m)]

private theorem sum_le_of_witt_matrix_lem [CharP K p] {q μ₁ μ₂ T : ℕ} {B' : Fin q → Matrix (Fin N) (Fin N)
    (WittVector p K)}
    {Q : AuxStruct4 K fun _ : Fin N => m + 1}
    (hP : aux_sym_6310.AuxNs27 B' m μ₁ μ₂ T (rename (fun v : aux_sym_384 (fun _ : Fin N => m + 1) => v.1) Q)) (b : Fin q)
    {e : Fin N → ℕ} {i0 : Fin N} (he : ¬ p ∣ e i0) {a : aux_sym_87 fun _ : Fin (N + 1) => m + 1}
    (ha : a ∈ (ev K _ (auxDef_7157 p K m N e) (ev K _ (wittMatrixRingHomDef_4 p K m N (B' b)) Q)).support) :
    μ₁ * ∑ i, e i - (μ₂ + 2 * T * ∑ i, e i) ≤ a (aux_sym_4107 m N) := by
  refine le_of_poly_lem_87 ?_ ha
  have h1 := of_witt_matrix_lem_5 ((polyAlgHomDef_20 K m N).comp (ev K _ (auxDef_7157 p K m N e)))
    (fun i => WittVector.map (polyAlgHomDef_20 K m N : (AuxStruct4 K fun _ : Fin (N + 1) => m + 1) →+* (localizationDef_2 K m
        N)[X]) (auxDef_7157 p K m N e i))
    (fun i j hj => by erw [AlgHom.comp_apply, aux_lem_23598]; rfl) (B' b) Q
  rw [AlgHom.comp_apply] at h1
  have h2 : (fun i => WittVector.map (polyAlgHomDef_20 K m N : (AuxStruct4 K fun _ : Fin (N + 1) => m + 1) →+* (localizationDef_2 K
      m N)[X]) (auxDef_7157 p K m N e i)) =
      fun i => WittVector.map (polyAlgHomDef_20 K m N : (AuxStruct4 K fun _ : Fin (N + 1) => m + 1) →+* (localizationDef_2 K m
          N)[X]) (aux_sym_3790 p _ K 0) ^ e i *
        WittVector.map (polyAlgHomDef_20 K m N : (AuxStruct4 K fun _ : Fin (N + 1) => m + 1) →+* (localizationDef_2 K m N)[X]) (aux_sym_3790
            p _ K i.succ) := by
    funext i
    simp only [auxDef_7157, map_mul, map_pow]
  rw [h1, h2]
  refine poly_sum_of_witt_lem hP b he ?_ fun i => ?_
  · rw [witt_coeff_eq_of_ring_hom_lem]; exact poly_eq_lem_13
  · rw [witt_coeff_eq_of_ring_hom_lem]
    exact eval_ne_zero_lem_10 fun h => Fin.succ_ne_zero i (congrArg (fun w : aux_sym_384 (fun _ : Fin (N + 1) =>
        m + 1) => w.1.1) h)
end Points

section Main
variable {p : ℕ} [Fact p.Prime] {m N : ℕ}

omit [Fact (Nat.Prime p)] in
private theorem finsupp_eq_lem_172 (a : aux_sym_87 fun _ : Fin N => m + 1) :
    Finsupp.weight (auxDef_11608 p) a = (AuxNs2445.wt p a : ℤ) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, auxDef_11608, AuxNs2445.wt, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_sum,
    Nat.cast_mul, Nat.cast_pow]

private theorem finsupp_eq_lem_127 (a : aux_sym_87 fun _ : Fin N => m + 1) :
    aux_sym_377 p 1 a = (Finsupp.weight (auxDef_11608 p) a : ℝ) / (p : ℝ) ^ m := by
  rw [AuxNs2445.aux_eq_lem_14175, finsupp_eq_lem_172, Int.cast_natCast]

omit [Fact (Nat.Prime p)] in
private theorem finsupp_eq_lem_42 (a : aux_sym_87 fun _ : Fin N => m + 1) :
    Finsupp.weight (aux_sym_6310.auxDef_11020 p) (a.mapDomain fun v => v.1) = AuxNs2445.wt p a := by
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  simp only [AuxNs2445.wt, Finsupp.weight_apply, aux_sym_6310.auxDef_11020]

private theorem aux_mem_lem_493 {K : Type} [Field K] {R : AuxStruct4 K fun _ : Fin N => m + 1}
    {a : aux_sym_87 fun _ : Fin N => m + 1} (ha : a ∈ R.support) :
    a.mapDomain (fun v => v.1) ∈ (rename (fun v : aux_sym_384 (fun _ : Fin N => m + 1) => v.1)
        R).support := by
  have hinj : Function.Injective fun v : aux_sym_384 (fun _ : Fin N => m +
      1) => v.1 := Subtype.val_injective
  rw [support_rename_of_injective hinj]
  exact Finset.mem_image_of_mem _ ha
end Main

theorem aux_lem_30317 : wittMatrixPrimeDef_7 := by
  classical
  intro p _ K _ _ N q r₁ b c' l m T aux_sym_2554 _ hr hb hc' hm hT
  have hA := EnnrealNnrealNs.aux_lem_24198 N (q + 1) b c' (l + 3) hb hc'
  rw [← hm] at hA
  obtain ⟨P, hP, hlo⟩ := exists_of_witt_matrix_lem hA p (T * p ^ m) (Nat.mul_le_mul_right _ hT) K aux_sym_2554
  obtain ⟨Q, rfl⟩ := AuxNs2445.aux_lem_1187 hP.supp
  have hQ : Q ≠ 0 := fun h => hP.ne (by rw [h, map_zero])
  obtain ⟨a₀, ha₀⟩ : Q.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]; exact hQ
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  set n₀ : ℤ := Finsupp.weight (auxDef_11608 p) a₀ with hn₀
  refine ⟨weightedHomogeneousComponent (auxDef_11608 p) n₀ Q, aux_sym_377 p 1 a₀, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h' : a₀ ∈ (weightedHomogeneousComponent (auxDef_11608 p) n₀ Q).support := by
      rw [support_weightedHomogeneousComponent, Finset.mem_filter]; exact ⟨ha₀, rfl⟩
    rw [h] at h'
    simp at h'
  · refine aux_iff_lem_956.2 fun a ha => ?_
    rw [support_weightedHomogeneousComponent, Finset.mem_filter] at ha
    rw [finsupp_eq_lem_127, finsupp_eq_lem_127, ha.2]
  · have h := hP.deg _ (aux_mem_lem_493 ha₀)
    rw [finsupp_eq_lem_42] at h
    rw [AuxNs2445.aux_eq_lem_14175, div_le_iff₀ hq]
    calc (AuxNs2445.wt p a₀ : ℝ) ≤ ((N * ((l + 3 + (b + 1 + 2 * c')) * (T * p ^ m)) : ℕ) :
           ℝ) :=
          Nat.cast_le.2 h
      _ = _ := by push_cast; ring
  · intro f i
    rw [of_witt_matrix_lem_7]
    refine aux_iff_lem_1923.2 fun a ha => ?_
    have hmem := aux_mem_lem_493 (subset_of_mvpoly_lem_2 _ _ _ ha)
    rw [of_witt_matrix_lem_5 (rename fun v : aux_sym_384 (fun _ : Fin N => m + 1) => v.1) (aux_sym_6310.aux_sym_3790 p K)
      (fun i j hj => by simp only [aux_sym_6310.aux_sym_3790, WittVector.coeff_mk]; exact rename_X _ _) (aux_sym_2554
          f) Q] at hmem
    have h := hlo f i _ hmem
    rw [AuxNs2445.finsupp_lem_56, le_div_iff₀ hq]
    calc ((l : ℝ) + 3) * T * (p : ℝ) ^ m = (((l + 3) * (T * p ^ m) : ℕ) : ℝ) := by push_cast; ring
      _ ≤ _ := Nat.cast_le.2 h
  · intro f e he aux_sym_3326
    rw [of_witt_matrix_lem_7, aux_lem_17134, submoduleDef_93, mem_restrictSupport_iff]
    intro a ha
    have ha' := subset_of_mvpoly_lem_2 _ _ _ ha
    obtain ⟨i0, aux_sym_8999⟩ := Function.ne_iff.1 he
    have hp : ¬ p ∣ e i0 := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero aux_sym_8999) ((aux_sym_3326 i0).trans_lt hr)
    have h := tsub_le_iff_right.1 (sum_le_of_witt_matrix_lem hP f hp ha')
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    show _ ≤ ((a (aux_sym_4107 m N) : ℕ) : ℝ) / (p : ℝ) ^ m
    rw [le_div_iff₀ hq]
    push_cast
    linarith

end aux_sym_4781.AuxNs4098
