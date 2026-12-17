import Proofs.WittVector.WittNumberFieldMvpoly58
import Proofs.WittVector.WittMvpolyRingHom3
import Proofs.MvPolynomial.MvpolyPolyAlgHomNeZero6
import Proofs.General.AuxLemmas1397

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxStruct12.AuxNs4269
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

def wittMvpolyPrimeDef_19 (p : ℕ) [Fact p.Prime] (n : ℕ) (K : Type) [CommRing K] {ι : Type}
    (dep : ι → ℕ) {d : ℕ}
    (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) : aux_sym_3628 p ι (AuxStruct4 K fun _ : Fin d => n) :=
  aux_sym_3628.aux_decl_111 (fun l => n - dep l) fun l => eval₂ (WittVector.map C)
      (aux_sym_3790 p (fun _ : Fin d => n) K) (Ξ l)

def wittMvpolyPrimeDef_11 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ι : Type) (dep : ι → ℕ) (d n : ℕ)
    (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) (z : Fin d → WittVector p K) (R : AuxStruct4 K dep),
        (∀ l, dep l ≤ n) →
    ev K (fun _ : Fin d => n) z (ev K dep (wittMvpolyPrimeDef_19 p n K dep Ξ) R) =
      ev K dep (aux_sym_3628.aux_decl_111 (fun l => n - dep l) fun l => eval z (Ξ l)) R

def wittMvpolyPrimeDef_54 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ι : Type) [Fintype ι]
      [DecidableEq ι] (dep : ι → ℕ)
    (d n e₀ : ℕ) (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) (N : ℝ) (R : AuxStruct4 K dep),
        (∀ l, dep l ≤ n) →
    (∀ l, (Ξ l).totalDegree ≤ e₀) → R ∈ submoduleDef_45 p dep K 1 N →
    ev K dep (wittMvpolyPrimeDef_19 p n K dep Ξ) R ∈ submoduleDef_45 p (fun _ : Fin d => n) K 1 (e₀ * N)

def wittMvpolyPrimeDef_12 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ι : Type) [Fintype ι]
      [DecidableEq ι] (dep : ι → ℕ)
    (d n : ℕ) (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) (y : Fin d → WittVector p K) (θ : ℝ)
    (R : AuxStruct4 K dep),
    (∀ l, dep l ≤ n) → R ∈ submoduleComapDef dep K (aux_sym_3628.aux_decl_111 (fun l => n - dep l) fun l => eval y (Ξ l)) 1 θ →
    ev K dep (wittMvpolyPrimeDef_19 p n K dep Ξ) R ∈ submoduleComapDef (fun _ : Fin d => n) K y 1 θ

end aux_sym_5167.aux_sym_10058.AuxStruct12.AuxNs4269

end

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxStruct12.AuxNs4269
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

namespace AuxNs240

variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K]

theorem witt_ring_hom_of_mvpoly_lem_9 {d n : ℕ} (z : Fin d → WittVector p K)
    (P : MvPolynomial (Fin d) (WittVector p K)) :
    WittVector.map (ev K (fun _ : Fin d => n) z : AuxStruct4 K (fun _ : Fin d => n) →+* K)
        (eval₂ (WittVector.map C) (aux_sym_3790 p (fun _ : Fin d => n) K) P) =
      eval (fun i => WittVector.map (ev K (fun _ : Fin d => n) z : AuxStruct4 K (fun _ : Fin d => n) →+* K)
        (aux_sym_3790 p (fun _ : Fin d => n) K i)) P := by
  rw [MvPolynomial.hom_eval₂]
  congr 1
  refine RingHom.ext fun a => WittVector.ext fun j => ?_
  simp [WittVector.map_coeff]

theorem witt_eval_eq_of_mvpoly_lem_3 {d n : ℕ} {x y : Fin d → WittVector p K}
    (h : ∀ i, WittVector.truncate n (x i) =
    WittVector.truncate n (y i)) (P : MvPolynomial (Fin d) (WittVector p K)) :
    WittVector.truncate n (eval x P) = WittVector.truncate n (eval y P) := by
  rw [eval, eval, coe_eval₂Hom, coe_eval₂Hom, MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂]
  congr 1
  funext i
  exact h i

end AuxNs240

open AuxNs240 in
theorem aux_lem_21277 : wittMvpolyPrimeDef_11 := by
  intro p _ K _ _ ι dep d n Ξ z R hn
  rw [aux_eq_lem_16167]
  refine DFunLike.congr_fun (aux_eq_lem_8218 fun l => TruncatedWittVector.ext fun j => ?_) R
  have key : WittVector.truncate n (WittVector.map (ev K (fun _ : Fin d => n) z : _ →+* K)
      (eval₂ (WittVector.map C) (aux_sym_3790 p (fun _ : Fin d => n) K) (Ξ l))) =
          WittVector.truncate n (eval z (Ξ l)) := by
    rw [witt_ring_hom_of_mvpoly_lem_9]
    exact witt_eval_eq_of_mvpoly_lem_3 (fun i => witt_lem_63 (K := K) (dep := fun _ : Fin d => n) z i) _
  have hj := congrArg (TruncatedWittVector.coeff ⟨j, j.2.trans_le (hn l)⟩) key
  simp only [WittVector.coeff_truncate, WittVector.map_coeff] at hj
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, aux_sym_3628.aux_decl_111,
      WittVector.iterate_frobenius_coeff, aux_sym_3628.map,
    WittVector.map_coeff, wittMvpolyPrimeDef_19, aux_sym_3628.aux_decl_111, WittVector.iterate_frobenius_coeff, map_pow, hj]

end aux_sym_5167.aux_sym_10058.AuxStruct12.AuxNs4269

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxStruct12.AuxNs4269
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

namespace AuxNs273
open aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs4345

variable {p : ℕ} [Fact p.Prime] {S k : Type} [CommRing S] [CommRing k] {Φ : aux_sym_6310.aux_sym_6440 S} {m : ℕ}
  {σ : Type}

theorem eval_lem_31 (hm : Monotone Φ.F) {f : k →+* S} (hf : ∀ c, f c ∈ Φ.F 0)
    {u : σ → WittVector p S} {γ : ℤ}
    (hγ : 0 ≤ γ) (hu : ∀ i, aux_sym_6310.aux_sym_3264 Φ γ m (u i)) {P : MvPolynomial σ (WittVector p k)} {e₀ : ℕ}
    (hP : P.totalDegree ≤ e₀) : aux_sym_6310.aux_sym_3264 Φ (e₀ * γ) m (eval₂ (WittVector.map f) u P) := by
  rw [eval₂_eq]
  refine aux_sym_6310.aux_sym_3264.aux_sym_39 fun a ha => ?_
  have aux_sym_8200 : ∀ s : Finset σ, aux_sym_6310.aux_sym_3264 Φ (((∑ i ∈ s, a i : ℕ) : ℤ) * γ) m (∏ i ∈ s, u i ^ a i) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using aux_sym_6310.aux_sym_3264.aux_sym_62
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hu i).pow (a i)).mul ih).aux_lem_439 (by push_cast; ring)
  have hc : aux_sym_6310.aux_sym_3264 Φ 0 m (WittVector.map f (P.coeff a)) := fun j _ => by
    rw [WittVector.map_coeff, zero_mul]
    exact hf _
  refine (hc.mul (aux_sym_8200 a.support)).mono hm ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e₀ := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ

omit [Fact p.Prime] in
theorem finsupp_eq_of_finset_lem_2 {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (n : ℕ) (T : Finset ι)
    (a : aux_sym_87 dep) :
    Finsupp.weight (fun v => (aux_sym_6278 p n T v : ℤ)) a = (Finsupp.weight (aux_sym_6278 p n T) a : ℕ) := by
  simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]

end AuxNs273

open AuxNs273 AuxNs4345 in
theorem aux_lem_23096 : wittMvpolyPrimeDef_54 := by
  intro p _ K _ _ ι _ _ dep d n e₀ Ξ N R hn h_step_53136 hR
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hm : Monotone (auxDef_1737 p (fun _ : Fin d => n) K n Finset.univ).F := aux_sym_6310.aux_mono_lem_153 _
  have h : ev K dep (wittMvpolyPrimeDef_19 p n K dep Ξ) R ∈
      (auxDef_1737 p (fun _ : Fin d => n) K n Finset.univ).F ⌊e₀ * N * (p : ℝ) ^ n / p⌋ := by
    refine mem_of_alg_hom_coeff_lem_2 _ hm (fun c => aux_sym_6310.aux_mem_lem_2219 _ c)
        (g := fun l => e₀ * 1 * (p : ℤ) ^ (n - dep l))
      (fun l j _ => ?_) fun a ha => ?_
    · refine coeff_mem_lem_24 (fun l => n - dep l)
        (fun l => eval₂ (WittVector.map C) (aux_sym_3790 p (fun _ : Fin d => n) K) (Ξ l)) l
        (eval_lem_31 hm (fun c => aux_sym_6310.aux_mem_lem_2219 _ c) zero_le_one (fun i => ?_) (h_step_53136 l)) (le_refl j)
      simpa using mem_of_finset_lem_39 (p := p) (K := K) (dep := fun _ : Fin d => n) (n := n) Finset.univ i j
    · rw [Int.le_floor, le_div_iff₀ hp]
      simp only [mul_one, mul_assoc]
      rw [← Finset.mul_sum, Int.cast_mul, mul_assoc, sum_eq_lem_609 hn, Int.cast_natCast]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (aux_sym_6919.1 hR a ha)
          (by positivity))
        (Nat.cast_nonneg _)
  refine aux_sym_6919.2 fun a ha => ?_
  have h1 := aux_sym_6310.finsupp_iff_of_mvpoly_lem_3.1 h a ha
  rw [finsupp_eq_of_finset_lem_2, Int.le_floor, le_div_iff₀ hp, Int.cast_natCast, finset_finsupp_eq_lem] at h1
  exact le_of_mul_le_mul_right h1 (by positivity)

end aux_sym_5167.aux_sym_10058.AuxStruct12.AuxNs4269

end

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxStruct12.AuxNs4269
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs4345 MvPolynomial aux_sym_6310

namespace AuxNs73

section aux_decl_826
variable {p : ℕ} [Fact p.Prime] {S A : Type} [CommRing S] [CommRing A] {Φ : aux_sym_6440 S} {m : ℕ}
  {σ : Type}

theorem eval_lem_31 {f : A →+* S} (hf : ∀ c : A, f c ∈ Φ.F 0) {c : σ → WittVector p S}
    (hc : ∀ i, aux_sym_3264 Φ 0 m (c i)) (P : MvPolynomial σ (WittVector p A)) :
    aux_sym_3264 Φ 0 m (eval₂ (WittVector.map f) c P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [eval₂_C]
    intro j _
    rw [WittVector.map_coeff, zero_mul]
    exact hf _
  | add P Q hP hQ => rw [eval₂_add]; exact hP.add hQ
  | mul_X P i hP => rw [eval₂_mul, eval₂_X]; exact (hP.mul (hc i)).aux_lem_439 (add_zero 0)

theorem eval_lem_32 (hm : Monotone Φ.F) {f : A →+* S} (hf : ∀ c : A, f c ∈ Φ.F 0)
    {u c : σ → WittVector p S}
    {γ : ℤ} (hγ : γ ≤ 0) (hc : ∀ i, aux_sym_3264 Φ 0 m (c i)) (hu : ∀ i, aux_sym_3264 Φ γ m (u i - c i))
    (P : MvPolynomial σ (WittVector p A)) :
    aux_sym_3264 Φ γ m (eval₂ (WittVector.map f) u P - eval₂ (WittVector.map f) c P) := by
  have hu0 : ∀ i, aux_sym_3264 Φ 0 m (u i) := fun i => by
    simpa using ((hu i).mono hm hγ).add (hc i)
  induction P using MvPolynomial.induction_on with
  | C a => simpa using aux_sym_3264.aux_sym_256
  | add P Q hP hQ =>
    have e : eval₂ (WittVector.map f) u (P + Q) - eval₂ (WittVector.map f) c (P + Q) =
        (eval₂ (WittVector.map f) u P - eval₂ (WittVector.map f) c P) +
          (eval₂ (WittVector.map f) u Q - eval₂ (WittVector.map f) c Q) := by
      rw [eval₂_add, eval₂_add]; ring
    rw [e]
    exact hP.add hQ
  | mul_X P i hP =>
    have e : eval₂ (WittVector.map f) u (P * X i) - eval₂ (WittVector.map f) c (P * X i) =
        (eval₂ (WittVector.map f) u P - eval₂ (WittVector.map f) c P) * u i +
          eval₂ (WittVector.map f) c P * (u i - c i) := by
      rw [eval₂_mul, eval₂_mul, eval₂_X, eval₂_X]; ring
    rw [e]
    exact ((hP.mul (hu0 i)).aux_lem_439 (add_zero γ)).add
        (((eval_lem_31 hf hc P).mul (hu i)).aux_lem_439 (zero_add γ))
end aux_decl_826

theorem of_ring_hom_prime_lem_10 {p : ℕ} [Fact p.Prime] {ι S S' : Type} [CommRing S] [CommRing S'] [CharP S p]
    [CharP S' p]
    (f : S →+* S') (k : ι → ℕ) (z : aux_sym_3628 p ι S) : aux_sym_3628.aux_decl_111 k (aux_sym_3628.map f z) =
        aux_sym_3628.map f (aux_sym_3628.aux_decl_111 k z) := by
  funext l
  ext j
  simp only [coeff_eq_lem_150, aux_sym_3628.map, WittVector.map_coeff, map_pow]

theorem witt_eval_eq_of_mvpoly_lem_4 {p : ℕ} [Fact p.Prime] {K S : Type} [CommRing K] [CommRing S]
    (f : K →+* S) {d : ℕ}
    (y : Fin d → WittVector p K) (P : MvPolynomial (Fin d) (WittVector p K)) :
    eval₂ (WittVector.map f) (aux_sym_3628.map f y) P = WittVector.map f (eval y P) := by
  rw [MvPolynomial.eval, coe_eval₂Hom, hom_eval₂, RingHom.comp_id]
  rfl

end AuxNs73

open AuxNs73 in
theorem aux_lem_22198 : wittMvpolyPrimeDef_12 := by
  intro p _ K _ _ ι _ _ dep d n Ξ y θ R hn hR
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set Φ := ringHomFinsetComapDef (fun _ : Fin d => n) K n Finset.univ y with hΦ
  have hm : Monotone Φ.F := fun x y hxy Q hQ => aux_mono_lem_153 _ hxy hQ
  have hK : ∀ c : K, algebraMap K (AuxStruct4 K fun _ : Fin d => n) c ∈ Φ.F 0 := fun c => by
    change aux_sym_79 _ K y (algebraMap K _ c) ∈ (mvpolyFinsetFinsuppDef_3 K _).F 0
    rw [AlgHom.commutes]
    exact aux_mem_lem_2219 _ c
  have hC : ∀ c : K, (C c : AuxStruct4 K fun _ : Fin d => n) ∈ Φ.F 0 := hK
  set η : aux_sym_3628 p ι (AuxStruct4 K fun _ : Fin d => n) := aux_sym_3628.aux_decl_111 (fun l => n - dep l)
    ((fun l => eval₂ (WittVector.map C) (aux_sym_3790 p (fun _ : Fin d => n) K) (Ξ l)) -
      fun l => eval₂ (WittVector.map C) (aux_sym_3628.map C y) (Ξ l)) with hη
  have e1 : (fun l => eval₂ (WittVector.map C) (aux_sym_3628.map C y) (Ξ l)) =
      aux_sym_3628.map (algebraMap K (AuxStruct4 K fun _ : Fin d => n)) fun l => eval y (Ξ l) := by
    funext l
    rw [witt_eval_eq_of_mvpoly_lem_4]
    rfl
  have e : wittMvpolyPrimeDef_19 p n K dep Ξ =
      aux_sym_3628.map (algebraMap K _) (aux_sym_3628.aux_decl_111 (fun l => n - dep l) fun l => eval y (Ξ l)) + η := by
    rw [hη, aux_eq_lem_14314, e1, of_ring_hom_prime_lem_10, add_sub_cancel]
    rfl
  have h : ev K dep η (aux_sym_79 dep K (aux_sym_3628.aux_decl_111 (fun l => n - dep l) fun l => eval y (Ξ l)) R) ∈
      Φ.F (-(⌊θ * (p : ℝ) ^ n / p⌋ + 1)) := by
    refine mem_of_alg_hom_coeff_lem_2 Φ hm hK (g := fun l => -1 * (p : ℤ) ^ (n - dep l))
      (fun l j hj => ?_) fun a ha => ?_
    · rw [hη]
      refine coeff_mem_lem_24 (fun l => n - dep l) _ l ?_ (le_refl j)
      rw [Pi.sub_apply]
      refine eval_lem_32 hm hC (by norm_num) (fun i k _ => ?_) (fun i => ?_) _
      · rw [aux_sym_3628.map, WittVector.map_coeff, zero_mul]
        exact hC _
      · have := ring_hom_mem_of_finset_lem (p := p) (K := K) (dep := fun _ : Fin d => n)
            (n := n) Finset.univ y i
          (hj.trans_le (hn l))
        rwa [ite_eq_left (Finset.mem_univ i), Nat.sub_self, pow_zero] at this
    · simp only [neg_mul, one_mul, Finset.sum_neg_distrib, neg_le_neg_iff]
      rw [Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp, sum_eq_lem_609 hn]
      exact mul_lt_mul_of_pos_right (aux_iff_lem_549.1 hR a ha) (by positivity)
  rw [alg_hom_eq_lem_264, ← e] at h
  refine aux_iff_lem_549.2 fun a ha => ?_
  have h1 := finsupp_iff_of_mvpoly_lem_3.1 h a ha
  have h2 : Finsupp.weight (fun v => -(aux_sym_6278 p n Finset.univ v : ℤ)) a =
      -((Finsupp.weight (aux_sym_6278 p n Finset.univ) a : ℕ) : ℤ) := by
    rw [← finsupp_eq_lem_164]
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [h2, neg_le_neg_iff, Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp, Int.cast_natCast,
      finset_finsupp_eq_lem] at h1
  exact lt_of_mul_lt_mul_right h1 (by positivity)

end aux_sym_5167.aux_sym_10058.AuxStruct12.AuxNs4269

end

section

open MvPolynomial
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxStruct12
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_10514

theorem of_prime_lem_6 (h₁ : AuxNs4269.wittMvpolyPrimeDef_11) (h₂ : AuxNs4269.wittMvpolyPrimeDef_54) (h₃ : AuxNs4269.wittMvpolyPrimeDef_12)
    {B : ℕ → ℕ → ℕ → ℕ}
    (aux_sym_7090 : ∀ (d n M p : ℕ) [Fact p.Prime], B d n M < p →
        ∀ (N θ : ℝ) (Q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : Fin d => n),
      0 < θ → N ≤ M * θ → Q ∈ submoduleDef_45 p _ _ 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) → Q ∈ submoduleComapDef _ _ (wittDef_21 p _ ω) 1 θ) → Q = 0) :
    mvpolyPrimeFinsetDef B := by
  intro d n M p _ hp ι _ _ dep Ξ e₀ T N θ θ' Q hn h_step_53136 hθ hN hQ hω z
  refine aux_iff_lem_394.2 fun I _ => ?_
  have aux_sym_8921 : D p (aux_sym_1256.aux_sym_7932 p) I Q ∈ submoduleDef_45 p dep (aux_sym_1256.aux_sym_7932 p) 1 N := aux_sym_6919.2 fun a ha =>
    (aux_sym_6919.1 (aux_mem_lem_2196 I hQ) a ha).trans (sub_le_self _ (aux_le_lem_931 (fun _ => zero_le_one) I))
  have hind : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) →
      D p (aux_sym_1256.aux_sym_7932 p) I Q ∈ submoduleComapDef dep (aux_sym_1256.aux_sym_7932 p)
        (aux_sym_3628.aux_decl_111 (fun l => n - dep l) fun l => eval (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) ω) (Ξ l)) 1 θ :=
    fun ω h => aux_iff_lem_549.2 fun a ha => by
      have h1 := aux_iff_lem_549.1 (aux_mem_lem_270 I (hω ω h)) a ha
      have h2 : aux_sym_377 p (aux_sym_5845 T) a ≤ aux_sym_377 p 1 a :=
          aux_lem_31732 (fun l => by unfold aux_sym_5845; split_ifs <;> simp) a
      linarith
  have h0 := aux_sym_7090 d n M p hp _ θ _ hθ hN (h₂ p _ ι dep d n e₀ Ξ N _ hn h_step_53136 aux_sym_8921)
    fun ω h => h₃ p _ ι dep d n Ξ (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) ω) θ _ hn (hind ω h)
  rw [← h₁ p _ ι dep d n Ξ z _ hn, h0, map_zero]

end aux_sym_5167.aux_sym_10058.AuxStruct12

end

end

namespace aux_sym_5167.aux_sym_10058.AuxStruct12

open aux_sym_4249.AuxNs4096.aux_sym_9450 in
theorem aux_lem_32430 : mvpolyPrimeFinsetDef fun d n M =>
    min (aux_sym_9444.aux_sym_9927 d n M) (aux_sym_10514.aux_sym_5025 d n M) := by
  refine of_prime_lem_6 AuxNs4269.aux_lem_21277 AuxNs4269.aux_lem_23096 AuxNs4269.aux_lem_22198 fun d n M p _ => ?_
  rcases le_total (aux_sym_9444.aux_sym_9927 d n M) (aux_sym_10514.aux_sym_5025 d n M) with h | h
  · rw [min_eq_left h]
    exact fun hp N θ Q hθ hN hQ => aux_sym_9444.aux_lem_27927 d n M p hp _ θ Q hθ
      (aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hQ a ha).trans hN)
  · rw [min_eq_right h]
    exact fun hp => aux_sym_10514.prime_eq_zero_lem d n M p hp _

end aux_sym_5167.aux_sym_10058.AuxStruct12
