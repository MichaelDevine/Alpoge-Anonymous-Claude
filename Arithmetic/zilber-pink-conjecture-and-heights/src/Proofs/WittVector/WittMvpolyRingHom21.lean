import Proofs.WittVector.WittMvpolyPrime8
import Proofs.WittVector.WittMvpolyRingHom49

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxStruct12.AuxNs4269
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs4345 MvPolynomial aux_sym_6310

namespace AuxNs73

section aux_decl_826
variable {p : ℕ} [Fact p.Prime] {S A : Type} [CommRing S] [CommRing A] {Φ : aux_sym_6440 S} {m : ℕ} {σ : Type}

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

theorem eval_lem_32 (hm : Monotone Φ.F) {f : A →+* S} (hf : ∀ c : A, f c ∈ Φ.F 0) {u c : σ → WittVector p S}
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
    exact ((hP.mul (hu0 i)).aux_lem_439 (add_zero γ)).add (((eval_lem_31 hf hc P).mul (hu i)).aux_lem_439 (zero_add γ))
end aux_decl_826

theorem of_ring_hom_prime_lem_10 {p : ℕ} [Fact p.Prime] {ι S S' : Type} [CommRing S] [CommRing S'] [CharP S p] [CharP S' p]
    (f : S →+* S') (k : ι → ℕ) (z : aux_sym_3628 p ι S) : aux_sym_3628.aux_decl_111 k (aux_sym_3628.map f z) = aux_sym_3628.map f (aux_sym_3628.aux_decl_111 k z) := by
  funext l
  ext j
  simp only [coeff_eq_lem_150, aux_sym_3628.map, WittVector.map_coeff, map_pow]

theorem witt_eval_eq_of_mvpoly_lem_4 {p : ℕ} [Fact p.Prime] {K S : Type} [CommRing K] [CommRing S] (f : K →+* S) {d : ℕ}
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
      · have := ring_hom_mem_of_finset_lem (p := p) (K := K) (dep := fun _ : Fin d => n) (n := n) Finset.univ y i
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
  rw [h2, neg_le_neg_iff, Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp, Int.cast_natCast, finset_finsupp_eq_lem] at h1
  exact lt_of_mul_lt_mul_right h1 (by positivity)

end aux_sym_5167.aux_sym_10058.AuxStruct12.AuxNs4269
