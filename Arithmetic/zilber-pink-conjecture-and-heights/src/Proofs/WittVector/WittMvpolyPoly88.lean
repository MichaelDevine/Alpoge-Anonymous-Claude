module
public import Proofs.Padic.PadicPolyIdeal2

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs3822
open Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

def wittFinsetCoeffDef_2 {S : Type*} [CommRing S] (b : ℕ → S) (n : ℕ) (ξ : WittVector p S) (ν : S) : S :=
  ∏ k ∈ Finset.range n, ∑ i ∈ Finset.range (p ^ n), b i * (ξ.coeff k * ν ^ p ^ k) ^ i

theorem witt_eq_of_ring_hom_lem_3 {S S' : Type*} [CommRing S] [CommRing S'] (f : S →+* S') (b : ℕ → S) (n : ℕ)
    (ξ : WittVector p S) (ν : S) :
    f (wittFinsetCoeffDef_2 b n ξ ν) = wittFinsetCoeffDef_2 (fun i => f (b i)) n (WittVector.map f ξ) (f ν) := by
  simp [wittFinsetCoeffDef_2, map_prod, map_sum]
variable {T : Type*} [CommRing T]

theorem witt_finset_mem_lem_3 (b : ℕ → T) (n : ℕ) (ξ : WittVector p T) :
    wittFinsetCoeffDef_2 (fun i => C (b i)) n (WittVector.map C ξ) X =
      ∏ k ∈ Finset.range n, (aux_sym_23 b (p ^ n)).comp (C (ξ.coeff k) * X ^ p ^ k) := by
  simp [wittFinsetCoeffDef_2, aux_sym_23]
theorem poly_finset_mem_lem_6 (n k : ℕ) (x : T) :
    X ^ p ^ n ∣ ((p ^ k : ℕ) : T[X]) * (polyFinsetSumDef_10 p (fun _ => (1 : T)) n).comp (C x * X ^ p ^ k) -
      ∑ j ∈ Finset.range (n - k), C ((p : T) ^ k * x ^ p ^ j) * X ^ p ^ (k + j) := by
  have e : ((p ^ k : ℕ) : T[X]) * (polyFinsetSumDef_10 p (fun _ => (1 : T)) n).comp (C x * X ^ p ^ k) =
      ∑ j ∈ Finset.range n, C ((p : T) ^ k * x ^ p ^ j) * X ^ p ^ (k + j) := by
    simp only [polyFinsetSumDef_10, sum_comp, Finset.mul_sum, mul_comp, C_comp, pow_comp, X_comp, map_one,
      one_mul, pow_add, pow_mul, map_mul, map_pow, map_natCast, Nat.cast_pow]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e, Finset.sum_range_sub_sum_range (Nat.sub_le n k)]
  refine Finset.dvd_sum fun j hj => (pow_dvd_pow X ?_).mul_left _
  exact Nat.pow_le_pow_right hp.out.pos (by have := (Finset.mem_filter.1 hj).2; omega)
theorem witt_finset_eq_lem (n : ℕ) (ξ : WittVector p T) :
    polyFinsetSumDef_10 p (fun j => WittVector.ghostComponent j ξ) n = ∑ k ∈ Finset.range n,
      ∑ j ∈ Finset.range (n - k), C ((p : T) ^ k * ξ.coeff k ^ p ^ j) * X ^ p ^ (k + j) := by
  simp only [polyFinsetSumDef_10, WittVector.ghostComponent_apply, aeval_wittPolynomial, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm' (t' := Finset.range n) (s' := fun i => Finset.Ico i n) fun _ _ => by
    simp only [Finset.mem_range, Finset.mem_Ico]; omega]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_Ico_eq_sum_range]
  simp
theorem witt_lem_36 {b : ℕ → T} {n : ℕ}
    (hb : AuxNs6662 (p ^ n) (aux_sym_23 b (p ^ n)) (polyFinsetSumDef_10 p (fun _ => 1) n))
    (ξ : WittVector p T) : AuxNs6662 (p ^ n) (wittFinsetCoeffDef_2 (fun i => C (b i)) n (WittVector.map C ξ) X)
      (polyFinsetSumDef_10 p (fun j => WittVector.ghostComponent j ξ) n) := by
  rw [witt_finset_mem_lem_3]
  refine (AuxNs6662.aux_decl_100 _ fun k _ => hb.comp _ (pow_ne_zero k hp.out.ne_zero)).congr ?_
  rw [witt_finset_eq_lem, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun k _ => poly_finset_mem_lem_6 n k _
theorem witt_coeff_eq_lem_35 {b : ℕ → T} (hb : b 0 = 1) (n : ℕ) (ξ : WittVector p T) :
    (wittFinsetCoeffDef_2 (fun i => C (b i)) n (WittVector.map C ξ) X).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, wittFinsetCoeffDef_2, eval_prod]
  refine Finset.prod_eq_one fun k _ => ?_
  rw [eval_finset_sum, Finset.sum_eq_single 0]
  · simp [hb]
  · intro i _ hi
    simp [zero_pow hi, zero_pow (pow_ne_zero k hp.out.ne_zero)]
  · exact fun h => absurd (Finset.mem_range.2 (pow_pos hp.out.pos n)) h
theorem witt_lem_30 [NoZeroDivisors T] [CharZero T] {b : ℕ → T} {n : ℕ} (aux_sym_989 : b 0 = 1)
    (hb : AuxNs6662 (p ^ n) (aux_sym_23 b (p ^ n)) (polyFinsetSumDef_10 p (fun _ => 1) n)) (ξ η : WittVector p T) :
    X ^ p ^ n ∣ wittFinsetCoeffDef_2 (fun i => C (b i)) n (WittVector.map C (ξ + η)) X -
      wittFinsetCoeffDef_2 (fun i => C (b i)) n (WittVector.map C ξ) X *
        wittFinsetCoeffDef_2 (fun i => C (b i)) n (WittVector.map C η) X := by
  refine (witt_lem_36 hb (ξ + η)).aux_lem_392 (((witt_lem_36 hb ξ).mul
    (witt_lem_36 hb η)).congr ?_) ?_ (coeff_eq_zero_lem_15 hp.out.ne_zero _ _)
  · simp only [polyFinsetSumDef_10, map_add, add_mul, Finset.sum_add_distrib, sub_self, dvd_zero]
  · rw [mul_coeff_zero, witt_coeff_eq_lem_35 aux_sym_989, witt_coeff_eq_lem_35 aux_sym_989, witt_coeff_eq_lem_35 aux_sym_989,
      mul_one]
theorem of_witt_ring_hom_lem_3 {b : ℕ → ℤ_[p]} {n : ℕ} (aux_sym_989 : b 0 = 1)
    (hb : AuxNs6662 (p ^ n) (aux_sym_23 b (p ^ n)) (polyFinsetSumDef_10 p (fun _ => 1) n)) {S : Type*} [CommRing S]
    (f : ℤ_[p] →+* S)
    {ν : S} (hν : ν ^ p ^ n = 0) (ξ η : WittVector p S) :
    wittFinsetCoeffDef_2 (fun i => f (b i)) n (ξ + η) ν =
      wittFinsetCoeffDef_2 (fun i => f (b i)) n ξ ν * wittFinsetCoeffDef_2 (fun i => f (b i)) n η ν := by
  let φ : MvPolynomial (Bool × ℕ) ℤ_[p] →+* S :=
    MvPolynomial.eval₂Hom f fun i => if i.1 then η.coeff i.2 else ξ.coeff i.2
  let W (c : Bool) : WittVector p (MvPolynomial (Bool × ℕ) ℤ_[p]) :=
    WittVector.mk p fun k => MvPolynomial.X (c, k)
  have hW : WittVector.map φ (W false) = ξ ∧ WittVector.map φ (W true) = η :=
    ⟨WittVector.ext fun k => by simp [φ, W], WittVector.ext fun k => by simp [φ, W]⟩
  have key (V : WittVector p _) : eval₂RingHom φ ν (wittFinsetCoeffDef_2 (fun i => C (MvPolynomial.C (b i))) n
      (WittVector.map C V) X) = wittFinsetCoeffDef_2 (fun i => f (b i)) n (WittVector.map φ V) ν := by
    rw [witt_eq_of_ring_hom_lem_3]
    rw [show WittVector.map (eval₂RingHom φ ν) (WittVector.map C V) = WittVector.map φ V from
      WittVector.ext fun k => by simp]
    simp [φ]
  have hb' := hb.map (MvPolynomial.C (σ := Bool × ℕ))
  rw [eq_of_ring_hom_lem_196, eq_of_ring_hom_lem_453] at hb'
  simp only [map_one] at hb'
  obtain ⟨D, hD⟩ := witt_lem_30 (by simp [aux_sym_989]) hb' (W false) (W true)
  have h := congrArg (eval₂RingHom φ ν) hD
  rw [map_sub, map_mul, key, key, key, map_mul, map_pow, coe_eval₂RingHom, eval₂_X, hν,
    zero_mul, map_add, hW.1, hW.2, sub_eq_zero] at h
  exact h
end aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs3822
