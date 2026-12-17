import Proofs.General.AuxDefs43
import Proofs.LaurentSeries.LaurentSubmoduleRingHom2
import Proofs.LaurentSeries.LaurentSubmoduleAlgHom2

noncomputable section

open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.DerivationMvpolyNs17

open HahnSeries (single)

variable {R : Type} [CommRing R] {g : ℕ}

def laurentSumDef (C : AuxStruct209 R g) {N : ℕ} (t : Fin (4 * g + 1) → Fin (N + 1)) : R⸨X⸩ :=
  C.f (4 * g + 1) + ∑ j, ((t j : ℕ) : R) • C.f j

def aux_decl_601 (C : AuxStruct209 R g) {N : ℕ} (u : Fin (4 * g) → Fin (N + 1)) : R⸨X⸩ :=
  C.f (4 * g) + ∑ j, ((u j : ℕ) : R) • C.f j

private theorem aux_sym_4011 (C : AuxStruct209 R g) (j : ℕ) : C.f j ∈ C.ring := Algebra.subset_adjoin ⟨j, rfl⟩

theorem aux_mem_lem_564 {C : AuxStruct209 R g} {N : ℕ} (t : Fin (4 * g + 1) → Fin (N + 1)) : laurentSumDef C t ∈ C.ring :=
  C.ring.add_mem (aux_sym_4011 C _) (C.ring.sum_mem fun _ _ => mem_of_laurent_subalgebra_lem_7 _ _ (aux_sym_4011 C _))

theorem aux_mem_lem_1728 {C : AuxStruct209 R g} {N : ℕ} (u : Fin (4 * g) → Fin (N + 1)) : aux_decl_601 C u ∈ C.ring :=
  C.ring.add_mem (aux_sym_4011 C _) (C.ring.sum_mem fun _ _ => mem_of_laurent_subalgebra_lem_7 _ _ (aux_sym_4011 C _))

private theorem sum_of_finset_lem_9 {k : ℕ} {ι : Type} (s : Finset ι) (c : ι → R) (h : ι → R⸨X⸩) {x : R⸨X⸩}
    (hx : AuxNs2916 k x) (hh : ∀ i ∈ s, ∀ n ≤ -(k : ℤ), (h i).coeff n = 0) :
    AuxNs2916 k (x + ∑ i ∈ s, c i • h i) := by
  have key : ∀ n ≤ -(k : ℤ), (∑ i ∈ s, c i • h i).coeff n = 0 := by
    intro n hn
    rw [HahnSeries.coeff_sum]
    exact Finset.sum_eq_zero fun i hi => by rw [HahnSeries.coeff_smul, hh i hi n hn, smul_zero]
  refine ⟨?_, fun n hn => ?_⟩
  · rw [HahnSeries.coeff_add, hx.1, key _ le_rfl, add_zero]
  · rw [HahnSeries.coeff_add, hx.2 n hn, key _ hn.le, add_zero]

private theorem coeff_eq_zero_lem_45 {C : AuxStruct209 R g} (hC : C.AuxNs91) {j k : ℕ} (hk : 2 * g ≤ k) (hjk : j < k) :
    ∀ n ≤ -(k : ℤ), (C.f j).coeff n = 0 := by
  intro n hn
  obtain ⟨l, rfl⟩ : ∃ l : ℕ, n = -(l : ℤ) := ⟨(-n).toNat, by omega⟩
  rw [LaurentSubmoduleNs5.coeff_eq_lem_34 hC (LaurentSubmoduleNs5.aux_lem_3467 hC (by omega))]
  split_ifs with h
  · omega
  · rfl

theorem aux_lem_30817 {C : AuxStruct209 R g} (hC : C.AuxNs91) {N : ℕ} (t : Fin (4 * g + 1) → Fin (N + 1)) :
    AuxNs2916 (4 * g + 1) (laurentSumDef C t) :=
  sum_of_finset_lem_9 _ _ (fun j : Fin (4 * g + 1) => C.f j) (LaurentSubmoduleNs5.aux_lem_29748 hC (by omega))
    fun j _ => coeff_eq_zero_lem_45 hC (by omega) j.2

theorem aux_lem_21078 {C : AuxStruct209 R g} (hC : C.AuxNs91) {N : ℕ} (u : Fin (4 * g) → Fin (N + 1)) :
    AuxNs2916 (4 * g) (aux_decl_601 C u) :=
  sum_of_finset_lem_9 _ _ (fun j : Fin (4 * g) => C.f j) (LaurentSubmoduleNs5.aux_lem_29748 hC (by omega))
    fun j _ => coeff_eq_zero_lem_45 hC (by omega) j.2

theorem eq_of_ring_hom_lem_224 {R' : Type} [CommRing R'] (ρ : R →+* R') (C : AuxStruct209 R g) {N : ℕ}
    (t : Fin (4 * g + 1) → Fin (N + 1)) : (laurentSumDef C t).map ρ = laurentSumDef (C.map ρ) t := by
  rw [← BaseChange.eq_of_laurent_ring_hom_lem_2, laurentSumDef, laurentSumDef, map_add, map_sum]
  simp only [BaseChange.eq_of_laurent_ring_hom_lem_2, BaseChange.aux_eq_lem_256, map_natCast]
  rfl

theorem eq_of_ring_hom_lem_152 {R' : Type} [CommRing R'] (ρ : R →+* R') (C : AuxStruct209 R g) {N : ℕ}
    (u : Fin (4 * g) → Fin (N + 1)) : (aux_decl_601 C u).map ρ = aux_decl_601 (C.map ρ) u := by
  rw [← BaseChange.eq_of_laurent_ring_hom_lem_2, aux_decl_601, aux_decl_601, map_add, map_sum]
  simp only [BaseChange.eq_of_laurent_ring_hom_lem_2, BaseChange.aux_eq_lem_256, map_natCast]
  rfl

theorem mvpoly_aeval_eq_of_ring_hom_lem_10 {R' : Type} [CommRing R'] (ρ : R →+* R') (P : MvPolynomial (Fin 2) R) (y z : R⸨X⸩) :
    (MvPolynomial.aeval ![y, z] P).map ρ = MvPolynomial.aeval ![y.map ρ, z.map ρ] (MvPolynomial.map ρ P) := by
  have h : (BaseChange.aux_sym_367 ρ).comp (MvPolynomial.aeval ![y, z]).toRingHom =
      (MvPolynomial.aeval ![y.map ρ, z.map ρ]).toRingHom.comp (MvPolynomial.map ρ) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [BaseChange.eq_of_laurent_ring_hom_lem_2, laurent_alg_hom_eq_lem_28, BaseChange.eq_of_ring_hom_lem_282]
    · intro i
      fin_cases i <;> simp [BaseChange.eq_of_laurent_ring_hom_lem_2]
  exact RingHom.congr_fun h P

theorem of_mvpoly_laurent_lem_8 {R' : Type} [CommRing R'] (ρ : R →+* R') {a b : ℕ} {y z : R⸨X⸩}
    {F : MvPolynomial (Fin 2) R} (hF : auxDef_10224 a b y z F) :
    auxDef_10224 a b (y.map ρ) (z.map ρ) (MvPolynomial.map ρ F) := by
  refine ⟨?_, fun m hm => hF.2 m ?_⟩
  · rw [← mvpoly_aeval_eq_of_ring_hom_lem_10, hF.1]
    ext n
    simp
  · have : MvPolynomial.map ρ F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b =
        MvPolynomial.map ρ (F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b) := by simp
    rw [this] at hm
    exact MvPolynomial.support_map_subset _ _ hm


private theorem of_laurent_lem_20 {a : ℕ} {y : R⸨X⸩} (hy : AuxNs2916 a y) (p : ℕ) : AuxNs2916 (p * a) (y ^ p) := by
  induction p with
  | zero =>
    refine ⟨by simp [HahnSeries.coeff_one], fun n hn => ?_⟩
    rw [pow_zero, HahnSeries.coeff_one]
    split_ifs <;> first | rfl | omega
  | succ p ih =>
    rw [pow_succ, show (p + 1) * a = p * a + a by ring]
    exact LaurentSubmoduleNs5.of_laurent_lem_22 ih hy

private theorem mvpoly_coeff_eq_zero_of_laurent_lem {a b W : ℕ} {y z : R⸨X⸩} (hy : AuxNs2916 a y) (hz : AuxNs2916 b z)
    (Q : MvPolynomial (Fin 2) R) (hQ : ∀ m ∈ Q.support, m 0 * a + m 1 * b < W) :
    ∀ n ≤ -(W : ℤ), (MvPolynomial.aeval ![y, z] Q).coeff n = 0 := by
  intro n hn
  conv_lhs => rw [Q.as_sum, map_sum]
  rw [HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hw := hQ m hm
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [laurent_alg_hom_eq_lem_28, HahnSeries.single_zero_mul_eq_smul, HahnSeries.coeff_smul,
    (LaurentSubmoduleNs5.of_laurent_lem_22 (of_laurent_lem_20 hy (m 0)) (of_laurent_lem_20 hz (m 1))).2 n (by push_cast; omega),
    smul_zero]

theorem mvpoly_aeval_of_laurent_lem {a b : ℕ} {y z : R⸨X⸩} {F : MvPolynomial (Fin 2) R} (ha : 0 < a)
    (hu : IsUnit (a : R)) (hy : AuxNs2916 a y) (hz : AuxNs2916 b z) (hF : auxDef_10224 a b y z F) :
    AuxNs2916 ((a - 1) * b) ((↑hu.unit⁻¹ : R) • MvPolynomial.aeval ![y, z] (MvPolynomial.pderiv 1 F)) := by
  classical
  set G := F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b with hG
  have hFG : F = G + MvPolynomial.X 1 ^ a - MvPolynomial.X 0 ^ b := by rw [hG]; ring
  have h_step_21523 : ∀ n ≤ -(((a - 1) * b : ℕ) : ℤ),
      (MvPolynomial.aeval ![y, z] (MvPolynomial.pderiv 1 G)).coeff n = 0 := by
    intro n hn
    conv_lhs => rw [G.as_sum, map_sum, map_sum]
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hw := hF.2 m hm
    rw [MvPolynomial.pderiv_monomial]
    by_cases h1 : m 1 = 0
    · simp [h1]
    refine mvpoly_coeff_eq_zero_of_laurent_lem hy hz _ (fun m' hm' => ?_) n hn
    rw [MvPolynomial.support_monomial] at hm'
    split_ifs at hm'
    · simp at hm'
    rw [Finset.mem_singleton] at hm'
    subst hm'
    have h0 : (m - Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 0 = m 0 := by simp
    have h_step_48525 : (m - Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 1 = m 1 - 1 := by simp
    rw [h0, h_step_48525]
    have e1 : (m 1 - 1) * b + b = m 1 * b := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h1)]
    have e2 : (a - 1) * b + b = a * b := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel ha]
    have := hw
    generalize (m 1 - 1) * b = P at e1 ⊢
    generalize (a - 1) * b = Q at e2 ⊢
    generalize m 1 * b = P' at e1 this
    generalize a * b = Q' at e2 this
    omega
  have hpd : MvPolynomial.pderiv 1 F = MvPolynomial.pderiv 1 G + a • MvPolynomial.X 1 ^ (a - 1) := by
    rw [hFG, map_sub, map_add, Derivation.leibniz_pow, Derivation.leibniz_pow, MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    simp
  have hza := of_laurent_lem_20 hz (a - 1)
  have aux_sym_398 : MvPolynomial.aeval ![y, z] (MvPolynomial.pderiv 1 F) =
      MvPolynomial.aeval ![y, z] (MvPolynomial.pderiv 1 G) + a • z ^ (a - 1) := by
    rw [hpd, map_add, map_nsmul, map_pow, MvPolynomial.aeval_X]
    simp
  refine ⟨?_, fun n hn => ?_⟩
  · rw [HahnSeries.coeff_smul, aux_sym_398, HahnSeries.coeff_add, h_step_21523 _ le_rfl, HahnSeries.coeff_nsmul, Pi.smul_apply, hza.1,
      zero_add, nsmul_eq_mul, mul_one, smul_eq_mul]
    exact hu.val_inv_mul
  · rw [HahnSeries.coeff_smul, aux_sym_398, HahnSeries.coeff_add, h_step_21523 _ hn.le, HahnSeries.coeff_nsmul, Pi.smul_apply, hza.2 n hn]
    simp

end aux_sym_5167.aux_sym_7962.AuxNs3968.DerivationMvpolyNs17
