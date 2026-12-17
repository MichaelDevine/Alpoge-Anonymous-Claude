module

public import Proofs.MvPolynomial.MvpolyPolyIdeal17
public import Proofs.MvPolynomial.MvpolyPolyMatrix18
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Polynomial.RationalRoot

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs5618.AuxNs350

open aux_sym_5167.V.aux_sym_7037 AuxNs2876.AuxNs523

section Bezout
open Polynomial

variable {R : Type} [CommRing R]

theorem aux_sym_7186 (f g : R[X]) {m n : ℕ} (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) (hm : 0 < m) :
    ∃ p q : R[X], f * p + g * q = C (f.resultant g m n) ∧ q.natDegree < m ∧
      ∀ k, ∃ c : Fin (m + n) → R, (∀ i, c i = 0 ∨ c i = 1) ∧
        q.coeff k = ∑ i, (sylvester f g m n).adjugate i ⟨0, by omega⟩ * c i := by
  classical
  let one : R[X]_(m + n) := degreeLT.basis R (m + n) ⟨0, by omega⟩
  have aux_sym_3753 : (one : R[X]) = 1 := by simp [one]
  let V := adjSylvester (m := m) (n := n) f g one
  have hV : V = ∑ i, (sylvester f g m n).adjugate i ⟨0, by omega⟩ • degreeLT.basisProd R m n i := by
    simp only [V, adjSylvester, one, Matrix.toLin_self]
    rfl
  have aux_sym_8526 : f * (V.2 : R[X]) + g * (V.1 : R[X]) = C (f.resultant g m n) := by
    have h := congr(($(sylveserMap_comp_adjSylvester f g hf hg) one).1)
    simpa [V, aux_sym_3753, Algebra.smul_def] using h
  refine ⟨V.2, V.1, aux_sym_8526, ?_, fun k => ⟨fun i => ((degreeLT.basisProd R m n i).1 : R[X]).coeff k, fun i => ?_, ?_⟩⟩
  · have h1 := V.1.2
    rw [mem_degreeLT] at h1
    by_cases h0 : (V.1 : R[X]) = 0
    · rw [h0, natDegree_zero]; exact hm
    · exact (natDegree_lt_iff_degree_lt h0).2 h1
  · induction i using Fin.addCases with
    | left j =>
      simp only [degreeLT.basisProd_castAdd, degreeLT.basis_val, coeff_X_pow]
      split_ifs <;> simp
    | right j => simp [degreeLT.basisProd_natAdd]
  · rw [hV]
    simp only [Prod.fst_sum, Prod.smul_fst, Submodule.coe_sum, Submodule.coe_smul, finset_sum_coeff, coeff_smul,
      smul_eq_mul]

end Bezout

open MvPolynomial

section AuxNs6858
variable {σ : Type}

theorem sum_of_mvpoly_lem_2 {τ : Type} {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ) (h : ∀ i ∈ s, aux_sym_388 g (f i)) :
    aux_sym_388 (g + s.card) (∑ i ∈ s, f i) :=
  ((aux_lem_31905 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).1

theorem of_mvpoly_poly_lem_7 {g g' : ℕ} (h : g ≤ g') {q : Polynomial (MvPolynomial σ ℤ)} (hq : AuxNs4315 g q) :
    AuxNs4315 g' q :=
  ⟨hq.1.trans h, fun k => aux_lem_27466 h (hq.2 k)⟩

theorem aux_lem_18232 {g g' : ℕ} {P Q : Polynomial (MvPolynomial σ ℤ)} (hP : AuxNs4315 g P)
    (hQ : AuxNs4315 g' Q) : AuxNs4315 (2 * (g + g') + 1) (P * Q) := by
  classical
  have aux_sym_8921 : (P * Q).natDegree ≤ g + g' := Polynomial.natDegree_mul_le.trans (add_le_add hP.1 hQ.1)
  refine ⟨aux_sym_8921.trans (by omega), fun k => ?_⟩
  by_cases hk : k ≤ g + g'
  · rw [Polynomial.coeff_mul]
    refine aux_lem_27466 ?_ (sum_of_mvpoly_lem_2 _ _ fun x _ => aux_lem_8754 (hP.2 x.1) (hQ.2 x.2))
    rw [Finset.Nat.card_antidiagonal]
    omega
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    exact mvpoly_lem_83 _

theorem of_mvpoly_lem_212 {g : ℕ} {φ : MvPolynomial σ ℤ} (h : aux_sym_388 g φ) (j : ℕ) :
    aux_sym_388 g (homogeneousComponent j φ) := by
  classical
  have hs : (homogeneousComponent j φ).support ⊆ φ.support := by
    rw [support_homogeneousComponent]; exact Finset.filter_subset _ _
  refine ⟨le_trans ?_ h.1, le_trans ?_ h.2⟩
  · unfold totalDegree; exact Finset.sup_mono hs
  · calc ∑ a ∈ (homogeneousComponent j φ).support, ((homogeneousComponent j φ).coeff a).natAbs
        ≤ ∑ a ∈ (homogeneousComponent j φ).support, (φ.coeff a).natAbs :=
          Finset.sum_le_sum fun a _ => by rw [coeff_homogeneousComponent]; split_ifs <;> simp
      _ ≤ _ := Finset.sum_le_sum_of_subset hs

theorem matrix_lem_93 {τ : Type} [Fintype τ] [DecidableEq τ] {b : ℕ} (M : Matrix τ τ (MvPolynomial σ ℤ))
    (h : ∀ i j, aux_sym_388 b (M i j)) (i j : τ) :
    aux_sym_388 (Fintype.card τ * (b + Fintype.card τ)) (M.adjugate i j) := by
  rw [Matrix.adjugate_apply]
  refine det_of_mvpoly_matrix_lem_9 _ fun k l => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · simpa using mvpoly_lem_66 (σ := σ) (g := b) 1 (by simpa using Nat.one_le_two_pow)
    · exact mvpoly_lem_83 _
  · exact h _ _

end AuxNs6858

section Expansion
variable {σ K L : Type} [Field K] [Field L] [Algebra K L]

theorem aeval_lem_22 {A : Type} [CommRing A] {P : MvPolynomial σ ℤ} {d : ℕ}
    (hP : P.IsHomogeneous d) (a : A) (z : σ → A) : aeval (fun j => a * z j) P = a ^ d * aeval z P := by
  classical
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw := hP (mem_support_iff.mp hm)
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum] at hw
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hw]
  ring

theorem aeval_eq_of_mvpoly_lem_114 {P : MvPolynomial σ ℤ} {d : ℕ} (hP : P.IsHomogeneous d) (T : L)
    (κ : σ → K) : aeval (fun j => T * algebraMap K L (κ j)) P = T ^ d * algebraMap K L (aeval κ P) := by
  rw [aeval_lem_22 hP, show (fun j => algebraMap K L (κ j)) = algebraMap K L ∘ κ from rfl,
    aeval_algebraMap_apply]

def aux_decl_412 (κ : σ → K) (N : MvPolynomial σ ℤ) : Polynomial K :=
  ∑ m ∈ Finset.range (N.totalDegree + 1), Polynomial.C (aeval κ (homogeneousComponent m N)) * Polynomial.X ^ m

theorem coeff_eq_lem_2 (κ : σ → K) (N : MvPolynomial σ ℤ) (k : ℕ) :
    (aux_decl_412 κ N).coeff k = aeval κ (homogeneousComponent k N) := by
  classical
  simp only [aux_decl_412, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq,
    Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [homogeneousComponent_eq_zero _ _ (by omega), map_zero]

theorem poly_alg_hom_eq_of_mvpoly_lem (T : L) (κ : σ → K) (N : MvPolynomial σ ℤ) :
    Polynomial.aeval T (aux_decl_412 κ N) = aeval (fun j => T * algebraMap K L (κ j)) N := by
  conv_rhs => rw [← sum_homogeneousComponent N]
  simp only [aux_decl_412, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [aeval_eq_of_mvpoly_lem_114 (homogeneousComponent_isHomogeneous m N)]
  ring

def mvpolyPolyFinsetDef_12 (κ : σ → K) (c : K) (wt : ℕ) (Q : Polynomial (MvPolynomial σ ℤ)) : Polynomial K :=
  ∑ i ∈ Finset.range (Q.natDegree + 1), aux_decl_412 κ (Q.coeff i) * Polynomial.C (c ^ i) * Polynomial.X ^ (wt * i)

theorem poly_alg_hom_of_mvpoly_lem_9 (T : L) (κ : σ → K) (c : K) (wt : ℕ) (Q : Polynomial (MvPolynomial σ ℤ)) :
    Polynomial.aeval T (mvpolyPolyFinsetDef_12 κ c wt Q) =
      Q.eval₂ (aeval (fun j => T * algebraMap K L (κ j))).toRingHom (algebraMap K L c * T ^ wt) := by
  rw [Polynomial.eval₂_eq_sum_range, mvpolyPolyFinsetDef_12, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, poly_alg_hom_eq_of_mvpoly_lem, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, mul_pow, ← pow_mul]
  ring

def aux_decl_374 (wt j : ℕ) (Q : Polynomial (MvPolynomial σ ℤ)) : Polynomial (MvPolynomial σ ℤ) :=
  ∑ i ∈ (Finset.range (Q.natDegree + 1)).filter (fun i => wt * i ≤ j),
    Polynomial.monomial i (homogeneousComponent (j - wt * i) (Q.coeff i))

theorem coeff_le_of_mvpoly_poly_lem_4 (wt j : ℕ) (Q : Polynomial (MvPolynomial σ ℤ)) (i : ℕ) :
    (aux_decl_374 wt j Q).coeff i = if wt * i ≤ j then homogeneousComponent (j - wt * i) (Q.coeff i) else 0 := by
  classical
  simp only [aux_decl_374, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_range]
  by_cases h : i < Q.natDegree + 1
  · simp [h]
  · simp [h, Polynomial.coeff_eq_zero_of_natDegree_lt (show Q.natDegree < i by omega)]

theorem eval_of_mvpoly_lem_14 (T : L) (κ : σ → K) (c : K) (wt j : ℕ) (Q : Polynomial (MvPolynomial σ ℤ)) :
    (aux_decl_374 wt j Q).eval₂ (aeval (fun k => T * algebraMap K L (κ k))).toRingHom (algebraMap K L c * T ^ wt) =
      T ^ j * algebraMap K L ((mvpolyPolyFinsetDef_12 κ c wt Q).coeff j) := by
  classical
  have hcoeff : (mvpolyPolyFinsetDef_12 κ c wt Q).coeff j = ∑ i ∈ (Finset.range (Q.natDegree + 1)).filter (fun i => wt * i ≤ j),
      aeval κ (homogeneousComponent (j - wt * i) (Q.coeff i)) * c ^ i := by
    rw [Finset.sum_filter, mvpolyPolyFinsetDef_12, Polynomial.finset_sum_coeff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_C, coeff_eq_lem_2]
  rw [hcoeff, aux_decl_374, Polynomial.eval₂_finset_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle : wt * i ≤ j := (Finset.mem_filter.1 hi).2
  have hT : T ^ j = T ^ (j - wt * i) * T ^ (wt * i) := by rw [← pow_add, Nat.sub_add_cancel hle]
  rw [Polynomial.eval₂_monomial]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [aeval_eq_of_mvpoly_lem_114 (homogeneousComponent_isHomogeneous _ _), map_mul, map_pow, mul_pow, ← pow_mul,
    hT]
  ring

end Expansion

section Cone
variable {ι α β : Type} [Fintype α] [Fintype β] {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L]
  {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {T : L}

open aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs5803

theorem eq_of_ring_hom_option_lem_3 {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') {m : ℕ} (ℓ : Fin m → β × α × α → ℤ)
    (ρ : ℕ) (θ : α → ι) (u : β → ι) (x : Option ι → S) (j : Fin m) :
    φ (aux_sym_4531 ℓ ρ θ u x j) = aux_sym_4531 ℓ ρ θ u (φ ∘ x) j := by
  simp [aux_sym_4531, aux_sym_3969, map_sum, map_mul, map_pow, map_intCast]

theorem alg_hom_option_eq_lem (C : AuxNs5803.Cone s ρ w θ u T n) (j : Fin (n + 2)) :
    auxDef_10969 C j = T * algebraMap K L (aux_sym_4531 C.ℓ ρ θ u (fun o : Option ι => o.elim 1 w) j) := by
  have h := eq_of_ring_hom_option_lem_3 (algebraMap K L) C.ℓ ρ θ u (fun o : Option ι => o.elim 1 w) j
  rw [h, auxDef_10969, aux_sym_4531, aux_sym_4531, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [aux_sym_3969, aux_sym_2772, Function.comp, Option.elim, map_one]
  ring

theorem aeval_ne_zero_of_mvpoly_lem (C : AuxNs5803.Cone s ρ w θ u T n) {Δ : MvPolynomial (Fin (n + 2)) ℤ}
    (hΔ : Δ ≠ 0) : aeval (auxDef_10969 C) Δ ≠ 0 := by
  have h : aeval (auxDef_10969 C) Δ = aeval (R := ℚ) (auxDef_10969 C) (map (Int.castRingHom ℚ) Δ) := by
    rw [show (Int.castRingHom ℚ) = algebraMap ℤ ℚ from rfl, aeval_map_algebraMap]
  rw [h]
  intro h0
  apply hΔ
  have h1 : map (Int.castRingHom ℚ) Δ = 0 := C.indep.eq_zero_of_aeval_eq_zero _ h0
  exact MvPolynomial.map_injective _ (Int.castRingHom ℚ).injective_int (by rw [h1, map_zero])

theorem aux_eq_lem_3116 (C : AuxNs5803.Cone s ρ w θ u T n) (P Q : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) :
    aux_sym_636 C (P * Q) = aux_sym_636 C P * aux_sym_636 C Q := Polynomial.eval₂_mul _ _

theorem eq_of_mvpoly_poly_lem_36 (C : AuxNs5803.Cone s ρ w θ u T n) (P Q : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) :
    aux_sym_636 C (P + Q) = aux_sym_636 C P + aux_sym_636 C Q := Polynomial.eval₂_add _ _

theorem aux_eq_lem_7426 (C : AuxNs5803.Cone s ρ w θ u T n) (a : MvPolynomial (Fin (n + 2)) ℤ) :
    aux_sym_636 C (Polynomial.C a) = aeval (auxDef_10969 C) a := by simp [aux_sym_636]

theorem prime_lem_24 (C : AuxNs5803.Cone s ρ w θ u T n) : Prime C.F := by
  refine ⟨C.monic.ne_zero, fun hu => ?_, fun a b hab => ?_⟩
  · have h1 := (C.minimal 1).2 hu.dvd
    simp at h1
  · have h := (C.minimal (a * b)).2 hab
    rw [Polynomial.eval₂_mul, mul_eq_zero] at h
    exact h.imp (C.minimal a).1 (C.minimal b).1

theorem poly_lt_lem_11 (C : AuxNs5803.Cone s ρ w θ u T n) : 0 < C.F.natDegree := by
  by_contra h
  have hF : C.F = 1 := Polynomial.eq_one_of_monic_natDegree_zero C.monic (by omega)
  exact (prime_lem_24 C).not_unit (by rw [hF]; exact isUnit_one)

theorem poly_ne_zero_lem (C : AuxNs5803.Cone s ρ w θ u T n) (P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ))
    (hP : aux_sym_636 C P ≠ 0) : C.F.resultant P C.F.natDegree P.natDegree ≠ 0 := by
  classical
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin (n + 2)) ℤ)
      (FractionRing (MvPolynomial (Fin (n + 2)) ℤ))) := IsFractionRing.injective _ _
  have hirr : Irreducible (C.F.map (algebraMap (MvPolynomial (Fin (n + 2)) ℤ)
      (FractionRing (MvPolynomial (Fin (n + 2)) ℤ)))) :=
    (C.monic.irreducible_iff_irreducible_map_fraction_map).1 (prime_lem_24 C).irreducible
  have hnd : ¬ C.F ∣ P := fun h => hP ((C.minimal P).2 h)
  have hcop := hirr.coprime_iff_not_dvd.2 fun h => hnd ((Polynomial.map_dvd_map _ hinj C.monic).1 h)
  have h := Polynomial.resultant_ne_zero _ _ hcop
  rw [Polynomial.natDegree_map_eq_of_injective hinj, Polynomial.natDegree_map_eq_of_injective hinj,
    Polynomial.resultant_map_map] at h
  exact fun h0 => h (by rw [h0, map_zero])

def bound (g : ℕ) : ℕ := (11 * g + 3) * (21 * g + 6) + 14 * g + 3

theorem aux_lem_1077 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (g : ℕ) : bound g ≤ G^[2000] g := by
  have h2 : g + 2 ≤ G^[2] g := hG.up (i := 1) (by simpa using hG.aux_le_lem_2123 g) (by norm_num)
  have h3 : 1000 * (g + 2) ≤ G^[3] g := hG.aux_sym_351 (hG.aux_le_lem_4309 g) h2
  have h4 : 1000 * (g + 2) * (g + 2) ≤ G^[4] g := hG.aux_sym_351 h3 (hG.up h2 (by norm_num))
  refine le_trans ?_ (hG.up h4 (by norm_num))
  unfold bound
  nlinarith

theorem aux_sym_216 (hT : Transcendental K T) (C : AuxNs5803.Cone s ρ w θ u T n) (c0 : K)
    (hy : C.y = algebraMap K L c0 * T ^ C.wt) {g : ℕ} (hF : AuxNs4315 g C.F)
    (D : MvPolynomial (Fin (n + 2)) ℤ) (num : Option ι → Polynomial (MvPolynomial (Fin (n + 2)) ℤ))
    (h_step_46571 : aux_sym_388 g D) (hnum : ∀ o, AuxNs4315 g (num o)) (hD0 : D ≠ 0)
    (h_step_39816 : D.IsHomogeneous D.totalDegree) (heval : ∀ o, aux_sym_636 C (num o) = aeval (auxDef_10969 C) D * aux_sym_2772 T w o)
    (a b : ι) (ha : w a ≠ 0) (hb : w b ≠ 0) :
    ∃ (D' : MvPolynomial (Fin (n + 2)) ℤ) (p : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)),
      aux_sym_388 (bound g) D' ∧ AuxNs4315 (bound g) p ∧ D' ≠ 0 ∧ D'.IsHomogeneous D'.totalDegree ∧
      aux_sym_636 C p * (aux_sym_2772 T w none * aux_sym_2772 T w (some a) * aux_sym_2772 T w (some b)) = aeval (auxDef_10969 C) D' := by
  classical
  obtain ⟨κ, hκ⟩ : ∃ κ : Fin (n + 2) → K, ∀ j, auxDef_10969 C j = T * algebraMap K L (κ j) := ⟨_, alg_hom_option_eq_lem C⟩
  have ht : auxDef_10969 C = fun j => T * algebraMap K L (κ j) := funext hκ
  have aux_sym_398 : ∀ Q, aux_sym_636 C Q =
      Q.eval₂ (aeval (fun j => T * algebraMap K L (κ j))).toRingHom (algebraMap K L c0 * T ^ C.wt) := fun Q => by
    rw [aux_sym_636, ht, hy]
  have h_step_55390 : aux_sym_2772 T w none * aux_sym_2772 T w (some a) * aux_sym_2772 T w (some b) = T * algebraMap K L (w a * w b) := by
    simp only [aux_sym_2772, Option.elim, map_mul]; ring
  have hD : aeval (auxDef_10969 C) D = T ^ D.totalDegree * algebraMap K L (aeval κ D) := by
    rw [ht, aeval_eq_of_mvpoly_lem_114 h_step_39816]
  let P := num none * num (some a) * num (some b)
  have h_step_33559 : aux_sym_636 C P = aeval (auxDef_10969 C) D ^ 3 * (T * algebraMap K L (w a * w b)) := by
    rw [← h_step_55390]; simp only [P, aux_eq_lem_3116, heval]; ring
  have h_step_22978 : aux_sym_636 C P ≠ 0 := by
    rw [h_step_33559]
    exact mul_ne_zero (pow_ne_zero _ (aeval_ne_zero_of_mvpoly_lem C hD0))
      (mul_ne_zero hT.ne_zero ((map_ne_zero _).2 (mul_ne_zero ha hb)))
  have hN := poly_ne_zero_lem C P h_step_22978
  obtain ⟨p1, q, aux_sym_8526, h_step_32603, hqc⟩ := aux_sym_7186 C.F P le_rfl le_rfl (poly_lt_lem_11 C)
  have h_step_16711 : aux_sym_636 C C.F = 0 := (C.minimal C.F).2 dvd_rfl
  have h_step_41961 : aeval (auxDef_10969 C) (C.F.resultant P C.F.natDegree P.natDegree) = aux_sym_636 C q * aux_sym_636 C P := by
    have h := congrArg (aux_sym_636 C) aux_sym_8526
    rw [eq_of_mvpoly_poly_lem_36, aux_eq_lem_3116, aux_eq_lem_3116, h_step_16711, aux_eq_lem_7426] at h
    rw [← h]; ring
  have aux_sym_8159 : aux_decl_412 κ (C.F.resultant P C.F.natDegree P.natDegree) = mvpolyPolyFinsetDef_12 κ c0 C.wt q *
      Polynomial.C (aeval κ D ^ 3 * (w a * w b)) * Polynomial.X ^ (3 * D.totalDegree + 1) := by
    refine sub_eq_zero.1 (transcendental_iff.1 hT _ ?_)
    rw [map_sub, poly_alg_hom_eq_of_mvpoly_lem, ← ht, h_step_41961, map_mul, map_mul, poly_alg_hom_of_mvpoly_lem_9, ← aux_sym_398, h_step_33559, hD]
    simp only [Polynomial.aeval_C, map_pow, Polynomial.aeval_X, map_mul]
    ring
  obtain ⟨k, hk⟩ : ∃ k, homogeneousComponent k (C.F.resultant P C.F.natDegree P.natDegree) ≠ 0 := by
    by_contra h
    push_neg at h
    apply hN
    rw [← sum_homogeneousComponent (C.F.resultant P C.F.natDegree P.natDegree)]
    exact Finset.sum_eq_zero fun i _ => h i
  have h_step_8135 : aeval κ (homogeneousComponent k (C.F.resultant P C.F.natDegree P.natDegree)) ≠ 0 := by
    intro h0
    apply aeval_ne_zero_of_mvpoly_lem C hk
    rw [ht, aeval_eq_of_mvpoly_lem_114 (homogeneousComponent_isHomogeneous _ _), h0, map_zero, mul_zero]
  have h_step_54076 := congrArg (fun f => Polynomial.coeff f k) aux_sym_8159
  simp only [coeff_eq_lem_2, Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_C] at h_step_54076
  have aux_sym_9068 : 3 * D.totalDegree + 1 ≤ k := by
    by_contra h
    rw [if_neg h] at h_step_54076
    exact h_step_8135 h_step_54076
  obtain ⟨j, rfl⟩ : ∃ j, k = j + (3 * D.totalDegree + 1) := ⟨k - (3 * D.totalDegree + 1), by omega⟩
  rw [if_pos aux_sym_9068, Nat.add_sub_cancel] at h_step_54076
  have hP : AuxNs4315 (10 * g + 3) P :=
    of_mvpoly_poly_lem_7 (by omega) (aux_lem_18232 (aux_lem_18232 (hnum none) (hnum (some a))) (hnum (some b)))
  have hS : C.F.natDegree + P.natDegree ≤ 11 * g + 3 := by have := hF.1; have := hP.1; omega
  have h_step_1308 : ∀ i i', aux_sym_388 (10 * g + 3) (Polynomial.sylvester C.F P C.F.natDegree P.natDegree i i') := by
    intro i i'
    rcases aux_sym_5979 C.F P C.F.natDegree P.natDegree i i' with h | ⟨k', h⟩ | ⟨k', h⟩ <;> rw [h]
    · exact mvpoly_lem_83 _
    · exact aux_lem_27466 (by omega) (hF.2 k')
    · exact hP.2 k'
  have h_step_43592 : (C.F.natDegree + P.natDegree) * (10 * g + 3 + (C.F.natDegree + P.natDegree)) ≤
      (11 * g + 3) * (21 * g + 6) := Nat.mul_le_mul hS (by omega)
  have h_step_16038 : aux_sym_388 ((11 * g + 3) * (21 * g + 6)) (C.F.resultant P C.F.natDegree P.natDegree) := by
    have h1 := det_of_mvpoly_matrix_lem_9 _ h_step_1308
    rw [Fintype.card_fin] at h1
    exact aux_lem_27466 h_step_43592 h1
  have hqb : ∀ i, aux_sym_388 ((11 * g + 3) * (21 * g + 6) + (11 * g + 3)) (q.coeff i) := by
    intro i
    obtain ⟨c, h_step_23286, hc⟩ := hqc i
    rw [hc]
    have h0 : 0 < C.F.natDegree + P.natDegree := by have := poly_lt_lem_11 C; omega
    have h1 := sum_of_mvpoly_lem_2 (g := (C.F.natDegree + P.natDegree) * (10 * g + 3 + (C.F.natDegree + P.natDegree)))
      (Finset.univ : Finset (Fin (C.F.natDegree + P.natDegree)))
      (fun i' => (Polynomial.sylvester C.F P C.F.natDegree P.natDegree).adjugate i' ⟨0, h0⟩ * c i') fun i' _ => by
        have h2 := matrix_lem_93 _ h_step_1308 i' ⟨0, h0⟩
        rw [Fintype.card_fin] at h2
        rcases h_step_23286 i' with h3 | h3 <;> simp only [h3, mul_zero, mul_one]
        · exact mvpoly_lem_83 _
        · exact h2
    rw [Finset.card_univ, Fintype.card_fin] at h1
    exact aux_lem_27466 (by linarith) h1
  refine ⟨homogeneousComponent (j + (3 * D.totalDegree + 1)) (C.F.resultant P C.F.natDegree P.natDegree),
    aux_decl_374 C.wt j q * Polynomial.C (D ^ 3), ?_, ?_, hk, ?_, ?_⟩
  · exact aux_lem_27466 (by unfold bound; linarith) (of_mvpoly_lem_212 h_step_16038 _)
  · refine ⟨?_, fun i => ?_⟩
    · refine (Polynomial.natDegree_mul_C_le _ _).trans ?_
      refine (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_).trans ((h_step_32603.le.trans hF.1).trans
        (by unfold bound; nlinarith))
      rw [coeff_le_of_mvpoly_poly_lem_4, Polynomial.coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hi), map_zero, ite_self]
    · rw [Polynomial.coeff_mul_C, coeff_le_of_mvpoly_poly_lem_4]
      have aux_sym_5308 := aux_lem_9332 h_step_46571 3
      split_ifs
      · exact aux_lem_27466 (by unfold bound; linarith) (aux_lem_8754 (of_mvpoly_lem_212 (hqb i) _) aux_sym_5308)
      · rw [zero_mul]; exact mvpoly_lem_83 _
  · rw [(homogeneousComponent_isHomogeneous _ _).totalDegree hk]
    exact homogeneousComponent_isHomogeneous _ _
  · rw [aux_eq_lem_3116, aux_eq_lem_7426, map_pow, hD, aux_sym_398, eval_of_mvpoly_lem_14, h_step_55390, ht,
      aeval_eq_of_mvpoly_lem_114 (homogeneousComponent_isHomogeneous _ _), h_step_54076, pow_add]
    simp only [map_mul, map_pow]
    ring

end Cone

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs5618.AuxNs350

namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs5618

open aux_sym_5167.V.aux_sym_7037 AuxNs2876.AuxNs523 AuxNs350

public theorem inverse : AuxNs350 := by
  intro hW G hG _ E s g ρ n ι α β L _ _ _ _ _ _ w θ u T _ _ hsg hT C D num h_step_46571 hnum hD0 h_step_39816 _ heval a b ha hb
  obtain ⟨c0, hy⟩ := hW E.K L s ρ n ι α β w θ u T hT C
  have hF : AuxNs4315 g C.F := ⟨C.size.2.1.1.trans hsg, fun k => aux_lem_27466 hsg (C.size.2.1.2 k)⟩
  obtain ⟨D', p, h1, h2, h3, h4, h5⟩ := aux_sym_216 hT C c0 hy hF D num h_step_46571 hnum hD0 h_step_39816 heval a b ha hb
  exact ⟨D', p, aux_lem_27466 (aux_lem_1077 hG g) h1, of_mvpoly_poly_lem_7 (aux_lem_1077 hG g) h2, h3, h4, h5⟩

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs5618
