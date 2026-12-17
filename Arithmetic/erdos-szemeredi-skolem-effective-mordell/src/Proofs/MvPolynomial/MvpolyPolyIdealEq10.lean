module

public import Proofs.MvPolynomial.MvpolyPolyIdeal17
public import Proofs.MvPolynomial.MvpolyPolyMatrix18
public import Proofs.MvPolynomial.MvpolyPolyRingHomEq7
public import Proofs.MvPolynomial.MvpolyPolySubmodule28
public import Proofs.MvPolynomial.MvpolyPolyMatrixEqZero3

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs5618

open MvPolynomial aux_sym_5167.V.aux_sym_7037 Fintype aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs5803

section h_step_1466
variable {ι α β : Type} [Fintype α] [Fintype β]

theorem eq_of_ring_hom_option_lem_3 {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') {m : ℕ} (ℓ : Fin m → β × α × α → ℤ)
    (ρ : ℕ) (θ : α → ι) (u : β → ι) (x : Option ι → S) (j : Fin m) :
    φ (aux_sym_4531 ℓ ρ θ u x j) = aux_sym_4531 ℓ ρ θ u (φ ∘ x) j := by
  simp [aux_sym_4531, aux_sym_3969, map_sum, map_mul, map_pow, map_intCast]

def mvpolyOptionDef_13 {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι) (u : β → ι) :
    Fin m → MvPolynomial (Option ι) ℤ :=
  aux_sym_4531 ℓ ρ θ u X

def mvpolyDef_269 {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι) (u : β → ι) : Fin m → MvPolynomial ι ℤ :=
  aux_sym_4531 ℓ ρ θ u fun o => o.elim 1 X

def aux_decl_643 {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι) (u : β → ι) (den : MvPolynomial ι ℤ)
    (Δ : MvPolynomial (Fin m) ℤ) : MvPolynomial ι ℤ :=
  den * aeval (mvpolyDef_269 ℓ ρ θ u) Δ

def aux_decl_544 {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι) (u : β → ι) (Y : MvPolynomial (Option ι) ℤ)
    (den : MvPolynomial ι ℤ) (P : Polynomial (MvPolynomial (Fin m) ℤ)) (d : ℕ) : MvPolynomial (Option ι) ℤ :=
  ∑ i ∈ Finset.range (d + 1), aeval (mvpolyOptionDef_13 ℓ ρ θ u) (P.coeff i) * Y ^ i * rename some den ^ (d - i)

theorem aeval_eq_of_option_lem_3 {A : Type} [CommRing A] {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι)
    (u : β → ι) (f : Option ι → A) (j : Fin m) : aeval f (mvpolyOptionDef_13 ℓ ρ θ u j) = aux_sym_4531 ℓ ρ θ u f j := by
  have h := eq_of_ring_hom_option_lem_3 (aeval (R := ℤ) f).toRingHom ℓ ρ θ u X j
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
  rw [mvpolyOptionDef_13, h]
  congr 1
  funext o
  simp

theorem aeval_of_mvpoly_lem_10 {A : Type} [CommRing A] {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι)
    (u : β → ι) (Y : MvPolynomial (Option ι) ℤ) (den : MvPolynomial ι ℤ) (P : Polynomial (MvPolynomial (Fin m) ℤ))
    {d : ℕ} (hd : P.natDegree ≤ d) (f : Option ι → A) (aux_sym_5721 : A)
    (hY : aeval f Y = aeval f (rename some den) * aux_sym_5721) :
    aeval f (aux_decl_544 ℓ ρ θ u Y den P d) =
      aeval f (rename some den) ^ d * P.eval₂ (aeval (aux_sym_4531 ℓ ρ θ u f)).toRingHom aux_sym_5721 := by
  rw [aux_decl_544, map_sum, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hd), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hc : aeval f (aeval (mvpolyOptionDef_13 ℓ ρ θ u) (P.coeff i)) = aeval (aux_sym_4531 ℓ ρ θ u f) (P.coeff i) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval,
      show (fun j => aeval f (mvpolyOptionDef_13 ℓ ρ θ u j)) = aux_sym_4531 ℓ ρ θ u f from funext (aeval_eq_of_option_lem_3 ℓ ρ θ u f)]
  simp only [map_mul, map_pow, hc, hY, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have hp : aeval f (rename some den) ^ d = aeval f (rename some den) ^ i * aeval f (rename some den) ^ (d - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hi']
  rw [hp]
  ring

theorem option_aeval_eq_zero_of_mvpoly_lem_2 {K L L' : Type} [Field K] [Field L] [Algebra K L] [CommRing L'] {w : ι → K} {T : L}
    (hT : Transcendental K T) {x : ι → L'} (hx : AuxNs3351 w x) {P : MvPolynomial (Option ι) ℤ}
    (hP : aeval (AuxNs5803.aux_sym_2772 T w) P = 0) : aeval (fun o : Option ι => o.elim 1 x) P = 0 := by
  set Q := optionEquivLeft ℤ ι P with hQ
  have h1 : aeval (AuxNs5803.aux_sym_2772 T w) P = Q.eval₂ (aeval (R := ℤ) fun i => algebraMap K L (w i)).toRingHom T :=
    AuxNs2876.AuxNs523.aeval_eval_eq_of_mvpoly_lem_73 _ T P
  have hq : Polynomial.aeval T (Q.map (aeval (R := ℤ) w).toRingHom) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← hP, h1]
    congr 1
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; simp
  have aux_sym_6647 := (transcendental_iff.mp hT) _ hq
  have hc : ∀ k, aeval x (Q.coeff k) = 0 := fun k => hx _ (by
    have := congrArg (fun p => Polynomial.coeff p k) aux_sym_6647
    simpa [Polynomial.coeff_map] using this)
  rw [AuxNs2876.AuxNs523.aeval_eval_eq_of_mvpoly_lem_73, Polynomial.eval₂_eq_sum_range]
  exact Finset.sum_eq_zero fun k _ => by simp [← hQ, hc k]


theorem aeval_eq_of_mvpoly_lem_61 {σ A : Type} [CommRing A] {P : MvPolynomial σ ℤ} {d : ℕ}
    (hP : P.IsHomogeneous d) (a : A) (z : σ → A) : aeval (fun j => a * z j) P = a ^ d * aeval z P := by
  classical
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw := hP (mem_support_iff.mp hm)
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum] at hw
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hw]
  ring

variable {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L] {s ρ n : ℕ} {w : ι → K} {θ : α → ι}
  {u : β → ι} {T : L}

theorem option_aeval_eq_lem {A : Type} [CommRing A] {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι)
    (u : β → ι) (x : ι → A) (j : Fin m) :
    aeval x (mvpolyDef_269 ℓ ρ θ u j) = aux_sym_4531 ℓ ρ θ u (fun o : Option ι => o.elim 1 x) j := by
  have h := eq_of_ring_hom_option_lem_3 (aeval (R := ℤ) x).toRingHom ℓ ρ θ u (fun o : Option ι => o.elim 1 X) j
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
  rw [mvpolyDef_269, h]
  congr 1
  funext o
  cases o <;> simp

theorem option_aeval_eq_of_mvpoly_lem_4 {A : Type} [CommRing A] {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι)
    (u : β → ι) (den : MvPolynomial ι ℤ) (Δ : MvPolynomial (Fin m) ℤ) (x : ι → A) :
    aeval x (aux_decl_643 ℓ ρ θ u den Δ) = aeval x den * aeval (aux_sym_4531 ℓ ρ θ u fun o : Option ι => o.elim 1 x) Δ := by
  rw [aux_decl_643, map_mul, ← AlgHom.comp_apply, MvPolynomial.comp_aeval,
    show (fun j => aeval x (mvpolyDef_269 ℓ ρ θ u j)) = aux_sym_4531 ℓ ρ θ u (fun o : Option ι => o.elim 1 x) from
      funext (option_aeval_eq_lem ℓ ρ θ u x)]

theorem alg_hom_option_eq_lem (C : AuxNs5803.Cone s ρ w θ u T n) (j : Fin (n + 2)) :
    auxDef_10969 C j = T * algebraMap K L (aux_sym_4531 C.ℓ ρ θ u (fun o : Option ι => o.elim 1 w) j) := by
  have h := eq_of_ring_hom_option_lem_3 (algebraMap K L) C.ℓ ρ θ u (fun o : Option ι => o.elim 1 w) j
  rw [h, auxDef_10969, aux_sym_4531, aux_sym_4531, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [aux_sym_3969, AuxNs5803.aux_sym_2772, Function.comp, Option.elim, map_one]
  ring

omit [CharZero L] in
theorem alg_hom_aeval_eq_of_mvpoly_lem_4 (den : MvPolynomial ι ℤ) :
    aeval (AuxNs5803.aux_sym_2772 T w) (rename some den) = algebraMap K L (aeval w den) := by
  rw [aeval_rename]
  exact aeval_algebraMap_apply L w den

theorem aeval_ne_zero_of_mvpoly_lem (C : AuxNs5803.Cone s ρ w θ u T n) {Δ : MvPolynomial (Fin (n + 2)) ℤ}
    (hΔ : Δ ≠ 0) : aeval (auxDef_10969 C) Δ ≠ 0 := by
  have h : aeval (auxDef_10969 C) Δ = aeval (R := ℚ) (auxDef_10969 C) (map (Int.castRingHom ℚ) Δ) := by
    rw [show (Int.castRingHom ℚ) = algebraMap ℤ ℚ from rfl, aeval_map_algebraMap]
  rw [h]
  intro h0
  apply hΔ
  have h1 : map (Int.castRingHom ℚ) Δ = 0 := C.indep.eq_zero_of_aeval_eq_zero _ h0
  exact MvPolynomial.map_injective _ (Int.castRingHom ℚ).injective_int (by rw [h1, map_zero])

theorem aeval_ne_zero_of_mvpoly_lem_14 (C : AuxNs5803.Cone s ρ w θ u T n) {Δ : MvPolynomial (Fin (n + 2)) ℤ}
    (hΔ : Δ ≠ 0) (hh : Δ.IsHomogeneous Δ.totalDegree) : aeval w (aux_decl_643 C.ℓ ρ θ u C.den Δ) ≠ 0 := by
  rw [option_aeval_eq_of_mvpoly_lem_4]
  refine mul_ne_zero C.ne_zero.2.2 fun h0 => aeval_ne_zero_of_mvpoly_lem C hΔ ?_
  rw [show auxDef_10969 C = fun j => T * algebraMap K L (aux_sym_4531 C.ℓ ρ θ u (fun o : Option ι => o.elim 1 w) j) from
    funext (alg_hom_option_eq_lem C), aeval_eq_of_mvpoly_lem_61 hh,
    show (fun j => algebraMap K L (aux_sym_4531 C.ℓ ρ θ u (fun o : Option ι => o.elim 1 w) j)) =
      algebraMap K L ∘ aux_sym_4531 C.ℓ ρ θ u (fun o : Option ι => o.elim 1 w) from rfl,
    aeval_algebraMap_apply, h0, map_zero, mul_zero]

theorem aeval_eval_ne_zero_of_mvpoly_lem (hT : Transcendental K T) (C : AuxNs5803.Cone s ρ w θ u T n)
    (Δ : MvPolynomial (Fin (n + 2)) ℤ) (num : Option ι → Polynomial (MvPolynomial (Fin (n + 2)) ℤ))
    (hnum : ∀ o, aux_sym_636 C (num o) = aeval (auxDef_10969 C) Δ * AuxNs5803.aux_sym_2772 T w o) (L' : Type) [Field L'] (x : ι → L')
    (hx : AuxNs3351 w x) (hoff : aeval x (aux_decl_643 C.ℓ ρ θ u C.den Δ) ≠ 0) :
    ∃ (t : Fin (n + 2) → L') (y : L'), aeval t Δ ≠ 0 ∧ C.F.eval₂ (aeval t).toRingHom y = 0 ∧
      ∀ o, (num o).eval₂ (aeval t).toRingHom y = aeval t Δ * o.elim 1 x := by
  set f : Option ι → L' := fun o => o.elim 1 x with hf
  rw [option_aeval_eq_of_mvpoly_lem_4] at hoff
  obtain ⟨aux_sym_6653, h_step_36501⟩ := mul_ne_zero_iff.mp hoff
  have hdx : aeval f (rename some C.den) = aeval x C.den := by rw [aeval_rename]; rfl
  have hY : aeval f C.Y = aeval f (rename some C.den) * (aeval f C.Y / aeval x C.den) := by
    rw [hdx, mul_div_cancel₀ _ aux_sym_6653]
  have h_step_44003 : aeval (AuxNs5803.aux_sym_2772 T w) C.Y = aeval (AuxNs5803.aux_sym_2772 T w) (rename some C.den) * C.y := by
    rw [alg_hom_aeval_eq_of_mvpoly_lem_4, C.aux_sym_2013.1]
  have aux_sym_5406 : aeval f (rename some C.den) ^ C.F.natDegree ≠ 0 := by rw [hdx]; exact pow_ne_zero _ aux_sym_6653
  refine ⟨aux_sym_4531 C.ℓ ρ θ u f, aeval f C.Y / aeval x C.den, h_step_36501, ?_, fun o => ?_⟩
  · have hL := aeval_of_mvpoly_lem_10 C.ℓ ρ θ u C.Y C.den C.F le_rfl (AuxNs5803.aux_sym_2772 T w) C.y h_step_44003
    have hF : aux_sym_636 C C.F = 0 := (C.minimal C.F).mpr dvd_rfl
    rw [show C.F.eval₂ (aeval (aux_sym_4531 C.ℓ ρ θ u (AuxNs5803.aux_sym_2772 T w))).toRingHom C.y = aux_sym_636 C C.F from rfl, hF,
      mul_zero] at hL
    have h1 := option_aeval_eq_zero_of_mvpoly_lem_2 hT hx hL
    rw [aeval_of_mvpoly_lem_10 C.ℓ ρ θ u C.Y C.den C.F le_rfl f _ hY] at h1
    exact (mul_eq_zero.mp h1).resolve_left aux_sym_5406
  · set d := (num o).natDegree
    have h_step_39194 : ∀ g : Option ι → L', aeval g (aeval (mvpolyOptionDef_13 C.ℓ ρ θ u) Δ) = aeval (aux_sym_4531 C.ℓ ρ θ u g) Δ :=
      fun g => by
        rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval,
          show (fun j => aeval g (mvpolyOptionDef_13 C.ℓ ρ θ u j)) = aux_sym_4531 C.ℓ ρ θ u g from funext (aeval_eq_of_option_lem_3 _ ρ θ u g)]
    have h_step_39509 : aeval (AuxNs5803.aux_sym_2772 T w) (aeval (mvpolyOptionDef_13 C.ℓ ρ θ u) Δ) = aeval (auxDef_10969 C) Δ := by
      rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval,
        show (fun j => aeval (AuxNs5803.aux_sym_2772 T w) (mvpolyOptionDef_13 C.ℓ ρ θ u j)) = auxDef_10969 C from
          funext (aeval_eq_of_option_lem_3 _ ρ θ u (AuxNs5803.aux_sym_2772 T w))]
    have hL : aeval (AuxNs5803.aux_sym_2772 T w) (aux_decl_544 C.ℓ ρ θ u C.Y C.den (num o) d -
        aeval (mvpolyOptionDef_13 C.ℓ ρ θ u) Δ * X o * rename some C.den ^ d) = 0 := by
      rw [map_sub, aeval_of_mvpoly_lem_10 C.ℓ ρ θ u C.Y C.den (num o) le_rfl (AuxNs5803.aux_sym_2772 T w) C.y h_step_44003,
        show (num o).eval₂ (aeval (aux_sym_4531 C.ℓ ρ θ u (AuxNs5803.aux_sym_2772 T w))).toRingHom C.y = aux_sym_636 C (num o) from rfl,
        hnum o, map_mul, map_mul, map_pow, h_step_39509, aeval_X]
      ring
    have h1 := option_aeval_eq_zero_of_mvpoly_lem_2 hT hx hL
    rw [map_sub, aeval_of_mvpoly_lem_10 C.ℓ ρ θ u C.Y C.den (num o) le_rfl f _ hY, map_mul, map_mul, map_pow,
      h_step_39194, aeval_X, sub_eq_zero] at h1
    have hp : aeval f (rename some C.den) ^ d ≠ 0 := by rw [hdx]; exact pow_ne_zero _ aux_sym_6653
    have h2 : aeval f (rename some C.den) ^ d * (num o).eval₂ (aeval (aux_sym_4531 C.ℓ ρ θ u f)).toRingHom
        (aeval f C.Y / aeval x C.den) = aeval f (rename some C.den) ^ d * (aeval (aux_sym_4531 C.ℓ ρ θ u f) Δ * f o) := by
      rw [h1]; ring
    exact mul_left_cancel₀ hp h2

end h_step_1466


section AuxNs5739
open AuxNs2876.AuxNs523

theorem aux_lem_7283 {σ : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : g ≤ g')
    (hq : AuxNs4315 g q) : AuxNs4315 g' q :=
  ⟨hq.1.trans h, fun k => aux_lem_27466 h (hq.2 k)⟩

theorem aux_lem_15297 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} {q : Polynomial (MvPolynomial σ ℤ)}
    (hP : aux_sym_388 g P) (hq : AuxNs4315 g' q) : AuxNs4315 (g + g') (Polynomial.C P * q) :=
  ⟨(Polynomial.natDegree_C_mul_le _ _).trans (hq.1.trans (Nat.le_add_left _ _)), fun k => by
    rw [Polynomial.coeff_C_mul]; exact aux_lem_8754 hP (hq.2 k)⟩

theorem mvpoly_option_lem_2 {ι : Type} (o : Option ι) :
    aux_sym_388 1 ((fun o : Option ι => o.elim (1 : MvPolynomial ι ℤ) X) o) := by
  cases o with
  | none => exact (by simpa using (mvpoly_lem_66 (σ := ι) (g := 1) 1 (by norm_num)))
  | some i => exact mvpoly_lem_226 i

theorem finset_card_lem_5 {ι α β : Type} [Fintype α] [Fintype β] {m s : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ)
    (θ : α → ι) (u : β → ι) (hℓ : ∀ j q, (ℓ j q).natAbs ≤ s) (j : Fin m) :
    aux_sym_388 (s + (1 + 1 + ρ * 1 + 1) + (Finset.univ : Finset (β × α × α)).card) (mvpolyDef_269 ℓ ρ θ u j) := by
  have h_step_12338 : ∀ q ∈ (Finset.univ : Finset (β × α × α)), aux_sym_388 (s + (1 + 1 + ρ * 1 + 1))
      (((ℓ j q : ℤ) : MvPolynomial ι ℤ) * aux_sym_3969 ρ θ u (fun o : Option ι => o.elim 1 X) q) := fun q _ => by
    have hC : aux_sym_388 s (((ℓ j q : ℤ) : MvPolynomial ι ℤ)) := by
      have := mvpoly_lem_66 (σ := ι) (ℓ j q) ((hℓ j q).trans (Nat.lt_two_pow_self).le)
      simpa using this
    exact aux_lem_8754 hC (aux_lem_8754 (aux_lem_8754 (aux_lem_8754 (mvpoly_option_lem_2 none)
      (mvpoly_option_lem_2 _)) (aux_lem_9332 (mvpoly_option_lem_2 _) ρ)) (mvpoly_option_lem_2 _))
  exact ((aux_lem_31905 ι (β × α × α) _ 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ _ h_step_12338).1

theorem aux_lem_19060 (hW : AuxNs175) (hI : AuxNs268) (hL : AuxNs4832) (hV : AuxNs350) : AuxNs5618 := by
  intro G hG hT E s ρ n ι α β γ L _ _ _ _ _ _ w θ u v X hw hcard hu aux_sym_6589 hX C
  obtain ⟨D₁, N, aux_sym_1281, eqn, base, product, rel, h_step_28481, h_step_41229, hh₁, hsep, h_step_32307, hbase, aux_sym_8200, aux_sym_5102, hrel, hclosed⟩ :=
    hI hW G hG hT E s ρ n ι α β L w θ u X hw hcard hX C
  obtain ⟨D₂, num, hb₂, hnb, h_step_1551, hh₂, h_step_13461, hnum⟩ := hL hW G hG hT E s ρ n ι α β L w θ u X hw hcard hX C
  obtain ⟨i, hi⟩ : ∃ i, w (u i) ≠ 0 := by
    by_contra h; exact hu (funext fun i => not_not.mp fun aux_sym_8036 => h ⟨i, aux_sym_8036⟩)
  obtain ⟨j, hj⟩ : ∃ j, w (v j) ≠ 0 := by
    by_contra h; exact aux_sym_6589 (funext fun j => not_not.mp fun aux_sym_8036 => h ⟨j, aux_sym_8036⟩)
  obtain ⟨D₃, p, h_step_49465, hpb, h_step_2732, h_step_33235, hp⟩ := hV hW G hG hT E s (G^[2000] s) ρ n ι α β L w θ u X hw hcard
    (hG.aux_sym_582 _ _) hX C D₂ num hb₂ hnb h_step_1551 hh₂ h_step_13461 hnum (u i) (v j) hi hj
  have hle : ∀ {a b : ℕ}, a ≤ b → G^[a] s ≤ G^[b] s := fun h => hG.aux_sym_3857 h le_rfl
  have aux_sym_4074 : G^[2000] (G^[2000] s) = G^[4000] s := by rw [← Function.iterate_add_apply]
  rw [aux_sym_4074] at h_step_49465 hpb
  have hS : ∀ {x : ℕ}, x ≤ G^[4007] s → x ≤ G^[99 ^ 2] s := fun h => hG.up h (by norm_num)
  have hsB : s ≤ G^[4000] s := hG.aux_sym_582 _ _
  have h_step_42846 : ρ ≤ G^[4000] s := le_trans (by omega) hsB
  have h_step_54163 : card α ≤ G^[4000] s := le_trans (by omega) hsB
  have h_step_47962 : card β ≤ G^[4000] s := le_trans (by omega) hsB
  have h3 : 3 ≤ G^[4001] s := le_trans (by norm_num) ((hG.aux_le_lem_4309 s).trans (hle (by norm_num)))
  have h1B : G^[2000] s ≤ G^[4000] s := hle (by norm_num)
  have hs1 : G^[2000] s ≤ G^[4007] s := hle (by norm_num)
  have h2B : G^[2000] s + G^[4000] s + G^[2000] s ≤ G^[4002] s :=
    hG.aux_sym_266 (hG.up (hG.aux_sym_266 h1B le_rfl) le_rfl) (hG.up h1B (by norm_num))
  have h_step_27241 : G^[2000] s + G^[2000] s + G^[4000] s ≤ G^[4002] s :=
    hG.aux_sym_266 (hG.up (hG.aux_sym_266 h1B h1B) le_rfl) (hG.up le_rfl (by norm_num))
  have hc : (Finset.univ : Finset (β × α × α)).card ≤ G^[4002] s := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod]
    exact hG.aux_sym_351 (hG.up h_step_47962 (by norm_num)) (hG.aux_sym_351 h_step_54163 h_step_54163)
  have aux_sym_3576 : s + (1 + 1 + ρ * 1 + 1) + (Finset.univ : Finset (β × α × α)).card ≤ G^[4003] s := by
    have e : s + ρ + 3 ≤ G^[4002] s := hG.aux_sym_266 (hG.aux_sym_266 hsB h_step_42846) h3
    have e' : s + (1 + 1 + ρ * 1 + 1) ≤ G^[4002] s := by omega
    exact hG.aux_sym_266 e' hc
  set Δ := D₁ * D₂ * D₃ with hΔ
  set t := auxDef_10969 C with ht
  have h_step_36501 : Δ ≠ 0 := mul_ne_zero (mul_ne_zero h_step_41229 h_step_1551) h_step_2732
  have aux_sym_8921 : Δ.totalDegree = D₁.totalDegree + D₂.totalDegree + D₃.totalDegree :=
    ((hh₁.mul hh₂).mul h_step_33235).totalDegree h_step_36501
  have h_step_37298 : Δ.IsHomogeneous Δ.totalDegree := by rw [aux_sym_8921]; exact (hh₁.mul hh₂).mul h_step_33235
  have ht₁ : aeval t D₁ ≠ 0 := aeval_ne_zero_of_mvpoly_lem C h_step_41229
  have ht₂ : aeval t D₂ ≠ 0 := aeval_ne_zero_of_mvpoly_lem C h_step_1551
  have ht₃ : aeval t D₃ ≠ 0 := aeval_ne_zero_of_mvpoly_lem C h_step_2732
  have aux_sym_1515 : ∀ k, (Polynomial.C (D₂ * D₃) * aux_sym_1281 k).eval₂ (aeval t).toRingHom C.y / aeval t Δ =
      aux_sym_636 C (aux_sym_1281 k) / aeval t D₁ := fun k => by
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]
    change aeval t (D₂ * D₃) * aux_sym_636 C (aux_sym_1281 k) / aeval t (D₁ * D₂ * D₃) = _
    simp only [map_mul]
    field_simp
  have h_step_45989 : ∀ o, aux_sym_636 C (Polynomial.C (D₁ * D₃) * num o) = aeval t Δ * AuxNs5803.aux_sym_2772 X w o := fun o => by
    change (Polynomial.C (D₁ * D₃) * num o).eval₂ (aeval t).toRingHom C.y = _
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]
    change aeval t (D₁ * D₃) * aux_sym_636 C (num o) = _
    rw [hnum o]
    simp only [hΔ, map_mul]
    ring
  have h_step_16549 : aux_sym_388 (s + ((G^[2000] s + G^[2000] s + G^[4000] s) + (G^[2000] s + G^[2000] s + G^[4000] s) *
      (s + (1 + 1 + ρ * 1 + 1) + (Finset.univ : Finset (β × α × α)).card))) (aux_decl_643 C.ℓ ρ θ u C.den Δ) :=
    aux_lem_8754 C.size.2.2.2.2 ((aux_lem_31905 (Fin (n + 2)) ι _ _ Δ Δ).2.2.2.2.2.2.2.2.2.2.2.1
      (aux_lem_8754 (aux_lem_8754 h_step_28481.1 hb₂) h_step_49465) _ (finset_card_lem_5 C.ℓ ρ θ u C.size.2.2.1))
  have h_step_10344 : s + ((G^[2000] s + G^[2000] s + G^[4000] s) + (G^[2000] s + G^[2000] s + G^[4000] s) *
      (s + (1 + 1 + ρ * 1 + 1) + (Finset.univ : Finset (β × α × α)).card)) ≤ G^[4007] s := by
    have e1 := hG.aux_sym_351 (hG.up h_step_27241 (by norm_num)) aux_sym_3576
    have e2 := hG.aux_sym_266 (hG.up h_step_27241 (by norm_num)) e1
    have aux_sym_7858 := hG.aux_sym_266 (hG.up hsB (by norm_num)) e2
    exact hG.up aux_sym_7858 (by norm_num)
  refine ⟨⟨C.wt, C.F, Δ, fun o => Polynomial.C (D₁ * D₃) * num o, C.ℓ, C.lead, N,
    fun k => Polynomial.C (D₂ * D₃) * aux_sym_1281 k, eqn, base, product, rel, aux_decl_643 C.ℓ ρ θ u C.den Δ, C.y,
    ?_, ⟨C.ne_zero.1, C.ne_zero.2.1, h_step_36501, aeval_ne_zero_of_mvpoly_lem_14 C h_step_36501 h_step_37298⟩, ⟨C.monic, h_step_32307⟩, ?_, ?_, C.indep,
    C.minimal, h_step_45989, ?_, ?_, ?_, ?_, ?_, fun L' _ x hx hoff => aeval_eval_ne_zero_of_mvpoly_lem hX C Δ _ h_step_45989 L' x hx hoff⟩⟩
  · have hsS : s ≤ G^[99 ^ 2] s := hG.aux_sym_582 _ _
    refine ⟨C.size.1.trans hsS, aux_lem_7283 hsS C.size.2.1,
      aux_lem_27466 (hS (h_step_27241.trans (hle (by norm_num)))) (aux_lem_8754 (aux_lem_8754 h_step_28481.1 hb₂) h_step_49465),
      fun o => aux_lem_7283 (hS (h2B.trans (hle (by norm_num))))
        (aux_lem_15297 (aux_lem_8754 h_step_28481.1 h_step_49465) (hnb o)),
      fun j q => (C.size.2.2.1 j q).trans hsS,
      aux_lem_27466 (hS h_step_10344) h_step_16549, h_step_28481.2.1.trans (hS hs1),
      fun k => ⟨aux_lem_7283 (hS (h2B.trans (hle (by norm_num))))
        (aux_lem_15297 (aux_lem_8754 hb₂ h_step_49465) (h_step_28481.2.2.1 k).1),
        aux_lem_7283 (hS hs1) (h_step_28481.2.2.1 k).2⟩,
      fun k => aux_lem_27466 (hS hs1) (h_step_28481.2.2.2.1 k), fun k hk => h_step_28481.2.2.2.2 k (le_trans (hS hs1) hk)⟩
  · refine ⟨h_step_37298, C.homogeneous, fun o k => ?_⟩
    simp only [Polynomial.coeff_C_mul]
    rcases h_step_13461 o k with h | ⟨d, hd, h_step_3438⟩
    · left; rw [h, mul_zero]
    · right
      refine ⟨D₁.totalDegree + D₃.totalDegree + d, ?_, (hh₁.mul h_step_33235).mul h_step_3438⟩
      rw [aux_sym_8921]
      generalize k * C.wt = a at hd ⊢
      omega
  · change Polynomial.C (D₁ * D₂ * D₃) ∈ _
    rw [mul_assoc, Polynomial.C_mul]
    exact Ideal.mul_mem_right _ _ hsep
  · refine ⟨i, j, Polynomial.C (D₁ * D₂) * p, 1, ?_⟩
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, pow_one]
    change aeval t (D₁ * D₂) * aux_sym_636 C p * _ = aeval t (D₁ * D₂ * D₃)
    rw [mul_assoc, hp, map_mul (aeval t) (D₁ * D₂) D₃]
  · refine ⟨fun k => ?_, fun q => ?_⟩
    · change (Polynomial.C (D₂ * D₃) * aux_sym_1281 (base k)).eval₂ (aeval t).toRingHom C.y = aeval t Δ * t k
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]
      change aeval t (D₂ * D₃) * aux_sym_636 C (aux_sym_1281 (base k)) = _
      rw [hbase k]
      simp only [hΔ, map_mul]
      ring
    · change (Polynomial.C (D₂ * D₃) * aux_sym_1281 (product q)).eval₂ (aeval t).toRingHom C.y = aeval t Δ * _
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]
      change aeval t (D₂ * D₃) * aux_sym_636 C (aux_sym_1281 (product q)) = _
      rw [aux_sym_8200 q]
      simp only [hΔ, map_mul]
      ring
  · intro k
    have h := aux_sym_5102 k
    rw [← aux_sym_1515 k] at h
    exact h
  · have h := hrel
    rw [← funext aux_sym_1515] at h
    exact h
  · have h := hclosed
    rw [← funext aux_sym_1515] at h
    exact h

end AuxNs5739

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs5618
