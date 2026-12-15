import Proofs.WittSubspace.WittSubspaceWeightsNs12EvaluationPrime202
import Proofs.WittSubspace.WittSubspaceWeightsNs12WittSubspaceWitt

noncomputable section

namespace ExplicitBounds.WittSubspaceWeightsNs12
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section h_step_hyp_6974
variable {p : ℕ} [Fact p.Prime]

def wittDef_96 {S : Type} [CommRing S] (Φ : WittJetPolynomials.FilteredRingGrading S) (m : ℕ) : WittJetPolynomials.FilteredRingGrading (WittVector p S) where
  F γ := { carrier := {a | WittJetPolynomials.LinearRecurrenceNs54 Φ γ m a}
           zero_mem' := WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem_20
           add_mem' := fun ha hb => WittJetPolynomials.LinearRecurrenceNs54.add ha hb
           neg_mem' := fun ha => WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem_14 ha }
  one := WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem
  mul := fun ha hb => WittJetPolynomials.LinearRecurrenceNs54.mul ha hb

theorem mono_prop_lem_6 {S : Type} [CommRing S] {Φ : WittJetPolynomials.FilteredRingGrading S} (hΦ : Monotone Φ.F) (m : ℕ) :
    Monotone (wittDef_96 (p := p) Φ m).F := fun _ _ h _ ha => WittJetPolynomials.LinearRecurrenceNs54.mono hΦ ha h

def wittSubspaceDef_158 (p : ℕ) (S : Type) [CommRing S] (κ : Type) (n : ℕ) : WittJetPolynomials.FilteredRingGrading (CoreArithmeticNs16 S fun _ : κ => n) :=
  WittJetPolynomials.mvpolyPolyDef_300 S fun v => -primeDef_202 p v

omit [Fact p.Prime] in
private theorem witt_subspace_eq_lem_210 {ι : Type} {dep : ι → ℕ} (a : CombinatoricsGraphNs4 dep) :
    Finsupp.weight (fun v : ConvexMeasureNs106 dep => -primeDef_202 p v) a = -Finsupp.weight (primeDef_202 p) a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_neg, Finset.sum_neg_distrib]

omit [Fact p.Prime] in
theorem witt_subspace_mem_lem_132 {S κ : Type} [CommRing S] {n : ℕ} (P : CoreArithmeticNs16 S fun _ : κ => n) :
    P ∈ (wittSubspaceDef_158 p S κ n).F 0 := by
  refine WittJetPolynomials.supp_iff_of_mvpoly_poly_lem_8.2 fun a _ => ?_
  rw [witt_subspace_eq_lem_210, neg_nonpos]
  exact polynomial_rings_le_lem_840 a

theorem witt_subspace_mem_lem_386 {S κ : Type} [CommRing S] [Finite κ] {m j : ℕ}
    {P : CoreArithmeticNs16 S fun _ : κ => m + 1} (h : P ∈ IsSubmoduleAbsLePred4 p (fun _ : κ => m + 1) S 1 ((p : ℝ) ^ j / p ^ m)) :
    P ∈ (wittSubspaceDef_158 p S κ (m + 1)).F (-1 * (p : ℤ) ^ j) := by
  refine WittJetPolynomials.supp_iff_of_mvpoly_poly_lem_8.2 fun a ha => ?_
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h1 : (p : ℝ) ^ j / p ^ m ≤ deg_ne_lem p 1 a :=
    (mem_restrictSupport_iff _).1 h (Finset.mem_coe.2 ha)
  have h2 : (p : ℝ) ^ j * p ≤ p * Finsupp.weight (primeDef_202 p) a := by
    rw [← witt_subspace_eq_of_prime_lem_90]
    calc (p : ℝ) ^ j * p = p ^ j / p ^ m * p ^ (m + 1) := by field_simp; ring
      _ ≤ deg_ne_lem p 1 a * p ^ (m + 1) := by gcongr
  have h3 : (p : ℝ) ^ j ≤ Finsupp.weight (primeDef_202 p) a :=
    le_of_mul_le_mul_left (by linarith) hp
  have h4 : (p : ℤ) ^ j ≤ Finsupp.weight (primeDef_202 p) a := by exact_mod_cast h3
  rw [witt_subspace_eq_lem_210]
  linarith

omit [Fact p.Prime] in
theorem coeff_mem_lem_70 {S κ : Type} [CommRing S] {m j : ℕ} (i : κ) (hj : j ≤ m) :
    (threeSiteGhzOrWittVar p (fun _ : κ => m + 1) S i).coeff j ∈ (wittSubspaceDef_158 p S κ (m + 1)).F (-1 * (p : ℤ) ^ j) := by
  have h : (threeSiteGhzOrWittVar p (fun _ : κ => m + 1) S i).coeff j = X ⟨(i, j), Nat.lt_succ_of_le hj⟩ := by
    simp [threeSiteGhzOrWittVar, hj]
  rw [h]
  simpa [primeDef_202, wittSubspaceDef_158] using
    WittJetPolynomials.polynomial_rings_mem_lem_580 (R := S) (fun v : ConvexMeasureNs106 (fun _ : κ => m + 1) => -primeDef_202 p v)
      ⟨(i, j), Nat.lt_succ_of_le hj⟩

theorem witt_coeff_eq_lem_18 {S A κ : Type} [CommRing S] [CommRing A] {m : ℕ} (g : S →+* A)
    (ε : κ → WittVector p A) (i : κ) :
    WittVector.truncate (m + 1)
        (WittVector.map (eval₂Hom g fun x : ConvexMeasureNs106 (fun _ : κ => m + 1) => (ε x.1.1).coeff x.1.2)
          (threeSiteGhzOrWittVar p (fun _ : κ => m + 1) S i)) = WittVector.truncate (m + 1) (ε i) := by
  refine WittJetPolynomials.witt_coeff_iff_lem_8.2 fun j hj => ?_
  have h : (threeSiteGhzOrWittVar p (fun _ : κ => m + 1) S i).coeff j = X ⟨(i, j), Nat.lt_succ_of_le hj⟩ := by
    simp [threeSiteGhzOrWittVar, hj]
  rw [WittVector.map_coeff, h]
  exact eval₂Hom_X' _ _ _

theorem coeff_prop_lem_26 {A κ K : Type} [CommRing A] [Field K] [Algebra K A] [Finite κ]
    {m t : ℕ} (ε : ArtinGaloisNs1088 p κ A)
    (hε : ∀ J : CombinatoricsGraphNs4 fun _ : κ => m + 1, (t : ℝ) ≤ deg_ne_lem p 1 J → ev K _ ε (monomial J 1) = 0)
    (x : ConvexMeasureNs106 (fun _ : κ => m + 1)) : IsNilpotent ((ε x.1.1).coeff x.1.2) := by
  refine ⟨t * p ^ (m + 1), ?_⟩
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have IsPolyCoeffNatDegLePred6 : (t : ℝ) ≤ deg_ne_lem p 1 (Finsupp.single x (t * p ^ (m + 1))) := by
    have h := witt_subspace_eq_of_prime_lem_90 (p := p) (m + 1) (Finsupp.single x (t * p ^ (m + 1)))
    rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp), nsmul_eq_mul, primeDef_202] at h
    push_cast at h
    have hd : deg_ne_lem p 1 (Finsupp.single x (t * p ^ (m + 1))) = t * (p * p ^ x.1.2) := by
      apply mul_right_cancel₀ (pow_pos (by linarith : (0 : ℝ) < p) (m + 1)).ne'
      rw [h]; ring
    rw [hd]
    exact le_mul_of_one_le_right t.cast_nonneg
      (one_le_mul_of_one_le_of_one_le hp1 (one_le_pow₀ hp1))
  have h0 := hε _ IsPolyCoeffNatDegLePred6
  simp only [ev, aeval_monomial, map_one, one_mul] at h0
  rwa [Finsupp.prod_single_index (by simp)] at h0

end h_step_hyp_6974

def IsMvpolyPolyMonoMemPred {σ : Type} (a : Polynomial (MvPolynomial σ ℤ)) : ℕ :=
  a.support.sup fun k => (a.coeff k).totalDegree + k

def mvpolyPolyIdealDef_188 (ν κ A : Type) [CommRing A] [Fintype ν] : Ideal (MvPolynomial (ν ⊕ κ) A) where
  carrier := {P | ∀ a ∈ P.support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l)}
  zero_mem' := by simp
  add_mem' := fun {P Q} hP hQ a ha => by
    classical
    rcases Finset.mem_union.mp (support_add ha) with h | h
    exacts [hP a h, hQ a h]
  smul_mem' := fun c {P} hP a ha => by
    classical
    rw [smul_eq_mul] at ha
    obtain ⟨d, -, e, he, rfl⟩ := Finset.mem_add.mp (support_mul c P ha)
    rcases hP e he with ⟨k, hk⟩ | h
    · exact .inl ⟨k, by simp only [Finsupp.add_apply]; omega⟩
    · exact .inr (h.trans (Finset.sum_le_sum fun l _ => by simp))

def idealDef_30 {R : Type} [CommRing R] (𝔉 : WittJetPolynomials.FilteredRingGrading R) (htop : ∀ a, a ∈ 𝔉.F 0) (x : ℤ) : Ideal R where
  carrier := 𝔉.F x
  zero_mem' := zero_mem _
  add_mem' := add_mem
  smul_mem' := fun c a ha => by simpa using 𝔉.mul (htop c) ha

section evaluation
variable {γ ι B B' : Type} [CommRing B] [CommRing B']

theorem deriv_sum_eq_of_mvpoly_poly_lem_70 (g : B →+* B') (c : γ → B) (x : ι → B) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    g (mvpolyPolyDef_56 c x Q) = mvpolyPolyDef_56 (g ∘ c) (g ∘ x) Q := by
  change (g.comp (eval₂Hom (Int.castRingHom B) (Sum.elim c x))) Q = _
  rw [comp_eval₂Hom, RingHom.ext_int (g.comp (Int.castRingHom B)) (Int.castRingHom B')]
  have : (fun i => g (Sum.elim c x i)) = Sum.elim (g ∘ c) (g ∘ x) :=
    funext fun i => by cases i <;> rfl
  rw [this]
  rfl

theorem poly_deriv_eq_of_mvpoly_lem_32 (g : B →+* B') (c : γ → B) (x : ι → B) (Θ : B)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    g (mvpolyPolyDef_1012 c x Θ a) = mvpolyPolyDef_1012 (g ∘ c) (g ∘ x) (g Θ) a := by
  rw [mvpolyPolyDef_1012, Polynomial.hom_eval₂, mvpolyPolyDef_1012]
  congr 1
  exact RingHom.ext fun Q => deriv_sum_eq_of_mvpoly_poly_lem_70 g c x Q

private theorem tot_deg_mem_of_mvpoly_poly_lem_8 (𝔉 : WittJetPolynomials.FilteredRingGrading B) (h_step_hyp_54000 : Monotone 𝔉.F) {c : γ → B} {x : ι → B}
    (hc : ∀ g, c g ∈ 𝔉.F 1) (hx : ∀ i, x i ∈ 𝔉.F 1) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    mvpolyPolyDef_56 c x Q ∈ 𝔉.F Q.totalDegree := by
  rw [mvpolyPolyDef_56, coe_eval₂Hom, eval₂_eq]
  refine sum_mem fun a ha => ?_
  have core_arithmetic_eq_lem_15176 : ∀ v, Sum.elim c x v ∈ 𝔉.F 1 := fun v => by cases v <;> simp [hc, hx]
  have h := 𝔉.mul (WittJetPolynomials.FilteredRingGrading.combinatorics_graph_eq_lem_22 𝔉 (Q.coeff a))
    (WittJetPolynomials.FilteredRingGrading.sum_prod_mem_of_mvpoly_poly_lem 𝔉 fun i (_ : i ∈ a.support) => WittJetPolynomials.FilteredRingGrading.pow 𝔉 (core_arithmetic_eq_lem_15176 i) (a i))
  refine h_step_hyp_54000 ?_ (by simpa using h)
  have := le_totalDegree ha
  rw [Finsupp.sum] at this
  exact_mod_cast this

private theorem witt_subspace_mem_of_mvpoly_poly_lem_10 (𝔉 : WittJetPolynomials.FilteredRingGrading B) (h_step_hyp_54000 : Monotone 𝔉.F) {c : γ → B} {x : ι → B} {Θ : B}
    (hc : ∀ g, c g ∈ 𝔉.F 1) (hx : ∀ i, x i ∈ 𝔉.F 1) (hΘ : Θ ∈ 𝔉.F 1)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    mvpolyPolyDef_1012 c x Θ a ∈ 𝔉.F (IsMvpolyPolyMonoMemPred a) := by
  rw [mvpolyPolyDef_1012, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine sum_mem fun k hk => h_step_hyp_54000 ?_ (𝔉.mul (tot_deg_mem_of_mvpoly_poly_lem_8 𝔉 h_step_hyp_54000 hc hx (a.coeff k))
    (by simpa using WittJetPolynomials.FilteredRingGrading.pow 𝔉 hΘ k))
  exact_mod_cast Finset.le_sup (f := fun k => (a.coeff k).totalDegree + k) hk

private theorem witt_subspace_mem_of_mvpoly_poly_lem_64 (I : Ideal B) (c : γ → B) {x x' : ι → B} (hx : ∀ i, x i - x' i ∈ I)
    (Q : MvPolynomial (γ ⊕ ι) ℤ) : mvpolyPolyDef_56 c x Q - mvpolyPolyDef_56 c x' Q ∈ I := by
  have h : Ideal.Quotient.mk I ∘ x = Ideal.Quotient.mk I ∘ x' :=
    funext fun i => Ideal.Quotient.eq.2 (hx i)
  rw [← Ideal.Quotient.eq, deriv_sum_eq_of_mvpoly_poly_lem_70, deriv_sum_eq_of_mvpoly_poly_lem_70, h]

private theorem witt_subspace_mem_of_mvpoly_poly_lem_48 (I : Ideal B) (c : γ → B) {x x' : ι → B} {Θ witt_fld : B}
    (hx : ∀ i, x i - x' i ∈ I) (hΘ : Θ - witt_fld ∈ I) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    mvpolyPolyDef_1012 c x Θ a - mvpolyPolyDef_1012 c x' witt_fld a ∈ I := by
  have h : Ideal.Quotient.mk I ∘ x = Ideal.Quotient.mk I ∘ x' :=
    funext fun i => Ideal.Quotient.eq.2 (hx i)
  rw [← Ideal.Quotient.eq, poly_deriv_eq_of_mvpoly_lem_32, poly_deriv_eq_of_mvpoly_lem_32, h, Ideal.Quotient.eq.2 hΘ]

private theorem mvpoly_poly_supp_mem_lem_112 {ν κ A : Type} [CommRing A] [Fintype ν] (k : κ) :
    (X (.inr k) : MvPolynomial (ν ⊕ κ) A) ∈ mvpolyPolyIdealDef_188 ν κ A := by
  classical
  intro a ha
  rw [mem_support_iff, coeff_X] at ha
  split_ifs at ha with h
  · exact .inl ⟨k, by simp [← h]⟩
  · exact absurd rfl ha

private theorem mvpoly_poly_supp_mem_lem_10 {ν κ A : Type} [CommRing A] [Fintype ν] (u : ν) :
    (X (.inl u) : MvPolynomial (ν ⊕ κ) A) ^ 2 ∈ mvpolyPolyIdealDef_188 ν κ A := by
  classical
  intro a ha
  rw [X_pow_eq_monomial, mem_support_iff, coeff_monomial] at ha
  split_ifs at ha with h
  · subst h
    refine .inr ?_
    calc 2 = (Finsupp.single (Sum.inl u : ν ⊕ κ) 2) (.inl u) := by simp
      _ ≤ ∑ l, (Finsupp.single (Sum.inl u : ν ⊕ κ) 2) (.inl l) :=
        Finset.single_le_sum (f := fun l => (Finsupp.single (Sum.inl u : ν ⊕ κ) 2) (.inl l))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
  · exact absurd rfl ha

private theorem poly_deriv_mem_of_mvpoly_lem_4 {ν κ A : Type} [CommRing A] [Fintype ν] (u : ν)
    (c : γ → MvPolynomial (ν ⊕ κ) A) (x : ι → MvPolynomial (ν ⊕ κ) A)
    (Θ : MvPolynomial (ν ⊕ κ) A) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    mvpolyPolyDef_1012 c x (Θ + X (.inl u)) a - mvpolyPolyDef_1012 c x Θ a -
      mvpolyPolyDef_1012 c x Θ (Polynomial.derivative a) * X (.inl u) ∈ mvpolyPolyIdealDef_188 ν κ A := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have hy : Ideal.Quotient.mk (mvpolyPolyIdealDef_188 ν κ A) (X (.inl u)) ^ 2 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact mvpoly_poly_supp_mem_lem_10 u
  rw [map_sub, map_sub, map_mul, poly_deriv_eq_of_mvpoly_lem_32, poly_deriv_eq_of_mvpoly_lem_32, poly_deriv_eq_of_mvpoly_lem_32, map_add]
  simp only [mvpolyPolyDef_1012, ← Polynomial.eval_map]
  rw [Polynomial.eval_add_of_sq_eq_zero _ _ _ hy, Polynomial.derivative_map]
  ring

end evaluation

section equations
variable {γ Φ B : Type} {s : ℕ} (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ B)

def polyDerivTotDegDef : ℕ :=
  max (1 + max (IsMvpolyPolyMonoMemPred 𝓜.W) (IsMvpolyPolyMonoMemPred (Polynomial.derivative 𝓜.W)))
    (2 + 𝓜.dl.totalDegree)

def mvpolyPolyDef_408 [Fintype Φ] : ℕ :=
  Finset.univ.sup (fun f => IsMvpolyPolyMonoMemPred (𝓜.el f)) + 2 + 2 * polyDerivTotDegDef 𝓜

variable {S : Type} [CommRing S]

def mvpolyPolyDerivDef_14 (c : γ → S) (T : Fin s → S) (Θ abs_ne_zero_lem_124 : S) : MvPolynomial (Unit ⊕ Fin s) S :=
  -C abs_ne_zero_lem_124 * (mvpolyPolyDef_1012 (C ∘ c) (fun i => C (T i) + X (.inr i)) (C Θ + X (.inl ())) 𝓜.W -
    mvpolyPolyDef_1012 (C ∘ c) (C ∘ T) (C Θ) 𝓜.W -
    mvpolyPolyDef_1012 (C ∘ c) (C ∘ T) (C Θ) (Polynomial.derivative 𝓜.W) * X (.inl ()))

def mvpolyPolyDef_930 (c : γ → S) (T : Fin s → S) (vb : S) : MvPolynomial (Unit ⊕ Fin s) S :=
  -C vb * (mvpolyPolyDef_56 (C ∘ c)
      (fun i => C (T i) + X (.inr i)) 𝓜.dl - mvpolyPolyDef_56 (C ∘ c) (C ∘ T) 𝓜.dl) *
    (C vb + X (.inl ()))

def rho (c : γ → S) (T : Fin s → S) (Θ vb : S) (v : Φ → S) (ε : Fin s → S) (η η' : S) (f : Φ) :
    S :=
  v (𝓜.inv f) *
    (mvpolyPolyDef_1012 c
        (fun i => T i + ε i) (Θ + η) (𝓜.el f) * (vb + η') - mvpolyPolyDef_1012 c T Θ (𝓜.el f) * vb)

theorem witt_subspace_mem_lem_472 (c : γ → S) (T : Fin s → S) (Θ abs_ne_zero_lem_124 : S) :
    mvpolyPolyDerivDef_14 𝓜 c T Θ abs_ne_zero_lem_124 ∈ mvpolyPolyIdealDef_188 Unit (Fin s) S := by
  have h1 := witt_subspace_mem_of_mvpoly_poly_lem_48 (mvpolyPolyIdealDef_188 Unit (Fin s) S) (C ∘ c)
    (x := fun i => C (T i) + X (.inr i)) (x' := C ∘ T) (Θ := C Θ + X (.inl ()))
    (witt_fld := C Θ + X (.inl ()))
    (fun i => by simpa using mvpoly_poly_supp_mem_lem_112 (ν := Unit) (A := S) i) (by simp) 𝓜.W
  have h2 := poly_deriv_mem_of_mvpoly_lem_4 (κ := Fin s) () (C ∘ c) (C ∘ T) (C Θ) 𝓜.W
  rw [mvpolyPolyDerivDef_14]
  convert Ideal.mul_mem_left _ (-C abs_ne_zero_lem_124) (add_mem h1 h2) using 2
  ring

theorem witt_subspace_mem_lem_318 (c : γ → S) (T : Fin s → S) (vb : S) :
    mvpolyPolyDef_930 𝓜 c T vb ∈ mvpolyPolyIdealDef_188 Unit (Fin s) S := by
  have h := witt_subspace_mem_of_mvpoly_poly_lem_64 (mvpolyPolyIdealDef_188 Unit (Fin s) S) (C ∘ c)
    (x := fun i => C (T i) + X (.inr i)) (x' := C ∘ T)
    (fun i => by simpa using mvpoly_poly_supp_mem_lem_112 (ν := Unit) (A := S) i) 𝓜.dl
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h)

section sumDef_256
variable (𝔉 : WittJetPolynomials.FilteredRingGrading S) (h_step_hyp_54000 : Monotone 𝔉.F) {c : γ → S} {T : Fin s → S}
include h_step_hyp_54000

theorem witt_subspace_mem_lem_570 (hc : ∀ g, c g ∈ 𝔉.F 1) (hT : ∀ i, T i ∈ 𝔉.F 1) {Θ abs_ne_zero_lem_124 : S}
    (hΘ : Θ ∈ 𝔉.F 1) (h_eq_hyp_7886 : abs_ne_zero_lem_124 ∈ 𝔉.F 1) :
    mvpolyPolyDerivDef_14 𝓜 c T Θ abs_ne_zero_lem_124 ∈ (mvpolyPolyDef_1098 𝔉 0).F (polyDerivTotDegDef 𝓜) := by
  have hm := mono_prop_lem_14 h_step_hyp_54000 (σ := Unit ⊕ Fin s) 0
  have hX : ∀ v, (X v : MvPolynomial (Unit ⊕ Fin s) S) ∈ (mvpolyPolyDef_1098 𝔉 0).F 1 :=
    fun v => hm zero_le_one (combinatorics_graph_mem_lem_132 v (by simp))
  have hC : ∀ {z}, z ∈ 𝔉.F 1 → (C z : MvPolynomial (Unit ⊕ Fin s) S) ∈ (mvpolyPolyDef_1098 𝔉 0).F 1 :=
    combinatorics_graph_mem_lem_356 0
  have hc' : ∀ g, (C ∘ c) g ∈ (mvpolyPolyDef_1098 𝔉 0).F 1 := fun g => hC (hc g)
  have h1 := witt_subspace_mem_of_mvpoly_poly_lem_10 _ hm hc' (fun i => add_mem (hC (hT i)) (hX (.inr i)))
    (add_mem (hC hΘ) (hX (.inl ()))) 𝓜.W
  have h2 := witt_subspace_mem_of_mvpoly_poly_lem_10 _ hm hc' (fun i => hC (hT i)) (hC hΘ) 𝓜.W
  have h3 := (mvpolyPolyDef_1098 𝔉 0).mul
    (witt_subspace_mem_of_mvpoly_poly_lem_10 _ hm hc' (fun i => hC (hT i)) (hC hΘ) (Polynomial.derivative 𝓜.W))
    (combinatorics_graph_mem_lem_132 (Φ := 𝔉) (w := 0) (x := 0) (.inl ()) (by simp))
  have hle := le_max_left (IsMvpolyPolyMonoMemPred 𝓜.W : ℤ) (IsMvpolyPolyMonoMemPred (Polynomial.derivative 𝓜.W))
  have h4 := sub_mem (sub_mem (hm hle h1) (hm hle h2)) (hm (by simp) h3)
  refine hm ?_ ((mvpolyPolyDef_1098 𝔉 0).mul (neg_mem (hC h_eq_hyp_7886)) h4)
  simp only [polyDerivTotDegDef]
  push_cast
  omega

theorem witt_subspace_mem_lem_410 (hc : ∀ g, c g ∈ 𝔉.F 1) (hT : ∀ i, T i ∈ 𝔉.F 1) {vb : S}
    (hvb : vb ∈ 𝔉.F 1) : mvpolyPolyDef_930 𝓜 c T vb ∈ (mvpolyPolyDef_1098 𝔉 0).F (polyDerivTotDegDef 𝓜) := by
  have hm := mono_prop_lem_14 h_step_hyp_54000 (σ := Unit ⊕ Fin s) 0
  have hX : ∀ v, (X v : MvPolynomial (Unit ⊕ Fin s) S) ∈ (mvpolyPolyDef_1098 𝔉 0).F 1 :=
    fun v => hm zero_le_one (combinatorics_graph_mem_lem_132 v (by simp))
  have hC : ∀ {z}, z ∈ 𝔉.F 1 → (C z : MvPolynomial (Unit ⊕ Fin s) S) ∈ (mvpolyPolyDef_1098 𝔉 0).F 1 :=
    combinatorics_graph_mem_lem_356 0
  have hc' : ∀ g, (C ∘ c) g ∈ (mvpolyPolyDef_1098 𝔉 0).F 1 := fun g => hC (hc g)
  have h1 := tot_deg_mem_of_mvpoly_poly_lem_8 _ hm hc' (fun i => add_mem (hC (hT i)) (hX (.inr i))) 𝓜.dl
  have h2 := tot_deg_mem_of_mvpoly_poly_lem_8 _ hm hc' (fun i => hC (hT i)) 𝓜.dl
  refine hm ?_ ((mvpolyPolyDef_1098 𝔉 0).mul ((mvpolyPolyDef_1098 𝔉 0).mul (neg_mem (hC hvb)) (sub_mem h1 h2))
    (add_mem (hC hvb) (hX (.inl ()))))
  simp only [polyDerivTotDegDef]
  push_cast
  omega

theorem witt_subspace_mem_lem_534 (hc : ∀ g, c g ∈ 𝔉.F 1) (hT : ∀ i, T i ∈ 𝔉.F 1) {Θ vb : S} {v : Φ → S}
    {ε : Fin s → S} {η η' : S} (hΘ : Θ ∈ 𝔉.F 1) (hvb : vb ∈ 𝔉.F 1) (core_arithmetic_eq_lem_15176 : ∀ f, v f ∈ 𝔉.F 1)
    (hε : ∀ i, ε i ∈ 𝔉.F 0) (hη : η ∈ 𝔉.F 0) (val_fld_128 : η' ∈ 𝔉.F 0) (f : Φ) :
    rho 𝓜 c T Θ vb v ε η η' f ∈ 𝔉.F (1 + (IsMvpolyPolyMonoMemPred (𝓜.el f) + 1)) := by
  have h1 := witt_subspace_mem_of_mvpoly_poly_lem_10 𝔉 h_step_hyp_54000 hc (fun i => add_mem (hT i) (h_step_hyp_54000 zero_le_one (hε i)))
    (add_mem hΘ (h_step_hyp_54000 zero_le_one hη)) (𝓜.el f)
  have h2 := 𝔉.mul h1 (add_mem hvb (h_step_hyp_54000 zero_le_one val_fld_128))
  have h3 := 𝔉.mul (witt_subspace_mem_of_mvpoly_poly_lem_10 𝔉 h_step_hyp_54000 hc hT hΘ (𝓜.el f)) hvb
  exact 𝔉.mul (core_arithmetic_eq_lem_15176 _) (sub_mem h2 h3)

end sumDef_256

theorem witt_subspace_mem_of_ideal_lem_4 (I : Ideal S) (c : γ → S) (T : Fin s → S) (Θ vb : S) (v : Φ → S)
    {ε : Fin s → S} {η η' : S} (hε : ∀ i, ε i ∈ I) (hη : η ∈ I) (val_fld_128 : η' ∈ I) (f : Φ) :
    rho 𝓜 c T Θ vb v ε η η' f ∈ I := by
  have h := witt_subspace_mem_of_mvpoly_poly_lem_48 I c (x := fun i => T i + ε i) (x' := T) (Θ := Θ + η) (witt_fld := Θ)
    (fun i => by simpa using hε i) (by simpa using hη) (𝓜.el f)
  have : rho 𝓜 c T Θ vb v ε η η' f = v (𝓜.inv f) *
      ((mvpolyPolyDef_1012 c (fun i => T i + ε i) (Θ + η) (𝓜.el f) -
          mvpolyPolyDef_1012 c T Θ (𝓜.el f)) * (vb + η') +
        mvpolyPolyDef_1012 c T Θ (𝓜.el f) * η') := by
    rw [rho]; ring
  rw [this]
  exact I.mul_mem_left _ (add_mem (I.mul_mem_right _ h) (I.mul_mem_left _ val_fld_128))

variable {S' : Type} [CommRing S']

theorem witt_subspace_eq_lem_2178 (g : S →+* S') (c : γ → S) (T : Fin s → S) (Θ vb : S) (v : Φ → S) (ε : Fin s → S)
    (η η' : S) (f : Φ) : g (rho 𝓜 c T Θ vb v ε η η' f) =
      rho 𝓜 (g ∘ c) (g ∘ T) (g Θ) (g vb) (g ∘ v) (g ∘ ε) (g η) (g η') f := by
  simp only [rho, map_mul, map_sub, map_add, poly_deriv_eq_of_mvpoly_lem_32, Function.comp_def]

theorem poly_deriv_eq_lem_82 (g : S →+* S') (y : Unit ⊕ Fin s → S') (c : γ → S) (T : Fin s → S)
    (Θ abs_ne_zero_lem_124 : S) :
    eval₂Hom g y (mvpolyPolyDerivDef_14 𝓜 c T Θ abs_ne_zero_lem_124) =
      -g abs_ne_zero_lem_124 * (mvpolyPolyDef_1012 (g ∘ c) (fun i => g (T i) + y (.inr i)) (g Θ + y (.inl ())) 𝓜.W -
        mvpolyPolyDef_1012 (g ∘ c) (g ∘ T) (g Θ) 𝓜.W -
        mvpolyPolyDef_1012 (g ∘ c) (g ∘ T) (g Θ) (Polynomial.derivative 𝓜.W) * y (.inl ())) := by
  simp only [mvpolyPolyDerivDef_14, map_mul, map_neg, map_sub, map_add, poly_deriv_eq_of_mvpoly_lem_32,
    Function.comp_def, eval₂Hom_C, eval₂Hom_X']

theorem witt_subspace_eq_lem_444 (g : S →+* S') (y : Unit ⊕ Fin s → S') (c : γ → S) (T : Fin s → S)
    (vb : S) :
    eval₂Hom g y (mvpolyPolyDef_930 𝓜 c T vb) =
      -g vb * (mvpolyPolyDef_56 (g ∘ c)
          (fun i => g (T i) + y (.inr i)) 𝓜.dl - mvpolyPolyDef_56 (g ∘ c) (g ∘ T) 𝓜.dl) *
        (g vb + y (.inl ())) := by
  simp only [mvpolyPolyDef_930, map_mul, map_neg, map_sub, map_add, deriv_sum_eq_of_mvpoly_poly_lem_70, Function.comp_def,
    eval₂Hom_C, eval₂Hom_X']

end equations

section point
variable {p : ℕ} [Fact p.Prime] {γ Φ B : Type} {s : ℕ} (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ B)

theorem witt_subspace_prop_of_witt_poly_lem_2 {A : Type} [CommRing A] [CharP A p] (m : ℕ)
    {c : γ → WittVector p A} {T ε : Fin s → WittVector p A} {Θ η η' : WittVector p A}
    {v : Φ → WittVector p A} (b e : Φ) (hP : IsWittSubspacePropPred14 𝓜 c T Θ v)
    (hinv : ∀ f, v f * v (𝓜.inv f) = 1) (hb : v b * mvpolyPolyDef_56 c T 𝓜.dl = 1)
    (he : v e * mvpolyPolyDef_1012 c T Θ (Polynomial.derivative 𝓜.W) = 1)
    (h_step_hyp_17672 : ∀ i, IsNilpotent ((ε i).coeff 0)) (h_step_hyp_27326 : IsNilpotent (η.coeff 0))
    (hη : WittVector.truncate (m + 1) η = WittVector.truncate (m + 1)
      (-v e * (mvpolyPolyDef_1012 c
          (fun i => T i + ε i) (Θ + η) 𝓜.W - mvpolyPolyDef_1012 c T Θ 𝓜.W -
        mvpolyPolyDef_1012 c T Θ (Polynomial.derivative 𝓜.W) * η)))
    (val_fld_128 : WittVector.truncate (m + 1) η' = WittVector.truncate (m + 1)
      (-v b * (mvpolyPolyDef_56 c
          (fun i => T i + ε i) 𝓜.dl - mvpolyPolyDef_56 c T 𝓜.dl) * (v b + η'))) :
    ∃ (witt_fld : WittVector p A) (v' : Φ → WittVector p A), IsWittSubspacePropPred14 𝓜 c (T + ε) witt_fld v' ∧
      ∀ f, WittSubspaceNs940.IsCoeffWittLtPred (m + 1) (v' f) (v f * (1 + rho 𝓜 c T Θ (v b) v ε η η' f)) := by
  set tr : WittVector p A →+* TruncatedWittVector p (m + 1) A := WittVector.truncate (m + 1)
  set x : Fin s → WittVector p A := fun i => T i + ε i with hx
  have cc : ∀ w : WittVector p A, WittVector.constantCoeff w = w.coeff 0 := fun _ => rfl
  have h0 : ∀ i, WittVector.constantCoeff (x i) - WittVector.constantCoeff (T i) ∈
      nilradical A := fun i => by
    rw [hx, map_add, add_sub_cancel_left, cc]; exact mem_nilradical.2 (h_step_hyp_17672 i)
  have h_le_hyp_6660 : WittVector.constantCoeff (Θ + η) - WittVector.constantCoeff Θ ∈ nilradical A := by
    rw [map_add, add_sub_cancel_left, cc]; exact mem_nilradical.2 h_step_hyp_27326
  have h_step_hyp_31108 : IsUnit (WittVector.constantCoeff (mvpolyPolyDef_56 c x 𝓜.dl)) := by
    have h := witt_subspace_mem_of_mvpoly_poly_lem_64 (nilradical A) (WittVector.constantCoeff ∘ c)
      (x := WittVector.constantCoeff ∘ x) (x' := WittVector.constantCoeff ∘ T) h0 𝓜.dl
    rw [← deriv_sum_eq_of_mvpoly_poly_lem_70, ← deriv_sum_eq_of_mvpoly_poly_lem_70] at h
    have := (mem_nilradical.1 h).isUnit_add_left_of_commute
      (hP.1.map WittVector.constantCoeff) (Commute.all _ _)
    rwa [add_sub_cancel] at this
  have hD : WittSubspaceNs940.IsCoeffWittLtPred (m + 1)
      ((Polynomial.C (mvpolyPolyDef_56 c x 𝓜.dl) * Polynomial.X - 1).eval (v b + η')) 0 := by
    rw [witt_iff_lem]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one, map_sub, map_mul, map_one, map_zero, map_add]
    have hb' := congrArg tr hb
    simp only [map_mul, map_one] at hb'
    simp only [map_mul, map_neg, map_sub, map_add] at val_fld_128
    linear_combination (tr (mvpolyPolyDef_56 c T 𝓜.dl)) * val_fld_128 +
      (1 - (tr (mvpolyPolyDef_56 c x 𝓜.dl) - tr (mvpolyPolyDef_56 c T 𝓜.dl)) * (tr (v b) + tr η')) * hb'
  have h_step_hyp_36800 : IsUnit (((Polynomial.derivative
      (Polynomial.C (mvpolyPolyDef_56 c x 𝓜.dl) * Polynomial.X - 1)).eval (v b + η')).coeff 0) := by
    simpa using h_step_hyp_31108
  obtain ⟨d, hd, h_le_hyp_10174⟩ := witt_eq_lem_212 p A (m + 1) _ _ (Nat.succ_pos m) hD h_step_hyp_36800
  have core_arithmetic_eq_lem_3242 : mvpolyPolyDef_56 c x 𝓜.dl * d = 1 := by simpa [sub_eq_zero] using hd
  have hW : WittSubspaceNs940.IsCoeffWittLtPred (m + 1) ((𝓜.W.map (mvpolyPolyDef_56 c x)).eval (Θ + η)) 0 := by
    rw [witt_iff_lem, Polynomial.eval_map, map_zero]
    change tr (mvpolyPolyDef_1012 c x (Θ + η) 𝓜.W) = 0
    have h_prod_ne_zero_hyp_6 := congrArg tr hP.2.1
    have matrix_linear_eq_zero_lem_1192 := congrArg tr he
    simp only [map_mul, map_one, map_zero] at h_prod_ne_zero_hyp_6 matrix_linear_eq_zero_lem_1192
    simp only [map_mul, map_neg, map_sub] at hη
    linear_combination (tr (mvpolyPolyDef_1012 c T Θ (Polynomial.derivative 𝓜.W))) * hη -
      (tr (mvpolyPolyDef_1012 c x (Θ + η) 𝓜.W)) * matrix_linear_eq_zero_lem_1192 +
      (tr (v e) * tr (mvpolyPolyDef_1012 c T Θ (Polynomial.derivative 𝓜.W))) * h_prod_ne_zero_hyp_6 +
      (tr (mvpolyPolyDef_1012 c T Θ (Polynomial.derivative 𝓜.W)) * tr η) * matrix_linear_eq_zero_lem_1192
  have h_le_hyp_8298 :
      IsUnit (((Polynomial.derivative (𝓜.W.map (mvpolyPolyDef_56 c x))).eval (Θ + η)).coeff 0) := by
    rw [Polynomial.derivative_map, Polynomial.eval_map]
    change IsUnit (WittVector.constantCoeff
      (mvpolyPolyDef_1012 c x (Θ + η) (Polynomial.derivative 𝓜.W)))
    have h := witt_subspace_mem_of_mvpoly_poly_lem_48 (nilradical A) (WittVector.constantCoeff ∘ c)
      (x := WittVector.constantCoeff ∘ x) (x' := WittVector.constantCoeff ∘ T) h0 h_le_hyp_6660
      (Polynomial.derivative 𝓜.W)
    rw [← poly_deriv_eq_of_mvpoly_lem_32, ← poly_deriv_eq_of_mvpoly_lem_32] at h
    have hu := IsUnit.of_mul_eq_one_right (v e) he
    have := (mem_nilradical.1 h).isUnit_add_left_of_commute (hu.map WittVector.constantCoeff)
      (Commute.all _ _)
    rwa [add_sub_cancel] at this
  obtain ⟨witt_fld, h_ne_zero_hyp_1552, h_step_hyp_18468⟩ := witt_eq_lem_212 p A (m + 1) _ _ (Nat.succ_pos m) hW h_le_hyp_8298
  rw [Polynomial.eval_map] at h_ne_zero_hyp_1552
  refine ⟨witt_fld, fun f => d * mvpolyPolyDef_1012 c x witt_fld (𝓜.el f),
    ⟨IsUnit.of_mul_eq_one d core_arithmetic_eq_lem_3242, h_ne_zero_hyp_1552, fun f => ?_⟩, fun f => ?_⟩
  · change mvpolyPolyDef_56 c x 𝓜.dl * (d * mvpolyPolyDef_1012 c x witt_fld (𝓜.el f)) =
      mvpolyPolyDef_1012 c x witt_fld (𝓜.el f)
    rw [← mul_assoc, core_arithmetic_eq_lem_3242, one_mul]
  · rw [witt_iff_lem] at h_le_hyp_10174 h_step_hyp_18468 ⊢
    have h_le_hyp_4608 : tr (mvpolyPolyDef_1012 c x witt_fld (𝓜.el f)) =
        tr (mvpolyPolyDef_1012 c x (Θ + η) (𝓜.el f)) := by
      rw [poly_deriv_eq_of_mvpoly_lem_32, poly_deriv_eq_of_mvpoly_lem_32, h_step_hyp_18468]
    have hinv' := congrArg tr (hinv f)
    have hPf := congrArg tr (hP.2.2 f)
    have hb' := congrArg tr hb
    simp only [map_mul, map_one] at hinv' hPf hb'
    rw [map_mul, h_le_hyp_10174, h_le_hyp_4608]
    simp only [rho, ← hx, map_mul, map_add, map_sub, map_one]
    linear_combination (-(tr (mvpolyPolyDef_1012 c x (Θ + η) (𝓜.el f)) * (tr (v b) + tr η')) +
      tr (mvpolyPolyDef_1012 c T Θ (𝓜.el f)) * tr (v b)) * hinv' + (-tr (v b)) * hPf +
      tr (v f) * hb'

end point

end ExplicitBounds.WittSubspaceWeightsNs12
