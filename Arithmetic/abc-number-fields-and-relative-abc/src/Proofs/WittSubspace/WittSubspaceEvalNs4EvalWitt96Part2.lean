import Proofs.WittSubspace.WittSubspaceNs48WeightsWittSubspacePred52

section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs48.WittSubspaceEvalNs4
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.V Arithmetic2.V.CoreArithmeticNs174
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80 PolynomialRingsNs1582)
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166 PolynomialRingsNs54)

section h_step_hyp_17188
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

end h_step_hyp_17188

def mvpolyPolyDef_1098 {σ A : Type} [CommRing A] (𝔉 : WittJetPolynomials.FilteredRingGrading A) (w : σ → ℕ) (k : ℤ) :
    WittJetPolynomials.FilteredRingGrading (MvPolynomial σ A) where
  F x := { carrier := {P | ∀ a, P.coeff a ∈ 𝔉.F (x + k * Finsupp.weight w a)}
           zero_mem' := fun a => by simp
           add_mem' := fun hP hQ a => by simpa using add_mem (hP a) (hQ a)
           neg_mem' := fun hP a => by rw [coeff_neg]; exact neg_mem (hP a) }
  one := by
    intro a
    classical
    rw [coeff_one]
    split_ifs with h
    · subst h; simpa using 𝔉.one
    · exact zero_mem _
  mul := by
    intro x y P Q hP hQ a
    classical
    rw [coeff_mul]
    refine sum_mem fun b hb => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hb
    have := 𝔉.mul (hP b.1) (hQ b.2)
    convert this using 2
    rw [← hb, map_add]; push_cast; ring

theorem mono_prop_lem_14 {σ A : Type} [CommRing A] {𝔉 : WittJetPolynomials.FilteredRingGrading A} (h_step_hyp_54000 : Monotone 𝔉.F) (w : σ → ℕ)
    (k : ℤ) :
    Monotone (mvpolyPolyDef_1098 𝔉 w k).F := fun _ _ h _ hP a => h_step_hyp_54000 (by linarith) (hP a)

def IsMvpolyPolyMonoMemPred {σ : Type} (a : Polynomial (MvPolynomial σ ℤ)) : ℕ :=
  a.support.sup fun k => (a.coeff k).totalDegree + k

section Eval
variable {γ ι B : Type} [CommRing B]

theorem tot_deg_mem_of_mvpoly_poly_lem_8 (𝔉 : WittJetPolynomials.FilteredRingGrading B) (h_step_hyp_54000 : Monotone 𝔉.F) {c : γ → B} {x : ι → B}
    (hc : ∀ g, c g ∈ 𝔉.F 1) (hx : ∀ i, x i ∈ 𝔉.F 1) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    abelianHeightsDef_36 c x Q ∈ 𝔉.F Q.totalDegree := by
  rw [abelianHeightsDef_36, coe_eval₂Hom, eval₂_eq]
  refine sum_mem fun a ha => ?_
  have core_arithmetic_eq_lem_15176 : ∀ v, Sum.elim c x v ∈ 𝔉.F 1 := fun v => by cases v <;> simp [hc, hx]
  have h1 : (∏ i ∈ a.support, Sum.elim c x i ^ a i) ∈ 𝔉.F (∑ i ∈ a.support, (a i : ℤ)) :=
    WittJetPolynomials.FilteredRingGrading.sum_prod_mem_of_mvpoly_poly_lem 𝔉 fun i _ => by simpa using WittJetPolynomials.FilteredRingGrading.pow 𝔉 (core_arithmetic_eq_lem_15176 i) (a i)
  have h2 := 𝔉.mul (WittJetPolynomials.FilteredRingGrading.combinatorics_graph_eq_lem_22 𝔉 (Q.coeff a)) h1
  refine h_step_hyp_54000 ?_ (by simpa using h2)
  have := le_totalDegree ha
  rw [Finsupp.sum] at this
  exact_mod_cast this

theorem witt_subspace_mem_of_mvpoly_poly_lem_10 (𝔉 : WittJetPolynomials.FilteredRingGrading B) (h_step_hyp_54000 : Monotone 𝔉.F) {c : γ → B} {x : ι → B} {Θ : B}
    (hc : ∀ g, c g ∈ 𝔉.F 1) (hx : ∀ i, x i ∈ 𝔉.F 1) (hΘ : Θ ∈ 𝔉.F 1)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    mvpolyPolyDef_1352 c x Θ a ∈ 𝔉.F (IsMvpolyPolyMonoMemPred a) := by
  rw [mvpolyPolyDef_1352, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine sum_mem fun k hk => ?_
  have h := 𝔉.mul (tot_deg_mem_of_mvpoly_poly_lem_8 𝔉 h_step_hyp_54000 hc hx (a.coeff k)) (by simpa using WittJetPolynomials.FilteredRingGrading.pow 𝔉 hΘ k)
  refine h_step_hyp_54000 ?_ h
  have : (a.coeff k).totalDegree + k ≤ IsMvpolyPolyMonoMemPred a :=
    Finset.le_sup (f := fun k => (a.coeff k).totalDegree + k) hk
  exact_mod_cast this

variable {B' : Type} [CommRing B']

theorem deriv_sum_eq_of_mvpoly_poly_lem_70 (g : B →+* B') (c : γ → B) (x : ι → B) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    g (abelianHeightsDef_36 c x Q) = abelianHeightsDef_36 (g ∘ c) (g ∘ x) Q := by
  show (g.comp (eval₂Hom (Int.castRingHom B) (Sum.elim c x))) Q = _
  rw [comp_eval₂Hom, RingHom.ext_int (g.comp (Int.castRingHom B)) (Int.castRingHom B')]
  have : (fun i => g (Sum.elim c x i)) = Sum.elim (g ∘ c) (g ∘ x) := funext fun i => by
    cases i <;> rfl
  rw [this]; rfl

theorem poly_deriv_eq_of_mvpoly_lem_32 (g : B →+* B') (c : γ → B) (x : ι → B) (Θ : B)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    g (mvpolyPolyDef_1352 c x Θ a) = mvpolyPolyDef_1352 (g ∘ c) (g ∘ x) (g Θ) a := by
  rw [mvpolyPolyDef_1352, Polynomial.hom_eval₂, mvpolyPolyDef_1352]
  congr 1
  exact RingHom.ext fun Q => deriv_sum_eq_of_mvpoly_poly_lem_70 g c x Q

theorem witt_subspace_mem_of_mvpoly_poly_lem_48 (I : Ideal B) (c : γ → B) {x x' : ι → B} {Θ witt_fld : B}
    (hx : ∀ i, x i - x' i ∈ I)
    (hΘ : Θ - witt_fld ∈ I) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
        mvpolyPolyDef_1352 c x Θ a - mvpolyPolyDef_1352 c x' witt_fld a ∈ I := by
  have h1 : (Ideal.Quotient.mk I) ∘ x = (Ideal.Quotient.mk I) ∘ x' :=
    funext fun i => Ideal.Quotient.eq.2 (hx i)
  rw [← Ideal.Quotient.eq, poly_deriv_eq_of_mvpoly_lem_32, poly_deriv_eq_of_mvpoly_lem_32, h1, Ideal.Quotient.eq.2 hΘ]

end Eval

section Weights
variable {p : ℕ} [Fact p.Prime]

def primeDef_202 (p : ℕ) {ι : Type} {dep : ι → ℕ} (v : ConvexMeasureNs106 dep) : ℕ := p ^ v.1.2

theorem sum_eq_lem_1752 {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ} (J : CombinatoricsGraphNs4 fun _ : κ => n) :
    ∑ k, absDef_436 p J k = Finsupp.weight (primeDef_202 p) J := by
  induction J using Finsupp.induction_linear with
  | zero => simp [absDef_436]
  | add a b ha hb => simp only [absDef_436, map_add, Finset.sum_add_distrib] at ha hb ⊢; rw [ha, hb]
  | single v k => simp [absDef_436, primeDef_202, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem witt_subspace_eq_of_prime_lem_90 {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (J : CombinatoricsGraphNs4 fun _ : ι => n) :
    deg_ne_lem p 1 J * (p : ℝ) ^ n = (Finsupp.weight (primeDef_202 p) J : ℝ) * p := by
  have h := witt_subspace_eq_lem_3468 (p := p) (dep := fun _ : ι => n) (n := n) (fun _ => le_rfl) Finset.univ J
  have h1 : wittSubspaceDef_564 (Finset.univ : Finset ι) = 1 := funext fun l => by simp [wittSubspaceDef_564]
  have h2 : IsWittSubspaceLePred124 p n (Finset.univ : Finset ι) = (primeDef_202 p : ConvexMeasureNs106 (fun _ : ι => n) → ℕ) :=
    funext fun v => by simp [IsWittSubspaceLePred124, primeDef_202]
  rw [h1, h2] at h
  linarith

end Weights

section Ideals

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

variable {ν κ A : Type} [CommRing A] [Fintype ν]

theorem mvpoly_poly_supp_mem_lem_112 (k : κ) : (X (.inr k) : MvPolynomial (ν ⊕ κ) A) ∈ mvpolyPolyIdealDef_188 ν κ A := by
  intro a ha
  classical
  rw [mem_support_iff, coeff_X'] at ha
  split_ifs at ha with h
  · subst h; exact .inl ⟨k, by simp⟩
  · exact absurd rfl ha

theorem mvpoly_poly_supp_mem_lem_10 (u : ν) : (X (.inl u) : MvPolynomial (ν ⊕ κ) A) ^ 2 ∈ mvpolyPolyIdealDef_188 ν
    κ A := by
  intro a ha
  classical
  rw [X_pow_eq_monomial, mem_support_iff, coeff_monomial] at ha
  split_ifs at ha with h
  · subst h
    refine .inr ?_
    calc 2 = (Finsupp.single (Sum.inl u : ν ⊕ κ) 2) (.inl u) := by simp
      _ ≤ ∑ l, (Finsupp.single (Sum.inl u : ν ⊕ κ) 2) (.inl l) :=
        Finset.single_le_sum (f := fun l => (Finsupp.single (Sum.inl u : ν ⊕ κ) 2) (.inl l))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
  · exact absurd rfl ha

theorem witt_subspace_mem_of_mvpoly_poly_lem_64 {γ ι B : Type} [CommRing B] (I : Ideal B) (c : γ → B) {x x' : ι → B}
    (hx : ∀ i, x i - x' i ∈ I) (Q : MvPolynomial (γ ⊕ ι) ℤ) : abelianHeightsDef_36 c x Q - abelianHeightsDef_36 c x' Q ∈ I := by
  have h1 : (Ideal.Quotient.mk I) ∘ x = (Ideal.Quotient.mk I) ∘ x' :=
    funext fun i => Ideal.Quotient.eq.2 (hx i)
  rw [← Ideal.Quotient.eq, deriv_sum_eq_of_mvpoly_poly_lem_70, deriv_sum_eq_of_mvpoly_poly_lem_70, h1]

theorem poly_deriv_mem_of_mvpoly_lem_4 {γ : Type} (u : ν) (c : γ → MvPolynomial (ν ⊕ κ) A) {ι : Type}
    (x : ι → MvPolynomial (ν ⊕ κ) A) (Θ : MvPolynomial (ν ⊕ κ) A)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    mvpolyPolyDef_1352 c x (Θ + X (.inl u)) a - mvpolyPolyDef_1352 c x Θ a - mvpolyPolyDef_1352 c x Θ
        (Polynomial.derivative a) * X (.inl u) ∈
      mvpolyPolyIdealDef_188 ν κ A := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have hy : (Ideal.Quotient.mk (mvpolyPolyIdealDef_188 ν κ A) (X (.inl u))) ^ 2 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact mvpoly_poly_supp_mem_lem_10 u
  rw [map_sub, map_sub, map_mul, poly_deriv_eq_of_mvpoly_lem_32, poly_deriv_eq_of_mvpoly_lem_32, poly_deriv_eq_of_mvpoly_lem_32, map_add]
  simp only [mvpolyPolyDef_1352, ← Polynomial.eval_map]
  rw [Polynomial.eval_add_of_sq_eq_zero _ _ _ hy, Polynomial.derivative_map]
  ring

def idealDef_30 {R : Type} [CommRing R] (𝔉 : WittJetPolynomials.FilteredRingGrading R) (htop : ∀ a, a ∈ 𝔉.F 0) (x : ℤ) : Ideal R where
  carrier := 𝔉.F x
  zero_mem' := zero_mem _
  add_mem' := add_mem
  smul_mem' := fun c a ha => by simpa using 𝔉.mul (htop c) ha

end Ideals

section h_step_hyp_36308
variable {σ A : Type} [CommRing A] {𝔉 : WittJetPolynomials.FilteredRingGrading A}

theorem coeff_iff_of_mvpoly_poly_lem (w : σ → ℕ) (k x : ℤ) (P : MvPolynomial σ A) :
    P ∈ (mvpolyPolyDef_1098 𝔉 w k).F x ↔ ∀ a, P.coeff a ∈ 𝔉.F (x + k * Finsupp.weight w a) := Iff.rfl

theorem combinatorics_graph_mem_lem_356 (w : σ → ℕ) (k : ℤ) {z : A} {x : ℤ} (hz : z ∈ 𝔉.F x) :
    (C z : MvPolynomial σ A) ∈ (mvpolyPolyDef_1098 𝔉 w k).F x := by
  rw [coeff_iff_of_mvpoly_poly_lem]
  intro a
  classical
  rw [coeff_C]
  split_ifs with h
  · subst h; simpa using hz
  · exact zero_mem _

theorem combinatorics_graph_mem_lem_132 (h_step_hyp_54000 : Monotone 𝔉.F) (w : σ → ℕ) {k : ℤ} (hk : 0 ≤ k) (v : σ) :
    (X v : MvPolynomial σ A) ∈ (mvpolyPolyDef_1098 𝔉 w k).F 0 := by
  rw [coeff_iff_of_mvpoly_poly_lem]
  intro a
  classical
  rw [coeff_X']
  split_ifs with h
  · exact h_step_hyp_54000 (by rw [zero_add]; exact mul_nonneg hk (Nat.cast_nonneg _)) 𝔉.one
  · exact zero_mem _

end h_step_hyp_36308

section PolynomialRingsNs504
variable {γ Φ B : Type} {s : ℕ} (𝓜 : ArtinGaloisNs80 γ s Φ B)

def polyDerivTotDegDef : ℕ :=
  max (1 + max (IsMvpolyPolyMonoMemPred 𝓜.W) (IsMvpolyPolyMonoMemPred (Polynomial.derivative 𝓜.W))) (2 + 𝓜.dl.totalDegree)

def mvpolyPolyDef_408 [Fintype Φ] : ℕ :=
  Finset.univ.sup (fun f => IsMvpolyPolyMonoMemPred (𝓜.el f)) + 2 + 2 * polyDerivTotDegDef 𝓜

variable {S : Type} [CommRing S]

def mvpolyPolyDerivDef_14 (c : γ → S) (T : Fin s → S) (Θ abs_ne_zero_lem_124 : S) : MvPolynomial (Unit ⊕ Fin s) S :=
  -C abs_ne_zero_lem_124 * (mvpolyPolyDef_1352 (C ∘ c) (fun i => C (T i) + X (.inr i)) (C Θ + X (.inl ())) 𝓜.W -
    mvpolyPolyDef_1352 (C ∘ c) (C ∘ T) (C Θ) 𝓜.W - mvpolyPolyDef_1352 (C ∘ c) (C ∘ T) (C Θ)
        (Polynomial.derivative 𝓜.W) * X (.inl ()))

def mvpolyPolyDef_930 (c : γ → S) (T : Fin s → S) (vb : S) : MvPolynomial (Unit ⊕ Fin s) S :=
  -C vb * (abelianHeightsDef_36 (C ∘ c) (fun i => C (T i) + X (.inr i)) 𝓜.dl - abelianHeightsDef_36 (C ∘ c) (C ∘ T) 𝓜.dl) *
      (C vb + X (.inl ()))

def rho (c : γ → S) (T : Fin s → S) (Θ vb : S) (v : Φ → S) (ε : Fin s → S) (η η' : S) (f : Φ) : S :=
  v (𝓜.inv f) * (mvpolyPolyDef_1352 c (fun i => T i + ε i) (Θ + η) (𝓜.el f) * (vb + η') - mvpolyPolyDef_1352 c T Θ
      (𝓜.el f) * vb)

theorem witt_subspace_mem_lem_472 (c : γ → S) (T : Fin s → S) (Θ abs_ne_zero_lem_124 : S) :
    mvpolyPolyDerivDef_14 𝓜 c T Θ abs_ne_zero_lem_124 ∈ mvpolyPolyIdealDef_188 Unit (Fin s) S := by
  have h1 := witt_subspace_mem_of_mvpoly_poly_lem_48 (mvpolyPolyIdealDef_188 Unit (Fin s) S) (C ∘ c) (x := fun i => C (T i) + X (.inr i))
    (x' := C ∘ T) (Θ := C Θ + X (.inl ())) (witt_fld := C Θ + X (.inl ()))
    (fun i => by simpa using mvpoly_poly_supp_mem_lem_112 (ν := Unit) (A := S) i) (by simp) 𝓜.W
  have h2 := poly_deriv_mem_of_mvpoly_lem_4 (κ := Fin s) () (C ∘ c) (C ∘ T) (C Θ) 𝓜.W
  have := Ideal.mul_mem_left _ (-C abs_ne_zero_lem_124) (add_mem h1 h2)
  rw [mvpolyPolyDerivDef_14]
  convert this using 2
  ring

theorem witt_subspace_mem_lem_318 (c : γ → S) (T : Fin s → S) (vb : S) :
    mvpolyPolyDef_930 𝓜 c T vb ∈ mvpolyPolyIdealDef_188 Unit (Fin s) S := by
  have h := witt_subspace_mem_of_mvpoly_poly_lem_64 (mvpolyPolyIdealDef_188 Unit (Fin s) S) (C ∘ c) (x := fun i => C (T i) + X (.inr i))
      (x' := C ∘ T)
    (fun i => by simpa using mvpoly_poly_supp_mem_lem_112 (ν := Unit) (A := S) i) 𝓜.dl
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h)

section ConvexMeasureNs1734
variable (𝔉 : WittJetPolynomials.FilteredRingGrading S) (h_step_hyp_54000 : Monotone 𝔉.F) {c : γ → S} {T : Fin s → S}
  (hc : ∀ g, c g ∈ 𝔉.F 1) (hT : ∀ i, T i ∈ 𝔉.F 1)
include h_step_hyp_54000 hc hT

theorem witt_subspace_mem_lem_570 {Θ abs_ne_zero_lem_124 : S} (hΘ : Θ ∈ 𝔉.F 1) (h_eq_hyp_7886 : abs_ne_zero_lem_124 ∈ 𝔉.F 1) :
    mvpolyPolyDerivDef_14 𝓜 c T Θ abs_ne_zero_lem_124 ∈ (mvpolyPolyDef_1098 𝔉 (fun _ : Unit ⊕ Fin s => 0) 0).F (polyDerivTotDegDef 𝓜) := by
  set 𝔊 := mvpolyPolyDef_1098 𝔉 (fun _ : Unit ⊕ Fin s => 0) 0
  have hm : Monotone 𝔊.F := mono_prop_lem_14 h_step_hyp_54000 _ _
  have hX : ∀ v, (X v : MvPolynomial (Unit ⊕ Fin s) S) ∈ 𝔊.F 1 :=
    fun v => hm zero_le_one (combinatorics_graph_mem_lem_132 h_step_hyp_54000 _ le_rfl v)
  have hC : ∀ {z}, z ∈ 𝔉.F 1 → (C z : MvPolynomial (Unit ⊕ Fin s) S) ∈ 𝔊.F 1 :=
      fun h => combinatorics_graph_mem_lem_356 _ _ h
  have hc' : ∀ g, (C ∘ c) g ∈ 𝔊.F 1 := fun g => hC (hc g)
  have h1 := witt_subspace_mem_of_mvpoly_poly_lem_10 𝔊 hm hc' (fun i => add_mem (hC (hT i)) (hX (.inr i)))
      (add_mem (hC hΘ) (hX (.inl ()))) 𝓜.W
  have h2 := witt_subspace_mem_of_mvpoly_poly_lem_10 𝔊 hm hc' (fun i => hC (hT i)) (hC hΘ) 𝓜.W
  have h3 := 𝔊.mul (witt_subspace_mem_of_mvpoly_poly_lem_10 𝔊 hm hc' (fun i => hC (hT i)) (hC hΘ) (Polynomial.derivative 𝓜.W))
    (combinatorics_graph_mem_lem_132 h_step_hyp_54000 _ le_rfl (.inl ()))
  have h4 := sub_mem (sub_mem (hm (le_max_left (IsMvpolyPolyMonoMemPred 𝓜.W : ℤ)
      (IsMvpolyPolyMonoMemPred (Polynomial.derivative 𝓜.W))) h1)
    (hm (le_max_left (IsMvpolyPolyMonoMemPred 𝓜.W : ℤ) (IsMvpolyPolyMonoMemPred (Polynomial.derivative 𝓜.W))) h2))
    (hm (by simp) h3)
  have h5 := 𝔊.mul (neg_mem (hC h_eq_hyp_7886)) h4
  rw [mvpolyPolyDerivDef_14]
  refine hm ?_ h5
  simp only [polyDerivTotDegDef]; push_cast; omega

theorem witt_subspace_mem_lem_410 {vb : S} (hvb : vb ∈ 𝔉.F 1) :
    mvpolyPolyDef_930 𝓜 c T vb ∈ (mvpolyPolyDef_1098 𝔉 (fun _ : Unit ⊕ Fin s => 0) 0).F (polyDerivTotDegDef 𝓜) := by
  set 𝔊 := mvpolyPolyDef_1098 𝔉 (fun _ : Unit ⊕ Fin s => 0) 0
  have hm : Monotone 𝔊.F := mono_prop_lem_14 h_step_hyp_54000 _ _
  have hX : ∀ v, (X v : MvPolynomial (Unit ⊕ Fin s) S) ∈ 𝔊.F 1 :=
    fun v => hm zero_le_one (combinatorics_graph_mem_lem_132 h_step_hyp_54000 _ le_rfl v)
  have hC : ∀ {z}, z ∈ 𝔉.F 1 → (C z : MvPolynomial (Unit ⊕ Fin s) S) ∈ 𝔊.F 1 :=
      fun h => combinatorics_graph_mem_lem_356 _ _ h
  have hc' : ∀ g, (C ∘ c) g ∈ 𝔊.F 1 := fun g => hC (hc g)
  have h1 := tot_deg_mem_of_mvpoly_poly_lem_8 𝔊 hm hc' (fun i => add_mem (hC (hT i)) (hX (.inr i))) 𝓜.dl
  have h2 := tot_deg_mem_of_mvpoly_poly_lem_8 𝔊 hm hc' (fun i => hC (hT i)) 𝓜.dl
  have h5 := 𝔊.mul (𝔊.mul (neg_mem (hC hvb)) (sub_mem h1 h2)) (add_mem (hC hvb) (hX (.inl ())))
  rw [mvpolyPolyDef_930]
  refine hm ?_ h5
  simp only [polyDerivTotDegDef]; push_cast; omega

theorem witt_subspace_mem_lem_534 {Θ vb : S} {v : Φ → S} {ε : Fin s → S} {η η' : S} (hΘ : Θ ∈ 𝔉.F 1)
    (hvb : vb ∈ 𝔉.F 1)
    (core_arithmetic_eq_lem_15176 : ∀ f, v f ∈ 𝔉.F 1) (hε : ∀ i, ε i ∈ 𝔉.F 0) (hη : η ∈ 𝔉.F 0) (val_fld_128 : η' ∈ 𝔉.F 0) (f : Φ) :
    rho 𝓜 c T Θ vb v ε η η' f ∈ 𝔉.F (1 + (IsMvpolyPolyMonoMemPred (𝓜.el f) + 1)) := by
  have h1 := witt_subspace_mem_of_mvpoly_poly_lem_10 𝔉 h_step_hyp_54000 hc (fun i => add_mem (hT i) (h_step_hyp_54000 zero_le_one (hε i)))
    (add_mem hΘ (h_step_hyp_54000 zero_le_one hη)) (𝓜.el f)
  have h2 := 𝔉.mul h1 (add_mem hvb (h_step_hyp_54000 zero_le_one val_fld_128))
  have h3 := 𝔉.mul (witt_subspace_mem_of_mvpoly_poly_lem_10 𝔉 h_step_hyp_54000 hc hT hΘ (𝓜.el f)) hvb
  exact 𝔉.mul (core_arithmetic_eq_lem_15176 _) (sub_mem h2 h3)

end ConvexMeasureNs1734

theorem witt_subspace_mem_of_ideal_lem_4 (I : Ideal S) (c : γ → S) (T : Fin s → S) (Θ vb : S) (v : Φ → S)
    {ε : Fin s → S} {η η' : S}
    (hε : ∀ i, ε i ∈ I) (hη : η ∈ I) (val_fld_128 : η' ∈ I) (f : Φ) : rho 𝓜 c T Θ vb v ε η η' f ∈ I := by
  have hX := witt_subspace_mem_of_mvpoly_poly_lem_48 I c (x := fun i => T i + ε i) (x' := T) (Θ := Θ + η) (witt_fld := Θ)
    (fun i => by simpa using hε i) (by simpa using hη) (𝓜.el f)
  have : rho 𝓜 c T Θ vb v ε η η' f = v (𝓜.inv f) *
      ((mvpolyPolyDef_1352 c (fun i => T i + ε i) (Θ + η) (𝓜.el f) -
      mvpolyPolyDef_1352 c T Θ (𝓜.el f)) * (vb + η') + mvpolyPolyDef_1352 c T Θ (𝓜.el f) * η') := by rw [rho]; ring
  rw [this]
  exact I.mul_mem_left _ (add_mem (I.mul_mem_right _ hX) (I.mul_mem_left _ val_fld_128))

variable {S' : Type} [CommRing S']

theorem witt_subspace_eq_lem_2178 (g : S →+* S') (c : γ → S) (T : Fin s → S) (Θ vb : S) (v : Φ → S) (ε : Fin s → S)
    (η η' : S)
    (f : Φ) : g (rho 𝓜 c T Θ vb v ε η η' f) =
      rho 𝓜 (g ∘ c) (g ∘ T) (g Θ) (g vb) (g ∘ v) (g ∘ ε) (g η) (g η') f := by
  simp only [rho, map_mul, map_sub, map_add, poly_deriv_eq_of_mvpoly_lem_32, Function.comp_def]

theorem poly_deriv_eq_lem_82 (g : S →+* S') (y : Unit ⊕ Fin s → S') (c : γ → S) (T : Fin s → S)
    (Θ abs_ne_zero_lem_124 : S) :
    eval₂Hom g y (mvpolyPolyDerivDef_14 𝓜 c T Θ abs_ne_zero_lem_124) =
        -g abs_ne_zero_lem_124 * (mvpolyPolyDef_1352 (g ∘ c) (fun i => g (T i) + y (.inr i))
      (g Θ + y (.inl ())) 𝓜.W - mvpolyPolyDef_1352 (g ∘ c) (g ∘ T) (g Θ) 𝓜.W -
      mvpolyPolyDef_1352 (g ∘ c) (g ∘ T) (g Θ) (Polynomial.derivative 𝓜.W) * y (.inl ())) := by
  simp only [mvpolyPolyDerivDef_14, map_mul, map_neg, map_sub, map_add, poly_deriv_eq_of_mvpoly_lem_32, Function.comp_def,
      eval₂Hom_C,
    eval₂Hom_X']

theorem witt_subspace_eq_lem_444 (g : S →+* S') (y : Unit ⊕ Fin s → S') (c : γ → S) (T : Fin s → S)
    (vb : S) :
    eval₂Hom g y (mvpolyPolyDef_930 𝓜 c T vb) =
        -g vb * (abelianHeightsDef_36 (g ∘ c) (fun i => g (T i) + y (.inr i)) 𝓜.dl -
      abelianHeightsDef_36 (g ∘ c) (g ∘ T) 𝓜.dl) * (g vb + y (.inl ())) := by
  simp only [mvpolyPolyDef_930, map_mul, map_neg, map_sub, map_add, deriv_sum_eq_of_mvpoly_poly_lem_70, Function.comp_def,
      eval₂Hom_C,
    eval₂Hom_X']

end PolynomialRingsNs504

section Point
variable {p : ℕ} [Fact p.Prime] {γ Φ B : Type} {s : ℕ} (𝓜 : ArtinGaloisNs80 γ s Φ B)

theorem witt_iff_lem {A : Type} [CommRing A] (m : ℕ) (a b : WittVector p A) :
    PolynomialRingsNs1582 (m + 1) a b ↔ WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b := by
  rw [WittJetPolynomials.witt_coeff_iff_lem_8]
  exact ⟨fun h j hj => h j (Nat.lt_succ_of_le hj), fun h j hj => h j (Nat.le_of_lt_succ hj)⟩

theorem witt_subspace_prop_of_witt_poly_lem (lift : WittSubspaceNs704) {A : Type} [CommRing A] [CharP A p] (m : ℕ)
    {c : γ → WittVector p A}
    {T ε : Fin s → WittVector p A} {Θ η η' : WittVector p A} {v : Φ → WittVector p A} (b e : Φ)
    (hP : IsWittSubspacePropPred52 𝓜 c T Θ v) (hinv : ∀ f, v f * v (𝓜.inv f) = 1) (hb : v b * abelianHeightsDef_36 c T 𝓜.dl = 1)
    (he : v e * mvpolyPolyDef_1352 c T Θ (Polynomial.derivative 𝓜.W) = 1)
    (h_step_hyp_17672 : ∀ i, IsNilpotent ((ε i).coeff 0)) (h_step_hyp_27326 : IsNilpotent (η.coeff 0))
    (hη : WittVector.truncate (m + 1) η =
        WittVector.truncate (m + 1) (-v e * (mvpolyPolyDef_1352 c (fun i => T i + ε i)
      (Θ + η) 𝓜.W - mvpolyPolyDef_1352 c T Θ 𝓜.W - mvpolyPolyDef_1352 c T Θ (Polynomial.derivative 𝓜.W) * η)))
    (val_fld_128 : WittVector.truncate (m + 1) η' = WittVector.truncate (m + 1)
      (-v b * (abelianHeightsDef_36 c (fun i => T i + ε i) 𝓜.dl - abelianHeightsDef_36 c T 𝓜.dl) * (v b + η'))) :
    ∃ (witt_fld : WittVector p A) (v' : Φ → WittVector p A), IsWittSubspacePropPred52 𝓜 c (T + ε) witt_fld v' ∧
      ∀ f, PolynomialRingsNs1582 (m + 1) (v' f) (v f * (1 + rho 𝓜 c T Θ (v b) v ε η η' f)) := by
  set tr : WittVector p A →+* TruncatedWittVector p (m + 1) A := WittVector.truncate (m + 1)
  set x : Fin s → WittVector p A := fun i => T i + ε i with hx
  have cc : ∀ w : WittVector p A, WittVector.constantCoeff w = w.coeff 0 := fun _ => rfl
  have h0 : ∀ i, WittVector.constantCoeff (x i) - WittVector.constantCoeff (T i) ∈ nilradical A :=
      fun i => by
    rw [hx, map_add, add_sub_cancel_left, cc]; exact mem_nilradical.2 (h_step_hyp_17672 i)
  have h_le_hyp_6660 : WittVector.constantCoeff (Θ + η) - WittVector.constantCoeff Θ ∈ nilradical A := by
    rw [map_add, add_sub_cancel_left, cc]; exact mem_nilradical.2 h_step_hyp_27326
  have h_step_hyp_31108 : IsUnit (WittVector.constantCoeff (abelianHeightsDef_36 c x 𝓜.dl)) := by
    have h := witt_subspace_mem_of_mvpoly_poly_lem_64 (nilradical A) (WittVector.constantCoeff ∘ c)
        (x := WittVector.constantCoeff ∘ x)
      (x' := WittVector.constantCoeff ∘ T) h0 𝓜.dl
    rw [← deriv_sum_eq_of_mvpoly_poly_lem_70, ← deriv_sum_eq_of_mvpoly_poly_lem_70] at h
    have := (mem_nilradical.1 h).isUnit_add_left_of_commute (hP.1.map WittVector.constantCoeff)
        (Commute.all _ _)
    rwa [add_sub_cancel] at this
  have hD : PolynomialRingsNs1582 (m + 1) ((Polynomial.C (abelianHeightsDef_36 c x 𝓜.dl) * Polynomial.X - 1).eval
      (v b + η')) 0 := by
    rw [witt_iff_lem]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one, map_sub, map_mul, map_one, map_zero, map_add]
    have hb' := congrArg tr hb
    simp only [map_mul, map_one] at hb'
    simp only [map_mul, map_neg, map_sub, map_add] at val_fld_128
    linear_combination (tr (abelianHeightsDef_36 c T 𝓜.dl)) * val_fld_128 +
      (1 - (tr (abelianHeightsDef_36 c x 𝓜.dl) - tr (abelianHeightsDef_36 c T 𝓜.dl)) * (tr (v b) + tr η')) * hb'
  have h_step_hyp_36800 : IsUnit (((Polynomial.derivative
      (Polynomial.C (abelianHeightsDef_36 c x 𝓜.dl) * Polynomial.X - 1)).eval
      (v b + η')).coeff 0) := by
    simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
        zero_mul,
      Polynomial.derivative_X, mul_one, zero_add, Polynomial.derivative_one, sub_zero,
          Polynomial.eval_C]
    exact h_step_hyp_31108
  obtain ⟨d, hd, h_le_hyp_10174⟩ := lift p A (m + 1) _ _ (Nat.succ_pos m) hD h_step_hyp_36800
  have core_arithmetic_eq_lem_3242 : abelianHeightsDef_36 c x 𝓜.dl * d = 1 := by
    simpa [sub_eq_zero] using hd
  have hW : PolynomialRingsNs1582 (m + 1) ((𝓜.W.map (abelianHeightsDef_36 c x)).eval (Θ + η)) 0 := by
    rw [witt_iff_lem, Polynomial.eval_map, map_zero]
    change tr (mvpolyPolyDef_1352 c x (Θ + η) 𝓜.W) = 0
    have h_prod_ne_zero_hyp_6 := congrArg tr hP.2.1
    have matrix_linear_eq_zero_lem_1192 := congrArg tr he
    simp only [map_mul, map_one, map_zero] at h_prod_ne_zero_hyp_6 matrix_linear_eq_zero_lem_1192
    simp only [map_mul, map_neg, map_sub] at hη
    linear_combination (tr (mvpolyPolyDef_1352 c T Θ (Polynomial.derivative 𝓜.W))) * hη -
      (tr (mvpolyPolyDef_1352 c x (Θ + η) 𝓜.W)) * matrix_linear_eq_zero_lem_1192 +
      (tr (v e) * tr (mvpolyPolyDef_1352 c T Θ (Polynomial.derivative 𝓜.W))) * h_prod_ne_zero_hyp_6 +
      (tr (mvpolyPolyDef_1352 c T Θ (Polynomial.derivative 𝓜.W)) * tr η) * matrix_linear_eq_zero_lem_1192
  have h_le_hyp_8298 : IsUnit (((Polynomial.derivative (𝓜.W.map (abelianHeightsDef_36 c x))).eval (Θ + η)).coeff 0) := by
    rw [Polynomial.derivative_map, Polynomial.eval_map]
    change IsUnit (WittVector.constantCoeff (mvpolyPolyDef_1352 c x (Θ + η) (Polynomial.derivative 𝓜.W)))
    have h := witt_subspace_mem_of_mvpoly_poly_lem_48 (nilradical A) (WittVector.constantCoeff ∘ c)
        (x := WittVector.constantCoeff ∘ x)
      (x' := WittVector.constantCoeff ∘ T) h0 h_le_hyp_6660 (Polynomial.derivative 𝓜.W)
    rw [← poly_deriv_eq_of_mvpoly_lem_32, ← poly_deriv_eq_of_mvpoly_lem_32] at h
    have hu : IsUnit (mvpolyPolyDef_1352 c T Θ (Polynomial.derivative 𝓜.W)) :=
        IsUnit.of_mul_eq_one_right (v e) he
    have := (mem_nilradical.1 h).isUnit_add_left_of_commute (hu.map WittVector.constantCoeff)
        (Commute.all _ _)
    rwa [add_sub_cancel] at this
  obtain ⟨witt_fld, h_ne_zero_hyp_1552, h_step_hyp_18468⟩ := lift p A (m + 1) _ _ (Nat.succ_pos m) hW h_le_hyp_8298
  rw [Polynomial.eval_map] at h_ne_zero_hyp_1552
  refine ⟨witt_fld, fun f => d * mvpolyPolyDef_1352 c x witt_fld (𝓜.el f), ⟨IsUnit.of_mul_eq_one d core_arithmetic_eq_lem_3242, h_ne_zero_hyp_1552, fun f => ?_⟩,
      fun f => ?_⟩
  · change abelianHeightsDef_36 c x 𝓜.dl * (d * mvpolyPolyDef_1352 c x witt_fld (𝓜.el f)) = mvpolyPolyDef_1352 c x witt_fld (𝓜.el f)
    rw [← mul_assoc, core_arithmetic_eq_lem_3242, one_mul]
  · rw [witt_iff_lem] at h_le_hyp_10174 h_step_hyp_18468 ⊢
    have h_le_hyp_4608 : tr (mvpolyPolyDef_1352 c x witt_fld (𝓜.el f)) = tr (mvpolyPolyDef_1352 c x (Θ + η) (𝓜.el f)) := by
      rw [poly_deriv_eq_of_mvpoly_lem_32, poly_deriv_eq_of_mvpoly_lem_32, h_step_hyp_18468]
    have hinv' := congrArg tr (hinv f)
    have hPf := congrArg tr (hP.2.2 f)
    have hb' := congrArg tr hb
    simp only [map_mul, map_one] at hinv' hPf hb'
    rw [map_mul, h_le_hyp_10174, h_le_hyp_4608]
    simp only [rho, ← hx, map_mul, map_add, map_sub, map_one]
    linear_combination (-(tr (mvpolyPolyDef_1352 c x (Θ + η) (𝓜.el f)) * (tr (v b) + tr η')) +
      tr (mvpolyPolyDef_1352 c T Θ (𝓜.el f)) * tr (v b)) * hinv' + (-tr (v b)) * hPf + tr (v f) * hb'

end Point

section Weight
variable {p : ℕ} [Fact p.Prime]

def wittSubspaceDef_158 (p : ℕ) (S : Type) [CommRing S] (κ : Type) (n : ℕ) : WittJetPolynomials.FilteredRingGrading (CoreArithmeticNs16 S fun _ : κ => n) :=
  WittJetPolynomials.mvpolyPolyDef_300 S fun v => -(primeDef_202 p v : ℤ)

theorem witt_subspace_mem_lem_132 {S κ : Type} [CommRing S] {n : ℕ} (P : CoreArithmeticNs16 S fun _ : κ => n) :
    P ∈ (wittSubspaceDef_158 p S κ n).F 0 := by
  have := (WittJetPolynomials.polynomial_rings_iff_of_mvpoly_poly_lem_128 (R := S) (w := primeDef_202 p) (s := 0) (P := P)).2 fun a _ =>
      Nat.zero_le _
  simpa [wittSubspaceDef_158] using this

theorem witt_subspace_mem_lem_386 {S κ : Type} [CommRing S] [Fintype κ] [DecidableEq κ] {m j : ℕ}
    {P : CoreArithmeticNs16 S fun _ : κ => m + 1} (h : P ∈ IsSubmoduleAbsLePred4 p (fun _ : κ => m + 1) S 1 ((p : ℝ) ^ j / p ^ m)) :
    P ∈ (wittSubspaceDef_158 p S κ (m + 1)).F (-1 * (p : ℤ) ^ j) := by
  have hw : WittJetPolynomials.PolynomialRingsNs1090 (primeDef_202 p) (p ^ j) P := fun a ha => by
    have h1 : (p : ℝ) ^ j / p ^ m ≤ deg_ne_lem p 1 a :=
        ((mem_restrictSupport_iff _).1 h) (Finset.mem_coe.2 ha)
    have h2 := witt_subspace_eq_of_prime_lem_90 (p := p) a
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have key : (p : ℝ) ^ j / p ^ m * p ^ (m + 1) = p ^ j * p := by field_simp; ring
    have h3 : (p : ℝ) ^ j * p ≤ (Finsupp.weight (primeDef_202 p) a : ℝ) * p := by
      rw [← key, ← h2]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
    exact_mod_cast le_of_mul_le_mul_right h3 hp
  have := (WittJetPolynomials.polynomial_rings_iff_of_mvpoly_poly_lem_128 (R := S) (w := primeDef_202 p) (s := p ^ j)).2 hw
  simpa [wittSubspaceDef_158] using this

theorem coeff_mem_lem_70 {S κ : Type} [CommRing S] {m j : ℕ} (i : κ) (hj : j ≤ m) :
    (threeSiteGhzOrWittVar p (fun _ : κ => m + 1) S i).coeff j ∈ (wittSubspaceDef_158 p S κ (m + 1)).F (-1 * (p : ℤ) ^ j) := by
  have h : (threeSiteGhzOrWittVar p (fun _ : κ => m + 1) S i).coeff j = X ⟨(i, j), Nat.lt_succ_of_le hj⟩ := by
    simp [threeSiteGhzOrWittVar, hj]
  rw [h]
  have := WittJetPolynomials.polynomial_rings_mem_lem_580 (R := S) (fun v : ConvexMeasureNs106 (fun _ : κ => m + 1) => -(primeDef_202 p v : ℤ))
      ⟨(i, j), Nat.lt_succ_of_le hj⟩
  simpa [primeDef_202, wittSubspaceDef_158] using this

theorem witt_coeff_eq_lem_18 {S A κ : Type} [CommRing S] [CommRing A] {m : ℕ} (g : S →+* A)
    (ε : κ → WittVector p A) (i : κ) :
    WittVector.truncate (m + 1) (WittVector.map
        (eval₂Hom g fun x : ConvexMeasureNs106 (fun _ : κ => m + 1) => (ε x.1.1).coeff x.1.2)
      (threeSiteGhzOrWittVar p (fun _ : κ => m + 1) S i)) = WittVector.truncate (m + 1) (ε i) := by
  refine WittJetPolynomials.witt_coeff_iff_lem_8.2 fun j hj => ?_
  rw [WittVector.map_coeff]
  have h : (threeSiteGhzOrWittVar p (fun _ : κ => m + 1) S i).coeff j = X ⟨(i, j), Nat.lt_succ_of_le hj⟩ := by
    simp [threeSiteGhzOrWittVar, hj]
  rw [h]
  exact eval₂Hom_X' _ _ _

theorem coeff_prop_lem_26 {A κ K : Type} [CommRing A] [Field K] [Algebra K A] [Fintype κ]
    [DecidableEq κ]
    {m t : ℕ} (ε : ArtinGaloisNs1088 p κ A) (hε : ∀ J : CombinatoricsGraphNs4 fun _ : κ => m + 1, (t : ℝ) ≤ deg_ne_lem p 1 J →
        ev K _ ε (monomial J 1) = 0)
    (x : ConvexMeasureNs106 (fun _ : κ => m + 1)) : IsNilpotent ((ε x.1.1).coeff x.1.2) := by
  refine ⟨t * p ^ (m + 1), ?_⟩
  have IsPolyCoeffNatDegLePred6 : (t : ℝ) ≤ deg_ne_lem p 1 (Finsupp.single x (t * p ^ (m + 1))) := by
    have h2 := witt_subspace_eq_of_prime_lem_90 (p := p) (Finsupp.single x (t * p ^ (m + 1)))
    have hw : Finsupp.weight (primeDef_202 p) (Finsupp.single x (t * p ^ (m + 1))) =
        t * p ^ (m + 1) * p ^ x.1.2 := by
      rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
      simp [primeDef_202, smul_eq_mul]
    rw [hw] at h2
    push_cast at h2
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    have hpn : (0 : ℝ) < (p : ℝ) ^ (m + 1) := by positivity
    have h_step_hyp_45606 : deg_ne_lem p 1 (Finsupp.single x (t * p ^ (m + 1))) = t * ((p : ℝ) ^ x.1.2 * p) := by
      apply mul_right_cancel₀ hpn.ne'
      rw [h2]; ring
    rw [h_step_hyp_45606]
    exact le_mul_of_one_le_right (Nat.cast_nonneg t)
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hp1) hp1)
  have h0 := hε _ IsPolyCoeffNatDegLePred6
  simp only [ev, aeval_monomial, map_one, one_mul] at h0
  rwa [Finsupp.prod_single_index (by simp)] at h0

end Weight

end Arithmetic2.V.WittSubspaceNs48.WittSubspaceEvalNs4
