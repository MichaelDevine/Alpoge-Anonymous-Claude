import Proofs.WittVector.WittMvpolyRingHom38
import Proofs.WittVector.WittPolyPrime2

noncomputable section

namespace aux_sym_4781.AuxNs6637
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

section h_step_6098
variable {p : ℕ} [Fact p.Prime]

def wittDef_27 {S : Type} [CommRing S] (Φ : aux_sym_6310.aux_sym_6440 S) (m : ℕ) : aux_sym_6310.aux_sym_6440 (WittVector p S) where
  F γ := { carrier := {a | aux_sym_6310.aux_sym_3264 Φ γ m a}
           zero_mem' := aux_sym_6310.aux_sym_3264.aux_sym_256
           add_mem' := fun ha hb => aux_sym_6310.aux_sym_3264.add ha hb
           neg_mem' := fun ha => aux_sym_6310.aux_sym_3264.aux_sym_191 ha }
  one := aux_sym_6310.aux_sym_3264.aux_sym_62
  mul := fun ha hb => aux_sym_6310.aux_sym_3264.mul ha hb

theorem aux_mono_lem_36 {S : Type} [CommRing S] {Φ : aux_sym_6310.aux_sym_6440 S} (hΦ : Monotone Φ.F) (m : ℕ) :
    Monotone (wittDef_27 (p := p) Φ m).F := fun _ _ h _ ha => aux_sym_6310.aux_sym_3264.mono hΦ ha h

def auxDef_1622 (p : ℕ) (S : Type) [CommRing S] (κ : Type) (n : ℕ) : aux_sym_6310.aux_sym_6440 (AuxStruct4 S fun _ : κ => n) :=
  aux_sym_6310.mvpolyFinsetFinsuppDef_3 S fun v => -aux_sym_8158 p v

omit [Fact p.Prime] in
private theorem finsupp_eq_lem_12 {ι : Type} {dep : ι → ℕ} (a : aux_sym_87 dep) :
    Finsupp.weight (fun v : aux_sym_384 dep => -aux_sym_8158 p v) a = -Finsupp.weight (aux_sym_8158 p) a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_neg, Finset.sum_neg_distrib]

omit [Fact p.Prime] in
theorem aux_mem_lem_682 {S κ : Type} [CommRing S] {n : ℕ} (P : AuxStruct4 S fun _ : κ => n) :
    P ∈ (auxDef_1622 p S κ n).F 0 := by
  refine aux_sym_6310.finsupp_iff_of_mvpoly_lem_3.2 fun a _ => ?_
  rw [finsupp_eq_lem_12, neg_nonpos]
  exact finsupp_le_lem_15 a

theorem aux_mem_lem_1620 {S κ : Type} [CommRing S] [Finite κ] {m j : ℕ}
    {P : AuxStruct4 S fun _ : κ => m + 1} (h : P ∈ submoduleDef_52 p (fun _ : κ => m + 1) S 1 ((p : ℝ) ^ j / p ^ m)) :
    P ∈ (auxDef_1622 p S κ (m + 1)).F (-1 * (p : ℤ) ^ j) := by
  refine aux_sym_6310.finsupp_iff_of_mvpoly_lem_3.2 fun a ha => ?_
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h1 : (p : ℝ) ^ j / p ^ m ≤ aux_sym_377 p 1 a :=
    (mem_restrictSupport_iff _).1 h (Finset.mem_coe.2 ha)
  have h2 : (p : ℝ) ^ j * p ≤ p * Finsupp.weight (aux_sym_8158 p) a := by
    rw [← aux_eq_lem_10467]
    calc (p : ℝ) ^ j * p = p ^ j / p ^ m * p ^ (m + 1) := by field_simp; ring
      _ ≤ aux_sym_377 p 1 a * p ^ (m + 1) := by gcongr
  have h3 : (p : ℝ) ^ j ≤ Finsupp.weight (aux_sym_8158 p) a :=
    le_of_mul_le_mul_left (by linarith) hp
  have h4 : (p : ℤ) ^ j ≤ Finsupp.weight (aux_sym_8158 p) a := by exact_mod_cast h3
  rw [finsupp_eq_lem_12]
  linarith

omit [Fact p.Prime] in
theorem coeff_mem_lem_23 {S κ : Type} [CommRing S] {m j : ℕ} (i : κ) (hj : j ≤ m) :
    (aux_sym_3790 p (fun _ : κ => m + 1) S i).coeff j ∈ (auxDef_1622 p S κ (m + 1)).F (-1 * (p : ℤ) ^ j) := by
  have h : (aux_sym_3790 p (fun _ : κ => m + 1) S i).coeff j = X ⟨(i, j), Nat.lt_succ_of_le hj⟩ := by
    simp [aux_sym_3790, hj]
  rw [h]
  simpa [aux_sym_8158, auxDef_1622] using
    aux_sym_6310.aux_mem_lem_2527 (R := S) (fun v : aux_sym_384 (fun _ : κ => m + 1) => -aux_sym_8158 p v)
      ⟨(i, j), Nat.lt_succ_of_le hj⟩

theorem witt_coeff_eq_of_ring_hom_lem_2 {S A κ : Type} [CommRing S] [CommRing A] {m : ℕ} (g : S →+* A)
    (ε : κ → WittVector p A) (i : κ) :
    WittVector.truncate (m + 1)
        (WittVector.map (eval₂Hom g fun x : aux_sym_384 (fun _ : κ => m + 1) => (ε x.1.1).coeff x.1.2)
          (aux_sym_3790 p (fun _ : κ => m + 1) S i)) = WittVector.truncate (m + 1) (ε i) := by
  refine aux_sym_6310.witt_coeff_iff_lem_4.2 fun j hj => ?_
  have h : (aux_sym_3790 p (fun _ : κ => m + 1) S i).coeff j = X ⟨(i, j), Nat.lt_succ_of_le hj⟩ := by
    simp [aux_sym_3790, hj]
  rw [WittVector.map_coeff, h]
  exact eval₂Hom_X' _ _ _

theorem coeff_lem_43 {A κ K : Type} [CommRing A] [Field K] [Algebra K A] [Finite κ]
    {m t : ℕ} (ε : aux_sym_3628 p κ A)
    (hε : ∀ J : aux_sym_87 fun _ : κ => m + 1, (t : ℝ) ≤ aux_sym_377 p 1 J → ev K _ ε (monomial J 1) = 0)
    (x : aux_sym_384 (fun _ : κ => m + 1)) : IsNilpotent ((ε x.1.1).coeff x.1.2) := by
  refine ⟨t * p ^ (m + 1), ?_⟩
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have aux_sym_8921 : (t : ℝ) ≤ aux_sym_377 p 1 (Finsupp.single x (t * p ^ (m + 1))) := by
    have h := aux_eq_lem_10467 (p := p) (m + 1) (Finsupp.single x (t * p ^ (m + 1)))
    rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp), nsmul_eq_mul, aux_sym_8158] at h
    push_cast at h
    have hd : aux_sym_377 p 1 (Finsupp.single x (t * p ^ (m + 1))) = t * (p * p ^ x.1.2) := by
      apply mul_right_cancel₀ (pow_pos (by linarith : (0 : ℝ) < p) (m + 1)).ne'
      rw [h]; ring
    rw [hd]
    exact le_mul_of_one_le_right t.cast_nonneg
      (one_le_mul_of_one_le_of_one_le hp1 (one_le_pow₀ hp1))
  have h0 := hε _ aux_sym_8921
  simp only [ev, aeval_monomial, map_one, one_mul] at h0
  rwa [Finsupp.prod_single_index (by simp)] at h0

end h_step_6098

def mvpolyPolyCoeffDef_14 {σ : Type} (a : Polynomial (MvPolynomial σ ℤ)) : ℕ :=
  a.support.sup fun k => (a.coeff k).totalDegree + k

def mvpolyIdealFinsetDef_13 (ν κ A : Type) [CommRing A] [Fintype ν] : Ideal (MvPolynomial (ν ⊕ κ) A) where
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

def idealDef_7 {R : Type} [CommRing R] (𝔉 : aux_sym_6310.aux_sym_6440 R) (htop : ∀ a, a ∈ 𝔉.F 0) (x : ℤ) : Ideal R where
  carrier := 𝔉.F x
  zero_mem' := zero_mem _
  add_mem' := add_mem
  smul_mem' := fun c a ha => by simpa using 𝔉.mul (htop c) ha

section evaluation
variable {γ ι B B' : Type} [CommRing B] [CommRing B']

theorem of_mvpoly_lem_168 (g : B →+* B') (c : γ → B) (x : ι → B) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    g (aux_sym_416 c x Q) = aux_sym_416 (g ∘ c) (g ∘ x) Q := by
  change (g.comp (eval₂Hom (Int.castRingHom B) (Sum.elim c x))) Q = _
  rw [comp_eval₂Hom, RingHom.ext_int (g.comp (Int.castRingHom B)) (Int.castRingHom B')]
  have : (fun i => g (Sum.elim c x i)) = Sum.elim (g ∘ c) (g ∘ x) :=
    funext fun i => by cases i <;> rfl
  rw [this]
  rfl

theorem eq_of_mvpoly_poly_lem_26 (g : B →+* B') (c : γ → B) (x : ι → B) (Θ : B)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    g (mvpolyPolyEvalDef_8 c x Θ a) = mvpolyPolyEvalDef_8 (g ∘ c) (g ∘ x) (g Θ) a := by
  rw [mvpolyPolyEvalDef_8, Polynomial.hom_eval₂, mvpolyPolyEvalDef_8]
  congr 1
  exact RingHom.ext fun Q => of_mvpoly_lem_168 g c x Q

private theorem mvpoly_mem_lem_14 (𝔉 : aux_sym_6310.aux_sym_6440 B) (h_step_47793 : Monotone 𝔉.F) {c : γ → B} {x : ι → B}
    (hc : ∀ g, c g ∈ 𝔉.F 1) (hx : ∀ i, x i ∈ 𝔉.F 1) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    aux_sym_416 c x Q ∈ 𝔉.F Q.totalDegree := by
  rw [aux_sym_416, coe_eval₂Hom, eval₂_eq]
  refine sum_mem fun a ha => ?_
  have aux_sym_6589 : ∀ v, Sum.elim c x v ∈ 𝔉.F 1 := fun v => by cases v <;> simp [hc, hx]
  have h := 𝔉.mul (aux_sym_6310.aux_sym_6440.aux_lem_279 𝔉 (Q.coeff a))
    (aux_sym_6310.aux_sym_6440.aux_decl_100 𝔉 fun i (_ : i ∈ a.support) => aux_sym_6310.aux_sym_6440.pow 𝔉 (aux_sym_6589 i) (a i))
  refine h_step_47793 ?_ (by simpa using h)
  have := le_totalDegree ha
  rw [Finsupp.sum] at this
  exact_mod_cast this

private theorem mem_of_mvpoly_poly_lem (𝔉 : aux_sym_6310.aux_sym_6440 B) (h_step_47793 : Monotone 𝔉.F) {c : γ → B} {x : ι → B} {Θ : B}
    (hc : ∀ g, c g ∈ 𝔉.F 1) (hx : ∀ i, x i ∈ 𝔉.F 1) (hΘ : Θ ∈ 𝔉.F 1)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    mvpolyPolyEvalDef_8 c x Θ a ∈ 𝔉.F (mvpolyPolyCoeffDef_14 a) := by
  rw [mvpolyPolyEvalDef_8, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine sum_mem fun k hk => h_step_47793 ?_ (𝔉.mul (mvpoly_mem_lem_14 𝔉 h_step_47793 hc hx (a.coeff k))
    (by simpa using aux_sym_6310.aux_sym_6440.pow 𝔉 hΘ k))
  exact_mod_cast Finset.le_sup (f := fun k => (a.coeff k).totalDegree + k) hk

private theorem mem_of_mvpoly_ideal_lem_16 (I : Ideal B) (c : γ → B) {x x' : ι → B} (hx : ∀ i, x i - x' i ∈ I)
    (Q : MvPolynomial (γ ⊕ ι) ℤ) : aux_sym_416 c x Q - aux_sym_416 c x' Q ∈ I := by
  have h : Ideal.Quotient.mk I ∘ x = Ideal.Quotient.mk I ∘ x' :=
    funext fun i => Ideal.Quotient.eq.2 (hx i)
  rw [← Ideal.Quotient.eq, of_mvpoly_lem_168, of_mvpoly_lem_168, h]

private theorem mem_of_mvpoly_poly_lem_5 (I : Ideal B) (c : γ → B) {x x' : ι → B} {Θ aux_sym_2771 : B}
    (hx : ∀ i, x i - x' i ∈ I) (hΘ : Θ - aux_sym_2771 ∈ I) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    mvpolyPolyEvalDef_8 c x Θ a - mvpolyPolyEvalDef_8 c x' aux_sym_2771 a ∈ I := by
  have h : Ideal.Quotient.mk I ∘ x = Ideal.Quotient.mk I ∘ x' :=
    funext fun i => Ideal.Quotient.eq.2 (hx i)
  rw [← Ideal.Quotient.eq, eq_of_mvpoly_poly_lem_26, eq_of_mvpoly_poly_lem_26, h, Ideal.Quotient.eq.2 hΘ]

private theorem mvpoly_mem_lem_35 {ν κ A : Type} [CommRing A] [Fintype ν] (k : κ) :
    (X (.inr k) : MvPolynomial (ν ⊕ κ) A) ∈ mvpolyIdealFinsetDef_13 ν κ A := by
  classical
  intro a ha
  rw [mem_support_iff, coeff_X] at ha
  split_ifs at ha with h
  · exact .inl ⟨k, by simp [← h]⟩
  · exact absurd rfl ha

private theorem mvpoly_mem_lem_5 {ν κ A : Type} [CommRing A] [Fintype ν] (u : ν) :
    (X (.inl u) : MvPolynomial (ν ⊕ κ) A) ^ 2 ∈ mvpolyIdealFinsetDef_13 ν κ A := by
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

private theorem poly_mem_of_mvpoly_lem {ν κ A : Type} [CommRing A] [Fintype ν] (u : ν)
    (c : γ → MvPolynomial (ν ⊕ κ) A) (x : ι → MvPolynomial (ν ⊕ κ) A)
    (Θ : MvPolynomial (ν ⊕ κ) A) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    mvpolyPolyEvalDef_8 c x (Θ + X (.inl u)) a - mvpolyPolyEvalDef_8 c x Θ a -
      mvpolyPolyEvalDef_8 c x Θ (Polynomial.derivative a) * X (.inl u) ∈ mvpolyIdealFinsetDef_13 ν κ A := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have hy : Ideal.Quotient.mk (mvpolyIdealFinsetDef_13 ν κ A) (X (.inl u)) ^ 2 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact mvpoly_mem_lem_5 u
  rw [map_sub, map_sub, map_mul, eq_of_mvpoly_poly_lem_26, eq_of_mvpoly_poly_lem_26, eq_of_mvpoly_poly_lem_26, map_add]
  simp only [mvpolyPolyEvalDef_8, ← Polynomial.eval_map]
  rw [Polynomial.eval_add_of_sq_eq_zero _ _ _ hy, Polynomial.derivative_map]
  ring

end evaluation

section equations
variable {γ Φ B : Type} {s : ℕ} (𝓜 : aux_sym_8528.AuxNs6735 γ s Φ B)

def mvpolyPolyDef_8 : ℕ :=
  max (1 + max (mvpolyPolyCoeffDef_14 𝓜.W) (mvpolyPolyCoeffDef_14 (Polynomial.derivative 𝓜.W)))
    (2 + 𝓜.dl.totalDegree)

def finsetDef_133 [Fintype Φ] : ℕ :=
  Finset.univ.sup (fun f => mvpolyPolyCoeffDef_14 (𝓜.el f)) + 2 + 2 * mvpolyPolyDef_8 𝓜

variable {S : Type} [CommRing S]

def mvpolyPolyDef_7 (c : γ → S) (T : Fin s → S) (Θ aux_sym_4032 : S) : MvPolynomial (Unit ⊕ Fin s) S :=
  -C aux_sym_4032 * (mvpolyPolyEvalDef_8 (C ∘ c) (fun i => C (T i) + X (.inr i)) (C Θ + X (.inl ())) 𝓜.W -
    mvpolyPolyEvalDef_8 (C ∘ c) (C ∘ T) (C Θ) 𝓜.W -
    mvpolyPolyEvalDef_8 (C ∘ c) (C ∘ T) (C Θ) (Polynomial.derivative 𝓜.W) * X (.inl ()))

def mvpolyDef_221 (c : γ → S) (T : Fin s → S) (vb : S) : MvPolynomial (Unit ⊕ Fin s) S :=
  -C vb * (aux_sym_416 (C ∘ c)
      (fun i => C (T i) + X (.inr i)) 𝓜.dl - aux_sym_416 (C ∘ c) (C ∘ T) 𝓜.dl) *
    (C vb + X (.inl ()))

def aux_sym_7793 (c : γ → S) (T : Fin s → S) (Θ vb : S) (v : Φ → S) (ε : Fin s → S) (η η' : S) (f : Φ) :
    S :=
  v (𝓜.inv f) *
    (mvpolyPolyEvalDef_8 c
        (fun i => T i + ε i) (Θ + η) (𝓜.el f) * (vb + η') - mvpolyPolyEvalDef_8 c T Θ (𝓜.el f) * vb)

theorem aux_mem_lem_1975 (c : γ → S) (T : Fin s → S) (Θ aux_sym_4032 : S) :
    mvpolyPolyDef_7 𝓜 c T Θ aux_sym_4032 ∈ mvpolyIdealFinsetDef_13 Unit (Fin s) S := by
  have h1 := mem_of_mvpoly_poly_lem_5 (mvpolyIdealFinsetDef_13 Unit (Fin s) S) (C ∘ c)
    (x := fun i => C (T i) + X (.inr i)) (x' := C ∘ T) (Θ := C Θ + X (.inl ()))
    (aux_sym_2771 := C Θ + X (.inl ()))
    (fun i => by simpa using mvpoly_mem_lem_35 (ν := Unit) (A := S) i) (by simp) 𝓜.W
  have h2 := poly_mem_of_mvpoly_lem (κ := Fin s) () (C ∘ c) (C ∘ T) (C Θ) 𝓜.W
  rw [mvpolyPolyDef_7]
  convert Ideal.mul_mem_left _ (-C aux_sym_4032) (add_mem h1 h2) using 2
  ring

theorem aux_mem_lem_1377 (c : γ → S) (T : Fin s → S) (vb : S) :
    mvpolyDef_221 𝓜 c T vb ∈ mvpolyIdealFinsetDef_13 Unit (Fin s) S := by
  have h := mem_of_mvpoly_ideal_lem_16 (mvpolyIdealFinsetDef_13 Unit (Fin s) S) (C ∘ c)
    (x := fun i => C (T i) + X (.inr i)) (x' := C ∘ T)
    (fun i => by simpa using mvpoly_mem_lem_35 (ν := Unit) (A := S) i) 𝓜.dl
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h)

section aux_sym_4185
variable (𝔉 : aux_sym_6310.aux_sym_6440 S) (h_step_47793 : Monotone 𝔉.F) {c : γ → S} {T : Fin s → S}
include h_step_47793

theorem aux_mem_lem_2393 (hc : ∀ g, c g ∈ 𝔉.F 1) (hT : ∀ i, T i ∈ 𝔉.F 1) {Θ aux_sym_4032 : S}
    (hΘ : Θ ∈ 𝔉.F 1) (h_step_45439 : aux_sym_4032 ∈ 𝔉.F 1) :
    mvpolyPolyDef_7 𝓜 c T Θ aux_sym_4032 ∈ (auxDef_10656 𝔉 0).F (mvpolyPolyDef_8 𝓜) := by
  have hm := aux_mono_lem_61 h_step_47793 (σ := Unit ⊕ Fin s) 0
  have hX : ∀ v, (X v : MvPolynomial (Unit ⊕ Fin s) S) ∈ (auxDef_10656 𝔉 0).F 1 :=
    fun v => hm zero_le_one (aux_mem_lem_874 v (by simp))
  have hC : ∀ {z}, z ∈ 𝔉.F 1 → (C z : MvPolynomial (Unit ⊕ Fin s) S) ∈ (auxDef_10656 𝔉 0).F 1 :=
    aux_mem_lem_2498 0
  have hc' : ∀ g, (C ∘ c) g ∈ (auxDef_10656 𝔉 0).F 1 := fun g => hC (hc g)
  have h1 := mem_of_mvpoly_poly_lem _ hm hc' (fun i => add_mem (hC (hT i)) (hX (.inr i)))
    (add_mem (hC hΘ) (hX (.inl ()))) 𝓜.W
  have h2 := mem_of_mvpoly_poly_lem _ hm hc' (fun i => hC (hT i)) (hC hΘ) 𝓜.W
  have h3 := (auxDef_10656 𝔉 0).mul
    (mem_of_mvpoly_poly_lem _ hm hc' (fun i => hC (hT i)) (hC hΘ) (Polynomial.derivative 𝓜.W))
    (aux_mem_lem_874 (Φ := 𝔉) (w := 0) (x := 0) (.inl ()) (by simp))
  have hle := le_max_left (mvpolyPolyCoeffDef_14 𝓜.W : ℤ) (mvpolyPolyCoeffDef_14 (Polynomial.derivative 𝓜.W))
  have h4 := sub_mem (sub_mem (hm hle h1) (hm hle h2)) (hm (by simp) h3)
  refine hm ?_ ((auxDef_10656 𝔉 0).mul (neg_mem (hC h_step_45439)) h4)
  simp only [mvpolyPolyDef_8]
  push_cast
  omega

theorem aux_mem_lem_1701 (hc : ∀ g, c g ∈ 𝔉.F 1) (hT : ∀ i, T i ∈ 𝔉.F 1) {vb : S}
    (hvb : vb ∈ 𝔉.F 1) : mvpolyDef_221 𝓜 c T vb ∈ (auxDef_10656 𝔉 0).F (mvpolyPolyDef_8 𝓜) := by
  have hm := aux_mono_lem_61 h_step_47793 (σ := Unit ⊕ Fin s) 0
  have hX : ∀ v, (X v : MvPolynomial (Unit ⊕ Fin s) S) ∈ (auxDef_10656 𝔉 0).F 1 :=
    fun v => hm zero_le_one (aux_mem_lem_874 v (by simp))
  have hC : ∀ {z}, z ∈ 𝔉.F 1 → (C z : MvPolynomial (Unit ⊕ Fin s) S) ∈ (auxDef_10656 𝔉 0).F 1 :=
    aux_mem_lem_2498 0
  have hc' : ∀ g, (C ∘ c) g ∈ (auxDef_10656 𝔉 0).F 1 := fun g => hC (hc g)
  have h1 := mvpoly_mem_lem_14 _ hm hc' (fun i => add_mem (hC (hT i)) (hX (.inr i))) 𝓜.dl
  have h2 := mvpoly_mem_lem_14 _ hm hc' (fun i => hC (hT i)) 𝓜.dl
  refine hm ?_ ((auxDef_10656 𝔉 0).mul ((auxDef_10656 𝔉 0).mul (neg_mem (hC hvb)) (sub_mem h1 h2))
    (add_mem (hC hvb) (hX (.inl ()))))
  simp only [mvpolyPolyDef_8]
  push_cast
  omega

theorem aux_mem_lem_2264 (hc : ∀ g, c g ∈ 𝔉.F 1) (hT : ∀ i, T i ∈ 𝔉.F 1) {Θ vb : S} {v : Φ → S}
    {ε : Fin s → S} {η η' : S} (hΘ : Θ ∈ 𝔉.F 1) (hvb : vb ∈ 𝔉.F 1) (aux_sym_6589 : ∀ f, v f ∈ 𝔉.F 1)
    (hε : ∀ i, ε i ∈ 𝔉.F 0) (hη : η ∈ 𝔉.F 0) (aux_sym_600 : η' ∈ 𝔉.F 0) (f : Φ) :
    aux_sym_7793 𝓜 c T Θ vb v ε η η' f ∈ 𝔉.F (1 + (mvpolyPolyCoeffDef_14 (𝓜.el f) + 1)) := by
  have h1 := mem_of_mvpoly_poly_lem 𝔉 h_step_47793 hc (fun i => add_mem (hT i) (h_step_47793 zero_le_one (hε i)))
    (add_mem hΘ (h_step_47793 zero_le_one hη)) (𝓜.el f)
  have h2 := 𝔉.mul h1 (add_mem hvb (h_step_47793 zero_le_one aux_sym_600))
  have h3 := 𝔉.mul (mem_of_mvpoly_poly_lem 𝔉 h_step_47793 hc hT hΘ (𝓜.el f)) hvb
  exact 𝔉.mul (aux_sym_6589 _) (sub_mem h2 h3)

end aux_sym_4185

theorem mem_of_ideal_lem_14 (I : Ideal S) (c : γ → S) (T : Fin s → S) (Θ vb : S) (v : Φ → S)
    {ε : Fin s → S} {η η' : S} (hε : ∀ i, ε i ∈ I) (hη : η ∈ I) (aux_sym_600 : η' ∈ I) (f : Φ) :
    aux_sym_7793 𝓜 c T Θ vb v ε η η' f ∈ I := by
  have h := mem_of_mvpoly_poly_lem_5 I c (x := fun i => T i + ε i) (x' := T) (Θ := Θ + η) (aux_sym_2771 := Θ)
    (fun i => by simpa using hε i) (by simpa using hη) (𝓜.el f)
  have : aux_sym_7793 𝓜 c T Θ vb v ε η η' f = v (𝓜.inv f) *
      ((mvpolyPolyEvalDef_8 c (fun i => T i + ε i) (Θ + η) (𝓜.el f) -
          mvpolyPolyEvalDef_8 c T Θ (𝓜.el f)) * (vb + η') +
        mvpolyPolyEvalDef_8 c T Θ (𝓜.el f) * η') := by
    rw [aux_sym_7793]; ring
  rw [this]
  exact I.mul_mem_left _ (add_mem (I.mul_mem_right _ h) (I.mul_mem_left _ aux_sym_600))

variable {S' : Type} [CommRing S']

theorem of_ring_hom_lem_140 (g : S →+* S') (c : γ → S) (T : Fin s → S) (Θ vb : S) (v : Φ → S) (ε : Fin s → S)
    (η η' : S) (f : Φ) : g (aux_sym_7793 𝓜 c T Θ vb v ε η η' f) =
      aux_sym_7793 𝓜 (g ∘ c) (g ∘ T) (g Θ) (g vb) (g ∘ v) (g ∘ ε) (g η) (g η') f := by
  simp only [aux_sym_7793, map_mul, map_sub, map_add, eq_of_mvpoly_poly_lem_26, Function.comp_def]

theorem poly_eval_of_ring_hom_lem (g : S →+* S') (y : Unit ⊕ Fin s → S') (c : γ → S) (T : Fin s → S)
    (Θ aux_sym_4032 : S) :
    eval₂Hom g y (mvpolyPolyDef_7 𝓜 c T Θ aux_sym_4032) =
      -g aux_sym_4032 * (mvpolyPolyEvalDef_8 (g ∘ c) (fun i => g (T i) + y (.inr i)) (g Θ + y (.inl ())) 𝓜.W -
        mvpolyPolyEvalDef_8 (g ∘ c) (g ∘ T) (g Θ) 𝓜.W -
        mvpolyPolyEvalDef_8 (g ∘ c) (g ∘ T) (g Θ) (Polynomial.derivative 𝓜.W) * y (.inl ())) := by
  simp only [mvpolyPolyDef_7, map_mul, map_neg, map_sub, map_add, eq_of_mvpoly_poly_lem_26,
    Function.comp_def, eval₂Hom_C, eval₂Hom_X']

theorem eval_of_ring_hom_lem (g : S →+* S') (y : Unit ⊕ Fin s → S') (c : γ → S) (T : Fin s → S)
    (vb : S) :
    eval₂Hom g y (mvpolyDef_221 𝓜 c T vb) =
      -g vb * (aux_sym_416 (g ∘ c)
          (fun i => g (T i) + y (.inr i)) 𝓜.dl - aux_sym_416 (g ∘ c) (g ∘ T) 𝓜.dl) *
        (g vb + y (.inl ())) := by
  simp only [mvpolyDef_221, map_mul, map_neg, map_sub, map_add, of_mvpoly_lem_168, Function.comp_def,
    eval₂Hom_C, eval₂Hom_X']

end equations

section point
variable {p : ℕ} [Fact p.Prime] {γ Φ B : Type} {s : ℕ} (𝓜 : aux_sym_8528.AuxNs6735 γ s Φ B)

theorem witt_exists_of_poly_coeff_lem_2 {A : Type} [CommRing A] [CharP A p] (m : ℕ)
    {c : γ → WittVector p A} {T ε : Fin s → WittVector p A} {Θ η η' : WittVector p A}
    {v : Φ → WittVector p A} (b e : Φ) (hP : auxDef_4822 𝓜 c T Θ v)
    (hinv : ∀ f, v f * v (𝓜.inv f) = 1) (hb : v b * aux_sym_416 c T 𝓜.dl = 1)
    (he : v e * mvpolyPolyEvalDef_8 c T Θ (Polynomial.derivative 𝓜.W) = 1)
    (h_step_15580 : ∀ i, IsNilpotent ((ε i).coeff 0)) (h_step_24164 : IsNilpotent (η.coeff 0))
    (hη : WittVector.truncate (m + 1) η = WittVector.truncate (m + 1)
      (-v e * (mvpolyPolyEvalDef_8 c
          (fun i => T i + ε i) (Θ + η) 𝓜.W - mvpolyPolyEvalDef_8 c T Θ 𝓜.W -
        mvpolyPolyEvalDef_8 c T Θ (Polynomial.derivative 𝓜.W) * η)))
    (aux_sym_600 : WittVector.truncate (m + 1) η' = WittVector.truncate (m + 1)
      (-v b * (aux_sym_416 c
          (fun i => T i + ε i) 𝓜.dl - aux_sym_416 c T 𝓜.dl) * (v b + η'))) :
    ∃ (aux_sym_2771 : WittVector p A) (v' : Φ → WittVector p A), auxDef_4822 𝓜 c (T + ε) aux_sym_2771 v' ∧
      ∀ f, aux_sym_8528.wittCoeffDef_15 (m + 1) (v' f) (v f * (1 + aux_sym_7793 𝓜 c T Θ (v b) v ε η η' f)) := by
  set tr : WittVector p A →+* TruncatedWittVector p (m + 1) A := WittVector.truncate (m + 1)
  set x : Fin s → WittVector p A := fun i => T i + ε i with hx
  have cc : ∀ w : WittVector p A, WittVector.constantCoeff w = w.coeff 0 := fun _ => rfl
  have h0 : ∀ i, WittVector.constantCoeff (x i) - WittVector.constantCoeff (T i) ∈
      nilradical A := fun i => by
    rw [hx, map_add, add_sub_cancel_left, cc]; exact mem_nilradical.2 (h_step_15580 i)
  have h_step_23845 : WittVector.constantCoeff (Θ + η) - WittVector.constantCoeff Θ ∈ nilradical A := by
    rw [map_add, add_sub_cancel_left, cc]; exact mem_nilradical.2 h_step_24164
  have h_step_27451 : IsUnit (WittVector.constantCoeff (aux_sym_416 c x 𝓜.dl)) := by
    have h := mem_of_mvpoly_ideal_lem_16 (nilradical A) (WittVector.constantCoeff ∘ c)
      (x := WittVector.constantCoeff ∘ x) (x' := WittVector.constantCoeff ∘ T) h0 𝓜.dl
    rw [← of_mvpoly_lem_168, ← of_mvpoly_lem_168] at h
    have := (mem_nilradical.1 h).isUnit_add_left_of_commute
      (hP.1.map WittVector.constantCoeff) (Commute.all _ _)
    rwa [add_sub_cancel] at this
  have hD : aux_sym_8528.wittCoeffDef_15 (m + 1)
      ((Polynomial.C (aux_sym_416 c x 𝓜.dl) * Polynomial.X - 1).eval (v b + η')) 0 := by
    rw [witt_iff_lem_2]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one, map_sub, map_mul, map_one, map_zero, map_add]
    have hb' := congrArg tr hb
    simp only [map_mul, map_one] at hb'
    simp only [map_mul, map_neg, map_sub, map_add] at aux_sym_600
    linear_combination (tr (aux_sym_416 c T 𝓜.dl)) * aux_sym_600 +
      (1 - (tr (aux_sym_416 c x 𝓜.dl) - tr (aux_sym_416 c T 𝓜.dl)) * (tr (v b) + tr η')) * hb'
  have h_step_32482 : IsUnit (((Polynomial.derivative
      (Polynomial.C (aux_sym_416 c x 𝓜.dl) * Polynomial.X - 1)).eval (v b + η')).coeff 0) := by
    simpa using h_step_27451
  obtain ⟨d, hd, h_step_36284⟩ := aux_lem_27002 p A (m + 1) _ _ (Nat.succ_pos m) hD h_step_32482
  have aux_sym_1538 : aux_sym_416 c x 𝓜.dl * d = 1 := by simpa [sub_eq_zero] using hd
  have hW : aux_sym_8528.wittCoeffDef_15 (m + 1) ((𝓜.W.map (aux_sym_416 c x)).eval (Θ + η)) 0 := by
    rw [witt_iff_lem_2, Polynomial.eval_map, map_zero]
    change tr (mvpolyPolyEvalDef_8 c x (Θ + η) 𝓜.W) = 0
    have h_step_30850 := congrArg tr hP.2.1
    have aux_sym_7719 := congrArg tr he
    simp only [map_mul, map_one, map_zero] at h_step_30850 aux_sym_7719
    simp only [map_mul, map_neg, map_sub] at hη
    linear_combination (tr (mvpolyPolyEvalDef_8 c T Θ (Polynomial.derivative 𝓜.W))) * hη -
      (tr (mvpolyPolyEvalDef_8 c x (Θ + η) 𝓜.W)) * aux_sym_7719 +
      (tr (v e) * tr (mvpolyPolyEvalDef_8 c T Θ (Polynomial.derivative 𝓜.W))) * h_step_30850 +
      (tr (mvpolyPolyEvalDef_8 c T Θ (Polynomial.derivative 𝓜.W)) * tr η) * aux_sym_7719
  have h_step_29740 :
      IsUnit (((Polynomial.derivative (𝓜.W.map (aux_sym_416 c x))).eval (Θ + η)).coeff 0) := by
    rw [Polynomial.derivative_map, Polynomial.eval_map]
    change IsUnit (WittVector.constantCoeff
      (mvpolyPolyEvalDef_8 c x (Θ + η) (Polynomial.derivative 𝓜.W)))
    have h := mem_of_mvpoly_poly_lem_5 (nilradical A) (WittVector.constantCoeff ∘ c)
      (x := WittVector.constantCoeff ∘ x) (x' := WittVector.constantCoeff ∘ T) h0 h_step_23845
      (Polynomial.derivative 𝓜.W)
    rw [← eq_of_mvpoly_poly_lem_26, ← eq_of_mvpoly_poly_lem_26] at h
    have hu := IsUnit.of_mul_eq_one_right (v e) he
    have := (mem_nilradical.1 h).isUnit_add_left_of_commute (hu.map WittVector.constantCoeff)
      (Commute.all _ _)
    rwa [add_sub_cancel] at this
  obtain ⟨aux_sym_2771, h_step_42604, h_step_16321⟩ := aux_lem_27002 p A (m + 1) _ _ (Nat.succ_pos m) hW h_step_29740
  rw [Polynomial.eval_map] at h_step_42604
  refine ⟨aux_sym_2771, fun f => d * mvpolyPolyEvalDef_8 c x aux_sym_2771 (𝓜.el f),
    ⟨IsUnit.of_mul_eq_one d aux_sym_1538, h_step_42604, fun f => ?_⟩, fun f => ?_⟩
  · change aux_sym_416 c x 𝓜.dl * (d * mvpolyPolyEvalDef_8 c x aux_sym_2771 (𝓜.el f)) =
      mvpolyPolyEvalDef_8 c x aux_sym_2771 (𝓜.el f)
    rw [← mul_assoc, aux_sym_1538, one_mul]
  · rw [witt_iff_lem_2] at h_step_36284 h_step_16321 ⊢
    have h_step_16731 : tr (mvpolyPolyEvalDef_8 c x aux_sym_2771 (𝓜.el f)) =
        tr (mvpolyPolyEvalDef_8 c x (Θ + η) (𝓜.el f)) := by
      rw [eq_of_mvpoly_poly_lem_26, eq_of_mvpoly_poly_lem_26, h_step_16321]
    have hinv' := congrArg tr (hinv f)
    have hPf := congrArg tr (hP.2.2 f)
    have hb' := congrArg tr hb
    simp only [map_mul, map_one] at hinv' hPf hb'
    rw [map_mul, h_step_36284, h_step_16731]
    simp only [aux_sym_7793, ← hx, map_mul, map_add, map_sub, map_one]
    linear_combination (-(tr (mvpolyPolyEvalDef_8 c x (Θ + η) (𝓜.el f)) * (tr (v b) + tr η')) +
      tr (mvpolyPolyEvalDef_8 c T Θ (𝓜.el f)) * tr (v b)) * hinv' + (-tr (v b)) * hPf +
      tr (v f) * hb'

end point

end aux_sym_4781.AuxNs6637
