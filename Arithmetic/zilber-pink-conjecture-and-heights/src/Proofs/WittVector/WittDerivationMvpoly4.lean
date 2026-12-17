import Proofs.WittVector.WittDerivationMvpoly6

noncomputable section
namespace aux_sym_5167.D
open MvPolynomial

section Carry
variable (p : ℕ) [hp : Fact p.Prime]

def wittMvpolyAevalDef : MvPolynomial (Fin 2) ℤ :=
  aeval (fun v : Fin 2 × ℕ => if v.2 = 0 then (X v.1 : MvPolynomial (Fin 2) ℤ) else 0) (WittVector.wittAdd p 1)

theorem mvpoly_ne_zero_lem_24 (σ : Type) : (p : MvPolynomial σ ℤ) ≠ 0 := by
  rw [← map_natCast (C : ℤ →+* MvPolynomial σ ℤ) p]
  exact (map_ne_zero_iff _ (C_injective σ ℤ)).mpr (by exact_mod_cast hp.out.ne_zero)

theorem witt_mvpoly_lem_16 :
    (p : MvPolynomial (Fin 2 × ℕ) ℤ) * WittVector.wittAdd p 1 =
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) + (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (1, 1) +
        (X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p + (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p -
        ((X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) + X (1, 0)) ^ p := by
  have h := wittStructureInt_prop p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 1
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right, bind₁_C_right, rename_X,
    rename_C, map_natCast] at h
  have h0 : wittStructureInt p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 0 = X (0, 0) + X (1, 0) :=
    WittVector.wittAdd_zero (p := p)
  change (p : MvPolynomial (Fin 2 × ℕ) ℤ) * wittStructureInt p (X 0 + X 1) 1 = _
  rw [h0] at h
  linear_combination h

theorem mvpoly_lem_133 :
    (p : MvPolynomial (Fin 2) ℤ) * wittMvpolyAevalDef p =
      (X 0 : MvPolynomial (Fin 2) ℤ) ^ p + (X 1 : MvPolynomial (Fin 2) ℤ) ^ p -
        ((X 0 : MvPolynomial (Fin 2) ℤ) + X 1) ^ p := by
  have h := congrArg (aeval (fun v : Fin 2 × ℕ => if v.2 = 0 then (X v.1 : MvPolynomial (Fin 2) ℤ) else 0))
    (witt_mvpoly_lem_16 p)
  simpa [wittMvpolyAevalDef] using h

theorem witt_mvpoly_eq_lem_2 :
    WittVector.wittAdd p 1 = (X (0, 1) : MvPolynomial (Fin 2 × ℕ) ℤ) + X (1, 1) +
      rename (fun i : Fin 2 => (i, (0 : ℕ))) (wittMvpolyAevalDef p) := by
  apply mul_left_cancel₀ (mvpoly_ne_zero_lem_24 p _)
  have h1 := congrArg (rename (fun i : Fin 2 => (i, (0 : ℕ)))) (mvpoly_lem_133 p)
  simp only [map_mul, map_natCast, map_add, map_sub, map_pow, rename_X] at h1
  rw [witt_mvpoly_lem_16]
  linear_combination -h1

theorem witt_mvpoly_lem_2 :
    (p : MvPolynomial (Fin 2 × ℕ) ℤ) * WittVector.wittMul p 1 =
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * ((X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (1, 1) +
        (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (0, 1) +
        (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1)) := by
  have h := wittStructureInt_prop p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 1
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right, bind₁_C_right, rename_X,
    rename_C, map_natCast] at h
  have h0 : wittStructureInt p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 0 = X (0, 0) * X (1, 0) :=
    WittVector.wittMul_zero (p := p)
  change (p : MvPolynomial (Fin 2 × ℕ) ℤ) * wittStructureInt p (X 0 * X 1) 1 = _
  rw [h0] at h
  linear_combination h

theorem witt_mvpoly_eq_lem :
    WittVector.wittMul p 1 = (X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (1, 1) +
      (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (0, 1) +
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1) :=
  mul_left_cancel₀ (mvpoly_ne_zero_lem_24 p _) (witt_mvpoly_lem_2 p)

theorem coeff_eq_of_witt_lem_5 {R : Type} [CommRing R] (x y : WittVector p R) :
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 +
      eval₂Hom (Int.castRingHom R) ![x.coeff 0, y.coeff 0] (wittMvpolyAevalDef p) := by
  rw [WittVector.add_coeff, witt_mvpoly_eq_lem_2]
  have hf : (Function.uncurry ![x.coeff, y.coeff] ∘ fun i : Fin 2 => (i, (0 : ℕ))) = ![x.coeff 0, y.coeff 0] := by
    funext i; fin_cases i <;> rfl
  simp only [WittVector.peval, map_add, aeval_X, aeval_rename, hf]
  rfl

theorem coeff_lem_2 {R : Type} [CommRing R] [CharP R p] (x y : WittVector p R) :
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 := by
  rw [WittVector.mul_coeff, witt_mvpoly_eq_lem]
  simp [WittVector.peval, Function.uncurry]

end Carry

section Chain

theorem mvpoly_eval_lem_16 {σ R : Type} [CommRing R] (c : MvPolynomial (Fin 2) ℤ)
    (v : Fin 2 → MvPolynomial σ R) (j : σ) :
    pderiv j (eval₂Hom (Int.castRingHom _) v c) =
      eval₂Hom (Int.castRingHom _) v (pderiv 0 c) * pderiv j (v 0) +
        eval₂Hom (Int.castRingHom _) v (pderiv 1 c) * pderiv j (v 1) := by
  induction c using MvPolynomial.induction_on
  next n =>
    have h : eval₂Hom (Int.castRingHom (MvPolynomial σ R)) v (C n) = C (n : R) := by
      rw [coe_eval₂Hom, eval₂_C, eq_intCast, map_intCast]
    rw [h, pderiv_C]
    simp
  next f g hf hg =>
    simp only [map_add, hf, hg]
    ring
  next f i hf =>
    simp only [map_mul, coe_eval₂Hom, eval₂_X, Derivation.leibniz, smul_eq_mul] at hf ⊢
    rw [hf]
    fin_cases i <;> simp [pderiv_X, Pi.single_apply] <;> ring

theorem eval_eq_of_mvpoly_ring_hom_lem_21 {A B : Type} [CommRing A] [CommRing B] (k : A →+* B)
    (c : MvPolynomial (Fin 2) ℤ) (g h : A) :
    k (eval₂Hom (Int.castRingHom A) ![g, h] c) = eval₂Hom (Int.castRingHom B) ![k g, k h] c := by
  induction c using MvPolynomial.induction_on
  next n => simp [coe_eval₂Hom, eval₂_C]
  next f g hf hg => simp only [map_add, hf, hg]
  next f i hf =>
    simp only [map_mul, hf]
    congr 1
    fin_cases i <;> simp [coe_eval₂Hom, eval₂_X]

theorem eval_of_mvpoly_lem_3 {σ R : Type} [CommRing R] {w : σ → ℕ} {c : MvPolynomial (Fin 2) ℤ}
    {n : ℕ} (hc : c.IsHomogeneous n) {g h : MvPolynomial σ R} {e : ℕ}
    (hg : g.IsWeightedHomogeneous w e) (hh : h.IsWeightedHomogeneous w e) :
    (eval₂Hom (Int.castRingHom _) ![g, h] c).IsWeightedHomogeneous w (n * e) := by
  rw [c.as_sum, map_sum]
  apply IsWeightedHomogeneous.sum
  intro d hd
  have aux_sym_8921 : d 0 + d 1 = n := by
    have := hc (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
  rw [coe_eval₂Hom, eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  have hC : (Int.castRingHom (MvPolynomial σ R) (c.coeff d)).IsWeightedHomogeneous w 0 := by
    rw [eq_intCast, ← map_intCast (C : R →+* MvPolynomial σ R)]
    exact isWeightedHomogeneous_C w _
  have key := hC.mul ((hg.pow (d 0)).mul (hh.pow (d 1)))
  have hw : 0 + (d 0 • e + d 1 • e) = n * e := by
    rw [← aux_sym_8921]
    simp only [smul_eq_mul, zero_add]
    ring
  rw [hw] at key
  exact key

end Chain

section h_step_7070
variable (p : ℕ) [hp : Fact p.Prime]

theorem aux_lem_10737 : (wittMvpolyAevalDef p).IsHomogeneous p := by
  have hR : ((X 0 : MvPolynomial (Fin 2) ℤ) ^ p + (X 1 : MvPolynomial (Fin 2) ℤ) ^ p -
      ((X 0 : MvPolynomial (Fin 2) ℤ) + X 1) ^ p).IsHomogeneous p := by
    have h1 := (isHomogeneous_X_pow (R := ℤ) (0 : Fin 2) p).add (isHomogeneous_X_pow (R := ℤ) (1 : Fin 2) p)
    have h2 : (((X 0 : MvPolynomial (Fin 2) ℤ) + X 1) ^ p).IsHomogeneous p := by
      simpa using ((isHomogeneous_X (R := ℤ) (0 : Fin 2)).add (isHomogeneous_X (R := ℤ) (1 : Fin 2))).pow p
    rw [← mem_homogeneousSubmodule] at h1 h2 ⊢
    exact Submodule.sub_mem _ h1 h2
  intro d hd
  apply hR
  rw [← mvpoly_lem_133, ← map_natCast (C : ℤ →+* MvPolynomial (Fin 2) ℤ) p, coeff_C_mul]
  exact mul_ne_zero (by exact_mod_cast hp.out.ne_zero) hd

theorem mvpoly_eq_lem_159 :
    pderiv 0 (wittMvpolyAevalDef p) = (X 0 : MvPolynomial (Fin 2) ℤ) ^ (p - 1) - ((X 0 : MvPolynomial (Fin 2) ℤ) + X 1) ^ (p - 1) := by
  apply mul_left_cancel₀ (mvpoly_ne_zero_lem_24 p _)
  have h := congrArg (pderiv (0 : Fin 2)) (mvpoly_lem_133 p)
  simp [Derivation.leibniz_pow, pderiv_X, Pi.single_apply, nsmul_eq_mul] at h
  linear_combination h

theorem mvpoly_eq_lem_13 :
    pderiv 1 (wittMvpolyAevalDef p) = (X 1 : MvPolynomial (Fin 2) ℤ) ^ (p - 1) - ((X 0 : MvPolynomial (Fin 2) ℤ) + X 1) ^ (p - 1) := by
  apply mul_left_cancel₀ (mvpoly_ne_zero_lem_24 p _)
  have h := congrArg (pderiv (1 : Fin 2)) (mvpoly_lem_133 p)
  simp [Derivation.leibniz_pow, pderiv_X, Pi.single_apply, nsmul_eq_mul] at h
  linear_combination h

end h_step_7070

section Shape
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [CharP K p] {a : ℕ}

theorem eval_of_mvpoly_lem_19 (c : MvPolynomial (Fin 2) ℤ) (g h : MvPolynomial (Fin 3) K) :
    mvpolyAlgHomDef_11 K (eval₂Hom (Int.castRingHom _) ![g, h] c) = eval₂Hom (Int.castRingHom _) ![mvpolyAlgHomDef_11 K g, mvpolyAlgHomDef_11 K h] c :=
  eval_eq_of_mvpoly_ring_hom_lem_21 (mvpolyAlgHomDef_11 K).toRingHom c g h

def AuxNs3917 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (a e : ℕ)
    (f : MvPolynomial (Fin 3) (WittVector p K)) : Prop :=
  (MvPolynomial.map aux_decl_983 f).IsWeightedHomogeneous (aux_sym_9490 a) e ∧
  ∃ C0 : MvPolynomial (Fin 3) K, C0.IsWeightedHomogeneous (aux_sym_9490 a) (p * e) ∧
    (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (aux_sym_10939 p K) f).coeff 0 = mvpolyAlgHomDef_11 K (MvPolynomial.map aux_decl_983 f) ∧
    (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (aux_sym_10939 p K) f).coeff 1 =
      ∑ j, mvpolyAlgHomDef_11 K (MvPolynomial.pderiv j (MvPolynomial.map aux_decl_983 f) ^ p) * MvPolynomial.X (j, 1) + mvpolyAlgHomDef_11 K C0 ∧
    ∀ j, MvPolynomial.pderiv j C0 = MvPolynomial.pderiv j (MvPolynomial.map aux_decl_983 f) ^ p * MvPolynomial.X j ^ (p - 1) -
      MvPolynomial.map aux_decl_983 f ^ (p - 1) * MvPolynomial.pderiv j (MvPolynomial.map aux_decl_983 f)

theorem aux_lem_2102 (e : ℕ) : AuxNs3917 p K a e 0 := by
  refine ⟨by rw [map_zero]; exact isWeightedHomogeneous_zero _ _ _, 0, isWeightedHomogeneous_zero _ _ _,
    ?_, ?_, ?_⟩
  · simp
  · simp [hp.out.ne_zero]
  · intro j
    simp [hp.out.ne_zero]

theorem of_witt_lem_45 (c : WittVector p K) : AuxNs3917 p K a 0 (C c) := by
  refine ⟨by rw [map_C]; exact isWeightedHomogeneous_C _ _, C (c.coeff 1),
    by rw [mul_zero]; exact isWeightedHomogeneous_C _ _, ?_, ?_, ?_⟩
  · simp only [eval₂_C, WittVector.map_coeff, map_C, mvpolyAlgHomDef_11, rename_C]
    rfl
  · simp [mvpolyAlgHomDef_11, hp.out.ne_zero]
  · intro j
    simp [hp.out.ne_zero]

theorem aux_lem_33119 (i : Fin 3) : AuxNs3917 p K a (aux_sym_9490 a i) (X i) := by
  refine ⟨by rw [map_X]; exact isWeightedHomogeneous_X _ _ _, 0, isWeightedHomogeneous_zero _ _ _, ?_, ?_, ?_⟩
  · simp [aux_sym_10939, mvpolyAlgHomDef_11]
  · fin_cases i <;> simp [aux_sym_10939, mvpolyAlgHomDef_11, pderiv_X, Pi.single_apply, Fin.sum_univ_three, hp.out.ne_zero]
  · intro j
    fin_cases i <;> fin_cases j <;> simp [pderiv_X, Pi.single_apply, hp.out.ne_zero]

theorem AuxNs3917.add {e : ℕ} {g h : MvPolynomial (Fin 3) (WittVector p K)} (hg : AuxNs3917 p K a e g)
    (hh : AuxNs3917 p K a e h) : AuxNs3917 p K a e (g + h) := by
  obtain ⟨hg0, C1, aux_sym_9197, hg1, hg2, hg3⟩ := hg
  obtain ⟨aux_sym_8602, aux_sym_2246, aux_sym_2752, h_step_23650, h_step_269, h_step_18574⟩ := hh
  refine ⟨by rw [map_add]; exact hg0.add aux_sym_8602,
    C1 + aux_sym_2246 + eval₂Hom (Int.castRingHom _) ![MvPolynomial.map aux_decl_983 g, MvPolynomial.map aux_decl_983 h]
      (wittMvpolyAevalDef p), ?_, ?_, ?_, ?_⟩
  · exact (aux_sym_9197.add aux_sym_2752).add (eval_of_mvpoly_lem_3 (aux_lem_10737 p) hg0 aux_sym_8602)
  · rw [eval₂_add, WittVector.add_coeff_zero, hg1, h_step_23650, map_add, map_add]
  · rw [eval₂_add, coeff_eq_of_witt_lem_5, hg1, h_step_23650, hg2, h_step_269, map_add (MvPolynomial.map aux_decl_983), ← eval_of_mvpoly_lem_19]
    simp only [map_add, add_pow_char, add_mul, Finset.sum_add_distrib]
    ring
  · intro j
    rw [map_add (MvPolynomial.map aux_decl_983), map_add, map_add, hg3, h_step_18574, mvpoly_eval_lem_16,
      mvpoly_eq_lem_159, mvpoly_eq_lem_13]
    simp only [map_sub, map_pow, map_add, coe_eval₂Hom, eval₂_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, add_pow_char]
    ring

theorem AuxNs3917.mul {e₁ e₂ : ℕ} {g h : MvPolynomial (Fin 3) (WittVector p K)} (hg : AuxNs3917 p K a e₁ g)
    (hh : AuxNs3917 p K a e₂ h) : AuxNs3917 p K a (e₁ + e₂) (g * h) := by
  obtain ⟨hg0, C1, aux_sym_9197, hg1, hg2, hg3⟩ := hg
  obtain ⟨aux_sym_8602, aux_sym_2246, aux_sym_2752, h_step_23650, h_step_269, h_step_18574⟩ := hh
  refine ⟨by rw [map_mul]; exact hg0.mul aux_sym_8602,
    MvPolynomial.map aux_decl_983 g ^ p * aux_sym_2246 + MvPolynomial.map aux_decl_983 h ^ p * C1, ?_, ?_, ?_, ?_⟩
  · have aux_sym_5336 := (hg0.pow p).mul aux_sym_2752
    have aux_sym_5555 := (aux_sym_8602.pow p).mul aux_sym_9197
    have aux_sym_3055 : p • e₁ + p * e₂ = p * (e₁ + e₂) := by rw [smul_eq_mul]; ring
    have aux_sym_2416 : p • e₂ + p * e₁ = p * (e₁ + e₂) := by rw [smul_eq_mul]; ring
    rw [aux_sym_3055] at aux_sym_5336
    rw [aux_sym_2416] at aux_sym_5555
    exact aux_sym_5336.add aux_sym_5555
  · rw [eval₂_mul, WittVector.mul_coeff_zero, hg1, h_step_23650, map_mul, map_mul]
  · rw [eval₂_mul, coeff_lem_2, hg1, h_step_23650, hg2, h_step_269]
    simp only [map_mul, map_add, map_pow, Derivation.leibniz, smul_eq_mul, add_pow_char, mul_pow,
      Fin.sum_univ_three]
    ring
  · intro j
    have hz : ∀ q : MvPolynomial (Fin 3) K, pderiv j (q ^ p) = 0 := fun q => by
      rw [Derivation.leibniz_pow]
      simp
    rw [map_mul (MvPolynomial.map aux_decl_983)]
    simp only [map_add, Derivation.leibniz, smul_eq_mul, hz, hg3, h_step_18574, mul_zero, add_zero]
    rw [add_pow_char]
    have aux_sym_5406 : ∀ x : MvPolynomial (Fin 3) K, x ^ p = x ^ (p - 1) * x := fun x => by
      rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
    simp only [aux_sym_5406]
    ring

theorem AuxNs3917.pow {e : ℕ} {g : MvPolynomial (Fin 3) (WittVector p K)} (hg : AuxNs3917 p K a e g) (n : ℕ) :
    AuxNs3917 p K a (n * e) (g ^ n) := by
  induction n with
  | zero => simpa using of_witt_lem_45 (p := p) (K := K) (a := a) 1
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hg

theorem finsupp_of_witt_lem_2 (m : Fin 3 →₀ ℕ) (c : WittVector p K) :
    AuxNs3917 p K a (Finsupp.weight (aux_sym_9490 a) m) (monomial m c) := by
  have h : (monomial m c : MvPolynomial (Fin 3) (WittVector p K)) =
      C c * (X 0 ^ m 0 * X 1 ^ m 1 * X 2 ^ m 2) := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
  have hw : Finsupp.weight (aux_sym_9490 a) m = 0 + (m 0 * aux_sym_9490 a 0 + m 1 * aux_sym_9490 a 1 + m 2 * aux_sym_9490 a 2) := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three]
    simp only [smul_eq_mul, zero_add]
  rw [h, hw]
  exact (of_witt_lem_45 c).mul ((((aux_lem_33119 0).pow _).mul ((aux_lem_33119 1).pow _)).mul ((aux_lem_33119 2).pow _))

end Shape

theorem aux_lem_4474 : wittMvpolyPrimeDef_51 := by
  intro p _ K _ _ a e f hf
  have key : AuxNs3917 p K a e f := by
    rw [f.as_sum]
    refine Finset.sum_induction _ (AuxNs3917 p K a e) (fun _ _ h1 h2 => h1.add h2) (aux_lem_2102 e) ?_
    intro m hm
    have hm' := finsupp_of_witt_lem_2 (a := a) m (f.coeff m)
    rwa [hf (mem_support_iff.mp hm)] at hm'
  obtain ⟨-, C0, h0, h1, h2, h3⟩ := key
  exact ⟨C0, h0, h1, h2, h3⟩

end aux_sym_5167.D
