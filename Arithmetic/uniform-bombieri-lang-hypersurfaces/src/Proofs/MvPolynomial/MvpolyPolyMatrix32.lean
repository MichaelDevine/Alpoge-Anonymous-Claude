import Proofs.NumberField.NumberFieldMvpolyPoly28

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace AuxNs604.M
open Polynomial

section AuxNs5246
variable {E : Type} [Field E]

def aux_sym_198 (de : ℕ) (a : Fin (de + 1) → E) : MvPolynomial (Fin 2) E :=
  ∑ k : Fin (de + 1), MvPolynomial.C (a k) * MvPolynomial.X 0 ^ (k : ℕ) * MvPolynomial.X 1 ^ (de - k)

theorem aux_lem_17386 (de : ℕ) (a : Fin (de + 1) → E) : (aux_sym_198 de a).IsHomogeneous de := by
  unfold aux_sym_198
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ => ?_
  have hk := k.isLt
  have h := ((MvPolynomial.isHomogeneous_C (Fin 2) (a k)).mul
    ((MvPolynomial.isHomogeneous_X E (0 : Fin 2)).pow (k : ℕ))).mul
    ((MvPolynomial.isHomogeneous_X E (1 : Fin 2)).pow (de - k))
  convert h using 1
  omega

theorem aeval_lem_9 {A : Type} [CommRing A] [Algebra E A] (de : ℕ) (a : Fin (de + 1) → E)
    (v : Fin 2 → A) : MvPolynomial.aeval v (aux_sym_198 de a) =
      ∑ k : Fin (de + 1), algebraMap E A (a k) * (v 0 ^ (k : ℕ) * v 1 ^ (de - k)) := by
  simp [aux_sym_198, map_sum, mul_assoc]

theorem eval_lem_4 (de : ℕ) (a : Fin (de + 1) → E) (v : Fin 2 → E) :
    MvPolynomial.eval v (aux_sym_198 de a) = ∑ k : Fin (de + 1), a k * (v 0 ^ (k : ℕ) * v 1 ^ (de - k)) := by
  simp [aux_sym_198, map_sum, mul_assoc]

theorem aux_lem_4785 {E' : Type} [Field E'] (s : E →+* E') (de : ℕ) (a : Fin (de + 1) → E) :
    MvPolynomial.map s (aux_sym_198 de a) = aux_sym_198 de (fun k => s (a k)) := by
  simp [aux_sym_198, map_sum]

theorem aux_eq_lem_4425 (de : ℕ) (μ : E) (a : Fin (de + 1) → E) :
    aux_sym_198 de (fun k => μ * a k) = MvPolynomial.C μ * aux_sym_198 de a := by
  simp only [aux_sym_198, Finset.mul_sum, MvPolynomial.C_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem aux_eq_lem_2245 (m0 : AuxStruct23.aux_sym_67) {K : Type} [Field K] [Infinite K] {de : ℕ} (g : AuxNs2124 K de) (i : Fin 2) :
    ![g.F, g.G] i = aux_sym_198 de (fun k => coeffDef_3 de ![g.F, g.G] (i, k)) := by
  obtain ⟨-, -, -, -, -, hact, -⟩ := m0 K de g
  apply MvPolynomial.funext
  intro v
  have e1 : MvPolynomial.eval v (![g.F, g.G] i) = g.aux_sym_47 v i := by fin_cases i <;> rfl
  rw [e1, hact v i, eval_lem_4]

def aux_sym_5331 (de : ℕ) (a : Fin (de + 1) → E) : E[X] := ∑ k : Fin (de + 1), C (a k) * X ^ (k : ℕ)

theorem coeff_lem_46 (de : ℕ) (a : Fin (de + 1) → E) (k : Fin (de + 1)) : (aux_sym_5331 de a).coeff k = a k := by
  simp [aux_sym_5331, finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj]

theorem poly_le_lem_125 (de : ℕ) (a : Fin (de + 1) → E) : (aux_sym_5331 de a).natDegree ≤ de := by
  refine natDegree_sum_le_of_forall_le _ _ fun k _ => (natDegree_C_mul_X_pow_le _ _).trans ?_
  have := k.isLt
  omega

theorem eval_eq_lem_125 (de : ℕ) (a : Fin (de + 1) → E) (x : E) :
    (aux_sym_5331 de a).eval x = ∑ k : Fin (de + 1), a k * x ^ (k : ℕ) := by
  simp [aux_sym_5331, eval_finsetSum]

theorem coeff_eq_of_poly_lem_40 (de : ℕ) (p : E[X]) (hp : p.natDegree ≤ de) : p = aux_sym_5331 de (fun k => p.coeff k) := by
  ext n
  simp only [aux_sym_5331, finsetSum_coeff, coeff_C_mul_X_pow]
  by_cases hn : n ≤ de
  · rw [Finset.sum_eq_single ⟨n, by omega⟩]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro h
      exact hb (Fin.ext h.symm)
    · simp
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    symm
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [if_neg]
    have := b.isLt
    omega

def aux_sym_9970 (de : ℕ) (c : Fin 2 × Fin (de + 1) → E) (v y : Fin 2 → E) : Prop :=
  (∑ k : Fin (de + 1), c (0, k) * (v 0 ^ (k : ℕ) * v 1 ^ (de - k))) * y 1 =
    (∑ k : Fin (de + 1), c (1, k) * (v 0 ^ (k : ℕ) * v 1 ^ (de - k))) * y 0

theorem sum_eq_lem_531 (de : ℕ) (a : Fin (de + 1) → E) :
    ∑ k : Fin (de + 1), a k * ((1 : E) ^ (k : ℕ) * (0 : E) ^ (de - k)) = a (Fin.last de) := by
  rw [Finset.sum_eq_single (Fin.last de)]
  · simp
  · intro b _ hb
    have : (b : ℕ) < de := Fin.val_lt_last hb
    rw [zero_pow (by omega), mul_zero, mul_zero]
  · simp

theorem eval_sum_eq_lem_5 (de : ℕ) (a : Fin (de + 1) → E) (x : E) :
    ∑ k : Fin (de + 1), a k * (x ^ (k : ℕ) * (1 : E) ^ (de - k)) = (aux_sym_5331 de a).eval x := by
  simp [eval_eq_lem_125]

theorem aux_sym_243 (α β γ δ : E) (w : Fin 2 → E) (hw : w ≠ 0) (h1 : α * w 1 = β * w 0)
    (h2 : γ * w 1 = δ * w 0) : α * δ = β * γ := by
  have e1 : w 1 * (α * δ - β * γ) = 0 := by linear_combination δ * h1 - β * h2
  have e0 : w 0 * (α * δ - β * γ) = 0 := by linear_combination γ * h1 - α * h2
  by_contra aux_sym_8036
  have hd : α * δ - β * γ ≠ 0 := sub_ne_zero.mpr aux_sym_8036
  apply hw
  funext i
  fin_cases i
  · simpa using (mul_eq_zero.mp e0).resolve_right hd
  · simpa using (mul_eq_zero.mp e1).resolve_right hd

theorem eq_of_poly_lem_88 (P Q p q : E[X]) (hcop : IsCoprime P Q) (hP : P ≠ 0) (hd : p.natDegree ≤ P.natDegree)
    (h : p * Q = q * P) : ∃ μ : E, p = C μ * P ∧ q = C μ * Q := by
  obtain ⟨r, hr⟩ : P ∣ p := hcop.dvd_of_dvd_mul_right ⟨q, by rw [h, mul_comm]⟩
  obtain ⟨μ, rfl⟩ : ∃ μ, r = C μ := by
    by_cases hr' : r = 0
    · exact ⟨0, by simp [hr']⟩
    · refine ⟨r.coeff 0, eq_C_of_natDegree_eq_zero ?_⟩
      have := natDegree_mul hP hr'
      rw [← hr] at this
      omega
  subst hr
  refine ⟨μ, mul_comm _ _, ?_⟩
  apply mul_right_cancel₀ hP
  rw [← h]
  ring

end AuxNs5246

theorem eq_of_option_lem_89 {E : Type} [Field E] (w : Fin 2 → E) (z : Option E) (h : AuxStruct23.auxDef_3596 w = z) :
    w 0 * aux_sym_8458 z 1 = w 1 * aux_sym_8458 z 0 := by
  unfold AuxStruct23.auxDef_3596 at h
  split_ifs at h with h1
  · subst h
    simp [aux_sym_8458, h1]
  · subst h
    simp only [aux_sym_8458, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero, mul_one]
    field_simp

theorem eq_of_ring_hom_option_lem_2 {A B : Type} [Field A] [Field B] (s : A →+* B) (x : Option A) :
    aux_sym_8458 (x.map s) = fun i => s (aux_sym_8458 x i) := by
  cases x <;> funext i <;> fin_cases i <;> simp [aux_sym_8458]

theorem ne_zero_of_option_lem_8 {A : Type} [Field A] (x : Option A) : aux_sym_8458 x ≠ 0 := by
  cases x with
  | none => intro h; simpa [aux_sym_8458] using congrFun h 0
  | some a => intro h; simpa [aux_sym_8458] using congrFun h 1

theorem eq_of_finset_card_lem_5 (m0 : AuxStruct23.aux_sym_67) {K ι : Type} [Field K] {de : ℕ} (g : AuxNs2124 K de) (T : Finset ι)
    (p : ι → Option K) (hp : Function.Injective p) (aux_sym_5721 : ι → Fin 2 → K) (hy0 : ∀ x ∈ T, aux_sym_5721 x ≠ 0)
    (hT : 2 * de < T.card) (hg : ∀ x ∈ T, aux_sym_9970 de (coeffDef_3 de ![g.F, g.G]) (aux_sym_8458 (p x)) (aux_sym_5721 x))
    (c : Fin 2 × Fin (de + 1) → K) (hc : ∀ x ∈ T, aux_sym_9970 de c (aux_sym_8458 (p x)) (aux_sym_5721 x)) :
    ∃ μ : K, c = μ • coeffDef_3 de ![g.F, g.G] := by
  classical
  obtain ⟨h_step_28935, h_step_17269, hcop, htop, h_step_36023, -⟩ := m0 K de g
  set aux_sym_3836 := coeffDef_3 de ![g.F, g.G] with h_step_8070
  set P := AuxStruct23.aux_sym_3151 g.F
  set Q := AuxStruct23.aux_sym_3151 g.G
  have hP : P = aux_sym_5331 de (fun k => aux_sym_3836 (0, k)) := by
    rw [coeff_eq_of_poly_lem_40 de P h_step_28935]; congr 1; funext k; exact (h_step_36023 k).1.symm
  have hQ : Q = aux_sym_5331 de (fun k => aux_sym_3836 (1, k)) := by
    rw [coeff_eq_of_poly_lem_40 de Q h_step_17269]; congr 1; funext k; exact (h_step_36023 k).2.symm
  set pc := aux_sym_5331 de (fun k => c (0, k))
  set qc := aux_sym_5331 de (fun k => c (1, k))
  set R := pc * Q - qc * P with hR
  have h_step_51560 : R.natDegree ≤ 2 * de := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · have h1 : pc.natDegree ≤ de := poly_le_lem_125 de _
      exact natDegree_mul_le.trans (by omega)
    · have h1 : qc.natDegree ≤ de := poly_le_lem_125 de _
      exact natDegree_mul_le.trans (by omega)
  set aux_sym_9152 : Finset K := (T.image p).eraseNone
  have hroots : ∀ a ∈ aux_sym_9152, R.eval a = 0 := by
    intro a ha
    rw [Finset.mem_eraseNone, Finset.mem_image] at ha
    obtain ⟨x, hx, hpx⟩ := ha
    have h1 := hc x hx
    have h2 := hg x hx
    unfold aux_sym_9970 at h1 h2
    rw [hpx] at h1 h2
    simp only [aux_sym_8458, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h1 h2
    rw [eval_sum_eq_lem_5, eval_sum_eq_lem_5] at h1 h2
    rw [← hP, ← hQ] at h2
    have := aux_sym_243 _ _ _ _ (aux_sym_5721 x) (hy0 x hx) h1 h2
    simp only [hR, eval_sub, eval_mul]
    rw [this]; ring
  have h_step_10338 : R = 0 := by
    by_cases hn : none ∈ T.image p
    · obtain ⟨x, hx, hpx⟩ := Finset.mem_image.mp hn
      have h1 := hc x hx
      have h2 := hg x hx
      unfold aux_sym_9970 at h1 h2
      rw [hpx] at h1 h2
      simp only [aux_sym_8458, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h1 h2
      rw [sum_eq_lem_531, sum_eq_lem_531] at h1 h2
      have hx' := aux_sym_243 _ _ _ _ (aux_sym_5721 x) (hy0 x hx) h1 h2
      have h_step_3245 : R.coeff (2 * de) = 0 := by
        rw [hR, coeff_sub, two_mul,
          coeff_mul_add_eq_of_natDegree_le (poly_le_lem_125 de _) (by rw [hQ]; exact poly_le_lem_125 de _),
          coeff_mul_add_eq_of_natDegree_le (poly_le_lem_125 de _) (by rw [hP]; exact poly_le_lem_125 de _)]
        have e0 := coeff_lem_46 de (fun k => c (0, k)) (Fin.last de)
        have e1 := coeff_lem_46 de (fun k => c (1, k)) (Fin.last de)
        have e2 := coeff_lem_46 de (fun k => aux_sym_3836 (0, k)) (Fin.last de)
        have aux_sym_7858 := coeff_lem_46 de (fun k => aux_sym_3836 (1, k)) (Fin.last de)
        simp only [Fin.val_last] at e0 e1 e2 aux_sym_7858
        rw [hP, hQ, e0, e1, e2, aux_sym_7858, hx']
        ring
      have hcard : 2 * de ≤ aux_sym_9152.card := by
        rw [Finset.card_eraseNone_of_mem hn, Finset.card_image_of_injective _ hp]
        omega
      by_contra h_step_12408
      have aux_sym_8036 : R.natDegree ≠ 2 * de := fun h =>
        h_step_12408 (leadingCoeff_eq_zero.mp (by rw [leadingCoeff, h]; exact h_step_3245))
      exact h_step_12408 (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' R aux_sym_9152 hroots (by omega))
    · have hcard : T.card = aux_sym_9152.card := by
        rw [Finset.card_eraseNone_of_not_mem hn, Finset.card_image_of_injective _ hp]
      exact eq_zero_of_natDegree_lt_card_of_eval_eq_zero' R aux_sym_9152 hroots (by omega)
  have heq : pc * Q = qc * P := sub_eq_zero.mp h_step_10338
  obtain ⟨μ, hμ0, hμ1⟩ : ∃ μ : K, pc = C μ * P ∧ qc = C μ * Q := by
    rcases htop with h | h
    · have h_step_43576 : P.natDegree = de := le_antisymm h_step_28935 (le_natDegree_of_ne_zero h)
      have hP0 : P ≠ 0 := fun h' => h (by simp [h'])
      exact eq_of_poly_lem_88 P Q pc qc hcop hP0 (by rw [h_step_43576]; exact poly_le_lem_125 de _) heq
    · have h_step_22423 : Q.natDegree = de := le_antisymm h_step_17269 (le_natDegree_of_ne_zero h)
      have h_step_17208 : Q ≠ 0 := fun h' => h (by simp [h'])
      obtain ⟨μ, h1, h2⟩ := eq_of_poly_lem_88 Q P qc pc hcop.symm h_step_17208 (by rw [h_step_22423]; exact poly_le_lem_125 de _)
        heq.symm
      exact ⟨μ, h2, h1⟩
  refine ⟨μ, ?_⟩
  funext aux_sym_10199
  obtain ⟨i, k⟩ := aux_sym_10199
  fin_cases i
  · have := congrArg (fun p => p.coeff k) hμ0
    simp only [coeff_C_mul] at this
    rw [coeff_lem_46, hP, coeff_lem_46] at this
    simpa using this
  · have := congrArg (fun p => p.coeff k) hμ1
    simp only [coeff_C_mul] at this
    rw [coeff_lem_46, hQ, coeff_lem_46] at this
    simpa using this

theorem aux_lem_21936 (m0 : AuxStruct23.aux_sym_67) : AuxStruct23.numberFieldRingHomFinsetDef_2 := by
  intro K' K _ _ _ _ s de g T hT aux_sym_5060
  letI : Algebra K' K := s.toAlgebra
  obtain ⟨-, -, -, htop, h_step_36023, hact, -, -, -⟩ := m0 K de g
  set aux_sym_3836 := coeffDef_3 de ![g.F, g.G] with h_step_8070
  have h_step_10379 : ∀ x : Option K', ∃ y : Option K', x ∈ T → AuxStruct23.aux_sym_4418 g (x.map s) = y.map s := by
    intro x
    by_cases hx : x ∈ T
    · obtain ⟨y, hy⟩ := aux_sym_5060 x hx
      exact ⟨y, fun _ => hy⟩
    · exact ⟨none, fun h => absurd h hx⟩
  choose y hy using h_step_10379
  have h_step_11052 : ∀ x ∈ T, aux_sym_9970 de aux_sym_3836 (aux_sym_8458 (x.map s)) (fun i => s (aux_sym_8458 (y x) i)) := by
    intro x hx
    have h1 := eq_of_option_lem_89 (g.aux_sym_47 (aux_sym_8458 (x.map s))) _ (hy x hx)
    rw [eq_of_ring_hom_option_lem_2 s (y x)] at h1
    unfold aux_sym_9970
    rw [← hact (aux_sym_8458 (x.map s)) 0, ← hact (aux_sym_8458 (x.map s)) 1]
    exact h1
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 2, aux_sym_3836 (i₀, Fin.last de) ≠ 0 := by
    rcases htop with h | h
    · exact ⟨0, by rw [(h_step_36023 (Fin.last de)).1]; simpa [Fin.val_last] using h⟩
    · exact ⟨1, by rw [(h_step_36023 (Fin.last de)).2]; simpa [Fin.val_last] using h⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual K' K, φ (aux_sym_3836 (i₀, Fin.last de)) ≠ 0 := by
    by_contra h
    push Not at h
    exact hi₀ ((Module.forall_dual_apply_eq_zero_iff K' _).mp h)
  have key : ∀ (a : K) (b : K'), φ (a * s b) = φ a * b := fun a b => by
    have e : a * s b = b • a := by rw [Algebra.smul_def, mul_comm]; rfl
    rw [e, map_smul, smul_eq_mul, mul_comm]
  have aux_sym_4295 : ∀ (i : Fin 2) (v : Fin 2 → K') (z : K'),
      φ ((∑ k : Fin (de + 1), aux_sym_3836 (i, k) * (s (v 0) ^ (k : ℕ) * s (v 1) ^ (de - k))) * s z) =
        (∑ k : Fin (de + 1), φ (aux_sym_3836 (i, k)) * (v 0 ^ (k : ℕ) * v 1 ^ (de - k))) * z := by
    intro i v z
    rw [Finset.sum_mul, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← map_pow, ← map_pow, ← map_mul, mul_assoc, ← map_mul, key]
    ring
  have h_step_37427 : ∀ x ∈ T, aux_sym_9970 de (fun aux_sym_10199 => φ (aux_sym_3836 aux_sym_10199)) (aux_sym_8458 x) (aux_sym_8458 (y x)) := by
    intro x hx
    have h := congrArg φ (h_step_11052 x hx)
    unfold aux_sym_9970 at h ⊢
    rw [eq_of_ring_hom_option_lem_2] at h
    rw [aux_sym_4295, aux_sym_4295] at h
    exact h
  have aux_sym_7598 : ∀ x ∈ T, aux_sym_9970 de (fun aux_sym_10199 => s (φ (aux_sym_3836 aux_sym_10199))) (aux_sym_8458 (x.map s))
      (fun i => s (aux_sym_8458 (y x) i)) := by
    intro x hx
    have h := congrArg s (h_step_37427 x hx)
    unfold aux_sym_9970 at h ⊢
    rw [eq_of_ring_hom_option_lem_2]
    simpa only [map_mul, map_sum, map_pow] using h
  have hy0 : ∀ x ∈ T, (fun i => s (aux_sym_8458 (y x) i)) ≠ 0 := by
    intro x _
    rw [← eq_of_ring_hom_option_lem_2]
    exact ne_zero_of_option_lem_8 _
  obtain ⟨μ, h_step_30977⟩ := eq_of_finset_card_lem_5 m0 g T (fun x => x.map s) (Option.map_injective s.injective)
    (fun x i => s (aux_sym_8458 (y x) i)) hy0 (by omega) h_step_11052 _ aux_sym_7598
  have hμ : μ ≠ 0 := by
    rintro rfl
    have h := congrFun h_step_30977 (i₀, Fin.last de)
    simp only [zero_smul, Pi.zero_apply] at h
    exact hφ ((map_eq_zero_iff s s.injective).mp h)
  have hcomp : ∀ i : Fin 2, (fun k => s (φ (aux_sym_3836 (i, k)))) = fun k => μ * aux_sym_3836 (i, k) := fun i =>
    funext fun k => by simpa using congrFun h_step_30977 (i, k)
  have hF : g.F = aux_sym_198 de (fun k => aux_sym_3836 (0, k)) := aux_eq_lem_2245 m0 g 0
  have hG : g.G = aux_sym_198 de (fun k => aux_sym_3836 (1, k)) := aux_eq_lem_2245 m0 g 1
  refine ⟨⟨aux_sym_198 de (fun k => φ (aux_sym_3836 (0, k))), aux_sym_198 de (fun k => φ (aux_sym_3836 (1, k))), aux_lem_17386 _ _,
    aux_lem_17386 _ _, ?_⟩, μ⁻¹, inv_ne_zero hμ, ?_, ?_⟩
  · intro v aux_sym_6589
    by_contra hcon
    push Not at hcon
    let ψ : AlgebraicClosure K' →ₐ[K'] AlgebraicClosure K := IsAlgClosed.lift
    have aux_sym_1515 : ∀ i : Fin 2, ψ (MvPolynomial.aeval v (aux_sym_198 de (fun k => φ (aux_sym_3836 (i, k))))) =
        algebraMap K (AlgebraicClosure K) μ *
          MvPolynomial.aeval (fun j => ψ (v j)) (aux_sym_198 de (fun k => aux_sym_3836 (i, k))) := by
      intro i
      rw [aeval_lem_9, aeval_lem_9, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_mul, map_pow, map_pow, AlgHom.commutes,
        IsScalarTower.algebraMap_apply K' K (AlgebraicClosure K)]
      have h : s (φ (aux_sym_3836 (i, k))) = μ * aux_sym_3836 (i, k) := congrFun (hcomp i) k
      rw [show algebraMap K' K (φ (aux_sym_3836 (i, k))) = s (φ (aux_sym_3836 (i, k))) from rfl, h, map_mul]
      ring
    have hv' : (fun j => ψ (v j)) ≠ 0 := by
      intro h
      apply aux_sym_6589
      funext j
      have := congrFun h j
      simpa using this
    have hμ' : algebraMap K (AlgebraicClosure K) μ ≠ 0 := (_root_.map_ne_zero _).mpr hμ
    rcases g.aux_sym_5360 _ hv' with h | h
    · apply h
      have := aux_sym_1515 0
      rw [hcon.1, map_zero] at this
      rw [hF]
      exact (mul_eq_zero.mp this.symm).resolve_left hμ'
    · apply h
      have := aux_sym_1515 1
      rw [hcon.2, map_zero] at this
      rw [hG]
      exact (mul_eq_zero.mp this.symm).resolve_left hμ'
  · show g.F = MvPolynomial.C μ⁻¹ * MvPolynomial.map s (aux_sym_198 de (fun k => φ (aux_sym_3836 (0, k))))
    rw [aux_lem_4785, hcomp 0, aux_eq_lem_4425, ← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ hμ,
      MvPolynomial.C_1, one_mul]
    exact hF
  · show g.G = MvPolynomial.C μ⁻¹ * MvPolynomial.map s (aux_sym_198 de (fun k => φ (aux_sym_3836 (1, k))))
    rw [aux_lem_4785, hcomp 1, aux_eq_lem_4425, ← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ hμ,
      MvPolynomial.C_1, one_mul]
    exact hG

end AuxNs604.M
