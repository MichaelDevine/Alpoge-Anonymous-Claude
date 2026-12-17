import Proofs.NumberField.NumberFieldMvpolyPoly23
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace aux_sym_10004.aux_sym_7836
open MvPolynomial AuxNs
open aux_sym_10004.L (aux_sym_34 AuxNs262 aux_sym_378 aux_sym_5331 evalDef_14)
section
variable (κ : Type) [Field κ]
def primeDef_72 : Prop := ∀ N (f : AuxNs.aux_sym_328 κ N) (p : aux_sym_7951 κ N), Prime p → ∃ q, Prime q ∧ ∀ a, p ∣ f.pull a ↔ q ∣ a
def auxDef_3078 : Prop := (∀ A B : aux_sym_7951 κ 1, (∀ y, eval y A = 0 → eval y B = 0 → y = 0) → IsRelPrime A B) ∧
  ∀ n : Fin 3 → κ, n ≠ 0 → Prime (aux_sym_378 n) ∧ ∀ A : aux_sym_7951 κ 2, (eval 0 A = 0 → ∃ y, y ≠ 0 ∧ eval y (aux_sym_378 n) = 0 ∧ eval y A = 0) ∧
    ∀ p s, n = crossProduct p s → (∀ a b : κ, eval (a • p + b • s) A = 0) → aux_sym_378 n ∣ A
def auxDef_5346 : Prop := ∀ (A B D u : aux_sym_7951 κ 2) (n : ℕ), AuxNs781 A → AuxNs781 B → AuxNs781 D → 0 < A.totalDegree → 0 < B.totalDegree →
  0 < D.totalDegree → evalDef_14 A B D → D ^ n * u ∈ Ideal.span {A, B} → u ∈ Ideal.span {A, B}
def auxDef_11674 : Prop := auxDef_3078 κ → auxDef_5346 κ
def auxDef_6107 : Prop := ∀ N (f : AuxNs.aux_sym_328 κ N), 2 ≤ f.d → (∀ q, Prime q → aux_sym_34 f q → q ^ (f.d - 1) ∣ f.aux_sym_211) ∧
  (∀ q l n, aux_sym_34 (f.pow l) q → aux_sym_34 (f.pow (l * n)) q) ∧
  ∀ s : Finset (aux_sym_7951 κ N), (∀ q ∈ s, AuxNs262 f q) → (∀ q ∈ s, ∀ q' ∈ s, Associated q q' → q = q') → ∑ q ∈ s, q.totalDegree ≤ N + 1
def auxDef_4247 : Prop := primeDef_72 κ → auxDef_6107 κ
def auxDef_4762 : Prop := ∀ q : aux_sym_7951 κ 2, Prime q → q.IsHomogeneous 3 → ∃ v w n : Fin 3 → κ, v ≠ 0 ∧ n ≠ 0 ∧ aux_sym_378 n ∣ aux_sym_5331 v q ∧
  evalDef_14 (aux_sym_378 n) (aux_sym_5331 w q) q
def auxDef_2721 : Prop := auxDef_3078 κ → auxDef_4762 κ
def primeDef_89 : Prop := ∀ (f : AuxNs.aux_sym_328 κ 2) (q : aux_sym_7951 κ 2), 2 ≤ f.d → Prime q → q.IsHomogeneous 3 → ¬ aux_sym_34 f q
def auxDef_12072 : Prop := primeDef_72 κ → auxDef_3078 κ → auxDef_5346 κ → auxDef_6107 κ → auxDef_4762 κ → primeDef_89 κ
end
variable {κ : Type} [Field κ] [IsAlgClosed κ] [CharZero κ]

theorem prime_iff_of_ring_hom_lem {R S : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [CommRing S] [IsDomain S] [UniqueFactorizationMonoid S] (φ : R →+* S)
    (hinj : Function.Injective φ) (hint : φ.IsIntegral) (p : S) (hp : Prime p) :
    ∃ q : R, Prime q ∧ ∀ a, p ∣ φ a ↔ q ∣ a := by
  let _ := φ.toAlgebra
  have : Algebra.IsIntegral R S := ⟨fun x => hint x⟩
  have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).2 hinj
  have hP : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).2 hp
  set P : Ideal S := Ideal.span {p} with h_step_45036
  set Q : Ideal R := P.under R with h_step_49587
  have hQ : Q.IsPrime := Ideal.IsPrime.under R P
  have h_step_42869 : Q ≠ ⊥ := Ideal.under_ne_bot_of_integral_mem hp.ne_zero
    (Ideal.mem_span_singleton_self p) (Algebra.IsIntegral.isIntegral p)
  obtain ⟨q, h_step_3981, hq⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot hQ h_step_42869
  have hQ' : (Ideal.span {q}).IsPrime := (Ideal.span_singleton_prime hq.ne_zero).2 hq
  have : P.LiesOver Q := ⟨rfl⟩
  have hle : Ideal.span {q} ≤ Q := (Ideal.span_singleton_le_iff_mem _).2 h_step_3981
  obtain ⟨P', h_step_28376, hP', h_step_53634⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := Ideal.span {q}) P hle
  have h_step_42192 : Ideal.span {q} = P'.under R := h_step_53634.over
  have h_step_42507 : P' ≠ ⊥ := by
    intro h
    have hmem : q ∈ P'.under R := h_step_42192 ▸ Ideal.mem_span_singleton_self q
    rw [h] at hmem
    have : algebraMap R S q = 0 := by simpa [Ideal.mem_comap] using hmem
    exact hq.ne_zero (hinj (by simpa [RingHom.algebraMap_toAlgebra] using this))
  obtain ⟨r, h_step_51222, hr⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot hP' h_step_42507
  have hpr : p ∣ r := Ideal.mem_span_singleton.1 (h_step_28376 h_step_51222)
  obtain ⟨c, hc⟩ := hp.irreducible.dvd_symm hr.irreducible hpr
  have h_step_25614 : p ∈ P' := by rw [hc]; exact P'.mul_mem_right c h_step_51222
  have h_step_44488 : P' = P := le_antisymm h_step_28376 ((Ideal.span_singleton_le_iff_mem _).2 h_step_25614)
  have h_step_52439 : Q = Ideal.span {q} := by rw [h_step_42192, h_step_44488]
  refine ⟨q, hq, fun a => ?_⟩
  rw [← Ideal.mem_span_singleton, ← Ideal.mem_span_singleton, ← h_step_52439]
  show φ a ∈ P ↔ a ∈ P.comap (algebraMap R S)
  rfl

theorem aux_sym_1175 : primeDef_72 κ := by
  intro N f p hp
  exact prime_iff_of_ring_hom_lem f.pull.toRingHom f.aux_injective_lem_156 f.aux_lem_32796 p hp
theorem mem_of_ideal_eval_lem {N : ℕ} (I : Ideal (aux_sym_7951 κ N)) (q : aux_sym_7951 κ N)
    (h : ∀ y, (∀ p ∈ I, eval y p = 0) → eval y q = 0) : q ∈ I.radical := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := κ)]
  intro y hy
  simp only [mem_zeroLocus_iff, coe_aeval_eq_eval] at hy
  simpa [coe_aeval_eq_eval] using h y hy

theorem of_eval_lem_3 (A B : aux_sym_7951 κ 1) (h : ∀ y, eval y A = 0 → eval y B = 0 → y = 0) :
    IsRelPrime A B := by
  have hx : ∀ i : Fin 2, ∃ m : ℕ, (X i : aux_sym_7951 κ 1) ^ m ∈ Ideal.span {A, B} := by
    intro i
    refine mem_of_ideal_eval_lem (Ideal.span {A, B}) (X i) (fun y hy => ?_)
    have h0 := h y (hy A (Ideal.subset_span (by simp))) (hy B (Ideal.subset_span (by simp)))
    simp [h0]
  obtain ⟨m0, h0⟩ := hx 0
  obtain ⟨m1, h1⟩ := hx 1
  have hr : IsRelPrime ((X 0 : aux_sym_7951 κ 1) ^ m0) ((X 1 : aux_sym_7951 κ 1) ^ m1) := by
    apply IsRelPrime.pow
    rw [(X_prime (i := (0 : Fin 2)) (R := κ)).irreducible.isRelPrime_iff_not_dvd]
    rintro ⟨c, hc⟩
    have := congrArg (eval ![0, 1]) hc
    simp at this
  intro d hA hB
  have hd : ∀ x ∈ Ideal.span {A, B}, d ∣ x := by
    intro x hx
    obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp hx
    exact dvd_add (dvd_mul_of_dvd_right hA a) (dvd_mul_of_dvd_right hB b)
  exact hr (hd _ h0) (hd _ h1)

theorem eval_ne_zero_lem_5 (B : aux_sym_7951 κ 1) (h0 : eval 0 B = 0) : ∃ z, z ≠ 0 ∧ eval z B = 0 := by
  by_contra aux_sym_8036
  have hr := of_eval_lem_3 B B (fun y hy _ => by
    by_contra hy0
    exact aux_sym_8036 ⟨y, hy0, hy⟩)
  have hu : IsUnit B := hr dvd_rfl dvd_rfl
  have := hu.map (eval (0 : Fin 2 → κ))
  rw [h0] at this
  exact not_isUnit_zero this

theorem prime_lem_16 {N : ℕ} (n : Fin (N + 1) → κ) (hn : n ≠ 0) : Prime (aux_sym_378 n) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
  set r : aux_sym_7951 κ N := ∑ i, C (if i = j then 0 else n i) * X i with hr
  have hl : aux_sym_378 n = C (n j) * X j + r := by
    have : ∀ i, C (n i) * X i - C (if i = j then 0 else n i) * X i =
        if i = j then C (n j) * (X j : aux_sym_7951 κ N) else 0 := by
      intro i; split_ifs with h <;> simp [h]
    rw [← sub_eq_iff_eq_add]
    simp only [aux_sym_378, r, ← Finset.sum_sub_distrib, this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  let ψ : aux_sym_7951 κ N →ₐ[κ] aux_sym_7951 κ N := aeval (fun i => if i = j then C (n j) * X j + r else X i)
  let φ : aux_sym_7951 κ N →ₐ[κ] aux_sym_7951 κ N := aeval (fun i => if i = j then C (n j)⁻¹ * (X j - r) else X i)
  have h_step_10311 : ψ r = r := by
    simp only [ψ, r, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs with h <;> simp [h]
  have h_step_16293 : φ r = r := by
    simp only [φ, r, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs with h <;> simp [h]
  have hinv : C (n j)⁻¹ * C (n j) = (1 : aux_sym_7951 κ N) := by rw [← C_mul, inv_mul_cancel₀ hj, C_1]
  have h1 : ψ.comp φ = AlgHom.id κ (aux_sym_7951 κ N) := by
    apply algHom_ext; intro i
    by_cases h : i = j
    · subst h
      have e1 : φ (X i) = C (n i)⁻¹ * (X i - r) := by simp [φ]
      have e2 : ψ (X i) = C (n i) * X i + r := by simp [ψ]
      rw [AlgHom.comp_apply, e1, map_mul, map_sub, e2, h_step_10311, AlgHom.id_apply]
      have : ψ (C (n i)⁻¹) = C (n i)⁻¹ := by simp [ψ]
      rw [this, add_sub_cancel_right, ← mul_assoc, hinv, one_mul]
    · simp [φ, ψ, h]
  have h2 : φ.comp ψ = AlgHom.id κ (aux_sym_7951 κ N) := by
    apply algHom_ext; intro i
    by_cases h : i = j
    · subst h
      have e1 : φ (X i) = C (n i)⁻¹ * (X i - r) := by simp [φ]
      have e2 : ψ (X i) = C (n i) * X i + r := by simp [ψ]
      rw [AlgHom.comp_apply, e2, map_add, map_mul, e1, h_step_16293, AlgHom.id_apply]
      have : φ (C (n i)) = C (n i) := by simp [φ]
      rw [this, ← mul_assoc, mul_comm (C (n i)) (C (n i)⁻¹), hinv, one_mul, sub_add_cancel]
    · simp [φ, ψ, h]
  let e : aux_sym_7951 κ N ≃ₐ[κ] aux_sym_7951 κ N := AlgEquiv.ofAlgHom ψ φ h1 h2
  have he : e (X j) = aux_sym_378 n := by
    rw [hl]; simp [e, ψ]
  rw [← he]
  exact (MulEquiv.prime_iff (e : aux_sym_7951 κ N ≃* aux_sym_7951 κ N)).mpr X_prime

theorem aux_sym_215 : auxDef_3078 κ := by
  refine ⟨of_eval_lem_3, fun n hn => ⟨prime_lem_16 n hn, fun A => ⟨?_, ?_⟩⟩⟩
  · intro h_step_37854
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
    let x0 : aux_sym_7951 κ 1 := C (n j)⁻¹ * -(∑ t : Fin 2, C (n (j.succAbove t)) * X t)
    let g : Fin 3 → aux_sym_7951 κ 1 := Fin.insertNth j x0 (fun t => X t)
    have hb : ∀ z, eval z (bind₁ g A) = eval (fun i => eval z (g i)) A := fun z => by
      simpa [coe_aeval_eq_eval] using aeval_bind₁ z g A
    have hg : ∀ z : Fin 2 → κ, (fun i => eval z (g i)) = Fin.insertNth j (eval z x0) z := by
      intro z; funext i
      refine Fin.succAboveCases j ?_ ?_ i <;> simp [g]
    have hl : ∀ z, eval (Fin.insertNth j (eval z x0) z) (aux_sym_378 n) = 0 := by
      intro z
      simp only [aux_sym_378, map_sum, map_mul, eval_C, eval_X]
      rw [Fin.sum_univ_succAbove _ j]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, x0, map_mul, map_neg,
        map_sum, eval_C, eval_X]
      rw [← mul_assoc, mul_inv_cancel₀ hj, one_mul, neg_add_cancel]
    have h_step_3291 : eval (0 : Fin 2 → κ) x0 = 0 := by simp [x0]
    obtain ⟨z, hz, h_step_37778⟩ := eval_ne_zero_lem_5 (bind₁ g A) (by
      rw [hb, hg, h_step_3291]
      have : Fin.insertNth (α := fun _ => κ) j 0 0 = 0 := by
        funext i; refine Fin.succAboveCases j ?_ ?_ i <;> simp
      rw [this, h_step_37854])
    refine ⟨Fin.insertNth j (eval z x0) z, ?_, hl z, ?_⟩
    · intro h; apply hz; funext t
      have := congrFun h (j.succAbove t)
      simpa using this
    · rw [← hg, ← hb, h_step_37778]
  · intro p s hn' hA
    subst hn'
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
    have hprime := prime_lem_16 _ hn
    have hI : (Ideal.span {aux_sym_378 (crossProduct p s)}).IsPrime :=
      (Ideal.span_singleton_prime hprime.ne_zero).mpr hprime
    have hmem : A ∈ (Ideal.span {aux_sym_378 (crossProduct p s)}).radical := by
      refine mem_of_ideal_eval_lem _ A (fun y hy => ?_)
      have hy0 : eval y (aux_sym_378 (crossProduct p s)) = 0 := hy _ (Ideal.subset_span rfl)
      simp [aux_sym_378, Fin.sum_univ_succ, cross_apply] at hy0
      have hc : ∀ i, (crossProduct p s) j * y i =
          (crossProduct y s) j * p i + (crossProduct p y) j * s i := by
        intro i
        simp only [cross_apply]
        fin_cases i <;> fin_cases j <;> simp <;>
          first | linear_combination hy0 | linear_combination -hy0 | ring
      have key : y = ((crossProduct p s j)⁻¹ * (crossProduct y s) j) • p +
          ((crossProduct p s j)⁻¹ * (crossProduct p y) j) • s := by
        funext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [mul_assoc, mul_assoc, ← mul_add, ← hc i, ← mul_assoc, inv_mul_cancel₀ hj, one_mul]
      rw [key]
      exact hA _ _
    rw [hI.radical] at hmem
    exact Ideal.mem_span_singleton.mp hmem
theorem ideal_mem_of_eval_lem_2 (A B D : aux_sym_7951 κ 2) (h : evalDef_14 A B D) (p : aux_sym_7951 κ 2) (hp : eval 0 p = 0) :
    ∃ m, p ^ m ∈ Ideal.span {A, B, D} := by
  have : p ∈ (Ideal.span {A, B, D}).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := κ)]
    rw [mem_vanishingIdeal_iff]
    intro x hx
    rw [mem_zeroLocus_iff] at hx
    have hA := hx A (Ideal.subset_span (by simp))
    have hB := hx B (Ideal.subset_span (by simp))
    have hD := hx D (Ideal.subset_span (by simp))
    have e : ∀ q : aux_sym_7951 κ 2, aeval x q = eval x q := fun q => rfl
    rw [e] at hA hB hD ⊢
    rw [h x hA hB hD, hp]
  exact this

theorem eval_eq_zero_of_mvpoly_lem_6 {σ : Type} (A : MvPolynomial σ κ) (hA : AuxNs781 A) (h : 0 < A.totalDegree) :
    eval 0 A = 0 := by
  rw [eval_zero, constantCoeff_eq]
  exact hA.2.coeff_eq_zero (d := 0) (by simp; omega)

theorem eval_eq_zero_of_mvpoly_lem_10 (A B D : aux_sym_7951 κ 2) (hA : A.IsHomogeneous A.totalDegree) (hB : B.IsHomogeneous B.totalDegree)
    (hD : D.IsHomogeneous D.totalDegree) (ha : 0 < A.totalDegree) (hb : 0 < B.totalDegree)
    (hd : 0 < D.totalDegree) (h : evalDef_14 A B D) :
    {y : Fin 3 → κ | eval y A = 0 ∧ eval y B = 0 ∧ eval y D = 1}.Finite := by
  let f : AuxNs.aux_sym_328 κ 2 :=
    { F := ![A ^ (B.totalDegree * D.totalDegree), B ^ (A.totalDegree * D.totalDegree),
        D ^ (A.totalDegree * B.totalDegree)]
      d := A.totalDegree * B.totalDegree * D.totalDegree
      d_pos := by positivity
      hom := by
        intro i
        fin_cases i
        · show (A ^ (B.totalDegree * D.totalDegree)).IsHomogeneous _
          rw [show A.totalDegree * B.totalDegree * D.totalDegree =
            A.totalDegree * (B.totalDegree * D.totalDegree) by ring]
          exact hA.pow _
        · show (B ^ (A.totalDegree * D.totalDegree)).IsHomogeneous _
          rw [show A.totalDegree * B.totalDegree * D.totalDegree =
            B.totalDegree * (A.totalDegree * D.totalDegree) by ring]
          exact hB.pow _
        · show (D ^ (A.totalDegree * B.totalDegree)).IsHomogeneous _
          rw [show A.totalDegree * B.totalDegree * D.totalDegree =
            D.totalDegree * (A.totalDegree * B.totalDegree) by ring]
          exact hD.pow _
      aux_sym_8135 := by
        intro y hy
        have h0 := hy 0
        have h1 := hy 1
        have h2 := hy 2
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, map_pow,
          Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
        exact h y (pow_eq_zero_iff (by positivity) |>.1 h0) (pow_eq_zero_iff (by positivity) |>.1 h1)
          (pow_eq_zero_iff (by positivity) |>.1 h2) }
  have key : ∀ i : Fin 3, ∃ q : Polynomial κ, q ≠ 0 ∧
      ∀ y ∈ {y : Fin 3 → κ | eval y A = 0 ∧ eval y B = 0 ∧ eval y D = 1}, q.IsRoot (y i) := by
    intro i
    obtain ⟨p, aux_sym_6094, hp⟩ := f.aux_lem_32796 (X i)
    refine ⟨p.map (eval ![0, 0, 1]), (aux_sym_6094.map _).ne_zero, ?_⟩
    intro y hy
    have hc : (eval y).comp f.pull.toRingHom = eval ![0, 0, 1] := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [AuxNs.aux_sym_328.pull]
      · intro j
        fin_cases j <;>
          simp [AuxNs.aux_sym_328.pull, f, hy.1, hy.2.1, hy.2.2, zero_pow (Nat.mul_pos hb hd).ne',
            zero_pow (Nat.mul_pos ha hd).ne']
    have := congrArg (eval y) hp
    rw [Polynomial.hom_eval₂, map_zero, hc] at this
    rw [Polynomial.IsRoot, Polynomial.eval_map]
    simpa using this
  choose q aux_sym_2439 hq using key
  refine (Set.Finite.pi' (t := fun i => {z | (q i).IsRoot z})
    fun i => Polynomial.finite_setOfPred_isRoot (aux_sym_2439 i)).subset ?_
  intro y hy i
  exact hq i y hy


theorem aux_eq_lem_5595 (c0 c1 : κ) (q : aux_sym_7951 κ 1) :
    bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → aux_sym_7951 κ 1) (bind₁ (![X 0, X 1] : Fin 2 → aux_sym_7951 κ 2) q) = q := by
  rw [bind₁_bind₁]
  have e : (fun i => bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → aux_sym_7951 κ 1) ((![X 0, X 1] : Fin 2 → aux_sym_7951 κ 2) i))
      = X := by
    funext i
    fin_cases i <;> simp
  rw [e, bind₁_X_left]
  rfl

theorem aux_lem_15316 (c0 c1 : κ) (x : aux_sym_7951 κ 2) :
    X 2 + C c0 * X 0 + C c1 * X 1 ∣ x - bind₁ (![X 0, X 1] : Fin 2 → aux_sym_7951 κ 2)
      (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → aux_sym_7951 κ 1) x) := by
  induction x using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, map_add, show p + q - (_ + _) = (p - bind₁ (![X 0, X 1] : Fin 2 → aux_sym_7951 κ 2)
      (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → aux_sym_7951 κ 1) p)) + (q - bind₁ (![X 0, X 1] : Fin 2 → aux_sym_7951 κ 2)
      (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → aux_sym_7951 κ 1) q)) by ring]
    exact dvd_add hp hq
  | mul_X p n hp =>
    have hn : X 2 + C c0 * X 0 + C c1 * X 1 ∣ X n - bind₁ (![X 0, X 1] : Fin 2 → aux_sym_7951 κ 2)
        (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → aux_sym_7951 κ 1) (X n)) := by
      fin_cases n
      · simp
      · simp
      · simp only [bind₁_X_right]
        refine ⟨1, ?_⟩
        simp
        ring
    rw [map_mul, map_mul]
    rw [show p * X n - _ * _ = (p - bind₁ (![X 0, X 1] : Fin 2 → aux_sym_7951 κ 2)
      (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → aux_sym_7951 κ 1) p)) * X n + bind₁ (![X 0, X 1] : Fin 2 → aux_sym_7951 κ 2)
      (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → aux_sym_7951 κ 1) p) * (X n - bind₁ (![X 0, X 1] : Fin 2 → aux_sym_7951 κ 2)
        (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → aux_sym_7951 κ 1) (X n))) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right hn _)

theorem eval_lem_22 (c0 c1 : κ) (A : aux_sym_7951 κ 2) (y : Fin 2 → κ) :
    eval y (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → aux_sym_7951 κ 1) A) =
      eval ![y 0, y 1, -(c0 * y 0 + c1 * y 1)] A := by
  have h1 : ∀ q : aux_sym_7951 κ 1, eval y q = aeval y q := fun q => rfl
  have h2 : ∀ q : aux_sym_7951 κ 2, eval ![y 0, y 1, -(c0 * y 0 + c1 * y 1)] q = aeval ![y 0, y 1, -(c0 * y 0 + c1 * y 1)] q :=
    fun q => rfl
  rw [h1, h2, aeval_bind₁]
  congr 2
  funext i
  fin_cases i <;> simp

theorem ideal_mem_of_eval_lem (hL : auxDef_3078 κ) (A B : aux_sym_7951 κ 2) (c0 c1 : κ) (hB0 : eval 0 B = 0)
    (h : ∀ y : Fin 3 → κ, eval y A = 0 → eval y B = 0 → y 2 + c0 * y 0 + c1 * y 1 = 0 → y = 0) (u : aux_sym_7951 κ 2)
    (hu : (X 2 + C c0 * X 0 + C c1 * X 1) * u ∈ Ideal.span {A, B}) : u ∈ Ideal.span {A, B} := by
  have h_step_6366 := aux_eq_lem_5595 c0 c1
  have hcong := aux_lem_15316 c0 c1
  have h_step_41428 := eval_lem_22 c0 c1
  have h_step_33735 : bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → aux_sym_7951 κ 1) (X 2 + C c0 * X 0 + C c1 * X 1) = 0 := by
    simp
  have h_step_17229 : (X 2 + C c0 * X 0 + C c1 * X 1 : aux_sym_7951 κ 2) ≠ 0 := by
    intro h0
    have := congrArg (eval ![0, 0, 1]) h0
    simp at this
  generalize hρ : (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → aux_sym_7951 κ 1)) = ρ at h_step_6366 hcong h_step_41428 h_step_33735
  generalize hσ : (bind₁ (![X 0, X 1] : Fin 2 → aux_sym_7951 κ 2)) = σ at h_step_6366 hcong
  generalize hl : (X 2 + C c0 * X 0 + C c1 * X 1 : aux_sym_7951 κ 2) = l at hcong h_step_33735 h_step_17229 hu
  have aux_sym_5181 : ∀ x, ρ x = 0 → l ∣ x := fun x hx => by
    have := hcong x
    rwa [hx, map_zero, sub_zero] at this
  have hcop : IsRelPrime (ρ A) (ρ B) := by
    apply hL.1
    intro y hyA h_step_17361
    rw [h_step_41428] at hyA h_step_17361
    have := h _ hyA h_step_17361 (by simp)
    funext i
    fin_cases i
    · simpa using congrFun this 0
    · simpa using congrFun this 1
  obtain ⟨α, β, hαβ⟩ := Ideal.mem_span_pair.1 hu
  have e1 : ρ α * ρ A + ρ β * ρ B = 0 := by
    have := congrArg ρ hαβ
    rw [map_add, map_mul, map_mul, map_mul, h_step_33735, zero_mul] at this
    exact this
  have hdvd : ρ A ∣ ρ β * ρ B := ⟨-ρ α, by linear_combination e1⟩
  obtain ⟨γ', hγ'⟩ := hcop.dvd_of_dvd_mul_right hdvd
  have hβ : ρ (β - σ γ' * A) = 0 := by
    rw [map_sub, map_mul, h_step_6366, hγ']
    ring
  obtain ⟨h_step_39726, h_step_10953⟩ := aux_sym_5181 _ hβ
  have hα : ρ (α + σ γ' * B) = 0 := by
    have h3 : ρ (α + σ γ' * B) * ρ A = 0 := by
      have e2 : (α + σ γ' * B) * A = l * u - l * h_step_39726 * B := by linear_combination hαβ - B * h_step_10953
      rw [← map_mul, e2, map_sub, map_mul, map_mul, map_mul, h_step_33735]
      ring
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact h4
    · exfalso
      rw [h4, isRelPrime_zero_left] at hcop
      have h5 := (hcop.map (eval (0 : Fin 2 → κ))).ne_zero
      apply h5
      rw [h_step_41428]
      convert hB0 using 3
      funext i
      fin_cases i <;> simp
  obtain ⟨h_step_17806, hα1⟩ := aux_sym_5181 _ hα
  have aux_sym_7858 : l * u = l * (h_step_17806 * A + h_step_39726 * B) := by
    linear_combination (-1 : aux_sym_7951 κ 2) * hαβ + A * hα1 + B * h_step_10953
  rw [mul_left_cancel₀ h_step_17229 aux_sym_7858]
  exact Ideal.mem_span_pair.2 ⟨h_step_17806, h_step_39726, rfl⟩

theorem aux_ne_zero_lem_127 (S : Set (Fin 3 → κ)) (hS : S.Finite) (h0 : (0 : Fin 3 → κ) ∉ S) :
    ∃ c0 c1 : κ, ∀ y ∈ S, y 2 + c0 * y 0 + c1 * y 1 ≠ 0 := by
  have hfin : (⋃ y ∈ S, {t : κ | (Polynomial.C (y 0) * Polynomial.X ^ 2 + Polynomial.C (y 1) * Polynomial.X +
      Polynomial.C (y 2)).IsRoot t}).Finite := by
    refine hS.biUnion fun y hy => Polynomial.finite_setOfPred_isRoot ?_
    intro hp
    have e0 := congrArg (fun p => Polynomial.coeff p 0) hp
    have e1 := congrArg (fun p => Polynomial.coeff p 1) hp
    have e2 := congrArg (fun p => Polynomial.coeff p 2) hp
    simp [Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_C] at e0 e1 e2
    have hy0 : y = 0 := by
      funext i
      fin_cases i
      · simpa using e2
      · simpa using e1
      · simpa using e0
    exact h0 (hy0 ▸ hy)
  obtain ⟨t, ht⟩ := hfin.exists_notMem
  refine ⟨t ^ 2, t, fun y hy hz => ht ?_⟩
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  refine ⟨y, hy, ?_⟩
  simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  linear_combination hz

theorem aux_lem_29270 : auxDef_11674 κ := by
  unfold auxDef_11674 auxDef_5346
  intro hL A B D u n hA hB hD aux_sym_1012 h_step_14542 h_step_16601 hN hu
  have core : ∀ v : aux_sym_7951 κ 2, D * v ∈ Ideal.span {A, B} → v ∈ Ideal.span {A, B} := by
    intro v aux_sym_6589
    have hS := eval_eq_zero_of_mvpoly_lem_10 A B D hA.2 hB.2 hD.2 aux_sym_1012 h_step_14542 h_step_16601 hN
    obtain ⟨c0, c1, hc⟩ := aux_ne_zero_lem_127 _ hS (by
      intro h0
      rw [Set.mem_ofPred_eq, eval_eq_zero_of_mvpoly_lem_6 D hD h_step_16601] at h0
      exact zero_ne_one h0.2.2)
    have hV : ∀ y : Fin 3 → κ, eval y A = 0 → eval y B = 0 → y 2 + c0 * y 0 + c1 * y 1 = 0 → y = 0 := by
      intro y hyA h_step_17361 aux_sym_4173
      by_contra hy0
      have h_step_12033 : eval y D ≠ 0 := fun h' => hy0 (hN y hyA h_step_17361 h')
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (eval y D)⁻¹ h_step_16601
      apply hc (z • y)
      · refine ⟨?_, ?_, ?_⟩
        · rw [show eval (z • y) A = aeval (z • y) A from rfl, aeval_eq_lem_165 hA.2 z y,
            show aeval y A = eval y A from rfl, hyA, mul_zero]
        · rw [show eval (z • y) B = aeval (z • y) B from rfl, aeval_eq_lem_165 hB.2 z y,
            show aeval y B = eval y B from rfl, h_step_17361, mul_zero]
        · rw [show eval (z • y) D = aeval (z • y) D from rfl, aeval_eq_lem_165 hD.2 z y,
            show aeval y D = eval y D from rfl, hz, inv_mul_cancel₀ h_step_12033]
      · simp only [Pi.smul_apply, smul_eq_mul]
        linear_combination z * aux_sym_4173
    obtain ⟨m, hm⟩ := ideal_mem_of_eval_lem_2 A B D hN (X 2 + C c0 * X 0 + C c1 * X 1) (by simp)
    have hlm : (X 2 + C c0 * X 0 + C c1 * X 1) ^ m * v ∈ Ideal.span {A, B} := by
      obtain ⟨a, w, hw, hwe⟩ := Ideal.mem_span_insert.1 hm
      obtain ⟨b, c, hbc⟩ := Ideal.mem_span_pair.1 hw
      rw [hwe, ← hbc]
      have e : (a * A + (b * B + c * D)) * v = (a * v) * A + (b * v) * B + c * (D * v) := by ring
      rw [e]
      refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) (Ideal.mul_mem_left _ _ aux_sym_6589)
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    have iter : ∀ k (w : aux_sym_7951 κ 2), (X 2 + C c0 * X 0 + C c1 * X 1) ^ k * w ∈ Ideal.span {A, B} →
        w ∈ Ideal.span {A, B} := by
      intro k
      induction k with
      | zero => intro w hw; simpa using hw
      | succ k ih =>
        intro w hw
        apply ideal_mem_of_eval_lem hL A B c0 c1 (eval_eq_zero_of_mvpoly_lem_6 B hB h_step_14542) hV
        apply ih
        rw [← mul_assoc, ← pow_succ]
        exact hw
    exact iter m v hlm
  induction n generalizing u with
  | zero => simpa using hu
  | succ n ih => exact core u (ih (D * u) (by rw [← mul_assoc, ← pow_succ]; exact hu))
theorem of_prime_lem_102 (hcop : primeDef_72 κ) {N : ℕ} (g : AuxNs.aux_sym_328 κ N) (q : aux_sym_7951 κ N) (hq : Prime q) (h : aux_sym_34 g q) :
    q ^ (g.d - 1) ∣ g.aux_sym_211 := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨q', hq', h_step_22689⟩ := hcop N g q hq
  have hd := g.d_pos
  have h1 : q ∣ g.pull q := by
    rw [hc]
    exact Dvd.dvd.mul_left (dvd_pow_self q (by omega)) _
  have h2 : q' ∣ q := (h_step_22689 q).1 h1
  obtain ⟨i0, aux_sym_8999⟩ := mvpoly_lem_4 hq' hq.squarefree h2
  have h3 : ¬ q ∣ g.pull (pderiv i0 q) := fun h' => aux_sym_8999 ((h_step_22689 _).1 h')
  set J : Matrix (Fin (N + 1)) (Fin (N + 1)) (aux_sym_7951 κ N) := Matrix.of fun i j => pderiv j (g.F i) with aux_sym_5952
  set w : Fin (N + 1) → aux_sym_7951 κ N := fun i => g.pull (pderiv i q) with hw
  clear_value J w
  have h4 : ∀ j, (Matrix.vecMul w J) j = q ^ (g.d - 1) * (C c * ((g.d : aux_sym_7951 κ N) * pderiv j q)) := by
    intro j
    have h5 := g.mvpoly_sum_eq_lem_2 q j
    rw [hc, Derivation.leibniz, Derivation.leibniz_pow, pderiv_C, smul_zero, add_zero] at h5
    simp only [Matrix.vecMul, dotProduct, aux_sym_5952, hw, Matrix.of_apply]
    rw [← h5, nsmul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  have aux_sym_10106 : J.det • w = Matrix.vecMul (Matrix.vecMul w J) J.adjugate := by
    rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one]
  have h7 : q ^ (g.d - 1) ∣ J.det * w i0 := by
    have h_step_21241 := congrFun aux_sym_10106 i0
    rw [Pi.smul_apply, smul_eq_mul] at h_step_21241
    have h_step_256 : (Matrix.vecMul (Matrix.vecMul w J) J.adjugate) i0 =
        ∑ j, (Matrix.vecMul w J) j * J.adjugate j i0 := rfl
    rw [h_step_21241, h_step_256]
    simp only [h4]
    exact Finset.dvd_sum fun j _ => Dvd.dvd.mul_right (dvd_mul_right _ _) _
  rw [hw, aux_sym_5952] at h7
  exact hq.pow_dvd_of_dvd_mul_right _ h3 h7

theorem aux_lem_28176 {N : ℕ} (f : AuxNs.aux_sym_328 κ N) (q : aux_sym_7951 κ N) (l n : ℕ) (h : aux_sym_34 (f.pow l) q) :
    aux_sym_34 (f.pow (l * n)) q := by
  induction n with
  | zero => exact ⟨1, by rw [Nat.mul_zero, aux_sym_328.aux_eq_lem_3740, aux_sym_328.aux_eq_lem_5288, _root_.pow_zero, _root_.pow_one, C_1, one_mul]⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := h
    obtain ⟨c', hc'⟩ := ih
    refine ⟨c * c' ^ (f.pow l).d, ?_⟩
    have hC : (f.pow (l * n)).pull (C c) = C c := bind₁_C_right _ _
    rw [Nat.mul_succ, aux_sym_328.aux_eq_lem_181, aux_sym_328.aux_eq_lem_10283, hc, map_mul, map_pow, hc', aux_sym_328.aux_eq_lem_4287, hC,
      mul_pow, ← pow_mul, map_mul, C_pow]
    ring

theorem aux_lem_32401 : auxDef_4247 κ := by
  intro hcop N f hd
  refine ⟨fun q hq h => of_prime_lem_102 hcop f q hq h, fun q l n h => aux_lem_28176 f q l n h,
    fun s hs hs' => ?_⟩
  classical
  let lq : aux_sym_7951 κ N → ℕ := fun q => if h : ∃ l, 0 < l ∧ aux_sym_34 (f.pow l) q then Classical.choose h else 1
  have hlq : ∀ q ∈ s, 0 < lq q ∧ aux_sym_34 (f.pow (lq q)) q := fun q hq => by
    have h := (hs q hq).2.2
    simp only [lq, h, ↓reduceDIte]
    exact Classical.choose_spec h
  have hfix : ∀ q ∈ s, aux_sym_34 (f.pow (∏ q ∈ s, lq q)) q := fun q hq => by
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem lq hq
    rw [hm]
    exact aux_lem_28176 f q _ m (hlq q hq).2
  have h_step_14704 : 0 < ∏ q ∈ s, lq q := Finset.prod_pos fun q hq => (hlq q hq).1
  generalize ∏ q ∈ s, lq q = L at hfix h_step_14704
  have hgd : 2 ≤ (f.pow L).d := by
    rw [aux_sym_328.aux_eq_lem_5288]
    exact hd.trans (Nat.le_self_pow (by omega) _)
  generalize f.pow L = g at hfix hgd
  have hdvd : ∏ q ∈ s, q ^ (g.d - 1) ∣ g.aux_sym_211 := by
    refine Finset.prod_dvd_of_isRelPrime (fun q hq q' hq' aux_sym_8036 => ?_)
      fun q hq => of_prime_lem_102 hcop g q (hs q hq).1 (hfix q hq)
    have hr : IsRelPrime q q' := (hs q hq).1.irreducible.isRelPrime_iff_not_dvd.2 fun h_step_37899 =>
      aux_sym_8036 (hs' q hq q' hq' (((hs q hq).1.dvd_prime_iff_associated (hs q' hq').1).1 h_step_37899))
    exact hr.pow
  have aux_sym_4336 : ∀ q ∈ s, (q ^ (g.d - 1)).IsHomogeneous ((g.d - 1) * q.totalDegree) := fun q hq =>
    mul_comm (q.totalDegree) (g.d - 1) ▸ (hs q hq).2.1.2.pow (g.d - 1)
  have h_step_9180 := IsHomogeneous.prod s (fun q => q ^ (g.d - 1)) (fun q => (g.d - 1) * q.totalDegree) aux_sym_4336
  have aux_sym_8036 : ∏ q ∈ s, q ^ (g.d - 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun q hq => pow_ne_zero _ (hs q hq).1.ne_zero
  have h1 := h_step_9180.totalDegree aux_sym_8036
  have h2 := totalDegree_le_of_dvd_of_isDomain hdvd g.aux_sym_3190
  have h3 := g.aux_lem_28674.totalDegree g.aux_sym_3190
  rw [h1, h3, ← Finset.mul_sum] at h2
  rw [mul_comm (N + 1) (g.d - 1)] at h2
  exact Nat.le_of_mul_le_mul_left h2 (show 0 < g.d - 1 by omega)
noncomputable def auxDef_1787 (t : Fin 3 → Fin 3 → Fin 3 → κ) (a b c : Fin 3 → κ) : κ :=
  t 0 0 0 * (a 0 * b 0 * c 0) + t 1 1 1 * (a 1 * b 1 * c 1) + t 2 2 2 * (a 2 * b 2 * c 2)
  + t 0 0 1 * (a 0 * b 0 * c 1 + a 0 * b 1 * c 0 + a 1 * b 0 * c 0)
  + t 0 0 2 * (a 0 * b 0 * c 2 + a 0 * b 2 * c 0 + a 2 * b 0 * c 0)
  + t 0 1 1 * (a 0 * b 1 * c 1 + a 1 * b 0 * c 1 + a 1 * b 1 * c 0)
  + t 0 2 2 * (a 0 * b 2 * c 2 + a 2 * b 0 * c 2 + a 2 * b 2 * c 0)
  + t 1 1 2 * (a 1 * b 1 * c 2 + a 1 * b 2 * c 1 + a 2 * b 1 * c 1)
  + t 1 2 2 * (a 1 * b 2 * c 2 + a 2 * b 1 * c 2 + a 2 * b 2 * c 1)
  + t 0 1 2 * (a 0 * b 1 * c 2 + a 0 * b 2 * c 1 + a 1 * b 0 * c 2 + a 1 * b 2 * c 0
      + a 2 * b 0 * c 1 + a 2 * b 1 * c 0)

theorem aux_sym_1087 (i j : Fin 3) (p : aux_sym_7951 κ 2) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr => simp [hp, hr]
  | mul_X p k hp =>
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add]
    rw [hp]
    simp only [Pi.single_apply]
    split_ifs <;> simp <;> ring

theorem mvpoly_eval_eq_lem_9 (φ : aux_sym_7951 κ 2) (n : ℕ) (h : φ.IsHomogeneous n) (y : Fin 3 → κ) :
    ∑ i : Fin 3, y i * eval y (pderiv i φ) = n * eval y φ := by
  have := congrArg (eval y) h.sum_X_mul_pderiv
  simpa [map_sum, nsmul_eq_mul] using this

theorem eval_eq_lem_30 (φ : aux_sym_7951 κ 2) (h : φ.IsHomogeneous 0) (y : Fin 3 → κ) :
    eval y φ = eval 0 φ := by
  rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at h
  rw [h]; simp

theorem eval_eq_lem_7 (q : aux_sym_7951 κ 2) (hq : q.IsHomogeneous 3) :
    ∃ t : Fin 3 → Fin 3 → Fin 3 → κ, (∀ y, eval y q = auxDef_1787 t y y y / 6) ∧
      ∀ v y, eval y (aux_sym_5331 v q) = auxDef_1787 t y y v / 2 := by
  set t : Fin 3 → Fin 3 → Fin 3 → κ := fun i j k => eval 0 (pderiv k (pderiv j (pderiv i q))) with ht
  have h_step_22049 : ∀ i j k, t i j k = t j i k := by
    intro i j k; simp only [ht, aux_sym_1087 i j q]
  have h_step_42418 : ∀ i j k, t i j k = t i k j := by
    intro i j k; simp only [ht, aux_sym_1087 j k (pderiv i q)]
  have h2 : ∀ i, (pderiv i q).IsHomogeneous 2 := fun i => hq.pderiv
  have h1 : ∀ i j, (pderiv j (pderiv i q)).IsHomogeneous 1 := fun i j => (h2 i).pderiv
  have h0 : ∀ i j k, (pderiv k (pderiv j (pderiv i q))).IsHomogeneous 0 := fun i j k => (h1 i j).pderiv
  have g1 : ∀ (i j : Fin 3) (y : Fin 3 → κ), eval y (pderiv j (pderiv i q)) = ∑ k : Fin 3, y k * t i j k := by
    intro i j y
    have := mvpoly_eval_eq_lem_9 _ 1 (h1 i j) y
    simp only [Nat.cast_one, one_mul] at this
    rw [← this]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eval_eq_lem_30 _ (h0 i j k) y]
  have g2 : ∀ (i : Fin 3) (y : Fin 3 → κ), eval y (pderiv i q) = (∑ j : Fin 3, y j * ∑ k : Fin 3, y k * t i j k) / 2 := by
    intro i y
    have := mvpoly_eval_eq_lem_9 _ 2 (h2 i) y
    simp only [g1] at this
    rw [this]; push_cast; ring
  have aux_sym_8244 : ∀ (y : Fin 3 → κ), eval y q = (∑ i : Fin 3, y i * ((∑ j : Fin 3, y j * ∑ k : Fin 3, y k * t i j k) / 2)) / 3 := by
    intro y
    have := mvpoly_eval_eq_lem_9 _ 3 hq y
    simp only [g2] at this
    rw [this]; push_cast; ring
  have h_step_16603 : t 0 1 0 = t 0 0 1 := (h_step_42418 0 1 0)
  have h_step_42967 : t 0 2 0 = t 0 0 2 := (h_step_42418 0 2 0)
  have h_step_38006 : t 0 2 1 = t 0 1 2 := (h_step_42418 0 2 1)
  have h_step_3268 : t 1 0 0 = t 0 0 1 := ((h_step_22049 1 0 0).trans (h_step_42418 0 1 0))
  have h_step_10833 : t 1 0 1 = t 0 1 1 := (h_step_22049 1 0 1)
  have h_step_12258 : t 1 0 2 = t 0 1 2 := (h_step_22049 1 0 2)
  have h_step_14614 : t 1 1 0 = t 0 1 1 := ((h_step_42418 1 1 0).trans (h_step_22049 1 0 1))
  have h_step_42593 : t 1 2 0 = t 0 1 2 := ((h_step_42418 1 2 0).trans (h_step_22049 1 0 2))
  have h_step_40509 : t 1 2 1 = t 1 1 2 := (h_step_42418 1 2 1)
  have h_step_50442 : t 2 0 0 = t 0 0 2 := ((h_step_22049 2 0 0).trans (h_step_42418 0 2 0))
  have h_step_51503 : t 2 0 1 = t 0 1 2 := ((h_step_22049 2 0 1).trans (h_step_42418 0 2 1))
  have h_step_43399 : t 2 0 2 = t 0 2 2 := (h_step_22049 2 0 2)
  have h_step_1053 : t 2 1 0 = t 0 1 2 := (((h_step_22049 2 1 0).trans (h_step_42418 1 2 0)).trans (h_step_22049 1 0 2))
  have h_step_53164 : t 2 1 1 = t 1 1 2 := ((h_step_22049 2 1 1).trans (h_step_42418 1 2 1))
  have h_step_49967 : t 2 1 2 = t 1 2 2 := (h_step_22049 2 1 2)
  have h_step_4190 : t 2 2 0 = t 0 2 2 := ((h_step_42418 2 2 0).trans (h_step_22049 2 0 2))
  have h_step_172 : t 2 2 1 = t 1 2 2 := ((h_step_42418 2 2 1).trans (h_step_22049 2 1 2))
  refine ⟨t, fun y => ?_, fun v y => ?_⟩
  · rw [aux_sym_8244]
    simp only [Fin.sum_univ_three, h_step_16603, h_step_42967, h_step_38006, h_step_3268, h_step_10833, h_step_12258, h_step_14614, h_step_42593, h_step_40509, h_step_50442, h_step_51503, h_step_43399, h_step_1053, h_step_53164, h_step_49967, h_step_4190, h_step_172]
    unfold auxDef_1787; ring
  · have : eval y (aux_sym_5331 v q) = ∑ i : Fin 3, v i * eval y (pderiv i q) := by
      simp [aux_sym_5331, map_sum]
    rw [this]
    simp only [g2, Fin.sum_univ_three, h_step_16603, h_step_42967, h_step_38006, h_step_3268, h_step_10833, h_step_12258, h_step_14614, h_step_42593, h_step_40509, h_step_50442, h_step_51503, h_step_43399, h_step_1053, h_step_53164, h_step_49967, h_step_4190, h_step_172]
    unfold auxDef_1787; ring

theorem aux_eq_lem_13340 (n S R yi aux_sym_5436 bi : κ) (h : n ≠ 0) (e : yi * n = S * aux_sym_5436 + R * bi) :
    yi = S / n * aux_sym_5436 + R / n * bi := by
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff h]
  exact e

theorem aux_eq_lem_5722 (a b y : Fin 3 → κ) (hab : crossProduct a b ≠ 0)
    (hy : crossProduct a b ⬝ᵥ y = 0) : ∃ s r : κ, y = s • a + r • b := by
  rw [cross_apply] at hab hy
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hy
  have aux_sym_8036 : a 1 * b 2 - a 2 * b 1 ≠ 0 ∨ a 2 * b 0 - a 0 * b 2 ≠ 0 ∨ a 0 * b 1 - a 1 * b 0 ≠ 0 := by
    by_contra h
    push Not at h
    apply hab
    ext i; fin_cases i <;> simp [h.1, h.2.1, h.2.2]
  rcases aux_sym_8036 with h | h | h
  · have h0 := aux_eq_lem_13340 (a 1 * b 2 - a 2 * b 1) (y 1 * b 2 - y 2 * b 1) (a 1 * y 2 - a 2 * y 1) (y 0) (a 0) (b 0) h
      (by linear_combination hy)
    have h1 := aux_eq_lem_13340 (a 1 * b 2 - a 2 * b 1) (y 1 * b 2 - y 2 * b 1) (a 1 * y 2 - a 2 * y 1) (y 1) (a 1) (b 1) h
      (by ring)
    have h2 := aux_eq_lem_13340 (a 1 * b 2 - a 2 * b 1) (y 1 * b 2 - y 2 * b 1) (a 1 * y 2 - a 2 * y 1) (y 2) (a 2) (b 2) h
      (by ring)
    refine ⟨(y 1 * b 2 - y 2 * b 1) / (a 1 * b 2 - a 2 * b 1), (a 1 * y 2 - a 2 * y 1) / (a 1 * b 2 - a 2 * b 1), ?_⟩
    ext i; fin_cases i <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      first | exact h0 | exact h1 | exact h2
  · have h0 := aux_eq_lem_13340 (a 2 * b 0 - a 0 * b 2) (y 2 * b 0 - y 0 * b 2) (a 2 * y 0 - a 0 * y 2) (y 0) (a 0) (b 0) h
      (by ring)
    have h1 := aux_eq_lem_13340 (a 2 * b 0 - a 0 * b 2) (y 2 * b 0 - y 0 * b 2) (a 2 * y 0 - a 0 * y 2) (y 1) (a 1) (b 1) h
      (by linear_combination hy)
    have h2 := aux_eq_lem_13340 (a 2 * b 0 - a 0 * b 2) (y 2 * b 0 - y 0 * b 2) (a 2 * y 0 - a 0 * y 2) (y 2) (a 2) (b 2) h
      (by ring)
    refine ⟨(y 2 * b 0 - y 0 * b 2) / (a 2 * b 0 - a 0 * b 2), (a 2 * y 0 - a 0 * y 2) / (a 2 * b 0 - a 0 * b 2), ?_⟩
    ext i; fin_cases i <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      first | exact h0 | exact h1 | exact h2
  · have h0 := aux_eq_lem_13340 (a 0 * b 1 - a 1 * b 0) (y 0 * b 1 - y 1 * b 0) (a 0 * y 1 - a 1 * y 0) (y 0) (a 0) (b 0) h
      (by ring)
    have h1 := aux_eq_lem_13340 (a 0 * b 1 - a 1 * b 0) (y 0 * b 1 - y 1 * b 0) (a 0 * y 1 - a 1 * y 0) (y 1) (a 1) (b 1) h
      (by ring)
    have h2 := aux_eq_lem_13340 (a 0 * b 1 - a 1 * b 0) (y 0 * b 1 - y 1 * b 0) (a 0 * y 1 - a 1 * y 0) (y 2) (a 2) (b 2) h
      (by linear_combination hy)
    refine ⟨(y 0 * b 1 - y 1 * b 0) / (a 0 * b 1 - a 1 * b 0), (a 0 * y 1 - a 1 * y 0) / (a 0 * b 1 - a 1 * b 0), ?_⟩
    ext i; fin_cases i <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      first | exact h0 | exact h1 | exact h2

theorem aux_eq_lem_8288 (t : Fin 3 → Fin 3 → Fin 3 → κ) (c : κ) (y z : Fin 3 → κ) :
    auxDef_1787 t (c • y) (c • y) z = c ^ 2 * auxDef_1787 t y y z := by
  unfold auxDef_1787; simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem aux_eq_lem_15212 (t : Fin 3 → Fin 3 → Fin 3 → κ) (c : κ) (y z : Fin 3 → κ) :
    auxDef_1787 t y y (c • z) = c * auxDef_1787 t y y z := by
  unfold auxDef_1787; simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem aux_eq_lem_13180 (t : Fin 3 → Fin 3 → Fin 3 → κ) (y u : Fin 3 → κ) :
    auxDef_1787 t y y u = u 0 * auxDef_1787 t y y ![1, 0, 0] + u 1 * auxDef_1787 t y y ![0, 1, 0]
      + u 2 * auxDef_1787 t y y ![0, 0, 1] := by
  simp [auxDef_1787]; ring

theorem aux_eq_lem_465 (t : Fin 3 → Fin 3 → Fin 3 → κ) (y : Fin 3 → κ) (x : κ) :
    auxDef_1787 t y y ![1, x, x ^ 2] = auxDef_1787 t y y ![1, 0, 0] + auxDef_1787 t y y ![0, 1, 0] * x
      + auxDef_1787 t y y ![0, 0, 1] * x ^ 2 := by
  simp [auxDef_1787]; ring

theorem aux_lem_7141 (t : Fin 3 → Fin 3 → Fin 3 → κ) (a b : Fin 3 → κ) (s r : κ) :
    auxDef_1787 t (s • a + r • b) (s • a + r • b) (s • a + r • b) =
      s ^ 3 * auxDef_1787 t a a a + s ^ 2 * r * (3 * auxDef_1787 t a a b)
        + s * r ^ 2 * (3 * auxDef_1787 t a b b) + r ^ 3 * auxDef_1787 t b b b := by
  unfold auxDef_1787; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

noncomputable def polyDef_39 (t : Fin 3 → Fin 3 → Fin 3 → κ) (a b : Fin 3 → κ) :
    Polynomial κ :=
  Polynomial.C (auxDef_1787 t a a a) * Polynomial.X ^ 3
    + Polynomial.C (3 * auxDef_1787 t a a b) * Polynomial.X ^ 2
    + Polynomial.C (3 * auxDef_1787 t a b b) * Polynomial.X + Polynomial.C (auxDef_1787 t b b b)

noncomputable def polyDef_77 (t : Fin 3 → Fin 3 → Fin 3 → κ) (y : Fin 3 → κ) :
    Polynomial κ :=
  Polynomial.C (auxDef_1787 t y y ![1, 0, 0]) + Polynomial.C (auxDef_1787 t y y ![0, 1, 0]) * Polynomial.X
    + Polynomial.C (auxDef_1787 t y y ![0, 0, 1]) * Polynomial.X ^ 2

theorem poly_eval_lem_2 (t : Fin 3 → Fin 3 → Fin 3 → κ) (a b : Fin 3 → κ) (x : κ) :
    Polynomial.eval x (polyDef_39 t a b) =
      auxDef_1787 t (x • a + (1 : κ) • b) (x • a + (1 : κ) • b) (x • a + (1 : κ) • b) := by
  rw [aux_lem_7141]
  simp only [polyDef_39, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow]
  ring

theorem poly_eval_eq_lem_3 (t : Fin 3 → Fin 3 → Fin 3 → κ) (y : Fin 3 → κ) (x : κ) :
    Polynomial.eval x (polyDef_77 t y) = auxDef_1787 t y y ![1, x, x ^ 2] := by
  rw [aux_eq_lem_465]
  simp only [polyDef_77, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow]

theorem aux_ne_zero_lem_836 (t : Fin 3 → Fin 3 → Fin 3 → κ) (y u : Fin 3 → κ)
    (hu : auxDef_1787 t y y u ≠ 0) : polyDef_77 t y ≠ 0 := by
  intro h0
  apply hu
  have e0 := poly_eval_eq_lem_3 t y 0
  have e1 := poly_eval_eq_lem_3 t y 1
  have e2 := poly_eval_eq_lem_3 t y (-1)
  rw [h0, Polynomial.eval_zero, aux_eq_lem_465] at e0 e1 e2
  rw [aux_eq_lem_13180]
  have h_step_51736 : auxDef_1787 t y y ![1, 0, 0] = 0 := by linear_combination -e0
  have h_step_48525 : auxDef_1787 t y y ![0, 1, 0] = 0 := by linear_combination (-1/2 : κ) * e1 + (1/2 : κ) * e2
  have h2' : auxDef_1787 t y y ![0, 0, 1] = 0 := by
    linear_combination (-1/2 : κ) * e1 + (-1/2 : κ) * e2 + e0
  rw [h_step_51736, h_step_48525, h2']; ring

theorem aux_eq_zero_lem_820 (t : Fin 3 → Fin 3 → Fin 3 → κ) (a b : Fin 3 → κ) (hab : crossProduct a b ≠ 0)
    (aux_sym_7039 : ∃ s r : κ, auxDef_1787 t (s • a + r • b) (s • a + r • b) (s • a + r • b) ≠ 0)
    (aux_sym_4595 : ∀ s r : κ, s • a + r • b ≠ 0 →
      auxDef_1787 t (s • a + r • b) (s • a + r • b) (s • a + r • b) = 0 →
      ∃ u, auxDef_1787 t (s • a + r • b) (s • a + r • b) u ≠ 0) :
    ∃ w : Fin 3 → κ, ∀ s r : κ,
      auxDef_1787 t (s • a + r • b) (s • a + r • b) (s • a + r • b) = 0 →
      auxDef_1787 t (s • a + r • b) (s • a + r • b) w = 0 → s • a + r • b = 0 := by
  classical
  have hf : polyDef_39 t a b ≠ 0 := by
    intro h0
    obtain ⟨s, r, hsr⟩ := aux_sym_7039
    apply hsr
    have e0 := poly_eval_lem_2 t a b 0
    have e1 := poly_eval_lem_2 t a b 1
    have e2 := poly_eval_lem_2 t a b (-1)
    have aux_sym_7858 := poly_eval_lem_2 t a b 2
    rw [h0, Polynomial.eval_zero, aux_lem_7141] at e0 e1 e2 aux_sym_7858
    have hc0 : auxDef_1787 t b b b = 0 := by linear_combination -e0
    have aux_sym_514 : 3 * auxDef_1787 t a a b = 0 := by
      linear_combination (-1/2 : κ) * e1 + (-1/2 : κ) * e2 + e0
    have hc3 : auxDef_1787 t a a a = 0 := by
      linear_combination (-1/6 : κ) * aux_sym_7858 + (1/2 : κ) * e1 + (1/6 : κ) * e2 + (-1/2 : κ) * e0
    have hc1 : 3 * auxDef_1787 t a b b = 0 := by
      linear_combination (-1/2 : κ) * e1 + (1/2 : κ) * e2 - hc3
    rw [aux_lem_7141]
    linear_combination s ^ 3 * hc3 + s ^ 2 * r * aux_sym_514 + s * r ^ 2 * hc1 + r ^ 3 * hc0
  let aux_sym_2778 : Fin 3 → κ := (1 : κ) • a + (0 : κ) • b
  let S : Finset κ := ((polyDef_39 t a b).roots.toFinset.biUnion
      fun σ => (polyDef_77 t (σ • a + (1 : κ) • b)).roots.toFinset) ∪
    (polyDef_77 t aux_sym_2778).roots.toFinset
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset S
  refine ⟨![1, x, x ^ 2], ?_⟩
  intro s r hF hT
  by_contra hy
  by_cases hr : r = 0
  · subst hr
    have hy1 : s • a + (0 : κ) • b = s • aux_sym_2778 := by ext i; simp [aux_sym_2778]
    rw [hy1] at hF hT hy
    have hs : s ≠ 0 := by rintro rfl; exact hy (zero_smul _ _)
    have h_step_20064 : aux_sym_2778 ≠ 0 := by rintro h; exact hy (by rw [h, smul_zero])
    rw [aux_eq_lem_8288, aux_eq_lem_15212] at hF
    rw [aux_eq_lem_8288] at hT
    have aux_sym_2568 : auxDef_1787 t aux_sym_2778 aux_sym_2778 aux_sym_2778 = 0 := by
      rcases mul_eq_zero.1 hF with h | h
      · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h) hs
      · rcases mul_eq_zero.1 h with h' | h'
        · exact absurd h' hs
        · exact h'
    have aux_sym_9572 : auxDef_1787 t aux_sym_2778 aux_sym_2778 ![1, x, x ^ 2] = 0 := by
      rcases mul_eq_zero.1 hT with h | h
      · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h) hs
      · exact h
    obtain ⟨u, hu⟩ := aux_sym_4595 1 0 h_step_20064 aux_sym_2568
    have hg := aux_ne_zero_lem_836 t aux_sym_2778 u hu
    apply hx
    refine Finset.mem_union_right _ ?_
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hg, Polynomial.IsRoot, poly_eval_eq_lem_3]
    exact aux_sym_9572
  · set σ := s / r
    have hy2 : s • a + r • b = r • (σ • a + (1 : κ) • b) := by
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, σ]; field_simp
    rw [hy2] at hF hT hy
    have h_step_29297 : σ • a + (1 : κ) • b ≠ 0 := by rintro h; exact hy (by rw [h, smul_zero])
    rw [aux_eq_lem_8288, aux_eq_lem_15212] at hF
    rw [aux_eq_lem_8288] at hT
    have aux_sym_2568 : auxDef_1787 t (σ • a + (1 : κ) • b) (σ • a + (1 : κ) • b) (σ • a + (1 : κ) • b) = 0 := by
      rcases mul_eq_zero.1 hF with h | h
      · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h) hr
      · rcases mul_eq_zero.1 h with h' | h'
        · exact absurd h' hr
        · exact h'
    have aux_sym_9572 : auxDef_1787 t (σ • a + (1 : κ) • b) (σ • a + (1 : κ) • b) ![1, x, x ^ 2] = 0 := by
      rcases mul_eq_zero.1 hT with h | h
      · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h) hr
      · exact h
    obtain ⟨u, hu⟩ := aux_sym_4595 σ 1 h_step_29297 aux_sym_2568
    have hg := aux_ne_zero_lem_836 t _ u hu
    apply hx
    refine Finset.mem_union_left _ ?_
    rw [Finset.mem_biUnion]
    refine ⟨σ, ?_, ?_⟩
    · rw [Multiset.mem_toFinset, Polynomial.mem_roots hf, Polynomial.IsRoot, poly_eval_lem_2]
      exact aux_sym_2568
    · rw [Multiset.mem_toFinset, Polynomial.mem_roots hg, Polynomial.IsRoot, poly_eval_eq_lem_3]
      exact aux_sym_9572

noncomputable def auxDef_10280 (R : Type) [CommRing R] (t : Fin 3 → Fin 3 → Fin 3 → R)
    (a b c : Fin 3 → R) : R :=
  t 0 0 0 * (a 0 * b 0 * c 0) + t 1 1 1 * (a 1 * b 1 * c 1) + t 2 2 2 * (a 2 * b 2 * c 2)
  + t 0 0 1 * (a 0 * b 0 * c 1 + a 0 * b 1 * c 0 + a 1 * b 0 * c 0)
  + t 0 0 2 * (a 0 * b 0 * c 2 + a 0 * b 2 * c 0 + a 2 * b 0 * c 0)
  + t 0 1 1 * (a 0 * b 1 * c 1 + a 1 * b 0 * c 1 + a 1 * b 1 * c 0)
  + t 0 2 2 * (a 0 * b 2 * c 2 + a 2 * b 0 * c 2 + a 2 * b 2 * c 0)
  + t 1 1 2 * (a 1 * b 1 * c 2 + a 1 * b 2 * c 1 + a 2 * b 1 * c 1)
  + t 1 2 2 * (a 1 * b 2 * c 2 + a 2 * b 1 * c 2 + a 2 * b 2 * c 1)
  + t 0 1 2 * (a 0 * b 1 * c 2 + a 0 * b 2 * c 1 + a 1 * b 0 * c 2 + a 1 * b 2 * c 0
      + a 2 * b 0 * c 1 + a 2 * b 1 * c 0)

theorem eq_of_ring_hom_lem_35 (R S : Type) [CommRing R] [CommRing S] (f : R →+* S)
    (t : Fin 3 → Fin 3 → Fin 3 → R) (a b c : Fin 3 → R) :
    f (auxDef_10280 R t a b c) = auxDef_10280 S (fun i j k => f (t i j k))
      (fun i => f (a i)) (fun i => f (b i)) (fun i => f (c i)) := by
  unfold auxDef_10280
  simp only [map_add, map_mul]

theorem sum_eq_lem_405 (t : Fin 3 → Fin 3 → Fin 3 → κ) (v x y : Fin 3 → κ) :
    ∑ j, auxDef_1787 t (fun i => if i = j then 1 else 0) x y * v j = auxDef_1787 t v x y := by
  simp only [auxDef_1787, Fin.sum_univ_three]
  simp
  ring

noncomputable def mvpolyMatrixDef_4 (t : Fin 3 → Fin 3 → Fin 3 → κ) (b : Fin 3 → κ) :
    Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) κ) :=
  Matrix.of ![fun j => auxDef_10280 _ (fun i k l => C (t i k l))
      (fun i => if i = j then 1 else 0) (fun i => X i) (fun i => X i),
    fun j => auxDef_10280 _ (fun i k l => C (t i k l))
      (fun i => if i = j then 1 else 0) (fun i => X i) (fun i => C (b i)),
    fun j => auxDef_10280 _ (fun i k l => C (t i k l))
      (fun i => if i = j then 1 else 0) (fun i => C (b i)) (fun i => C (b i))]

theorem matrix_eval_eq_lem_2 (t : Fin 3 → Fin 3 → Fin 3 → κ) (b a : Fin 3 → κ) :
    (eval a).mapMatrix (mvpolyMatrixDef_4 t b) = Matrix.of ![
      fun j => auxDef_1787 t (fun i => if i = j then 1 else 0) a a,
      fun j => auxDef_1787 t (fun i => if i = j then 1 else 0) a b,
      fun j => auxDef_1787 t (fun i => if i = j then 1 else 0) b b] := by
  ext r j
  fin_cases r <;>
  · simp only [mvpolyMatrixDef_4, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      eq_of_ring_hom_lem_35, eval_C, eval_X, apply_ite, map_one, map_zero, Fin.reduceFinMk,
      Matrix.cons_val, Fin.isValue]
    rfl

theorem ne_zero_of_eval_lem_2 (t : Fin 3 → Fin 3 → Fin 3 → κ)
    (hz : ∀ A : aux_sym_7951 κ 2, eval 0 A = 0 → ∀ n : Fin 3 → κ, n ≠ 0 →
      ∃ y : Fin 3 → κ, y ≠ 0 ∧ n ⬝ᵥ y = 0 ∧ eval y A = 0) :
    ∃ v a b : Fin 3 → κ, v ≠ 0 ∧ crossProduct a b ≠ 0 ∧
      ∀ s r : κ, auxDef_1787 t v (s • a + r • b) (s • a + r • b) = 0 := by
  let b : Fin 3 → κ := fun i => if i = 0 then 1 else 0
  have aux_sym_989 : b ≠ 0 := by
    intro h
    have := congrFun h 0
    simp [b] at this
  have h0 : eval 0 (mvpolyMatrixDef_4 t b).det = 0 := by
    rw [RingHom.map_det, matrix_eval_eq_lem_2]
    apply Matrix.det_eq_zero_of_row_eq_zero 0
    intro j
    simp [auxDef_1787]
  obtain ⟨a, ha0, hna, hA⟩ := hz _ h0 b aux_sym_989
  rw [RingHom.map_det, matrix_eval_eq_lem_2] at hA
  obtain ⟨v, aux_sym_10642, aux_sym_6589⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hA
  have h1 : auxDef_1787 t v a a = 0 := by
    have := congrFun aux_sym_6589 0
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val_zero, Pi.zero_apply] at this
    rwa [sum_eq_lem_405] at this
  have h2 : auxDef_1787 t v a b = 0 := by
    have := congrFun aux_sym_6589 1
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      Pi.zero_apply] at this
    rwa [sum_eq_lem_405] at this
  have h3 : auxDef_1787 t v b b = 0 := by
    have := congrFun aux_sym_6589 2
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val, Pi.zero_apply] at this
    rwa [sum_eq_lem_405] at this
  have h_step_499 : a 0 = 0 := by
    simpa [b, dotProduct, Fin.sum_univ_three] using hna
  refine ⟨v, a, b, aux_sym_10642, ?_, ?_⟩
  · intro h
    apply ha0
    have e1 := congrFun h 1
    have e2 := congrFun h 2
    simp [cross_apply, b] at e1 e2
    funext i
    fin_cases i
    · simpa using h_step_499
    · simpa using e2
    · simpa using e1
  · intro s r
    unfold auxDef_1787 at h1 h2 h3 ⊢
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination s ^ 2 * h1 + 2 * s * r * h2 + r ^ 2 * h3

theorem aux_eq_lem_15763 (t : Fin 3 → Fin 3 → Fin 3 → κ) (a b c : Fin 3 → κ) :
    auxDef_1787 t a b c = auxDef_1787 t b a c := by
  unfold auxDef_1787; ring

theorem aux_eq_lem_614 (t : Fin 3 → Fin 3 → Fin 3 → κ) (a b c : Fin 3 → κ) :
    auxDef_1787 t a b c = auxDef_1787 t a c b := by
  unfold auxDef_1787; ring

theorem aux_lem_12283 (t : Fin 3 → Fin 3 → Fin 3 → κ) (x y : Fin 3 → κ) (s r : κ) :
    auxDef_1787 t (s • x + r • y) (s • x + r • y) (s • x + r • y) =
      s ^ 3 * auxDef_1787 t x x x + 3 * s ^ 2 * r * auxDef_1787 t x x y
        + 3 * s * r ^ 2 * auxDef_1787 t y y x + r ^ 3 * auxDef_1787 t y y y := by
  unfold auxDef_1787; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem aux_eq_zero_lem_1925 (t : Fin 3 → Fin 3 → Fin 3 → κ)
    (aux_sym_7039 : ∀ a b : Fin 3 → κ, crossProduct a b ≠ 0 →
      ∃ s r : κ, auxDef_1787 t (s • a + r • b) (s • a + r • b) (s • a + r • b) ≠ 0)
    (p y : Fin 3 → κ) (hp : ∀ u, auxDef_1787 t p p u = 0) (hy : ∀ u, auxDef_1787 t y y u = 0) :
    crossProduct y p = 0 := by
  by_contra h
  obtain ⟨s, r, aux_sym_8036⟩ := aux_sym_7039 y p h
  apply aux_sym_8036
  rw [aux_lem_12283, hy, hy, hp, hp]
  ring

noncomputable def mvpolyDef_272 (t : Fin 3 → Fin 3 → Fin 3 → κ)
    (a b c : Fin 3 → MvPolynomial (Fin 3) κ) : MvPolynomial (Fin 3) κ :=
  C (t 0 0 0) * (a 0 * b 0 * c 0) + C (t 1 1 1) * (a 1 * b 1 * c 1) + C (t 2 2 2) * (a 2 * b 2 * c 2)
  + C (t 0 0 1) * (a 0 * b 0 * c 1 + a 0 * b 1 * c 0 + a 1 * b 0 * c 0)
  + C (t 0 0 2) * (a 0 * b 0 * c 2 + a 0 * b 2 * c 0 + a 2 * b 0 * c 0)
  + C (t 0 1 1) * (a 0 * b 1 * c 1 + a 1 * b 0 * c 1 + a 1 * b 1 * c 0)
  + C (t 0 2 2) * (a 0 * b 2 * c 2 + a 2 * b 0 * c 2 + a 2 * b 2 * c 0)
  + C (t 1 1 2) * (a 1 * b 1 * c 2 + a 1 * b 2 * c 1 + a 2 * b 1 * c 1)
  + C (t 1 2 2) * (a 1 * b 2 * c 2 + a 2 * b 1 * c 2 + a 2 * b 2 * c 1)
  + C (t 0 1 2) * (a 0 * b 1 * c 2 + a 0 * b 2 * c 1 + a 1 * b 0 * c 2 + a 1 * b 2 * c 0
      + a 2 * b 0 * c 1 + a 2 * b 1 * c 0)

theorem eval_of_mvpoly_lem_8 (t : Fin 3 → Fin 3 → Fin 3 → κ)
    (a b c : Fin 3 → MvPolynomial (Fin 3) κ) (y : Fin 3 → κ) :
    eval y (mvpolyDef_272 t a b c) =
      auxDef_1787 t (fun i => eval y (a i)) (fun i => eval y (b i)) (fun i => eval y (c i)) := by
  unfold mvpolyDef_272 auxDef_1787
  simp only [map_add, map_mul, eval_C]

theorem ne_zero_of_eval_lem_6 (t : Fin 3 → Fin 3 → Fin 3 → κ)
    (hz : ∀ A : aux_sym_7951 κ 2, eval 0 A = 0 → ∀ n : Fin 3 → κ, n ≠ 0 →
      ∃ y : Fin 3 → κ, y ≠ 0 ∧ n ⬝ᵥ y = 0 ∧ eval y A = 0)
    (c : Fin 3 → κ) (n : Fin 3 → κ) (hn : n ≠ 0) (aux_sym_1134 : Bool) :
    ∃ y : Fin 3 → κ, y ≠ 0 ∧ n ⬝ᵥ y = 0 ∧
      (if aux_sym_1134 then auxDef_1787 t y y y else auxDef_1787 t c y y) = 0 := by
  have hA := hz (mvpolyDef_272 t (if aux_sym_1134 then (fun i => X i) else (fun i => C (c i)))
    (fun i => X i) (fun i => X i)) ?_ n hn
  · obtain ⟨y, hy0, hny, hy⟩ := hA
    refine ⟨y, hy0, hny, ?_⟩
    rw [eval_of_mvpoly_lem_8] at hy
    cases aux_sym_1134 <;> simpa using hy
  · rw [eval_of_mvpoly_lem_8]
    unfold auxDef_1787
    cases aux_sym_1134 <;> simp

noncomputable def auxDef_3280 (e1 e2 p x : Fin 3 → κ) : Fin 3 → κ :=
  x 0 • e1 + x 1 • e2 + x 2 • p

theorem aux_lem_25273 (t : Fin 3 → Fin 3 → Fin 3 → κ) (e1 e2 p x y z : Fin 3 → κ) :
    auxDef_1787 t (auxDef_3280 e1 e2 p x) (auxDef_3280 e1 e2 p y)
      (auxDef_3280 e1 e2 p z) =
    auxDef_1787 (fun i j k => auxDef_1787 t (![e1, e2, p] i) (![e1, e2, p] j) (![e1, e2, p] k)) x y z := by
  unfold auxDef_1787 auxDef_3280
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem aux_lem_24705 (e1 e2 p x y : Fin 3 → κ) (s r : κ) :
    auxDef_3280 e1 e2 p (s • x + r • y) =
      s • auxDef_3280 e1 e2 p x + r • auxDef_3280 e1 e2 p y := by
  unfold auxDef_3280
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem aux_eq_lem_7610 (e1 e2 p : Fin 3 → κ) (hD : crossProduct e1 e2 ⬝ᵥ p ≠ 0)
    (y : Fin 3 → κ) : ∃ x, y = auxDef_3280 e1 e2 p x := by
  refine ⟨![y ⬝ᵥ crossProduct e2 p / (crossProduct e1 e2 ⬝ᵥ p),
    y ⬝ᵥ crossProduct p e1 / (crossProduct e1 e2 ⬝ᵥ p),
    y ⬝ᵥ crossProduct e1 e2 / (crossProduct e1 e2 ⬝ᵥ p)], ?_⟩
  have key : ∀ i, (y ⬝ᵥ crossProduct e2 p) * e1 i + (y ⬝ᵥ crossProduct p e1) * e2 i
      + (y ⬝ᵥ crossProduct e1 e2) * p i = y i * (crossProduct e1 e2 ⬝ᵥ p) := by
    intro i; fin_cases i <;>
    · simp only [cross_apply, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue]
      ring
  unfold auxDef_3280
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have hk := key i
  generalize crossProduct e1 e2 ⬝ᵥ p = D at hD hk ⊢
  field_simp
  first
  | linear_combination hk
  | linear_combination (-2) * hk
  | linear_combination 2 * hk
  | linear_combination (-1) * hk

theorem aux_eq_zero_lem_813 (e1 e2 p x : Fin 3 → κ) (hD : crossProduct e1 e2 ⬝ᵥ p ≠ 0)
    (hx : auxDef_3280 e1 e2 p x = 0) : x = 0 := by
  have h0 : auxDef_3280 e1 e2 p x ⬝ᵥ crossProduct e2 p = x 0 * (crossProduct e1 e2 ⬝ᵥ p) := by
    unfold auxDef_3280; simp only [cross_apply, dotProduct, Fin.sum_univ_three, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; ring
  have h1 : auxDef_3280 e1 e2 p x ⬝ᵥ crossProduct p e1 = x 1 * (crossProduct e1 e2 ⬝ᵥ p) := by
    unfold auxDef_3280; simp only [cross_apply, dotProduct, Fin.sum_univ_three, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; ring
  have h2 : auxDef_3280 e1 e2 p x ⬝ᵥ crossProduct e1 e2 = x 2 * (crossProduct e1 e2 ⬝ᵥ p) := by
    unfold auxDef_3280; simp only [cross_apply, dotProduct, Fin.sum_univ_three, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; ring
  rw [hx, zero_dotProduct] at h0 h1 h2
  ext i; fin_cases i
  · exact (mul_eq_zero.mp h0.symm).resolve_right hD
  · exact (mul_eq_zero.mp h1.symm).resolve_right hD
  · exact (mul_eq_zero.mp h2.symm).resolve_right hD

theorem aux_eq_zero_lem_1465 (e1 e2 p x y : Fin 3 → κ) (hD : crossProduct e1 e2 ⬝ᵥ p ≠ 0)
    (h : crossProduct (auxDef_3280 e1 e2 p x) (auxDef_3280 e1 e2 p y) = 0) :
    crossProduct x y = 0 := by
  have key : ∀ w : Fin 3 → κ, crossProduct (auxDef_3280 e1 e2 p x)
      (auxDef_3280 e1 e2 p y) ⬝ᵥ auxDef_3280 e1 e2 p w =
      (crossProduct x y ⬝ᵥ w) * (crossProduct e1 e2 ⬝ᵥ p) := by
    intro w
    unfold auxDef_3280; simp only [cross_apply, dotProduct, Fin.sum_univ_three, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; ring
  rw [h] at key
  have aux_sym_5555 : ∀ w : Fin 3 → κ, crossProduct x y ⬝ᵥ w = 0 := fun w =>
    (mul_eq_zero.mp (by rw [← key w, zero_dotProduct])).resolve_right hD
  ext i
  have := aux_sym_5555 (Pi.single i 1)
  simpa [dotProduct_single] using this

theorem aux_eq_zero_lem_2007 (t : Fin 3 → Fin 3 → Fin 3 → κ) (h_step_11007 : t 0 0 2 = 0) (h_step_28434 : t 0 2 2 = 0)
    (h_step_10748 : t 1 2 2 = 0) (h_step_48845 : t 2 2 2 = 0) (α β γ lam mu : κ)
    (aux_sym_10280 : α * t 0 0 0 + β * t 0 0 1 + 2 * lam * β * t 0 1 2 = 0)
    (E2 : α * t 0 0 1 + β * t 0 1 1 + γ * t 0 1 2 + mu * β * t 0 1 2 + lam * (α * t 0 1 2 + β * t 1 1 2) = 0)
    (aux_sym_2639 : α * t 0 1 1 + β * t 1 1 1 + γ * t 1 1 2 + 2 * mu * (α * t 0 1 2 + β * t 1 1 2) = 0)
    (s r : κ) :
    auxDef_1787 t ![α, β, γ] (s • ![1, 0, lam] + r • ![0, 1, mu]) (s • ![1, 0, lam] + r • ![0, 1, mu]) = 0 := by
  unfold auxDef_1787
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, h_step_11007, h_step_28434, h_step_10748, h_step_48845]
  linear_combination s ^ 2 * aux_sym_10280 + 2 * s * r * E2 + r ^ 2 * aux_sym_2639

theorem aux_ne_zero_lem_185 (t : Fin 3 → Fin 3 → Fin 3 → κ) (hd : t 0 0 0 ≠ 0)
    (hBC : t 0 1 2 ≠ 0 ∨ t 1 1 2 ≠ 0) :
    ∃ α β γ lam mu : κ, (α ≠ 0 ∨ β ≠ 0) ∧
      α * t 0 0 0 + β * t 0 0 1 + 2 * lam * β * t 0 1 2 = 0 ∧
      α * t 0 0 1 + β * t 0 1 1 + γ * t 0 1 2 + mu * β * t 0 1 2 + lam * (α * t 0 1 2 + β * t 1 1 2) = 0 ∧
      α * t 0 1 1 + β * t 1 1 1 + γ * t 1 1 2 + 2 * mu * (α * t 0 1 2 + β * t 1 1 2) = 0 := by
  by_cases hB : t 0 1 2 = 0
  · have hC : t 1 1 2 ≠ 0 := hBC.resolve_left (fun h => h hB)
    refine ⟨-t 0 0 1, t 0 0 0, -((-t 0 0 1) * t 0 1 1 + t 0 0 0 * t 1 1 1) / t 1 1 2,
      -((-t 0 0 1) * t 0 0 1 + t 0 0 0 * t 0 1 1) / (t 0 0 0 * t 1 1 2), 0, Or.inr hd, ?_, ?_, ?_⟩
    · rw [hB]; ring
    · rw [hB]; field_simp; ring
    · rw [hB]; field_simp; ring
  · set B := t 0 1 2 with h_step_18648
    set C := t 1 1 2 with h_step_29206
    set α : κ := (1 - C) / (2 * B) with hα
    have h_step_54163 : 2 * α * B + C = 1 := by rw [hα]; field_simp; ring
    set lam : κ := -(α * t 0 0 0 + t 0 0 1) / (2 * B) with aux_sym_6910
    set r2 : κ := -(α * t 0 0 1 + t 0 1 1 + lam * (α * B + C)) with aux_sym_4352
    set aux_sym_1252 : κ := -(α * t 0 1 1 + t 1 1 1) with h_step_19514
    set mu : κ := aux_sym_1252 - C * r2 / B with h_step_53620
    refine ⟨α, 1, r2 / B - mu, lam, mu, Or.inr one_ne_zero, ?_, ?_, ?_⟩
    · rw [aux_sym_6910]; field_simp; ring
    · have : (r2 / B - mu) * B + mu * B = r2 := by field_simp; ring
      linear_combination this + aux_sym_4352
    · have : (r2 / B - mu) * C + mu * (2 * α * B + 2 * C) = aux_sym_1252 := by
        rw [show 2 * α * B + 2 * C = 1 + C by linear_combination h_step_54163, h_step_53620]; field_simp; ring
      linear_combination this + h_step_19514

theorem aux_eq_lem_8304 (t : Fin 3 → Fin 3 → Fin 3 → κ) (h_step_11007 : t 0 0 2 = 0) (h_step_28434 : t 0 2 2 = 0)
    (h_step_10748 : t 1 2 2 = 0) (h_step_48845 : t 2 2 2 = 0) (hB : t 0 1 2 = 0) (hC : t 1 1 2 = 0)
    (x : Fin 3 → κ) (s r : κ) :
    auxDef_1787 t (s • ![x 0, x 1, 0] + r • ![0, 0, 1]) (s • ![x 0, x 1, 0] + r • ![0, 0, 1])
      (s • ![x 0, x 1, 0] + r • ![0, 0, 1]) = s ^ 3 * auxDef_1787 t x x x := by
  unfold auxDef_1787
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, h_step_11007, h_step_28434, h_step_10748, h_step_48845, hB, hC]
  ring
theorem ne_zero_of_eval_lem_4 (t : Fin 3 → Fin 3 → Fin 3 → κ)
    (hz : ∀ A : aux_sym_7951 κ 2, eval 0 A = 0 → ∀ n : Fin 3 → κ, n ≠ 0 →
      ∃ y : Fin 3 → κ, y ≠ 0 ∧ n ⬝ᵥ y = 0 ∧ eval y A = 0)
    (aux_sym_7039 : ∀ a b : Fin 3 → κ, crossProduct a b ≠ 0 →
      ∃ s r : κ, auxDef_1787 t (s • a + r • b) (s • a + r • b) (s • a + r • b) ≠ 0)
    (p : Fin 3 → κ) (hp0 : p ≠ 0) (hp : ∀ u, auxDef_1787 t p p u = 0) :
    ∃ v a b : Fin 3 → κ, v ≠ 0 ∧ crossProduct a b ≠ 0 ∧
      (∀ s r : κ, auxDef_1787 t v (s • a + r • b) (s • a + r • b) = 0) ∧
      ∀ s r : κ, s • a + r • b ≠ 0 → crossProduct (s • a + r • b) p ≠ 0 := by
  obtain ⟨j, hj⟩ : ∃ j, p j ≠ 0 := by
    by_contra h
    push Not at h
    exact hp0 (funext h)
  have aux_sym_1930 : (Pi.single j 1 : Fin 3 → κ) ≠ 0 := by
    intro h; have := congrFun h j; simp at this
  have hnp : (Pi.single j 1 : Fin 3 → κ) ⬝ᵥ p ≠ 0 := by
    rw [single_dotProduct]; simpa using hj
  obtain ⟨e1, h_step_28178, hne1, hQ⟩ := ne_zero_of_eval_lem_6 t hz p (Pi.single j 1) aux_sym_1930 false
  simp only [Bool.false_eq_true, ite_false] at hQ
  have h_step_9400 : crossProduct e1 p ≠ 0 := by
    intro h
    have key : ((Pi.single j 1 : Fin 3 → κ) ⬝ᵥ p) • e1 = ((Pi.single j 1 : Fin 3 → κ) ⬝ᵥ e1) • p
        + crossProduct (Pi.single j 1) (crossProduct e1 p) := by
      ext i; fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring
    rw [h, hne1, zero_smul, zero_add, map_zero] at key
    exact h_step_28178 ((smul_eq_zero.mp key).resolve_left hnp)
  obtain ⟨k, hk⟩ : ∃ k, crossProduct e1 p k ≠ 0 := by
    by_contra h
    push Not at h
    exact h_step_9400 (funext h)
  set e2 : Fin 3 → κ := Pi.single k 1 with aux_sym_5187
  have hD : crossProduct e1 e2 ⬝ᵥ p ≠ 0 := by
    have aux_sym_5862 : ∀ u, crossProduct e1 u ⬝ᵥ p = -(crossProduct e1 p ⬝ᵥ u) := by
      intro u; simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring
    rw [aux_sym_5862, aux_sym_5187, dotProduct_single, mul_one, neg_ne_zero]
    exact hk
  set t' : Fin 3 → Fin 3 → Fin 3 → κ :=
    fun i j k => auxDef_1787 t (![e1, e2, p] i) (![e1, e2, p] j) (![e1, e2, p] k) with ht'
  have h_step_49534 : ∀ x y z, auxDef_1787 t (auxDef_3280 e1 e2 p x) (auxDef_3280 e1 e2 p y)
      (auxDef_3280 e1 e2 p z) = auxDef_1787 t' x y z :=
    fun x y z => aux_lem_25273 t e1 e2 p x y z
  have h_step_11007 : t' 0 0 2 = 0 := by
    simp only [ht', Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [aux_eq_lem_614, aux_eq_lem_15763, aux_eq_lem_614]; exact hQ
  have h_step_28434 : t' 0 2 2 = 0 := by
    simp only [ht', Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [aux_eq_lem_15763, aux_eq_lem_614]; exact hp e1
  have h_step_10748 : t' 1 2 2 = 0 := by
    simp only [ht', Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [aux_eq_lem_15763, aux_eq_lem_614]; exact hp e2
  have h_step_48845 : t' 2 2 2 = 0 := by
    simp only [ht', Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    exact hp p
  clear_value t'
  have h_step_16521 : ∀ x y : Fin 3 → κ, crossProduct x y ≠ 0 →
      ∃ s r : κ, auxDef_1787 t' (s • x + r • y) (s • x + r • y) (s • x + r • y) ≠ 0 := by
    intro x y hxy
    obtain ⟨s, r, hsr⟩ := aux_sym_7039 (auxDef_3280 e1 e2 p x) (auxDef_3280 e1 e2 p y)
      (fun h => hxy (aux_eq_zero_lem_1465 e1 e2 p x y hD h))
    refine ⟨s, r, ?_⟩
    rw [← h_step_49534, aux_lem_24705]
    exact hsr
  have hd : t' 0 0 0 ≠ 0 := by
    intro h0
    have hc : crossProduct (![1, 0, 0] : Fin 3 → κ) ![0, 0, 1] ≠ 0 := by
      intro h; have := congrFun h 1; simp [cross_apply] at this
    obtain ⟨s, r, hsr⟩ := h_step_16521 _ _ hc
    apply hsr
    unfold auxDef_1787
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, h_step_11007, h_step_28434, h_step_10748, h_step_48845, h0]
    ring
  have hBC : t' 0 1 2 ≠ 0 ∨ t' 1 1 2 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨hB, hC⟩ := hcon
    obtain ⟨u, hu0, h_step_13830, h_step_33499⟩ := ne_zero_of_eval_lem_6 t hz p (Pi.single j 1) aux_sym_1930 true
    simp only [ite_true] at h_step_33499
    obtain ⟨x, rfl⟩ := aux_eq_lem_7610 e1 e2 p hD u
    rw [h_step_49534] at h_step_33499
    have h_step_40697 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hx
      push Not at hx
      apply hu0
      have hu : auxDef_3280 e1 e2 p x = x 2 • p := by
        unfold auxDef_3280; rw [hx.1, hx.2]; simp
      rw [hu] at h_step_13830 ⊢
      rw [dotProduct_smul, smul_eq_mul] at h_step_13830
      rw [(mul_eq_zero.mp h_step_13830).resolve_right hnp, zero_smul]
    have hc : crossProduct (![x 0, x 1, 0] : Fin 3 → κ) ![0, 0, 1] ≠ 0 := by
      intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp [cross_apply] at h0 h1
      rcases h_step_40697 with h' | h'
      · exact h' h1
      · exact h' h0
    obtain ⟨s, r, hsr⟩ := h_step_16521 _ _ hc
    apply hsr
    rw [aux_eq_lem_8304 t' h_step_11007 h_step_28434 h_step_10748 h_step_48845 hB hC x s r, h_step_33499, mul_zero]
  obtain ⟨α, β, γ, lam, mu, hαβ, aux_sym_10280, E2, aux_sym_2639⟩ := aux_ne_zero_lem_185 t' hd hBC
  have hp3 : p = auxDef_3280 e1 e2 p ![0, 0, 1] := by
    unfold auxDef_3280; simp
  refine ⟨auxDef_3280 e1 e2 p ![α, β, γ], auxDef_3280 e1 e2 p ![1, 0, lam],
    auxDef_3280 e1 e2 p ![0, 1, mu], ?_, ?_, ?_, ?_⟩
  · intro h
    have := aux_eq_zero_lem_813 e1 e2 p _ hD h
    rcases hαβ with h' | h'
    · exact h' (by simpa using congrFun this 0)
    · exact h' (by simpa using congrFun this 1)
  · intro h
    have := congrFun (aux_eq_zero_lem_1465 e1 e2 p _ _ hD h) 2
    simp [cross_apply] at this
  · intro s r
    rw [← aux_lem_24705, h_step_49534]
    exact aux_eq_zero_lem_2007 t' h_step_11007 h_step_28434 h_step_10748 h_step_48845 α β γ lam mu aux_sym_10280 E2 aux_sym_2639 s r
  · intro s r aux_sym_8036 h
    apply aux_sym_8036
    rw [← aux_lem_24705] at h ⊢
    have h' : crossProduct (auxDef_3280 e1 e2 p (s • ![1, 0, lam] + r • ![0, 1, mu]))
        (auxDef_3280 e1 e2 p ![0, 0, 1]) = 0 := by rw [← hp3]; exact h
    have hc := aux_eq_zero_lem_1465 e1 e2 p _ _ hD h'
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    simp [cross_apply] at h0 h1
    simp [h0, h1, auxDef_3280]

theorem eval_eq_lem_96 (n y : Fin 3 → κ) : eval y (aux_sym_378 n) = n ⬝ᵥ y := by
  simp [aux_sym_378, dotProduct, map_sum]

theorem aux_eq_lem_8671 (t : Fin 3 → Fin 3 → Fin 3 → κ) (a b c : Fin 3 → κ) :
    auxDef_1787 t a b c = auxDef_1787 t c a b := by
  unfold auxDef_1787; ring

theorem aux_lem_915 (n : Fin 3 → κ) : (aux_sym_378 n).IsHomogeneous 1 := by
  unfold aux_sym_378
  apply IsHomogeneous.sum
  intro i _
  simpa using (isHomogeneous_X κ i).C_mul (n i)

theorem eval_ne_zero_of_prime_lem (hL : auxDef_3078 κ) (q : aux_sym_7951 κ 2) (hq : Prime q) (hh : q.IsHomogeneous 3)
    (a b : Fin 3 → κ) (hab : crossProduct a b ≠ 0) : ∃ s r : κ, eval (s • a + r • b) q ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have aux_sym_2075 : aux_sym_378 (crossProduct a b) ∣ q := ((hL.2 _ hab).2 q).2 a b rfl hcon
  have aux_sym_2101 : Prime (aux_sym_378 (crossProduct a b)) := (hL.2 _ hab).1
  have h_step_55061 := aux_sym_2101.associated_of_dvd hq aux_sym_2075
  obtain ⟨r, hr⟩ := h_step_55061.symm.dvd
  have h_step_17229 : aux_sym_378 (crossProduct a b) ≠ 0 := aux_sym_2101.ne_zero
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp at hr
    exact h_step_17229 hr
  have h1 : (aux_sym_378 (crossProduct a b)).totalDegree = 1 := (aux_lem_915 _).totalDegree h_step_17229
  have h3 : q.totalDegree = 3 := hh.totalDegree hq.ne_zero
  have := congrArg MvPolynomial.totalDegree hr
  rw [totalDegree_mul_of_isDomain hq.ne_zero hr0, h1, h3] at this
  omega

theorem aux_lem_27874 : auxDef_2721 κ := by
  intro hL q hq hhom
  obtain ⟨t, hF, hP⟩ := eval_eq_lem_7 q hhom
  have hz : ∀ A : aux_sym_7951 κ 2, eval 0 A = 0 → ∀ n : Fin 3 → κ, n ≠ 0 →
      ∃ y : Fin 3 → κ, y ≠ 0 ∧ n ⬝ᵥ y = 0 ∧ eval y A = 0 := by
    intro A hA n hn
    obtain ⟨y, hy0, hy1, hy2⟩ := ((hL.2 n hn).2 A).1 hA
    exact ⟨y, hy0, by rwa [eval_eq_lem_96] at hy1, hy2⟩
  have aux_sym_7039 : ∀ a b : Fin 3 → κ, crossProduct a b ≠ 0 →
      ∃ s r : κ, auxDef_1787 t (s • a + r • b) (s • a + r • b) (s • a + r • b) ≠ 0 := by
    intro a b hab
    obtain ⟨s, r, h⟩ := eval_ne_zero_of_prime_lem hL q hq hhom a b hab
    refine ⟨s, r, fun h0 => h ?_⟩
    rw [hF, h0, zero_div]
  have key : ∃ v a b : Fin 3 → κ, v ≠ 0 ∧ crossProduct a b ≠ 0 ∧
      (∀ s r : κ, auxDef_1787 t v (s • a + r • b) (s • a + r • b) = 0) ∧
      ∀ s r : κ, s • a + r • b ≠ 0 →
        auxDef_1787 t (s • a + r • b) (s • a + r • b) (s • a + r • b) = 0 →
        ∃ u, auxDef_1787 t (s • a + r • b) (s • a + r • b) u ≠ 0 := by
    by_cases hs : ∃ p : Fin 3 → κ, p ≠ 0 ∧ ∀ u, auxDef_1787 t p p u = 0
    · obtain ⟨p, hp0, hp⟩ := hs
      obtain ⟨v, a, b, aux_sym_6589, hab, hva, h_step_43945⟩ := ne_zero_of_eval_lem_4 t hz aux_sym_7039 p hp0 hp
      refine ⟨v, a, b, aux_sym_6589, hab, hva, fun s r aux_sym_8036 _ => ?_⟩
      by_contra h
      push Not at h
      exact h_step_43945 s r aux_sym_8036 (aux_eq_zero_lem_1925 t aux_sym_7039 p _ hp h)
    · push Not at hs
      obtain ⟨v, a, b, aux_sym_6589, hab, hva⟩ := ne_zero_of_eval_lem_2 t hz
      exact ⟨v, a, b, aux_sym_6589, hab, hva, fun s r aux_sym_8036 _ => hs _ aux_sym_8036⟩
  obtain ⟨v, a, b, aux_sym_6589, hab, hva, aux_sym_4595⟩ := key
  obtain ⟨w, hw⟩ := aux_eq_zero_lem_820 t a b hab (aux_sym_7039 a b hab) aux_sym_4595
  refine ⟨v, w, crossProduct a b, aux_sym_6589, hab, ?_, ?_⟩
  · refine ((hL.2 _ hab).2 (aux_sym_5331 v q)).2 a b rfl (fun α β => ?_)
    rw [hP, aux_eq_lem_8671, hva, zero_div]
  · intro y hy1 hy2 h_step_40754
    rw [eval_eq_lem_96] at hy1
    obtain ⟨s, r, rfl⟩ := aux_eq_lem_5722 a b y hab hy1
    apply hw s r
    · rw [hF] at h_step_40754
      linear_combination 6 * h_step_40754
    · rw [hP] at hy2
      linear_combination 2 * hy2
open Matrix in
theorem det_eq_of_matrix_lem_34 {R : Type} [CommRing R] (J : Matrix (Fin 3) (Fin 3) R) (x y : Fin 3 → R) :
    J *ᵥ (crossProduct (x ᵥ* J) (y ᵥ* J)) = J.det • crossProduct x y := by
  ext i
  fin_cases i <;>
    simp [cross_apply, Matrix.det_fin_three, Matrix.mulVec, Matrix.vecMul, dotProduct, Fin.sum_univ_three] <;> ring

theorem aux_lem_13784 {x y : Fin 3 → aux_sym_7951 κ 2} {e e' : ℕ} (hx : ∀ i, (x i).IsHomogeneous e)
    (hy : ∀ i, (y i).IsHomogeneous e') (i : Fin 3) : (crossProduct x y i).IsHomogeneous (e + e') := by
  fin_cases i <;> simp [cross_apply] <;> exact ((hx _).mul (hy _)).sub ((hx _).mul (hy _))

theorem of_mvpoly_ideal_lem_15 {A B u : aux_sym_7951 κ 2} {e : ℕ} (hA : AuxNs781 A) (hB : AuxNs781 B) (hu : u.IsHomogeneous e)
    (he : e < B.totalDegree) (h : u ∈ Ideal.span {A, B}) : A ∣ u := by
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 h
  have h1 : homogeneousComponent e u = u := by
    rw [homogeneousComponent_of_mem (m := e) hu]
    simp
  rw [← h1, ← hab, map_add]
  refine dvd_add (hA.aux_lem_31556 (dvd_mul_left _ _) e) ?_
  have h2 : homogeneousComponent e (b * B) = 0 := by
    by_contra h0
    obtain ⟨t, ht⟩ := hB.aux_lem_31556 (dvd_mul_left B b) e
    have aux_sym_9449 : t ≠ 0 := by
      rintro rfl
      rw [mul_zero] at ht
      exact h0 ht
    have h3 := totalDegree_mul_of_isDomain hB.1 aux_sym_9449
    rw [← ht, (homogeneousComponent_isHomogeneous e _).totalDegree h0] at h3
    omega
  rw [h2]
  exact dvd_zero _

theorem aux_ne_zero_lem_926 (f : AuxNs.aux_sym_328 κ 2) (q : aux_sym_7951 κ 2) (hq : q.IsHomogeneous 3) (aux_sym_2439 : q ≠ 0)
    (h : q ^ (f.d - 1) ∣ f.aux_sym_211) : ∃ c : κ, c ≠ 0 ∧ f.aux_sym_211 = C c * q ^ (f.d - 1) := by
  obtain ⟨g, hg⟩ := h
  have hj := f.aux_sym_3190
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hg
    exact hj hg
  have h1 := totalDegree_mul_of_isDomain (pow_ne_zero (f.d - 1) aux_sym_2439) hg0
  rw [← hg, f.aux_lem_28674.totalDegree hj, (hq.pow (f.d - 1)).totalDegree (pow_ne_zero _ aux_sym_2439)] at h1
  have h2 : g.totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C] at h2
  refine ⟨g.coeff 0, fun h0 => hg0 (by rw [h2, h0, C_0]), by rw [hg, mul_comm, ← h2]⟩


theorem aux_lem_29282 : auxDef_12072 κ := by
  intro h_step_8198 h_step_1443 h_step_44882 h_step_51733 aux_sym_775 f q hd hq hq3 hfix
  obtain ⟨v, w, n, aux_sym_6589, hn, aux_sym_2075, h_step_9781⟩ := aux_sym_775 q hq hq3
  obtain ⟨hl, h_step_25519⟩ := h_step_1443.2 n hn
  have aux_sym_2439 : q ≠ 0 := hq.ne_zero
  have hE : ¬ aux_sym_378 n ∣ aux_sym_5331 w q := by
    intro h
    have h0 : eval 0 q = 0 := by
      rw [eval_zero, constantCoeff_eq]
      exact hq3.coeff_eq_zero (by simp)
    obtain ⟨y, hy0, hy1, hy2⟩ := (h_step_25519 q).1 h0
    obtain ⟨r, hr⟩ := h
    exact hy0 (h_step_9781 y hy1 (by rw [hr, eval_mul, hy1, zero_mul]) hy2)
  obtain ⟨c, hc⟩ := hfix
  obtain ⟨c', h_step_51377, hc'⟩ := aux_ne_zero_lem_926 f q hq3 aux_sym_2439 ((h_step_51733 2 f hd).1 q hq ⟨c, hc⟩)
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [C_0, zero_mul] at hc
    exact aux_sym_2439 (f.aux_injective_lem_156 (by rw [hc, map_zero]))
  have aux_sym_8385 : ∀ m : Fin 3 → κ, (aux_sym_378 m : aux_sym_7951 κ 2).IsHomogeneous 1 := fun m =>
    IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _
  have aux_sym_10215 : ∀ u : Fin 3 → κ, (aux_sym_5331 u q).IsHomogeneous 2 := fun u =>
    IsHomogeneous.sum _ _ _ fun i _ => (hq3.pderiv (i := i)).C_mul _
  have hw0 : aux_sym_5331 w q ≠ 0 := fun h => hE (h ▸ dvd_zero _)
  have h_step_20161 : ∀ x : κ, f.pull (C x) = C x := fun x => (f.pull).commutes x
  have aux_sym_398 : ∀ (y : Fin 3 → κ) (A : aux_sym_7951 κ 2), eval y (f.pull A) = eval (f.aux_sym_387 y) A := fun y A => by
    simpa using f.aeval_eq_lem_87 y A
  obtain ⟨J, aux_sym_5952⟩ : ∃ J : Matrix (Fin 3) (Fin 3) (aux_sym_7951 κ 2), J = Matrix.of fun i j => pderiv j (f.F i) := ⟨_, rfl⟩
  have h_step_4656 : f.aux_sym_211 = J.det := by rw [aux_sym_5952]; rfl
  have h_step_1419 : ∀ i j, J i j = pderiv j (f.F i) := fun i j => by rw [aux_sym_5952]; rfl
  obtain ⟨G, hG⟩ : ∃ G : Fin 3 → aux_sym_7951 κ 2, G = fun i => f.pull (pderiv i q) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Fin 3 → aux_sym_7951 κ 2, Q = fun i => pderiv i q := ⟨_, rfl⟩
  obtain ⟨aux_sym_10237, h_step_34844⟩ : ∃ aux_sym_10237 : Fin 3 → aux_sym_7951 κ 2, aux_sym_10237 = fun i => C (crossProduct v w i) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : Fin 3 → aux_sym_7951 κ 2, a = crossProduct (Matrix.vecMul aux_sym_10237 J) Q := ⟨_, rfl⟩
  have h_step_48072 : Matrix.vecMul G J = (C (c * f.d) * q ^ (f.d - 1)) • Q := by
    ext j
    have h1 := f.mvpoly_sum_eq_lem_11 q j
    rw [hc] at h1
    simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, hG, hQ, h_step_1419]
    rw [← h1, pderiv_C_mul, Derivation.leibniz_pow, map_mul, map_natCast, nsmul_eq_mul, smul_eq_mul]
    ring_nf
  have h_step_2030 : (C (c * f.d) * q ^ (f.d - 1)) • Matrix.mulVec J a = J.det • crossProduct aux_sym_10237 G := by
    have h1 := det_eq_of_matrix_lem_34 J aux_sym_10237 G
    rw [h_step_48072, map_smul, Matrix.mulVec_smul] at h1
    rw [ha]
    exact h1
  have hpp : ∀ u : Fin 3 → κ, f.pull (aux_sym_5331 u q) = ∑ i, C (u i) * G i := fun u => by
    simp [aux_sym_5331, map_sum, map_mul, h_step_20161, hG]
  have hcomp : ∀ k, crossProduct aux_sym_10237 G k = C (w k) * f.pull (aux_sym_5331 v q) - C (v k) * f.pull (aux_sym_5331 w q) := by
    intro k
    rw [hpp, hpp]
    fin_cases k <;> simp [cross_apply, h_step_34844, Fin.sum_univ_three] <;> ring
  have h_step_37854 : f.pull (aux_sym_378 n) ≠ 0 := (map_ne_zero_iff _ f.aux_injective_lem_156).2 hl.ne_zero
  have hA := AuxNs781.mvpoly_eq_lem_164 (f.aux_lem_10327 (aux_sym_8385 n)) h_step_37854
  have hB := AuxNs781.mvpoly_eq_lem_164 (f.aux_lem_10327 (aux_sym_10215 w)) ((map_ne_zero_iff _ f.aux_injective_lem_156).2 hw0)
  have hQf := AuxNs781.mvpoly_eq_lem_164 hq3 aux_sym_2439
  have h_step_16864 : evalDef_14 (f.pull (aux_sym_378 n)) (f.pull (aux_sym_5331 w q)) q := by
    intro y h1 h2 h3
    apply f.aux_sym_8135 y
    have h4 : f.aux_sym_387 y = 0 := h_step_9781 _ (by rw [← aux_sym_398]; exact h1) (by rw [← aux_sym_398]; exact h2)
      (by rw [← aux_sym_398, hc, eval_mul, eval_pow, h3, zero_pow (by have := f.d_pos; omega), mul_zero])
    intro i
    have h5 := congrFun h4 i
    simpa [aux_sym_328.aux_sym_387] using h5
  have h_step_50030 : ∀ X, f.pull (aux_sym_378 n) ∣ X → X ∈ Ideal.span {f.pull (aux_sym_378 n), f.pull (aux_sym_5331 w q)} :=
    fun X ⟨r, hr⟩ => Ideal.mem_span_pair.2 ⟨r, 0, by rw [hr]; ring⟩
  have h_step_22719 : f.pull (aux_sym_378 n) ∣ f.pull (aux_sym_5331 v q) := map_dvd f.pull aux_sym_2075
  have hXI : ∀ k, crossProduct aux_sym_10237 G k ∈ Ideal.span {f.pull (aux_sym_378 n), f.pull (aux_sym_5331 w q)} := fun k => by
    rw [hcomp k]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (h_step_50030 _ h_step_22719))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  have aux_sym_6395 : J.det ≠ 0 := h_step_4656 ▸ f.aux_sym_3190
  have hsa : ∀ i, (C (c * f.d) * q ^ (f.d - 1)) * a i ∈ Ideal.span {f.pull (aux_sym_378 n), f.pull (aux_sym_5331 w q)} := by
    intro i
    have h1 := congrArg (fun x => Matrix.mulVec (Matrix.adjugate J) x) h_step_2030
    simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec] at h1
    have h2 := congrFun h1 i
    simp only [Pi.smul_apply, smul_eq_mul] at h2
    have h3 : (C (c * f.d) * q ^ (f.d - 1)) * a i = Matrix.mulVec (Matrix.adjugate J) (crossProduct aux_sym_10237 G) i :=
      mul_left_cancel₀ aux_sym_6395 (by rw [← h2]; ring)
    rw [h3]
    simp only [Matrix.mulVec, dotProduct]
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (hXI k)
  have h_step_24254 : ∀ j, (Matrix.vecMul aux_sym_10237 J j).IsHomogeneous (f.d - 1) := fun j => by
    simp only [Matrix.vecMul, dotProduct, h_step_34844, h_step_1419]
    exact IsHomogeneous.sum _ _ _ fun i _ => ((f.hom i).pderiv).C_mul _
  have h_step_14648 : ∀ j, (Q j).IsHomogeneous 2 := fun j => by
    rw [hQ]
    exact hq3.pderiv
  have h_step_37184 : ∀ i, (C (c * f.d) * a i).IsHomogeneous ((f.d - 1) + 2) := fun i => by
    rw [ha]
    exact (aux_lem_13784 h_step_24254 h_step_14648 i).C_mul _
  have hAa : ∀ i, f.pull (aux_sym_378 n) ∣ C (c * f.d) * a i := fun i =>
    of_mvpoly_ideal_lem_15 hA.1 hB.1 (h_step_37184 i) (by rw [hB.2]; omega)
      (h_step_44882 _ _ q _ (f.d - 1) hA.1 hB.1 hQf.1 (by rw [hA.2]; have := f.d_pos; omega)
        (by rw [hB.2]; have := f.d_pos; omega) (by rw [hQf.2]; omega) h_step_16864
        (by rw [show q ^ (f.d - 1) * (C (c * f.d) * a i) = (C (c * f.d) * q ^ (f.d - 1)) * a i by ring]
            exact hsa i))
  have h_step_1139 : ¬ IsUnit (f.pull (aux_sym_378 n)) := fun hu => by
    obtain ⟨r, -, hr⟩ := isUnit_iff_eq_C_of_isReduced.1 hu
    have h := hA.2
    rw [hr, totalDegree_C] at h
    omega
  obtain ⟨p, hpi, h_step_47421⟩ := WfDvdMonoid.exists_irreducible_factor h_step_1139 h_step_37854
  have hp : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.1 hpi
  have h_step_6214 : ∀ k, C (c * f.d) * Matrix.mulVec J a k = C c' * crossProduct aux_sym_10237 G k := by
    intro k
    have h1 := congrFun h_step_2030 k
    simp only [Pi.smul_apply, smul_eq_mul, ← h_step_4656, hc'] at h1
    apply mul_left_cancel₀ (pow_ne_zero (f.d - 1) aux_sym_2439)
    linear_combination h1
  have h_step_39103 : ∀ k, p ∣ C (c * f.d) * Matrix.mulVec J a k := fun k => by
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.dvd_sum fun i _ => by
      rw [mul_left_comm]
      exact dvd_mul_of_dvd_right (h_step_47421.trans (hAa i)) _
  obtain ⟨k, hk⟩ := Function.ne_iff.1 aux_sym_6589
  have h_step_21788 : p ∣ f.pull (aux_sym_5331 w q) := by
    have h1 := h_step_39103 k
    rw [h_step_6214 k, hcomp k] at h1
    have h2 := (IsUnit.dvd_mul_left ((isUnit_iff_ne_zero.2 h_step_51377).map C)).1 h1
    have h3 : p ∣ C (v k) * f.pull (aux_sym_5331 w q) := by
      have h4 := dvd_sub (dvd_mul_of_dvd_right (h_step_47421.trans h_step_22719) (C (w k))) h2
      rwa [sub_sub_cancel] at h4
    exact (IsUnit.dvd_mul_left ((isUnit_iff_ne_zero.2 hk).map C)).1 h3
  obtain ⟨q', hq', hiff⟩ := h_step_8198 2 f p hp
  have h1 : q' ∣ aux_sym_378 n := (hiff _).1 h_step_47421
  have h2 : q' ∣ aux_sym_5331 w q := (hiff _).1 h_step_21788
  exact hE ((hq'.associated_of_dvd hl h1).symm.dvd.trans h2)
theorem aux_sym_7777 : primeDef_89 κ := aux_lem_29282 aux_sym_1175 aux_sym_215 (aux_lem_29270 aux_sym_215) (aux_lem_32401 aux_sym_1175) (aux_lem_27874 aux_sym_215)

end aux_sym_10004.aux_sym_7836
