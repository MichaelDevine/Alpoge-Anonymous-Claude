module
public import Proofs.NumberField.NumberFieldMvpolyPoly91

@[expose] public section

noncomputable section

namespace AuxNs3019

open MvPolynomial AuxNs5658 FinsetCardNs4

section AuxNs5246
variable {F K : Type} [Field F] [Field K] [Algebra F K]

private def auxDef_6200 (G : MvPolynomial (Fin 2) F) (u v : Fin 2 → K) : Polynomial K :=
  aeval (fun e => Polynomial.C (u e) + Polynomial.X * Polynomial.C (v e)) G

private theorem aeval_eval_eq_of_mvpoly_lem_52 (G : MvPolynomial (Fin 2) F) (u v : Fin 2 → K) (t : K) :
    (auxDef_6200 G u v).eval t = aeval (u + t • v) G := by
  have h := congrArg (fun φ => φ G) (MvPolynomial.comp_aeval
    (fun e => Polynomial.C (u e) + Polynomial.X * Polynomial.C (v e))
    ((Polynomial.aeval t).restrictScalars F))
  have hf : (fun e => (Polynomial.aeval t).restrictScalars F
      (Polynomial.C (u e) + Polynomial.X * Polynomial.C (v e))) = u + t • v := by
    funext e
    change Polynomial.aeval t _ = _
    rw [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_C,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply,
      RingHom.id_apply, mul_comm]
  simp only [AlgHom.coe_comp, Function.comp_apply] at h
  rw [hf] at h
  rw [auxDef_6200, ← Polynomial.coe_aeval_eq_eval, ← h]
  rfl

private theorem poly_coeff_le_of_mvpoly_lem_6 {G : MvPolynomial (Fin 2) F} {n : ℕ}
    (hG : G.IsHomogeneous n) (u v : Fin 2 → K) :
    (auxDef_6200 G u v).natDegree ≤ n ∧ (auxDef_6200 G u v).coeff n = aeval v G := by
  have hl : ∀ e, (Polynomial.C (u e) + Polynomial.X * Polynomial.C (v e)).natDegree ≤ 1 := by
    intro e; compute_degree
  have hc : ∀ e, (Polynomial.C (u e) + Polynomial.X * Polynomial.C (v e)).coeff 1 = v e := by
    intro e; simp
  have key : ∀ m ∈ G.support, (aeval (fun e => Polynomial.C (u e) + Polynomial.X *
      Polynomial.C (v e)) (monomial m (G.coeff m))).natDegree ≤ n ∧
      (aeval (fun e => Polynomial.C (u e) + Polynomial.X * Polynomial.C (v e))
        (monomial m (G.coeff m))).coeff n = aeval v (monomial m (G.coeff m)) := by
    intro m hm
    have hn := hG.degree_eq_sum_deg_support hm
    rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simpa using hi),
      Fin.sum_univ_two] at hn
    simp only [MvPolynomial.aeval_monomial, Finsupp.prod_pow, Fin.prod_univ_two,
      Polynomial.algebraMap_apply]
    have hp0 := Polynomial.natDegree_pow_le_of_le (m 0) (hl 0)
    have hp1 := Polynomial.natDegree_pow_le_of_le (m 1) (hl 1)
    refine ⟨?_, ?_⟩
    · rw [hn]
      refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_mul_le.trans ?_)
      simpa using Nat.add_le_add hp0 hp1
    · rw [hn, Polynomial.coeff_C_mul, Polynomial.coeff_mul_add_eq_of_natDegree_le
        (by simpa using hp0) (by simpa using hp1)]
      have e0 := Polynomial.coeff_pow_of_natDegree_le (m := m 0) (hl 0)
      have e1 := Polynomial.coeff_pow_of_natDegree_le (m := m 1) (hl 1)
      simp only [mul_one, hc] at e0 e1
      rw [e0, e1]
  have hsum : auxDef_6200 G u v = ∑ m ∈ G.support, aeval (fun e => Polynomial.C (u e) +
      Polynomial.X * Polynomial.C (v e)) (monomial m (G.coeff m)) := by
    rw [auxDef_6200]
    conv_lhs => rw [G.as_sum]
    rw [map_sum]
  refine ⟨?_, ?_⟩
  · rw [hsum]
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => (key m hm).1
  · rw [hsum, Polynomial.finsetSum_coeff]
    conv_rhs => rw [G.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m hm => (key m hm).2

end AuxNs5246

section Points
variable {K : Type} [Field K]

open Classical in
private def optionDef_35 (x : Fin 2 → K) : Option K := if x 1 = 0 then none else some (x 0 / x 1)

private def optionDef_37 : Option K → Fin 2 → K
  | none => ![1, 0]
  | some t => ![t, 1]

private theorem ne_zero_of_option_lem_6 (p : Option K) : optionDef_37 p ≠ 0 := by
  intro h
  cases p
  · simpa [optionDef_37] using congrFun h 0
  · simpa [optionDef_37] using congrFun h 1

private theorem eq_of_option_lem_48 (p : Option K) : optionDef_35 (optionDef_37 p) = p := by
  cases p <;> simp [optionDef_35, optionDef_37]

private theorem aux_eq_lem_13437 {c : K} (hc : c ≠ 0) (x : Fin 2 → K) :
    optionDef_35 (c • x) = optionDef_35 x := by
  by_cases h : x 1 = 0 <;> simp [optionDef_35, h, hc, mul_div_mul_left]

private theorem aux_ne_zero_lem_356 {x : Fin 2 → K} (hx : x ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ x = c • optionDef_37 (optionDef_35 x) := by
  by_cases h1 : x 1 = 0
  · have h0 : x 0 ≠ 0 := fun h0 => hx (funext fun e => by fin_cases e <;> assumption)
    refine ⟨x 0, h0, funext fun e => ?_⟩
    fin_cases e <;> simp [optionDef_35, optionDef_37, h1]
  · refine ⟨x 1, h1, funext fun e => ?_⟩
    fin_cases e
    · simp [optionDef_35, optionDef_37, h1, mul_div_cancel₀ _ h1]
    · simp [optionDef_35, optionDef_37, h1]

private theorem iff_of_option_lem_2 (p q : Option K) :
    auxDef_9693 (optionDef_37 p) (optionDef_37 q) = 0 ↔ p = q := by
  cases p <;> cases q <;> simp [auxDef_9693, optionDef_37, sub_eq_zero]

private theorem aux_iff_lem_442 {x y : Fin 2 → K} (hx : x ≠ 0) (hy : y ≠ 0) :
    optionDef_35 x = optionDef_35 y ↔ auxDef_9693 x y = 0 := by
  obtain ⟨a, ha, hxa⟩ := aux_ne_zero_lem_356 hx
  obtain ⟨b, hb, hyb⟩ := aux_ne_zero_lem_356 hy
  have : auxDef_9693 x y = a * b * auxDef_9693 (optionDef_37 (optionDef_35 x))
      (optionDef_37 (optionDef_35 y)) := by
    conv_lhs => rw [hxa, hyb]
    simp only [auxDef_9693, Pi.smul_apply, smul_eq_mul]
    ring
  rw [this, mul_eq_zero, mul_eq_zero, iff_of_option_lem_2]
  simp [ha, hb]

private theorem aux_iff_lem_1441 {x : Fin 2 → K} (hx : x ≠ 0) (b : K) :
    optionDef_35 x = some b ↔ x 0 = b * x 1 := by
  have h := aux_iff_lem_442 hx (ne_zero_of_option_lem_6 (some b))
  rw [eq_of_option_lem_48] at h
  rw [h, auxDef_9693, sub_eq_zero]
  simp [optionDef_37, mul_comm]

end Points

namespace AuxNs5658
variable {F : Type} [Field F] {d : ℕ} (f : AuxNs5658 F d)

private theorem aux_ne_zero_lem_921 {x : Fin 2 → AlgebraicClosure F} (hx : x ≠ 0) : f.aevalDef_9 x ≠ 0 :=
  fun h => hx (f.aux_sym_9625 x fun e => congrFun h e)

private theorem aux_eq_lem_3207 (c : AlgebraicClosure F) (x : Fin 2 → AlgebraicClosure F) :
    f.aevalDef_9 (c • x) = c ^ d • f.aevalDef_9 x := by
  funext e
  exact AuxNs477.aeval_eq_of_mvpoly_lem_114 (f.homogeneous e) c x

private def auxDef_7842 (p : Option (AlgebraicClosure F)) : Option (AlgebraicClosure F) :=
  optionDef_35 (f.aevalDef_9 (optionDef_37 p))

private theorem aux_eq_lem_3520 {x : Fin 2 → AlgebraicClosure F} (hx : x ≠ 0) :
    optionDef_35 (f.aevalDef_9 x) = f.auxDef_7842 (optionDef_35 x) := by
  obtain ⟨c, hc, hxc⟩ := aux_ne_zero_lem_356 hx
  conv_lhs => rw [hxc, aux_eq_lem_3207, aux_eq_lem_13437 (pow_ne_zero d hc)]
  rfl

private theorem aux_eq_lem_4938 {x : Fin 2 → AlgebraicClosure F} (hx : x ≠ 0) (i : ℕ) :
    optionDef_35 (f.aevalDef_9^[i] x) = f.auxDef_7842^[i] (optionDef_35 x) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      f.aux_eq_lem_3520 (aux_ne_zero_lem_1086 f i hx), ih]

private theorem iff_of_option_lem_9 {x : Fin 2 → AlgebraicClosure F} (hx : x ≠ 0)
    (y : Option (AlgebraicClosure F)) :
    f.auxDef_7842 (optionDef_35 x) = y ↔ auxDef_9693 (f.aevalDef_9 x) (optionDef_37 y) = 0 := by
  rw [← f.aux_eq_lem_3520 hx, ← aux_iff_lem_442 (f.aux_ne_zero_lem_921 hx)
    (ne_zero_of_option_lem_6 y), eq_of_option_lem_48]

private def polyDef_175 (w u v : Fin 2 → AlgebraicClosure F) : Polynomial (AlgebraicClosure F) :=
  Polynomial.C (w 1) * auxDef_6200 (f.form 0) u v - Polynomial.C (w 0) * auxDef_6200 (f.form 1) u v

private theorem eval_eq_lem_55 (w u v : Fin 2 → AlgebraicClosure F) (t : AlgebraicClosure F) :
    (f.polyDef_175 w u v).eval t = auxDef_9693 (f.aevalDef_9 (u + t • v)) w := by
  simp only [polyDef_175, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    aeval_eval_eq_of_mvpoly_lem_52, auxDef_9693, aevalDef_9]
  ring

private theorem coeff_lem_21 (w u v : Fin 2 → AlgebraicClosure F) (k : ℕ) :
    (f.polyDef_175 w u v).coeff k =
      w 1 * (auxDef_6200 (f.form 0) u v).coeff k - w 0 * (auxDef_6200 (f.form 1) u v).coeff k := by
  simp [polyDef_175]

private theorem poly_eq_lem_67 {w u v : Fin 2 → AlgebraicClosure F}
    (h : auxDef_9693 (f.aevalDef_9 v) w ≠ 0) : (f.polyDef_175 w u v).natDegree = d := by
  have h0 := poly_coeff_le_of_mvpoly_lem_6 (f.homogeneous 0) u v
  have h1 := poly_coeff_le_of_mvpoly_lem_6 (f.homogeneous 1) u v
  refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero ?_)
  · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans h0.1
    · exact (Polynomial.natDegree_C_mul_le _ _).trans h1.1
  · rw [coeff_lem_21, h0.2, h1.2]
    convert h using 1
    simp only [auxDef_9693, aevalDef_9]
    ring

private theorem aux_surjective_lem_54 (hd : d ≠ 0) : Function.Surjective f.auxDef_7842 := by
  intro y
  have hw := ne_zero_of_option_lem_6 y
  have hn := ne_zero_of_option_lem_6 (none : Option (AlgebraicClosure F))
  by_cases h : auxDef_9693 (f.aevalDef_9 (optionDef_37 none)) (optionDef_37 y) = 0
  · refine ⟨none, ?_⟩
    rw [← eq_of_option_lem_48 (none : Option (AlgebraicClosure F))]
    exact (f.iff_of_option_lem_9 hn y).2 h
  · have aux_sym_8921 := f.poly_eq_lem_67 (u := optionDef_37 (some 0)) h
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root
      (f.polyDef_175 (optionDef_37 y) (optionDef_37 (some 0)) (optionDef_37 none)) (by
        intro h0
        exact hd (aux_sym_8921.symm.trans (Polynomial.natDegree_eq_of_degree_eq_some h0)))
    refine ⟨some t, ?_⟩
    have aux_sym_6589 : optionDef_37 (some 0) + t • optionDef_37 none = optionDef_37 (some t) := by
      funext e; fin_cases e <;> simp [optionDef_37]
    rw [Polynomial.IsRoot, eval_eq_lem_55, aux_sym_6589] at ht
    rw [← eq_of_option_lem_48 (some t)]
    exact (f.iff_of_option_lem_9 (ne_zero_of_option_lem_6 _) y).2 ht

end AuxNs5658

namespace AuxNs5658
variable {F : Type} [Field F] {d : ℕ} (f : AuxNs5658 F d)

private theorem poly_eq_lem_17 {K : Type} [Field K] [IsAlgClosed K] {q : Polynomial K} {r : K}
    (h : ∀ t, q.eval t = 0 → t = r) :
    q = Polynomial.C q.leadingCoeff * (Polynomial.X - Polynomial.C r) ^ q.natDegree := by
  by_cases hq : q = 0
  · simp [hq]
  have hroots : q.roots = Multiset.replicate q.natDegree r := by
    rw [Multiset.eq_replicate]
    exact ⟨IsAlgClosed.card_roots_eq_natDegree, fun b hb => h b ((Polynomial.mem_roots hq).1 hb)⟩
  conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (p := q)
    IsAlgClosed.card_roots_eq_natDegree, hroots]
  simp [Multiset.map_replicate, Multiset.prod_replicate]

private theorem of_option_lem_48 [CharZero F] (hd : 2 ≤ d)
    {y₁ y₂ y₃ : Option (AlgebraicClosure F)} (h₁ : auxDef_2647 f.auxDef_7842 y₁)
    (h₂ : auxDef_2647 f.auxDef_7842 y₂) (h₃ : auxDef_2647 f.auxDef_7842 y₃)
    (h12 : y₁ ≠ y₂) (h13 : y₁ ≠ y₃) (h23 : y₂ ≠ y₃) : False := by
  have : CharZero (AlgebraicClosure F) :=
    charZero_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective
  obtain ⟨x₁, hx₁⟩ := f.aux_surjective_lem_54 (by omega) y₁
  obtain ⟨x₂, hx₂⟩ := f.aux_surjective_lem_54 (by omega) y₂
  set u := optionDef_37 x₁
  set v := optionDef_37 x₂
  have huv : auxDef_9693 u v ≠ 0 := by
    rw [Ne, iff_of_option_lem_2]
    rintro rfl
    exact h12 (hx₁.symm.trans hx₂)
  have aux_sym_6395 : ∀ t s : AlgebraicClosure F,
      auxDef_9693 (u + t • v) (u + s • v) = (s - t) * auxDef_9693 u v :=
    fun t s => by simp only [auxDef_9693, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h_step_39849 : ∀ t : AlgebraicClosure F, u + t • v ≠ 0 := by
    intro t h
    apply huv
    have := aux_sym_6395 t (t + 1)
    rw [h] at this
    simpa [auxDef_9693] using this.symm
  have aux_sym_5102 : ∀ (y : Option (AlgebraicClosure F)) (t : AlgebraicClosure F),
      (f.polyDef_175 (optionDef_37 y) u v).eval t = 0 ↔ f.auxDef_7842 (optionDef_35 (u + t • v)) = y := by
    intro y t
    rw [eval_eq_lem_55, f.iff_of_option_lem_9 (h_step_39849 t)]
  have aux_sym_3753 : ∀ y, auxDef_2647 f.auxDef_7842 y → ∀ t s : AlgebraicClosure F,
      (f.polyDef_175 (optionDef_37 y) u v).eval t = 0 → (f.polyDef_175 (optionDef_37 y) u v).eval s = 0 →
        s = t := by
    intro y hy t s ht hs
    have := (aux_iff_lem_442 (h_step_39849 t) (h_step_39849 s)).1
      (hy _ _ ((aux_sym_5102 y t).1 ht) ((aux_sym_5102 y s).1 hs))
    rw [aux_sym_6395] at this
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right huv)
  have hlead : ∀ y, f.auxDef_7842 x₂ ≠ y → auxDef_9693 (f.aevalDef_9 v) (optionDef_37 y) ≠ 0 := by
    intro y hy h
    apply hy
    rw [← eq_of_option_lem_48 x₂]
    exact (f.iff_of_option_lem_9 (ne_zero_of_option_lem_6 x₂) y).2 h
  have hu : ∀ y, (f.polyDef_175 (optionDef_37 y) u v).eval 0 = 0 ↔ f.auxDef_7842 x₁ = y := by
    intro y
    rw [aux_sym_5102, zero_smul, add_zero, eq_of_option_lem_48]
  have c₁ : (f.polyDef_175 (optionDef_37 y₁) u v).coeff 1 = 0 := by
    have hq := poly_eq_lem_17 (fun t ht => aux_sym_3753 y₁ h₁ 0 t ((hu y₁).2 hx₁) ht)
    rw [f.poly_eq_lem_67 (hlead y₁ (hx₂.trans_ne (Ne.symm h12))), map_zero, sub_zero] at hq
    rw [hq, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp [show (1 : ℕ) ≠ d by omega]
  have c₂ : (f.polyDef_175 (optionDef_37 y₂) u v).coeff 1 = 0 := by
    by_contra hc
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root (f.polyDef_175 (optionDef_37 y₂) u v) fun h0 => hc (by
      rw [Polynomial.eq_C_of_degree_eq_zero h0, Polynomial.coeff_C]; simp)
    have h2 := h₂ _ _ ((aux_sym_5102 y₂ t).1 ht) hx₂
    rw [← eq_of_option_lem_48 x₂, aux_iff_lem_442 (h_step_39849 t) (ne_zero_of_option_lem_6 x₂)] at h2
    apply huv
    rw [← h2]
    simp only [auxDef_9693, Pi.add_apply, Pi.smul_apply, smul_eq_mul, u, v]
    ring
  have h_step_6313 := f.poly_eq_lem_67 (u := u) (hlead y₃ (hx₂.trans_ne h23))
  have h_step_19041 : f.polyDef_175 (optionDef_37 y₃) u v ≠ 0 := fun h => by
    simp [h] at h_step_6313; omega
  obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_root (f.polyDef_175 (optionDef_37 y₃) u v) fun h0 => by
    exact (by omega : d ≠ 0) (h_step_6313.symm.trans (Polynomial.natDegree_eq_of_degree_eq_some h0))
  have h_step_31128 : τ ≠ 0 := by
    rintro rfl
    exact h13 (hx₁.symm.trans ((hu y₃).1 hτ))
  have c₃ : (f.polyDef_175 (optionDef_37 y₃) u v).coeff 1 =
      (f.polyDef_175 (optionDef_37 y₃) u v).leadingCoeff * ((-τ) ^ (d - 1) * d) := by
    have hq := poly_eq_lem_17 (fun t ht => aux_sym_3753 y₃ h₃ τ t hτ ht)
    rw [h_step_6313, sub_eq_add_neg, ← map_neg] at hq
    conv_lhs => rw [hq]
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow, Nat.choose_one_right]
  have c₃' : (f.polyDef_175 (optionDef_37 y₃) u v).coeff 1 ≠ 0 := by
    rw [c₃]
    refine mul_ne_zero (Polynomial.leadingCoeff_ne_zero.2 h_step_19041)
      (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 h_step_31128)) (Nat.cast_ne_zero.2 (by omega)))
  have hrel :
      auxDef_9693 (optionDef_37 y₂) (optionDef_37 y₃) * (f.polyDef_175 (optionDef_37 y₁) u v).coeff 1 +
      auxDef_9693 (optionDef_37 y₃) (optionDef_37 y₁) * (f.polyDef_175 (optionDef_37 y₂) u v).coeff 1 +
      auxDef_9693 (optionDef_37 y₁) (optionDef_37 y₂) * (f.polyDef_175 (optionDef_37 y₃) u v).coeff 1 =
        0 := by
    simp only [coeff_lem_21, auxDef_9693]
    ring
  rw [c₁, c₂, mul_zero, mul_zero, zero_add, zero_add] at hrel
  exact mul_ne_zero (by rw [Ne, iff_of_option_lem_2]; exact h12) c₃' hrel

end AuxNs5658

namespace AuxNs5658
variable {F : Type} [Field F] {d : ℕ} (f : AuxNs5658 F d)

private theorem poly_alg_hom_iff_lem_2 (β : F) (s : ℕ) (t : AlgebraicClosure F) :
    Polynomial.aeval t (aux_sym_8476 (f.mvpolyDef_230 β s)) = 0 ↔
      f.auxDef_7842^[s] (some t) = some (algebraMap F _ β) := by
  have aux_sym_6589 : optionDef_37 (some t) ≠ 0 := ne_zero_of_option_lem_6 _
  rw [aeval_eq_lem_45, ← eq_of_option_lem_48 (some t), ← f.aux_eq_lem_4938 aux_sym_6589,
    aux_iff_lem_1441 (aux_ne_zero_lem_1086 f s aux_sym_6589), ← aeval_eq_lem_121 f]
  simp [mvpolyDef_230, optionDef_37, sub_eq_zero]

end AuxNs5658

private theorem aux_lem_27716 {F K : Type} [Field F] [Field K] [Algebra F K] {t t' : K}
    (ht : IsIntegral F t) (ht' : IsIntegral F t') (h : minpoly F t ≠ minpoly F t') :
    IsCoprime (minpoly F t) (minpoly F t') :=
  (Irreducible.coprime_iff_not_dvd (minpoly.irreducible ht)).2 fun hd =>
    h (Polynomial.eq_of_monic_of_associated (minpoly.monic ht) (minpoly.monic ht')
      ((minpoly.irreducible ht).associated_of_dvd (minpoly.irreducible ht') hd))

namespace AuxNs1893

theorem aux_lem_32217 : auxDef_13359 := by
  intro h_step_29544 F _ _ d f β hd h_step_54295
  classical
  have h_step_54248 : ∃ γ, f.auxDef_7842^[2] γ = some (algebraMap F _ β) ∧
      γ ≠ some (algebraMap F _ β) := by
    obtain ⟨γ, h_step_29846, hγ, aux_sym_8036⟩ := h_step_54295
    refine ⟨optionDef_35 γ, ?_, ?_⟩
    · rw [← f.aux_eq_lem_4938 h_step_29846,
        aux_iff_lem_1441 (aux_ne_zero_lem_1086 f 2 h_step_29846)]
      exact hγ
    · rwa [Ne, aux_iff_lem_1441 h_step_29846]
  obtain ⟨i, hi, S, hS, hcard⟩ := h_step_29544 _ f.auxDef_7842 _ (f.aux_surjective_lem_54 (by omega))
    (fun _ _ _ => f.of_option_lem_48 hd) h_step_54248 6
  set T := S.preimage some (Option.some_injective _).injOn
  have hT : ∀ t ∈ T, AuxNs4054 f.auxDef_7842 (some (algebraMap F _ β)) i (some t) :=
    fun t ht => hS _ (Finset.mem_preimage.1 ht)
  have hTcard : 5 ≤ T.card := by
    have hsub : S ⊆ insert none (T.image some) := by
      intro p hp
      cases p with
      | none => simp
      | some t => simp [T, hp]
    have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    rw [Finset.card_image_of_injective _ (Option.some_injective _)] at this
    omega
  have hint : ∀ t : AlgebraicClosure F, IsIntegral F t := fun t => Algebra.IsIntegral.isIntegral t
  have aux_sym_5102 : ∀ t ∈ T, Polynomial.aeval t (aux_sym_8476 (f.mvpolyDef_230 β i)) = 0 :=
    fun t ht => (f.poly_alg_hom_iff_lem_2 β i t).2 (hT t ht).1
  have hmonic : ∀ q ∈ T.image (minpoly F), q.Monic := by
    intro q hq
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hq
    exact minpoly.monic (hint t)
  have hcop : (↑(T.image (minpoly F)) : Set (Polynomial F)).Pairwise
      (Function.onFun IsCoprime id) := by
    intro q hq q' hq' aux_sym_8036
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨t', -, rfl⟩ := Finset.mem_image.1 hq'
    exact aux_lem_27716 (hint t) (hint t') aux_sym_8036
  have hg : (∏ q ∈ T.image (minpoly F), q).Monic := Polynomial.monic_prod_of_monic _ _ hmonic
  refine ⟨i, by omega, ∏ q ∈ T.image (minpoly F), q, ?_, hg, ?_, ?_, ?_⟩
  · refine hTcard.trans ?_
    have hsub : T ⊆ (Polynomial.map (algebraMap F (AlgebraicClosure F))
        (∏ q ∈ T.image (minpoly F), q)).roots.toFinset := by
      intro t ht
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (hg.map _).ne_zero, Polynomial.IsRoot,
        Polynomial.eval_map_algebraMap, map_prod]
      exact Finset.prod_eq_zero (Finset.mem_image_of_mem _ ht) (minpoly.aeval F t)
    refine (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans ?_)
    exact (Polynomial.card_roots' _).trans (Polynomial.natDegree_map _).le
  · refine Polynomial.separable_prod' (fun q hq q' hq' aux_sym_8036 => hcop hq hq' aux_sym_8036) fun q hq => ?_
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hq
    exact (minpoly.irreducible (hint t)).separable
  · refine Finset.prod_dvd_of_coprime hcop fun q hq => ?_
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hq
    exact minpoly.dvd F t (aux_sym_5102 t ht)
  · intro s hs
    refine IsCoprime.prod_left fun q hq => ?_
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hq
    refine (Irreducible.coprime_iff_not_dvd (minpoly.irreducible (hint t))).2 fun hdvd => ?_
    exact (hT t ht).2.1 s hs ((f.poly_alg_hom_iff_lem_2 β s t).1
      (Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd (minpoly.aeval F t)))

end AuxNs1893

end AuxNs3019
