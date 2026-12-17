module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs4
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly9
public import Proofs.IntermediateField.IntermediateFieldMod
public import Proofs.MvPolynomial.MvpolyFinsetCoeffLe2

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.Field
open MvPolynomial
open aux_sym_5167.aux_sym_10678.AuxNs6472 (mvpolyCoeffSumDef_18 le_of_mvpoly_lem_131 eq_of_mvpoly_lem_133 mvpoly_eq_lem_190 aux_lem_10125)
open aux_sym_5167.V.AuxNs6735 (eval_eq_of_mvpoly_poly_lem_6 intermediate_field_mem_of_mvpoly_lem aux_lem_4998)

private theorem aux_le_lem_8254 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (n b : ℕ) : b ≤ G^[n] b := by
  have hle : ∀ c, c ≤ G c := fun c =>
    (Nat.le_add_right c 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 c))
  induction n generalizing b with
  | zero => rfl
  | succ n ih => exact (hle b).trans (by rw [Function.iterate_succ_apply]; exact ih _)

private theorem aux_le_lem_5421 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i j b b' : ℕ} (hij : i ≤ j)
    (hb : b ≤ b') : G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  calc G^[i] b ≤ G^[i] b' := hG.1.iterate i hb
    _ ≤ G^[k] (G^[i] b') := aux_le_lem_8254 hG k _
    _ = G^[i + k] b' := by rw [add_comm, Function.iterate_add_apply]

private theorem aux_le_lem_6850 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {n t : ℕ} (hn : n ≤ t) : (n + 1) * t ≤ G t :=
  calc (n + 1) * t ≤ (t + 2) ^ 2 := by nlinarith
    _ ≤ (t + 2) ^ (t + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G t := hG.2 t

private theorem aux_sym_6714 {σ : Type} {h h' : ℕ} {P : MvPolynomial σ ℤ} (hh : h ≤ h')
    (hP : aux_sym_388 h P) : aux_sym_388 h' P :=
  ⟨hP.1.trans hh, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hh)⟩

private theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {h h' : ℕ}
    (hh : h ≤ h') (hx : aux_sym_9536 h y x) : aux_sym_9536 h' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, aux_sym_6714 hh hb, he⟩

private theorem mvpoly_lem_83 {σ : Type} (h : ℕ) : aux_sym_388 h (0 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp⟩

private theorem aux_sym_413 {σ : Type} (h : ℕ) : aux_sym_388 h (1 : MvPolynomial σ ℤ) :=
  ⟨by simp, by
    change mvpolyCoeffSumDef_18 (1 : MvPolynomial σ ℤ) ≤ 2 ^ h
    rw [mvpoly_eq_lem_190]
    exact Nat.one_le_two_pow⟩

private theorem aux_lem_16499 {σ : Type} {h : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 h P) :
    aux_sym_388 h (-P) :=
  ⟨by rw [totalDegree_neg]; exact hP.1, by change mvpolyCoeffSumDef_18 (-P) ≤ 2 ^ h; rw [eq_of_mvpoly_lem_133]; exact hP.2⟩

private theorem aux_lem_8754 {σ : Type} {h h' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : aux_sym_388 h P)
    (hQ : aux_sym_388 h' Q) : aux_sym_388 (h + h') (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (add_le_add hP.1 hQ.1),
    (le_of_mvpoly_lem_131 P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

private theorem prod_of_mvpoly_lem_2 {σ κ : Type} {h : ℕ} (s : Finset κ) (b : κ → MvPolynomial σ ℤ)
    (hb : ∀ i ∈ s, aux_sym_388 h (b i)) : aux_sym_388 (s.card * h) (∏ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.card_empty, zero_mul]; exact aux_sym_413 0
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, Nat.succ_mul, add_comm]
    exact aux_lem_8754 (hb j (Finset.mem_insert_self j s))
      (ih fun i hi => hb i (Finset.mem_insert_of_mem hi))

private theorem aux_lem_9332 {σ : Type} {h : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 h P) (k : ℕ) :
    aux_sym_388 (k * h) (P ^ k) := by
  induction k with
  | zero => rw [pow_zero, zero_mul]; exact aux_sym_413 0
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact aux_lem_8754 ih hP

private theorem mvpoly_lem_247 {σ : Type} (i : σ) {j h : ℕ} (hj : j ≤ h) :
    aux_sym_388 h (X i ^ j : MvPolynomial σ ℤ) :=
  ⟨by rw [totalDegree_X_pow]; exact hj, by
    change mvpolyCoeffSumDef_18 (X i ^ j : MvPolynomial σ ℤ) ≤ 2 ^ h
    rw [X_pow_eq_monomial, aux_lem_10125]; exact Nat.one_le_two_pow⟩

private theorem of_mvpoly_poly_lem_7 {σ : Type} {h h' : ℕ} {a : Polynomial (MvPolynomial σ ℤ)}
    (hh : h ≤ h') (ha : AuxNs4315 h a) : AuxNs4315 h' a :=
  ⟨ha.1.trans hh, fun k => aux_sym_6714 hh (ha.2 k)⟩

private theorem coeff_sum_lem_4 {R : Type} [Semiring R] {d : ℕ} (f : Fin d → R) (n : ℕ) :
    (∑ i : Fin d, Polynomial.C (f i) * Polynomial.X ^ (i : ℕ)).coeff n =
      if h : n < d then f ⟨n, h⟩ else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨n, h⟩]
    · simp
    · intro i _ hi
      simp only [ite_eq_right_iff]
      intro e
      exact absurd (Fin.ext e.symm) hi
    · simp
  · refine Finset.sum_eq_zero fun i _ => ?_
    simp only [ite_eq_right_iff]
    intro e
    have := i.2
    omega

private theorem poly_sum_of_mvpoly_lem {σ : Type} {d h : ℕ} (f : Fin d → MvPolynomial σ ℤ) (hd : d ≤ h)
    (hf : ∀ i, aux_sym_388 h (f i)) :
    AuxNs4315 h (∑ i : Fin d, Polynomial.C (f i) * Polynomial.X ^ (i : ℕ)) := by
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (i.2.le.trans hd), fun k => ?_⟩
  rw [coeff_sum_lem_4]
  split_ifs
  exacts [hf _, mvpoly_lem_83 h]

private theorem poly_sum_of_mvpoly_lem_4 {σ : Type} {d h : ℕ} (f : Fin d → MvPolynomial σ ℤ)
    (hd : d ≤ h) (hf : ∀ i, aux_sym_388 h (f i)) :
    AuxNs4315 h
      (Polynomial.X ^ d - ∑ i : Fin d, Polynomial.C (f i) * Polynomial.X ^ (i : ℕ)) := by
  refine ⟨(Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (poly_sum_of_mvpoly_lem f hd hf).1),
    fun k => ?_⟩
  · rw [Polynomial.natDegree_X_pow]; exact hd
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, coeff_sum_lem_4]
  rcases lt_trichotomy k d with hlt | rfl | hgt
  · simpa [hlt.ne, hlt] using aux_lem_16499 (hf ⟨k, hlt⟩)
  · simpa using aux_sym_413 (σ := σ) h
  · simpa [hgt.ne', not_lt.2 hgt.le] using mvpoly_lem_83 (σ := σ) h

private theorem aux_lem_13370 {K σ : Type} [Field K] (v : σ → K) {d h : ℕ}
    (e : Fin d → K) (he : ∀ j, AuxNs6360 h v (e j)) :
    ∃ (q : MvPolynomial σ ℤ) (N : Fin d → MvPolynomial σ ℤ),
      aux_sym_388 ((d + 1) * h) q ∧ (∀ j, aux_sym_388 ((d + 1) * h) (N j)) ∧ aeval v q ≠ 0 ∧
      ∀ j, aeval v q * e j = aeval v (N j) := by
  classical
  choose α β hα hβ h_step_45916 hαβ using he
  refine ⟨∏ i, β i, fun j => α j * ∏ i ∈ Finset.univ.erase j, β i, ?_, fun j => ?_, ?_, fun j => ?_⟩
  · have aux_sym_8200 := prod_of_mvpoly_lem_2 Finset.univ β fun i _ => hβ i
    rw [Finset.card_univ, Fintype.card_fin] at aux_sym_8200
    exact aux_sym_6714 (Nat.mul_le_mul_right _ (Nat.le_succ d)) aux_sym_8200
  · refine aux_sym_6714 ?_
      (aux_lem_8754 (hα j) (prod_of_mvpoly_lem_2 (Finset.univ.erase j) β fun i _ => hβ i))
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    calc h + (d - 1) * h ≤ h + d * h := by gcongr; exact Nat.sub_le d 1
      _ = (d + 1) * h := by ring
  · rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun i _ => h_step_45916 i
  · simp only [map_mul, map_prod]
    rw [← Finset.mul_prod_erase Finset.univ (fun i => aeval v (β i)) (Finset.mem_univ j), ← hαβ j]
    ring

private theorem submodule_mem_of_intermediate_field_lem {L K : Type} [Field L] [Field K] [Algebra L K] {θ : K}
    (hint : IsIntegral L θ) (htop : IntermediateField.adjoin L {θ} = ⊤) {n : ℕ}
    (hn : (minpoly L θ).natDegree ≤ n) (x : K) :
    x ∈ Submodule.span L (Set.range fun j : Fin n => θ ^ (j : ℕ)) := by
  have hx : x ∈ IntermediateField.adjoin L {θ} := by rw [htop]; exact IntermediateField.mem_top
  have hx' : x ∈ Algebra.adjoin L {θ} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic]
    exact hx
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx'
  obtain ⟨p, rfl⟩ := (AlgHom.mem_range _).1 hx'
  have h_step_16576 := minpoly.monic hint
  have aux_sym_8036 : minpoly L θ ≠ 1 := fun h1 => by
    have := minpoly.natDegree_pos hint
    rw [h1, Polynomial.natDegree_one] at this
    exact lt_irrefl 0 this
  have hlt : (p %ₘ minpoly L θ).natDegree < n :=
    (Polynomial.natDegree_modByMonic_lt p h_step_16576 aux_sym_8036).trans_le hn
  rw [← Polynomial.aeval_modByMonic_eq_self_of_root (minpoly.aeval L θ),
    Polynomial.aeval_eq_sum_range' hlt, Finset.sum_range]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

private theorem aux_lem_31385 {G : ℕ → ℕ} (hR : AuxNs32.aux_sym_309 G) (E : AuxNs1828) {h j : ℕ} {θ : E.K}
    (hθ : aux_sym_9536 h E.y θ) (hj : j ≤ h) : aux_sym_9536 (G h) E.y (θ ^ j) :=
  (hR E h Unit).1 (fun _ => θ) _ (fun _ => hθ)
    ⟨X () ^ j, 1, mvpoly_lem_247 () hj, aux_sym_413 h, by simp, by simp⟩

private theorem aeval_of_mvpoly_lem_77 {G : ℕ → ℕ} (hR : AuxNs32.aux_sym_309 G) (E : AuxNs1828) {σ : Type}
    (v : σ → E.K) {h : ℕ} (aux_sym_6589 : ∀ i, aux_sym_9536 h E.y (v i)) {q : MvPolynomial σ ℤ}
    (hq : aux_sym_388 h q) :
    aux_sym_9536 (G h) E.y (aeval v q) :=
  (hR E h σ).1 v _ aux_sym_6589 ⟨q, 1, hq, aux_sym_413 h, by simp, by simp⟩

theorem aux_lem_23329 : AuxNs847 := by
  intro G G' hGG' aux_sym_8186 g X τ γ ι _ _ _ y c w hS
  obtain ⟨h_step_32240, h_step_50180, -, -, h_step_20468, h_step_53547, -, -, -, -, -, h_step_46825⟩ := aux_sym_8186
  have hG := hGG'.1
  have hle : ∀ k ≤ 99, ∀ b, G^[k] b ≤ G' b := fun k hk b =>
    (aux_le_lem_5421 hG hk le_rfl).trans (hGG'.2 b)
  have hgk : ∀ k, g ≤ G^[k] g := fun k => aux_le_lem_8254 hG k g
  have aux_sym_5024 : ∀ {i j : ℕ} (b : ℕ), i ≤ j → G^[i] b ≤ G^[j] b := fun b hij =>
    aux_le_lem_5421 hG hij le_rfl
  let E : AuxNs1828 := ⟨X.K, τ, y, hS.indep⟩
  let v : γ ⊕ Fin X.s → X.K := Sum.elim c X.T
  have hcard := hS.card_le
  have h_step_8084 : ∀ i, aux_sym_9536 g y (v i) := by
    rintro (j | i)
    exacts [hS.size.1 j, hS.size.2.2 i]
  have h_step_16778 : ∀ h, g ≤ h → E.AuxStruct302 h v := fun h hgh =>
    ⟨by change Fintype.card τ ≤ h; omega, by rw [Fintype.card_sum, Fintype.card_fin]; omega,
      fun i => aux_sym_10705 hgh (h_step_8084 i)⟩
  have hfin : FiniteDimensional (gen v) X.K := aux_lem_4998 X γ c hS.base
  obtain ⟨h_step_41793, -, h_step_46397, h_step_11667, h_step_3290, h_step_46349⟩ := h_step_46825 E g (γ ⊕ Fin X.s) ι v w (h_step_16778 g le_rfl)
    ⟨by change Fintype.card τ ≤ g; omega, by omega, hS.size.2.1⟩
    fun l => IsAlgebraic.of_finite (gen v) (w l)
  obtain ⟨d, hd⟩ : ∃ d, (minpoly (gen v) h_step_41793).natDegree = d := ⟨_, rfl⟩
  rw [hd] at h_step_3290
  have h_step_28397 : IsIntegral (gen v) h_step_41793 := h_step_11667.isIntegral
  have h_step_27987 : IntermediateField.adjoin (gen v) {h_step_41793} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hsub : gen (Sum.elim c w) ≤ (IntermediateField.adjoin (gen v) {h_step_41793}).restrictScalars ℚ := by
      refine IntermediateField.adjoin_le_iff.2 ?_
      rintro _ ⟨j | l, rfl⟩
      · exact IntermediateField.algebraMap_mem (IntermediateField.adjoin (gen v) {h_step_41793})
          (⟨c j, IntermediateField.subset_adjoin ℚ _ ⟨Sum.inl j, rfl⟩⟩ : gen v)
      · exact h_step_46349 l
    exact hsub (by rw [hS.top]; exact IntermediateField.mem_top)
  have hd₂ : d ≤ G^[2] g := h_step_3290.trans (aux_sym_5024 (i := 1) g (by norm_num))
  have h_step_13362 : ∀ j ≤ d, aux_sym_9536 (G^[2] g) y (h_step_41793 ^ j) := fun j hj =>
    aux_lem_31385 h_step_50180 E h_step_46397 (hj.trans h_step_3290)
  obtain ⟨a, ha, h_step_31253⟩ := h_step_53547 E (G^[2] g) (γ ⊕ Fin X.s) (Fin d) v (fun j : Fin d => h_step_41793 ^ (j : ℕ))
    (h_step_41793 ^ d) (h_step_16778 _ (hgk 2))
    ⟨by change Fintype.card τ ≤ _; have := hgk 2; omega, by rw [Fintype.card_fin]; exact hd₂,
      fun j => h_step_13362 j j.2.le⟩
    (h_step_13362 d le_rfl) (submodule_mem_of_intermediate_field_lem h_step_28397 h_step_27987 hd.le _)
  have h_step_48688 : ∀ j, AuxNs6360 (G^[4] g) v (a j) := fun j =>
    h_step_20468 E (G^[3] g) _ v (a j) (h_step_16778 _ (hgk 3)) (ha j).2 (ha j).1
  obtain ⟨q₀, N, hq₀, hN, h_step_38578, h_step_25711⟩ := aux_lem_13370 v a h_step_48688
  have h_step_16775 : d ≤ G^[4] g := hd₂.trans (aux_sym_5024 g (by norm_num))
  have h₅ : (d + 1) * G^[4] g ≤ G^[5] g :=
    (aux_le_lem_6850 hG h_step_16775).trans_eq (Function.iterate_succ_apply' G 4 g).symm
  have h₆ : (d + 1) * G^[5] g ≤ G^[6] g :=
    (aux_le_lem_6850 hG (h_step_16775.trans (aux_sym_5024 g (by norm_num)))).trans_eq
      (Function.iterate_succ_apply' G 5 g).symm
  obtain ⟨ϑ, aux_sym_4395⟩ : ∃ ϑ, ϑ = aeval v q₀ * h_step_41793 := ⟨_, rfl⟩
  obtain ⟨f, h_step_21895⟩ : ∃ f : Fin d → MvPolynomial (γ ⊕ Fin X.s) ℤ,
      f = fun k => N k * q₀ ^ (d - 1 - k) := ⟨_, rfl⟩
  have hf : ∀ k, aux_sym_388 (G^[6] g) (f k) := fun k => by
    rw [h_step_21895]
    refine aux_sym_6714 ?_ (aux_lem_8754 (hN k) (aux_lem_9332 hq₀ (d - 1 - k)))
    calc (d + 1) * G^[4] g + (d - 1 - k) * ((d + 1) * G^[4] g) ≤ G^[5] g + d * G^[5] g :=
          add_le_add h₅ (Nat.mul_le_mul (by omega) h₅)
      _ = (d + 1) * G^[5] g := by ring
      _ ≤ G^[6] g := h₆
  obtain ⟨W, hW⟩ : ∃ W : Polynomial (MvPolynomial (γ ⊕ Fin X.s) ℤ),
      W = Polynomial.X ^ d - ∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ) := ⟨_, rfl⟩
  have h_step_35340 : W.Monic := hW ▸ Polynomial.monic_X_pow_sub (Polynomial.degree_sum_fin_lt f)
  have h_step_16 : W.degree = d := by
    rw [hW, Polynomial.degree_sub_eq_left_of_degree_lt
      (by rw [Polynomial.degree_X_pow]; exact Polynomial.degree_sum_fin_lt f),
      Polynomial.degree_X_pow]
  have h_step_39649 : AuxNs4315 (G^[6] g) W :=
    hW ▸ poly_sum_of_mvpoly_lem_4 f (h_step_16775.trans ((aux_sym_5024 g (by norm_num)))) hf
  have aux_sym_5102 : mvpolyPolyEvalDef_14 c X.T ϑ W = 0 := by
    simp only [mvpolyPolyEvalDef_14, hW, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
      Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C]
    rw [sub_eq_zero, aux_sym_4395, mul_pow, h_step_31253, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : aeval v q₀ ^ d = aeval v q₀ ^ (d - 1 - k) * aeval v q₀ * aeval v q₀ ^ (k : ℕ) := by
      rw [← pow_succ, ← pow_add]
      congr 1
      omega
    change _ = aeval v (f k) * _
    rw [h_step_21895, map_mul, map_pow, ← h_step_25711 k, mul_pow, hk]
    ring
  have hbL : (aeval v q₀)⁻¹ ∈ gen v := inv_mem (intermediate_field_mem_of_mvpoly_lem c X.T q₀)
  have htop : IntermediateField.adjoin (gen v) {ϑ} = ⊤ := by
    rw [eq_top_iff, ← h_step_27987, IntermediateField.adjoin_simple_le_iff]
    have h_step_21663 : h_step_41793 = algebraMap (gen v) X.K ⟨_, hbL⟩ * ϑ := by
      change h_step_41793 = (aeval v q₀)⁻¹ * ϑ
      rw [aux_sym_4395, ← mul_assoc, inv_mul_cancel₀ h_step_38578, one_mul]
    rw [h_step_21663]
    exact mul_mem (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.mem_adjoin_simple_self _ ϑ)
  have hint : IsIntegral (gen v) ϑ := IsIntegral.of_finite (gen v) ϑ
  have aux_sym_8921 : (minpoly (gen v) ϑ).natDegree = d := by
    rw [← hd, ← IntermediateField.adjoin.finrank hint, ← IntermediateField.adjoin.finrank h_step_28397,
      htop, h_step_27987]
  have h_step_31189 : W.degree = (minpoly (gen v) ϑ).degree := by
    rw [h_step_16, Polynomial.degree_eq_natDegree (minpoly.ne_zero hint), aux_sym_8921]
  have aux_sym_2099 : AuxNs6735.mvpolyPolyCoeffDef c X.T ϑ W := by
    intro p hp h_step_13852 k
    have aux_sym_7039 : p.map (aux_sym_636 c X.T) ∈ Polynomial.lifts (algebraMap (gen v) X.K) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      rw [Polynomial.coeff_map]
      exact ⟨⟨_, intermediate_field_mem_of_mvpoly_lem c X.T _⟩, rfl⟩
    obtain ⟨aux_sym_1102, hpL⟩ := (Polynomial.mem_lifts _).1 aux_sym_7039
    rw [← Polynomial.coeff_map, ← hpL]
    by_cases h0 : aux_sym_1102 = 0
    · rw [h0, Polynomial.map_zero, Polynomial.coeff_zero]
    · exfalso
      have h_step_6557 : Polynomial.aeval ϑ aux_sym_1102 = 0 := by
        rw [Polynomial.aeval_def, ← Polynomial.eval_map, hpL, ← eval_eq_of_mvpoly_poly_lem_6, h_step_13852]
      have hle' := minpoly.degree_le_of_ne_zero (gen v) ϑ h0 h_step_6557
      have h1 : aux_sym_1102.degree ≤ p.degree := by
        rw [← Polynomial.degree_map aux_sym_1102 (algebraMap (gen v) X.K), hpL]
        exact Polynomial.degree_map_le
      exact lt_irrefl _ (hle'.trans_lt (h1.trans_lt (hp.trans_eq h_step_31189)))
  have aux_sym_2511 : mvpolyPolyEvalDef_14 c X.T ϑ (Polynomial.derivative W) ≠ 0 := by
    intro aux_sym_2511
    have hpos : 0 < W.natDegree := by
      rcases Nat.eq_zero_or_pos W.natDegree with h | h
      · exfalso
        rw [Polynomial.eq_one_of_monic_natDegree_zero h_step_35340 h, eval_eq_of_mvpoly_poly_lem_6,
          Polynomial.map_one, Polynomial.eval_one] at aux_sym_5102
        exact one_ne_zero aux_sym_5102
      · exact h
    have h := aux_sym_2099 _ (Polynomial.degree_derivative_lt h_step_35340.ne_zero) aux_sym_2511 (W.natDegree - 1)
    rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hpos, h_step_35340.coeff_natDegree, map_mul,
      map_one, one_mul, map_add, map_natCast, map_one] at h
    exact (Nat.cast_add_one_ne_zero (W.natDegree - 1)) h
  have h_step_5845 : aux_sym_9536 (G^[7] g) y ϑ := by
    have hb : aux_sym_9536 (G^[6] g) y (aeval v q₀) :=
      aeval_of_mvpoly_lem_77 h_step_50180 E v (fun i => aux_sym_10705 (hgk 5) (h_step_8084 i)) (aux_sym_6714 h₅ hq₀)
    rw [aux_sym_4395]
    exact (h_step_32240 E (G^[6] g) _ _ hb (aux_sym_10705 (aux_sym_5024 (i := 1) g (by norm_num)) h_step_46397)).2.1
  have h_step_55778 : d ≤ G^[7] g := h_step_16775.trans (aux_sym_5024 g (by norm_num))
  have aux_sym_5406 : ∀ j < d, aux_sym_9536 (G^[8] g) y (ϑ ^ j) := fun j hj =>
    aux_lem_31385 h_step_50180 E h_step_5845 (hj.le.trans h_step_55778)
  refine ⟨ϑ, W, aux_sym_10705 (hle 7 (by norm_num) g) h_step_5845,
    of_mvpoly_poly_lem_7 (hle 6 (by norm_num) g) h_step_39649, h_step_35340, aux_sym_5102, aux_sym_2511, aux_sym_2099, ?_⟩
  intro g' hg' x hx
  have hgg : ∀ k, G^[k] g ≤ G^[k] g' := fun k => aux_le_lem_5421 hG le_rfl hg'
  have h_step_16679 : ∀ k, g' ≤ G^[k] g' := fun k => aux_le_lem_8254 hG k g'
  have h_step_18577 : d ≤ G^[8] g' := h_step_55778.trans ((aux_sym_5024 g (by norm_num)).trans (hgg 8))
  obtain ⟨e, he, h_step_584⟩ := h_step_53547 E (G^[8] g') (γ ⊕ Fin X.s) (Fin d) v
    (fun j : Fin d => ϑ ^ (j : ℕ)) x
    (h_step_16778 _ (hg'.trans (h_step_16679 8)))
    ⟨by change Fintype.card τ ≤ _; have := h_step_16679 8; omega, by rw [Fintype.card_fin]; exact h_step_18577,
      fun j => aux_sym_10705 (hgg 8) (aux_sym_5406 j j.2)⟩
    (aux_sym_10705 (h_step_16679 8) hx) (submodule_mem_of_intermediate_field_lem hint htop aux_sym_8921.le x)
  have hquot : ∀ j, AuxNs6360 (G^[10] g') v (e j) := fun j =>
    h_step_20468 E (G^[9] g') _ v (e j) (h_step_16778 _ (hg'.trans (h_step_16679 9))) (he j).2 (he j).1
  obtain ⟨q, N', hq, hN', h_step_4304, h_step_17831⟩ := aux_lem_13370 v e hquot
  have h_step_13930 : d ≤ G^[10] g' := h_step_18577.trans (aux_sym_5024 g' (by norm_num))
  have h₁₁ : (d + 1) * G^[10] g' ≤ G^[11] g' :=
    (aux_le_lem_6850 hG h_step_13930).trans_eq (Function.iterate_succ_apply' G 10 g').symm
  refine ⟨q, ∑ k : Fin d, Polynomial.C (N' k) * Polynomial.X ^ (k : ℕ),
    aux_sym_6714 (h₁₁.trans (hle 11 (by norm_num) g')) hq,
    of_mvpoly_poly_lem_7 (hle 11 (by norm_num) g')
      (poly_sum_of_mvpoly_lem N' (h_step_13930.trans (aux_sym_5024 g' (by norm_num))) fun k => aux_sym_6714 h₁₁ (hN' k)),
    h_step_4304, ?_⟩
  rw [h_step_584, Finset.mul_sum]
  simp only [mvpolyPolyEvalDef_14, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_X_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc]
  exact congrArg (· * ϑ ^ (k : ℕ)) (h_step_17831 k)

end aux_sym_5167.V.aux_sym_7037.Field
