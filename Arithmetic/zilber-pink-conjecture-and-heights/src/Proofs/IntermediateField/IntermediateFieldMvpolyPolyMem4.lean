import Proofs.IntermediateField.IntermediateFieldMvpolyPoly19
import Proofs.IntermediateField.IntermediateFieldValuationDerivationEq

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_6091.aux_sym_5369
open aux_sym_9078.aux_sym_3096 MvPolynomial Filter Topology

theorem prod_mem_lem_28 {σ ι : Type} (s : Finset ι) {f : ι → MvPolynomial σ ℤ} {D : ℕ} {B : ℝ} (h : ∀ i, aux_sym_4958 (f i) D B) :
    aux_sym_4958 (∏ i ∈ s, f i) (s.card * D) (B ^ s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_sym_4958.aux_sym_62
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_mul, one_mul, add_comm, pow_succ']
    exact (h a).mul ih

def aux_sym_2492 (n : ℕ) : MvPolynomial (Fin (n + 1)) ℤ →+* MvPolynomial (Option (Fin n)) ℂ :=
  (MvPolynomial.map (Int.castRingHom ℂ)).comp (rename (finSuccEquiv n)).toRingHom
theorem aux_injective_lem_178 (n : ℕ) : Function.Injective (aux_sym_2492 n) :=
  (map_injective _ Int.cast_injective).comp (rename_injective _ (finSuccEquiv n).injective)
theorem eval_eq_of_complex_lem_13 {n : ℕ} (t : Fin (n + 1) → ℂ) : (eval (aux_sym_4323 t)).comp (aux_sym_2492 n) = aux_sym_1037 t :=
  ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [aux_sym_2492, aux_sym_4323]

theorem aux_sym_2835 (aux_sym_838 : aux_sym_3096.aux_sym_7320) (h3 : aux_sym_3096.aux_sym_5587) (aux_sym_8326 : aux_sym_3096.auxDef_11107) : auxDef_8563 := by
  intro n q
  refine ⟨q + 4, ?_⟩
  intro L _ _ _ T hT κ _ b N e Y hq hY h
  classical
  have := hT.isAlgebraic_field
  have one : (1 : ℝ) ≤ 2 ^ Y := one_le_pow₀ one_le_two
  let s : κ → MvPolynomial (Fin (n + 1)) ℤ := fun k => (N k : MvPolynomial (Fin (n + 1)) ℤ) * X 0 ^ e k
  have aux_sym_6248 : ∀ {F : Type} [Field F] (t : Fin (n + 1) → F) k, aux_sym_1037 t (s k) = N k * t 0 ^ e k := fun t k => by simp [s]
  have s0 : ∀ k, s k ≠ 0 := fun k => mul_ne_zero (Nat.cast_ne_zero.2 (h k).1.ne') (pow_ne_zero _ (X_ne_zero _))
  have aux_sym_9204 : ∀ k, (N k * T 0 ^ e k : L) ∈ AuxNs187 T := fun k => mul_mem (natCast_mem _ _) (pow_mem (aux_sym_2301 T 0) _)
  set u : κ → L := fun k => N k * T 0 ^ e k * b k with hu
  have du : ∀ k, aux_sym_3096.aux_sym_377 T (u k) ≤ Y := fun k => by
    refine le_trans ?_ (h k).2.2
    unfold aux_sym_3096.aux_sym_377
    have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := AuxNs187 T) (b k))
    rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral _),
      ← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral _)]
    exact IntermediateField.finrank_le_of_le_right (IntermediateField.adjoin_simple_le_iff.2
      (mul_mem ((IntermediateField.adjoin (AuxNs187 T) {b k}).algebraMap_mem ⟨_, aux_sym_9204 k⟩)
         (IntermediateField.mem_adjoin_simple_self _ _)))
  choose p pm pd aux_sym_9551 _ using fun k => h3 _ L T hT (u k) (h k).2.1.1
  choose Δ h_step_1397 h_step_34909 h_step_24506 h_step_40928 using fun k => (aux_sym_8326 _ L T hT (u k) Y _ one (h k).2.1).2
  obtain ⟨a₀, J, h_step_38518, aux_sym_5952⟩ := (aux_sym_838 _ (∏ k, Δ k) 0 0 0).2.2 (Finset.prod_ne_zero_iff.2 fun k _ => h_step_1397 k)
  have aux_sym_9461 : J ≠ 0 := fun h => aux_sym_5952 (h ▸ dvd_zero _)
  have h_step_12804 : ∀ k, Δ k ∣ X 0 ^ a₀ * J := fun k => h_step_38518 ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
  let a := a₀ + ∑ k, e k * (Y + 1)
  have aux_sym_10896 : ∀ k, e k * (Y + 1) + a₀ ≤ a := fun k => by
    have := Finset.single_le_sum (f := fun k => e k * (Y + 1)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    omega
  have sd : ∀ k, aux_sym_2492 n (s k) ∣ aux_sym_2492 n (X 0) ^ e k := fun k => by
    have : IsUnit (aux_sym_2492 n (N k)) := by
      rw [map_natCast, ← map_natCast (C : ℂ →+* _)]
      exact (IsUnit.mk0 _ (Nat.cast_ne_zero.2 (h k).1.ne')).map _
    simp only [s]
    rw [map_mul, map_pow, this.mul_left_dvd]
  have aux_sym_7269 : ∀ k i, i ≤ Y + 1 → aux_sym_2492 n (s k) ^ i * aux_sym_2492 n (Δ k) ∣ aux_sym_2492 n (X 0 * J) ^ (a + 1) := fun k i hi => by
    refine (mul_dvd_mul (pow_dvd_pow_of_dvd (sd k) i) (map_dvd _ (h_step_12804 k))).trans ?_
    rw [map_mul, map_mul, map_pow, ← pow_mul, ← mul_assoc, ← pow_add, mul_pow]
    refine mul_dvd_mul (pow_dvd_pow _ ?_) (dvd_pow_self _ (by omega))
    have := Nat.mul_le_mul_left (e k) hi
    have := aux_sym_10896 k
    omega
  have fs : ∀ k, aux_sym_2492 n (s k) ≠ 0 := fun k => (map_ne_zero_iff _ (aux_injective_lem_178 n)).2 (s0 k)
  have nd : ∀ k, (Polynomial.C (aux_sym_2492 n (s k)) * Polynomial.X).natDegree = 1 := fun k =>
    Polynomial.natDegree_C_mul_X _ (fs k)
  let aux_sym_8124 : MvPolynomial (Fin (n + 1)) ℤ →+* aux_sym_4464 T := (aux_sym_1037 T).codRestrict _ (aux_sym_8037 _ (aux_sym_1568 T))
  have ev : ∀ k (x : aux_sym_4464 T), ((((p k).map aux_sym_8124).eval x : aux_sym_4464 T) : L) = Polynomial.aeval (x : L) (minpoly (AuxNs187 T) (u k)) ∧
      (((Polynomial.derivative ((p k).map aux_sym_8124)).eval x : aux_sym_4464 T) : L) =
        Polynomial.aeval (x : L) (Polynomial.derivative (minpoly (AuxNs187 T) (u k))) := fun k x => by
    rw [← Polynomial.eval_map_algebraMap, ← Polynomial.eval_map_algebraMap, ← Polynomial.derivative_map, ← aux_sym_9551,
      Polynomial.derivative_map, Polynomial.derivative_map]
    simp only [Polynomial.eval_map]
    exact ⟨Polynomial.hom_eval₂ _ aux_sym_8124 (aux_sym_4464 T).subtype x, Polynomial.hom_eval₂ _ aux_sym_8124 (aux_sym_4464 T).subtype x⟩
  have aux_sym_638 : ∀ k, ((p k).map aux_sym_8124).eval ⟨u k, (h k).2.1.aux_sym_6480⟩ = 0 := fun k =>
    Subtype.ext ((ev k _).1.trans (minpoly.aeval _ _))
  refine ⟨J, a, ⟨fun k => ((p k).map (aux_sym_2492 n)).comp (Polynomial.C (aux_sym_2492 n (s k)) * Polynomial.X),
    aux_sym_2492 n (X 0 * J) ^ (a + 1), pow_ne_zero _ ((map_ne_zero_iff _ (aux_injective_lem_178 n)).2 (mul_ne_zero (X_ne_zero _) aux_sym_9461)),
    fun k => ?_, fun k => ?_⟩, aux_sym_5952, ?_, rfl, fun k => ?_, fun φ k y hy => ?_, fun g k hg => ?_⟩
  · rw [Polynomial.leadingCoeff_comp (by rw [nd]; exact one_ne_zero), ((pm k).map _).leadingCoeff, one_mul,
      Polynomial.leadingCoeff_C_mul_X, (pm k).natDegree_map, pd]
    exact (Dvd.intro _ rfl).trans (aux_sym_7269 k _ ((du k).trans (Nat.le_succ _)))
  · obtain ⟨A, B, hAB⟩ := h_step_40928 k (p k) (aux_sym_9551 k)
    obtain ⟨c, hc⟩ := aux_sym_7269 k 1 (by omega)
    have := congrArg (fun r => (r.map (aux_sym_2492 n)).comp (Polynomial.C (aux_sym_2492 n (s k)) * Polynomial.X)) hAB
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.add_comp, Polynomial.mul_comp,
      Polynomial.C_comp] at this
    refine ⟨Polynomial.C c * Polynomial.C (aux_sym_2492 n (s k)) * (A.map (aux_sym_2492 n)).comp (Polynomial.C (aux_sym_2492 n (s k)) * Polynomial.X),
      Polynomial.C c * (B.map (aux_sym_2492 n)).comp (Polynomial.C (aux_sym_2492 n (s k)) * Polynomial.X), ?_⟩
    rw [Polynomial.derivative_comp, Polynomial.derivative_C_mul_X, Polynomial.derivative_map, hc, pow_one,
      Polynomial.C_mul, Polynomial.C_mul, ← this]
    ring
  · have aux_sym_8407 : ∀ k, aux_sym_4958 (Δ k) (Y ^ 4) (2 ^ Y ^ 4) := fun k => by
      have d2 : aux_sym_3096.aux_sym_377 T (u k) ^ 2 ≤ Y ^ 2 := Nat.pow_le_pow_left (du k) 2
      have y2 : Y + 1 ≤ Y ^ 2 := by nlinarith
      have := Nat.mul_le_mul y2 d2
      refine (h_step_34909 k).mono (by nlinarith) ?_
      rw [← pow_succ', ← pow_mul]
      exact pow_le_pow_right₀ one_le_two (by nlinarith)
    have aux_sym_6691 : Fintype.card κ * Y ^ 4 ≤ Y ^ (q + 4) := by
      rw [pow_add]
      exact Nat.mul_le_mul_right _ (hq.trans (Nat.lt_pow_self (by omega)).le)
    refine (aux_sym_838 _ J _ _ 0).2.1 a₀ (h_step_38518 ▸ (prod_mem_lem_28 Finset.univ aux_sym_8407).mono aux_sym_6691 ?_)
    rw [← pow_mul, mul_comm]
    exact pow_le_pow_right₀ one_le_two aux_sym_6691
  · simp only []
    rw [Polynomial.natDegree_comp, nd, mul_one, (pm k).natDegree_map, pd]; exact du k
  · have e1 : φ.comp aux_sym_8124 = aux_sym_1037 fun i => val φ (T i) := ringHom_ext' (RingHom.ext_int _ _) fun i => by
      rw [aeval_eq_of_mvpoly_lem_140, aeval_X, aux_lem_9595 φ (aux_sym_1568 T i)]; exact congrArg φ (Subtype.ext (aeval_X (R := ℤ) T i))
    have e2 := congrArg φ (aux_sym_638 k)
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, e1, ← aux_lem_9595 φ (h k).2.1.aux_sym_6480, ← hy, map_zero] at e2
    have aux_sym_7858 : eval (aux_sym_4323 fun i => val φ (T i)) (aux_sym_2492 n (s k)) = N k * val φ (T 0) ^ e k :=
      (RingHom.congr_fun (eval_eq_of_complex_lem_13 _) _).trans (aux_sym_6248 _ k)
    simp only [aux_sym_5475.aux_sym_7206, Polynomial.map_comp, Polynomial.eval_comp, Polynomial.map_map, eval_eq_of_complex_lem_13, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, aux_sym_7858]
    rwa [Polynomial.eval_map]
  · have aux_sym_1756 : g (u k) ∈ aux_sym_4464 T := mem_of_ring_hom_lem_7 (g : L →+* L) (eq_of_alg_hom_lem_170 g) (h k).2.1.aux_sym_6480
    have aux_sym_9835 : g (u k) - u k = (g (b k) - b k) * (N k * T 0 ^ e k) := by
      simp only [hu, map_mul, map_natCast, map_pow, eq_of_alg_hom_lem_170]; ring
    have aux_sym_6713 : g (u k) - u k ≠ 0 := by
      rw [aux_sym_9835, ← aux_sym_6248]; exact mul_ne_zero (sub_ne_zero.2 hg) ((aux_lem_1971 hT.1).aux_sym_82 (s0 k))
    obtain ⟨c, hc⟩ := ((p k).map aux_sym_8124).binomExpansion ⟨u k, (h k).2.1.aux_sym_6480⟩ (⟨_, aux_sym_1756⟩ - ⟨u k, (h k).2.1.aux_sym_6480⟩)
    rw [add_sub_cancel, aux_sym_638] at hc
    have hc' := congrArg Subtype.val hc
    push_cast at hc'
    rw [(ev k _).1, (ev k _).2, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero] at hc'
    have aux_sym_3724 : aux_sym_3096.aux_sym_3635 T (u k) = -(c * (g (u k) - u k)) :=
      mul_right_cancel₀ aux_sym_6713 (by unfold aux_sym_3096.aux_sym_3635; linear_combination -hc')
    obtain ⟨b', hb', aux_sym_8738⟩ := h_step_24506 k
    obtain ⟨r, hr⟩ := h_step_12804 k
    have aux_sym_755 := congrArg (aux_sym_1037 T) hr
    simp only [map_mul, map_pow, aeval_eq_of_mvpoly_lem_140, aeval_X] at aux_sym_755
    refine ⟨-(aux_sym_1037 T (s k * r * X 0 * J ^ a₀) * c * b'), neg_mem (mul_mem (mul_mem (aux_sym_8037 _ (aux_sym_1568 T) _) c.2) hb'.aux_sym_6480),
      a₀ + 1, ?_⟩
    rw [aux_sym_3724, aux_sym_9835] at aux_sym_8738
    simp only [map_mul, map_pow, aux_sym_6248]
    simp only [aeval_eq_of_mvpoly_lem_140, aeval_X]
    linear_combination (aeval T r * T 0 * aeval T J ^ a₀) * aux_sym_8738 - (T 0 * aeval T J ^ a₀) * aux_sym_755

end aux_sym_9078.aux_sym_6091.aux_sym_5369
