import Proofs.Galois.GaloisIntermediateFieldNumberFieldEq34
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq11
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation3
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyIff

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_2594.I
open NumberField aux_sym_2832.aux_sym_7288
variable {κ κ' : Type} [Fintype κ] [Fintype κ']

section
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) (x : κ → ℂ) (y : κ' → ℂ)

theorem aux_le_lem_4264 (i) : ν (x i) ≤ aux_sym_225 ν x := Finset.le_sup (f := fun i => ν (x i)) (Finset.mem_univ i)
theorem aux_lem_18451 {ν : ℂ →*₀ Γ} {x : κ → ℂ} {b} (h : ∀ i, ν (x i) ≤ b) : aux_sym_225 ν x ≤ b := Finset.sup_le fun i _ => h i
theorem aux_lem_15822 [Nonempty κ] : ∃ i, aux_sym_225 ν x = ν (x i) :=
  (Finset.exists_mem_eq_sup _ Finset.univ_nonempty _).imp fun _ h => h.2

theorem aux_lem_15299 [Nonempty κ] [Nonempty κ'] : aux_sym_225 ν (fun p : κ × κ' => x p.1 * y p.2) = aux_sym_225 ν x * aux_sym_225 ν y := by
  obtain ⟨i, hi⟩ := aux_lem_15822 ν x
  obtain ⟨j, hj⟩ := aux_lem_15822 ν y
  exact (aux_lem_18451 fun p => (map_mul ν _ _).trans_le (mul_le_mul' (aux_le_lem_4264 ν x _) (aux_le_lem_4264 ν y _))).antisymm
    (by rw [hi, hj, ← map_mul]; exact aux_le_lem_4264 ν (fun p : κ × κ' => x p.1 * y p.2) (i, j))

theorem aux_lem_21317 [Nonempty κ] (n : ℕ) : aux_sym_225 ν (x ^ n) = aux_sym_225 ν x ^ n := by
  obtain ⟨i, hi⟩ := aux_lem_15822 ν x
  exact (aux_lem_18451 fun p => (map_pow ν _ _).trans_le (pow_le_pow_left' (aux_le_lem_4264 ν x _) n)).antisymm
    (by rw [hi, ← map_pow]; exact aux_le_lem_4264 ν (x ^ n) i)

theorem aux_eq_lem_9953 [Nonempty κ] (s : ℂ) : aux_sym_225 ν (s • x) = ν s * aux_sym_225 ν x := by
  obtain ⟨i, hi⟩ := aux_lem_15822 ν x
  exact (aux_lem_18451 fun p => (map_mul ν _ _).trans_le (mul_le_mul' le_rfl (aux_le_lem_4264 ν x _))).antisymm
    (by rw [hi, ← map_mul]; exact aux_le_lem_4264 ν (s • x) i)

end

theorem le_of_complex_lem_2 {x : κ → ℂ} {y : κ' → ℂ} {e} (h : Le e x y) (O : ValuationSubring ℂ) {b}
    (hy : ∀ j, O.valuation (y j) ≤ b) (i) : O.valuation (x i) ≤ b := by
  have := h _ O.valuation.toMonoidWithZeroHom 1 ⟨le_rfl, fun a b => (O.valuation.map_add a b).trans_eq (one_mul _).symm⟩
  rw [one_pow, one_mul] at this
  exact ((aux_le_lem_4264 _ x i).trans this).trans (aux_lem_18451 hy)

theorem of_complex_lem_934 {x : κ → ℂ} {y : κ' → ℂ} {e} (h : Le e x y) (hy : aux_sym_1701 y) : aux_sym_1701 x := fun i =>
  (isIntegral_trans (A := algebraicClosure ℚ ℂ) _ ((aux_sym_9078.aux_sym_3096.aux_sym_10118 (algebraMap (algebraicClosure ℚ ℂ) ℂ)).2 fun O hO =>
    (O.valuation_le_one_iff _).1 (le_of_complex_lem_2 h O (fun j => (O.valuation_le_one_iff _).2
      (hO ⟨_, mem_algebraicClosure_iff.2 (hy j)⟩)) i))).isAlgebraic

theorem aux_sym_4696 {x : κ → ℂ} {y : κ' → ℂ} (hx : aux_sym_1701 x) (hy : aux_sym_1701 y) : ∃ (K : AuxStruct297) (_ : NumberField K) (a : κ → K) (b : κ' → K),
    (x = fun i => (a i : ℂ)) ∧ y = fun i => (b i : ℂ) := by
  have := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := Set.range (Sum.elim x y))
    (Set.forall_mem_range.2 (Sum.forall.2 ⟨fun i => (hx i).isIntegral, fun i => (hy i).isIntegral⟩))
  exact ⟨IntermediateField.adjoin ℚ (Set.range (Sum.elim x y)), ⟨⟩,
    fun i => ⟨x i, IntermediateField.subset_adjoin _ _ ⟨.inl i, rfl⟩⟩,
    fun i => ⟨y i, IntermediateField.subset_adjoin _ _ ⟨.inr i, rfl⟩⟩, rfl, rfl⟩

theorem aux_sym_4184 {K : AuxStruct297} [NumberField K] {a : κ → K} {x : κ → ℂ} {s : ℂ} (s0 : s ≠ 0) (x0 : x ≠ 0)
    (e : s • x = fun i => (a i : ℂ)) : a ≠ 0 ∧ aux_sym_6296 x (Height.logHeight a / Module.finrank ℚ K) :=
  have : a ≠ 0 := fun h => smul_ne_zero s0 x0 (by rw [e, h]; rfl)
  ⟨this, K, ‹_›, a, s⁻¹, inv_ne_zero s0, this, fun i => (eq_inv_mul_iff_mul_eq₀ s0).2 (congrFun e i),
    (div_mul_cancel₀ _ (Nat.cast_ne_zero.2 Module.finrank_pos.ne')).symm⟩

theorem aux_lem_12969 {K : Type} [Field K] [NumberField K] {a : κ → K} (h : a ≠ 0) :
    (fun v : FinitePlace K => ⨆ i, v (a i)).HasFiniteMulSupport := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have : Nonempty κ := ⟨i⟩
  refine (Set.finite_iUnion fun j : {j // a j ≠ 0} => FinitePlace.hasFiniteMulSupport j.2).subset fun v aux_sym_6589 =>
    by_contra fun n => aux_sym_6589 ?_
  replace n : ∀ j, a j ≠ 0 → v (a j) = 1 := fun j h => by_contra fun m => n (Set.mem_iUnion.2 ⟨⟨j, h⟩, m⟩)
  exact (ciSup_le fun j => (eq_or_ne (a j) 0).elim (fun h => by simp [h]) fun h => (n j h).le).antisymm
    (Finite.le_ciSup_of_le i (n i hi).ge)

theorem aux_le_lem_7029 (c1 : aux_sym_2859.AuxNs335) {K : AuxStruct297} [NumberField K] {a : κ → K} {b : κ' → K} {e} (a0 : a ≠ 0) (aux_sym_3389 : b ≠ 0)
    (h : Le e (fun i => (a i : ℂ)) fun i => (b i : ℂ)) :
    Height.logHeight a ≤ Height.logHeight b + e * Module.finrank ℚ K := by
  obtain ⟨j₀, hj⟩ := Function.ne_iff.1 aux_sym_3389
  have : Nonempty κ := (Function.ne_iff.1 a0).nonempty
  have : Nonempty κ' := ⟨j₀⟩
  rw [Height.logHeight_eq_log_mulHeight, Real.log_le_iff_le_exp (Height.mulHeight_pos _), Real.exp_add,
    Height.logHeight_eq_log_mulHeight, Real.exp_log (Height.mulHeight_pos _), mulHeight_eq a0, mulHeight_eq aux_sym_3389,
    mul_comm (e : ℝ), Real.exp_nat_mul, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum, mul_right_comm,
    ← Finset.prod_mul_distrib]
  have p : ∀ v : InfinitePlace K, 0 ≤ ⨆ i, v (a i) := fun v => Real.iSup_nonneg fun i => apply_nonneg v _
  have p' : ∀ v : FinitePlace K, 0 ≤ ⨆ i, v (a i) := fun v => Real.iSup_nonneg fun i => apply_nonneg v _
  have := Finset.prod_le_prod₀ (s := Finset.univ) (fun v _ => pow_nonneg (p v) v.mult)
    (g := fun v => (⨆ i, v (b i)) ^ v.mult * Real.exp e ^ v.mult) fun v _ => by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (p v) (ciSup_le fun i => ?_) _
      obtain ⟨σ, hσ⟩ := aux_sym_2859.ring_hom_complex_eq_of_intermediate_field_lem c1 K v.embedding.toRatAlgHom
      have k : ∀ z : K, (nnnormHom.comp σ.toRingHom.toMonoidWithZeroHom z : ℝ) = v z := fun z =>
        (congrArg norm (hσ z)).trans (v.norm_embedding_eq z)
      obtain ⟨j, e1⟩ := aux_lem_15822 (nnnormHom.comp σ.toRingHom.toMonoidWithZeroHom) fun i => (b i : ℂ)
      have := NNReal.coe_le_coe.2 ((aux_le_lem_4264 _ _ i).trans (h _ (nnnormHom.comp σ.toRingHom.toMonoidWithZeroHom) 2 ⟨one_le_two,
        fun x y => ((congrArg nnnorm (map_add σ x y)).trans_le (nnnorm_add_le _ _)).trans
          ((add_le_add (le_max_left _ _) (le_max_right _ _)).trans_eq (two_mul _).symm)⟩))
      rw [e1, NNReal.coe_mul, k, k, mul_comm, NNReal.coe_pow, NNReal.coe_ofNat] at this
      refine this.trans (mul_le_mul (Finite.le_ciSup (fun i => v (b i)) j) ?_ (by positivity)
        (Real.iSup_nonneg fun i => apply_nonneg v _))
      rw [← Real.exp_one_pow]
      exact pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp 1]) _
  refine mul_le_mul this (finprod_le_finprod₀ (aux_lem_12969 a0) p' (aux_lem_12969 aux_sym_3389) fun v => ciSup_le fun i => ?_)
    (finprod_nonneg p') ((Finset.prod_nonneg fun v _ => pow_nonneg (p v) _).trans this)
  obtain ⟨O, hO⟩ := aux_sym_9078.aux_sym_6397.comap_eq_of_ring_hom_lem_3 (algebraMap K ℂ)
    { carrier := {z | v z ≤ 1}
      mul_mem' := fun {x y} hx hy => (map_mul v x y).trans_le (mul_le_one₀ hx (apply_nonneg v _) hy)
      one_mem' := (map_one v).le
      add_mem' := fun {x y} hx hy => (v.add_le x y).trans (max_le hx hy)
      zero_mem' := (map_zero v).trans_le zero_le_one
      neg_mem' := fun {x} hx => (v.1.map_neg x).trans_le hx
      mem_or_inv_mem' := fun x => (le_total (v x) 1).imp_right fun h => (map_inv₀ v x).trans_le (inv_le_one_of_one_le₀ h) }
  obtain ⟨j, -, hm⟩ := Finset.exists_max_image Finset.univ (fun j => v (b j)) Finset.univ_nonempty
  have q := (v.1.pos hj).trans_le (hm j₀ (Finset.mem_univ _))
  have k : ∀ z : K, O.valuation z ≤ O.valuation (b j) ↔ v z ≤ v (b j) := fun z => by
    rw [← div_le_one₀ q, ← map_div₀, ← div_le_one₀ ((Valuation.pos_iff _).2
      (ZeroMemClass.coe_eq_zero.not.2 (v.1.pos_iff.1 q))), ← map_div₀, O.valuation_le_one_iff]
    exact SetLike.ext_iff.1 hO (z / b j)
  exact ((k _).1 (le_of_complex_lem_2 h O (fun l => (k _).2 (hm l (Finset.mem_univ _))) i)).trans
    (Finite.le_ciSup (fun i => v (b i)) j)

theorem aux_decl_69 (c1 : aux_sym_2859.AuxNs335) (h0 : auxDef_6) : AuxNs474 := by
  have q : ∀ {κ : Type} [Fintype κ] {v : κ → ℂ} {t}, aux_sym_6296 v t → complexDef_631 v = t := fun h => ((h0.1 _ _).1 _ h).1
  refine ⟨fun κ κ' _ _ x y e h => ⟨of_complex_lem_934 h, fun hy x0 => ?_⟩, fun κ _ x ⟨t, hx⟩ => ?_, fun κ κ' _ _ x y hx hy => ?_⟩
  · obtain ⟨aux_sym_3129, s, s0, hs⟩ := complex_ne_zero_lem_8 hy
    have : Nonempty κ := (Function.ne_iff.1 x0).nonempty
    have : Nonempty κ' := (Function.ne_iff.1 aux_sym_3129).nonempty
    replace h : Le e (s • x) (s • y) := fun Γ _ ν t p => by
      rw [aux_eq_lem_9953, aux_eq_lem_9953, mul_left_comm]
      exact mul_le_mul' le_rfl (h Γ ν t p)
    obtain ⟨K, _, a, b, e1, e2⟩ := aux_sym_4696 (of_complex_lem_934 h hs) hs
    obtain ⟨a0, ha⟩ := aux_sym_4184 s0 x0 e1
    obtain ⟨aux_sym_3389, hb⟩ := aux_sym_4184 s0 aux_sym_3129 e2
    have d : (0 : ℝ) < Module.finrank ℚ K := Nat.cast_pos.2 Module.finrank_pos
    refine ⟨⟨_, ha⟩, ?_⟩
    rw [q ha, q hb, div_add' _ _ _ d.ne', div_le_div_iff_of_pos_right d]
    rw [e1, e2] at h
    exact aux_le_lem_7029 c1 a0 aux_sym_3389 h
  · rw [q hx]
    obtain ⟨K, _, a, r, aux_sym_6612, a0, e, h⟩ := hx
    refine ⟨fun s s0 => (and_iff_left_of_imp q).2 ⟨K, ‹_›, a, s * r, mul_ne_zero s0 aux_sym_6612, a0, fun i => by
      rw [mul_assoc, ← e]; rfl, h⟩ |>.imp_left fun h => ⟨_, h⟩, fun n => (and_iff_left_of_imp q).2
        ⟨K, ‹_›, a ^ n, r ^ n, pow_ne_zero _ aux_sym_6612, Function.ne_iff.2 ((Function.ne_iff.1 a0).imp fun i => pow_ne_zero n),
          fun i => by rw [Pi.pow_apply, e, mul_pow]; rfl, by rw [Height.logHeight_pow, h, mul_assoc]⟩
            |>.imp_left fun h => ⟨_, h⟩⟩
  · obtain ⟨x0, s, s0, hs⟩ := complex_ne_zero_lem_8 hx
    obtain ⟨aux_sym_3129, r, aux_sym_6612, hr⟩ := complex_ne_zero_lem_8 hy
    obtain ⟨K, _, a, b, e1, e2⟩ := aux_sym_4696 hs hr
    obtain ⟨a0, ha⟩ := aux_sym_4184 s0 x0 e1
    obtain ⟨aux_sym_3389, hb⟩ := aux_sym_4184 aux_sym_6612 aux_sym_3129 e2
    obtain ⟨i, hi⟩ := Function.ne_iff.1 x0
    obtain ⟨j, hj⟩ := Function.ne_iff.1 aux_sym_3129
    have := (aux_sym_4184 (a := fun p : κ × κ' => a p.1 * b p.2) (x := fun p => x p.1 * y p.2) (mul_ne_zero s0 aux_sym_6612)
      (Function.ne_iff.2 ⟨(i, j), mul_ne_zero hi hj⟩) (funext fun p => (mul_mul_mul_comm _ _ _ _).trans
        (congrArg₂ _ (congrFun e1 p.1) (congrFun e2 p.2)))).2
    exact ⟨⟨_, this⟩, by rw [q this, q ha, q hb, Height.logHeight_fun_mul_eq a0 aux_sym_3389, add_div]⟩

end aux_sym_2832.aux_sym_2594.I
