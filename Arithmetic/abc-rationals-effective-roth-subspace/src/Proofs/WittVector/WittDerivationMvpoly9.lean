import Proofs.WittVector.WittMvpolyIdeal11
import Proofs.WittVector.WittDerivationMvpoly13

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs896
open aux_sym_5167 aux_sym_5167.V MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V.aux_sym_7037
open aux_sym_9190.AuxNs896.AuxNs4966

section Key
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
  [DecidableEq ι]

private def wittMvpolyFinsetDef (T : Finset ι) (ρ : ι → MvPolynomial ι (WittVector p K)) (x : aux_sym_3628 p ι Ω)
    (v : aux_sym_384 fun _ : ι => m + 1) : MvPolynomial (aux_sym_384 fun _ : ι => m + 1) Ω :=
  if v.1.1 ∈ T then X v - C (coeffDef_29 (m := m) x v)
  else mvpolyAlgHomFinsetDef_8 T x (auxDef_6382 (m := m) ρ v.1.1 v.1.2)

omit [Fact p.Prime] in
private theorem eval_eq_of_finset_lem_8 (T : Finset ι) (x : aux_sym_3628 p ι Ω) (q : aux_sym_8528.auxDef_4972 K
    (m + 1) ι) :
    eval (coeffDef_29 x) (mvpolyAlgHomFinsetDef_8 T x q) = ev K (fun _ : ι => m + 1) x q := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [mvpolyAlgHomFinsetDef_8, ev, MvPolynomial.algebraMap_apply]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a v ha =>
    simp only [map_mul, ha]
    congr 1
    simp only [mvpolyAlgHomFinsetDef_8, ev, aeval_X]
    split_ifs <;> simp [coeffDef_29]

omit [Fact p.Prime] in
private theorem eq_of_finset_lem_190 (T : Finset ι) (x : aux_sym_3628 p ι Ω) (u : aux_sym_384 fun _ : ι => m + 1) :
    mvpolyAlgHomFinsetDef_8 (K := K) T x (X u) = if u.1.1 ∈ T then C (coeffDef_29 x u) else X u :=
  aeval_X _ _

omit [Fact p.Prime] in
private theorem mvpoly_eq_zero_of_finset_lem (T : Finset ι) (x : aux_sym_3628 p ι Ω)
    (q : aux_sym_8528.auxDef_4972 K (m + 1) ι) {w : aux_sym_384 fun _ : ι => m + 1} (hw : w.1.1 ∈ T) :
    pderiv w (mvpolyAlgHomFinsetDef_8 T x q) = 0 := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [mvpolyAlgHomFinsetDef_8, MvPolynomial.algebraMap_apply]
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | mul_X a u ha =>
    rw [map_mul, Derivation.leibniz, ha, smul_zero, add_zero, eq_of_finset_lem_190]
    split_ifs with hu
    · simp
    · have : u ≠ w := fun h => hu (h ▸ hw)
      simp [pderiv_X, this.symm]

omit [Fact p.Prime] in
private theorem mvpoly_eq_of_finset_lem_14 (T : Finset ι) (x : aux_sym_3628 p ι Ω)
    (q : aux_sym_8528.auxDef_4972 K (m + 1) ι) {w : aux_sym_384 fun _ : ι => m + 1} (hw : w.1.1 ∉ T) :
    pderiv w (mvpolyAlgHomFinsetDef_8 T x q) = mvpolyAlgHomFinsetDef_8 T x (pderiv w q) := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [mvpolyAlgHomFinsetDef_8, MvPolynomial.algebraMap_apply]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a u ha =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, ha, map_add, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_mul, map_mul, eq_of_finset_lem_190]
    congr 1
    rw [pderiv_X]
    by_cases huw : u = w
    · subst huw
      simp [hw]
    · rw [Pi.single_eq_of_ne huw, map_zero]
      split_ifs
      · simp
      · rw [pderiv_X, Pi.single_eq_of_ne huw]

omit [DecidableEq ι] in
private theorem coeff_eq_of_witt_mvpoly_lem_3 {S : Type} [CommRing S] [Algebra K S] {y y' : aux_sym_3628 p ι S} {j : ℕ}
    (h : ∀ l, ∀ j' ≤ j, (y l).coeff j' = (y' l).coeff j') (F : MvPolynomial ι (WittVector p K)) :
    (aux_sym_8528.wittMvpolyRingHomDef p K y F).coeff j = (aux_sym_8528.wittMvpolyRingHomDef p K y' F).coeff j := by
  have key : WittVector.truncate (p := p) (j + 1) (aux_sym_8528.wittMvpolyRingHomDef p K y F) =
      WittVector.truncate (j + 1) (aux_sym_8528.wittMvpolyRingHomDef p K y' F) := by
    simp only [aux_sym_8528.wittMvpolyRingHomDef, coe_eval₂Hom]
    rw [MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_comp_left]
    congr 1
    funext l
    exact TruncatedWittVector.ext fun i => by
      simp [WittVector.coeff_truncate, h l i (Nat.lt_succ_iff.1 i.2)]
  have := congrArg (fun w => w.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1))) key
  simpa only [WittVector.coeff_truncate] using this

omit [DecidableEq ι] in
private theorem mvpoly_eq_zero_of_witt_lem (ρ : ι → MvPolynomial ι (WittVector p K)) (i : ι)
    {j : ℕ} (w : aux_sym_384 fun _ : ι => m + 1) (h : j < w.1.2) :
    pderiv w (auxDef_6382 (m := m) ρ i j) = 0 := by
  classical
  set ψ : aux_sym_8528.auxDef_4972 K (m + 1) ι →ₐ[K] aux_sym_8528.auxDef_4972 K (m + 1) ι := aeval
      fun u => if u = w then 0 else X u
  have hψ : ∀ q, pderiv w (ψ q) = 0 := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp [ψ]
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
    | mul_X a u ha =>
      rw [map_mul, Derivation.leibniz, ha, smul_zero, add_zero]
      simp only [ψ, aeval_X]
      split_ifs with hu
      · simp
      · simp [pderiv_X, Pi.single_eq_of_ne hu]
  have hfix : ψ (auxDef_6382 (m := m) ρ i j) = auxDef_6382 (m := m) ρ i j := by
    have e1 : ψ (auxDef_6382 (m := m) ρ i j) = (WittVector.map ψ.toRingHom
        (aux_sym_8528.wittMvpolyRingHomDef p K (aux_sym_3790 p (fun _ : ι => m + 1) K) (ρ i))).coeff j := by
      rw [WittVector.map_coeff]; rfl
    have e2 : WittVector.map ψ.toRingHom (aux_sym_8528.wittMvpolyRingHomDef p K (aux_sym_3790 p
        (fun _ : ι => m + 1) K) (ρ i)) =
        aux_sym_8528.wittMvpolyRingHomDef p K
            (fun l => WittVector.map ψ.toRingHom (aux_sym_3790 p (fun _ : ι => m + 1) K l))
          (ρ i) := by
      simp only [aux_sym_8528.wittMvpolyRingHomDef, coe_eval₂Hom]
      rw [MvPolynomial.eval₂_comp_left]
      congr 1
      refine RingHom.ext fun c => WittVector.ext fun n => ?_
      simp only [RingHom.comp_apply, WittVector.map_coeff]
      exact ψ.commutes _
    rw [e1, e2, auxDef_6382]
    refine coeff_eq_of_witt_mvpoly_lem_3 (fun l j' hj' => ?_) _
    rw [WittVector.map_coeff]
    simp only [aux_sym_3790, WittVector.coeff_mk]
    split_ifs with h1
    · change ψ (X _) = X _
      simp only [ψ]
      erw [aeval_X]
      rw [ite_eq_right]
      intro heq
      have := congrArg (fun v : aux_sym_384 (fun _ : ι => m + 1) => v.1.2) heq
      simp only at this
      omega
    · simp
  rw [← hfix, hψ]

private theorem mvpoly_matrix_ne_zero_of_witt_lem [CharP K p] [Fintype ι] [Fintype (aux_sym_384 fun _ : ι => m + 1)]
    [DecidableEq (aux_sym_384 fun _ : ι => m + 1)] (h_step_3627 : wittMvpolyPrimeDef_40)
    (T : Finset ι) (ρ : ι → MvPolynomial ι (WittVector p K))
    (x : aux_sym_3628 p ι Ω)
    (h_step_31211 : mvpolyFinsetAevalDef_14 T (fun i => (ρ i).map WittVector.constantCoeff) (fun l => (x l).coeff 0)) :
    (Matrix.of fun v w : aux_sym_384 (fun _ : ι => m + 1) =>
      eval (coeffDef_29 x) (pderiv w (wittMvpolyFinsetDef T ρ x v))).det ≠ 0 := by
  set M := Matrix.of fun v w : (aux_sym_384 fun _ : ι => m + 1) =>
    eval (coeffDef_29 x) (pderiv w (wittMvpolyFinsetDef T ρ x v)) with hM
  have h_step_24630 : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have hT : ∀ v w : (aux_sym_384 fun _ : ι => m + 1), v.1.1 ∈ T → M v w = if v = w then 1 else 0 := by
    intro v w aux_sym_6589
    simp [hM, wittMvpolyFinsetDef, aux_sym_6589, pderiv_X, Pi.single_apply]
  have hN : ∀ v w : (aux_sym_384 fun _ : ι => m + 1), v.1.1 ∉ T → M v w = if w.1.1 ∈ T then 0 else
      ev K (fun _ : ι => m + 1) x (pderiv w (auxDef_6382 (m := m) ρ v.1.1 v.1.2)) := by
    intro v w aux_sym_6589
    simp only [hM, Matrix.of_apply, wittMvpolyFinsetDef, ite_eq_right aux_sym_6589]
    split_ifs with hw
    · rw [mvpoly_eq_zero_of_finset_lem T x _ hw, map_zero]
    · rw [mvpoly_eq_of_finset_lem_14 T x _ hw, eval_eq_of_finset_lem_8]
  let b : (aux_sym_384 fun _ : ι => m + 1) → ℕ := fun v => 2 * (m - v.1.2) + if v.1.1 ∈ T then 1 else 0
  have h_step_21305 : ∀ v : (aux_sym_384 fun _ : ι => m + 1), v.1.2 ≤ m := fun v => Nat.lt_succ_iff.1 v.2
  have hbt : M.BlockTriangular b := by
    intro v w hvw
    by_cases aux_sym_6589 : v.1.1 ∈ T
    · rw [hT v w aux_sym_6589, ite_eq_right]
      rintro rfl
      exact lt_irrefl _ hvw
    · rw [hN v w aux_sym_6589]
      split_ifs with hw
      · rfl
      · have : v.1.2 < w.1.2 := by
          simp only [b, ite_eq_right aux_sym_6589, ite_eq_right hw] at hvw
          have := h_step_21305 v; have := h_step_21305 w
          omega
        rw [mvpoly_eq_zero_of_witt_lem ρ v.1.1 w this, map_zero]
  rw [hbt.det, Finset.prod_ne_zero_iff]
  intro k hk
  let aux_sym_1891 : Matrix {l // l ∉ T} {l // l ∉ T} Ω := Matrix.of fun i l =>
    aeval (fun l => (x l).coeff 0) (pderiv l.1 ((ρ i.1).map WittVector.constantCoeff))
  have h_step_42791 : aux_sym_1891.det ≠ 0 := by
    intro h0
    obtain ⟨u, hu, hu0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    apply hu
    have := h_step_31211.2 (fun l => if h : l ∈ T then 0 else u ⟨l, h⟩) (fun l hl => by simp [hl])
      (fun i hi => by
        have e := congrFun hu0 ⟨i, hi⟩
        simp only [Matrix.mulVec, dotProduct, aux_sym_1891, Matrix.of_apply, Pi.zero_apply] at e
        rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
        rw [Finset.sum_eq_zero (fun l _ => by simp [l.2]), zero_add, ← e]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp [l.2, mul_comm])
    funext l
    simpa [l.2] using congrFun this l.1
  obtain ⟨v₀, -, rfl⟩ := Finset.mem_image.1 hk
  have hb : ∀ v, b v = b v₀ → (v.1.1 ∈ T ↔ v₀.1.1 ∈ T) ∧ v.1.2 = v₀.1.2 := by
    intro v aux_sym_6589
    have h1 := h_step_21305 v
    have h2 := h_step_21305 v₀
    simp only [b] at aux_sym_6589
    by_cases h : v.1.1 ∈ T <;> by_cases h' : v₀.1.1 ∈ T <;> simp [h, h'] at aux_sym_6589 ⊢ <;> omega
  by_cases h₀ : v₀.1.1 ∈ T
  · have h1 : M.toSquareBlock b (b v₀) = 1 := by
      ext v w
      simp only [Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.one_apply,
        hT _ _ ((hb v.1 v.2).1.2 h₀), Subtype.ext_iff]
    rw [h1, Matrix.det_one]
    exact one_ne_zero
  · set L := v₀.1.2
    have hL : L < m + 1 := v₀.2
    have aux_sym_6589 : ∀ v : {a // b a = b v₀}, v.1.1.1 ∉ T ∧ v.1.1.2 = L := fun v =>
      ⟨fun h => h₀ ((hb v.1 v.2).1.1 h), (hb v.1 v.2).2⟩
    have hbl : ∀ l : ι, l ∉ T → b ⟨(l, L), hL⟩ = b v₀ := by
      intro l hl
      simp [b, hl, h₀, L]
    let e : {a // b a = b v₀} ≃ {l // l ∉ T} :=
      { toFun := fun v => ⟨v.1.1.1, (aux_sym_6589 v).1⟩
        invFun := fun l => ⟨⟨(l.1, L), hL⟩, hbl l.1 l.2⟩
        left_inv := fun v => Subtype.ext (Subtype.ext (Prod.ext rfl (aux_sym_6589 v).2.symm))
        right_inv := fun l => rfl }
    have : ExpChar Ω p := ExpChar.prime (Fact.out)
    have hq : M.toSquareBlock b (b v₀) = (aux_sym_1891.map (iterateFrobenius Ω p L)).submatrix e e := by
      ext v w
      simp only [Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.submatrix_apply,
        Matrix.map_apply, iterateFrobenius_def]
      rw [hN v.1 w.1 (aux_sym_6589 v).1, ite_eq_right (aux_sym_6589 w).1]
      obtain ⟨⟨⟨i, j⟩, hj⟩, hvb⟩ := v
      obtain ⟨⟨⟨l, j'⟩, hj'⟩, hwb⟩ := w
      obtain rfl : j = L := (aux_sym_6589 ⟨_, hvb⟩).2
      obtain rfl : j' = L := (aux_sym_6589 ⟨_, hwb⟩).2
      exact h_step_3627 p m K Ω ι ρ x i l _ hj
    rw [hq, Matrix.det_submatrix_equiv_self,
      show aux_sym_1891.map (iterateFrobenius Ω p L) = (iterateFrobenius Ω p L).mapMatrix aux_sym_1891 from rfl,
      ← RingHom.map_det]
    exact fun h => h_step_42791 ((iterateFrobenius Ω p L).injective (by rw [h, map_zero]))

omit [DecidableEq ι] in
set_option maxHeartbeats 800000 in
private theorem ideal_ne_zero_of_mvpoly_lem [CharP K p] [Fintype ι] (h_step_3627 : wittMvpolyPrimeDef_40)
    (h_step_8254 : mvpolyIdealPrimeDef_6) (T : Finset ι)
    (ρ : ι → MvPolynomial ι (WittVector p K)) (x : aux_sym_3628 p ι Ω)
    (h_step_12015 : ∀ i ∉ T, aux_sym_8528.wittCoeffDef_15 (m + 1) (aux_sym_8528.wittMvpolyRingHomDef p K x (ρ i)) 0)
    (h_step_31211 : mvpolyFinsetAevalDef_14 T (fun i => (ρ i).map WittVector.constantCoeff) (fun l => (x l).coeff 0))
    (hInj : Function.Injective (ev K (fun _ : T => m + 1) fun l => x l))
    (f : aux_sym_8528.auxDef_4972 K (m + 1) ι) (hf : ev K (fun _ : ι => m + 1) x f = 0) :
    ∃ s : aux_sym_8528.auxDef_4972 K (m + 1) ι, ev K (fun _ : ι => m + 1) x s ≠ 0 ∧ s * f ∈ Ideal.span
      {g | ∃ i ∉ T, ∃ j < m + 1,
        g = (aux_sym_8528.wittMvpolyRingHomDef p K (aux_sym_3790 p (fun _ : ι => m + 1) K) (ρ i)).coeff j} := by
  classical
  set V := aux_sym_384 fun _ : ι => m + 1
  have : Fintype V := Fintype.ofInjective (fun v : V => (v.1.1, (⟨v.1.2, v.2⟩ : Fin (m + 1))))
    (fun v w h => by
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      exact Subtype.ext (Prod.ext h.1 h.2))
  set G := {g | ∃ i ∉ T, ∃ j < m + 1,
    g = (aux_sym_8528.wittMvpolyRingHomDef p K (aux_sym_3790 p (fun _ : ι => m + 1) K) (ρ i)).coeff j}
  obtain ⟨s₀, hs₀, hmul⟩ := ideal_eval_ne_zero_of_mvpoly_lem (wittMvpolyFinsetDef (m := m) T ρ x) (coeffDef_29 x)
    (fun v => by
      unfold wittMvpolyFinsetDef
      split_ifs with h
      · simp
      · rw [eval_eq_of_finset_lem_8, auxDef_6382, coeff_of_witt_mvpoly_lem x (ρ v.1.1) v.2]
        simpa using h_step_12015 v.1.1 h v.1.2 v.2)
    (mvpoly_matrix_ne_zero_of_witt_lem h_step_3627 T ρ x h_step_31211)
  set σ : MvPolynomial V Ω →ₐ[Ω] MvPolynomial V Ω :=
    aeval fun v => if v.1.1 ∈ T then C (coeffDef_29 (m := m) x v) else X v
  have h_step_12393 : ∀ q : aux_sym_8528.auxDef_4972 K (m + 1) ι, σ (mvpolyAlgHomFinsetDef_8 T x q) =
      mvpolyAlgHomFinsetDef_8 T x q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp [mvpolyAlgHomFinsetDef_8, MvPolynomial.algebraMap_apply, σ]
    | add a b ha hb => simp only [map_add, ha, hb]
    | mul_X a v ha =>
      simp only [map_mul, ha]
      congr 1
      simp only [mvpolyAlgHomFinsetDef_8, aeval_X, σ]
      split_ifs with h <;> simp [h]
  have h_step_23648 : ∀ q, eval (coeffDef_29 x) (σ q) = eval (coeffDef_29 x) q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp [σ]
    | add a b ha hb => simp only [map_add, ha, hb]
    | mul_X a v ha =>
      simp only [map_mul, ha]
      congr 1
      simp only [aeval_X, σ]
      split_ifs <;> simp
  refine h_step_8254 p m K Ω ι T x hInj G f (σ s₀) (by rwa [h_step_23648]) ?_
  have h1 := hmul (mvpolyAlgHomFinsetDef_8 T x f) (by rw [eval_eq_of_finset_lem_8, hf])
  have h2 : σ (s₀ * mvpolyAlgHomFinsetDef_8 T x f) ∈ Ideal.map σ (Ideal.span (Set.range
      (wittMvpolyFinsetDef (m := m) T ρ x))) := Ideal.mem_map_of_mem _ h1
  rw [map_mul, h_step_12393, Ideal.map_span] at h2
  refine (Ideal.span_le.2 ?_) h2
  rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
  unfold wittMvpolyFinsetDef
  split_ifs with h
  · simp [σ, h]
  · rw [h_step_12393]
    exact Ideal.subset_span ⟨_, ⟨v.1.1, h, v.1.2, v.2, rfl⟩, rfl⟩

end Key

theorem aux_lem_17108 : auxDef_447 := by
  intro h_step_3627 h_step_8254 h_step_5478 p _ m K Ω ι κ _ _ _ _ _ _ T ρ x J h_step_12015 h_step_31211 hInj h_step_37986 t
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  set ρ' : ι → MvPolynomial ι (WittVector p Ω) :=
    fun i => (ρ i).map (WittVector.map (algebraMap K Ω)) with h_step_39170
  have hcc : (WittVector.constantCoeff).comp (WittVector.map (algebraMap K Ω)) =
      (algebraMap K Ω).comp (WittVector.constantCoeff : WittVector p K →+* K) := by
    ext w
    simp [WittVector.map_coeff]
  have e : ∀ i, (ρ' i).map WittVector.constantCoeff =
      ((ρ i).map WittVector.constantCoeff).map (algebraMap K Ω) := by
    intro i
    simp only [ρ', MvPolynomial.map_map, hcc]
  have h1 : ∀ i ∉ T, aux_sym_8528.wittCoeffDef_15 (m + 1) (eval x (ρ' i)) 0 := fun i hi => by
    simpa [ρ', aux_sym_8528.wittMvpolyRingHomDef, MvPolynomial.eval_map] using h_step_12015 i hi
  have h2 : mvpolyFinsetAevalDef_14 T (fun i => (ρ' i).map WittVector.constantCoeff) (fun l => (x l).coeff 0) := by
    refine ⟨fun i hi => ?_, fun v aux_sym_6589 aux_sym_5181 => h_step_31211.2 v aux_sym_6589 fun i hi => ?_⟩
    · dsimp only
      rw [e, MvPolynomial.aeval_map_algebraMap]
      exact h_step_31211.1 i hi
    · have := aux_sym_5181 i hi
      simpa [e, MvPolynomial.pderiv_map, MvPolynomial.aeval_map_algebraMap] using this
  have h3 : ∀ i ∉ T, ∀ k, ∑ l, (eval x (pderiv l (ρ' i))).coeff 0 * J l k = 0 := fun i hi k => by
    simpa [ρ', MvPolynomial.pderiv_map, MvPolynomial.eval_map, aux_sym_8528.wittMvpolyRingHomDef] using h_step_37986 i hi k
  obtain ⟨x', h_step_8352, h_step_51502⟩ := h_step_5478 p m t Ω ι κ T ρ' x J h1 h2 h3
  refine ⟨x', h_step_8352, fun f hf => ?_⟩
  obtain ⟨s, hs, aux_sym_9274⟩ := ideal_ne_zero_of_mvpoly_lem h_step_3627 h_step_8254 T ρ x h_step_12015 h_step_31211 hInj f hf
  have hle : Ideal.span {g | ∃ i ∉ T, ∃ j < m + 1,
      g = (aux_sym_8528.wittMvpolyRingHomDef p K (aux_sym_3790 p (fun _ : ι => m + 1) K) (ρ i)).coeff j} ≤
      (idealDef_106 (p := p) (m := m) t).comap (ev K (fun _ : ι => m + 1) x').toRingHom := by
    rw [Ideal.span_le]
    rintro g ⟨i, hi, j, hj, rfl⟩
    change AuxNs4698 p m t (ev K (fun _ : ι => m + 1) x' _)
    rw [coeff_of_witt_mvpoly_lem x' (ρ i) hj]
    have := h_step_51502 i hi j (by omega)
    convert this using 2
    simp only [ρ', aux_sym_8528.wittMvpolyRingHomDef, coe_eval₂Hom, MvPolynomial.eval₂_map]
    congr 1
  have hmem : AuxNs4698 p m t (ev K (fun _ : ι => m + 1) x' (s * f)) := hle aux_sym_9274
  rw [map_mul] at hmem
  refine AuxNs4698.aux_lem_43 ?_ hmem
  rw [aux_eq_lem_11625 h_step_8352]
  exact hs

end aux_sym_4781.aux_sym_9190.AuxNs896
