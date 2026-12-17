import Proofs.NumberField.NumberFieldMvpolyMatrixDefs
import Proofs.MvPolynomial.MvpolyLt2
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace aux_sym_10004.AuxNs3998
open MvPolynomial Module
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open AuxNs (aux_sym_7787 aux_sym_7951 AuxNs781)
open aux_sym_10583 (aux_decl_372 aux_sym_349 aux_sym_9734 Over)
open aux_sym_10004.AuxNs6173 (AuxStruct101 AuxNs2883)
noncomputable section
variable {ι ι' τ τ' : Type}

section
variable [Fintype ι] [Fintype ι'] {D : ℕ → ℕ} {w : ℕ → ℝ}
def aux_sym_6091 (D : ℕ → ℕ) (w : ℕ → ℝ) (x : ι → Q) : Prop := ∃ c : ℕ, ∀ᶠ n in auxDef_11078, aux_decl_372 (aux_sym_317 n x) ≤ c * (D n : ℝ) ^ c * w n
def AuxNs11 (D : ℕ → ℕ) (w : ℕ → ℝ) : Prop := ∀ᶠ n in auxDef_11078, 1 ≤ D n ∧ 1 ≤ w n
theorem aux_lem_4824 {D w : ℝ} (h : 1 ≤ D) (h' : 0 ≤ w) (a b : ℕ) :
    a * D ^ a * w + b * D ^ b * w ≤ (a + b : ℕ) * D ^ (a + b) * w := by
  rw [Nat.cast_add, add_mul, add_mul]
  gcongr <;> omega
theorem aux_iff_lem_558 {a : Q} : aux_sym_2880 D w a ↔ aux_sym_6091 D w ![1, a] := exists_congr fun _ => eventually_congr
  ((eventually_eq_lem_14 (K := aux_sym_7787)).mono fun n h => by rw [show aux_sym_317 n ![1, a] = ![1, aux_sym_5381 a n] by ext i; fin_cases i; exacts [h, rfl]])
theorem aux_sym_6091.aux_lem_64 (p : AuxNs11 D w) {x : ι → Q} {z : ι' → Q} (h : aux_sym_6091 D w x) {g : Q} (aux_sym_6713 : g ≠ 0)
    (v : ∀ O : ValuationSubring Q, Over aux_sym_7787 O → ∀ i, O.valuation (g * z i) ≤ aux_sym_9734 O x) : aux_sym_6091 D w z := by
  rcases eq_or_ne z 0 with rfl | z0
  · exact ⟨0, .of_forall fun n => (aux_sym_10583.aux_sym_10840 (aux_sym_5381 0 n)).trans_le (by simp)⟩
  obtain ⟨c, h⟩ := h
  obtain ⟨C, e⟩ := aux_sym_43.eventually_le_lem_47 z x z0 1 1 aux_sym_6713 fun O o => by
    rw [pow_one, pow_one, ← aux_sym_10583.AuxStruct286.aux_eq_lem_11823]
    exact Finset.sup_le fun i _ => v O o i
  obtain ⟨b, hb⟩ := exists_nat_ge C
  refine ⟨c + b, ?_⟩
  filter_upwards [h, e, p] with n h e p
  have d1 : (1 : ℝ) ≤ D n := Nat.one_le_cast.2 p.1
  have := aux_lem_4824 d1 (zero_le_one.trans p.2) c b
  have : (b : ℝ) * 1 * 1 ≤ b * D n ^ b * w n := by gcongr; exacts [one_le_pow₀ d1, p.2]
  rw [Nat.cast_one, one_mul, one_mul] at e
  exact le_trans e (by change aux_decl_372 (aux_sym_317 n x) + C ≤ _; linarith)
theorem aux_sym_6091.mul (p : AuxNs11 D w) {x : ι → Q} {y : ι' → Q} (h : aux_sym_6091 D w x) (h' : aux_sym_6091 D w y) (x0 : x ≠ 0) (aux_sym_3129 : y ≠ 0) :
    aux_sym_6091 D w fun i : ι × ι' => x i.1 * y i.2 := by
  obtain ⟨a, h⟩ := h
  obtain ⟨b, h'⟩ := h'
  refine ⟨a + b, ?_⟩
  filter_upwards [h, h', p, aux_ne_zero_lem_1108 x0, aux_ne_zero_lem_1108 aux_sym_3129, eventually_all.2 fun i : ι × ι' => eventually_eq_lem_26 (x i.1) (y i.2)] with n h h' p u v e
  exact ((congrArg aux_decl_372 (_root_.funext e)).trans (aux_sym_10583.aux_eq_lem_14068 u v)).trans_le
    ((add_le_add h h').trans (aux_lem_4824 (Nat.one_le_cast.2 p.1) (zero_le_one.trans p.2) a b))
theorem aux_le_lem_2220 (O : ValuationSubring Q) {x : ι → Q} {a : Q} (h : ∃ i, x i = a) : O.valuation a ≤ aux_sym_9734 O x :=
  h.elim fun i e => e ▸ Finset.le_sup (f := fun i => O.valuation (x i)) (Finset.mem_univ i)
theorem aux_sym_6091.aux_decl_448 (p : AuxNs11 D w) {x : ι → Q} (h : aux_sym_6091 D w x) (i j : ι) : aux_sym_2880 D w (x i / x j) := by
  rcases eq_or_ne (x j) 0 with e | e
  · exact aux_iff_lem_558.2 (aux_sym_6091.aux_lem_64 p (x := fun _ : Unit => 1) ⟨0, .of_forall fun n => (aux_sym_10583.aux_sym_10840 (aux_sym_5381 1 n)).trans_le (by simp)⟩
      one_ne_zero fun O _ l => by fin_cases l <;> simp [e, aux_sym_9734])
  · exact aux_iff_lem_558.2 (h.aux_lem_64 p e fun O _ l => by
      fin_cases l
      exacts [aux_le_lem_2220 O ⟨j, (mul_one _).symm⟩, aux_le_lem_2220 O ⟨i, (mul_div_cancel₀ _ e).symm⟩])
theorem aux_lem_25038 (p : AuxNs11 D w) (s : Finset Q) (h : ∀ a ∈ s, aux_sym_2880 D w a) : ∃ (ι : Type) (_ : Fintype ι) (x : ι → Q),
    aux_sym_6091 D w x ∧ (∃ i, x i = 1) ∧ ∀ a ∈ s, ∃ i, x i = a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Unit, inferInstance, fun _ => 1, ⟨0, .of_forall fun n => (aux_sym_10583.aux_sym_10840 (aux_sym_5381 1 n)).trans_le (by simp)⟩,
      ⟨(), rfl⟩, by simp⟩
  | insert a s _ ih =>
    obtain ⟨ι, _, x, a1, ⟨i, a2⟩, a3⟩ := ih fun b e => h b (Finset.mem_insert_of_mem e)
    exact ⟨_, inferInstance, _, a1.mul p (aux_iff_lem_558.1 (h a (Finset.mem_insert_self _ _)))
      (Function.ne_iff.2 ⟨i, a2.trans_ne one_ne_zero⟩) (Function.ne_iff.2 ⟨0, one_ne_zero⟩), ⟨(i, 0), by simp [a2]⟩,
      Finset.forall_mem_insert _ _ _ |>.2 ⟨⟨(i, 1), by simp [a2]⟩, fun b e => (a3 b e).elim fun l q => ⟨(l, 0), by simp [q]⟩⟩⟩
theorem aux_iff_lem_1119 (p : AuxNs11 D w) {a : Q} : a ∈ aux_sym_106 D w ↔ aux_sym_2880 D w a := by
  refine ⟨fun h => ?_, fun h => Subfield.subset_closure h⟩
  have n0 : ∀ a : Q, ![1, a] ≠ 0 := fun a => Function.ne_iff.2 ⟨0, one_ne_zero⟩
  induction h using Subfield.closure_induction with
  | mem _ h => exact h
  | one => simpa using (aux_sym_6091.aux_decl_448 p (x := fun _ : Unit => 1) ⟨0, .of_forall fun n =>
      (aux_sym_10583.aux_sym_10840 (aux_sym_5381 1 n)).trans_le (by simp)⟩ () ())
  | add a b _ _ h h' => exact aux_iff_lem_558.2 (((aux_iff_lem_558.1 h).mul p (aux_iff_lem_558.1 h') (n0 _) (n0 _)).aux_lem_64 p one_ne_zero fun O _ l => by
      fin_cases l
      exacts [aux_le_lem_2220 O ⟨(0, 0), rfl⟩, (congrArg _ (one_mul _)).trans_le
        (O.valuation.map_add_le (aux_le_lem_2220 O ⟨(1, 0), mul_one _⟩) (aux_le_lem_2220 O ⟨(0, 1), one_mul _⟩))])
  | neg a _ h => exact aux_iff_lem_558.2 ((aux_iff_lem_558.1 h).aux_lem_64 p one_ne_zero fun O _ l => by
      fin_cases l
      exacts [aux_le_lem_2220 O ⟨0, (one_mul _).symm⟩, ((congrArg _ (one_mul _)).trans (O.valuation.map_neg a)).trans_le
        (aux_le_lem_2220 O ⟨1, rfl⟩)])
  | inv a _ h => simpa using (aux_iff_lem_558.1 h).aux_decl_448 p 0 1
  | mul a b _ _ h h' => simpa using ((aux_iff_lem_558.1 h).mul p (aux_iff_lem_558.1 h') (n0 _) (n0 _)).aux_decl_448 p (1, 1) (0, 0)
theorem aux_lem_8950 (p : AuxNs11 D w) {z : ι → Q} (h : ∀ i, z i ∈ aux_sym_106 D w) : aux_sym_6091 D w z := by
  classical
  obtain ⟨_, _, x, a1, -, a3⟩ := aux_lem_25038 p (Finset.univ.image z) (Finset.forall_mem_image.2 fun i _ => (aux_iff_lem_1119 p).1 (h i))
  exact a1.aux_lem_64 p one_ne_zero fun O _ i => by rw [one_mul]; exact aux_le_lem_2220 O (a3 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
theorem aux_lem_27614 (p : AuxNs11 D w) : AuxNs2883 (aux_sym_106 D w) := fun a h => by
  classical
  obtain ⟨χ, m, e⟩ := h.isIntegral
  obtain ⟨_, _, x, a1, a2, a3⟩ := aux_lem_25038 p ((Finset.range χ.natDegree).image fun i => (χ.coeff i : Q))
    (Finset.forall_mem_image.2 fun i _ => (aux_iff_lem_1119 p).1 (χ.coeff i).2)
  refine (aux_iff_lem_1119 p).2 (aux_iff_lem_558.2 (a1.aux_lem_64 p one_ne_zero fun O _ l => ?_))
  rw [one_mul]
  fin_cases l
  · exact aux_le_lem_2220 O a2
  refine not_lt.1 fun q : _ < O.valuation a => ?_
  have aux_sym_1323 : 1 < O.valuation a := ((map_one _).ge.trans (aux_le_lem_2220 O a2)).trans_lt q
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, m.coeff_natDegree, map_one, one_mul] at e
  refine (O.valuation.map_sum_lt (g := O.valuation a ^ χ.natDegree) (pow_ne_zero _ (zero_lt_one.trans aux_sym_1323).ne')
    fun i hi => ?_).ne (by rw [eq_neg_of_add_eq_zero_left e, Valuation.map_neg, map_pow])
  rw [map_mul, map_pow]
  exact (mul_lt_mul_of_pos_right ((aux_le_lem_2220 O (a3 _ (Finset.mem_image_of_mem _ hi))).trans_lt q)
    (pow_pos (zero_lt_one.trans aux_sym_1323) i)).trans_le ((pow_succ' _ _).ge.trans (pow_le_pow_right₀ aux_sym_1323.le (Finset.mem_range.1 hi)))
end

theorem aux_sym_5591.aux_sym_297 {K : Type} [Field K] {σ : K →+* aux_sym_7787} {m : ℕ} (C : aux_sym_5591 σ m) : aux_sym_7730 m (fun i => map σ (C.ι i)) (map σ C.q) :=
  ⟨⟨fun i => (C.hom.1 i).map σ, C.hom.2.map σ⟩, fun t h => C.aux_sym_5360 t fun i => (eval_map σ t _).symm.trans (h i), C.prime,
    by rw [← map_bind₁, C.on, map_zero]⟩
theorem AuxStruct249.aux_sym_95 {δ n : ℕ} (d : AuxStruct249 δ n) : 1 ≤ d.D := (aux_sym_5591.aux_sym_297 (d.C.C 0)).aux_sym_233.trans_le (d.C.le 0 (Nat.zero_le _))

namespace AuxNs274
variable {δ : ℕ} (S : AuxNs274 δ)
theorem aux_sym_297 (n : ℕ) (j : ℤ) : aux_sym_7730 (S.m n j) (S.ι n j) (map (S.d n).σ ((S.d n).C.C (S.aux_sym_5807 n j)).q) := aux_sym_5591.aux_sym_297 _
theorem aux_sym_10726 (n : ℕ) (j : ℤ) (t : Fin 2 → aux_sym_7787) : aux_sym_283 (S.ι n j) t = ((S.d n).C.C (S.aux_sym_5807 n j)).aux_sym_283 t :=
  _root_.funext fun _ => eval_map _ _ _
theorem eventually_le_lem_29 (j : ℤ) (i : ℕ) : ∀ᶠ n in auxDef_11078, (S.aux_sym_5807 n j : ℤ) = S.j₀ n + j ∧ S.aux_sym_5807 n (j + i) = S.aux_sym_5807 n j + i ∧
    S.aux_sym_5807 n j + i ≤ 2 * (S.d n).J := (S.aux_sym_3054 (j.natAbs + i)).mono fun n h => by simp only [aux_sym_5807]; omega
theorem aux_lem_33195 : AuxNs11 (fun n => (S.d n).D) fun n => (S.d n).τ + (S.d n).U / (δ : ℝ) ^ (S.d n).J := .of_forall fun n =>
  ⟨(S.d n).aux_sym_95, (S.d n).one.1.trans (le_add_of_nonneg_right (div_nonneg (zero_le_one.trans (S.d n).one.2) (by positivity)))⟩
theorem eventually_iff_lem_29 {a : Q} : a ∈ S.aux_sym_5270 ↔ ∀ᶠ n in auxDef_11078, aux_sym_5381 a n ∈ (S.d n).σ.range :=
  ⟨fun h => (Subfield.closure_le (t := subfieldEventuallyDef_2 fun n => (S.d n).σ.fieldRange)).2 (fun _ h => h) h,
    fun h => Subfield.subset_closure h⟩
theorem mem_of_eventually_lem {a : Q} (h : ∀ᶠ n in auxDef_11078, aux_sym_5381 a n ∈ (S.d n).σ.range) : a ∈ algebraicClosure S.aux_sym_5270 Q :=
  (algebraicClosure S.aux_sym_5270 Q).algebraMap_mem ⟨a, S.eventually_iff_lem_29.2 h⟩
theorem aux_lem_14576 : AuxNs2883 S.aux_decl_203 := fun a h => aux_lem_27614 S.aux_lem_33195 _ (h.ringHom_of_comp_eq
  ((algebraMap S.auxDef_206 Q).restrict S.aux_decl_203 _ fun _ h => h) (algebraMap S.auxDef_206 Q) (RingHom.injective _) rfl)
def Ext (b : ℕ) (E : ℕ → aux_sym_349) : Prop :=
  ∀ᶠ n in auxDef_11078, (∀ x, (S.d n).σ x ∈ (E n).F) ∧ finrank ℚ (E n).F ≤ b * finrank ℚ (S.d n).K
theorem fin (s : Finset S.auxDef_206) : ∃ b E, S.Ext b E ∧ ∀ᶠ n in auxDef_11078, ∀ a ∈ s, aux_sym_5381 (a : Q) n ∈ (E n).F := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun n => ⟨(S.d n).σ.toRatAlgHom.fieldRange,
      (AlgEquiv.ofInjectiveField (S.d n).σ.toRatAlgHom).toLinearEquiv.finiteDimensional⟩, .of_forall fun n => ⟨fun x => ⟨x, rfl⟩,
        (AlgEquiv.ofInjectiveField (S.d n).σ.toRatAlgHom).toLinearEquiv.finrank_eq.ge.trans_eq (one_mul _).symm⟩, by simp⟩
  | insert a s _ ih =>
    obtain ⟨b, E, h1, h2⟩ := ih
    obtain ⟨χ, c0, e⟩ := mem_algebraicClosure_iff.1 a.2
    obtain ⟨P, p1, p2⟩ := aux_sym_43.poly_eventually_eq_zero_lem (χ.map (algebraMap S.aux_sym_5270 Q))
    have fd : ∀ n, FiniteDimensional (E n).F (IntermediateField.adjoin (E n).F {aux_sym_5381 (a : Q) n}) := fun n =>
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
    refine ⟨b * χ.natDegree, fun n => ⟨(IntermediateField.adjoin (E n).F {aux_sym_5381 (a : Q) n}).restrictScalars ℚ,
      Module.Finite.trans (R := ℚ) (E n).F (IntermediateField.adjoin (E n).F {aux_sym_5381 (a : Q) n})⟩, ?_, h2.mono fun n h =>
        Finset.forall_mem_insert _ _ _ |>.2 ⟨IntermediateField.mem_adjoin_simple_self (E n).F _, fun c q =>
          (IntermediateField.adjoin (E n).F {aux_sym_5381 (a : Q) n}).algebraMap_mem ⟨_, h c q⟩⟩⟩
    have c1 := (Polynomial.map_ne_zero_iff (algebraMap S.aux_sym_5270 Q).injective).2 c0
    filter_upwards [h1, p1, p2 a, aux_eq_zero_lem_498 (K := aux_sym_7787), eventually_ne_zero_lem_8 (Polynomial.leadingCoeff_ne_zero.2 c1), (eventually_all_finset
      (χ.map (algebraMap S.aux_sym_5270 Q)).support).2 fun i _ => S.eventually_iff_lem_29.1 (χ.coeff i).2] with n h1 p1 p2 z aux_sym_7933 hc
    refine ⟨fun x => (IntermediateField.adjoin (E n).F {aux_sym_5381 (a : Q) n}).algebraMap_mem ⟨_, h1.1 x⟩,
      (finrank_mul_finrank ℚ (E n).F (IntermediateField.adjoin (E n).F {aux_sym_5381 (a : Q) n})).symm.trans_le
        ((Nat.mul_le_mul h1.2 ?_).trans_eq (mul_right_comm _ _ _))⟩
    obtain ⟨R, r⟩ : P n ∈ Polynomial.lifts (algebraMap (E n).F aux_sym_7787) := (Polynomial.lifts_iff_coeff_lifts _).2 fun i =>
      (p1.2 i).elim (fun q => ⟨0, q.1.symm⟩) fun q => (hc i q.1).elim fun x y =>
        ⟨⟨_, h1.1 x⟩, y.trans (by rw [q.2, Polynomial.coeff_map]; rfl)⟩
    have r : R.map (algebraMap (E n).F aux_sym_7787) = P n := r
    have aux_sym_7579 : R ≠ 0 := fun q => (p1.2 _).elim (fun u => Polynomial.leadingCoeff_ne_zero.2 c1 u.2) fun u =>
      aux_sym_7933 (u.2.symm.trans (by rw [← r, q, Polynomial.map_zero, Polynomial.coeff_zero]))
    rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral _), ← Polynomial.natDegree_map (algebraMap S.aux_sym_5270 Q),
      ← p1.1, ← r, Polynomial.natDegree_map]
    refine Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ aux_sym_7579 ?_)
    rw [← Polynomial.eval_map_algebraMap, r]
    exact p2.1.symm.trans (by rw [Polynomial.eval_map_algebraMap, e]; exact z)
theorem aux_sym_21 {b : ℕ} {E : ℕ → aux_sym_349} (h : S.Ext b E) {a : Q} (ha : ∀ᶠ n in auxDef_11078, aux_sym_5381 a n ∈ (E n).F) :
    a ∈ algebraicClosure S.aux_sym_5270 Q := by
  have : ∀ᶠ n in auxDef_11078, ∃ c : Fin (b + 1) → aux_sym_7787, c ≠ 0 ∧ (∀ i, c i ∈ (S.d n).σ.range) ∧ ∑ i, c i * aux_sym_5381 a n ^ (i : ℕ) = 0 := by
    filter_upwards [h, ha] with n h ha
    letI := ((S.d n).σ.codRestrict (E n).F h.1).toAlgebra
    have := Module.Finite.of_restrictScalars_finite ℚ (S.d n).K (E n).F
    have q := (finrank_mul_finrank ℚ (S.d n).K (E n).F).trans_le (h.2.trans_eq (mul_comm _ _))
    obtain ⟨c, c1, i, c0⟩ := Fintype.not_linearIndependent_iff.1 fun l : LinearIndependent (S.d n).K
      fun i : Fin (b + 1) => (⟨_, ha⟩ : (E n).F) ^ (i : ℕ) => by
        have := l.fintype_card_le_finrank.trans (Nat.le_of_mul_le_mul_left q finrank_pos)
        simp at this
    refine ⟨(S.d n).σ ∘ c, Function.ne_iff.2 ⟨i, (map_ne_zero _).2 c0⟩, fun i => ⟨_, rfl⟩, ?_⟩
    have := congrArg (E n).F.val c1
    rw [map_sum, map_zero] at this
    exact this
  obtain ⟨c, hc⟩ := this.choice
  obtain ⟨y, e⟩ := eventually_eq_lem_3 c
  have m : ∀ i, y i ∈ S.aux_sym_5270 := fun i => S.eventually_iff_lem_29.2 ((e.and hc).mono fun n q => (show aux_sym_5381 (y i) n = c n i from congrFun q.1 i).symm ▸ q.2.2.1 i)
  obtain ⟨i, aux_sym_3129⟩ : ∃ i, y i ≠ 0 := Function.ne_iff.1 fun z : y = 0 => ((e.and hc).and aux_eq_zero_lem_498).exists.elim fun n q =>
    q.1.2.1 (q.1.1.symm.trans (z ▸ _root_.funext fun _ => q.2))
  refine mem_algebraicClosure_iff.2 ⟨∑ i : Fin (b + 1), Polynomial.monomial i ⟨y i, m i⟩, fun z => aux_sym_3129 ?_, ?_⟩
  · simpa [Polynomial.coeff_monomial, Fin.val_inj, Subtype.ext_iff] using congrArg (Polynomial.coeff · i) z
  · have : ∑ i, y i * a ^ (i : ℕ) = aux_sym_7426 aux_sym_7787 (∑ i, aux_sym_5381 (y i) * aux_sym_5381 a ^ (i : ℕ)) := by
      simp only [map_sum, map_mul, map_pow, show ∀ a : Q, aux_sym_7426 aux_sym_7787 (aux_sym_5381 a) = a from aux_eq_lem_6385]
    simp only [map_sum, Polynomial.aeval_monomial]
    exact this.trans (Germ.coe_eq.2 ((e.and hc).mono fun n q => by simpa [← q.1, aux_sym_317] using q.2.2.2))

variable {A B : MvPolynomial τ S.auxDef_206}
theorem aux_lem_27388 {e : ℕ} (h : A.IsHomogeneous e) (n : ℕ) : (S.aux_decl_411 n A).IsHomogeneous e := aux_lem_33040 (h.map _) n
theorem eventually_iff_lem_24 : A = B ↔ ∀ᶠ n in auxDef_11078, S.aux_decl_411 n A = S.aux_decl_411 n B :=
  (map_injective _ (algebraMap S.auxDef_206 Q).injective).eq_iff.symm.trans aux_sym_2381
theorem eventually_ne_zero_lem_6 (h : A ≠ 0) : ∀ᶠ n in auxDef_11078, S.aux_decl_411 n A ≠ 0 :=
  eventually_ne_zero_lem_9 ((map_ne_zero_iff _ (map_injective _ (algebraMap S.auxDef_206 Q).injective)).2 h)
theorem eventually_eq_of_mvpoly_lem_10 (A B : MvPolynomial τ S.auxDef_206) : ∀ᶠ n in auxDef_11078, S.aux_decl_411 n (A + B) = S.aux_decl_411 n A + S.aux_decl_411 n B := by
  simpa only [aux_decl_411, map_add] using aux_lem_12587 _ _
theorem aux_lem_15618 (A B : MvPolynomial τ S.auxDef_206) : ∀ᶠ n in auxDef_11078, S.aux_decl_411 n (A * B) = S.aux_decl_411 n A * S.aux_decl_411 n B := by
  simpa only [aux_decl_411, map_mul] using eventually_eq_of_mvpoly_lem _ _
theorem mvpoly_eventually_eq_lem_4 (c : S.auxDef_206) : ∀ᶠ n in auxDef_11078, S.aux_decl_411 n (C c : MvPolynomial τ _) = C (aux_sym_5381 (c : Q) n) := by
  simp only [aux_decl_411, map_C]
  exact mvpoly_eventually_eq_lem_3 _
theorem eventually_eq_lem_21 (i : τ) : ∀ᶠ n in auxDef_11078, S.aux_decl_411 n (X i) = X i := by simpa only [aux_decl_411, map_X] using mvpoly_eventually_eq_lem_7 i
theorem mvpoly_eventually_eq_lem_9 (i : τ) (A : MvPolynomial τ S.auxDef_206) : ∀ᶠ n in auxDef_11078, S.aux_decl_411 n (pderiv i A) = pderiv i (S.aux_decl_411 n A) := by
  simpa only [aux_decl_411, ← pderiv_map] using mvpoly_eventually_eq_lem i _
theorem eventually_eq_of_mvpoly_lem_6 [Finite τ] (F : τ → MvPolynomial τ' S.auxDef_206) (A : MvPolynomial τ S.auxDef_206) :
    ∀ᶠ n in auxDef_11078, S.aux_decl_411 n (bind₁ F A) = bind₁ (fun i => S.aux_decl_411 n (F i)) (S.aux_decl_411 n A) := by
  simpa only [aux_decl_411, map_bind₁] using eventually_eq_of_mvpoly_lem_3 _ _
theorem eventually_aeval_eq_of_mvpoly_lem_6 (y : τ → Q) (A : MvPolynomial τ S.auxDef_206) : ∀ᶠ n in auxDef_11078, aux_sym_5381 (aeval y A) n = eval (aux_sym_317 n y) (S.aux_decl_411 n A) := by
  rw [aeval_def, ← eval_map]; exact eventually_eval_eq_of_mvpoly_lem y _
theorem aeval_lem_2 {y : τ → Q} : aeval y A = 0 ↔ ∀ᶠ n in auxDef_11078, eval (aux_sym_317 n y) (S.aux_decl_411 n A) = 0 := by
  rw [aeval_def, ← eval_map]; exact aux_sym_8031
theorem eval_eq_lem (y : τ → S.auxDef_206) (A : MvPolynomial τ S.auxDef_206) : ((eval y A : S.auxDef_206) : Q) = aeval (fun i => (y i : Q)) A :=
  eval₂_comp (algebraMap S.auxDef_206 Q) y A
theorem aux_decl_44 [Finite τ] {Z : Finset (MvPolynomial τ S.auxDef_206)} (h : ∀ y, (∀ G ∈ Z, eval y G = 0) → eval y A = 0) :
    ∀ᶠ n in auxDef_11078, ∀ y, (∀ G ∈ Z, eval y (S.aux_decl_411 n G) = 0) → eval y (S.aux_decl_411 n A) = 0 := eventually_lem_14 fun y => by
  by_cases e : ∀ G ∈ Z, aeval y G = 0
  · exact (S.aeval_lem_2.1 (transfer (Z := Z) h y e)).mono fun _ a _ => a
  · push Not at e
    obtain ⟨G, a, b⟩ := e
    exact (eventually_lem_17 (mt S.aeval_lem_2.2 b)).mono fun _ c q => (c (q G a)).elim
theorem eventually_eq_of_mvpoly_coeff_lem [Finite τ] (P : ℕ → MvPolynomial τ aux_sym_7787) {b c : ℕ} {E : ℕ → aux_sym_349} (h : S.Ext c E)
    (hP : ∀ᶠ n in auxDef_11078, (P n).totalDegree ≤ b ∧ ∀ α, (P n).coeff α ∈ (E n).F) : ∃ A, ∀ᶠ n in auxDef_11078, S.aux_decl_411 n A = P n := by
  obtain ⟨A, e⟩ := eventually_eq_of_mvpoly_lem_7 P (hP.mono fun _ a => a.1)
  obtain ⟨A, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap S.auxDef_206 Q) (x := A)).2 fun a q => by
    obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 q
    exact ⟨⟨_, S.aux_sym_21 h (by filter_upwards [e, hP, mvpoly_eventually_eq_lem_5 (τ := τ) (K := aux_sym_7787)] with n x y z using
        (by have w : (aux_sym_158 n A).coeff α ∈ (E n).F := x ▸ y.2 α; rw [z] at w; exact w))⟩, rfl⟩
  exact ⟨A, e⟩
theorem eventually_eq_of_mvpoly_lem_4 [Finite τ] (P : ∀ n, MvPolynomial τ (S.d n).K) {b : ℕ} (hP : ∀ᶠ n in auxDef_11078, (P n).totalDegree ≤ b) :
    ∃ A, ∀ᶠ n in auxDef_11078, S.aux_decl_411 n A = map (S.d n).σ (P n) := by
  obtain ⟨c, E, h, -⟩ := S.fin ∅
  exact S.eventually_eq_of_mvpoly_coeff_lem _ h ((h.and hP).mono fun n a => ⟨(Finset.sup_mono (support_map_subset _ _)).trans a.2,
    fun α => by rw [coeff_map]; exact a.1.1 _⟩)
theorem of_eventually_lem_9 {e : ℕ} (h : ∀ᶠ n in auxDef_11078, (S.aux_decl_411 n A).IsHomogeneous e) : A.IsHomogeneous e :=
  (of_eventually_lem_8 h).of_map (algebraMap S.auxDef_206 Q).injective
theorem eventually_eq_lem_22 {N e : ℕ} {e' : ℕ → ℕ} (e0 : 0 < e) (he : ∀ᶠ n in auxDef_11078, e' n = e) (F : ∀ n, aux_sym_328 (S.d n).K N (e' n)) :
    ∃ f : AuxNs.aux_sym_328 S.auxDef_206 N, f.d = e ∧ ∀ᶠ n in auxDef_11078, ∀ i, S.aux_decl_411 n (f.F i) = map (S.d n).σ ((F n).F i) := by
  choose G h using fun i => S.eventually_eq_of_mvpoly_lem_4 (fun n => (F n).F i) (he.mono fun n a => ((F n).hom i).totalDegree_le.trans_eq a)
  refine ⟨⟨G, e, e0, fun i => S.of_eventually_lem_9 (((h i).and he).mono fun n a => by rw [a.1, ← a.2]; exact ((F n).hom i).map _),
    fun y z => by_contra fun aux_sym_3129 => ?_⟩, rfl, eventually_all.2 h⟩
  obtain ⟨n, a, b, c⟩ := ((aux_ne_zero_lem_1108 (y := fun i => (y i : Q)) fun q => aux_sym_3129 (_root_.funext fun i => Subtype.ext (congrFun q i))).and
    ((eventually_all.2 h).and (eventually_all.2 fun i => S.aeval_lem_2.1
      ((S.eval_eq_lem y (G i)).symm.trans (congrArg _ (z i)))))).exists
  exact ((F n).map (S.d n).σ).aux_ne_zero_lem_1096 a (_root_.funext fun i => (congrArg _ (b i)).symm.trans (c i))
theorem AuxNs706.pow {S : AuxNs274 δ} {f : AuxNs.aux_sym_328 S.auxDef_206 2} (h : S.AuxNs706 f) (l : ℕ) : ∀ᶠ n in auxDef_11078, ∀ y,
    (fun i => eval y (S.aux_decl_411 n ((f.pow l).F i))) = ((S.d n).f.up (S.d n).σ)^[l] y := by
  induction l with
  | zero => exact (eventually_all.2 fun i : Fin 3 => S.eventually_eq_lem_21 i).mono fun n a y =>
      _root_.funext fun i => (congrArg _ (a i)).trans (eval_X i)
  | succ l ih =>
    filter_upwards [ih, h.2, eventually_all.2 fun i => S.eventually_eq_of_mvpoly_lem_6 (f.pow l).F (f.F i)] with n a b c y
    rw [Function.iterate_succ_apply', ← a]
    exact _root_.funext fun i => (congrArg _ (c i)).trans ((eval_eq_lem_132 _ _ _).trans (by rw [b, eval_map]; rfl))
theorem AuxNs706.pull {S : AuxNs274 δ} {f : AuxNs.aux_sym_328 S.auxDef_206 2} (h : S.AuxNs706 f) (l : ℕ) (A : aux_sym_7951 S.auxDef_206 2) : ∀ᶠ n in auxDef_11078, ∀ y,
    eval y (S.aux_decl_411 n ((f.pow l).pull A)) = eval (((S.d n).f.up (S.d n).σ)^[l] y) (S.aux_decl_411 n A) := by
  filter_upwards [h.pow l, S.eventually_eq_of_mvpoly_lem_6 (f.pow l).F A] with n a b y
  rw [← a]
  exact (congrArg _ b).trans (eval_eq_lem_132 _ _ _)
end AuxNs274

end
end aux_sym_10004.AuxNs3998
