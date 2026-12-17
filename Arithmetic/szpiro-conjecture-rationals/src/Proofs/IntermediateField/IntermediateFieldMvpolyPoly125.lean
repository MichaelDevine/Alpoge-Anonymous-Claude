module
public import Proofs.Galois.GaloisIntermediateFieldNumberFieldDefs

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs6472
open MvPolynomial IntermediateField
namespace IntermediateFieldMvpolyNs67

variable {s : ℕ}

theorem aux_lem_13898 (X b : ℕ) : AuxNs211 X b (0 : auxDef_9537 s) := by
  intro χ r hr _
  simp only [map_zero, norm_zero]
  exact pow_nonneg (mul_nonneg (Nat.cast_nonneg X) (by linarith)) b

theorem aux_lem_4770 {X : ℕ} (hX : 1 ≤ X) (b : ℕ) : AuxNs211 X b (1 : auxDef_9537 s) := by
  intro χ r hr _
  simp only [map_one, norm_one]
  have hX' : (1 : ℝ) ≤ X := by exact_mod_cast hX
  exact one_le_pow₀ (by nlinarith)

theorem finset_sum_lem_14 (hH : auxDef_4380) {X h : ℕ} (hX : 2 ≤ X) (n : ℕ) (f : ℕ → auxDef_9537 s)
    (hf : ∀ i < n, AuxNs211 X h (f i)) : AuxNs211 X (h + n) (∑ i ∈ Finset.range n, f i) := by
  induction n with
  | zero => simpa using aux_lem_13898 X h
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 := ih fun i hi => hf i (by omega)
    have h2 := hf n (by omega)
    exact (hH s X _ _ _ 0 hX).1 ((hH s X (h + n) h _ _ hX).2.2.1 h1 h2) (by omega)

theorem aux_lem_144 (hH : auxDef_4380) {X b : ℕ} (hX : 2 ≤ X) {y : auxDef_9537 s} (hy : AuxNs211 X b y) (k : ℕ) :
    AuxNs211 X (k * b) (y ^ k) := by
  induction k with
  | zero => simpa using aux_lem_4770 (s := s) (by omega) 0
  | succ k ih =>
    rw [pow_succ, add_mul, one_mul]
    exact (hH s X (k * b) b _ _ hX).2.2.2.1 ih hy

theorem poly_coeff_lem_15 (hH : auxDef_4380) {X a b : ℕ} (hX : 2 ≤ X) {Θ : auxDef_9537 s}
    (hΘ : AuxNs211 X b Θ) (hw : ∀ k, aux_sym_270 X a ((minpoly (mvpolyDef_89 s) Θ).coeff k)) (i : ℕ) :
    AuxNs211 X ((minpoly (mvpolyDef_89 s) Θ).natDegree * (a + b + 1)) ((minpolyDiv (mvpolyDef_89 s) Θ).coeff i) := by
  have hint : IsIntegral (mvpolyDef_89 s) Θ := integralClosure.isIntegral Θ
  have key : ∀ k i, (minpoly (mvpolyDef_89 s) Θ).natDegree ≤ i + k →
      AuxNs211 X (k * (a + b + 1)) ((minpolyDiv (mvpolyDef_89 s) Θ).coeff i) := by
    intro k
    induction k with
    | zero =>
      intro i hi
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (natDegree_minpolyDiv_lt hint) (by omega))]
      exact aux_lem_13898 X _
    | succ k ih =>
      intro i hi
      rw [coeff_minpolyDiv]
      have h1 := (hH s X a a 0 0 hX).2.2.2.2.1 _ (hw (i + 1))
      have h2 := (hH s X (k * (a + b + 1)) b _ _ hX).2.2.2.1 (ih (i + 1) (by omega)) hΘ
      have h3 := (hH s X a (k * (a + b + 1) + b) _ _ hX).2.2.1 h1 h2
      refine (hH s X _ _ _ 0 hX).1 h3 ?_
      rw [add_mul, one_mul]
      generalize k * (a + b + 1) = m
      omega
  exact key _ i (by omega)

theorem ring_hom_eq_of_alg_hom_lem_6 {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
    (f : S →ₐ[R] T) (hf : Function.Injective f) (x : S) :
    (minpolyDiv R x).map (f : S →+* T) = minpolyDiv R (f x) := by
  unfold minpolyDiv
  rw [Polynomial.map_divByMonic _ (Polynomial.monic_X_sub_C x), Polynomial.map_map, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C, f.comp_algebraMap, minpoly.algHom_eq f hf]
  rfl

theorem poly_trace_eq_lem_3 {F L : Type*} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
    [Algebra.IsSeparable F L] (pb : PowerBasis F L) (x : L) :
    x = ∑ i : Fin pb.dim, Algebra.trace F L (x * ((minpolyDiv F pb.gen).coeff i /
      Polynomial.aeval pb.gen (Polynomial.derivative (minpoly F pb.gen)))) • pb.gen ^ (i : ℕ) := by
  conv_lhs => rw [← pb.basis.sum_repr x]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PowerBasis.coe_basis, ← Module.Basis.traceDual_powerBasis_eq, ← Algebra.traceForm_apply]
  congr 1
  conv_lhs => rw [← pb.basis.traceDual_traceDual]
  rw [Module.Basis.traceDual_repr_apply]

abbrev aux_sym_153 (Θ : auxDef_9537 s) : auxDef_5737 s := (Θ : auxDef_5737 s)

theorem coeff_lem_86 (Θ : auxDef_9537 s) (i : ℕ) :
    (((minpolyDiv (mvpolyDef_89 s) Θ).coeff i : auxDef_9537 s) : auxDef_5737 s) =
      (((minpolyDiv (localizationDef_13 s) (AdjoinSimple.gen (localizationDef_13 s) (aux_sym_153 Θ))).coeff i : (localizationDef_13 s)⟮aux_sym_153 Θ⟯) :
        auxDef_5737 s) := by
  have h1 := congrArg (fun p => Polynomial.coeff p i) (ring_hom_eq_of_alg_hom_lem_6 (auxDef_9537 s).val Subtype.val_injective Θ)
  have h3 := congrArg (fun p => Polynomial.coeff p i)
    (ring_hom_eq_of_alg_hom_lem_6 ((localizationDef_13 s)⟮aux_sym_153 Θ⟯).val Subtype.val_injective (AdjoinSimple.gen (localizationDef_13 s) (aux_sym_153 Θ)))
  simp only [Polynomial.coeff_map] at h1 h3
  have h2 : minpolyDiv (mvpolyDef_89 s) (aux_sym_153 Θ) = minpolyDiv (localizationDef_13 s) (aux_sym_153 Θ) :=
    minpolyDiv_eq_of_isIntegrallyClosed (K := localizationDef_13 s) Θ.2
  exact h1.trans ((congrArg (fun p => Polynomial.coeff p i) h2).trans h3.symm)

theorem poly_aeval_lem_7 (Θ : auxDef_9537 s) :
    ((Polynomial.aeval Θ (Polynomial.derivative (minpoly (mvpolyDef_89 s) Θ)) : auxDef_9537 s) : auxDef_5737 s) =
      ((Polynomial.aeval (AdjoinSimple.gen (localizationDef_13 s) (aux_sym_153 Θ))
        (Polynomial.derivative (minpoly (localizationDef_13 s) (AdjoinSimple.gen (localizationDef_13 s) (aux_sym_153 Θ)))) :
          (localizationDef_13 s)⟮aux_sym_153 Θ⟯) : auxDef_5737 s) := by
  have e1 := Polynomial.aeval_algHom_apply (auxDef_9537 s).val Θ (Polynomial.derivative (minpoly (mvpolyDef_89 s) Θ))
  have e2 := Polynomial.aeval_algHom_apply ((localizationDef_13 s)⟮aux_sym_153 Θ⟯).val (AdjoinSimple.gen (localizationDef_13 s) (aux_sym_153 Θ))
    (Polynomial.derivative (minpoly (localizationDef_13 s) (AdjoinSimple.gen (localizationDef_13 s) (aux_sym_153 Θ))))
  simp only [Subalgebra.coe_val, IntermediateField.coe_val] at e1 e2
  have m1 : minpoly (mvpolyDef_89 s) Θ = minpoly (mvpolyDef_89 s) (aux_sym_153 Θ) :=
    (minpoly.algHom_eq (auxDef_9537 s).val Subtype.val_injective Θ).symm
  have aux_sym_1112 : minpoly (localizationDef_13 s) (AdjoinSimple.gen (localizationDef_13 s) (aux_sym_153 Θ)) = minpoly (localizationDef_13 s) (aux_sym_153 Θ) :=
    (minpoly.algHom_eq ((localizationDef_13 s)⟮aux_sym_153 Θ⟯).val Subtype.val_injective _).symm
  rw [← e1, ← e2, m1, aux_sym_1112, minpoly.isIntegrallyClosed_eq_field_fractions' (localizationDef_13 s) Θ.2,
    Polynomial.derivative_map, Polynomial.aeval_map_algebraMap]
  rfl

theorem poly_trace_eq_lem_2 {F L : Type*} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
    [Algebra.IsSeparable F L] (pb : PowerBasis F L) (x y : L) :
    Polynomial.aeval pb.gen (Polynomial.derivative (minpoly F pb.gen)) * y * x = ∑ i ∈ Finset.range pb.dim,
      algebraMap F L (Algebra.trace F L (x * (minpolyDiv F pb.gen).coeff i * y)) * pb.gen ^ i := by
  have h0 : Polynomial.aeval pb.gen (Polynomial.derivative (minpoly F pb.gen)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable F pb.gen).aeval_derivative_ne_zero (minpoly.aeval _ _)
  have e : ∀ w c : L, w ≠ 0 → w * y * x * (c / w) = x * c * y := fun w c hw => by
    rw [mul_div_assoc', div_eq_iff hw]
    ring
  refine (poly_trace_eq_lem_3 pb _).trans ?_
  rw [Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ => by rw [e _ _ h0, Algebra.smul_def]

theorem aux_lem_4798 (Θ : auxDef_9537 s) : IsIntegral (localizationDef_13 s) (aux_sym_153 Θ) :=
  (Θ.2 : IsIntegral (mvpolyDef_89 s) (aux_sym_153 Θ)).tower_top

theorem poly_eq_lem_82 (Θ : auxDef_9537 s) :
    (minpoly (localizationDef_13 s) (aux_sym_153 Θ)).natDegree = (minpoly (mvpolyDef_89 s) Θ).natDegree := by
  have int : IsIntegral (mvpolyDef_89 s) (aux_sym_153 Θ) := Θ.2
  have m : minpoly (mvpolyDef_89 s) Θ = minpoly (mvpolyDef_89 s) (aux_sym_153 Θ) :=
    (minpoly.algHom_eq (auxDef_9537 s).val Subtype.val_injective Θ).symm
  rw [m, minpoly.isIntegrallyClosed_eq_field_fractions' (localizationDef_13 s) int, (minpoly.monic int).natDegree_map]

theorem coeff_mem_lem_36 {Θ x y : auxDef_9537 s} (hx : (x : auxDef_5737 s) ∈ (localizationDef_13 s)⟮aux_sym_153 Θ⟯)
    (hy : (y : auxDef_5737 s) ∈ (localizationDef_13 s)⟮aux_sym_153 Θ⟯) (i : ℕ) :
    ((x * (minpolyDiv (mvpolyDef_89 s) Θ).coeff i * y : auxDef_9537 s) : auxDef_5737 s) ∈ (localizationDef_13 s)⟮aux_sym_153 Θ⟯ := by
  have hb : (((minpolyDiv (mvpolyDef_89 s) Θ).coeff i : auxDef_9537 s) : auxDef_5737 s) ∈ (localizationDef_13 s)⟮aux_sym_153 Θ⟯ := by
    rw [coeff_lem_86]
    exact Subtype.mem _
  exact mul_mem (mul_mem hx hb) hy

theorem poly_finset_mem_of_trace_lem {Θ x y : auxDef_9537 s} (hx : (x : auxDef_5737 s) ∈ (localizationDef_13 s)⟮aux_sym_153 Θ⟯)
    (hy : (y : auxDef_5737 s) ∈ (localizationDef_13 s)⟮aux_sym_153 Θ⟯) {P : ℕ → mvpolyDef_89 s}
    (hP : ∀ i, algebraMap (mvpolyDef_89 s) (localizationDef_13 s) (P i) =
      Algebra.trace (localizationDef_13 s) (localizationDef_13 s)⟮aux_sym_153 Θ⟯ ⟨_, coeff_mem_lem_36 hx hy i⟩) :
    Polynomial.aeval Θ (Polynomial.derivative (minpoly (mvpolyDef_89 s) Θ)) * y * x =
      ∑ i ∈ Finset.range (minpoly (mvpolyDef_89 s) Θ).natDegree, ringHomDef (P i) * Θ ^ i := by
  haveI : FiniteDimensional (localizationDef_13 s) (localizationDef_13 s)⟮aux_sym_153 Θ⟯ := adjoin.finiteDimensional (aux_lem_4798 Θ)
  have h := poly_trace_eq_lem_2 (adjoin.powerBasis (aux_lem_4798 Θ)) ⟨x, hx⟩ ⟨y, hy⟩
  have e : ∀ i, (⟨x, hx⟩ * (minpolyDiv (localizationDef_13 s) (adjoin.powerBasis (aux_lem_4798 Θ)).gen).coeff i * ⟨y, hy⟩ :
      (localizationDef_13 s)⟮aux_sym_153 Θ⟯) = ⟨_, coeff_mem_lem_36 hx hy i⟩ := fun i =>
    Subtype.ext (congrArg (fun t : auxDef_5737 s => (x : auxDef_5737 s) * t * y) (coeff_lem_86 Θ i).symm)
  have dim : (adjoin.powerBasis (aux_lem_4798 Θ)).dim = (minpoly (mvpolyDef_89 s) Θ).natDegree :=
    poly_eq_lem_82 Θ
  rw [Finset.sum_congr rfl fun i _ => by rw [e i, ← hP i], dim] at h
  have h' := congrArg ((localizationDef_13 s)⟮aux_sym_153 Θ⟯).val h
  rw [map_sum] at h'
  refine Subtype.ext ((congrArg (fun t : auxDef_5737 s => t * y * x) (poly_aeval_lem_7 Θ)).trans
    (h'.trans (Eq.trans ?_ (map_sum (auxDef_9537 s).val _ _).symm)))
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_mul, map_pow]
  rfl

theorem aux_lem_12409 {σ : Type} {X a b : ℕ} {P : MvPolynomial σ ℤ} (hX : 2 ≤ X) (h : aux_sym_270 X a P) (hab : a ≤ b) :
    aux_sym_270 X b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right (by omega) hab)⟩

def auxDef_13615 (b : ℕ) : ℕ := b * ((b + 1) * (b * b + b) + b + 1)

def auxDef_12393 (b : ℕ) : ℕ := 2 * (b * (auxDef_13615 b + b * b + b) + b)

def auxDef_7805 (b : ℕ) : ℕ := (b + 1) * (b + auxDef_13615 b + auxDef_12393 b + b)

theorem aux_lem_23799 (hH : auxDef_4380) (hC : mvpolyCoeffDef_16) (hM : polyTraceFinrankDef) {G : ℕ → ℕ}
    (hG : ∀ b, auxDef_7805 b ≤ G b) : polyAevalDef_3 G := by
  intro X b s Θ hX hs hΘ hn
  haveI : FiniteDimensional (localizationDef_13 s) (localizationDef_13 s)⟮aux_sym_153 Θ⟯ := adjoin.finiteDimensional (aux_lem_4798 Θ)
  have rank : Module.finrank (localizationDef_13 s) (localizationDef_13 s)⟮aux_sym_153 Θ⟯ ≤ b := by
    rw [adjoin.finrank (aux_lem_4798 Θ), poly_eq_lem_82]
    exact hn
  have mono : ∀ {a c : ℕ} {y : auxDef_9537 s}, AuxNs211 X a y → a ≤ c → AuxNs211 X c y := fun h hac => (hH s X _ _ _ 0 hX).1 h hac
  have mul : ∀ {a c : ℕ} {y y' : auxDef_9537 s}, AuxNs211 X a y → AuxNs211 X c y' → AuxNs211 X (a + c) (y * y') :=
    fun h h' => (hH s X _ _ _ _ hX).2.2.2.1 h h'
  have quot : ∀ i, AuxNs211 X (auxDef_13615 b) ((minpolyDiv (mvpolyDef_89 s) Θ).coeff i) := fun i => by
    refine mono (poly_coeff_lem_15 hH hX hΘ
      (hM X b b s _ Θ (mem_adjoin_simple_self (localizationDef_13 s) (aux_sym_153 Θ)) hX rank hΘ).1.2 i) ?_
    rw [auxDef_13615]
    gcongr
  have deriv : AuxNs211 X (auxDef_13615 b + b * b + b)
      (Polynomial.aeval Θ (Polynomial.derivative (minpoly (mvpolyDef_89 s) Θ))) := by
    rw [← eval_minpolyDiv_self, Polynomial.eval_eq_sum_range'
      ((natDegree_minpolyDiv_lt (integralClosure.isIntegral Θ)).trans_le hn)]
    exact finset_sum_lem_14 hH hX b _ fun i hi =>
      mul (quot i) (mono (aux_lem_144 hH hX hΘ i) (Nat.mul_le_mul_right b hi.le))
  have mem : ((Polynomial.aeval Θ (Polynomial.derivative (minpoly (mvpolyDef_89 s) Θ)) : auxDef_9537 s) : auxDef_5737 s) ∈
      (localizationDef_13 s)⟮aux_sym_153 Θ⟯ := by
    rw [poly_aeval_lem_7]
    exact Subtype.mem _
  have ne : Polynomial.aeval Θ (Polynomial.derivative (minpoly (mvpolyDef_89 s) Θ)) ≠ 0 := fun h0 => by
    have h := poly_aeval_lem_7 Θ
    rw [h0] at h
    exact (Algebra.IsSeparable.isSeparable (localizationDef_13 s) (AdjoinSimple.gen (localizationDef_13 s) (aux_sym_153 Θ))).aeval_derivative_ne_zero
      (minpoly.aeval _ _) (Subtype.ext h.symm)
  obtain ⟨ν, y', hy', hν, h_step_12390, h_step_21638, h_step_4574⟩ := (hM X _ b s _ _ mem hX rank deriv).2.2.2
  have expand : ∀ (x : auxDef_9537 s) (h : ℕ), (x : auxDef_5737 s) ∈ (localizationDef_13 s)⟮aux_sym_153 Θ⟯ → AuxNs211 X h x →
      ∃ e : Polynomial (mvpolyDef_89 s), AuxNs6277 X ((b + 1) * (h + auxDef_13615 b + auxDef_12393 b + b)) e ∧
        ringHomDef ν * x = Polynomial.aeval Θ e := fun x h hx aux_sym_10903 => by
    choose P hP aux_sym_8803 using fun i =>
      (hM X _ b s _ _ (coeff_mem_lem_36 hx hy' i) hX rank (mul (mul aux_sym_10903 (quot i)) h_step_4574)).2.2.1
    have coeff : ∀ k, (∑ i ∈ Finset.range (minpoly (mvpolyDef_89 s) Θ).natDegree,
        Polynomial.C (P i) * Polynomial.X ^ i).coeff k = if k < (minpoly (mvpolyDef_89 s) Θ).natDegree then P k else 0 :=
      fun k => by
        simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
    have hb : b ≤ (b + 1) * (h + auxDef_13615 b + auxDef_12393 b + b) :=
      (Nat.le_add_left b _).trans (Nat.le_mul_of_pos_left _ b.succ_pos)
    refine ⟨∑ i ∈ Finset.range (minpoly (mvpolyDef_89 s) Θ).natDegree, Polynomial.C (P i) * Polynomial.X ^ i,
      ⟨Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_, fun k => ?_⟩, ?_⟩
    · rw [coeff, if_neg (not_lt.2 ((hn.trans hb).trans hk.le))]
    · rw [coeff]
      split_ifs
      · refine aux_lem_12409 hX (hC X _ s (P k) hX (aux_sym_8803 k)).2.2 ?_
        rw [add_one_mul, add_comm]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hs) _
      · exact ⟨by simp, by simp [mvpolyCoeffSumDef_18]⟩
    · rw [hν, poly_finset_mem_of_trace_lem hx hy' hP]
      simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
  refine ⟨ν, h_step_12390 ne, aux_lem_12409 hX (hC X _ s ν hX h_step_21638).2.2 (le_trans ?_ (hG b)), ?_, fun y hy aux_sym_4960 => ?_⟩
  · change auxDef_12393 b + s * auxDef_12393 b ≤ _
    rw [auxDef_7805, ← one_add_mul]
    exact Nat.mul_le_mul (by omega) (by omega)
  · obtain ⟨e, -, he⟩ := expand y' _ hy' h_step_4574
    refine ⟨e, ?_⟩
    rw [← he, map_pow]
    linear_combination (-ringHomDef ν) * hν
  · obtain ⟨e, aux_sym_3644, he⟩ := expand y b hy aux_sym_4960
    exact ⟨e, ⟨aux_sym_3644.1.trans (hG b), fun k => aux_lem_12409 hX (aux_sym_3644.2 k) (hG b)⟩, he⟩

end IntermediateFieldMvpolyNs67

theorem aux_lem_13038 : auxDef_7685 := fun hH _ hC hM =>
  ⟨IntermediateFieldMvpolyNs67.auxDef_7805, fun _ _ hG => IntermediateFieldMvpolyNs67.aux_lem_23799 hH hC hM hG⟩

end aux_sym_5167.aux_sym_10678.AuxNs6472
