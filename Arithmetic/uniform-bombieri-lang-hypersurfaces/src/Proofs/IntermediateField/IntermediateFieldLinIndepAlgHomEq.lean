import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace26

set_option autoImplicit false
noncomputable section
namespace aux_sym_3197.AuxNs4008
open IntermediateField AuxNs Module
variable {k E : Type} [Field k] [Field E] [Algebra k E]
theorem aux_sym_2642 (X : aux_sym_9762 k E →₀ ℕ) {T : Finset (aux_sym_9762 k E)} (h : X.support ⊆ T) : (X.degree : ℤ) = ∑ v ∈ T, (X v : ℤ) := by
  rw [show X.degree = ∑ v ∈ X.support, X v from rfl, Finset.sum_subset h fun v _ m => Finsupp.notMem_support_iff.1 m, Nat.cast_sum]
theorem aux_sym_9587 (v : aux_sym_9762 k E) (n : ℤ) : v.aux_sym_10637 (v.aux_sym_4795 ^ n) n := v.aux_sym_6017.2 (Or.inr (by simp))
variable [IsAlgClosed k] [CharZero k] [AuxNs699 k E]
theorem aux_sym_7754 {n : ℕ} {f : Fin n → E} (li : LinearIndependent k f) {a : aux_sym_9762 k E → ℤ} (h : ∀ i (v : aux_sym_9762 k E), v.aux_sym_10637 (f i) (a v)) (D : aux_sym_9762 k E →₀ ℕ) (l : D.degree < n) :
    ∃ g ≠ (0 : E), ∀ v : aux_sym_9762 k E, v.aux_sym_10637 g (D v + a v) := by
  choose α hα using fun (v : aux_sym_9762 k E) i => v.aux_decl_412 (D v) (f i * v.aux_sym_4795 ^ (-a v)) (((h i v).mul (aux_sym_9587 v _)).mono (add_neg_cancel _).ge)
  have aux_sym_1545 : ¬ LinearIndependent k fun i (p : Σ v : D.support, Fin (D v)) => α p.1 i p.2 := fun q => by
    have c := q.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sigma, Fintype.card_fin] at c
    simp only [Fintype.card_fin] at c
    rw [Finset.sum_coe_sort D.support fun v => D v] at c
    exact l.not_ge c
  obtain ⟨c, z, i₀, c0⟩ := Fintype.not_linearIndependent_iff.1 aux_sym_1545
  refine ⟨∑ i, c i • f i, fun q => c0 (Fintype.linearIndependent_iff.1 li c q i₀), fun v => ?_⟩
  have z' : ∀ j, ∑ i, c i * α v i j = 0 := fun j => by
    have := congrFun z ⟨⟨v, Finsupp.mem_support_iff.2 j.pos.ne'⟩, j⟩
    simpa using this
  have e : ∑ i, c i • f i = (∑ i, c i • (f i * v.aux_sym_4795 ^ (-a v) - ∑ j, α v i j • v.aux_sym_4795 ^ (j : ℕ))) * v.aux_sym_4795 ^ a v := by
    simp only [smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, z', zero_smul, Finset.sum_const_zero, sub_zero, Finset.sum_mul, smul_mul_assoc, mul_assoc, ← zpow_add₀ v.aux_ne_zero_lem_451, neg_add_cancel,
      zpow_zero, mul_one]
  rw [e]
  exact (aux_sym_9762.aux_sym_10637.aux_sym_39 fun i _ => (hα v i).smul _).mul (aux_sym_9587 v _)
theorem aux_sym_191 {f : E} (aux_sym_1305 : f ≠ 0) {D D' : aux_sym_9762 k E →₀ ℕ} (h : ∀ v : aux_sym_9762 k E, v.aux_sym_10637 f (D' v + -D v)) : D'.degree ≤ D.degree := by
  classical
  let T := (aux_ne_zero_lem_172 (k := k) f).toFinset ∪ (D.support ∪ D'.support)
  have a := sum_eq_zero_lem_40 (k := k) f
  rw [finsum_eq_sum_of_support_subset (s := T) _ fun v m => Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 m)] at a
  have b : ∑ v ∈ T, ((D' v : ℤ) + -D v) ≤ ∑ v ∈ T, v.aux_sym_61 f := Finset.sum_le_sum fun v _ => (v.aux_iff_lem_29 aux_sym_1305).1 (h v)
  rw [a, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← aux_sym_2642 D (Finset.subset_union_left.trans Finset.subset_union_right),
    ← aux_sym_2642 D' (Finset.subset_union_right.trans Finset.subset_union_right)] at b
  omega
theorem top (D : aux_sym_9762 k E →₀ ℕ) (n : ℕ) (f : Fin n → E) (li : LinearIndependent k f) (h : ∀ i (v : aux_sym_9762 k E), v.aux_sym_10637 (f i) (-D v)) : n ≤ D.degree + 1 := by
  obtain ⟨t, ht, -⟩ := AuxNs699.out (k := k) (Φ := E)
  obtain ⟨T, -, s⟩ := finset_sum_lem_13 (k := k) t
  obtain ⟨v, -⟩ := Finset.nonempty_of_sum_ne_zero (s.trans_ne (Nat.cast_ne_zero.2 (aux_lem_386 ht).ne'))
  have e : (D + Finsupp.single v 1).degree = D.degree + 1 := by simp
  refine not_lt.1 fun l => ?_
  obtain ⟨g, aux_sym_6713, q⟩ := aux_sym_7754 li h (D + Finsupp.single v 1) (e.trans_lt l)
  have := aux_sym_191 aux_sym_6713 q
  omega
theorem aux_sym_117 {t u : E} (h : ∀ v : aux_sym_9762 k E, v.aux_sym_10637 t 0 → v.aux_sym_10637 u 0) : ∃ d, AuxStruct24 k t u d := by
  refine ⟨∑ v ∈ (aux_ne_zero_lem_172 (k := k) u).toFinset, (v.aux_sym_61 u).natAbs, fun v => ?_⟩
  rcases le_or_gt 0 (v.aux_sym_61 t) with l | l
  · rw [min_eq_right l, mul_zero]
    exact h v (v.aux_sym_6017.2 (Or.inr l))
  have a : (v.aux_sym_61 u).natAbs ≤ ∑ v ∈ (aux_ne_zero_lem_172 (k := k) u).toFinset, (v.aux_sym_61 u).natAbs := by
    by_cases q : v.aux_sym_61 u = 0
    · rw [q]
      exact Nat.zero_le _
    · exact Finset.single_le_sum (f := fun v : aux_sym_9762 k E => (v.aux_sym_61 u).natAbs) (fun _ _ => Nat.zero_le _) ((Set.Finite.mem_toFinset _).2 q)
  generalize ∑ v ∈ (aux_ne_zero_lem_172 (k := k) u).toFinset, (v.aux_sym_61 u).natAbs = d at a ⊢
  have b : (d : ℤ) * v.aux_sym_61 t ≤ d * -1 := mul_le_mul_of_nonneg_left (by omega) d.cast_nonneg
  rw [min_eq_left l.le]
  exact (v.aux_lem_9524 u).mono (by omega)
open scoped IntermediateField.algebraAdjoinAdjoin in
theorem aux_decl_33 {t : E} (ht : Transcendental k t) : ∃ (ω : Fin (aux_sym_377 k t) → E) (d : Fin (aux_sym_377 k t) → ℕ), LinearIndependent k⟮t⟯ ω ∧ ∀ j, AuxStruct24 k t (ω j) (d j) := by
  have := aux_lem_3407 ht
  have h : ∀ u : E, ∃ (y : k⟮t⟯ˣ) (d : ℕ), AuxStruct24 k t (y • u) d := fun u => by
    obtain ⟨y, aux_sym_3129, q⟩ := ((IsFractionRing.isAlgebraic_iff (Algebra.adjoin k {t}) k⟮t⟯ E).2 (Algebra.IsAlgebraic.isAlgebraic u)).exists_integral_multiple
    exact ⟨Units.mk0 (algebraMap (Algebra.adjoin k {t}) k⟮t⟯ y) ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 aux_sym_3129), aux_sym_117 fun v m => v.aux_lem_10932 m q⟩
  choose y d h using h
  let b := Module.finBasis k⟮t⟯ E
  exact ⟨_, fun j => d (b j), b.linearIndependent.units_smul fun j => y (b j), fun j => h (b j)⟩

theorem aux_sym_9317 (aux_sym_8039 : aux_sym_3197.linIndepSumDef) : aux_sym_3197.auxDef_9049 := by
  intro k E _ _ _ _ _ _
  have key : ∀ t : E, Transcendental k t → ∀ (ω : Fin (aux_sym_377 k t) → E) (d : Fin (aux_sym_377 k t) → ℕ), LinearIndependent k⟮t⟯ ω → (∀ j, AuxStruct24 k t (ω j) (d j)) → aux_sym_377 k t ≤ ∑ j, d j + 1 ∧
      ∑ j, d j + 1 - aux_sym_377 k t ∈ {g | ∀ D : aux_sym_9762 k E →₀ ℕ, ∃ f : Fin (D.degree + 1 - g) → E, LinearIndependent k f ∧ ∀ i (v : aux_sym_9762 k E), v.aux_sym_10637 (f i) (-D v)} := fun t ht ω d li l => by
    have r := aux_sym_8039 k E t ht ω d li l
    obtain ⟨f, a, b⟩ := r 0
    have c := top 0 _ f a b
    refine ⟨by omega, fun D => ?_⟩
    rw [show D.degree + 1 - (∑ j, d j + 1 - aux_sym_377 k t) = D.degree + aux_sym_377 k t - ∑ j, d j by omega]
    exact r D
  obtain ⟨t₀, h₀, -⟩ := AuxNs699.out (k := k) (Φ := E)
  obtain ⟨h_step_36316, d₀, a₀, b₀⟩ := aux_decl_33 h₀
  have one : ∀ D : aux_sym_9762 k E →₀ ℕ, ∃ f : Fin (D.degree + 1 - aux_sym_2928 k E) → E, LinearIndependent k f ∧ ∀ i (v : aux_sym_9762 k E), v.aux_sym_10637 (f i) (-D v) :=
    Nat.sInf_mem ⟨_, (key t₀ h₀ h_step_36316 d₀ a₀ b₀).2⟩
  refine ⟨fun D => ⟨one D, top D, fun D' l => ?_⟩, fun v => ?_, fun t ht ω d li l => ?_⟩
  · obtain ⟨f, a, b⟩ := one D
    exact (aux_sym_7754 a b D' (by omega)).imp fun g h => ⟨h.1, fun v => (h.2 v).mono (sub_eq_add_neg _ _).le⟩
  · obtain ⟨f, a, b⟩ := one (Finsupp.single v (aux_sym_2928 k E + 1))
    have c : ∀ i, ∀ w : aux_sym_9762 k E, w ≠ v → w.aux_sym_10637 (f i) 0 := fun i w q => (b i w).mono (by simp [q])
    obtain ⟨i, q⟩ : ∃ i, ¬ v.aux_sym_10637 (f i) 0 := not_forall.1 fun h => by
      have := top 0 _ f a fun i w => (show w.aux_sym_10637 (f i) 0 from (eq_or_ne w v).elim (fun e => e ▸ h i) (c i w)).mono (by simp)
      simp only [Finsupp.degree_single, map_zero] at this
      omega
    obtain ⟨aux_sym_1305, q⟩ := not_or.1 (v.aux_sym_6017.not.1 q)
    have s := sum_eq_lem_668 (k := k) (f i)
    rw [finsum_eq_single _ v fun w m => max_eq_right (neg_nonpos.2 ((w.aux_iff_lem_29 aux_sym_1305).1 (c i w m)))] at s
    have u := (v.aux_iff_lem_29 aux_sym_1305).1 (b i v)
    rw [Finsupp.single_eq_same] at u
    exact ⟨f i, ⟨not_le.1 q, c i⟩, by omega⟩
  · obtain ⟨a, b⟩ := key t ht ω d li l
    have c : aux_sym_2928 k E ≤ _ := Nat.sInf_le b
    omega
end aux_sym_3197.AuxNs4008
