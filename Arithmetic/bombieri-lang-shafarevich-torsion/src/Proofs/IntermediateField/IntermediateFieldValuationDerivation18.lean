import Proofs.Derivation.DerivationList
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10583
open MvPolynomial AuxNs
noncomputable section
variable {k K ι : Type} [Field k] [CharZero k] [Field K] [Algebra k K] {τ : ℕ}

def AuxNs3561 (D : ι → Derivation k K K) : Prop := ∀ a b g, D a (D b g) = D b (D a g)
theorem eq_of_derivation_list_lem_3 {D : ι → Derivation k K K} (h : AuxNs3561 D) {l l' : List ι} (p : l.Perm l') (g : K) :
    aux_sym_1508 D l g = aux_sym_1508 D l' g := by
  induction p with
  | nil => rfl
  | cons x _ ih =>
    simp only [aux_sym_1508, List.foldr_cons] at ih ⊢
    rw [ih]
  | swap x y l =>
    simp only [aux_sym_1508, List.foldr_cons]
    exact h y x _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
theorem eq_of_derivation_lem_401 (D : ι → Derivation k K K) (g : K) : aux_sym_1508 D [] g = g := rfl

theorem eq_of_derivation_list_lem_5 (D : ι → Derivation k K K) (i : ι) (l : List ι) (g : K) :
    aux_sym_1508 D (i :: l) g = D i (aux_sym_1508 D l g) := rfl

theorem eq_of_derivation_list_lem (D : ι → Derivation k K K) (l : List ι) (i : ι) (g : K) :
    aux_sym_1508 D (l ++ [i]) g = aux_sym_1508 D l (D i g) := by
  unfold aux_sym_1508
  rw [List.foldr_append]
  rfl

theorem eq_of_derivation_list_lem_4 (D : ι → Derivation k K K) (l : List ι) (a b : K) :
    aux_sym_1508 D l (a + b) = aux_sym_1508 D l a + aux_sym_1508 D l b := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [eq_of_derivation_list_lem_5, eq_of_derivation_list_lem_5, eq_of_derivation_list_lem_5, ih, map_add]

theorem eq_zero_of_derivation_list_lem_3 (D : ι → Derivation k K K) (l : List ι) : aux_sym_1508 D l 0 = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [eq_of_derivation_list_lem_5, ih, map_zero]

theorem eq_of_derivation_list_lem_6 (D : ι → Derivation k K K) (l : List ι) :
    aux_sym_1508 D l 1 = if l = [] then 1 else 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [eq_of_derivation_list_lem_5, ih]
    by_cases hl : l = [] <;> simp [hl, Derivation.map_one_eq_zero]

theorem aux_lem_6594 (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] : CharZero K :=
  charZero_of_injective_algebraMap (algebraMap k K).injective

theorem finsupp_eq_of_derivation_lem {D : ι → Derivation k K K} (h : AuxNs3561 D) (α : ι →₀ ℕ) (i : ι) (g : K) :
    aux_sym_1508 D (α + Finsupp.single i 1).toMultiset.toList g = aux_sym_1508 D α.toMultiset.toList (D i g) := by
  rw [← eq_of_derivation_list_lem]
  apply eq_of_derivation_list_lem_3 h
  rw [← Multiset.coe_eq_coe, ← Multiset.coe_add, Multiset.coe_toList, Multiset.coe_toList,
    Finsupp.toMultiset_add, Finsupp.toMultiset_single, one_nsmul, Multiset.coe_singleton]

theorem prod_ne_zero_lem_12 (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (α : ι →₀ ℕ) :
    ((α.prod fun _ n => n.factorial : ℕ) : K) ≠ 0 := by
  have := aux_lem_6594 k K
  rw [Nat.cast_ne_zero, Finsupp.prod]
  exact Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.factorial_ne_zero _

theorem finsupp_prod_eq_lem_3 [Fintype ι] (β : ι →₀ ℕ) (i : ι) :
    ((β + Finsupp.single i 1).prod fun _ n => n.factorial : ℕ) = (β i + 1) * (β.prod fun _ n => n.factorial) := by
  classical
  rw [Finsupp.prod_fintype _ _ (fun _ => rfl), Finsupp.prod_fintype _ _ (fun _ => rfl),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => (β j).factorial) (Finset.mem_univ i),
    Finset.prod_congr rfl (fun j hj => by
      rw [Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm (Finset.ne_of_mem_erase hj)), add_zero])]
  simp [Nat.factorial_succ, mul_assoc]

theorem coeff_finsupp_eq_lem_5 (f : MvPowerSeries ι K) (i : ι) (α : ι →₀ ℕ) (hα : α i ≠ 0) :
    MvPowerSeries.coeff α (MvPowerSeries.X i * f) = MvPowerSeries.coeff (α - Finsupp.single i 1) f := by
  rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul,
    if_pos (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hα)), one_mul]

theorem coeff_eq_of_derivation_prod_lem_2 [Fintype ι] {D : ι → Derivation k K K} (h : AuxNs3561 D) (T : K → MvPowerSeries ι K)
    (hT : ∀ g α, MvPowerSeries.coeff α (T g) =
      aux_sym_1508 D α.toMultiset.toList g / ((α.prod fun _ n => n.factorial : ℕ) : K)) (i : ι) (g : K) (α : ι →₀ ℕ) :
    MvPowerSeries.coeff α (MvPowerSeries.X i * T (D i g)) = (α i : K) * MvPowerSeries.coeff α (T g) := by
  by_cases hα : α i = 0
  · have hle : ¬ Finsupp.single i 1 ≤ α := by rw [Finsupp.single_le_iff]; omega
    rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul, if_neg hle, hα, Nat.cast_zero, zero_mul]
  · have hle : Finsupp.single i 1 ≤ α := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hα)
    obtain ⟨β, rfl⟩ : ∃ β, α = β + Finsupp.single i 1 := ⟨α - Finsupp.single i 1, (tsub_add_cancel_of_le hle).symm⟩
    rw [coeff_finsupp_eq_lem_5 _ _ _ hα, add_tsub_cancel_right, hT, hT, finsupp_eq_of_derivation_lem h,
      finsupp_prod_eq_lem_3]
    have h1 := prod_ne_zero_lem_12 k K β
    have h2 : ((β i : K) + 1) ≠ 0 := by
      have := aux_lem_6594 k K
      exact_mod_cast Nat.succ_ne_zero (β i)
    simp only [Finsupp.add_apply, Finsupp.single_eq_same]
    push_cast
    field_simp

theorem coeff_eq_of_derivation_prod_lem [Fintype ι] {D : ι → Derivation k K K} (h : AuxNs3561 D) (T : K → MvPowerSeries ι K)
    (hT : ∀ g α, MvPowerSeries.coeff α (T g) =
      aux_sym_1508 D α.toMultiset.toList g / ((α.prod fun _ n => n.factorial : ℕ) : K))
    (h_step_23501 : ∀ a b α, MvPowerSeries.coeff α (T (a + b)) = MvPowerSeries.coeff α (T a) + MvPowerSeries.coeff α (T b))
    (α : ι →₀ ℕ) : ∀ a b, MvPowerSeries.coeff α (T (a * b)) = MvPowerSeries.coeff α (T a * T b) := by
  classical
  have := aux_lem_6594 k K
  induction α using WellFoundedLT.induction with
  | _ α ih =>
  intro a b
  by_cases h0 : α = 0
  · subst h0
    rw [MvPowerSeries.coeff_mul, Finset.HasAntidiagonal.antidiagonal_zero, Finset.sum_singleton, hT, hT, hT]
    simp [eq_of_derivation_lem_401]
  · obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp h0
    simp only [Finsupp.coe_zero, Pi.zero_apply] at hi
    have hle : Finsupp.single i 1 ≤ α := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
    have hlt : α - Finsupp.single i 1 < α := by
      refine lt_of_le_of_ne tsub_le_self fun he => ?_
      have := congrArg (fun f => f i) he
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at this
      omega
    have hK : (α i : K) ≠ 0 := Nat.cast_ne_zero.mpr hi
    apply mul_left_cancel₀ hK
    rw [← coeff_eq_of_derivation_prod_lem_2 h T hT, coeff_finsupp_eq_lem_5 _ _ _ hi, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      h_step_23501, ih _ hlt, ih _ hlt, ← coeff_finsupp_eq_lem_5 _ _ _ hi, ← coeff_finsupp_eq_lem_5 _ _ _ hi,
      show MvPowerSeries.X i * (T a * T (D i b)) = T a * (MvPowerSeries.X i * T (D i b)) by ring,
      show MvPowerSeries.X i * (T b * T (D i a)) = (MvPowerSeries.X i * T (D i a)) * T b by ring,
      MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [coeff_eq_of_derivation_prod_lem_2 h T hT, coeff_eq_of_derivation_prod_lem_2 h T hT]
    have hs : α i = p.1 i + p.2 i := by
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp, Finsupp.add_apply]
    rw [hs]
    push_cast
    ring

theorem aux_lem_27393 [Fintype ι] {D : ι → Derivation k K K} (h : AuxNs3561 D) : ∃ T : K →+* MvPowerSeries ι K, ∀ g α,
    ((α.prod fun _ n => n.factorial : ℕ) : K) * MvPowerSeries.coeff α (T g) = aux_sym_1508 D α.toMultiset.toList g := by
  have := aux_lem_6594 k K
  let T : K → MvPowerSeries ι K := fun g α =>
    aux_sym_1508 D α.toMultiset.toList g / ((α.prod fun _ n => n.factorial : ℕ) : K)
  have hT : ∀ g α, MvPowerSeries.coeff α (T g) =
      aux_sym_1508 D α.toMultiset.toList g / ((α.prod fun _ n => n.factorial : ℕ) : K) := fun _ _ => rfl
  have h_step_23501 : ∀ a b α, MvPowerSeries.coeff α (T (a + b)) =
      MvPowerSeries.coeff α (T a) + MvPowerSeries.coeff α (T b) := by
    intro a b α
    rw [hT, hT, hT, eq_of_derivation_list_lem_4, add_div]
  classical
  refine ⟨{ toFun := T, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, ?_⟩
  · ext α
    rw [hT, eq_of_derivation_list_lem_6, MvPowerSeries.coeff_one]
    by_cases hα : α = 0
    · simp [hα]
    · simp only [hα, Multiset.toList_eq_nil, if_false]
      rw [if_neg (fun h' => hα (by simpa using congrArg Multiset.toFinsupp h')), zero_div]
  · intro a b
    ext α
    exact coeff_eq_of_derivation_prod_lem h T hT h_step_23501 α a b
  · ext α
    rw [hT, eq_zero_of_derivation_list_lem_3]
    simp
  · intro a b
    ext α
    rw [map_add, h_step_23501]
  · intro g α
    change _ * MvPowerSeries.coeff α (T g) = _
    rw [hT, mul_div_cancel₀ _ (prod_ne_zero_lem_12 k K α)]
open scoped IntermediateField.algebraAdjoinAdjoin in
theorem aux_lem_25624 {s : ι → K} (hs : IsTranscendenceBasis k s) :
    Algebra.FormallyEtale (Algebra.adjoin k (Set.range s)) K := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have h1 : Algebra.FormallyEtale (Algebra.adjoin k (Set.range s))
      (IntermediateField.adjoin k (Set.range s)) := .of_isLocalization (nonZeroDivisors _)
  have := hs.isAlgebraic_field
  have h2 : Algebra.FormallyEtale (IntermediateField.adjoin k (Set.range s)) K :=
    .of_isSeparable _ _
  exact .comp _ (IntermediateField.adjoin k (Set.range s)) _

theorem derivation_eq_lem_37 [DecidableEq ι] {s : ι → K} (hs : AlgebraicIndependent k s) (a : ι) :
    ∃ d : Derivation k (Algebra.adjoin k (Set.range s)) K,
      ∀ b, d ⟨s b, Algebra.subset_adjoin ⟨b, rfl⟩⟩ = if a = b then 1 else 0 := by
  classical
  have hx : ∀ x : Algebra.adjoin k (Set.range s),
      algebraMap (Algebra.adjoin k (Set.range s)) K x = aeval s (hs.aevalEquiv.symm x) := by
    intro x
    rw [← hs.algebraMap_aevalEquiv, AlgEquiv.apply_symm_apply]
  let L : Algebra.adjoin k (Set.range s) →ₗ[k] K :=
    (aeval s).toLinearMap ∘ₗ (pderiv a).toLinearMap ∘ₗ hs.aevalEquiv.symm.toLinearMap
  have hp : ∀ p, ((pderiv a : Derivation k (MvPolynomial ι k) (MvPolynomial ι k)) :
      MvPolynomial ι k →ₗ[k] MvPolynomial ι k) p = pderiv a p := fun _ => rfl
  refine ⟨Derivation.mk' L fun x y => ?_, fun b => ?_⟩
  · simp only [L, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_mul,
      hp, Derivation.leibniz, smul_eq_mul, AlgHom.toLinearMap_apply, map_add, Algebra.smul_def, hx]
  · have hb : hs.aevalEquiv.symm ⟨s b, Algebra.subset_adjoin ⟨b, rfl⟩⟩ = X b := by
      rw [AlgEquiv.symm_apply_eq]
      apply Subtype.ext
      have := hs.algebraMap_aevalEquiv (X b)
      rw [aeval_X] at this
      exact this.symm
    show L _ = _
    simp only [L, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, hb, hp, pderiv_X,
      AlgHom.toLinearMap_apply, Pi.single_apply]
    by_cases h : a = b
    · subst h; simp
    · simp [h, Ne.symm h]

theorem aux_lem_11435 [Fintype ι] [DecidableEq ι] {s : ι → K} (hs : IsTranscendenceBasis k s) : ∃ D : ι → Derivation k K K,
    ∀ a b, D a (s b) = if a = b then 1 else 0 := by
  classical
  have := aux_lem_25624 hs
  choose d hd using fun a => derivation_eq_lem_37 hs.1 a
  refine ⟨fun a => ((LinearMap.liftBaseChange K (d a).liftKaehlerDifferential) ∘ₗ
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k
        (Algebra.adjoin k (Set.range s)) K).symm.toLinearMap).compDer
      (KaehlerDifferential.D k K), fun a b => ?_⟩
  have e : s b = algebraMap (Algebra.adjoin k (Set.range s)) K
      ⟨s b, Algebra.subset_adjoin ⟨b, rfl⟩⟩ := rfl
  rw [e]
  show (LinearMap.liftBaseChange K (d a).liftKaehlerDifferential)
    ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k (Algebra.adjoin k (Set.range s)) K).symm
      (KaehlerDifferential.D k K (algebraMap (Algebra.adjoin k (Set.range s)) K _))) = _
  rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearMap.liftBaseChange_tmul, one_smul, Derivation.liftKaehlerDifferential_comp_D, hd]
theorem eq_zero_of_intermediate_field_derivation_lem_10 (Δ : Derivation k K K) (F : IntermediateField k K) (hF : ∀ x ∈ F, Δ x = 0) (g : K)
    (hg : IsAlgebraic F g) : Δ g = 0 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  let Δ' : Derivation F K K :=
    { toFun := Δ
      map_add' := fun x y => Δ.map_add x y
      map_smul' := fun c x => by
        simp only [Algebra.smul_def, RingHom.id_apply, Δ.leibniz, smul_eq_mul]
        have : Δ (algebraMap F K c) = 0 := hF _ c.2
        rw [this, Algebra.algebraMap_self, RingHom.id_apply]; ring
      map_one_eq_zero' := Δ.map_one_eq_zero
      leibniz' := fun x y => Δ.leibniz x y }
  have hint := hg.isIntegral
  have hsep : (minpoly F g).Separable := (minpoly.irreducible hint).separable
  have h1 := Δ'.map_aeval (minpoly F g) g
  rw [minpoly.aeval, map_zero] at h1
  have h2 := hsep.aeval_derivative_ne_zero (minpoly.aeval F g)
  have h3 : Δ' g = Δ g := rfl
  rw [h3, smul_eq_mul] at h1
  exact (mul_eq_zero.mp h1.symm).resolve_left h2

theorem eq_zero_of_derivation_lem_118 {s : ι → K} (hs : IsTranscendenceBasis k s) (Δ : Derivation k K K)
    (hΔ : ∀ a, Δ (s a) = 0) (g : K) : Δ g = 0 := by
  have alg := hs.isAlgebraic_field
  refine eq_zero_of_intermediate_field_derivation_lem_10 Δ (IntermediateField.adjoin k (Set.range s)) (fun x hx => ?_) g
    (alg.isAlgebraic g)
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => obtain ⟨a, rfl⟩ := hx; exact hΔ a
  | algebraMap x => exact Δ.map_algebraMap x
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | inv x _ hx => rw [Derivation.leibniz_inv, hx, smul_zero]
  | mul x y _ _ hx hy => rw [Δ.leibniz, hx, hy, smul_zero, smul_zero, add_zero]

theorem derivation_sum_eq_lem_6 [Fintype ι] [DecidableEq ι] {s : ι → K} (hs : IsTranscendenceBasis k s) {D : ι → Derivation k K K}
    (h : ∀ a b, D a (s b) = if a = b then 1 else 0) : AuxNs3561 D ∧ ∀ (E : Derivation k K K) g, E g = ∑ a, E (s a) * D a g := by
  constructor
  · intro a b g
    have := eq_zero_of_derivation_lem_118 hs ⁅D a, D b⁆ (fun c => by
      rw [Derivation.commutator_apply, h, h]; split_ifs <;> simp) g
    rw [Derivation.commutator_apply, sub_eq_zero] at this
    exact this
  · intro E g
    have key : ∀ x, (∑ a, E (s a) • D a) x = ∑ a, E (s a) * D a x := fun x => by
      show ((Derivation.coeFnAddMonoidHom : Derivation k K K →+ (K → K)) (∑ a, E (s a) • D a)) x = _
      rw [map_sum, Finset.sum_apply]
      rfl
    have := eq_zero_of_derivation_lem_118 hs (E - ∑ a, E (s a) • D a) (fun c => by
      rw [Derivation.sub_apply, key]; simp [h]) g
    rw [Derivation.sub_apply, key, sub_eq_zero] at this
    exact this

def auxDef_8093 (v : aux_sym_9762 k K) (g : K) (x : ℝ) : Prop := g = 0 ∨ x ≤ v.aux_sym_61 g
def aux_sym_644 (v : aux_sym_9762 k K) (D : ι → Derivation k K K) (r c : ℝ) (g : K) : Prop :=
  ∀ l, auxDef_8093 v (aux_sym_1508 D l g) (-c - r * l.length)

section
variable {v : aux_sym_9762 k K} {D : ι → Derivation k K K} {r c c' : ℝ} {g g' : K}
theorem eq_of_derivation_list_lem_8 (D : ι → Derivation k K K) (l : List ι) (a : ι) (x : K) :
    aux_sym_1508 D (l ++ [a]) x = aux_sym_1508 D l (D a x) := by
  simp [aux_sym_1508, List.foldr_append]

theorem eq_of_derivation_list_lem_11 (D : ι → Derivation k K K) (l : List ι) (x y : K) :
    aux_sym_1508 D l (x + y) = aux_sym_1508 D l x + aux_sym_1508 D l y := by
  induction l with
  | nil => simp [aux_sym_1508]
  | cons a l ih =>
    have e : ∀ z : K, aux_sym_1508 D (a :: l) z = D a (aux_sym_1508 D l z) := fun z => by simp [aux_sym_1508]
    rw [e, e, e, ih, map_add]

theorem aux_iff_lem_1737 (v : aux_sym_9762 k K) (x : K) (t : ℝ) : auxDef_8093 v x t ↔ v.aux_sym_10637 x ⌈t⌉ := by
  rw [auxDef_8093, v.aux_sym_6017, Int.ceil_le]

theorem aux_lem_6373 (v : aux_sym_9762 k K) {x y : K} {t : ℝ} (hx : auxDef_8093 v x t) (hy : auxDef_8093 v y t) :
    auxDef_8093 v (x + y) t := by
  rw [aux_iff_lem_1737] at *
  exact hx.add hy

theorem aux_lem_20693 (v : aux_sym_9762 k K) {x y : K} {s t : ℝ} (hx : auxDef_8093 v x s) (hy : auxDef_8093 v y t) :
    auxDef_8093 v (x * y) (s + t) := by
  rw [aux_iff_lem_1737] at *
  exact (hx.mul hy).mono (Int.ceil_add_le s t)

theorem aux_lem_11581 (v : aux_sym_9762 k K) {x : K} {s t : ℝ} (hx : auxDef_8093 v x t) (h : s ≤ t) :
    auxDef_8093 v x s := by
  rcases hx with hx | hx
  · exact Or.inl hx
  · exact Or.inr (h.trans hx)

theorem aux_sym_644.mul (h : aux_sym_644 v D r c g) (h' : aux_sym_644 v D r c' g') : aux_sym_644 v D r (c + c') (g * g') := by
  intro l
  induction l using List.reverseRecOn generalizing c c' g g' with
  | nil =>
    have := aux_lem_20693 v (h []) (h' [])
    simp only [aux_sym_1508, List.foldr_nil, List.length_nil, Nat.cast_zero, mul_zero, sub_zero] at this ⊢
    refine aux_lem_11581 v this (le_of_eq ?_)
    ring
  | append_singleton l a ih =>
    have h_step_47264 : ∀ {c₀ : ℝ} {g₀ : K}, aux_sym_644 v D r c₀ g₀ → aux_sym_644 v D r (c₀ + r) (D a g₀) := by
      intro c₀ g₀ h₀ m
      have := h₀ (m ++ [a])
      rw [eq_of_derivation_list_lem_8] at this
      refine aux_lem_11581 v this (le_of_eq ?_)
      simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
      ring
    rw [eq_of_derivation_list_lem_8, Derivation.leibniz, smul_eq_mul, smul_eq_mul, eq_of_derivation_list_lem_11]
    have e : -(c + c') - r * ((l ++ [a]).length : ℝ) = -(c + (c' + r)) - r * (l.length : ℝ) := by
      simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
      ring
    have e' : -(c + c') - r * ((l ++ [a]).length : ℝ) = -(c' + (c + r)) - r * (l.length : ℝ) := by
      simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
      ring
    refine aux_lem_6373 v ?_ ?_
    · rw [e]; exact ih h (h_step_47264 h')
    · rw [e']
      exact ih h' (h_step_47264 h)
theorem aux_iff_lem_1345 (v : aux_sym_9762 k K) (g : K) (x : ℝ) : auxDef_8093 v g x ↔ v.aux_sym_10637 g ⌈x⌉ := by
  rw [v.aux_sym_6017, auxDef_8093, Int.ceil_le]
theorem aux_lem_18404 (v : aux_sym_9762 k K) {g : K} {x y : ℝ} (h : auxDef_8093 v g x) (hyx : y ≤ x) : auxDef_8093 v g y :=
  h.imp id (fun h => hyx.trans h)
theorem aux_lem_32876 (v : aux_sym_9762 k K) {g g' : K} {x : ℝ} (h : auxDef_8093 v g x) (h' : auxDef_8093 v g' x) :
    auxDef_8093 v (g + g') x := by
  rw [aux_iff_lem_1345] at h h' ⊢
  exact h.add h'
theorem eq_of_derivation_list_lem_7 (D : ι → Derivation k K K) (a : ι) (l : List ι) (g : K) :
    aux_sym_10583.aux_sym_1508 D (a :: l) g = D a (aux_sym_10583.aux_sym_1508 D l g) := rfl
theorem eq_of_derivation_list_lem_9 (D : ι → Derivation k K K) (l l' : List ι) (g : K) :
    aux_sym_10583.aux_sym_1508 D (l ++ l') g = aux_sym_10583.aux_sym_1508 D l (aux_sym_10583.aux_sym_1508 D l' g) := by
  simp [aux_sym_10583.aux_sym_1508, List.foldr_append]
theorem eq_of_derivation_list_lem_2 (D : ι → Derivation k K K) (l : List ι) (g g' : K) :
    aux_sym_10583.aux_sym_1508 D l (g + g') = aux_sym_10583.aux_sym_1508 D l g + aux_sym_10583.aux_sym_1508 D l g' := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [eq_of_derivation_list_lem_7, eq_of_derivation_list_lem_7, eq_of_derivation_list_lem_7, ih, map_add]
theorem alg_hom_eq_of_derivation_list_lem (D : ι → Derivation k K K) (l : List ι) (c : k) :
    ∃ c' : k, aux_sym_10583.aux_sym_1508 D l (algebraMap k K c) = algebraMap k K c' := by
  induction l with
  | nil => exact ⟨c, rfl⟩
  | cons a l ih =>
    obtain ⟨c', e⟩ := ih
    exact ⟨0, by rw [eq_of_derivation_list_lem_7, e, Derivation.map_algebraMap, map_zero]⟩
theorem aux_sym_644.add (h : aux_sym_644 v D r c g) (h' : aux_sym_644 v D r c g') : aux_sym_644 v D r c (g + g') := by
  intro l
  rw [eq_of_derivation_list_lem_2]
  exact aux_lem_32876 v (h l) (h' l)
theorem aux_sym_644.aux_sym_1508 (h : aux_sym_644 v D r c g) (a) : aux_sym_644 v D r (c + r) (D a g) := by
  intro l
  have e : aux_sym_10583.aux_sym_1508 D l (D a g) = aux_sym_10583.aux_sym_1508 D (l ++ [a]) g := by
    rw [eq_of_derivation_list_lem_9]; rfl
  rw [e]
  refine aux_lem_18404 v (h _) ?_
  rw [List.length_append, List.length_singleton]
  push_cast
  linarith
theorem aux_sym_644.mono {r' : ℝ} (h : aux_sym_644 v D r c g) (hr : r ≤ r') (hc : c ≤ c') : aux_sym_644 v D r' c' g := by
  intro l
  refine aux_lem_18404 v (h l) ?_
  have h0 : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
  have h1 : r * l.length ≤ r' * l.length := mul_le_mul_of_nonneg_right hr h0
  linarith
theorem subalgebra_iff_of_derivation_lem (v : aux_sym_9762 k K) (D : ι → Derivation k K K) (r : ℝ) :
    ∃ A : Subalgebra k K, ∀ g, g ∈ A ↔ aux_sym_644 v D r 0 g := by
  refine ⟨{ carrier := {g | aux_sym_644 v D r 0 g}
            mul_mem' := fun {a b} (ha : aux_sym_644 v D r 0 a) (hb : aux_sym_644 v D r 0 b) => by
              have := aux_sym_644.mul ha hb
              rwa [add_zero] at this
            add_mem' := fun {a b} (ha : aux_sym_644 v D r 0 a) (hb : aux_sym_644 v D r 0 b) => aux_sym_644.add ha hb
            algebraMap_mem' := fun c => ?_ }, fun g => Iff.rfl⟩
  show aux_sym_644 v D r 0 (algebraMap k K c)
  intro l
  cases l with
  | nil => exact Or.inr (by simp [aux_sym_10583.aux_sym_1508])
  | cons a l =>
    left
    obtain ⟨c', e⟩ := alg_hom_eq_of_derivation_list_lem D l c
    rw [eq_of_derivation_list_lem_7, e, Derivation.map_algebraMap]
theorem aux_iff_lem_1955 (g : K) (x : ℝ) : auxDef_8093 v g x ↔ v.aux_sym_10637 g ⌈x⌉ := by
  rw [auxDef_8093, aux_sym_9762.aux_sym_6017, Int.ceil_le]

theorem aux_lem_6986 {a b : K} {x y : ℝ} (ha : auxDef_8093 v a x) (hb : auxDef_8093 v b y) :
    auxDef_8093 v (a * b) (x + y) := by
  rw [aux_iff_lem_1955] at *
  exact (ha.mul hb).mono (Int.ceil_add_le x y)

theorem coeff_lem_70 (r : ℝ) {g h : MvPowerSeries ι K}
    (hg : ∀ α, auxDef_8093 v (MvPowerSeries.coeff α g) (-r * α.degree))
    (hh : ∀ α, auxDef_8093 v (MvPowerSeries.coeff α h) (-r * α.degree)) (α : ι →₀ ℕ) :
    auxDef_8093 v (MvPowerSeries.coeff α (g * h)) (-r * α.degree) := by
  classical
  rw [MvPowerSeries.coeff_mul, aux_iff_lem_1955]
  refine aux_sym_9762.aux_sym_10637.aux_sym_39 fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have e : -r * (α.degree : ℝ) = -r * (p.1.degree : ℝ) + -r * (p.2.degree : ℝ) := by
    rw [← hp, map_add, Nat.cast_add]; ring
  rw [e, ← aux_iff_lem_1955]
  exact aux_lem_6986 (hg p.1) (hh p.2)

theorem coeff_lem_39 (r : ℝ) {g h : MvPowerSeries ι K}
    (hg : ∀ α, auxDef_8093 v (MvPowerSeries.coeff α g) (-r * α.degree))
    (hh : ∀ α, auxDef_8093 v (MvPowerSeries.coeff α h) (-r * α.degree)) (α : ι →₀ ℕ) :
    auxDef_8093 v (MvPowerSeries.coeff α (g - h)) (-r * α.degree) := by
  rw [map_sub, aux_iff_lem_1955]
  exact ((aux_iff_lem_1955 _ _).1 (hg α)).aux_sym_60 ((aux_iff_lem_1955 _ _).1 (hh α))

theorem coeff_lem_35 (r : ℝ) {c f p : MvPowerSeries ι K}
    (h : ∀ n α, auxDef_8093 v (MvPowerSeries.coeff α (c * f ^ n)) (-r * α.degree))
    (hp : ∀ α, auxDef_8093 v (MvPowerSeries.coeff α p) (-r * α.degree)) (n j : ℕ) (α : ι →₀ ℕ) :
    auxDef_8093 v (MvPowerSeries.coeff α (c * f ^ j * (f - p) ^ n)) (-r * α.degree) := by
  induction n generalizing j α with
  | zero => simpa using h j α
  | succ n ih =>
    have e : c * f ^ j * (f - p) ^ (n + 1) =
        c * f ^ (j + 1) * (f - p) ^ n - c * f ^ j * (f - p) ^ n * p := by ring
    rw [e]
    exact coeff_lem_39 r (ih (j + 1)) (coeff_lem_70 r (ih j) hp) α

theorem coeff_eq_zero_lem_62 (m : MonomialOrder ι) {g h : MvPowerSeries ι K} {γ β : ι →₀ ℕ}
    (hg : ∀ δ, m.toSyn δ < m.toSyn γ → MvPowerSeries.coeff δ g = 0)
    (hh : ∀ δ, m.toSyn δ < m.toSyn β → MvPowerSeries.coeff δ h = 0) :
    (∀ δ, m.toSyn δ < m.toSyn (γ + β) → MvPowerSeries.coeff δ (g * h) = 0) ∧
      MvPowerSeries.coeff (γ + β) (g * h) = MvPowerSeries.coeff γ g * MvPowerSeries.coeff β h := by
  classical
  constructor
  · intro δ hδ
    rw [MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rcases lt_or_ge (m.toSyn p.1) (m.toSyn γ) with h1 | h1
    · rw [hg _ h1, zero_mul]
    rcases lt_or_ge (m.toSyn p.2) (m.toSyn β) with h2 | h2
    · rw [hh _ h2, mul_zero]
    exfalso
    have : m.toSyn (γ + β) ≤ m.toSyn δ := by
      rw [← hp, map_add, map_add]; exact add_le_add h1 h2
    exact absurd hδ (not_lt.2 this)
  · rw [MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_single (γ, β) ?_ ?_
    · intro p hp aux_sym_8036
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rcases lt_or_ge (m.toSyn p.1) (m.toSyn γ) with h1 | h1
      · rw [hg _ h1, zero_mul]
      rcases lt_or_ge (m.toSyn p.2) (m.toSyn β) with h2 | h2
      · rw [hh _ h2, mul_zero]
      exfalso
      have hs : m.toSyn p.1 + m.toSyn p.2 = m.toSyn γ + m.toSyn β := by
        rw [← map_add, ← map_add, hp]
      rcases h1.lt_or_eq with h1 | h1
      · have := add_lt_add_of_lt_of_le h1 h2
        rw [hs] at this
        exact lt_irrefl _ this
      · have h_step_48525 : p.1 = γ := (m.toSyn.injective h1).symm
        have h2' : p.2 = β := by
          rw [h_step_48525] at hp
          exact add_left_cancel hp
        exact aux_sym_8036 (Prod.ext h_step_48525 h2')
    · intro hn
      exact (hn (by rw [Finset.HasAntidiagonal.mem_antidiagonal])).elim

theorem coeff_eq_zero_lem_43 (m : MonomialOrder ι) {c q : MvPowerSeries ι K} {γ β : ι →₀ ℕ}
    (hc : ∀ δ, m.toSyn δ < m.toSyn γ → MvPowerSeries.coeff δ c = 0)
    (hq : ∀ δ, m.toSyn δ < m.toSyn β → MvPowerSeries.coeff δ q = 0) (n : ℕ) :
    (∀ δ, m.toSyn δ < m.toSyn (γ + n • β) → MvPowerSeries.coeff δ (c * q ^ n) = 0) ∧
      MvPowerSeries.coeff (γ + n • β) (c * q ^ n) =
        MvPowerSeries.coeff γ c * MvPowerSeries.coeff β q ^ n := by
  induction n with
  | zero => simpa using hc
  | succ n ih =>
    have e : γ + (n + 1) • β = (γ + n • β) + β := by rw [succ_nsmul, add_assoc]
    rw [e]
    have := coeff_eq_zero_lem_62 m ih.1 hq
    rw [ih.2] at this
    simpa only [pow_succ, mul_assoc] using this

theorem coeff_lem_84 [Fintype ι] (r : ℝ) (c f : MvPowerSeries ι K) (hc : c ≠ 0)
    (h : ∀ n α, auxDef_8093 v (MvPowerSeries.coeff α (c * f ^ n)) (-r * α.degree)) (α) :
    auxDef_8093 v (MvPowerSeries.coeff α f) (-r * α.degree) := by
  classical
  by_contra h_step_21078
  obtain ⟨_⟩ : Nonempty (LinearOrder ι) :=
    ⟨LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective⟩
  let m : MonomialOrder ι := MonomialOrder.degLex
  obtain ⟨s, hs, h_step_23720⟩ := WellFounded.has_min wellFounded_lt
    {s : m.syn | MvPowerSeries.coeff (m.toSyn.symm s) c ≠ 0} (by
      obtain ⟨a, ha⟩ := (MvPowerSeries.ne_zero_iff_exists_coeff_ne_zero c).1 hc
      refine ⟨m.toSyn a, ?_⟩
      rw [Set.mem_ofPred_eq, AddEquiv.symm_apply_apply]
      exact ha)
  obtain ⟨t, ht, htmin⟩ := WellFounded.has_min wellFounded_lt
    {t : m.syn | ¬ auxDef_8093 v (MvPowerSeries.coeff (m.toSyn.symm t) f)
      (-r * (m.toSyn.symm t).degree)} (by
      refine ⟨m.toSyn α, ?_⟩
      rw [Set.mem_ofPred_eq, AddEquiv.symm_apply_apply]
      exact h_step_21078)
  rw [Set.mem_ofPred_eq] at hs ht
  have h_step_34663 : ∀ δ, m.toSyn δ < m.toSyn (m.toSyn.symm s) → MvPowerSeries.coeff δ c = 0 := by
    intro δ hδ
    rw [AddEquiv.apply_symm_apply] at hδ
    by_contra aux_sym_8036
    refine h_step_23720 (m.toSyn δ) ?_ hδ
    rw [Set.mem_ofPred_eq, AddEquiv.symm_apply_apply]
    exact aux_sym_8036
  have h_step_52168 : ∀ δ, m.toSyn δ < t → auxDef_8093 v (MvPowerSeries.coeff δ f) (-r * δ.degree) := by
    intro δ hδ
    by_contra aux_sym_8036
    refine htmin (m.toSyn δ) ?_ hδ
    rw [Set.mem_ofPred_eq, AddEquiv.symm_apply_apply]
    exact aux_sym_8036
  let q : MvPowerSeries ι K := fun δ => if m.toSyn δ < t then 0 else MvPowerSeries.coeff δ f
  have hqc : ∀ δ, MvPowerSeries.coeff δ q =
      if m.toSyn δ < t then 0 else MvPowerSeries.coeff δ f := fun δ => by
    rw [MvPowerSeries.coeff_apply]
  have hp : ∀ δ, auxDef_8093 v (MvPowerSeries.coeff δ (f - q)) (-r * δ.degree) := by
    intro δ
    rw [map_sub, hqc]
    split_ifs with hδ
    · rw [sub_zero]; exact h_step_52168 δ hδ
    · rw [sub_self]; exact Or.inl rfl
  have h_step_9736 : ∀ n δ, auxDef_8093 v (MvPowerSeries.coeff δ (c * q ^ n)) (-r * δ.degree) := by
    intro n δ
    have := coeff_lem_35 r h hp n 0 δ
    rwa [pow_zero, mul_one, sub_sub_cancel] at this
  have h_step_41990 : ∀ δ, m.toSyn δ < m.toSyn (m.toSyn.symm t) → MvPowerSeries.coeff δ q = 0 := by
    intro δ hδ
    rw [AddEquiv.apply_symm_apply] at hδ
    rw [hqc, if_pos hδ]
  have hqf : MvPowerSeries.coeff (m.toSyn.symm t) q = MvPowerSeries.coeff (m.toSyn.symm t) f := by
    rw [hqc, AddEquiv.apply_symm_apply, if_neg (lt_irrefl t)]
  have aux_sym_706 : MvPowerSeries.coeff (m.toSyn.symm t) f ≠ 0 := fun e => ht (Or.inl e)
  have hlt : (v.aux_sym_61 (MvPowerSeries.coeff (m.toSyn.symm t) f) : ℝ) <
      -r * (m.toSyn.symm t).degree := by
    by_contra hle
    exact ht (Or.inr (not_lt.1 hle))
  have key : ∀ n : ℕ, -r * (((m.toSyn.symm s).degree : ℝ) + n * (m.toSyn.symm t).degree) ≤
      (v.aux_sym_61 (MvPowerSeries.coeff (m.toSyn.symm s) c) : ℝ) +
        n * v.aux_sym_61 (MvPowerSeries.coeff (m.toSyn.symm t) f) := by
    intro n
    have h1 := h_step_9736 n (m.toSyn.symm s + n • m.toSyn.symm t)
    rw [(coeff_eq_zero_lem_43 m h_step_34663 h_step_41990 n).2, hqf] at h1
    have h2 := h1.resolve_left (mul_ne_zero hs (pow_ne_zero n aux_sym_706))
    rw [v.aux_lem_136 hs (pow_ne_zero n aux_sym_706), v.aux_lem_108, map_add, map_nsmul, smul_eq_mul] at h2
    push_cast at h2
    exact h2
  obtain ⟨n, hn⟩ := exists_nat_gt
    (((v.aux_sym_61 (MvPowerSeries.coeff (m.toSyn.symm s) c) : ℝ) + r * (m.toSyn.symm s).degree) /
      (-r * (m.toSyn.symm t).degree - v.aux_sym_61 (MvPowerSeries.coeff (m.toSyn.symm t) f)))
  rw [div_lt_iff₀ (by linarith)] at hn
  have := key n
  nlinarith
theorem prod_ne_zero_lem_5 (v : aux_sym_9762 k K) (α : ι →₀ ℕ) :
    ((α.prod fun _ n => n.factorial : ℕ) : K) ≠ 0 ∧ v.aux_sym_61 ((α.prod fun _ n => n.factorial : ℕ) : K) = 0 := by
  have h : ((α.prod fun _ n => n.factorial : ℕ) : K) =
      algebraMap k K ((α.prod fun _ n => n.factorial : ℕ) : k) :=
    (map_natCast (algebraMap k K) _).symm
  refine ⟨?_, by rw [h, v.alg_hom_eq_zero_lem_20]⟩
  rw [h]
  refine (map_ne_zero _).2 (Nat.cast_ne_zero.2 ?_)
  unfold Finsupp.prod
  exact (Finset.prod_pos fun i _ => Nat.factorial_pos _).ne'

theorem aux_eq_lem_14297 (α : ι →₀ ℕ) : (α.toMultiset.toList.length : ℝ) = (α.degree : ℝ) := by
  rw [Multiset.length_toList, Finsupp.card_toMultiset]
  rfl

theorem aux_iff_lem_765 (v : aux_sym_9762 k K) (n x : K) (t : ℝ) (hn : n ≠ 0) (ho : v.aux_sym_61 n = 0) :
    auxDef_8093 v (n * x) t ↔ auxDef_8093 v x t := by
  by_cases hx : x = 0
  · simp [auxDef_8093, hx]
  · simp [auxDef_8093, hx, hn, v.aux_lem_136 hn hx, ho]

theorem coeff_iff_of_derivation_ring_hom_lem [Fintype ι] (v : aux_sym_9762 k K) (D : ι → Derivation k K K) (r : ℝ) (hD : AuxNs3561 D)
    (T : K →+* MvPowerSeries ι K)
    (hT : ∀ g α, ((α.prod fun _ n => n.factorial : ℕ) : K) * MvPowerSeries.coeff α (T g) =
      aux_sym_1508 D α.toMultiset.toList g)
    (x : K) : aux_sym_644 v D r 0 x ↔ ∀ α, auxDef_8093 v (MvPowerSeries.coeff α (T x)) (-r * α.degree) := by
  constructor
  · intro h α
    obtain ⟨h1, h2⟩ := prod_ne_zero_lem_5 v α
    rw [← aux_iff_lem_765 v _ _ _ h1 h2, hT]
    have := h α.toMultiset.toList
    rw [aux_eq_lem_14297] at this
    simpa using this
  · intro h l
    classical
    have hp : l.Perm (Multiset.toFinsupp (l : Multiset ι)).toMultiset.toList := by
      rw [← Multiset.coe_eq_coe, Multiset.coe_toList, Multiset.toFinsupp_toMultiset]
    have hl : (l.length : ℝ) = (Multiset.toFinsupp (l : Multiset ι)).degree := by
      rw [hp.length_eq, aux_eq_lem_14297]
    obtain ⟨h1, h2⟩ := prod_ne_zero_lem_5 v (Multiset.toFinsupp (l : Multiset ι))
    rw [eq_of_derivation_list_lem_3 hD hp, ← hT, aux_iff_lem_765 v _ _ _ h1 h2, hl]
    simpa using h (Multiset.toFinsupp (l : Multiset ι))

theorem mem_of_subalgebra_lem_26 (A : Subalgebra k K) (g : K) (hg : IsIntegral A g) (b : K) (hb : b ∈ A)
    (hbg : b * g ∈ A) : ∃ N : ℕ, ∀ n : ℕ, b ^ N * g ^ n ∈ A := by
  obtain ⟨p, hp, hpg⟩ := hg
  refine ⟨p.natDegree, fun n => ?_⟩
  have hp1 : p ≠ 1 := by
    rintro rfl
    simp at hpg
  have hq := Polynomial.aeval_modByMonic_eq_self_of_root (p := (Polynomial.X : Polynomial A) ^ n) (q := p) (x := g)
    (by rwa [Polynomial.aeval_def])
  have hd := Polynomial.natDegree_modByMonic_lt ((Polynomial.X : Polynomial A) ^ n) hp hp1
  rw [Polynomial.aeval_eq_sum_range' hd, map_pow, Polynomial.aeval_X] at hq
  rw [← hq, Finset.mul_sum]
  refine Subalgebra.sum_mem _ fun i hi => ?_
  have hi' : i ≤ p.natDegree := (Finset.mem_range.1 hi).le
  rw [Subalgebra.smul_def, smul_eq_mul, ← pow_sub_mul_pow b hi']
  have e : b ^ (p.natDegree - i) * b ^ i * (((Polynomial.modByMonic (Polynomial.X ^ n) p).coeff i : A) * g ^ i) =
      ((Polynomial.modByMonic (Polynomial.X ^ n) p).coeff i : A) * (b ^ (p.natDegree - i) * (b * g) ^ i) := by
    ring
  rw [e]
  exact Subalgebra.mul_mem _ (Subtype.mem _) (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hb _)
    (Subalgebra.pow_mem _ hbg _))

theorem aux_sym_644.aux_lem_526 [Fintype ι] (hD : AuxNs3561 D) (A : Subalgebra k K) (hA : ∀ a ∈ A, aux_sym_644 v D r 0 a) (hg : IsIntegral A g)
    (hb : ∃ b ∈ A, b ≠ 0 ∧ b * g ∈ A) : aux_sym_644 v D r 0 g := by
  obtain ⟨T, hT⟩ := aux_lem_27393 hD
  obtain ⟨b, h_step_11398, aux_sym_989, hbg⟩ := hb
  obtain ⟨N, hN⟩ := mem_of_subalgebra_lem_26 A g hg b h_step_11398 hbg
  rw [coeff_iff_of_derivation_ring_hom_lem v D r hD T hT]
  refine coeff_lem_84 r (T (b ^ N)) (T g) ((map_ne_zero T).2 (pow_ne_zero _ aux_sym_989)) (fun n α => ?_)
  rw [← map_pow, ← map_mul]
  exact (coeff_iff_of_derivation_ring_hom_lem v D r hD T hT _).1 (hA _ (hN n)) α
theorem aux_lem_28520 (v : aux_sym_9762 k K) (y : K) (x x' : ℝ) (h : auxDef_8093 v y x) (hx : x' ≤ x) :
    auxDef_8093 v y x' := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (le_trans hx h)

theorem alg_hom_iff_lem_35 (v : aux_sym_9762 k K) (c : k) (hc : c ≠ 0) (y : K) (x : ℝ) :
    auxDef_8093 v (algebraMap k K c * y) x ↔ auxDef_8093 v y x := by
  have hc' : algebraMap k K c ≠ 0 := by simpa using hc
  by_cases hy : y = 0
  · simp [auxDef_8093, hy]
  · simp only [auxDef_8093, mul_eq_zero, hc', hy, false_or, v.aux_lem_136 hc' hy, aux_sym_9762.alg_hom_eq_zero_lem_20, zero_add]

theorem aux_eq_lem_5533 (α : ι →₀ ℕ) : (α.toMultiset.toList.length : ℝ) = (α.degree : ℝ) := by
  rw [Multiset.length_toList, Finsupp.card_toMultiset]
  rfl

theorem alg_hom_prod_ne_zero_lem (α : ι →₀ ℕ) :
    ((α.prod fun _ n => n.factorial : ℕ) : K) = algebraMap k K ((α.prod fun _ n => n.factorial : ℕ) : k) ∧
      ((α.prod fun _ n => n.factorial : ℕ) : k) ≠ 0 := by
  refine ⟨(map_natCast (algebraMap k K) _).symm, ?_⟩
  rw [Nat.cast_ne_zero]
  exact Finset.prod_ne_zero_iff.2 fun i _ => Nat.factorial_ne_zero _

theorem aux_sym_2329 (v : aux_sym_9762 k K) (D : ι → Derivation k K K) (r C : ℝ)
    (T : K →+* MvPowerSeries ι K)
    (hT : ∀ g α, ((α.prod fun _ n => n.factorial : ℕ) : K) * MvPowerSeries.coeff α (T g) =
      aux_sym_1508 D α.toMultiset.toList g)
    (x : K) (hx : aux_sym_644 v D r C x) (α : ι →₀ ℕ) :
    auxDef_8093 v (MvPowerSeries.coeff α (T x)) (-C - r * α.degree) := by
  obtain ⟨h1, h2⟩ := alg_hom_prod_ne_zero_lem (k := k) (K := K) α
  have := hx α.toMultiset.toList
  rw [← hT, h1, alg_hom_iff_lem_35 v _ h2, aux_eq_lem_5533] at this
  exact this

theorem of_derivation_ring_hom_lem_5 (v : aux_sym_9762 k K) (D : ι → Derivation k K K) (r : ℝ) (hD : AuxNs3561 D)
    (T : K →+* MvPowerSeries ι K)
    (hT : ∀ g α, ((α.prod fun _ n => n.factorial : ℕ) : K) * MvPowerSeries.coeff α (T g) =
      aux_sym_1508 D α.toMultiset.toList g)
    (g : K) (h : ∀ α : ι →₀ ℕ, auxDef_8093 v (MvPowerSeries.coeff α (T g)) (-r * α.degree)) : aux_sym_644 v D r 0 g := by
  classical
  intro l
  set α : ι →₀ ℕ := Multiset.toFinsupp (l : Multiset ι) with hα
  have hm : α.toMultiset = (l : Multiset ι) := Multiset.toFinsupp_toMultiset _
  have hp : α.toMultiset.toList.Perm l := by
    rw [← Multiset.coe_eq_coe, Multiset.coe_toList, hm]
  have hlen : (l.length : ℝ) = (α.degree : ℝ) := by
    rw [← aux_eq_lem_5533, hp.length_eq]
  rw [← eq_of_derivation_list_lem_3 hD hp, ← hT, (alg_hom_prod_ne_zero_lem (k := k) (K := K) α).1,
    alg_hom_iff_lem_35 v _ (alg_hom_prod_ne_zero_lem (k := k) (K := K) α).2, hlen]
  simpa using h α

theorem le_of_derivation_list_lem (v : aux_sym_9762 k K) (D : ι → Derivation k K K) (r : ℝ) [Fintype ι] (g : K) (s₀ : ℕ)
    (h : ∀ l : List ι, s₀ ≤ l.length → auxDef_8093 v (aux_sym_10583.aux_sym_1508 D l g) (-r * l.length)) :
    ∃ C : ℝ, 0 ≤ C ∧ aux_sym_644 v D r C g := by
  obtain ⟨M, hM⟩ := ((List.finite_length_lt ι s₀).image
    (fun l : List ι => -(v.aux_sym_61 (aux_sym_1508 D l g) : ℝ) - r * l.length)).bddAbove
  refine ⟨max M 0, le_max_right _ _, fun l => ?_⟩
  rcases lt_or_ge l.length s₀ with hl | hl
  · by_cases h0 : aux_sym_1508 D l g = 0
    · exact Or.inl h0
    · refine Or.inr ?_
      have := hM ⟨l, hl, rfl⟩
      have := le_max_left M 0
      linarith
  · exact aux_lem_28520 v _ _ _ (h l hl) (by linarith [le_max_right M 0])

theorem exists_of_derivation_subalgebra_lem (v : aux_sym_9762 k K) (D : ι → Derivation k K K) (r : ℝ) (A : Subalgebra k K)
    (hA : ∀ a ∈ A, aux_sym_644 v D r 0 a) (g : K) (hg : IsIntegral A g) (C : ℝ) (hC : 0 ≤ C)
    (h_step_46364 : aux_sym_644 v D r C g) : ∃ C' : ℝ, ∀ n : ℕ, aux_sym_644 v D r C' (g ^ n) := by
  obtain ⟨p, aux_sym_6094, hp⟩ := hg
  have hp' : Polynomial.aeval g p = 0 := by rwa [Polynomial.aeval_def]
  have hj : ∀ j : ℕ, aux_sym_644 v D r (j * C) (g ^ j) := by
    intro j
    induction j with
    | zero => simpa using hA 1 A.one_mem
    | succ j ih =>
      rw [pow_succ]
      have := ih.mul h_step_46364
      rwa [Nat.cast_succ, add_mul, one_mul]
  refine ⟨p.natDegree * C, fun n => ?_⟩
  have e : g ^ n = Polynomial.aeval g ((Polynomial.X ^ n) %ₘ p) := by
    simp [Polynomial.modByMonic_eq_sub_mul_div _ p, hp']
  rw [e, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_modByMonic_le _ aux_sym_6094))]
  refine Finset.sum_induction _ (aux_sym_644 v D r (p.natDegree * C)) (fun a b ha hb => ha.add hb)
    ((hA 0 A.zero_mem).mono le_rfl (by positivity)) (fun j hj' => ?_)
  have h_step_3397 : (j : ℝ) ≤ p.natDegree := by
    exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hj')
  rw [Algebra.smul_def]
  have := (hA _ ((Polynomial.X ^ n %ₘ p).coeff j).2).mul (hj j)
  exact this.mono le_rfl (by nlinarith)

theorem aux_sym_644.aux_lem_14025 [Fintype ι] (hD : AuxNs3561 D) (A : Subalgebra k K) (hA : ∀ a ∈ A, aux_sym_644 v D r 0 a) (hg : IsIntegral A g)
    (s₀ : ℕ) (h : ∀ l : List ι, s₀ ≤ l.length → auxDef_8093 v (aux_sym_10583.aux_sym_1508 D l g) (-r * l.length)) : aux_sym_644 v D r 0 g := by
  obtain ⟨T, hT⟩ := aux_lem_27393 hD
  obtain ⟨C, aux_sym_9176, hC⟩ := le_of_derivation_list_lem v D r g s₀ h
  obtain ⟨C', hC'⟩ := exists_of_derivation_subalgebra_lem v D r A hA g hg C aux_sym_9176 hC
  have hw : v.aux_sym_4795 ^ ⌈C'⌉₊ ≠ 0 := pow_ne_zero _ v.aux_ne_zero_lem_451
  apply of_derivation_ring_hom_lem_5 v D r hD T hT g
  refine coeff_lem_84 r (MvPowerSeries.C (v.aux_sym_4795 ^ ⌈C'⌉₊)) (T g) ?_ ?_
  · intro e
    exact hw (MvPowerSeries.C_injective (by rw [e, map_zero]))
  · intro n α
    rw [← map_pow, MvPowerSeries.coeff_C_mul]
    rcases aux_sym_2329 v D r C' T hT (g ^ n) (hC' n) α with h0 | h1
    · left
      rw [h0, mul_zero]
    · by_cases hy : MvPowerSeries.coeff α (T (g ^ n)) = 0
      · left
        rw [hy, mul_zero]
      · right
        rw [v.aux_lem_136 hw hy, aux_sym_9762.aux_lem_108, aux_sym_9762.aux_eq_lem_12366]
        have : C' ≤ (⌈C'⌉₊ : ℝ) := Nat.le_ceil _
        push_cast
        linarith
theorem aux_sym_541 (x : K) : aux_sym_10583.aux_sym_1508 D [] x = x := rfl

theorem eq_of_list_lem_123 (a : ι) (l : List ι) (x : K) :
    aux_sym_10583.aux_sym_1508 D (a :: l) x = D a (aux_sym_10583.aux_sym_1508 D l x) := rfl

theorem eq_of_list_lem_51 (l : List ι) (a : ι) (x : K) :
    aux_sym_10583.aux_sym_1508 D (l ++ [a]) x = aux_sym_10583.aux_sym_1508 D l (D a x) := by
  simp [aux_sym_10583.aux_sym_1508, List.foldr_append]

theorem eq_of_list_lem_74 (l : List ι) (x y : K) :
    aux_sym_10583.aux_sym_1508 D l (x + y) = aux_sym_10583.aux_sym_1508 D l x + aux_sym_10583.aux_sym_1508 D l y := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [eq_of_list_lem_123, eq_of_list_lem_123, eq_of_list_lem_123, ih, map_add]

theorem eq_of_list_lem_85 (l : List ι) (x : K) : aux_sym_10583.aux_sym_1508 D l (-x) = -aux_sym_10583.aux_sym_1508 D l x := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [eq_of_list_lem_123, eq_of_list_lem_123, ih, map_neg]

theorem eq_zero_of_list_lem_22 (l : List ι) : aux_sym_10583.aux_sym_1508 D l (0 : K) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [eq_of_list_lem_123, ih, map_zero]

theorem alg_hom_eq_zero_of_list_lem (a : ι) (l : List ι) (x : k) :
    aux_sym_10583.aux_sym_1508 D (a :: l) (algebraMap k K x) = 0 := by
  induction l generalizing a with
  | nil => rw [eq_of_list_lem_123, aux_sym_541]; exact (D a).map_algebraMap x
  | cons b l ih => rw [eq_of_list_lem_123, ih, map_zero]

theorem aux_iff_lem_366 (x : K) (t : ℝ) : auxDef_8093 v x t ↔ v.aux_sym_10637 x ⌈t⌉ := by
  rw [v.aux_sym_6017, auxDef_8093, Int.ceil_le]

theorem aux_lem_21759 {x y : K} {t : ℝ} (hx : auxDef_8093 v x t) (hy : auxDef_8093 v y t) : auxDef_8093 v (x + y) t := by
  rw [aux_iff_lem_366] at *; exact hx.add hy

theorem aux_lem_8040 {x : K} {t : ℝ} (hx : auxDef_8093 v x t) : auxDef_8093 v (-x) t := by
  rw [aux_iff_lem_366] at *; exact hx.aux_sym_191

theorem aux_lem_11180 {x y : K} {t t' : ℝ} (hx : auxDef_8093 v x t) (hy : auxDef_8093 v y t') :
    auxDef_8093 v (x * y) (t + t') := by
  rw [aux_iff_lem_366] at *; exact (hx.mul hy).mono (Int.ceil_add_le t t')

theorem aux_lem_8597 {x : K} {t t' : ℝ} (h : auxDef_8093 v x t) (ht : t' ≤ t) : auxDef_8093 v x t' := by
  rw [aux_iff_lem_366] at *; exact h.mono (Int.ceil_mono ht)

theorem aux_lem_21145 {x : K} {t : ℝ} (h : v.aux_sym_10637 x 0) (ht : t ≤ 0) : auxDef_8093 v x t :=
  aux_lem_8597 (by rw [aux_iff_lem_366, Int.ceil_zero]; exact h) ht

theorem aux_lem_11532 {x y : K} {t : ℝ} (hx : x ≠ 0) (h : auxDef_8093 v (x * y) t) :
    auxDef_8093 v y (t - v.aux_sym_61 x) := by
  rcases eq_or_ne y 0 with hy | hy
  · exact Or.inl hy
  rcases h with h | h
  · exact absurd h (mul_ne_zero hx hy)
  · right; rw [v.aux_lem_136 hx hy] at h; push_cast at h; linarith

theorem list_le_lem_11 {m n : ℕ} {s c : ℝ} {x : K} (hmn : m ≤ n)
    (h : ∀ l : List ι, l.length ≤ n → auxDef_8093 v (aux_sym_10583.aux_sym_1508 D l x) (-c - s * l.length)) :
    ∀ l : List ι, l.length ≤ m → auxDef_8093 v (aux_sym_10583.aux_sym_1508 D l x) (-c - s * l.length) :=
  fun l hl => h l (hl.trans hmn)

theorem list_le_lem_18 {n : ℕ} {s c c' : ℝ} {x : K} (hc : c ≤ c')
    (h : ∀ l : List ι, l.length ≤ n → auxDef_8093 v (aux_sym_10583.aux_sym_1508 D l x) (-c - s * l.length)) :
    ∀ l : List ι, l.length ≤ n → auxDef_8093 v (aux_sym_10583.aux_sym_1508 D l x) (-c' - s * l.length) :=
  fun l hl => aux_lem_8597 (h l hl) (by linarith)

theorem list_le_lem_15 {n : ℕ} {s c : ℝ} :
    ∀ l : List ι, l.length ≤ n → auxDef_8093 v (aux_sym_10583.aux_sym_1508 D l (0 : K)) (-c - s * l.length) :=
  fun l _ => Or.inl (eq_zero_of_list_lem_22 l)

theorem list_le_lem_5 {n : ℕ} {s c : ℝ} {x y : K}
    (hx : ∀ l : List ι, l.length ≤ n → auxDef_8093 v (aux_sym_10583.aux_sym_1508 D l x) (-c - s * l.length))
    (hy : ∀ l : List ι, l.length ≤ n → auxDef_8093 v (aux_sym_10583.aux_sym_1508 D l y) (-c - s * l.length)) :
    ∀ l : List ι, l.length ≤ n → auxDef_8093 v (aux_sym_10583.aux_sym_1508 D l (x + y)) (-c - s * l.length) := fun l hl => by
  rw [eq_of_list_lem_74]; exact aux_lem_21759 (hx l hl) (hy l hl)

theorem list_le_lem_2 {n : ℕ} {s c : ℝ} {x y : K}
    (hx : ∀ l : List ι, l.length ≤ n → auxDef_8093 v (aux_sym_10583.aux_sym_1508 D l x) (-c - s * l.length))
    (hy : ∀ l : List ι, l.length ≤ n → auxDef_8093 v (aux_sym_10583.aux_sym_1508 D l y) (-c - s * l.length)) :
    ∀ l : List ι, l.length ≤ n → auxDef_8093 v (aux_sym_10583.aux_sym_1508 D l (x - y)) (-c - s * l.length) := fun l hl => by
  rw [sub_eq_add_neg, eq_of_list_lem_74, eq_of_list_lem_85]
  exact aux_lem_21759 (hx l hl) (aux_lem_8040 (hy l hl))

theorem list_sum_le_of_finset_lem_2 {α : Type} {n : ℕ} {s c : ℝ} (S : Finset α) (f : α → K)
    (h : ∀ j ∈ S, ∀ l : List ι, l.length ≤ n → auxDef_8093 v (aux_sym_10583.aux_sym_1508 D l (f j)) (-c - s * l.length)) :
    ∀ l : List ι, l.length ≤ n → auxDef_8093 v (aux_sym_10583.aux_sym_1508 D l (∑ j ∈ S, f j)) (-c - s * l.length) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using list_le_lem_15
  | insert j S hj ih =>
    rw [Finset.sum_insert hj]
    exact list_le_lem_5 (h j (by simp)) (ih fun i hi => h i (by simp [hi]))

theorem list_iff_lem_4 {s c : ℝ} {x : K} :
    (∀ l : List ι, l.length ≤ 0 → auxDef_8093 v (aux_sym_10583.aux_sym_1508 D l x) (-c - s * l.length)) ↔ auxDef_8093 v x (-c) := by
  constructor
  · intro h; simpa [aux_sym_541] using h [] (le_refl _)
  · intro h l hl
    obtain rfl : l = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hl)
    simpa [aux_sym_541] using h

theorem list_iff_lem {n : ℕ} {s c : ℝ} {x : K} :
    (∀ l : List ι, l.length ≤ n + 1 → auxDef_8093 v (aux_sym_10583.aux_sym_1508 D l x) (-c - s * l.length)) ↔
      auxDef_8093 v x (-c) ∧ ∀ a, ∀ l : List ι, l.length ≤ n → auxDef_8093 v (aux_sym_10583.aux_sym_1508 D l (D a x)) (-(c + s) - s * l.length) := by
  constructor
  · intro h
    refine ⟨by simpa [aux_sym_541] using h [] (Nat.zero_le _), fun a l hl => ?_⟩
    have := h (l ++ [a]) (by simp; omega)
    rw [eq_of_list_lem_51] at this
    refine aux_lem_8597 this (le_of_eq ?_)
    push_cast [List.length_append, List.length_singleton]; ring
  · rintro ⟨h0, h1⟩ l hl
    rcases List.eq_nil_or_concat' l with rfl | ⟨L, b, rfl⟩
    · simpa [aux_sym_541] using h0
    · rw [eq_of_list_lem_51]
      have := h1 b L (by simp at hl; omega)
      refine aux_lem_8597 this (le_of_eq ?_)
      push_cast [List.length_append, List.length_singleton]; ring

theorem list_le_lem_13 (n : ℕ) : ∀ {s c c' : ℝ} {x y : K},
    (∀ l : List ι, l.length ≤ n → auxDef_8093 v (aux_sym_10583.aux_sym_1508 D l x) (-c - s * l.length)) →
    (∀ l : List ι, l.length ≤ n → auxDef_8093 v (aux_sym_10583.aux_sym_1508 D l y) (-c' - s * l.length)) →
    ∀ l : List ι, l.length ≤ n → auxDef_8093 v (aux_sym_10583.aux_sym_1508 D l (x * y)) (-(c + c') - s * l.length) := by
  induction n with
  | zero =>
    intro s c c' x y hx hy
    rw [list_iff_lem_4] at *
    exact aux_lem_8597 (aux_lem_11180 hx hy) (le_of_eq (by ring))
  | succ n ih =>
    intro s c c' x y hx hy
    have hx' := list_iff_lem.1 hx
    have hy' := list_iff_lem.1 hy
    refine list_iff_lem.2 ⟨aux_lem_8597 (aux_lem_11180 hx'.1 hy'.1)
      (le_of_eq (by ring)), fun a => ?_⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact list_le_lem_5
      (list_le_lem_18 (le_of_eq (by ring)) (ih (list_le_lem_11 (Nat.le_succ n) hx) (hy'.2 a)))
      (list_le_lem_18 (le_of_eq (by ring)) (ih (list_le_lem_11 (Nat.le_succ n) hy) (hx'.2 a)))

theorem list_le_lem_8 {n : ℕ} {s e : ℝ} {x y : K}
    (hx : (∀ l : List ι, l.length ≤ n + 1 → auxDef_8093 v (aux_sym_10583.aux_sym_1508 D l x) (-0 - s * l.length)) ∧
      ∀ a, ∀ l : List ι, l.length ≤ n → auxDef_8093 v (aux_sym_10583.aux_sym_1508 D l (D a x)) (-(s - e) - s * l.length))
    (hy : (∀ l : List ι, l.length ≤ n + 1 → auxDef_8093 v (aux_sym_10583.aux_sym_1508 D l y) (-0 - s * l.length)) ∧
      ∀ a, ∀ l : List ι, l.length ≤ n → auxDef_8093 v (aux_sym_10583.aux_sym_1508 D l (D a y)) (-(s - e) - s * l.length)) :
    (∀ l : List ι, l.length ≤ n + 1 → auxDef_8093 v (aux_sym_10583.aux_sym_1508 D l (x * y)) (-0 - s * l.length)) ∧
      ∀ a, ∀ l : List ι, l.length ≤ n → auxDef_8093 v (aux_sym_10583.aux_sym_1508 D l (D a (x * y))) (-(s - e) - s * l.length) := by
  refine ⟨list_le_lem_18 (le_of_eq (by ring)) (list_le_lem_13 _ hx.1 hy.1), fun a => ?_⟩
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  exact list_le_lem_5
    (list_le_lem_18 (le_of_eq (by ring))
      (list_le_lem_13 _ (list_le_lem_11 (Nat.le_succ n) hx.1) (hy.2 a)))
    (list_le_lem_18 (le_of_eq (by ring))
      (list_le_lem_13 _ (list_le_lem_11 (Nat.le_succ n) hy.1) (hx.2 a)))

theorem list_aeval_le_of_mvpoly_lem {σ : Type} {n : ℕ} {s e : ℝ} {w : σ → K} (he : 0 ≤ e) (hw : ∀ i, v.aux_sym_10637 (w i) 0)
    (hQ : ∀ i a, ∀ l : List ι, l.length ≤ n → auxDef_8093 v (aux_sym_10583.aux_sym_1508 D l (D a (w i))) (-(s - e) - s * l.length))
    (Q : MvPolynomial σ k) :
    (∀ l : List ι, l.length ≤ n + 1 → auxDef_8093 v (aux_sym_10583.aux_sym_1508 D l (aeval w Q)) (-0 - s * l.length)) ∧
      ∀ a, ∀ l : List ι, l.length ≤ n → auxDef_8093 v (aux_sym_10583.aux_sym_1508 D l (D a (aeval w Q))) (-(s - e) - s * l.length) := by
  induction Q using MvPolynomial.induction_on with
  | C c0 =>
    rw [aeval_C]
    refine ⟨fun l hl => ?_, fun a => by rw [Derivation.map_algebraMap]; exact list_le_lem_15⟩
    rcases l with _ | ⟨b, l⟩
    · rw [aux_sym_541]; exact aux_lem_21145 (v.aux_sym_1816 c0) (by simp)
    · rw [alg_hom_eq_zero_of_list_lem]; exact Or.inl rfl
  | add p q hp hq =>
    rw [map_add]
    exact ⟨list_le_lem_5 hp.1 hq.1, fun a => by rw [map_add]; exact list_le_lem_5 (hp.2 a) (hq.2 a)⟩
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    refine list_le_lem_8 hp ⟨list_iff_lem.2 ⟨aux_lem_21145 (hw i) (by norm_num),
      fun a => list_le_lem_18 (by linarith) (hQ i a)⟩, hQ i⟩

theorem list_le_lem_9 {m : ℕ} {s : ℝ} {H : K} (h_step_8519 : H ≠ 0)
    (hH : ∀ b, ∀ l : List ι, l.length ≤ m → auxDef_8093 v (aux_sym_10583.aux_sym_1508 D l (D b H)) (-(s - v.aux_sym_61 H) - s * l.length)) :
    ∀ j, j ≤ m + 1 → ∀ (c : ℝ) (z : K),
      (∀ l : List ι, l.length ≤ j → auxDef_8093 v (aux_sym_10583.aux_sym_1508 D l (H * z)) (-c - s * l.length)) →
      ∀ l : List ι, l.length ≤ j → auxDef_8093 v (aux_sym_10583.aux_sym_1508 D l z) (-(c + v.aux_sym_61 H) - s * l.length) := by
  intro j
  induction j with
  | zero =>
    intro _ c z h
    rw [list_iff_lem_4] at h ⊢
    exact aux_lem_8597 (aux_lem_11532 h_step_8519 h) (le_of_eq (by ring))
  | succ j ih =>
    intro hj c z h
    have hz := ih (by omega) c z (list_le_lem_11 (Nat.le_succ j) h)
    have h' := list_iff_lem.1 h
    refine list_iff_lem.2 ⟨aux_lem_8597 (aux_lem_11532 h_step_8519 h'.1)
      (le_of_eq (by ring)), fun b => ?_⟩
    have hd : H * D b z = D b (H * z) - z * D b H := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
    have h2 : ∀ l : List ι, l.length ≤ j → auxDef_8093 v (aux_sym_10583.aux_sym_1508 D l (H * D b z)) (-(c + s) - s * l.length) := by
      rw [hd]
      exact list_le_lem_2 (h'.2 b) (list_le_lem_18 (le_of_eq (by ring))
        (list_le_lem_13 _ hz (list_le_lem_11 (by omega) (hH b))))
    exact list_le_lem_18 (le_of_eq (by ring)) (ih (by omega) (c + s) (D b z) h2)

theorem list_sum_le_lem_7 {σ : Type} [Fintype σ] {n : ℕ} {s : ℝ} (r₀ : ℝ) (hs : r₀ ≤ s) (y f : σ → K)
    (hy : ∀ j, aux_sym_644 v D r₀ 0 (y j))
    (hf : ∀ j, ∀ l : List ι, l.length ≤ n → auxDef_8093 v (aux_sym_10583.aux_sym_1508 D l (f j)) (-0 - s * l.length)) (a : ι) :
    ∀ l : List ι, l.length ≤ n → auxDef_8093 v (aux_sym_10583.aux_sym_1508 D l (∑ j, f j * D a (y j))) (-r₀ - s * l.length) := by
  refine list_sum_le_of_finset_lem_2 _ _ fun j _ => list_le_lem_18 (le_of_eq (by ring))
    (list_le_lem_13 _ (hf j) (fun l _ => ?_))
  have := hy j (l ++ [a])
  rw [eq_of_list_lem_51] at this
  refine aux_lem_8597 this ?_
  have hL : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
  push_cast [List.length_append, List.length_singleton]
  nlinarith

theorem aux_sym_644.aux_sym_962 {σ : Type} [Fintype σ] (w y : σ → K) (h : MvPolynomial σ k) (N : Matrix σ σ (MvPolynomial σ k))
    (h0 : aeval w h ≠ 0) (hw : ∀ i, v.aux_sym_10637 (w i) 0) (hr : 0 ≤ r) (hy : ∀ i, aux_sym_644 v D r 0 (y i))
    (he : ∀ a i, aeval w h * D a (w i) = ∑ j, aeval w (N i j) * D a (y j)) (i) :
    aux_sym_644 v D (r + 2 * v.aux_sym_61 (aeval w h)) 0 (w i) := by
  have h_step_8519 : aeval w h ≠ 0 := h0
  have he0 : (0 : ℝ) ≤ v.aux_sym_61 (aeval w h) := by
    have := aux_sym_9762.aux_sym_10637.aeval hw h
    rw [v.aux_iff_lem_29 h0] at this
    exact_mod_cast this
  obtain ⟨e, h_step_43349⟩ : ∃ e : ℝ, e = v.aux_sym_61 (aeval w h) := ⟨_, rfl⟩
  rw [← h_step_43349] at he0 ⊢
  have key : ∀ n, ∀ j a, ∀ l : List ι, l.length ≤ n →
      auxDef_8093 v (aux_sym_10583.aux_sym_1508 D l (D a (w j))) (-((r + 2 * e) - e) - (r + 2 * e) * l.length) := by
    intro n
    induction n with
    | zero =>
      intro j a
      rw [list_iff_lem_4]
      have hR := list_sum_le_lem_7 (n := 0) (s := r + 2 * e) r (by linarith) y (fun i' => aeval w (N j i')) hy
        (fun i' => list_iff_lem_4.2 (aux_lem_21145 (aux_sym_9762.aux_sym_10637.aeval hw _) (by norm_num))) a
      rw [← he a j, list_iff_lem_4] at hR
      refine aux_lem_8597 (aux_lem_11532 h0 hR) (le_of_eq ?_)
      rw [← h_step_43349]; ring
    | succ n ih =>
      intro j a
      have G := fun Q => list_aeval_le_of_mvpoly_lem (s := r + 2 * e) (e := e) he0 hw ih Q
      have hH : ∀ b, ∀ l : List ι, l.length ≤ n →
          auxDef_8093 v (aux_sym_10583.aux_sym_1508 D l (D b (aeval w h))) (-((r + 2 * e) - v.aux_sym_61 (aeval w h)) - (r + 2 * e) * l.length) := by
        rw [← h_step_43349]; exact (G h).2
      have hR := list_sum_le_lem_7 (n := n + 1) (s := r + 2 * e) r (by linarith) y (fun i' => aeval w (N j i')) hy
        (fun i' => (G (N j i')).1) a
      rw [← he a j] at hR
      have := list_le_lem_9 h0 hH (n + 1) le_rfl r (D a (w j)) hR
      rw [← h_step_43349] at this
      exact list_le_lem_18 (le_of_eq (by ring)) this
  intro l
  have := (list_iff_lem (n := l.length) (s := r + 2 * e) (c := 0)).2
    ⟨aux_lem_21145 (hw i) (by norm_num), fun a => list_le_lem_18 (by linarith) (key l.length i a)⟩
  exact this l (Nat.le_succ _)
end

def aux_sym_211 (D : Fin τ → Derivation k K K) (s : Fin τ → K) : K := (Matrix.of fun a b => D a (s b)).det
theorem eq_of_derivation_list_lem_10 (D : ι → Derivation k K K) (l : List ι) (x : K) : aux_sym_1508 D l (-x) = -aux_sym_1508 D l x := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [aux_sym_1508, List.foldr_cons] at ih ⊢; rw [ih, map_neg]

theorem aux_sym_8715 (D : ι → Derivation k K K) (l : List ι) : aux_sym_1508 D l 0 = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [aux_sym_1508, List.foldr_cons] at ih ⊢; rw [ih, map_zero]

theorem eq_zero_of_derivation_list_lem_2 (D : ι → Derivation k K K) (a : ι) (l : List ι) : aux_sym_1508 D (a :: l) 1 = 0 := by
  induction l generalizing a with
  | nil => simp [aux_sym_1508]
  | cons b l ih =>
    have h := ih b
    simp only [aux_sym_1508, List.foldr_cons] at h ⊢
    rw [h, map_zero]

theorem of_derivation_lem_89 (v : aux_sym_9762 k K) (D : ι → Derivation k K K) (r : ℝ) {c c' : ℝ} {x : K}
    (h : aux_sym_644 v D r c x) (e : c = c') : aux_sym_644 v D r c' x := e ▸ h

theorem of_derivation_lem_146 (v : aux_sym_9762 k K) (D : ι → Derivation k K K) (r c : ℝ) {x : K}
    (h : aux_sym_644 v D r c x) : aux_sym_644 v D r c (-x) := by
  intro l
  rw [eq_of_derivation_list_lem_10]
  rcases h l with h | h
  · left; rw [h, neg_zero]
  · right; rwa [aux_sym_9762.aux_sym_285]

theorem of_derivation_lem_37 (v : aux_sym_9762 k K) (D : ι → Derivation k K K) (r c : ℝ) : aux_sym_644 v D r c 0 := by
  intro l; left; exact aux_sym_8715 D l

theorem of_derivation_lem_231 (v : aux_sym_9762 k K) (D : ι → Derivation k K K) (r : ℝ) : aux_sym_644 v D r 0 1 := by
  intro l
  cases l with
  | nil => right; simp [aux_sym_1508]
  | cons a l => left; exact eq_zero_of_derivation_list_lem_2 D a l

theorem of_derivation_lem_81 (v : aux_sym_9762 k K) (D : ι → Derivation k K K) (r : ℝ) {u : K}
    (hu : u = 1 ∨ u = -1) : aux_sym_644 v D r 0 u := by
  rcases hu with rfl | rfl
  · exact of_derivation_lem_231 v D r
  · exact of_derivation_lem_146 v D r 0 (of_derivation_lem_231 v D r)

theorem of_derivation_lem_106 (v : aux_sym_9762 k K) (D : ι → Derivation k K K) (r c : ℝ) {x y : K}
    (hx : aux_sym_644 v D r c x) (hy : aux_sym_644 v D r c y) : aux_sym_644 v D r c (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add (of_derivation_lem_146 v D r c hy)

theorem of_derivation_lem_145 (v : aux_sym_9762 k K) (D : ι → Derivation k K K) (r c : ℝ) {x : K}
    (h : aux_sym_644 v D r c x) (n : ℕ) : aux_sym_644 v D r c ((n : K) * x) := by
  induction n with
  | zero => simpa using of_derivation_lem_37 v D r c
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul]; exact ih.add h

theorem sum_mem_of_derivation_finset_lem {α : Type} (v : aux_sym_9762 k K) (D : ι → Derivation k K K) (r c : ℝ) (s : Finset α)
    (f : α → K) (h : ∀ i ∈ s, aux_sym_644 v D r c (f i)) : aux_sym_644 v D r c (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using of_derivation_lem_37 v D r c
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem sum_prod_mem_of_derivation_lem {α : Type} (v : aux_sym_9762 k K) (D : ι → Derivation k K K) (r : ℝ) (c : α → ℝ)
    (s : Finset α) (f : α → K) (h : ∀ i ∈ s, aux_sym_644 v D r (c i) (f i)) : aux_sym_644 v D r (∑ i ∈ s, c i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using of_derivation_lem_231 v D r
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))

theorem det_of_derivation_matrix_lem (v : aux_sym_9762 k K) (D : ι → Derivation k K K) (r c : ℝ) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (h : ∀ i j, aux_sym_644 v D r c (M i j)) : aux_sym_644 v D r (n * c) M.det := by
  rw [Matrix.det_apply']
  apply sum_mem_of_derivation_finset_lem
  intro σ _
  have h1 : aux_sym_644 v D r 0 ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : K)) := by
    apply of_derivation_lem_81
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]
  have h2 := sum_prod_mem_of_derivation_lem v D r (fun _ => c) Finset.univ (fun i => M (σ i) i) (fun i _ => h _ _)
  have h3 := h1.mul h2
  refine of_derivation_lem_89 v D r h3 ?_
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem matrix_of_derivation_lem (v : aux_sym_9762 k K) (D : ι → Derivation k K K) (r c : ℝ) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (h : ∀ i j, aux_sym_644 v D r c (M i j)) (i j : Fin n) :
    aux_sym_644 v D r ((n - 1) * c) (M.adjugate i j) := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
    have h1 : aux_sym_644 v D r 0 ((-1 : K) ^ (j + i : ℕ)) :=
      of_derivation_lem_81 v D r (neg_one_pow_eq_or K _)
    have h2 := det_of_derivation_matrix_lem v D r c (M.submatrix j.succAbove i.succAbove) (fun a b => h _ _)
    refine of_derivation_lem_89 v D r (h1.mul h2) ?_
    push_cast; ring

theorem eq_of_derivation_lem_589 (d : Derivation k K K) (x : K) (n : ℕ) : x * d (x ^ n) = n * x ^ n * d x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    push_cast
    linear_combination x * ih

theorem matrix_sum_eq_of_derivation_lem {D D' : Fin τ → Derivation k K K} {s : Fin τ → K}
    (hD : ∀ a x, D a x = ∑ b, D a (s b) * D' b x) (b : Fin τ) (x : K) :
    aux_sym_211 D s * D' b x = ∑ a, (Matrix.of fun a b => D a (s b)).adjugate b a * D a x := by
  set M : Matrix (Fin τ) (Fin τ) K := Matrix.of fun a b => D a (s b)
  have aux_sym_6589 : (fun a => D a x) = Matrix.mulVec M (fun b => D' b x) := by
    funext a; rw [hD a x]; rfl
  have key : Matrix.mulVec M.adjugate (fun a => D a x) = aux_sym_211 D s • (fun b => D' b x) := by
    rw [aux_sym_6589, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]; rfl
  have := congrFun key b
  simp only [Pi.smul_apply, smul_eq_mul] at this
  rw [← this]; rfl

theorem aux_sym_644.aux_sym_288 {v : aux_sym_9762 k K} {D D' : Fin τ → Derivation k K K} {s : Fin τ → K} {r : ℝ} {g : K}
    (hD : ∀ a x, D a x = ∑ b, D a (s b) * D' b x) (hs : ∀ b, aux_sym_644 v D r 0 (s b)) (hg : aux_sym_644 v D r 0 g) (l : List (Fin τ)) :
    aux_sym_644 v D r (τ * r) (aux_sym_211 D s) ∧ aux_sym_644 v D r (2 * τ * r * l.length) (aux_sym_211 D s ^ (2 * l.length) * aux_sym_10583.aux_sym_1508 D' l g) := by
  set M : Matrix (Fin τ) (Fin τ) K := Matrix.of fun a b => D a (s b) with h_step_20107
  have hM : ∀ a b, aux_sym_644 v D r r (M a b) := fun a b =>
    of_derivation_lem_89 v D r ((hs b).aux_sym_1508 a) (zero_add r)
  have hj : aux_sym_644 v D r (τ * r) (aux_sym_211 D s) := det_of_derivation_matrix_lem v D r r M hM
  have hE : ∀ (b : Fin τ) (c : ℝ) (x : K), aux_sym_644 v D r c x → aux_sym_644 v D r (c + τ * r) (aux_sym_211 D s * D' b x) := by
    intro b c x hx
    rw [matrix_sum_eq_of_derivation_lem hD b x]
    apply sum_mem_of_derivation_finset_lem
    intro a _
    refine of_derivation_lem_89 v D r ((matrix_of_derivation_lem v D r r M hM b a).mul (hx.aux_sym_1508 a)) ?_
    ring
  refine ⟨hj, ?_⟩
  induction l with
  | nil => simpa [aux_sym_10583.aux_sym_1508] using hg
  | cons b l ih =>
    set y := aux_sym_10583.aux_sym_1508 D' l g
    set j := aux_sym_211 D s
    have hL : D' b (j ^ (2 * l.length) * y) = j ^ (2 * l.length) * D' b y + y * D' b (j ^ (2 * l.length)) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have hP := eq_of_derivation_lem_589 (D' b) j (2 * l.length)
    have aux_sym_8526 : j ^ (2 * (b :: l).length) * aux_sym_10583.aux_sym_1508 D' (b :: l) g
        = j * (j * D' b (j ^ (2 * l.length) * y)) - ((2 * l.length : ℕ) : K) * (j ^ (2 * l.length) * y) * (j * D' b j) := by
      have e1 : aux_sym_10583.aux_sym_1508 D' (b :: l) g = D' b y := rfl
      rw [e1, List.length_cons, hL]
      push_cast at hP ⊢
      linear_combination (-(j * y)) * hP
    rw [aux_sym_8526]
    have t1 := hj.mul (hE b _ _ ih)
    have t2 := (of_derivation_lem_145 v D r _ ih (2 * l.length)).mul (hE b _ _ hj)
    apply of_derivation_lem_106
    · refine of_derivation_lem_89 v D r t1 ?_
      simp only [List.length_cons]; push_cast; ring
    · refine of_derivation_lem_89 v D r t2 ?_
      simp only [List.length_cons]; push_cast; ring

def aux_decl_357 {r : ℕ} (V : K → K) (g : Fin r → K) : K := (Matrix.of fun a b : Fin r => V^[a] (g b)).det
theorem finset_sum_eq_zero_of_derivation_lem (V : Derivation k K K) (c x : K) (a : ℕ) :
    ∃ f : ℕ → K, f a = c ^ a * x ∧ (∀ j, a < j → f j = 0) ∧
      ∀ h : K, (⇑(c • V))^[a] (x * h) = ∑ j ∈ Finset.range (a + 1), f j * V^[j] h := by
  induction a with
  | zero =>
    refine ⟨fun j => if j = 0 then x else 0, by simp, fun j hj => by simp [Nat.pos_iff_ne_zero.mp hj], fun h => by simp⟩
  | succ a ih =>
    obtain ⟨f, aux_sym_8343, hfz, hf⟩ := ih
    refine ⟨fun j => c * V (f j) + c * (if j = 0 then 0 else f (j - 1)), ?_, ?_, ?_⟩
    · simp [hfz (a + 1) (Nat.lt_succ_self a), aux_sym_8343, pow_succ]
      ring
    · intro j hj
      have h1 : f j = 0 := hfz j (by omega)
      have h2 : f (j - 1) = 0 := hfz (j - 1) (by omega)
      have h3 : j ≠ 0 := by omega
      simp [h1, h2, h3]
    · intro h
      rw [Function.iterate_succ_apply', hf h, Derivation.smul_apply, smul_eq_mul, map_sum]
      simp only [Derivation.leibniz, smul_eq_mul, add_mul, Finset.sum_add_distrib]
      rw [Finset.sum_range_succ (fun j => c * V (f j) * V^[j] h), hfz (a + 1) (Nat.lt_succ_self a),
        Finset.sum_range_succ' (fun j => c * (if j = 0 then 0 else f (j - 1)) * V^[j] h)]
      simp only [map_zero, mul_zero, zero_mul, add_zero, ite_true, Nat.add_sub_cancel,
        Nat.succ_ne_zero, ite_false, Function.iterate_succ_apply', Finset.mul_sum]
      rw [mul_add, add_comm, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun j _ => by ring

theorem aux_eq_lem_9710 {r : ℕ} (V : Derivation k K K) (c x : K) (g : Fin r → K) :
    aux_decl_357 (c • V) (fun b => x * g b) = x ^ r * c ^ r.choose 2 * aux_decl_357 V g := by
  choose f aux_sym_8343 hfz hf using finset_sum_eq_zero_of_derivation_lem V c x
  have hM : (Matrix.of fun a b : Fin r => (⇑(c • V))^[a] (x * g b)) =
      (Matrix.of fun a j : Fin r => f a j) * (Matrix.of fun a b : Fin r => V^[a] (g b)) := by
    ext a b
    rw [Matrix.of_apply, hf, Matrix.mul_apply]
    simp only [Matrix.of_apply]
    rw [Fin.sum_univ_eq_sum_range (fun j => f a j * V^[j] (g b))]
    refine Finset.sum_subset (fun j hj => by have := a.isLt; simp only [Finset.mem_range] at hj ⊢; omega) fun j _ hj => ?_
    rw [hfz a j (by simpa using hj), zero_mul]
  have hL : (Matrix.of fun a j : Fin r => f a j).BlockTriangular OrderDual.toDual := by
    intro i j hij
    exact hfz i j (by simpa using hij)
  unfold aux_decl_357
  rw [hM, Matrix.det_mul, Matrix.det_of_isLowerTriangular _ hL]
  simp only [Matrix.of_apply, aux_sym_8343, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.prod_pow_eq_pow_sum]
  rw [Fin.sum_univ_eq_sum_range (fun i => i) r, Finset.sum_range_id, Nat.choose_two_right]
  ring
theorem prod_lem_49 (v : aux_sym_9762 k K) {r : ℕ} (x y : Fin r → K) (hx : ∀ j, v.aux_sym_10637 (x j) 0)
    (hy : ∀ j, v.aux_sym_10637 (y j) 0) (hxy : ∀ j, v.aux_sym_10637 (x j - y j) 1) : v.aux_sym_10637 (∏ j, x j - ∏ j, y j) 1 := by
  classical
  suffices H : ∀ s : Finset (Fin r), v.aux_sym_10637 (∏ j ∈ s, x j - ∏ j ∈ s, y j) 1 from H _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    have e : x i * ∏ j ∈ s, x j - y i * ∏ j ∈ s, y j
        = (x i - y i) * ∏ j ∈ s, x j + y i * (∏ j ∈ s, x j - ∏ j ∈ s, y j) := by ring
    rw [e]
    have h1 : v.aux_sym_10637 (∏ j ∈ s, x j) 0 := by
      simpa using aux_sym_9762.aux_sym_10637.aux_decl_100 (s := s) (n := fun _ => (0 : ℤ)) fun j _ => hx j
    exact (((hxy i).mul h1).mono (by norm_num)).add (((hy i).mul ih).mono (by norm_num))

theorem det_prod_of_matrix_lem (v : aux_sym_9762 k K) {r : ℕ} (M : Matrix (Fin r) (Fin r) K) (h0 : ∀ i j, v.aux_sym_10637 (M i j) 0)
    (h1 : ∀ i j, i < j → v.aux_sym_10637 (M i j) 1) : v.aux_sym_10637 (M.det - ∏ j, M j j) 1 := by
  classical
  rw [Matrix.det_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin r)))]
  simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.one_apply, add_sub_cancel_left]
  refine aux_sym_9762.aux_sym_10637.aux_sym_39 fun σ hσ => ?_
  have hσ1 : σ ≠ 1 := Finset.ne_of_mem_erase hσ
  obtain ⟨j, hj⟩ : ∃ j, σ j < j := by
    by_contra hc
    push Not at hc
    apply hσ1
    have hs : ∑ j, ((σ j : Fin r) : ℕ) = ∑ j, ((j : Fin r) : ℕ) := Equiv.sum_comp σ (fun j => (j : ℕ))
    have H := (Finset.sum_eq_sum_iff_of_le
      (fun j _ => (show ((j : Fin r) : ℕ) ≤ σ j from hc j))).1 hs.symm
    exact Equiv.ext fun j => Fin.ext (H j (Finset.mem_univ _)).symm
  have hp : v.aux_sym_10637 (∏ i, M (σ i) i) 1 := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    exact ((h1 _ _ hj).mul (aux_sym_9762.aux_sym_10637.aux_decl_100 (s := Finset.univ.erase j) (n := fun _ => (0 : ℤ))
      fun i _ => h0 (σ i) i)).mono (by simp)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h, one_smul]; exact hp
  · rw [h, Units.neg_smul, one_smul]; exact hp.aux_sym_191

theorem of_derivation_lem_101 (v : aux_sym_9762 k K) (V : Derivation k K K) (hV : ∀ g, v.aux_sym_10637 g 0 → v.aux_sym_10637 (V g) 0) (i : ℕ)
    (f : K) (hf : v.aux_sym_10637 f 0) : v.aux_sym_10637 ((⇑V)^[i] f) 0 := by
  induction i with
  | zero => simpa using hf
  | succ i ih => rw [Function.iterate_succ_apply']; exact hV _ ih

theorem eq_of_derivation_lem_634 (V : Derivation k K K) (u : K) (h_step_22935 : V u = 1) (p : ℕ) (w : K) :
    V (u ^ (p + 1) * w) = u ^ p * (((p + 1 : ℕ) : K) * w + u * V w) := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, h_step_22935]
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
  push_cast; ring

theorem of_derivation_lem_291 (v : aux_sym_9762 k K) (V : Derivation k K K) (hV : ∀ g, v.aux_sym_10637 g 0 → v.aux_sym_10637 (V g) 0) (u : K)
    (hu : v.aux_sym_61 u = 1) (h_step_22935 : V u = 1) (i : ℕ) : ∀ (m : ℕ) (w : K), v.aux_sym_10637 w 0 →
    v.aux_sym_10637 ((⇑V)^[i] (u ^ (m + i) * w) - ((m + i).descFactorial i : K) * (u ^ m * w)) (m + 1) := by
  have hu1 : v.aux_sym_10637 u 1 := v.aux_sym_6017.2 (Or.inr hu.ge)
  have aux_sym_1276 : ∀ N : ℕ, v.aux_sym_10637 (N : K) 0 := fun N => by simpa using v.aux_sym_1816 (N : k)
  induction i with
  | zero => intro m w _; simp
  | succ i ih =>
    intro m w hw
    rw [Function.iterate_succ_apply, show m + (i + 1) = (m + i) + 1 by omega, eq_of_derivation_lem_634 V u h_step_22935]
    have hw1 : v.aux_sym_10637 (((m + i + 1 : ℕ) : K) * w + u * V w) 0 :=
      (((aux_sym_1276 _).mul hw).mono (by simp)).add (((hu1.mul (hV w hw))).mono (by simp))
    have H := ih m _ hw1
    have e : (m + i + 1).descFactorial (i + 1) = (m + i + 1) * (m + i).descFactorial i :=
      Nat.succ_descFactorial_succ _ _
    have key : (⇑V)^[i] (u ^ (m + i) * (((m + i + 1 : ℕ) : K) * w + u * V w))
        - ((m + i + 1).descFactorial (i + 1) : K) * (u ^ m * w)
        = ((⇑V)^[i] (u ^ (m + i) * (((m + i + 1 : ℕ) : K) * w + u * V w))
          - ((m + i).descFactorial i : K) * (u ^ m * (((m + i + 1 : ℕ) : K) * w + u * V w)))
        + ((m + i).descFactorial i : K) * (u ^ (m + 1) * V w) := by
      rw [e]; push_cast; ring
    rw [key]
    refine H.add (((aux_sym_1276 _).mul ((hu1.pow (m + 1)).mul (hV w hw))).mono ?_)
    push_cast; omega

theorem aux_lem_29383 (v : aux_sym_9762 k K) (u : K) (hu : v.aux_sym_61 u = 1) (j : ℕ) (f : K) (hf : v.aux_sym_10637 f j) :
    v.aux_sym_10637 (f / u ^ j) 0 := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  by_cases aux_sym_706 : f = 0
  · simp [aux_sym_706]
  rw [v.aux_iff_lem_29 (div_ne_zero aux_sym_706 (pow_ne_zero _ hu0)), v.aux_eq_lem_10546 aux_sym_706 (pow_ne_zero _ hu0), v.aux_lem_108, hu]
  rw [v.aux_iff_lem_29 aux_sym_706] at hf
  omega

theorem lt_of_derivation_lem_128 (v : aux_sym_9762 k K) (V : Derivation k K K) (hV : ∀ g, v.aux_sym_10637 g 0 → v.aux_sym_10637 (V g) 0) (u : K)
    (hu : v.aux_sym_61 u = 1) (h_step_22935 : V u = 1) (j : ℕ) (f : K) (hf : v.aux_sym_10637 f j) :
    (∀ i, v.aux_sym_10637 ((⇑V)^[i] f) 0) ∧ (∀ i, i < j → v.aux_sym_10637 ((⇑V)^[i] f) 1) ∧
      v.aux_sym_10637 ((⇑V)^[j] f - ((j.factorial : ℕ) : K) * (f / u ^ j)) 1 := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have hu1 : v.aux_sym_10637 u 1 := v.aux_sym_6017.2 (Or.inr hu.ge)
  have aux_sym_1276 : ∀ N : ℕ, v.aux_sym_10637 (N : K) 0 := fun N => by simpa using v.aux_sym_1816 (N : k)
  have hq := aux_lem_29383 v u hu j f hf
  have hfq : f = u ^ j * (f / u ^ j) := by field_simp
  refine ⟨fun i => of_derivation_lem_101 v V hV i f (hf.mono (by omega)), fun i hi => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 + i := ⟨j - i - 1, by omega⟩
    have H := of_derivation_lem_291 v V hV u hu h_step_22935 i (m + 1) _ hq
    rw [← hfq] at H
    have H2 : v.aux_sym_10637 (((m + 1 + i).descFactorial i : K) * (u ^ (m + 1) * (f / u ^ (m + 1 + i)))) 1 :=
      ((aux_sym_1276 _).mul ((hu1.pow (m + 1)).mul hq)).mono (by push_cast; omega)
    have := (H.mono (by omega : (1 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) + 1)).add H2
    simpa using this
  · have H := of_derivation_lem_291 v V hV u hu h_step_22935 j 0 _ hq
    simp only [zero_add, pow_zero, one_mul, Nat.descFactorial_self] at H
    rw [← hfq] at H
    simpa using H

theorem prod_of_derivation_lem_3 (v : aux_sym_9762 k K) (V : Derivation k K K) (hV : ∀ g, v.aux_sym_10637 g 0 → v.aux_sym_10637 (V g) 0) (u : K)
    (hu : v.aux_sym_61 u = 1) (h_step_22935 : V u = 1) {r : ℕ} (f : Fin r → K) (hf : ∀ j : Fin r, v.aux_sym_10637 (f j) ((j : ℕ) : ℤ)) :
    v.aux_sym_10637 (aux_decl_357 V f - ∏ j : Fin r, (((j : ℕ).factorial : ℕ) : K) * (f j / u ^ (j : ℕ))) 1 := by
  have aux_sym_1276 : ∀ N : ℕ, v.aux_sym_10637 (N : K) 0 := fun N => by simpa using v.aux_sym_1816 (N : k)
  have hc := fun j : Fin r => lt_of_derivation_lem_128 v V hV u hu h_step_22935 j (f j) (hf j)
  have t := det_prod_of_matrix_lem v (Matrix.of fun a b : Fin r => (⇑V)^[a] (f b)) (fun i j => (hc j).1 i)
    (fun i j hij => (hc j).2.1 i (Fin.lt_def.1 hij))
  have p := prod_lem_49 v (fun j => (⇑V)^[j] (f j))
    (fun j : Fin r => (((j : ℕ).factorial : ℕ) : K) * (f j / u ^ (j : ℕ))) (fun j => (hc j).1 j)
    (fun j => ((aux_sym_1276 _).mul (aux_lem_29383 v u hu j (f j) (hf j))).mono (by simp)) (fun j => (hc j).2.2)
  have := t.add p
  convert this using 1
  simp only [aux_decl_357, Matrix.of_apply]
  ring

theorem eq_of_derivation_lem_457 (v : aux_sym_9762 k K) (V : Derivation k K K) (hV : ∀ g, v.aux_sym_10637 g 0 → v.aux_sym_10637 (V g) 0) (u : K) (hu : v.aux_sym_61 u = 1)
    (h_step_22935 : V u = 1) {o n : ℕ} (h : Fin o → K) (h' : Fin n → K) (hh : ∀ a, h a ≠ 0 ∧ v.aux_sym_61 (h a) = a)
    (hh' : ∀ a, h' a ≠ 0 ∧ v.aux_sym_61 (h' a) = a) : v.val (aux_decl_357 V (Fin.append h fun a => u ^ o * h' a)) = 1 ∧ ∀ g, v.aux_sym_10637 g o →
      v.aux_sym_10637 (aux_decl_357 V (Fin.append h fun a => g * h' a) - aux_decl_357 V (Fin.append h fun a => u ^ o * h' a) * (g / u ^ o) ^ n) 1 := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have h_step_28428 : ∀ j : Fin (o + n), (Fin.append h fun a => u ^ o * h' a) j ≠ 0 ∧
      v.aux_sym_61 ((Fin.append h fun a => u ^ o * h' a) j) = (j : ℕ) := by
    intro j
    refine Fin.addCases (fun a => ?_) (fun a => ?_) j
    · simp only [Fin.append_left, Fin.val_castAdd]; exact hh a
    · simp only [Fin.append_right, Fin.val_natAdd]
      obtain ⟨h1, h2⟩ := hh' a
      refine ⟨mul_ne_zero (pow_ne_zero _ hu0) h1, ?_⟩
      rw [v.aux_lem_136 (pow_ne_zero _ hu0) h1, v.aux_lem_108, hu, h2]; push_cast; ring
  have h_step_55640 : ∀ j : Fin (o + n), v.aux_sym_10637 ((Fin.append h fun a => u ^ o * h' a) j) ((j : ℕ) : ℤ) := fun j => by
    rw [v.aux_iff_lem_29 (h_step_28428 j).1, (h_step_28428 j).2]
  have K1 := prod_of_derivation_lem_3 v V hV u hu h_step_22935 _ h_step_55640
  have hP : v.val (∏ j : Fin (o + n), (((j : ℕ).factorial : ℕ) : K) *
      ((Fin.append h fun a => u ^ o * h' a) j / u ^ (j : ℕ))) = 1 := by
    rw [map_prod]
    refine Finset.prod_eq_one fun j _ => ?_
    have hq : (Fin.append h fun a => u ^ o * h' a) j / u ^ (j : ℕ) ≠ 0 :=
      div_ne_zero (h_step_28428 j).1 (pow_ne_zero _ hu0)
    have hfac : (((j : ℕ).factorial : ℕ) : K) = algebraMap k K (((j : ℕ).factorial : ℕ) : k) := by simp
    rw [map_mul, hfac, v.const _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), one_mul, v.aux_lem_611 hq,
      v.aux_eq_lem_10546 (h_step_28428 j).1 (pow_ne_zero _ hu0), (h_step_28428 j).2, v.aux_lem_108, hu]
    simp
  refine ⟨?_, fun g hg => ?_⟩
  · rw [← sub_add_cancel (aux_decl_357 V (Fin.append h fun a => u ^ o * h' a)) (∏ j : Fin (o + n),
      (((j : ℕ).factorial : ℕ) : K) * ((Fin.append h fun a => u ^ o * h' a) j / u ^ (j : ℕ))),
      Valuation.map_add_eq_of_lt_right _ (by rw [hP]; exact v.aux_iff_lem_631.1 K1), hP]
  · have h_step_47881 : ∀ j : Fin (o + n), v.aux_sym_10637 ((Fin.append h fun a => g * h' a) j) ((j : ℕ) : ℤ) := by
      intro j
      refine Fin.addCases (fun a => ?_) (fun a => ?_) j
      · simp only [Fin.append_left, Fin.val_castAdd]
        rw [v.aux_iff_lem_29 (hh a).1, (hh a).2]
      · simp only [Fin.append_right, Fin.val_natAdd]
        exact (hg.mul ((v.aux_iff_lem_29 (hh' a).1).2 (hh' a).2.ge)).mono (by push_cast; omega)
    have K2 := prod_of_derivation_lem_3 v V hV u hu h_step_22935 _ h_step_47881
    have hc : v.aux_sym_10637 (g / u ^ o) 0 := aux_lem_29383 v u hu o g hg
    have hPG : ∏ j : Fin (o + n), (((j : ℕ).factorial : ℕ) : K) *
        ((Fin.append h fun a => g * h' a) j / u ^ (j : ℕ)) = (g / u ^ o) ^ n *
        ∏ j : Fin (o + n), (((j : ℕ).factorial : ℕ) : K) *
          ((Fin.append h fun a => u ^ o * h' a) j / u ^ (j : ℕ)) := by
      have hr : ∀ a : Fin n, (((Fin.natAdd o a : ℕ).factorial : ℕ) : K) *
          ((Fin.append h fun a => g * h' a) (Fin.natAdd o a) / u ^ (Fin.natAdd o a : ℕ)) =
          (g / u ^ o) * ((((Fin.natAdd o a : ℕ).factorial : ℕ) : K) *
          ((Fin.append h fun a => u ^ o * h' a) (Fin.natAdd o a) / u ^ (Fin.natAdd o a : ℕ))) := by
        intro a
        simp only [Fin.append_right, Fin.val_natAdd]
        field_simp
      rw [Fin.prod_univ_add, Fin.prod_univ_add, Finset.prod_congr rfl fun a _ => hr a]
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fin.append_left]
      ring
    have e : aux_decl_357 V (Fin.append h fun a => g * h' a) - aux_decl_357 V (Fin.append h fun a => u ^ o * h' a) * (g / u ^ o) ^ n
        = (aux_decl_357 V (Fin.append h fun a => g * h' a) - ∏ j : Fin (o + n), (((j : ℕ).factorial : ℕ) : K) *
          ((Fin.append h fun a => g * h' a) j / u ^ (j : ℕ))) - (g / u ^ o) ^ n *
          (aux_decl_357 V (Fin.append h fun a => u ^ o * h' a) - ∏ j : Fin (o + n), (((j : ℕ).factorial : ℕ) : K) *
          ((Fin.append h fun a => u ^ o * h' a) j / u ^ (j : ℕ))) := by
      rw [hPG]; ring
    rw [e]
    exact K2.aux_sym_60 (((hc.pow n).mul K1).mono (by simp))

abbrev aux_sym_3815 (k ι : Type) [Field k] (τ : ℕ) : Type := MvPolynomial (ι × List (Fin τ)) k
def ev (D : Fin τ → Derivation k K K) (y : ι → K) : aux_sym_3815 k ι τ →ₐ[k] K := aeval fun p => aux_sym_1508 D p.2 (y p.1)
def AuxNs262 (K : Type) [Field K] [Algebra k K] (n : ℕ) (P : aux_sym_3815 k ι τ) : Prop :=
  ∀ (D D' : Fin τ → Derivation k K K) (U : Matrix (Fin τ) (Fin τ) K), (∀ a x, D' a x = ∑ b, U a b * D b x) →
    ∀ y : ι → K, ev D' y P = U.det ^ n * ev D y P
def AuxNs3035 (K : Type) [Field K] [Algebra k K] (m : ι → ℕ) (n e κ : ℕ) (P : aux_sym_3815 k ι τ) : Prop :=
  AuxNs262 K n P ∧ P.IsWeightedHomogeneous (fun p => m p.1) e ∧ P.weightedTotalDegree (fun p => m p.1 - 1) ≤ κ

section
variable {m : ι → ℕ} {n n' e e' κ κ' : ℕ} {P P' : aux_sym_3815 k ι τ}
theorem le_of_mvpoly_lem_37 {σ : Type} (w : σ → ℕ) (P P' : MvPolynomial σ k) {a b : ℕ}
    (hP : P.weightedTotalDegree w ≤ a) (hP' : P'.weightedTotalDegree w ≤ b) :
    (P * P').weightedTotalDegree w ≤ a + b := by
  classical
  unfold weightedTotalDegree at *
  rw [Finset.sup_le_iff] at *
  intro d hd
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (support_mul P P' hd)
  rw [map_add]
  exact Nat.add_le_add (hP x hx) (hP' y hy)

theorem le_of_mvpoly_lem_69 {σ : Type} (w : σ → ℕ) (P P' : MvPolynomial σ k) (c : k) {a : ℕ}
    (hP : P.weightedTotalDegree w ≤ a) (hP' : P'.weightedTotalDegree w ≤ a) :
    (P + c • P').weightedTotalDegree w ≤ a := by
  classical
  unfold weightedTotalDegree at *
  rw [Finset.sup_le_iff] at *
  intro d hd
  rcases Finset.mem_union.mp (support_add hd) with h | h
  · exact hP d h
  · exact hP' d (support_smul h)

theorem finsupp_eq_lem_162 {σ σ' : Type} (f : σ → σ') (w : σ' → ℕ) (u : σ →₀ ℕ) :
    Finsupp.weight w (Finsupp.mapDomain f u) = Finsupp.weight (w ∘ f) u := by
  classical
  simp only [Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => add_smul _ _ _)]
  rfl

theorem of_mvpoly_lem_18 {σ σ' : Type} (f : σ → σ') (w : σ' → ℕ) (Q : MvPolynomial σ k) {e : ℕ}
    (h : Q.IsWeightedHomogeneous (w ∘ f) e) : (rename f Q).IsWeightedHomogeneous w e := by
  classical
  intro d hd
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero f Q d hd
  rw [finsupp_eq_lem_162]
  exact h hu

theorem AuxNs3035.mul (h : AuxNs3035 K m n e κ P) (h' : AuxNs3035 K m n' e' κ' P') : AuxNs3035 K m (n + n') (e + e') (κ + κ') (P * P') := by
  refine ⟨fun D D' U hU y => ?_, h.2.1.mul h'.2.1, le_of_mvpoly_lem_37 _ _ _ h.2.2 h'.2.2⟩
  rw [map_mul, map_mul, h.1 D D' U hU y, h'.1 D D' U hU y, pow_add]
  ring
theorem AuxNs3035.add (h : AuxNs3035 K m n e κ P) (h' : AuxNs3035 K m n e κ P') (c : k) : AuxNs3035 K m n e κ (P + c • P') := by
  refine ⟨fun D D' U hU y => ?_, ?_, le_of_mvpoly_lem_69 _ _ _ c h.2.2 h'.2.2⟩
  · rw [map_add, map_smul, map_add, map_smul, h.1 D D' U hU y, h'.1 D D' U hU y, mul_add, mul_smul_comm]
  · exact (weightedHomogeneousSubmodule k _ e).add_mem h.2.1 ((weightedHomogeneousSubmodule k _ e).smul_mem c h'.2.1)
theorem AuxNs3035.aux_decl_80 {Q : MvPolynomial ι k} (h : Q.IsWeightedHomogeneous m e) (h' : Q.weightedTotalDegree (fun i => m i - 1) ≤ κ) :
    AuxNs3035 K m 0 e κ (rename (fun i => (i, ([] : List (Fin τ)))) Q) := by
  refine ⟨fun D D' U hU y => ?_, of_mvpoly_lem_18 _ _ Q h, ?_⟩
  · simp only [ev, aeval_rename, pow_zero, one_mul]
    rfl
  · rw [weightedTotalDegree_rename_of_injective (fun a b hab => (Prod.mk.inj hab).1)]
    exact h'
theorem finsupp_list_le_lem (f g : ι → ℕ) (e₁ e₂ κ₁ κ₂ : ℕ) (A B : aux_sym_3815 k ι τ)
    (hA : A ∈ restrictSupport k {d | Finsupp.weight (fun p : ι × List (Fin τ) => f p.1) d = e₁ ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => g p.1) d ≤ κ₁})
    (hB : B ∈ restrictSupport k {d | Finsupp.weight (fun p : ι × List (Fin τ) => f p.1) d = e₂ ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => g p.1) d ≤ κ₂}) :
    A * B ∈ restrictSupport k {d | Finsupp.weight (fun p : ι × List (Fin τ) => f p.1) d = e₁ + e₂ ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => g p.1) d ≤ κ₁ + κ₂} := by
  classical
  rw [mem_restrictSupport_iff] at *
  intro d hd
  obtain ⟨d₁, h₁, d₂, h₂, rfl⟩ := Finset.mem_add.1 (support_mul A B hd)
  obtain ⟨a1, a2⟩ := hA h₁
  obtain ⟨aux_sym_8407, aux_sym_6691⟩ := hB h₂
  refine ⟨?_, ?_⟩
  · rw [map_add, a1, aux_sym_8407]
  · rw [map_add]; omega

theorem finsupp_list_eq_zero_lem (f g : ι → ℕ) (c : k) :
    (C c : aux_sym_3815 k ι τ) ∈ restrictSupport k {d | Finsupp.weight (fun p : ι × List (Fin τ) => f p.1) d = 0 ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => g p.1) d ≤ 0} := by
  rw [mem_restrictSupport_iff, ← monomial_zero']
  intro d hd
  have := support_monomial_subset hd
  rw [Finset.mem_singleton] at this
  subst this
  simp

theorem finsupp_list_le_of_finset_lem {α : Type} (f g : ι → ℕ) (s : Finset α) (F : α → aux_sym_3815 k ι τ) (de aux_sym_6987 : α → ℕ)
    (h : ∀ i ∈ s, F i ∈ restrictSupport k {d | Finsupp.weight (fun p : ι × List (Fin τ) => f p.1) d = de i ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => g p.1) d ≤ aux_sym_6987 i}) :
    (∏ i ∈ s, F i) ∈ restrictSupport k {d | Finsupp.weight (fun p : ι × List (Fin τ) => f p.1) d = ∑ i ∈ s, de i ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => g p.1) d ≤ ∑ i ∈ s, aux_sym_6987 i} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 := finsupp_list_eq_zero_lem f g (τ := τ) (1 : k)
    rw [C_1] at h1
    simpa using h1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    exact finsupp_list_le_lem f g _ _ _ _ _ _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem det_finsupp_le_of_matrix_lem (f g : ι → ℕ) (N : Matrix (Fin τ) (Fin τ) (aux_sym_3815 k ι τ)) (de : Fin τ → ℕ)
    (h : ∀ r c, N r c ∈ restrictSupport k {d | Finsupp.weight (fun p : ι × List (Fin τ) => f p.1) d = de r ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => g p.1) d ≤ 0}) :
    N.det ∈ restrictSupport k {d | Finsupp.weight (fun p : ι × List (Fin τ) => f p.1) d = ∑ r, de r ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => g p.1) d ≤ 0} := by
  rw [Matrix.det_apply]
  refine Submodule.sum_mem _ fun σ _ => ?_
  rw [Units.smul_def]
  refine Submodule.smul_of_tower_mem _ _ ?_
  have := finsupp_list_le_of_finset_lem f g Finset.univ (fun i => N (σ i) i) (fun i => de (σ i)) (fun _ => 0)
    (fun i _ => h (σ i) i)
  simpa [Equiv.sum_comp σ de] using this

theorem finsupp_list_le_lem_3 (f g : ι → ℕ) (e₁ κ₁ : ℕ) (a : Fin τ) (A : aux_sym_3815 k ι τ)
    (hA : A ∈ restrictSupport k {d | Finsupp.weight (fun p : ι × List (Fin τ) => f p.1) d = e₁ ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => g p.1) d ≤ κ₁}) :
    mkDerivation k (fun p : ι × List (Fin τ) => (X (p.1, a :: p.2) : aux_sym_3815 k ι τ)) A ∈
      restrictSupport k {d | Finsupp.weight (fun p : ι × List (Fin τ) => f p.1) d = e₁ ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => g p.1) d ≤ κ₁} := by
  classical
  rw [as_sum A, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [mkDerivation_monomial]
  refine Submodule.smul_of_tower_mem _ _ ?_
  rw [Finsupp.sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [smul_eq_mul, X, monomial_mul_monomial, mem_restrictSupport_iff]
  intro d' hd'
  have h' := support_monomial_subset hd'
  rw [Finset.mem_singleton] at h'
  subst h'
  have h_step_17771 := ((mem_restrictSupport_iff k).1 hA) hd
  have hle : Finsupp.single i 1 ≤ d := by
    rw [Finsupp.single_le_iff]; exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)
  have key : ∀ w : ι → ℕ, Finsupp.weight (fun p : ι × List (Fin τ) => w p.1)
      (d - Finsupp.single i 1 + Finsupp.single (i.1, a :: i.2) 1) =
      Finsupp.weight (fun p : ι × List (Fin τ) => w p.1) d := by
    intro w
    conv_rhs => rw [← tsub_add_cancel_of_le hle]
    simp [map_add, Finsupp.weight_single]
  simp only [Set.mem_ofPred_eq, key]
  exact h_step_17771

theorem finsupp_list_iff_lem (f g : ι → ℕ) (e₁ κ₁ : ℕ) (A : aux_sym_3815 k ι τ) :
    (A.IsWeightedHomogeneous (fun p : ι × List (Fin τ) => f p.1) e₁ ∧
      A.weightedTotalDegree (fun p : ι × List (Fin τ) => g p.1) ≤ κ₁) ↔
    A ∈ restrictSupport k {d | Finsupp.weight (fun p : ι × List (Fin τ) => f p.1) d = e₁ ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => g p.1) d ≤ κ₁} := by
  rw [mem_restrictSupport_iff]
  constructor
  · rintro ⟨h1, h2⟩ d hd
    exact ⟨h1 (mem_support_iff.1 hd), (le_weightedTotalDegree _ hd).trans h2⟩
  · intro h
    refine ⟨fun d hd => (h (mem_support_iff.2 hd)).1, ?_⟩
    unfold weightedTotalDegree
    exact Finset.sup_le fun d hd => (h hd).2

theorem list_eq_of_derivation_lem (D : Fin τ → Derivation k K K) (y : ι → K) (a : Fin τ) (A : aux_sym_3815 k ι τ) :
    ev D y (mkDerivation k (fun p : ι × List (Fin τ) => (X (p.1, a :: p.2) : aux_sym_3815 k ι τ)) A) = D a (ev D y A) := by
  have hX : ∀ q : ι × List (Fin τ), ev D y (X (q.1, a :: q.2)) = D a (ev D y (X q)) := fun q => by
    simp only [ev, aeval_X]; rfl
  induction A using MvPolynomial.induction_on with
  | C c =>
    have hc : (C c : aux_sym_3815 k ι τ) = algebraMap k _ c := rfl
    rw [hc, Derivation.map_algebraMap, map_zero, AlgHom.commutes, Derivation.map_algebraMap]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p q hp => simp only [Derivation.leibniz, map_add, map_mul, smul_eq_mul, mkDerivation_X, hp, hX]

theorem finsupp_list_le_lem_2 (f g : ι → ℕ) (e₁ e₂ κ₁ κ₂ : ℕ) (A : aux_sym_3815 k ι τ) (he : e₁ = e₂) (hk : κ₁ ≤ κ₂)
    (hA : A ∈ restrictSupport k {d | Finsupp.weight (fun p : ι × List (Fin τ) => f p.1) d = e₁ ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => g p.1) d ≤ κ₁}) :
    A ∈ restrictSupport k {d | Finsupp.weight (fun p : ι × List (Fin τ) => f p.1) d = e₂ ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => g p.1) d ≤ κ₂} := by
  refine restrictSupport_mono k ?_ hA
  rintro d ⟨h1, h2⟩
  exact ⟨he ▸ h1, h2.trans hk⟩

theorem sum_eq_lem_142 (e' : ℕ) (a : Fin τ) : (∑ r : Fin τ, if r = a then 0 else e') = (τ - 1) * e' := by
  have h1 : (∑ r : Fin τ, if r = a then 0 else e') + ∑ r : Fin τ, (if r = a then e' else 0) = ∑ _r : Fin τ, e' := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> simp
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at h1
  have hτ := a.pos
  obtain ⟨t, rfl⟩ : ∃ t, τ = t + 1 := ⟨τ - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  rw [add_mul, one_mul] at h1
  omega

theorem aux_eq_lem_8655 (e' e₁ n₁ : ℕ) (hτ : 1 ≤ τ) :
    τ * e' + ((τ - 1) * e' + (e₁ + (2 * τ - 1) * e' * n₁)) = e₁ + (2 * τ - 1) * e' * (n₁ + 1) := by
  obtain ⟨t, rfl⟩ : ∃ t, τ = t + 1 := ⟨τ - 1, by omega⟩
  have h2 : 2 * (t + 1) - 1 = 2 * t + 1 := by omega
  rw [Nat.add_sub_cancel, h2]
  ring

theorem matrix_list_of_derivation_lem_2 (D : Fin τ → Derivation k K K) (y : ι → K) (s : Fin τ → aux_sym_3815 k ι τ) :
    (ev D y).mapMatrix (Matrix.of fun a c =>
      mkDerivation k (fun p : ι × List (Fin τ) => (X (p.1, a :: p.2) : aux_sym_3815 k ι τ)) (s c)) =
    Matrix.of fun a c => D a (ev D y (s c)) := by
  ext a c
  simp [list_eq_of_derivation_lem]

theorem matrix_list_of_derivation_lem (D : Fin τ → Derivation k K K) (y : ι → K) (s : Fin τ → aux_sym_3815 k ι τ) (b a : Fin τ) :
    ev D y ((Matrix.of fun a c =>
      mkDerivation k (fun p : ι × List (Fin τ) => (X (p.1, a :: p.2) : aux_sym_3815 k ι τ)) (s c)).adjugate b a) =
    (Matrix.of fun a c => D a (ev D y (s c))).adjugate b a := by
  rw [← matrix_list_of_derivation_lem_2 D y s, ← AlgHom.map_adjugate]
  rfl

theorem matrix_det_of_derivation_lem_11 (D : Fin τ → Derivation k K K) (y : ι → K) (s : Fin τ → aux_sym_3815 k ι τ) :
    ev D y ((Matrix.of fun a c =>
      mkDerivation k (fun p : ι × List (Fin τ) => (X (p.1, a :: p.2) : aux_sym_3815 k ι τ)) (s c)).det) =
    (Matrix.of fun a c => D a (ev D y (s c))).det := by
  rw [AlgHom.map_det, matrix_list_of_derivation_lem_2 D y s]

theorem matrix_det_eq_of_derivation_lem_19 (D D' : Fin τ → Derivation k K K) (M : Matrix (Fin τ) (Fin τ) K)
    (hD : ∀ a x, D a x = ∑ c, M a c * D' c x) (b : Fin τ) (x : K) :
    ∑ a, M.adjugate b a * D a x = M.det * D' b x := by
  simp_rw [hD, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← Matrix.mul_apply, Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem matrix_det_eq_of_derivation_lem_21 (D D' : Fin τ → Derivation k K K) (U M : Matrix (Fin τ) (Fin τ) K)
    (hU : ∀ a x, D' a x = ∑ c, U a c * D c x) (b : Fin τ) (x : K) :
    ∑ a, (U * M).adjugate b a * D' a x = U.det * ∑ a, M.adjugate b a * D a x := by
  rw [Matrix.adjugate_mul_distrib, Finset.mul_sum]
  simp_rw [hU, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← Matrix.mul_apply, Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul,
    Matrix.mul_one, Matrix.smul_apply, smul_eq_mul]

theorem aux_eq_lem_9874 (δ : K → K) (hδ : ∀ x z, δ (x * z) = x * δ z + z * δ x) (u : K) (N : ℕ) :
    u * δ (u ^ N) = N * u ^ N * δ u := by
  induction N with
  | zero =>
    have h1 : δ 1 = 0 := by
      have := hδ 1 1
      simp only [one_mul, mul_one] at this
      linear_combination -this
    simp [h1]
  | succ N ih =>
    rw [pow_succ, hδ]
    push_cast
    linear_combination u * ih

theorem sum_eq_of_derivation_lem_26 (D : Fin τ → Derivation k K K) (c : Fin τ → K) (x z : K) :
    ∑ a, c a * D a (x * z) = x * ∑ a, c a * D a z + z * ∑ a, c a * D a x := by
  simp only [Derivation.leibniz, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

theorem matrix_det_lem_25 (m : ι → ℕ) (e' : ℕ) (s : Fin τ → aux_sym_3815 k ι τ) (hs : ∀ a, AuxNs3035 K m 0 e' 0 (s a)) :
    AuxNs3035 K m 1 (τ * e') 0 (Matrix.of fun a c =>
      mkDerivation k (fun p : ι × List (Fin τ) => (X (p.1, a :: p.2) : aux_sym_3815 k ι τ)) (s c)).det := by
  refine ⟨?_, (finsupp_list_iff_lem m (fun i => m i - 1) _ _ _).2 ?_⟩
  · intro D D' U hU y
    rw [matrix_det_of_derivation_lem_11, matrix_det_of_derivation_lem_11, pow_one, ← Matrix.det_mul]
    congr 1
    ext a c
    rw [Matrix.of_apply, Matrix.mul_apply, hU, (hs c).1 D D' U hU y, pow_zero, one_mul]
    rfl
  · have hs' : ∀ c, s c ∈ restrictSupport k {d | Finsupp.weight (fun p : ι × List (Fin τ) => m p.1) d = e' ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => (fun i => m i - 1) p.1) d ≤ 0} := fun c =>
      (finsupp_list_iff_lem m (fun i => m i - 1) e' 0 (s c)).1 (hs c).2
    have := det_finsupp_le_of_matrix_lem m (fun i => m i - 1) _ (fun _ => e')
      (fun r c => finsupp_list_le_lem_3 m (fun i => m i - 1) e' 0 r (s c) (hs' c))
    exact finsupp_list_le_lem_2 m (fun i => m i - 1) _ (τ * e') _ 0 _ (by simp) le_rfl this

theorem derivation_sum_eq_of_list_lem (m : ι → ℕ) (e e' κ : ℕ) (s : Fin τ → aux_sym_3815 k ι τ) (hs : ∀ a, AuxNs3035 K m 0 e' 0 (s a))
    (P : aux_sym_3815 k ι τ) (hP : AuxNs3035 K m 0 e κ P) (l : List (Fin τ)) :
    ∃ Q : aux_sym_3815 k ι τ, AuxNs3035 K m (2 * l.length) (e + (2 * τ - 1) * e' * l.length) κ Q ∧
      ∀ (D D' : Fin τ → Derivation k K K) (y : ι → K), (∀ a x, D a x = ∑ b, D a (ev D y (s b)) * D' b x) →
        ev D y Q = aux_sym_211 D (fun b => ev D y (s b)) ^ (2 * l.length) * aux_sym_10583.aux_sym_1508 D' l (ev D y P) := by
  induction l with
  | nil => exact ⟨P, by simpa using hP, fun D D' y _ => by simp [aux_sym_10583.aux_sym_1508]⟩
  | cons b l ih =>
    obtain ⟨Q, hQ, h_step_4264⟩ := ih
    have aux_sym_5952 := matrix_det_lem_25 (K := K) m e' s hs
    set Δ : Fin τ → Derivation k (aux_sym_3815 k ι τ) (aux_sym_3815 k ι τ) := fun a =>
      mkDerivation k (fun p : ι × List (Fin τ) => (X (p.1, a :: p.2) : aux_sym_3815 k ι τ)) with hΔ
    set Mf : Matrix (Fin τ) (Fin τ) (aux_sym_3815 k ι τ) := Matrix.of fun a c => Δ a (s c) with hMf
    set J := Mf.det with h_step_5234
    have aux_sym_398 : ∀ (D : Fin τ → Derivation k K K) (y : ι → K) (a : Fin τ) (A : aux_sym_3815 k ι τ),
        ev D y (Δ a A) = D a (ev D y A) := fun D y a A => list_eq_of_derivation_lem D y a A
    have hadj : ∀ (D : Fin τ → Derivation k K K) (y : ι → K) (b a : Fin τ),
        ev D y (Mf.adjugate b a) = (Matrix.of fun a c => D a (ev D y (s c))).adjugate b a :=
      fun D y b a => matrix_list_of_derivation_lem D y s b a
    have aux_sym_6395 : ∀ (D : Fin τ → Derivation k K K) (y : ι → K),
        ev D y J = (Matrix.of fun a c => D a (ev D y (s c))).det := fun D y => matrix_det_of_derivation_lem_11 D y s
    have hτ : 1 ≤ τ := b.pos
    have hs' : ∀ c, s c ∈ restrictSupport k {d | Finsupp.weight (fun p : ι × List (Fin τ) => m p.1) d = e' ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => (fun i => m i - 1) p.1) d ≤ 0} := fun c =>
      (finsupp_list_iff_lem m (fun i => m i - 1) e' 0 (s c)).1 (hs c).2
    have hQ' : Q ∈ restrictSupport k {d | Finsupp.weight (fun p : ι × List (Fin τ) => m p.1) d = (e + (2 * τ - 1) * e' * l.length) ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => (fun i => m i - 1) p.1) d ≤ κ} :=
      (finsupp_list_iff_lem m (fun i => m i - 1) _ _ Q).1 hQ.2
    have h_step_45809 : J ∈ restrictSupport k {d | Finsupp.weight (fun p : ι × List (Fin τ) => m p.1) d = (τ * e') ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => (fun i => m i - 1) p.1) d ≤ 0} := (finsupp_list_iff_lem m (fun i => m i - 1) _ _ _).1 aux_sym_5952.2
    have h_step_24298 : ∀ a, Mf.adjugate b a ∈ restrictSupport k {d | Finsupp.weight (fun p : ι × List (Fin τ) => m p.1) d = ((τ - 1) * e') ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => (fun i => m i - 1) p.1) d ≤ 0} := by
      intro a
      rw [Matrix.adjugate_apply]
      have := det_finsupp_le_of_matrix_lem m (fun i => m i - 1) (Mf.updateRow a (Pi.single b 1))
        (fun r => if r = a then 0 else e') ?_
      · exact finsupp_list_le_lem_2 m (fun i => m i - 1) _ ((τ - 1) * e') _ 0 _ (sum_eq_lem_142 e' a) le_rfl this
      · intro r c
        rw [Matrix.updateRow_apply]
        split_ifs with hr
        · rw [Pi.single_apply]
          split_ifs
          · have h1 := finsupp_list_eq_zero_lem m (fun i => m i - 1) (τ := τ) (1 : k)
            rw [C_1] at h1
            exact h1
          · exact Submodule.zero_mem _
        · exact finsupp_list_le_lem_3 m (fun i => m i - 1) e' 0 r (s c) (hs' c)
    have hδ : ∀ (A : aux_sym_3815 k ι τ) (e₁ κ₁ : ℕ), A ∈ restrictSupport k {d | Finsupp.weight (fun p : ι × List (Fin τ) => m p.1) d = e₁ ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => (fun i => m i - 1) p.1) d ≤ κ₁} →
        (∑ a, Mf.adjugate b a * Δ a A) ∈ restrictSupport k {d | Finsupp.weight (fun p : ι × List (Fin τ) => m p.1) d = ((τ - 1) * e' + e₁) ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => (fun i => m i - 1) p.1) d ≤ κ₁} := by
      intro A e₁ κ₁ hA
      refine Submodule.sum_mem _ fun a _ => ?_
      exact finsupp_list_le_lem_2 m (fun i => m i - 1) _ ((τ - 1) * e' + e₁) _ κ₁ _ rfl (by simp)
        (finsupp_list_le_lem m (fun i => m i - 1) _ _ _ _ _ _ (h_step_24298 a)
          (finsupp_list_le_lem_3 m (fun i => m i - 1) e₁ κ₁ a A hA))
    refine ⟨J * (∑ a, Mf.adjugate b a * Δ a Q) - (2 * l.length) • (Q * ∑ a, Mf.adjugate b a * Δ a J),
      ⟨?_, (finsupp_list_iff_lem m (fun i => m i - 1) (e + (2 * τ - 1) * e' * (b :: l).length) κ _).2 ?_⟩, ?_⟩
    · intro D D'' U hU y
      have hM : (Matrix.of fun a c => D'' a (ev D'' y (s c))) = U * Matrix.of fun a c => D a (ev D y (s c)) := by
        ext a c
        rw [Matrix.of_apply, Matrix.mul_apply, hU, (hs c).1 D D'' U hU y, pow_zero, one_mul]
        rfl
      have h_step_4137 : ev D'' y J = U.det * ev D y J := by rw [aux_sym_6395, aux_sym_6395, hM, Matrix.det_mul]
      have h_step_7095 := hQ.1 D D'' U hU y
      simp only [map_sub, map_mul, map_nsmul, map_sum, aux_sym_398, hadj, hM, h_step_4137, h_step_7095]
      simp only [matrix_det_eq_of_derivation_lem_21 D D'' U _ hU, sum_eq_of_derivation_lem_26, nsmul_eq_mul, List.length_cons]
      have aux_sym_5406 := aux_eq_lem_9874 (fun x => ∑ a, (Matrix.of fun a c => D a (ev D y (s c))).adjugate b a * D a x)
        (fun x z => sum_eq_of_derivation_lem_26 D _ x z) U.det (2 * l.length)
      beta_reduce at aux_sym_5406
      linear_combination (U.det * ev D y J * ev D y Q) * aux_sym_5406
    · rw [List.length_cons]
      refine Submodule.sub_mem _ ?_ (Submodule.smul_of_tower_mem _ _ ?_)
      · exact finsupp_list_le_lem_2 m (fun i => m i - 1) _ (e + (2 * τ - 1) * e' * (l.length + 1)) _ κ _ (aux_eq_lem_8655 e' e l.length hτ) (by simp)
          (finsupp_list_le_lem m (fun i => m i - 1) _ _ _ _ _ _ h_step_45809 (hδ Q _ _ hQ'))
      · exact finsupp_list_le_lem_2 m (fun i => m i - 1) _ (e + (2 * τ - 1) * e' * (l.length + 1)) _ κ _ (by rw [← aux_eq_lem_8655 e' e l.length hτ]; ring) (by simp)
          (finsupp_list_le_lem m (fun i => m i - 1) _ _ _ _ _ _ hQ' (hδ J _ _ h_step_45809))
    · intro D D' y hD
      have hfr := fun x => matrix_det_eq_of_derivation_lem_19 D D' (Matrix.of fun a c => D a (ev D y (s c))) hD b x
      have h_step_4656 : aux_sym_211 D (fun b => ev D y (s b)) = (Matrix.of fun a c => D a (ev D y (s c))).det := rfl
      have aux_sym_2511 : aux_sym_10583.aux_sym_1508 D' (b :: l) (ev D y P) = D' b (aux_sym_10583.aux_sym_1508 D' l (ev D y P)) := rfl
      rw [aux_sym_2511, h_step_4656]
      have h_step_8187 := h_step_4264 D D' y hD
      rw [h_step_4656] at h_step_8187
      simp only [map_sub, map_mul, map_nsmul, map_sum, aux_sym_398, hadj, aux_sym_6395, nsmul_eq_mul, map_natCast, List.length_cons]
      simp only [hfr]
      rw [h_step_8187]
      simp only [Derivation.leibniz, smul_eq_mul]
      have aux_sym_5406 := aux_eq_lem_9874 (D' b) (fun x z => by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul])
        (Matrix.of fun a c => D a (ev D y (s c))).det (2 * l.length)
      linear_combination ((Matrix.of fun a c => D a (ev D y (s c))).det * aux_sym_10583.aux_sym_1508 D' l (ev D y P)) * aux_sym_5406

theorem AuxNs3035.aux_sym_1508 (s : Fin τ → aux_sym_3815 k ι τ) (hs : ∀ a, AuxNs3035 K m 0 e' 0 (s a)) (h : AuxNs3035 K m 0 e κ P) (l : List (Fin τ)) :
    ∃ J Q : aux_sym_3815 k ι τ, AuxNs3035 K m 1 (τ * e') 0 J ∧ AuxNs3035 K m (2 * l.length) (e + (2 * τ - 1) * e' * l.length) κ Q ∧
      ∀ (D D' : Fin τ → Derivation k K K) (y : ι → K), (∀ a x, D a x = ∑ b, D a (ev D y (s b)) * D' b x) →
        ev D y J = aux_sym_211 D (fun b => ev D y (s b)) ∧ ev D y Q = ev D y J ^ (2 * l.length) * aux_sym_10583.aux_sym_1508 D' l (ev D y P) := by
  obtain ⟨Q, hQ, h_step_4264⟩ := derivation_sum_eq_of_list_lem (K := K) m e e' κ s hs P h l
  exact ⟨_, Q, matrix_det_lem_25 m e' s hs, hQ, fun D D' y hD =>
    ⟨matrix_det_of_derivation_lem_11 D y s, by rw [matrix_det_of_derivation_lem_11 D y s]; exact h_step_4264 D D' y hD⟩⟩
def mvpolyFinsuppDef {σ : Type} (w w' : σ → ℕ) (e κ : ℕ) (Q : MvPolynomial σ k) : Prop :=
  ∀ s ∈ Q.support, Finsupp.weight w s = e ∧ Finsupp.weight w' s ≤ κ

theorem aux_lem_20187 {σ : Type} (w w' : σ → ℕ) (e κ : ℕ) : mvpolyFinsuppDef (k := k) w w' e κ 0 := by
  intro s hs; simp at hs

theorem of_mvpoly_lem_70 {σ : Type} (w w' : σ → ℕ) (e κ : ℕ) (Q R : MvPolynomial σ k)
    (hQ : mvpolyFinsuppDef w w' e κ Q) (hR : mvpolyFinsuppDef w w' e κ R) : mvpolyFinsuppDef w w' e κ (Q + R) := by
  classical
  intro s hs
  rcases Finset.mem_union.1 (MvPolynomial.support_add hs) with h | h
  exacts [hQ s h, hR s h]

theorem of_mvpoly_lem_290 {σ : Type} (w w' : σ → ℕ) (e κ : ℕ) (Q : MvPolynomial σ k)
    (hQ : mvpolyFinsuppDef w w' e κ Q) : mvpolyFinsuppDef w w' e κ (-Q) := by
  intro s hs; rw [MvPolynomial.support_neg] at hs; exact hQ s hs

theorem of_mvpoly_lem_199 {σ : Type} (w w' : σ → ℕ) (e κ : ℕ) (c : k) (Q : MvPolynomial σ k)
    (hQ : mvpolyFinsuppDef w w' e κ Q) : mvpolyFinsuppDef w w' e κ (c • Q) := by
  intro s hs; exact hQ s (MvPolynomial.support_smul hs)

theorem sum_mem_of_mvpoly_finset_lem_2 {σ α : Type} (w w' : σ → ℕ) (e κ : ℕ) (S : Finset α) (Q : α → MvPolynomial σ k)
    (hQ : ∀ a ∈ S, mvpolyFinsuppDef w w' e κ (Q a)) : mvpolyFinsuppDef w w' e κ (∑ a ∈ S, Q a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using aux_lem_20187 (k := k) w w' e κ
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact of_mvpoly_lem_70 w w' e κ _ _ (hQ a (Finset.mem_insert_self a S))
      (ih fun b hb => hQ b (Finset.mem_insert_of_mem hb))

theorem of_mvpoly_lem_61 {σ : Type} (w w' : σ → ℕ) (e κ e' κ' : ℕ) (Q R : MvPolynomial σ k)
    (hQ : mvpolyFinsuppDef w w' e κ Q) (hR : mvpolyFinsuppDef w w' e' κ' R) :
    mvpolyFinsuppDef w w' (e + e') (κ + κ') (Q * R) := by
  classical
  intro s hs
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul Q R hs)
  obtain ⟨h1, h2⟩ := hQ a ha
  obtain ⟨h3, h4⟩ := hR b hb
  simp only [map_add]
  exact ⟨by omega, by omega⟩

theorem aux_lem_28999 {σ : Type} (w w' : σ → ℕ) (κ : ℕ) : mvpolyFinsuppDef (k := k) w w' 0 κ 1 := by
  intro s hs
  rw [show (1 : MvPolynomial σ k) = monomial 0 1 from rfl] at hs
  rw [Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hs)]; simp

theorem sum_prod_mem_of_mvpoly_lem_12 {σ α : Type} (w w' : σ → ℕ) (d c : α → ℕ) (S : Finset α) (Q : α → MvPolynomial σ k)
    (hQ : ∀ a ∈ S, mvpolyFinsuppDef w w' (d a) (c a) (Q a)) :
    mvpolyFinsuppDef w w' (∑ a ∈ S, d a) (∑ a ∈ S, c a) (∏ a ∈ S, Q a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using aux_lem_28999 (k := k) w w' 0
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    exact of_mvpoly_lem_61 w w' _ _ _ _ _ _ (hQ a (Finset.mem_insert_self a S))
      (ih fun b hb => hQ b (Finset.mem_insert_of_mem hb))

theorem finsupp_eq_lem_120 {σ : Type} (w : σ → ℕ) (x : σ) : Finsupp.weight w (Finsupp.single x 1) = w x := by
  simp [Finsupp.weight_apply]

theorem det_sum_of_mvpoly_lem_2 {σ : Type} (w w' : σ → ℕ) {r : ℕ} (d d' : Fin r → ℕ) (κ : ℕ)
    (M : Matrix (Fin r) (Fin r) (MvPolynomial σ k)) (hM : ∀ a b, mvpolyFinsuppDef w w' (d a + d' b) κ (M a b)) :
    mvpolyFinsuppDef w w' (∑ a, d a + ∑ b, d' b) (r * κ) M.det := by
  rw [Matrix.det_apply]
  apply sum_mem_of_mvpoly_finset_lem_2
  intro π _
  have hp := sum_prod_mem_of_mvpoly_lem_12 w w' (fun i => d (π i) + d' i) (fun _ => κ) Finset.univ (fun i => M (π i) i)
    (fun i _ => hM _ _)
  have e1 : ∑ i, (d (π i) + d' i) = ∑ a, d a + ∑ b, d' b := by rw [Finset.sum_add_distrib, Equiv.sum_comp]
  have e2 : ∑ _i : Fin r, κ = r * κ := by simp
  rw [e1, e2] at hp
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h
  · rw [h, one_smul]; exact hp
  · rw [h, Units.neg_smul, one_smul]; exact of_mvpoly_lem_290 _ _ _ _ _ hp

theorem mvpoly_lem_22 {σ : Type} (w w' : σ → ℕ) (f : σ → σ) (hf : ∀ v, w (f v) = w v)
    (hf' : ∀ v, w' (f v) = w' v) (e κ : ℕ) (Q : MvPolynomial σ k) (hQ : mvpolyFinsuppDef w w' e κ Q) :
    mvpolyFinsuppDef w w' e κ (MvPolynomial.mkDerivation k (fun v => (X (f v) : MvPolynomial σ k)) Q) := by
  classical
  rw [Q.as_sum, map_sum]
  apply sum_mem_of_mvpoly_finset_lem_2
  intro s hs
  obtain ⟨h1, h2⟩ := hQ s hs
  rw [MvPolynomial.mkDerivation_monomial]
  apply of_mvpoly_lem_199
  unfold Finsupp.sum
  apply sum_mem_of_mvpoly_finset_lem_2
  intro v aux_sym_6589
  simp only []
  rw [smul_eq_mul, X, monomial_mul_monomial]
  have hle : Finsupp.single v 1 ≤ s := by
    rw [Finsupp.single_le_iff]; exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 aux_sym_6589)
  have hs' : s = (s - Finsupp.single v 1) + Finsupp.single v 1 := (tsub_add_cancel_of_le hle).symm
  intro u hu
  rw [Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hu)]
  have a1 := congrArg (Finsupp.weight w) hs'
  have a2 := congrArg (Finsupp.weight w') hs'
  simp only [map_add, finsupp_eq_lem_120] at a1 a2 ⊢
  rw [hf, hf']
  exact ⟨by omega, by omega⟩

theorem of_mvpoly_lem_208 {σ : Type} (w w' : σ → ℕ) (e κ : ℕ) (Q : MvPolynomial σ k)
    (h1 : Q.IsWeightedHomogeneous w e) (h2 : Q.weightedTotalDegree w' ≤ κ) : mvpolyFinsuppDef w w' e κ Q :=
  fun _ hs => ⟨h1 (MvPolynomial.mem_support_iff.1 hs), (le_weightedTotalDegree w' hs).trans h2⟩

theorem le_of_mvpoly_lem_50 {σ : Type} (w w' : σ → ℕ) (e κ : ℕ) (Q : MvPolynomial σ k)
    (h : mvpolyFinsuppDef w w' e κ Q) : Q.IsWeightedHomogeneous w e ∧ Q.weightedTotalDegree w' ≤ κ := by
  refine ⟨fun s hs => (h s (MvPolynomial.mem_support_iff.2 hs)).1, ?_⟩
  unfold weightedTotalDegree
  exact Finset.sup_le fun s hs => (h s hs).2

def derivationMvpolyDef_5 (j : Fin τ) : Derivation k (aux_sym_3815 k ι τ) (aux_sym_3815 k ι τ) :=
  MvPolynomial.mkDerivation k fun v => (X (v.1, j :: v.2) : aux_sym_3815 k ι τ)

theorem eq_of_derivation_lem_178 (D : Fin τ → Derivation k K K) (y : ι → K) (j : Fin τ) (Q : aux_sym_3815 k ι τ) :
    ev D y (derivationMvpolyDef_5 j Q) = D j (ev D y Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap, AlgHom.commutes, Derivation.map_algebraMap,
      map_zero]
  | add Q R hQ hR => rw [map_add, map_add, hQ, hR, map_add, map_add]
  | mul_X Q v hQ =>
    rw [Derivation.leibniz, map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hQ]
    simp [derivationMvpolyDef_5, ev, aux_sym_1508, smul_eq_mul]

theorem matrix_det_eq_of_derivation_lem_11 {t : ℕ} (D : Fin (t + 1) → Derivation k K K) (x : K) (s : Fin t → K) :
    aux_sym_211 D (Fin.cons x s) = ∑ i : Fin (t + 1),
      ((-1) ^ (i : ℕ) * (Matrix.of fun a b : Fin t => D (i.succAbove a) (s b)).det) * D i x := by
  unfold aux_sym_211
  rw [Matrix.det_succ_column_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (Matrix.of fun a b => D a ((Fin.cons x s : Fin (t + 1) → K) b)).submatrix i.succAbove Fin.succ =
      Matrix.of fun a b : Fin t => D (i.succAbove a) (s b) := by
    ext a b; simp
  rw [h]; simp only [Matrix.of_apply, Fin.cons_zero]; ring

theorem sum_eq_of_derivation_finset_lem_13 {α : Type} (S : Finset α) (E : α → Derivation k K K) (x : K) :
    (∑ i ∈ S, E i) x = ∑ i ∈ S, E i x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

def matrixDetSumDef_14 {t : ℕ} (p : Fin t → aux_sym_3815 k ι (t + 1)) (Q : aux_sym_3815 k ι (t + 1)) : aux_sym_3815 k ι (t + 1) :=
  ∑ i : Fin (t + 1), ((-1 : k) ^ (i : ℕ)) •
    ((Matrix.of fun a b : Fin t => derivationMvpolyDef_5 (i.succAbove a) (p b)).det * derivationMvpolyDef_5 i Q)

theorem eq_of_derivation_lem_14 {t : ℕ} (p : Fin t → aux_sym_3815 k ι (t + 1)) (D : Fin (t + 1) → Derivation k K K) (y : ι → K)
    (Q : aux_sym_3815 k ι (t + 1)) : ev D y (matrixDetSumDef_14 p Q) = aux_sym_211 D (Fin.cons (ev D y Q) fun a => ev D y (p a)) := by
  rw [matrix_det_eq_of_derivation_lem_11, matrixDetSumDef_14, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_mul, AlgHom.map_det, eq_of_derivation_lem_178, Algebra.smul_def, map_pow, map_neg, map_one, mul_assoc]
  congr 3
  ext a b; simp [eq_of_derivation_lem_178]

theorem of_derivation_lem_107 {t : ℕ} (p : Fin t → aux_sym_3815 k ι (t + 1)) (D : Fin (t + 1) → Derivation k K K) (y : ι → K)
    (a : ℕ) (Q : aux_sym_3815 k ι (t + 1)) : ev D y ((matrixDetSumDef_14 p)^[a] Q) =
      (fun x => aux_sym_211 D (Fin.cons x fun b => ev D y (p b)))^[a] (ev D y Q) := by
  induction a with
  | zero => rfl
  | succ a ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', eq_of_derivation_lem_14, ih]

theorem aux_lem_22929 (m : ι → ℕ) (j : Fin τ) (e κ : ℕ) (Q : aux_sym_3815 k ι τ)
    (hQ : mvpolyFinsuppDef (fun v => m v.1) (fun v => m v.1 - 1) e κ Q) :
    mvpolyFinsuppDef (fun v => m v.1) (fun v => m v.1 - 1) e κ (derivationMvpolyDef_5 j Q) :=
  mvpoly_lem_22 _ _ (fun v : ι × List (Fin τ) => (v.1, j :: v.2)) (fun _ => rfl) (fun _ => rfl) e κ Q hQ

theorem aux_lem_26896 (m : ι → ℕ) {t : ℕ} (p : Fin t → aux_sym_3815 k ι (t + 1))
    (hp : ∀ b, mvpolyFinsuppDef (fun v => m v.1) (fun v => m v.1 - 1) 1 0 (p b)) (e κ : ℕ) (Q : aux_sym_3815 k ι (t + 1))
    (hQ : mvpolyFinsuppDef (fun v => m v.1) (fun v => m v.1 - 1) e κ Q) :
    mvpolyFinsuppDef (fun v => m v.1) (fun v => m v.1 - 1) (e + t) κ (matrixDetSumDef_14 p Q) := by
  unfold matrixDetSumDef_14
  apply sum_mem_of_mvpoly_finset_lem_2
  intro i _
  apply of_mvpoly_lem_199
  have aux_sym_6395 := det_sum_of_mvpoly_lem_2 (fun v : ι × List (Fin (t + 1)) => m v.1) (fun v => m v.1 - 1) (fun _ => 0)
    (fun _ => 1) 0 (Matrix.of fun a b : Fin t => derivationMvpolyDef_5 (i.succAbove a) (p b))
    (fun a b => by simpa using aux_lem_22929 m (i.succAbove a) 1 0 (p b) (hp b))
  simp only [Finset.sum_const_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    zero_add, mul_zero] at aux_sym_6395
  have := of_mvpoly_lem_61 _ _ _ _ _ _ _ _ aux_sym_6395 (aux_lem_22929 m i e κ Q hQ)
  rwa [add_comm t e, zero_add] at this

theorem aux_lem_7378 (m : ι → ℕ) {t : ℕ} (p : Fin t → aux_sym_3815 k ι (t + 1))
    (hp : ∀ b, mvpolyFinsuppDef (fun v => m v.1) (fun v => m v.1 - 1) 1 0 (p b)) (e κ : ℕ) (Q : aux_sym_3815 k ι (t + 1))
    (hQ : mvpolyFinsuppDef (fun v => m v.1) (fun v => m v.1 - 1) e κ Q) (a : ℕ) :
    mvpolyFinsuppDef (fun v => m v.1) (fun v => m v.1 - 1) (e + a * t) κ ((matrixDetSumDef_14 p)^[a] Q) := by
  induction a with
  | zero => simpa using hQ
  | succ a ih =>
    rw [Function.iterate_succ_apply']
    have := aux_lem_26896 m p hp _ κ _ ih
    rwa [show e + a * t + t = e + (a + 1) * t by ring] at this

theorem AuxNs3035.aux_decl_357 {t r : ℕ} (p : Fin t → aux_sym_3815 k ι (t + 1)) (hp : ∀ a, AuxNs3035 K m 0 1 0 (p a)) (g : Fin r → aux_sym_3815 k ι (t + 1))
    (e : Fin r → ℕ) (hg : ∀ a, AuxNs3035 K m n (e a) κ (g a)) : ∃ W : aux_sym_3815 k ι (t + 1),
    AuxNs3035 K m (n * r + r.choose 2) (∑ a, e a + t * r.choose 2) (r * κ) W ∧ ∀ (D : Fin (t + 1) → Derivation k K K) (y : ι → K),
      ev D y W = aux_sym_10583.aux_decl_357 (fun x => aux_sym_211 D (Fin.cons x fun a => ev D y (p a))) fun a => ev D y (g a) := by
  classical
  have aux_sym_398 : ∀ (D : Fin (t + 1) → Derivation k K K) (y : ι → K),
      ev D y (Matrix.of fun a b : Fin r => (matrixDetSumDef_14 p)^[a] (g b)).det =
        aux_sym_10583.aux_decl_357 (fun x => aux_sym_211 D (Fin.cons x fun a => ev D y (p a))) fun a => ev D y (g a) := by
    intro D y
    rw [AlgHom.map_det]; unfold aux_sym_10583.aux_decl_357; congr 1; ext a b; simp [of_derivation_lem_107]
  have hp' : ∀ b, mvpolyFinsuppDef (fun v => m v.1) (fun v => m v.1 - 1) 1 0 (p b) :=
    fun b => of_mvpoly_lem_208 _ _ _ _ _ (hp b).2.1 (hp b).2.2
  have hg' : ∀ b, mvpolyFinsuppDef (fun v => m v.1) (fun v => m v.1 - 1) (e b) κ (g b) :=
    fun b => of_mvpoly_lem_208 _ _ _ _ _ (hg b).2.1 (hg b).2.2
  refine ⟨_, ⟨?_, ?_⟩, aux_sym_398⟩
  · intro D D' U hU y
    rw [aux_sym_398 D', aux_sym_398 D]
    have hp0 : ∀ b, ev D' y (p b) = ev D y (p b) := fun b => by simpa using (hp b).1 D D' U hU y
    have hg0 : ∀ b, ev D' y (g b) = U.det ^ n * ev D y (g b) := fun b => (hg b).1 D D' U hU y
    have h_step_4656 : ∀ s : Fin (t + 1) → K, aux_sym_211 D' s = U.det * aux_sym_211 D s := by
      intro s; unfold aux_sym_211; rw [← Matrix.det_mul]; congr 1; ext a b; simp [Matrix.mul_apply, hU]
    obtain ⟨aux_sym_1152, h_step_9243⟩ : ∃ aux_sym_1152 : Derivation k K K, ∀ x, aux_sym_1152 x = aux_sym_211 D (Fin.cons x fun b => ev D y (p b)) :=
      ⟨∑ i : Fin (t + 1),
        ((-1) ^ (i : ℕ) * (Matrix.of fun a b : Fin t => D (i.succAbove a) (ev D y (p b))).det) • D i,
        fun x => by rw [matrix_det_eq_of_derivation_lem_11, sum_eq_of_derivation_finset_lem_13]; simp only [Derivation.smul_apply, smul_eq_mul]⟩
    have e1 : (fun x => aux_sym_211 D' (Fin.cons x fun b => ev D' y (p b))) = ⇑(U.det • aux_sym_1152) := by
      funext x; rw [Derivation.smul_apply, smul_eq_mul, h_step_9243, ← h_step_4656]; simp only [hp0]
    have e2 : (fun x => aux_sym_211 D (Fin.cons x fun b => ev D y (p b))) = ⇑aux_sym_1152 := by funext x; rw [h_step_9243]
    have aux_sym_7858 : (fun b => ev D' y (g b)) = fun b => U.det ^ n * ev D y (g b) := funext hg0
    rw [e1, e2, aux_sym_7858, aux_eq_lem_9710, ← pow_mul, pow_add]
  · have hW := det_sum_of_mvpoly_lem_2 (fun v : ι × List (Fin (t + 1)) => m v.1) (fun v => m v.1 - 1)
      (fun a : Fin r => (a : ℕ) * t) e κ (Matrix.of fun a b : Fin r => (matrixDetSumDef_14 p)^[a] (g b))
      (fun a b => by
        have h := aux_lem_7378 m p hp' (e b) κ (g b) (hg' b) a
        rw [Nat.add_comm (e b)] at h; exact h)
    have hs : ∑ a : Fin r, (a : ℕ) * t = t * r.choose 2 := by
      rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun i => i) r, Finset.sum_range_id, Nat.choose_two_right,
        mul_comm]
    rw [hs, Nat.add_comm (t * r.choose 2)] at hW
    exact le_of_mvpoly_lem_50 _ _ _ _ _ hW
theorem alg_hom_eq_of_derivation_list_lem_3 (D : Fin τ → Derivation k K K) (c : k) (l : List (Fin τ)) (g : K) :
    aux_sym_1508 (fun a => algebraMap k K c • D a) l g = algebraMap k K c ^ l.length * aux_sym_1508 D l g := by
  induction l with
  | nil => simp [aux_sym_1508]
  | cons a l ih =>
    show (algebraMap k K c • D a) (aux_sym_1508 _ l g) = _ * D a (aux_sym_1508 D l g)
    rw [ih, Derivation.smul_apply, ← map_pow, ← Algebra.smul_def, (D a).map_smul, smul_eq_mul, Algebra.smul_def,
      map_pow, List.length_cons, pow_succ]
    ring

theorem alg_hom_eq_of_derivation_list_lem_2 (D : Fin τ → Derivation k K K) (l : List (Fin τ)) (hl : l ≠ []) (g : K) (c : k) :
    aux_sym_1508 D l (g + algebraMap k K c) = aux_sym_1508 D l g := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a l ih =>
    show D a (aux_sym_1508 D l _) = D a (aux_sym_1508 D l g)
    rcases eq_or_ne l [] with rfl | h
    · show D a (g + algebraMap k K c) = D a g
      rw [map_add, Derivation.map_algebraMap, add_zero]
    · rw [ih h]

theorem finsupp_le_lem_14 {σ : Type} (w aux_sym_3055 aux_sym_2416 : σ → ℕ) (h : ∀ p, w p ≤ aux_sym_3055 p + aux_sym_2416 p) (μ : σ →₀ ℕ) :
    Finsupp.weight w μ ≤ Finsupp.weight aux_sym_3055 μ + Finsupp.weight aux_sym_2416 μ := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun p _ => by rw [← mul_add]; exact Nat.mul_le_mul_left _ (h p)

theorem finsupp_eq_lem_150 {σ : Type} (w aux_sym_3055 aux_sym_2416 : σ → ℕ) (h : ∀ p, w p = aux_sym_3055 p + aux_sym_2416 p) (μ : σ →₀ ℕ) :
    Finsupp.weight w μ = Finsupp.weight aux_sym_3055 μ + Finsupp.weight aux_sym_2416 μ := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => by rw [← mul_add, h p]

theorem finsupp_list_eq_of_option_lem (w : Option ι → ℕ) (μ : (ι × List (Fin τ)) →₀ ℕ) :
    Finsupp.weight w (μ.sum fun p e => if p.2 = [] then Finsupp.single (some p.1) e
      else Finsupp.single none (e * p.2.length)) =
    Finsupp.weight (fun p : ι × List (Fin τ) => if p.2 = [] then w (some p.1) else w none * p.2.length) μ := by
  rw [map_finsuppSum, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)] <;> simp only [smul_eq_mul] <;> ring

theorem finsupp_eq_of_option_lem (w : Option ι → ℕ) (ν : Option ι →₀ ℕ) :
    Finsupp.weight w ν = ν none * w none + Finsupp.weight (fun i => w (some i)) ν.some := by
  rw [Finsupp.weight_apply, Finsupp.sum_option_index_smul, Finsupp.weight_apply, smul_eq_mul]

theorem finsupp_eq_lem_50 {σ : Type} (w : σ → ℕ) (q : σ → Prop) [DecidablePred q] (μ : σ →₀ ℕ) :
    Finsupp.weight w (μ.filter q) = Finsupp.weight (fun p => if q p then w p else 0) μ := by
  classical
  simp only [Finsupp.weight_apply, Finsupp.sum, Finsupp.support_filter, Finset.sum_filter, Finsupp.filter_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> simp

theorem mvpoly_finsupp_ne_lem (μ : (ι × List (Fin τ)) →₀ ℕ) (a : k) :
    aeval (fun p : ι × List (Fin τ) => if p.2 = [] then (X (some p.1) : MvPolynomial (Option ι) (aux_sym_3815 k ι τ))
      else X none ^ p.2.length * C (X p)) (monomial μ a) =
    monomial (μ.sum fun p e => if p.2 = [] then Finsupp.single (some p.1) e else Finsupp.single none (e * p.2.length))
      (monomial (μ.filter fun p => p.2 ≠ []) a) := by
  induction μ using Finsupp.induction with
  | zero => simp only [Finsupp.sum_zero_index, Finsupp.filter_zero, monomial_zero', aeval_C,
      MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  | single_add p e μ hp he ih =>
    rw [show monomial (Finsupp.single p e + μ) a = X p ^ e * monomial μ a by
      rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul]]
    rw [map_mul, map_pow, aeval_X, ih, Finsupp.sum_add_index' (by intro p; split_ifs <;> simp)
      (by intro p e1 e2; split_ifs <;> simp [add_mul]), Finsupp.sum_single_index (by split_ifs <;> simp),
      Finsupp.filter_add]
    by_cases h : p.2 = []
    · simp only [h, ite_true, X_pow_eq_monomial, monomial_mul_monomial, one_mul, ne_eq, not_true_eq_false,
        not_false_eq_true, Finsupp.filter_single_of_neg, zero_add]
    · simp only [h, ite_false]
      rw [mul_pow, ← pow_mul, ← map_pow, X_pow_eq_monomial, X_pow_eq_monomial, mul_assoc, C_mul_monomial,
        monomial_mul_monomial, monomial_mul_monomial, one_mul, Finsupp.filter_single_of_pos (fun q : ι × List (Fin τ) => q.2 ≠ []) h, mul_comm p.2.length e, one_mul]

open Classical in
theorem mvpoly_coeff_ne_lem (P : aux_sym_3815 k ι τ) (ν : Option ι →₀ ℕ) :
    (aeval (fun p : ι × List (Fin τ) => if p.2 = [] then (X (some p.1) : MvPolynomial (Option ι) (aux_sym_3815 k ι τ))
      else X none ^ p.2.length * C (X p)) P).coeff ν = ∑ μ ∈ P.support, if (μ.sum fun p e => if p.2 = [] then Finsupp.single (some p.1) e else Finsupp.single none (e * p.2.length)) = ν then
      monomial (μ.filter fun p => p.2 ≠ []) (P.coeff μ) else 0 := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [mvpoly_finsupp_ne_lem, coeff_monomial]

theorem finsupp_sum_ne_of_mvpoly_lem (P : aux_sym_3815 k ι τ) (ν : Option ι →₀ ℕ) (d : (ι × List (Fin τ)) →₀ ℕ)
    (hd : d ∈ ((aeval (fun p : ι × List (Fin τ) => if p.2 = [] then (X (some p.1) : MvPolynomial (Option ι) (aux_sym_3815 k ι τ))
      else X none ^ p.2.length * C (X p)) P).coeff ν).support) :
    ∃ μ ∈ P.support, (μ.sum fun p e => if p.2 = [] then Finsupp.single (some p.1) e else Finsupp.single none (e * p.2.length)) = ν ∧ μ.filter (fun p => p.2 ≠ []) = d := by
  classical
  rw [mem_support_iff, mvpoly_coeff_ne_lem, coeff_sum] at hd
  obtain ⟨μ, hμ, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  split_ifs at h with h1
  · rw [coeff_monomial] at h
    split_ifs at h with h2
    · exact ⟨μ, hμ, h1, h2⟩
    · exact absurd rfl h
  · simp at h

theorem mvpoly_alg_hom_eq_of_derivation_lem (D : Fin τ → Derivation k K K) (y : ι → K) (c : k) (c' : ι → k) (P : aux_sym_3815 k ι τ) :
    eval (fun z : Option ι => Option.elim z (algebraMap k K c) fun i => y i + algebraMap k K (c' i))
      (map (ev D y).toRingHom (aeval (fun p : ι × List (Fin τ) => if p.2 = [] then (X (some p.1) : MvPolynomial (Option ι) (aux_sym_3815 k ι τ))
      else X none ^ p.2.length * C (X p)) P)) =
    ev (fun a => algebraMap k K c • D a) (fun i => y i + algebraMap k K (c' i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [ev, MvPolynomial.algebraMap_apply]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p q hp =>
    simp only [map_mul, hp, aeval_X]
    congr 1
    obtain ⟨i, l⟩ := q
    simp only [ev, aeval_X]
    split_ifs with h
    · subst h
      simp [aux_sym_1508]
    · rw [alg_hom_eq_of_derivation_list_lem_3, alg_hom_eq_of_derivation_list_lem_2 _ _ h]
      simp [ev, aeval_X]

theorem alg_hom_eq_of_derivation_lem_25 (D : Fin τ → Derivation k K K) (y : ι → K) (c : k) (R : aux_sym_3815 k ι τ) (j : ℕ)
    (hR : R.IsWeightedHomogeneous (fun p => p.2.length) j) :
    ev (fun a => algebraMap k K c • D a) y R = algebraMap k K c ^ j * ev D y R := by
  conv_lhs => rw [R.as_sum]
  conv_rhs => rw [R.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  have hw := hR (mem_support_iff.1 hμ)
  simp only [ev, aeval_monomial, alg_hom_eq_of_derivation_list_lem_3]
  rw [← hw, Finsupp.weight_apply]
  simp only [mul_pow, Finsupp.prod_mul, ← pow_mul]
  rw [Finsupp.prod, Finsupp.prod, Finsupp.sum, Finset.prod_pow_eq_pow_sum]
  simp only [smul_eq_mul, mul_comm (List.length _)]
  ring

theorem mvpoly_det_eq_of_derivation_lem (n : ℕ) (P : aux_sym_3815 k ι τ) (hP : AuxNs262 K n P) (D D' : Fin τ → Derivation k K K)
    (U : Matrix (Fin τ) (Fin τ) K) (hU : ∀ a x, D' a x = ∑ b, U a b * D b x) (y : ι → K) :
    map (ev D' y).toRingHom (aeval (fun p : ι × List (Fin τ) => if p.2 = [] then (X (some p.1) : MvPolynomial (Option ι) (aux_sym_3815 k ι τ))
      else X none ^ p.2.length * C (X p)) P) = C (U.det ^ n) * map (ev D y).toRingHom (aeval (fun p : ι × List (Fin τ) => if p.2 = [] then (X (some p.1) : MvPolynomial (Option ι) (aux_sym_3815 k ι τ))
      else X none ^ p.2.length * C (X p)) P) := by
  have : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  refine MvPolynomial.funext_set (fun z => Option.elim z (Set.range (algebraMap k K))
    fun i => Set.range fun c => y i + algebraMap k K c) ?_ ?_
  · intro z
    cases z with
    | none => exact Set.infinite_range_of_injective (algebraMap k K).injective
    | some i => exact Set.infinite_range_of_injective ((add_right_injective (y i)).comp (algebraMap k K).injective)
  · intro x hx
    obtain ⟨c, hc⟩ := hx none (Set.mem_univ _)
    have h1 : ∀ i, ∃ c : k, y i + algebraMap k K c = x (some i) := fun i => hx (some i) (Set.mem_univ _)
    choose c' hc' using h1
    have hx' : x = fun z => Option.elim z (algebraMap k K c) fun i => y i + algebraMap k K (c' i) := by
      funext z
      cases z with
      | none => exact hc.symm
      | some i => exact (hc' i).symm
    subst hx'
    rw [eval_mul, eval_C, mvpoly_alg_hom_eq_of_derivation_lem, mvpoly_alg_hom_eq_of_derivation_lem]
    refine hP _ _ U (fun a x => ?_) _
    rw [Derivation.smul_apply, hU, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Derivation.smul_apply, smul_eq_mul]
    ring

theorem AuxNs3035.split (h : AuxNs3035 K m n e κ P) : ∃ (s : Finset (MvPolynomial ι k × aux_sym_3815 k ι τ × ℕ)),
    (∀ q ∈ s, q.2.2 ≤ e ∧ q.2.2 ≤ τ * n + κ ∧ q.1.IsWeightedHomogeneous m (e - q.2.2) ∧ AuxNs3035 K m n q.2.2 κ q.2.1 ∧
      q.2.1.IsWeightedHomogeneous (fun p => p.2.length) (τ * n)) ∧
    ∀ (D : Fin τ → Derivation k K K) (y : ι → K), ev D y P = ∑ q ∈ s, aeval y q.1 * ev D y q.2.1 := by
  classical
  obtain ⟨hI, hH, hK⟩ := h
  have hR := finsupp_sum_ne_of_mvpoly_lem P
  set h_step_21994 := aeval (fun p : ι × List (Fin τ) => if p.2 = [] then (X (some p.1) : MvPolynomial (Option ι) (aux_sym_3815 k ι τ))
      else X none ^ p.2.length * C (X p)) P with h_step_36838
  have hnone : ∀ μ : (ι × List (Fin τ)) →₀ ℕ, (μ.sum fun p e => if p.2 = [] then Finsupp.single (some p.1) e else Finsupp.single none (e * p.2.length)) none =
      Finsupp.weight (fun p : ι × List (Fin τ) => if p.2 ≠ [] then p.2.length else 0) μ := by
    intro μ
    have h1 := finsupp_eq_of_option_lem (fun z : Option ι => Option.elim z 1 fun _ => 0) (μ.sum fun p e => if p.2 = [] then Finsupp.single (some p.1) e else Finsupp.single none (e * p.2.length))
    have h0 : Finsupp.weight (fun _ : ι => (0 : ℕ)) ((μ.sum fun p e => if p.2 = [] then Finsupp.single (some p.1) e else Finsupp.single none (e * p.2.length))).some = 0 := by simp [Finsupp.weight_apply]
    simp only [Option.elim] at h1
    rw [h0, add_zero, finsupp_list_eq_of_option_lem] at h1
    simp only [Option.elim, mul_one, add_zero, one_mul] at h1
    rw [← h1]
    exact congrArg (fun w => Finsupp.weight w μ) (funext fun p => by split_ifs <;> simp_all)
  have hsome : ∀ μ : (ι × List (Fin τ)) →₀ ℕ, Finsupp.weight m ((μ.sum fun p e => if p.2 = [] then Finsupp.single (some p.1) e else Finsupp.single none (e * p.2.length))).some =
      Finsupp.weight (fun p : ι × List (Fin τ) => if p.2 = [] then m p.1 else 0) μ := by
    intro μ
    have h1 := finsupp_eq_of_option_lem (fun z : Option ι => Option.elim z 0 m) (μ.sum fun p e => if p.2 = [] then Finsupp.single (some p.1) e else Finsupp.single none (e * p.2.length))
    rw [finsupp_list_eq_of_option_lem] at h1
    simp only [Option.elim, mul_zero, zero_add, zero_mul] at h1
    exact h1.symm
  have hsplit : ∀ (w : ι × List (Fin τ) → ℕ) (μ : (ι × List (Fin τ)) →₀ ℕ), Finsupp.weight w μ =
      Finsupp.weight (fun p => if p.2 = [] then w p else 0) μ +
      Finsupp.weight (fun p => if p.2 ≠ [] then w p else 0) μ := by
    intro w μ
    exact finsupp_eq_lem_150 _ _ _ (fun p => by split_ifs <;> simp_all) μ
  have hlen : ∀ ν, (h_step_21994.coeff ν).IsWeightedHomogeneous (fun p => p.2.length) (ν none) := by
    intro ν d hd
    obtain ⟨μ, -, rfl, rfl⟩ := hR ν d (mem_support_iff.2 hd)
    rw [finsupp_eq_lem_50, hnone]
  have hInv : ∀ ν, AuxNs262 K n (h_step_21994.coeff ν) := by
    intro ν D D' U hU y
    have := congrArg (fun G : MvPolynomial (Option ι) K => G.coeff ν) (mvpoly_det_eq_of_derivation_lem n P hI D D' U hU y)
    simpa only [coeff_map, coeff_C_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using this
  have aux_sym_6647 : ∀ ν, ν none ≠ τ * n → ∀ (D : Fin τ → Derivation k K K) (y : ι → K), ev D y (h_step_21994.coeff ν) = 0 := by
    intro ν hν D y
    have h1 := hInv ν D (fun a => algebraMap k K 2 • D a) (Matrix.diagonal fun _ => algebraMap k K 2)
      (fun a x => by
        rw [Derivation.smul_apply, smul_eq_mul, Finset.sum_eq_single a
          (fun b _ hb => by rw [Matrix.diagonal_apply_ne _ (Ne.symm hb), zero_mul])
          (fun h => absurd (Finset.mem_univ a) h), Matrix.diagonal_apply_eq]) y
    rw [alg_hom_eq_of_derivation_lem_25 _ _ _ _ _ (hlen ν), Matrix.det_diagonal, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← pow_mul, ← map_pow, ← map_pow] at h1
    by_contra aux_sym_8036
    have h2 := (algebraMap k K).injective (mul_right_cancel₀ aux_sym_8036 h1)
    have h3 : ((2 ^ ν none : ℕ) : k) = ((2 ^ (τ * n) : ℕ) : k) := by push_cast; exact h2
    exact hν (Nat.pow_right_injective le_rfl (Nat.cast_injective h3))
  have hμ : ∀ ν, ∀ μ ∈ P.support, (μ.sum fun p e => if p.2 = [] then Finsupp.single (some p.1) e else Finsupp.single none (e * p.2.length)) = ν →
      Finsupp.weight m ν.some + Finsupp.weight (fun p : ι × List (Fin τ) => if p.2 ≠ [] then m p.1 else 0) μ = e ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => if p.2 ≠ [] then m p.1 - 1 else 0) μ ≤ κ ∧
      Finsupp.weight (fun p : ι × List (Fin τ) => if p.2 ≠ [] then p.2.length else 0) μ = ν none := by
    intro ν μ h_step_1405 hk
    subst hk
    refine ⟨?_, ?_, (hnone μ).symm⟩
    · have e1 := hsplit (fun p => m p.1) μ
      beta_reduce at e1
      rw [hsome, ← e1]
      exact hH (mem_support_iff.1 h_step_1405)
    · have e1 := hsplit (fun p => m p.1 - 1) μ
      beta_reduce at e1
      calc _ ≤ Finsupp.weight (fun p : ι × List (Fin τ) => m p.1 - 1) μ := by rw [e1]; exact Nat.le_add_left _ _
        _ ≤ κ := (le_weightedTotalDegree _ h_step_1405).trans hK
  refine ⟨(h_step_21994.support.filter fun ν => ν none = τ * n).image
    (fun ν => (monomial ν.some (1 : k), h_step_21994.coeff ν, e - Finsupp.weight m ν.some)), ?_, ?_⟩
  · intro q hq
    obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨hνs, h_step_634⟩ := Finset.mem_filter.1 hν
    have aux_sym_8036 : h_step_21994.coeff ν ≠ 0 := mem_support_iff.1 hνs
    obtain ⟨d, hd⟩ : (h_step_21994.coeff ν).support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]
      exact aux_sym_8036
    obtain ⟨μ, h_step_1405, hk, -⟩ := hR ν d hd
    obtain ⟨he, hκ, hl⟩ := hμ ν μ h_step_1405 hk
    have hle : Finsupp.weight (fun p : ι × List (Fin τ) => if p.2 ≠ [] then m p.1 else 0) μ ≤
        Finsupp.weight (fun p : ι × List (Fin τ) => if p.2 ≠ [] then m p.1 - 1 else 0) μ +
        Finsupp.weight (fun p : ι × List (Fin τ) => if p.2 ≠ [] then p.2.length else 0) μ := by
      refine finsupp_le_lem_14 _ _ _ (fun p => ?_) μ
      split_ifs with hp
      · have := List.length_pos_of_ne_nil hp
        omega
      · simp
    dsimp only
    refine ⟨Nat.sub_le _ _, by omega, ?_, ⟨hInv ν, ?_, ?_⟩, h_step_634 ▸ hlen ν⟩
    · exact isWeightedHomogeneous_monomial _ _ _ (by omega)
    · intro d' hd'
      obtain ⟨μ', h_step_16786, hk', rfl⟩ := hR ν d' (mem_support_iff.2 hd')
      obtain ⟨aux_sym_7719, -, -⟩ := hμ ν μ' h_step_16786 hk'
      simp only [finsupp_eq_lem_50]
      omega
    · rw [weightedTotalDegree]
      refine Finset.sup_le fun d' hd' => ?_
      obtain ⟨μ', h_step_16786, hk', rfl⟩ := hR ν d' hd'
      obtain ⟨-, hκ', -⟩ := hμ ν μ' h_step_16786 hk'
      simp only [finsupp_eq_lem_50]
      exact hκ'
  · intro D y
    have h0 := mvpoly_alg_hom_eq_of_derivation_lem D y 1 0 P
    simp only [map_one, one_smul, Pi.zero_apply, map_zero, add_zero] at h0
    have hinj : Set.InjOn (fun ν : Option ι →₀ ℕ => (monomial ν.some (1 : k), h_step_21994.coeff ν, e - Finsupp.weight m ν.some))
        ↑(h_step_21994.support.filter fun ν => ν none = τ * n) := by
      intro aux_sym_5277 h1 h_step_53381 h2 heq
      have hs : aux_sym_5277.some = h_step_53381.some := monomial_left_injective one_ne_zero (congrArg Prod.fst heq)
      have hn : aux_sym_5277 none = h_step_53381 none :=
        (Finset.mem_filter.1 (Finset.mem_coe.1 h1)).2.trans (Finset.mem_filter.1 (Finset.mem_coe.1 h2)).2.symm
      rw [← Finsupp.optionElim_some aux_sym_5277, ← Finsupp.optionElim_some h_step_53381, hs, hn]
    have hp : ∀ ν ∈ h_step_21994.support, eval (fun z : Option ι => Option.elim z 1 fun i => y i)
        (map (ev D y).toRingHom (monomial ν (h_step_21994.coeff ν))) ≠ 0 → ν none = τ * n := by
      intro ν _ aux_sym_8036
      by_contra hc
      apply aux_sym_8036
      rw [map_monomial, eval_monomial]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aux_sym_6647 ν hc D y, zero_mul]
    rw [Finset.sum_image hinj, ← h0, ← h_step_36838]
    conv_lhs => rw [h_step_21994.as_sum, map_sum, map_sum]
    rw [← Finset.sum_filter_of_ne hp]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [map_monomial, eval_monomial, aeval_monomial,
      Finsupp.prod_option_index _ _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Option.elim, one_pow, one_mul, map_one]
    ring
theorem aux_iff_lem_634 (v : aux_sym_9762 k K) (g : K) (x : ℝ) : auxDef_8093 v g x ↔ v.aux_sym_10637 g ⌈x⌉ := by
  rw [auxDef_8093, v.aux_sym_6017, Int.ceil_le]
theorem of_derivation_lem_197 {v : aux_sym_9762 k K} {D : Fin τ → Derivation k K K} {r : ℝ} {y : ι → K} (hy : ∀ i, aux_sym_644 v D r 0 (y i))
    (h : P.IsWeightedHomogeneous (fun p => p.2.length) n) : auxDef_8093 v (ev D y P) (-r * n) := by
  rw [aux_iff_lem_634]
  have hf : ∀ p : ι × List (Fin τ), v.aux_sym_10637 (aux_sym_1508 D p.2 (y p.1)) ⌈-r * p.2.length⌉ := by
    intro p
    have := hy p.1 p.2
    rw [aux_iff_lem_634] at this
    simpa using this
  rw [ev, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine aux_sym_9762.aux_sym_10637.aux_sym_39 fun d hd => ?_
  have hw := h (MvPolynomial.mem_support_iff.1 hd)
  have h1 := (v.aux_sym_1816 (P.coeff d)).mul (aux_sym_9762.aux_sym_10637.aux_decl_100 (s := d.support)
    (u := fun i => aux_sym_1508 D i.2 (y i.1) ^ d i) (n := fun i => (d i : ℤ) * ⌈-r * i.2.length⌉)
    fun i _ => (hf i).pow (d i))
  refine h1.mono ?_
  rw [zero_add, Int.ceil_le, ← hw, Finsupp.weight_apply, Finsupp.sum]
  simp only [smul_eq_mul]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h2 := Int.le_ceil (-r * (i.2.length : ℝ))
  have h0 : (0 : ℝ) ≤ d i := Nat.cast_nonneg _
  rw [show -r * ((d i : ℝ) * (i.2.length : ℝ)) = (d i : ℝ) * (-r * i.2.length) by ring]
  exact mul_le_mul_of_nonneg_left h2 h0
end

def aux_sym_6957 (t i : ℕ) : Type := {α : Fin t →₀ ℕ // α.degree ≤ i}
instance (t i : ℕ) : Fintype (aux_sym_6957 t i) := Set.Finite.fintype (Finsupp.finite_of_degree_le i)
open Classical in
def aux_sym_10449 {t i : ℕ} (D : Fin t → Derivation k K K) (g : aux_sym_6957 t i → K) : K :=
  (Matrix.of fun α β : aux_sym_6957 t i => aux_sym_1508 D α.1.toMultiset.toList (g β)).det
theorem finsupp_eq_of_derivation_lem_2 {t : ℕ} (D : Fin t → Derivation k K K) (h : AuxNs3561 D) (α : Fin t →₀ ℕ) (a : Fin t) (y : K) :
    aux_sym_1508 D (α + Finsupp.single a 1).toMultiset.toList y = D a (aux_sym_1508 D α.toMultiset.toList y) := by
  have hp : ((α + Finsupp.single a 1).toMultiset.toList).Perm (a :: α.toMultiset.toList) := by
    rw [← Multiset.coe_eq_coe, Multiset.coe_toList, ← Multiset.cons_coe, Multiset.coe_toList,
      Finsupp.toMultiset_add, Finsupp.toMultiset_single, one_smul, add_comm, Multiset.singleton_add]
  rw [eq_of_derivation_list_lem_3 h hp]
  rfl

theorem finsupp_lt_lem_2 {t : ℕ} (α : Fin t →₀ ℕ) (a : Fin t) : α < α + Finsupp.single a 1 := by
  rw [Finsupp.lt_def]
  exact ⟨le_self_add, a, by simp⟩

theorem finsupp_lt_lem {t : ℕ} (γ α : Fin t →₀ ℕ) (a : Fin t) (h : γ < α) :
    γ + Finsupp.single a 1 < α + Finsupp.single a 1 := by
  rw [Finsupp.lt_def] at h ⊢
  obtain ⟨h1, j, hj⟩ := h
  refine ⟨add_le_add h1 le_rfl, j, ?_⟩
  simp only [Finsupp.add_apply]
  omega

theorem submodule_finsupp_lt_of_derivation_lem {t : ℕ} (D : Fin t → Derivation k K K) (h : AuxNs3561 D) (a : Fin t) (α : Fin t →₀ ℕ) (G : K → K)
    (hG : G ∈ Submodule.span K {f : K → K | ∃ γ < α, f = fun y => aux_sym_1508 D γ.toMultiset.toList y}) :
    (fun y => D a (G y)) ∈ Submodule.span K
      {f : K → K | ∃ γ < α + Finsupp.single a 1, f = fun y => aux_sym_1508 D γ.toMultiset.toList y} := by
  induction hG using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨γ, hγ, rfl⟩ := hf
    apply Submodule.subset_span
    refine ⟨γ + Finsupp.single a 1, finsupp_lt_lem γ α a hγ, ?_⟩
    funext y
    rw [finsupp_eq_of_derivation_lem_2 D h]
  | zero =>
    have e : (fun y => D a ((0 : K → K) y)) = 0 := by
      funext y
      simp
    rw [e]
    exact zero_mem _
  | add f g _ _ hf hg =>
    have e : (fun y => D a ((f + g) y)) = (fun y => D a (f y)) + (fun y => D a (g y)) := by
      funext y
      simp
    rw [e]
    exact add_mem hf hg
  | smul c f hf ih =>
    have e : (fun y => D a ((c • f) y)) = c • (fun y => D a (f y)) + D a c • f := by
      funext y
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Derivation.leibniz]
      ring
    rw [e]
    refine add_mem (Submodule.smul_mem _ _ ih) (Submodule.smul_mem _ _ ?_)
    refine Submodule.span_mono ?_ hf
    rintro _ ⟨γ, hγ, rfl⟩
    exact ⟨γ, hγ.trans (finsupp_lt_lem_2 α a), rfl⟩

theorem submodule_lt_of_derivation_lem {t : ℕ} (D : Fin t → Derivation k K K) (h : AuxNs3561 D) (x : K) (α : Fin t →₀ ℕ) :
    (fun y => aux_sym_1508 D α.toMultiset.toList (x * y) - x * aux_sym_1508 D α.toMultiset.toList y) ∈
      Submodule.span K {f : K → K | ∃ γ < α, f = fun y => aux_sym_1508 D γ.toMultiset.toList y} := by
  suffices H : ∀ m : Multiset (Fin t), (fun y => aux_sym_1508 D (Multiset.toFinsupp m).toMultiset.toList (x * y) -
      x * aux_sym_1508 D (Multiset.toFinsupp m).toMultiset.toList y) ∈ Submodule.span K
        {f : K → K | ∃ γ < Multiset.toFinsupp m, f = fun y => aux_sym_1508 D γ.toMultiset.toList y} by
    simpa using H α.toMultiset
  intro m
  induction m using Multiset.induction_on with
  | empty =>
    have e : (fun y => aux_sym_1508 D (Multiset.toFinsupp (0 : Multiset (Fin t))).toMultiset.toList (x * y) -
        x * aux_sym_1508 D (Multiset.toFinsupp (0 : Multiset (Fin t))).toMultiset.toList y) = 0 := by
      funext y
      simp [aux_sym_1508]
    rw [e]
    exact zero_mem _
  | cons a m ih =>
    rw [← Multiset.singleton_add, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton, add_comm]
    have e : (fun y => aux_sym_1508 D (Multiset.toFinsupp m + Finsupp.single a 1).toMultiset.toList (x * y) -
        x * aux_sym_1508 D (Multiset.toFinsupp m + Finsupp.single a 1).toMultiset.toList y) =
        (fun y => D a ((fun y => aux_sym_1508 D (Multiset.toFinsupp m).toMultiset.toList (x * y) -
          x * aux_sym_1508 D (Multiset.toFinsupp m).toMultiset.toList y) y)) +
        D a x • (fun y => aux_sym_1508 D (Multiset.toFinsupp m).toMultiset.toList y) := by
      funext y
      simp only [finsupp_eq_of_derivation_lem_2 D h, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_sub, Derivation.leibniz]
      ring
    rw [e]
    exact add_mem (submodule_finsupp_lt_of_derivation_lem D h a _ _ ih)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, finsupp_lt_lem_2 _ a, rfl⟩))

theorem sum_lt_of_derivation_lem {t i : ℕ} (D : Fin t → Derivation k K K) (h : AuxNs3561 D) (x : K) (α : aux_sym_6957 t i) :
    ∃ c : aux_sym_6957 t i → K, ∀ y, aux_sym_1508 D α.1.toMultiset.toList (x * y) = x * aux_sym_1508 D α.1.toMultiset.toList y +
      ∑ γ, c γ * (if γ.1 < α.1 then aux_sym_1508 D γ.1.toMultiset.toList y else 0) := by
  classical
  have hm := submodule_lt_of_derivation_lem D h x α.1
  have hs : Submodule.span K {f : K → K | ∃ γ < α.1, f = fun y => aux_sym_1508 D γ.toMultiset.toList y} ≤
      Submodule.span K (Set.range fun γ : aux_sym_6957 t i => fun y => if γ.1 < α.1 then aux_sym_1508 D γ.1.toMultiset.toList y else 0) := by
    apply Submodule.span_mono
    rintro _ ⟨γ, hγ, rfl⟩
    refine ⟨⟨γ, (Finsupp.degree_mono hγ.le).trans α.2⟩, ?_⟩
    funext y
    simp [hγ]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (hs hm)
  refine ⟨c, fun y => ?_⟩
  have := congrFun hc y
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
  rw [this]
  ring

theorem card_eq_of_derivation_lem {t i : ℕ} {D : Fin t → Derivation k K K} (h : AuxNs3561 D) (x : K) (g : aux_sym_6957 t i → K) :
    aux_sym_10449 D (fun β => x * g β) = x ^ Fintype.card (aux_sym_6957 t i) * aux_sym_10449 D g := by
  classical
  choose c hc using sum_lt_of_derivation_lem D h x
  let L : Matrix (aux_sym_6957 t i) (aux_sym_6957 t i) K := fun α γ => (if γ.1 < α.1 then c α γ else 0) + (if γ = α then x else 0)
  have hM : (Matrix.of fun α β : aux_sym_6957 t i => aux_sym_1508 D α.1.toMultiset.toList (x * g β)) =
      L * Matrix.of fun α β : aux_sym_6957 t i => aux_sym_1508 D α.1.toMultiset.toList (g β) := by
    ext α β
    rw [Matrix.mul_apply, Matrix.of_apply, hc α (g β)]
    simp only [Matrix.of_apply, L, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun γ _ => ?_
    split_ifs <;> simp
  have aux_sym_6395 : L.det = x ^ Fintype.card (aux_sym_6957 t i) := by
    have hinj : Function.Injective fun α : aux_sym_6957 t i => (toLex (⇑α.1 : Fin t → ℕ)) := by
      intro a b hab
      exact Subtype.ext (DFunLike.coe_injective (toLex.injective hab))
    let _ : LinearOrder (aux_sym_6957 t i) := LinearOrder.lift' _ hinj
    have hL : L.IsLowerTriangular := by
      intro α γ hαγ
      have hlt : α < γ := hαγ
      have n1 : ¬ γ = α := by
        rintro rfl
        exact lt_irrefl _ hlt
      have aux_sym_6544 : ¬ γ.1 < α.1 := by
        intro h_step_39214
        have h2 : (toLex (⇑γ.1 : Fin t → ℕ)) < toLex (⇑α.1 : Fin t → ℕ) := by
          apply Pi.toLex_strictMono
          rw [Finsupp.lt_def] at h_step_39214
          exact Pi.lt_def.2 ⟨fun j => h_step_39214.1 j, h_step_39214.2⟩
        have h3 : γ < α := h2
        exact lt_asymm hlt h3
      simp [L, n1, aux_sym_6544]
    have e2 : ∏ α, L α α = x ^ Fintype.card (aux_sym_6957 t i) := by
      simp [L]
    convert (Matrix.det_of_isLowerTriangular L hL).trans e2 using 2
  unfold aux_sym_10449
  rw [hM, Matrix.det_mul, aux_sym_6395]
theorem aux_iff_lem_1692 (v : aux_sym_9762 k K) (g : K) (x : ℝ) : auxDef_8093 v g x ↔ v.aux_sym_10637 g ⌈x⌉ := by
  rw [aux_sym_9762.aux_sym_6017, auxDef_8093, Int.ceil_le]

theorem det_card_of_matrix_lem_3 {n : Type} [Fintype n] [DecidableEq n] (v : aux_sym_9762 k K) (M : Matrix n n K) (m : ℤ)
    (h : ∀ a b, v.aux_sym_10637 (M a b) m) : v.aux_sym_10637 M.det (Fintype.card n * m) := by
  rw [Matrix.det_apply]
  apply aux_sym_9762.aux_sym_10637.aux_sym_39
  intro σ _
  have hp : v.aux_sym_10637 (∏ i, M (σ i) i) (∑ _i : n, m) := aux_sym_9762.aux_sym_10637.aux_decl_100 fun i _ => h _ _
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul]; exact hp
  · rw [hs, Units.neg_smul, one_smul]; exact hp.aux_sym_191

theorem aux_eq_lem_1967 {t : ℕ} (α : Fin t →₀ ℕ) : α.toMultiset.toList.length = α.degree := by
  simp [Finsupp.degree, Finsupp.card_toMultiset, Finsupp.sum]
  rfl

theorem card_of_derivation_lem {t i : ℕ} {D : Fin t → Derivation k K K} {v : aux_sym_9762 k K} {r c : ℝ} (hr : 0 ≤ r) {g : aux_sym_6957 t i → K}
    (hg : ∀ β, aux_sym_644 v D r c (g β)) : auxDef_8093 v (aux_sym_10449 D g) (-(c + r * i) * Fintype.card (aux_sym_6957 t i)) := by
  classical
  rw [aux_iff_lem_1692]
  have hd := det_card_of_matrix_lem_3 v (Matrix.of fun α β : aux_sym_6957 t i => aux_sym_1508 D α.1.toMultiset.toList (g β)) ⌈-c - r * i⌉
    (by
      intro a b
      have h1 := (aux_iff_lem_1692 v _ _).1 (hg b a.1.toMultiset.toList)
      refine h1.mono (Int.ceil_mono ?_)
      rw [aux_eq_lem_1967]
      have : (a.1.degree : ℝ) ≤ i := by exact_mod_cast a.2
      nlinarith)
  unfold aux_sym_10449
  convert hd.mono ?_
  rw [Int.ceil_le]
  push_cast
  have := Int.le_ceil (-c - r * (i : ℝ))
  have hc : (0 : ℝ) ≤ Fintype.card (aux_sym_6957 t i) := by positivity
  nlinarith
theorem sum_prod_of_matrix_lem_5 (t : ℕ) (A : Matrix (Fin t) (Fin t) K) (l : List (Fin t)) :
    ((l.map fun a => ∑ b, C (A a b) * X b).prod).IsHomogeneous l.length := by
  induction l with
  | nil => simpa using MvPolynomial.isHomogeneous_one (Fin t) K
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, add_comm]
    exact (MvPolynomial.IsHomogeneous.sum _ _ 1 fun b _ => MvPolynomial.isHomogeneous_C_mul_X _ _).mul ih

theorem aux_eq_lem_8064 (t : ℕ) (α : Fin t →₀ ℕ) : α.toMultiset.toList.length = α.degree := by
  rw [Multiset.length_toList, Finsupp.card_toMultiset, Finsupp.degree_apply, Finsupp.sum]
  rfl

theorem coeff_sum_eq_of_mvpoly_lem (t : ℕ) (y : (Fin t →₀ ℕ) → K) (p : MvPolynomial (Fin t) K) (s : Finset (Fin t →₀ ℕ))
    (hs : p.support ⊆ s) : ∑ γ ∈ p.support, p.coeff γ * y γ = ∑ γ ∈ s, p.coeff γ * y γ := by
  refine Finset.sum_subset hs fun γ _ hγ => ?_
  rw [MvPolynomial.notMem_support_iff.1 hγ, zero_mul]

theorem coeff_sum_mem_of_mvpoly_lem_4 (t : ℕ) (y : (Fin t →₀ ℕ) → K) (p q : MvPolynomial (Fin t) K) :
    ∑ γ ∈ (p + q).support, (p + q).coeff γ * y γ =
      ∑ γ ∈ p.support, p.coeff γ * y γ + ∑ γ ∈ q.support, q.coeff γ * y γ := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem t y (p + q) (p.support ∪ q.support) MvPolynomial.support_add,
    coeff_sum_eq_of_mvpoly_lem t y p (p.support ∪ q.support) Finset.subset_union_left,
    coeff_sum_eq_of_mvpoly_lem t y q (p.support ∪ q.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [MvPolynomial.coeff_add, add_mul]

theorem coeff_sum_mem_of_mvpoly_lem_5 (t : ℕ) (y : (Fin t →₀ ℕ) → K) (β : Type) (s : Finset β) (f : β → MvPolynomial (Fin t) K) :
    ∑ γ ∈ (∑ j ∈ s, f j).support, (∑ j ∈ s, f j).coeff γ * y γ =
      ∑ j ∈ s, ∑ γ ∈ (f j).support, (f j).coeff γ * y γ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, coeff_sum_mem_of_mvpoly_lem_4, ih]

theorem coeff_sum_eq_lem_24 (t : ℕ) (y : (Fin t →₀ ℕ) → K) (δ : Fin t →₀ ℕ) (c : K) :
    ∑ γ ∈ (monomial δ c).support, (monomial δ c).coeff γ * y γ = c * y δ := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem t y _ {δ} MvPolynomial.support_monomial_subset, Finset.sum_singleton,
    MvPolynomial.coeff_monomial, if_pos rfl]

theorem coeff_sum_eq_zero_of_mvpoly_lem_2 (t : ℕ) (c : Fin t → K) (R : MvPolynomial (Fin t) K) (n : ℕ)
    (hR : ∀ γ : Fin t →₀ ℕ, n ≤ γ.degree → R.coeff γ = 0) (γ : Fin t →₀ ℕ) (hγ : n + 1 ≤ γ.degree) :
    ((∑ b, C (c b) * X b) * R).coeff γ = 0 := by
  classical
  rw [Finset.sum_mul, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [mul_assoc, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_mul']
  split_ifs with hb
  · have h1 : Finsupp.single b 1 ≤ γ := by
      rw [Finsupp.single_le_iff]; exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hb)
    have := congrArg Finsupp.degree (tsub_add_cancel_of_le h1)
    rw [map_add, Finsupp.degree_single] at this
    rw [hR _ (by omega), mul_zero]
  · rw [mul_zero]

theorem finsupp_eq_of_derivation_lem_4 (t : ℕ) (D' : Fin t → Derivation k K K) (h' : AuxNs3561 D') (γ : Fin t →₀ ℕ) (b : Fin t) (x : K) :
    aux_sym_1508 D' (Finsupp.single b 1 + γ).toMultiset.toList x = D' b (aux_sym_1508 D' γ.toMultiset.toList x) := by
  have hp : ((Finsupp.single b 1 + γ).toMultiset.toList).Perm (b :: γ.toMultiset.toList) := by
    rw [← Multiset.coe_eq_coe]
    simp [Finsupp.toMultiset_add, Finsupp.toMultiset_single]
    rw [← Multiset.cons_coe, Multiset.coe_toList]
  rw [eq_of_derivation_list_lem_3 h' hp]
  rfl

theorem coeff_sum_eq_of_mvpoly_lem_44 (t i : ℕ) (y : (Fin t →₀ ℕ) → K) (p : MvPolynomial (Fin t) K)
    (hp : ∀ γ : Fin t →₀ ℕ, i + 1 ≤ γ.degree → p.coeff γ = 0) :
    ∑ γ ∈ p.support, p.coeff γ * y γ = ∑ γ : aux_sym_6957 t i, p.coeff γ.1 * y γ.1 := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem t y p ((Finset.univ : Finset (aux_sym_6957 t i)).map
    ⟨fun γ : aux_sym_6957 t i => γ.1, Subtype.val_injective⟩), Finset.sum_map]
  · rfl
  · intro γ hγ
    rw [Finset.mem_map]
    refine ⟨⟨γ, ?_⟩, Finset.mem_univ _, rfl⟩
    by_contra hc
    exact MvPolynomial.mem_support_iff.1 hγ (hp γ (by omega))

theorem mvpoly_coeff_eq_zero_of_derivation_lem_2 (t : ℕ) (D D' : Fin t → Derivation k K K) (h' : AuxNs3561 D') (E : Subfield K) (u : Fin t → K)
    (hE : ∀ a, ∀ x ∈ E, D' a x ∈ E ∧ D a x = ∑ b, D a (u b) * D' b x) (l : List (Fin t)) :
    ∃ P : MvPolynomial (Fin t) K, (∀ γ : Fin t →₀ ℕ, l.length + 1 ≤ γ.degree → P.coeff γ = 0) ∧
      (∀ γ : Fin t →₀ ℕ, l.length ≤ γ.degree → P.coeff γ = ((l.map fun a => ∑ b, C (D a (u b)) * X b).prod).coeff γ) ∧
      ∀ x ∈ E, aux_sym_1508 D l x = ∑ γ ∈ P.support, P.coeff γ * aux_sym_1508 D' γ.toMultiset.toList x := by
  classical
  induction l with
  | nil =>
    refine ⟨1, fun γ hγ => ?_, fun γ _ => by simp, fun x _ => ?_⟩
    · rw [MvPolynomial.coeff_one, if_neg]
      rintro rfl
      simp at hγ
    · rw [MvPolynomial.support_one, Finset.sum_singleton, MvPolynomial.coeff_one, if_pos rfl, one_mul]
      simp [aux_sym_1508]
  | cons a l ih =>
    obtain ⟨P, h1, h2, h3⟩ := ih
    have hQ : ∀ δ, (∑ γ ∈ P.support, monomial γ (D a (P.coeff γ))).coeff δ = D a (P.coeff δ) := by
      intro δ
      simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_ite_eq']
      split_ifs with h
      · rfl
      · rw [MvPolynomial.notMem_support_iff.1 h, map_zero]
    refine ⟨(∑ γ ∈ P.support, monomial γ (D a (P.coeff γ))) + (∑ b, C (D a (u b)) * X b) * P,
      fun γ hγ => ?_, fun γ hγ => ?_, fun x hx => ?_⟩
    · rw [List.length_cons] at hγ
      rw [MvPolynomial.coeff_add, hQ, h1 γ (by omega), map_zero, zero_add]
      exact coeff_sum_eq_zero_of_mvpoly_lem_2 t _ P (l.length + 1) h1 γ hγ
    · rw [List.length_cons] at hγ
      rw [List.map_cons, List.prod_cons, MvPolynomial.coeff_add, hQ, h1 γ hγ, map_zero, zero_add]
      have := coeff_sum_eq_zero_of_mvpoly_lem_2 t (fun b => D a (u b)) (P - (l.map fun a => ∑ b, C (D a (u b)) * X b).prod) l.length
        (fun δ hδ => by rw [MvPolynomial.coeff_sub, h2 δ hδ, sub_self]) γ hγ
      rw [mul_sub, MvPolynomial.coeff_sub, sub_eq_zero] at this
      exact this
    · have hy : ∀ l' : List (Fin t), aux_sym_1508 D' l' x ∈ E := by
        intro l'
        induction l' with
        | nil => exact hx
        | cons b l' ihl => exact (hE b _ ihl).1
      have hP' : (∑ γ ∈ P.support, monomial γ (D a (P.coeff γ))) + (∑ b, C (D a (u b)) * X b) * P =
          ∑ γ ∈ P.support, (monomial γ (D a (P.coeff γ)) +
            ∑ b, monomial (Finsupp.single b 1 + γ) (D a (u b) * P.coeff γ)) := by
        rw [Finset.sum_add_distrib]
        congr 1
        conv_lhs => rw [MvPolynomial.as_sum P, Finset.mul_sum]
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
      rw [hP', coeff_sum_mem_of_mvpoly_lem_5]
      show D a (aux_sym_1508 D l x) = _
      rw [h3 x hx, map_sum]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [coeff_sum_mem_of_mvpoly_lem_4, coeff_sum_eq_lem_24, coeff_sum_mem_of_mvpoly_lem_5]
      simp only [coeff_sum_eq_lem_24, finsupp_eq_of_derivation_lem_4 t D' h']
      rw [Derivation.leibniz, (hE a _ (hy _)).2, smul_eq_mul, smul_eq_mul, Finset.mul_sum, add_comm]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun b _ => ?_
        ring

open Classical in
theorem matrix_det_eq_of_mvpoly_lem_2 (t i : ℕ) (A : Matrix (Fin t) (Fin t) K) (P : List (Fin t) → MvPolynomial (Fin t) K)
    (h1 : ∀ (l : List (Fin t)) (γ : Fin t →₀ ℕ), l.length + 1 ≤ γ.degree → (P l).coeff γ = 0)
    (h2 : ∀ (l : List (Fin t)) (γ : Fin t →₀ ℕ), l.length ≤ γ.degree → (P l).coeff γ = ((l.map fun a => ∑ b, C (A a b) * X b).prod).coeff γ) :
    (Matrix.of fun α γ : aux_sym_6957 t i => (P α.1.toMultiset.toList).coeff γ.1).det = (Matrix.of fun α γ : aux_sym_6957 t i => ((α.1.toMultiset.toList.map fun a => ∑ b, C (A a b) * X b).prod).coeff γ.1).det := by
  have hl : ∀ α : aux_sym_6957 t i, α.1.toMultiset.toList.length = α.1.degree := fun α => aux_eq_lem_8064 t α.1
  have hN : (Matrix.of fun α γ : aux_sym_6957 t i => (P α.1.toMultiset.toList).coeff γ.1).BlockTriangular
      (fun α => OrderDual.toDual α.1.degree) := by
    intro α γ hlt
    change OrderDual.toDual γ.1.degree < OrderDual.toDual α.1.degree at hlt
    have hlt' : α.1.degree < γ.1.degree := OrderDual.toDual_lt_toDual.1 hlt
    simp only [Matrix.of_apply]
    apply h1
    rw [hl]
    omega
  have hS : (Matrix.of fun α γ : aux_sym_6957 t i => ((α.1.toMultiset.toList.map fun a => ∑ b, C (A a b) * X b).prod).coeff γ.1).BlockTriangular (fun α => OrderDual.toDual α.1.degree) := by
    intro α γ hlt
    change OrderDual.toDual γ.1.degree < OrderDual.toDual α.1.degree at hlt
    have hlt' : α.1.degree < γ.1.degree := OrderDual.toDual_lt_toDual.1 hlt
    simp only [Matrix.of_apply]
    apply (sum_prod_of_matrix_lem_5 t A _).coeff_eq_zero
    rw [hl]
    omega
  rw [hN.det, hS.det]
  refine Finset.prod_congr rfl fun a _ => ?_
  congr 1
  ext x y
  have hx := x.2
  have hy := y.2
  change OrderDual.toDual x.1.1.degree = a at hx
  change OrderDual.toDual y.1.1.degree = a at hy
  have hxy : x.1.1.degree = y.1.1.degree := OrderDual.toDual.injective (hx.trans hy.symm)
  simp only [Matrix.toSquareBlock_def, Matrix.of_apply]
  apply h2
  rw [hl]
  omega

theorem mvpoly_prod_eq_lem_3 (t : ℕ) (γ : Fin t →₀ ℕ) :
    ((γ.toMultiset.toList.map fun a => (X a : MvPolynomial (Fin t) K)).prod) = monomial γ 1 := by
  have h1 : (γ.toMultiset.toList.map fun a => (X a : MvPolynomial (Fin t) K)).prod =
      ((Finsupp.toMultiset γ).map fun a => (X a : MvPolynomial (Fin t) K)).prod := by
    conv_rhs => rw [← Multiset.coe_toList (Finsupp.toMultiset γ)]
    rw [Multiset.map_coe, Multiset.prod_coe]
  rw [h1]
  clear h1
  induction γ using Finsupp.induction with
  | zero => simp
  | single_add a n f ha hn ih =>
    rw [map_add, Multiset.map_add, Multiset.prod_add, ih, Finsupp.toMultiset_single, Multiset.map_nsmul,
      Multiset.map_singleton, Multiset.prod_nsmul, Multiset.prod_singleton, X_pow_eq_monomial, monomial_mul_monomial, one_mul]

theorem aeval_sum_of_matrix_lem (t : ℕ) (A B : Matrix (Fin t) (Fin t) K) (l : List (Fin t)) :
    aeval (fun a => ∑ b, C (A a b) * X b) ((l.map fun a => ∑ b, C (B a b) * X b).prod) =
      ((l.map fun a => ∑ b, C ((B * A) a b) * X b).prod) := by
  rw [map_list_prod, List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  simp only [Function.comp_apply, map_sum, map_mul, aeval_C, aeval_X, Matrix.mul_apply, algebraMap_eq,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_assoc, ← C_mul]

theorem coeff_sum_eq_of_mvpoly_lem_53 (t i : ℕ) (p : MvPolynomial (Fin t) K)
    (hp : ∀ δ : Fin t →₀ ℕ, i < δ.degree → p.coeff δ = 0) :
    p = ∑ γ : aux_sym_6957 t i, monomial γ.1 (p.coeff γ.1) := by
  classical
  ext δ
  rw [coeff_sum]
  simp only [coeff_monomial]
  by_cases hδ : δ.degree ≤ i
  · symm
    let h_step_18614 : aux_sym_6957 t i := Subtype.mk δ hδ
    refine (Finset.sum_eq_single h_step_18614 ?_ ?_).trans ?_
    · intro γ _ aux_sym_8036
      have h : ¬ γ.1 = δ := fun h => aux_sym_8036 (Subtype.ext h)
      simp [h]
    · intro h
      exact absurd (Finset.mem_univ _) h
    · show (if δ = δ then p.coeff δ else 0) = p.coeff δ
      simp
  · rw [hp δ (not_le.mp hδ)]
    symm
    apply Finset.sum_eq_zero
    intro γ _
    have h : ¬ γ.1 = δ := by
      rintro rfl
      exact hδ γ.2
    simp [h]

open Classical in
theorem matrix_coeff_eq_lem (t i : ℕ) (A B : Matrix (Fin t) (Fin t) K) :
    (Matrix.of fun α γ : aux_sym_6957 t i => ((α.1.toMultiset.toList.map fun a => ∑ b, C ((B * A) a b) * X b).prod).coeff γ.1) = (Matrix.of fun α γ : aux_sym_6957 t i => ((α.1.toMultiset.toList.map fun a => ∑ b, C ((B) a b) * X b).prod).coeff γ.1) * (Matrix.of fun α γ : aux_sym_6957 t i => ((α.1.toMultiset.toList.map fun a => ∑ b, C ((A) a b) * X b).prod).coeff γ.1) := by
  ext α δ
  simp only [Matrix.of_apply]
  rw [← aeval_sum_of_matrix_lem t A B, Matrix.mul_apply]
  simp only [Matrix.of_apply]
  have hp : ∀ δ : Fin t →₀ ℕ, i < δ.degree →
      ((α.1.toMultiset.toList.map fun a => ∑ b, C (B a b) * X b).prod).coeff δ = 0 := by
    intro δ hδ
    apply (sum_prod_of_matrix_lem_5 t B _).coeff_eq_zero
    rw [aux_eq_lem_8064]
    have := α.2
    omega
  conv_lhs => rw [coeff_sum_eq_of_mvpoly_lem_53 t i _ hp]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [show ∀ c : K, (monomial γ.1 c : MvPolynomial (Fin t) K) = C c * monomial γ.1 1 from
    fun c => by rw [C_mul_monomial, mul_one]]
  rw [map_mul, aeval_C, algebraMap_eq, coeff_C_mul, ← mvpoly_prod_eq_lem_3, map_list_prod, List.map_map]
  congr 3
  simp [Function.comp_def]

open Classical in
theorem matrix_coeff_eq_lem_4 (t i : ℕ) : (Matrix.of fun α γ : aux_sym_6957 t i => ((α.1.toMultiset.toList.map fun a => ∑ b, C (((1 : Matrix (Fin t) (Fin t) K)) a b) * X b).prod).coeff γ.1) = 1 := by
  have hL : (fun a => ∑ b, C ((1 : Matrix (Fin t) (Fin t) K) a b) * X b) = fun a => (X a : MvPolynomial (Fin t) K) := by
    funext a
    simp [Matrix.one_apply]
  ext α γ
  simp only [Matrix.of_apply]
  rw [hL, mvpoly_prod_eq_lem_3, coeff_monomial, Matrix.one_apply]
  by_cases h : α = γ
  · have h' : α.1 = γ.1 := congrArg Subtype.val h
    simp [h, h']
  · have h' : ¬ α.1 = γ.1 := fun e => h (Subtype.ext e)
    simp [h, h']

open Classical in
theorem matrix_det_ne_zero_lem_26 (t i : ℕ) (A : Matrix (Fin t) (Fin t) K) (hA : A.det ≠ 0) : (Matrix.of fun α γ : aux_sym_6957 t i => ((α.1.toMultiset.toList.map fun a => ∑ b, C (A a b) * X b).prod).coeff γ.1).det ≠ 0 := by
  have hmul := matrix_coeff_eq_lem t i A A⁻¹
  rw [Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA), matrix_coeff_eq_lem_4] at hmul
  intro h0
  have := congrArg Matrix.det hmul
  rw [Matrix.det_one, Matrix.det_mul, h0, mul_zero] at this
  exact one_ne_zero this

theorem coeff_of_mvpoly_lem_25 (t : ℕ) (v : aux_sym_9762 k K) (b₀ : Fin t) (p q : MvPolynomial (Fin t) K)
    (hp : ∀ γ : Fin t →₀ ℕ, v.aux_sym_10637 (p.coeff γ) (γ b₀)) (hq : ∀ γ : Fin t →₀ ℕ, v.aux_sym_10637 (q.coeff γ) (γ b₀)) :
    ∀ γ : Fin t →₀ ℕ, v.aux_sym_10637 ((p * q).coeff γ) (γ b₀) := by
  classical
  intro γ
  rw [MvPolynomial.coeff_mul]
  refine aux_sym_9762.aux_sym_10637.aux_sym_39 fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have e : ((γ b₀ : ℕ) : ℤ) = (x.1 b₀ : ℤ) + (x.2 b₀ : ℤ) := by rw [← hx]; simp
  rw [e]
  exact (hp x.1).mul (hq x.2)

theorem coeff_sum_of_matrix_lem_2 (t : ℕ) (v : aux_sym_9762 k K) (A : Matrix (Fin t) (Fin t) K) (b₀ : Fin t)
    (h0 : ∀ a b, v.aux_sym_10637 (A a b) 0) (h1 : ∀ a, v.aux_sym_10637 (A a b₀) 1) (a : Fin t) :
    ∀ γ : Fin t →₀ ℕ, v.aux_sym_10637 ((∑ b, C (A a b) * X b).coeff γ) (γ b₀) := by
  classical
  intro γ
  rw [MvPolynomial.coeff_sum]
  refine aux_sym_9762.aux_sym_10637.aux_sym_39 fun b _ => ?_
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
  split_ifs with hb
  · subst hb
    rw [mul_one]
    by_cases h_step_51704 : b = b₀
    · subst h_step_51704
      simpa using h1 a
    · simpa [Finsupp.single_apply, h_step_51704] using h0 a b
  · simp

theorem coeff_sum_of_matrix_lem (t : ℕ) (v : aux_sym_9762 k K) (A : Matrix (Fin t) (Fin t) K) (b₀ : Fin t)
    (h0 : ∀ a b, v.aux_sym_10637 (A a b) 0) (h1 : ∀ a, v.aux_sym_10637 (A a b₀) 1) (l : List (Fin t)) :
    ∀ γ : Fin t →₀ ℕ, v.aux_sym_10637 (((l.map fun a => ∑ b, C (A a b) * X b).prod).coeff γ) (γ b₀) := by
  classical
  induction l with
  | nil =>
    intro γ
    simp only [List.map_nil, List.prod_nil, MvPolynomial.coeff_one]
    split_ifs with hγ
    · subst hγ
      simpa using v.aux_sym_6020
    · simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact coeff_of_mvpoly_lem_25 t v b₀ _ _ (coeff_sum_of_matrix_lem_2 t v A b₀ h0 h1 a) ih

open Classical in
theorem matrix_det_lem_34 (t i : ℕ) (v : aux_sym_9762 k K) (A : Matrix (Fin t) (Fin t) K) (b₀ : Fin t)
    (h0 : ∀ a b, v.aux_sym_10637 (A a b) 0) (h1 : ∀ a, v.aux_sym_10637 (A a b₀) 1) : v.aux_sym_10637 (Matrix.of fun α γ : aux_sym_6957 t i => ((α.1.toMultiset.toList.map fun a => ∑ b, C (A a b) * X b).prod).coeff γ.1).det (∑ γ : aux_sym_6957 t i, (γ.1 b₀ : ℤ)) := by
  rw [Matrix.det_apply']
  refine aux_sym_9762.aux_sym_10637.aux_sym_39 fun σ _ => ?_
  have hε : v.aux_sym_10637 (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : K) 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · rw [h]; simpa using v.aux_sym_6020
    · rw [h]; simpa using v.aux_sym_6020.aux_sym_191
  have hp : v.aux_sym_10637 (∏ γ : aux_sym_6957 t i, (Matrix.of fun α γ : aux_sym_6957 t i => ((α.1.toMultiset.toList.map fun a => ∑ b, C (A a b) * X b).prod).coeff γ.1) (σ γ) γ) (∑ γ : aux_sym_6957 t i, (γ.1 b₀ : ℤ)) :=
    aux_sym_9762.aux_sym_10637.aux_decl_100 (n := fun γ : aux_sym_6957 t i => (γ.1 b₀ : ℤ)) fun γ _ => by
      simp only [Matrix.of_apply]
      exact coeff_sum_of_matrix_lem t v A b₀ h0 h1 _ γ.1
  simpa using hε.mul hp

theorem aux_eq_lem_9215 (t : ℕ) (γ : Fin t →₀ ℕ) (b : Fin t) (n : ℕ) :
    (γ.update b n).degree + γ b = γ.degree + n := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Finsupp.coe_update,
    Finset.sum_update_of_mem (Finset.mem_univ b), ← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
  rw [Finset.sdiff_singleton_eq_erase]
  ring

theorem aux_le_lem_4173 (t : ℕ) (γ : Fin t →₀ ℕ) (b : Fin t) : γ b ≤ γ.degree := by
  rw [Finsupp.degree_eq_sum]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)

theorem sum_eq_lem_943 (t i : ℕ) (b : Fin t) :
    ∑ γ : aux_sym_6957 t i, γ.1 b = ∑ γ : aux_sym_6957 t i, (i - γ.1.degree) := by
  have aux_sym_8921 : ∀ γ : aux_sym_6957 t i, ((γ.1.update b (i - γ.1.degree)).degree ≤ i) := by
    intro γ
    have h1 := aux_eq_lem_9215 t γ.1 b (i - γ.1.degree)
    have h2 : γ.1.degree ≤ i := γ.2
    omega
  let f : aux_sym_6957 t i → aux_sym_6957 t i := fun γ => ⟨γ.1.update b (i - γ.1.degree), aux_sym_8921 γ⟩
  have hf : Function.Involutive f := by
    intro γ
    apply Subtype.ext
    ext c
    by_cases hc : c = b
    · subst hc
      simp only [f, Finsupp.update_apply, ite_true]
      have h1 := aux_eq_lem_9215 t γ.1 c (i - γ.1.degree)
      have h2 : γ.1.degree ≤ i := γ.2
      have h3 := aux_le_lem_4173 t γ.1 c
      omega
    · simp [f, Finsupp.update_apply, hc]
  rw [← Equiv.sum_comp hf.toPerm]
  refine Finset.sum_congr rfl fun γ _ => ?_
  show (f γ).1 b = i - γ.1.degree
  simp [f, Finsupp.update_apply]

theorem card_sum_eq_lem_2 (t i : ℕ) (b₀ : Fin t) : (t + 1) * ∑ γ : aux_sym_6957 t i, γ.1 b₀ = i * Fintype.card (aux_sym_6957 t i) := by
  have aux_sym_3246 : ∑ b : Fin t, ∑ γ : aux_sym_6957 t i, γ.1 b = ∑ γ : aux_sym_6957 t i, γ.1.degree := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun γ _ => (Finsupp.degree_eq_sum γ.1).symm
  simp only [sum_eq_lem_943 t i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at aux_sym_3246 ⊢
  rw [add_mul, aux_sym_3246, one_mul, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun γ _ => Nat.add_sub_of_le (γ.2 : γ.1.degree ≤ i)]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

theorem card_ne_zero_of_derivation_subfield_lem {t i : ℕ} {D D' : Fin t → Derivation k K K} (h : AuxNs3561 D) (h' : AuxNs3561 D') (E : Subfield K) (u : Fin t → K)
    (hE : ∀ a, ∀ x ∈ E, D' a x ∈ E ∧ D a x = ∑ b, D a (u b) * D' b x) : ∃ M : K,
    (∀ g : aux_sym_6957 t i → K, (∀ β, g β ∈ E) → aux_sym_10449 D g = M * aux_sym_10449 D' g) ∧ (aux_sym_211 D u ≠ 0 → M ≠ 0) ∧
    ∀ (v : aux_sym_9762 k K) (b₀), (∀ a b, v.aux_sym_10637 (D a (u b)) 0) → (∀ a, v.aux_sym_10637 (D a (u b₀)) 1) →
      auxDef_8093 v M (i * Fintype.card (aux_sym_6957 t i) / (t + 1)) := by
  classical
  choose P hP1 hP2 h_step_9506 using mvpoly_coeff_eq_zero_of_derivation_lem_2 t D D' h' E u hE
  have aux_sym_6395 := matrix_det_eq_of_mvpoly_lem_2 t i (Matrix.of fun a b => D a (u b)) P hP1 (fun l γ hγ => by rw [hP2 l γ hγ]; rfl)
  refine ⟨(Matrix.of fun α γ : aux_sym_6957 t i => (P α.1.toMultiset.toList).coeff γ.1).det, fun g hg => ?_, fun hj => ?_,
    fun v b₀ h0 h1 => ?_⟩
  · unfold aux_sym_10449
    rw [← Matrix.det_mul]
    congr 1
    ext α β
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply]
    rw [h_step_9506 _ _ (hg β), coeff_sum_eq_of_mvpoly_lem_44 t i (fun γ => aux_sym_1508 D' γ.toMultiset.toList (g β))]
    intro γ hγ
    have := α.2
    exact hP1 _ γ (by rw [aux_eq_lem_8064]; omega)
  · rw [aux_sym_6395]
    exact matrix_det_ne_zero_lem_26 t i (Matrix.of fun a b => D a (u b)) hj
  · rw [aux_sym_6395]
    have aux_sym_1561 := matrix_det_lem_34 t i v (Matrix.of fun a b => D a (u b)) b₀ h0 h1
    have hs := card_sum_eq_lem_2 t i b₀
    unfold auxDef_8093
    rcases v.aux_sym_6017.1 aux_sym_1561 with h | h
    · exact Or.inl h
    · right
      have hs' : ((∑ γ : aux_sym_6957 t i, γ.1 b₀ : ℕ) : ℝ) = (i : ℝ) * Fintype.card (aux_sym_6957 t i) / (t + 1) := by
        have hc : ((t : ℝ) + 1) * ((∑ γ : aux_sym_6957 t i, γ.1 b₀ : ℕ) : ℝ) = (i : ℝ) * (Fintype.card (aux_sym_6957 t i) : ℝ) := by
          exact_mod_cast hs
        rw [eq_div_iff (by positivity)]
        linarith
      have h' := (Int.cast_le (R := ℝ)).2 h
      push_cast at h' hs'
      linarith

end
end aux_sym_10583
