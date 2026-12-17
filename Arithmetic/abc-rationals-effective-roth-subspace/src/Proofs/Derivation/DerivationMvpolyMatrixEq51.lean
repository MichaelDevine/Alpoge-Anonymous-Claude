import Proofs.MvPolynomial.MvpolyMatrixLinIndep5

noncomputable section
open scoped Classical

namespace aux_sym_4781.aux_sym_2335.AuxStruct14.AuxNs4598
open aux_sym_5167 aux_sym_5167.V aux_sym_5167.V.AuxNs5038 MvPolynomial aux_sym_5167.V.aux_sym_7037

variable {ι : Type} [Fintype ι]

theorem mvpoly_aeval_lem_20 {κ : Type} (φ : ι → MvPolynomial κ ℤ) (p : MvPolynomial ι ℤ) (j : κ) :
    pderiv j (aeval φ p) = ∑ l, aeval φ (pderiv l p) * pderiv j (φ l) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p m h =>
    simp only [map_mul, aeval_X, Derivation.leibniz, h, smul_eq_mul, pderiv_X, Pi.single_apply]
    simp [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, apply_ite (bind₁ φ), ite_mul,
      Finset.sum_ite_eq]

omit [Fintype ι] in
theorem aeval_eq_of_mvpoly_lem_232 {κ : Type} (φ : ι → MvPolynomial κ ℤ) (x : κ → ℚ) (p : MvPolynomial ι ℤ) :
    aeval x (aeval φ p) = aeval (fun l => aeval x (φ l)) p := by
  rw [← AlgHom.comp_apply, comp_aeval]

theorem mvpoly_aeval_eq_lem_77 {κ : Type} (x : κ → ℚ) (j m : κ) :
    aeval x (pderiv m (X j : MvPolynomial κ ℤ)) = if m = j then 1 else 0 := by
  by_cases h : m = j
  · subst h; simp
  · simp [pderiv_X_of_ne (Ne.symm h), h]

theorem mvpoly_aeval_eq_lem_131 {κ : Type} (x : κ → ℚ) (j m : κ) (c : ℤ) :
    aeval x (pderiv m (X j + C c : MvPolynomial κ ℤ)) = if m = j then 1 else 0 := by
  rw [map_add, pderiv_C, add_zero, mvpoly_aeval_eq_lem_77]

theorem mvpoly_aeval_eq_lem_130 {κ : Type} [Fintype κ] (x u : κ → ℚ) (j : κ) :
    ∑ m, u m * aeval x (pderiv m (X j : MvPolynomial κ ℤ)) = u j := by
  simp only [mvpoly_aeval_eq_lem_77, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]

theorem mvpoly_aeval_eq_lem_94 {κ : Type} [Fintype κ] (x u : κ → ℚ) (j : κ) (c : ℤ) :
    ∑ m, u m * aeval x (pderiv m (X j + C c : MvPolynomial κ ℤ)) = u j := by
  simp only [mvpoly_aeval_eq_lem_131, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]

theorem mvpoly_aeval_lem_17 {κ : Type} [Fintype κ] (φ : ι → MvPolynomial κ ℤ) (x : κ → ℚ) (y : ι → ℚ)
    (coord : ι → κ) (hy : ∀ l, aeval x (φ l) = y l)
    (hφ : ∀ l m, aeval x (pderiv m (φ l)) = if m = coord l then 1 else 0) (u : κ → ℚ)
    (p : MvPolynomial ι ℤ) :
    ∑ m, u m * aeval x (pderiv m (aeval φ p)) = aux_sym_6637 y (u ∘ coord) p := by
  have aux_sym_1515 : ∀ q, aeval x (aeval φ q) = aeval y q := fun q => by
    rw [aeval_eq_of_mvpoly_lem_232]; simp only [hy]
  simp only [mvpoly_aeval_lem_20, map_sum, map_mul, aux_sym_1515, hφ, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, aux_sym_6637, Function.comp_apply]

theorem mvpoly_le_lem_265 {κ : Type} (j : κ) (c : ℤ) :
    (X j + C c : MvPolynomial κ ℤ).totalDegree ≤ 1 ∧ mvpolyCoeffSumDef_18 (X j + C c : MvPolynomial κ ℤ) ≤
        1 + c.natAbs := by
  constructor
  · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_X]
    · rw [totalDegree_C]; omega
  · refine (le_of_mvpoly_lem_32 _ _).trans ?_
    have h1 : (X j : MvPolynomial κ ℤ) = monomial (Finsupp.single j 1) 1 := rfl
    rw [h1, C_apply, aux_lem_10125, aux_lem_10125]
    simp

theorem aux_lem_12292 {κ : Type} {N : ℕ} (hN : 2 ≤ N) (j : κ) : aux_sym_8528.aux_sym_270 N 1 (X j : MvPolynomial κ
    ℤ) := by
  have h1 : (X j : MvPolynomial κ ℤ) = monomial (Finsupp.single j 1) 1 := rfl
  refine ⟨by rw [totalDegree_X], ?_⟩
  show mvpolyCoeffSumDef_18 (X j : MvPolynomial κ ℤ) ≤ _
  rw [h1, aux_lem_10125]
  simp; omega

theorem aux_lem_2953 {κ : Type} {N c : ℕ} (hN : 2 ≤ N) {P : MvPolynomial κ ℤ}
    (h : aux_sym_388 c P) :
    aux_sym_8528.aux_sym_270 N c P :=
  ⟨h.1, h.2.trans (Nat.pow_le_pow_left hN c)⟩

section System
variable {Φ : Type} [Fintype Φ] {s : ℕ} (e : Fin s ↪ ι) (y : ι → ℚ) (ξ : Φ → MvPolynomial ι ℤ)

abbrev aux_sym_10349 := {l : ι // l ∉ Set.range e}

abbrev aux_sym_4546 := {i : Φ // aeval y (ξ i) ≠ 0}

abbrev AuxNs105 := aux_sym_10349 e ⊕ Unit ⊕ aux_sym_4546 y ξ

def shift (l : ι) : ℤ := if y l = 0 then 1 else 0

omit [Fintype ι] in
theorem aux_ne_zero_lem_1006 (l : ι) : y l + shift y l ≠ 0 := by
  unfold shift; split_ifs with h <;> simp [h]

omit [Fintype ι] in
theorem aux_le_lem_4990 (l : ι) : (shift y l).natAbs ≤ 1 := by
  unfold shift; split_ifs <;> simp

theorem aux_lem_335 : Fintype.card ι = s + Fintype.card (aux_sym_10349 e) := by
  have := Fintype.card_congr ((Equiv.sumCongr (Equiv.ofInjective e e.injective)
    (Equiv.refl (aux_sym_10349 e))).trans (Equiv.sumCompl fun l => l ∈ Set.range e))
  rw [Fintype.card_sum, Fintype.card_fin] at this
  exact this.symm

variable {r : ℕ} (E : Fin r ≃ AuxNs105 e y ξ)

def aux_sym_271 (l : ι) : Fin s ⊕ Fin r :=
  if h : l ∈ Set.range e then .inl ((Equiv.ofInjective e e.injective).symm ⟨l, h⟩) else .inr
      (E.symm (.inl ⟨l, h⟩))

omit [Fintype ι] [Fintype Φ] in
theorem aux_eq_lem_216 (a : Fin s) : aux_sym_271 e y ξ E (e a) = .inl a := by
  have h : e a ∈ Set.range e := ⟨a, rfl⟩
  rw [aux_sym_271, dif_pos h]
  exact congrArg Sum.inl (Equiv.ofInjective_symm_apply e.injective a)

omit [Fintype ι] [Fintype Φ] in
theorem aux_eq_lem_10478 (l : aux_sym_10349 e) : aux_sym_271 e y ξ E l = .inr (E.symm (.inl l)) := by
  rw [aux_sym_271, dif_neg l.2]

def aux_sym_42 : AuxNs105 e y ξ → ℚ
  | .inl l => y l + shift y l
  | .inr (.inl _) => 2
  | .inr (.inr i) => aeval y (ξ i)

def aux_sym_296 : Fin s ⊕ Fin r → ℚ := Sum.elim (fun a => y (e a)) fun k => aux_sym_42 e y ξ (E k)

def subst (l : ι) : MvPolynomial (Fin s ⊕ Fin r) ℤ := X (aux_sym_271 e y ξ E l) + C (-shift y l)

omit [Fintype ι] [Fintype Φ] in
theorem aux_sym_2151 (hy : ∀ a, y (e a) ≠ 0) (l : ι) : aeval (aux_sym_296 e y ξ E) (subst e y ξ E l) =
    y l := by
  by_cases h : l ∈ Set.range e
  · obtain ⟨a, rfl⟩ := h
    simp [subst, aux_eq_lem_216, aux_sym_296, shift, hy a]
  · have := aux_eq_lem_10478 e y ξ E ⟨l, h⟩
    simp only at this
    simp [subst, this, aux_sym_296, aux_sym_42]

omit [Fintype ι] [Fintype Φ] in
theorem aeval_eq_of_mvpoly_lem_230 (hy : ∀ a, y (e a) ≠ 0) (P : MvPolynomial ι ℤ) :
    aeval (aux_sym_296 e y ξ E) (aeval (subst e y ξ E) P) = aeval y P := by
  rw [aeval_eq_of_mvpoly_lem_232]; simp only [aux_sym_2151 e y ξ E hy]

omit [Fintype Φ] in
theorem mvpoly_aeval_lem_76 (hy : ∀ a, y (e a) ≠ 0) (u : Fin s ⊕ Fin r → ℚ) (P : MvPolynomial ι ℤ) :
    ∑ m, u m * aeval (aux_sym_296 e y ξ E) (pderiv m (aeval (subst e y ξ E) P)) =
        aux_sym_6637 y (u ∘ aux_sym_271 e y ξ E) P :=
  mvpoly_aeval_lem_17 _ _ _ _ (aux_sym_2151 e y ξ E hy) (fun _ _ => mvpoly_aeval_eq_lem_131 _ _ _ _) u P

variable (ρ : ι → MvPolynomial ι ℤ)

def aux_sym_4716 : AuxNs105 e y ξ → MvPolynomial (Fin s ⊕ Fin r) ℤ
  | .inl l => aeval (subst e y ξ E) (ρ l)
  | .inr (.inl u) => X (.inr (E.symm (.inr (.inl u)))) + C (-2)
  | .inr (.inr i) => X (.inr (E.symm (.inr (.inr i)))) - aeval (subst e y ξ E) (ξ i)

omit [Fintype Φ] in
theorem mvpoly_aeval_lem_79 (hy : ∀ a, y (e a) ≠ 0) (u : Fin s ⊕ Fin r → ℚ) (l : aux_sym_10349 e) :
    ∑ m, u m * aeval (aux_sym_296 e y ξ E) (pderiv m (aux_sym_4716 e y ξ E ρ (.inl l))) =
      aux_sym_6637 y (u ∘ aux_sym_271 e y ξ E) (ρ l) :=
  mvpoly_aeval_lem_76 e y ξ E hy u (ρ l)

omit [Fintype ι] [Fintype Φ] in
theorem mvpoly_aeval_lem_19 (u : Fin s ⊕ Fin r → ℚ) (t : Unit) :
    ∑ m, u m * aeval (aux_sym_296 e y ξ E) (pderiv m (aux_sym_4716 e y ξ E ρ (.inr (.inl t)))) =
      u (.inr (E.symm (.inr (.inl t)))) :=
  mvpoly_aeval_eq_lem_94 _ _ _ _

omit [Fintype Φ] in
theorem mvpoly_aeval_lem_4 (hy : ∀ a, y (e a) ≠ 0) (u : Fin s ⊕ Fin r → ℚ) (i : aux_sym_4546 y ξ) :
    ∑ m, u m * aeval (aux_sym_296 e y ξ E) (pderiv m (aux_sym_4716 e y ξ E ρ (.inr (.inr i)))) =
      u (.inr (E.symm (.inr (.inr i)))) - aux_sym_6637 y (u ∘ aux_sym_271 e y ξ E) (ξ i) := by
  simp only [aux_sym_4716, map_sub, mul_sub, Finset.sum_sub_distrib, mvpoly_aeval_eq_lem_130,
      mvpoly_aeval_lem_76 e y ξ E hy]

def mvpolyLinearMapFinsetDef (ρ : ι → MvPolynomial ι ℤ) : (ι → ℚ) →ₗ[ℚ] (Fin s → ℚ) × (aux_sym_10349 e → ℚ) where
  toFun v := (fun a => v (e a), fun l => aux_sym_6637 y v (ρ l))
  map_add' v w := by
    ext <;> simp [aux_sym_6637, add_mul, Finset.sum_add_distrib]
  map_smul' c v := by
    ext <;> simp [aux_sym_6637, Finset.mul_sum, mul_assoc]

theorem injective_of_mvpoly_finset_lem_2 {ρ : ι → MvPolynomial ι ℤ} (hT : mvpolyFinsetAevalDef_14 (Finset.univ.map e) ρ y) :
    Function.Injective (mvpolyLinearMapFinsetDef e y ρ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v aux_sym_6589
  refine hT.2 v (fun l hl => ?_) fun i hi => ?_
  · obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hl
    have := congrFun (congrArg Prod.fst aux_sym_6589) a
    simpa [mvpolyLinearMapFinsetDef] using this
  · have hi' : i ∉ Set.range e := fun ⟨a, ha⟩ => hi (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, ha⟩)
    have := congrFun (congrArg Prod.snd aux_sym_6589) ⟨i, hi'⟩
    simp only [mvpolyLinearMapFinsetDef, LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_zero, Pi.zero_apply] at this
    exact this

theorem surjective_of_mvpoly_finset_lem {ρ : ι → MvPolynomial ι ℤ} (hT : mvpolyFinsetAevalDef_14 (Finset.univ.map e) ρ y) :
    Function.Surjective (mvpolyLinearMapFinsetDef e y ρ) := by
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp
      (injective_of_mvpoly_finset_lem_2 e y hT)
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin, aux_lem_335 e]

theorem aux_lem_8704 {ρ : ι → MvPolynomial ι ℤ} (hT : mvpolyFinsetAevalDef_14 (Finset.univ.map e) ρ y) :
    ∃ v : Fin s → ι → ℚ, (∀ a b, v a (e b) = if a = b then 1 else 0) ∧ ∀ a (l : aux_sym_10349 e),
        aux_sym_6637 y (v a) (ρ l) = 0 := by
  choose v aux_sym_6589 using fun a : Fin s => surjective_of_mvpoly_finset_lem e y hT
      ((fun b => if a = b then 1 else 0), 0)
  refine ⟨v, fun a b => ?_, fun a l => ?_⟩
  · have := congrFun (congrArg Prod.fst (aux_sym_6589 a)) b
    simpa [mvpolyLinearMapFinsetDef] using this
  · have := congrFun (congrArg Prod.snd (aux_sym_6589 a)) l
    simp only [mvpolyLinearMapFinsetDef, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
    exact this

omit [Fintype ι] in
theorem lin_indep_lem_67 {v : Fin s → ι → ℚ}
    (aux_sym_6589 : ∀ a b, v a (e b) = if a = b then 1 else 0) :
    LinearIndependent ℚ v := by
  refine LinearIndependent.of_comp (LinearMap.funLeft ℚ ℚ e) ?_
  convert (Pi.basisFun ℚ (Fin s)).linearIndependent using 1
  funext a b
  rw [Function.comp_apply, LinearMap.funLeft_apply, Pi.basisFun_apply]
  simp only [aux_sym_6589]
  by_cases h : a = b
  · subst h; simp
  · simp [h]

omit [Fintype Φ] in
theorem aux_sym_2085 (hy : ∀ a, y (e a) ≠ 0) (hT : mvpolyFinsetAevalDef_14 (Finset.univ.map e) ρ y) :
    aeval (aux_sym_296 e y ξ E) (aux_sym_9190.AuxNs896.aux_sym_343
        fun k => aux_sym_4716 e y ξ E ρ (E k)) ≠ 0 := by
  rw [aux_sym_9190.AuxNs896.aux_sym_343, AlgHom.map_det]
  intro hd
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  set u : Fin s ⊕ Fin r → ℚ := Sum.elim 0 w
  have aux_sym_10077 : ∀ q, ∑ m, u m * aeval (aux_sym_296 e y ξ E) (pderiv m (aux_sym_4716 e y ξ E ρ q)) = 0 := by
    intro q
    have := congrFun hw (E.symm q)
    rw [Fintype.sum_sum_type]
    simpa [Matrix.mulVec, dotProduct, u, mul_comm] using this
  have aux_sym_6589 : u ∘ aux_sym_271 e y ξ E = 0 := by
    refine hT.2 _ (fun l hl => ?_) fun i hi => ?_
    · obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hl
      simp [aux_eq_lem_216, u]
    · have hi' : i ∉ Set.range e := fun ⟨a, ha⟩ =>
          hi (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, ha⟩)
      have := aux_sym_10077 (.inl ⟨i, hi'⟩)
      rw [mvpoly_aeval_lem_79 e y ξ E ρ hy] at this
      exact this
  apply hw0
  funext k
  obtain ⟨q, rfl⟩ := E.symm.surjective k
  rcases q with l | t | i
  · have := congrFun aux_sym_6589 l
    simpa [aux_eq_lem_10478, u] using this
  · have := aux_sym_10077 (.inr (.inl t))
    rw [mvpoly_aeval_lem_19] at this
    simpa [u] using this
  · have := aux_sym_10077 (.inr (.inr i))
    rw [mvpoly_aeval_lem_4 e y ξ E ρ hy, aux_sym_6589] at this
    simpa [aux_sym_6637, u] using this

def auxDef_9978 (v : Fin s → ι → ℚ) (a : Fin s) : AuxNs105 e y ξ → ℚ
  | .inl l => v a l
  | .inr (.inl _) => 0
  | .inr (.inr i) => aux_sym_6637 y (v a) (ξ i)

def aux_decl_207 (v : Fin s → ι → ℚ) : Matrix (Fin s) (Fin s ⊕ Fin r) ℚ :=
  Matrix.of fun a => Sum.elim (fun b => if a = b then 1 else 0) fun k =>
      auxDef_9978 e y ξ v a (E k)

omit [Fintype Φ] in
theorem aux_eq_lem_5083 {v : Fin s → ι → ℚ} (aux_sym_6589 : ∀ a b, v a (e b) = if a = b then 1 else 0)
    (a : Fin s) :
    aux_decl_207 e y ξ E v a ∘ aux_sym_271 e y ξ E = v a := by
  funext l
  by_cases h : l ∈ Set.range e
  · obtain ⟨b, rfl⟩ := h
    simp [aux_decl_207, aux_eq_lem_216, aux_sym_6589]
  · have h' : aux_sym_271 e y ξ E l = .inr (E.symm (.inl ⟨l, h⟩)) := aux_eq_lem_10478 e y ξ E ⟨l, h⟩
    simp [aux_decl_207, h', auxDef_9978]

omit [Fintype Φ] in
theorem aux_lem_210 (hy : ∀ a, y (e a) ≠ 0) {v : Fin s → ι → ℚ}
    (aux_sym_6589 : ∀ a b, v a (e b) = if a = b then 1 else 0)
    (h_step_25268 : ∀ a (l : aux_sym_10349 e), aux_sym_6637 y (v a) (ρ l) = 0) :
    aux_sym_9190.AuxNs4048.AuxNs410
        (fun k => aux_sym_4716 e y ξ E ρ (E k)) (aux_sym_296 e y ξ E) (aux_decl_207 e y ξ E v) := by
  refine ⟨fun a b => by simp [aux_decl_207], fun a k => ?_⟩
  have key : ∀ q, ∑ m, aux_decl_207 e y ξ E v a m * aeval (aux_sym_296 e y ξ E)
      (pderiv m (aux_sym_4716 e y ξ E ρ q)) = 0 := by
    rintro (l | t | i)
    · rw [mvpoly_aeval_lem_79 e y ξ E ρ hy, aux_eq_lem_5083 e y ξ E aux_sym_6589]
      exact h_step_25268 a l
    · rw [mvpoly_aeval_lem_19]
      simp [aux_decl_207, auxDef_9978]
    · rw [mvpoly_aeval_lem_4 e y ξ E ρ hy, aux_eq_lem_5083 e y ξ E aux_sym_6589]
      simp [aux_decl_207, auxDef_9978]
  simpa [mul_comm] using key (E k)

omit [Fintype ι] [Fintype Φ] in
theorem aux_lem_13462 {N : ℕ} (hN : 2 ≤ N) (l : ι) : aux_sym_8528.aux_sym_270 N 1 (subst e y ξ E l) := by
  obtain ⟨h1, h2⟩ := mvpoly_le_lem_265 (aux_sym_271 e y ξ E l) (-shift y l)
  refine ⟨h1, h2.trans ?_⟩
  have := aux_le_lem_4990 y l
  rw [Int.natAbs_neg, pow_one]
  omega

omit [Fintype ι] [Fintype Φ] in
theorem aux_lem_4528 {N b c : ℕ} (hN : 2 ≤ N) (hρ : ∀ i, aux_sym_8528.aux_sym_270 N b (ρ i))
    (hξ : ∀ i, aux_sym_388 c (ξ i))
    (q : AuxNs105 e y ξ) : aux_sym_8528.aux_sym_270 N (2 * (b + c) + 2) (aux_sym_4716 e y ξ E ρ q) := by
  rcases q with l | t | i
  · have h := (aux_sym_8528.aux_lem_28497 ι N b 1 (ρ l) (ρ l) hN).2.2.2.2.2 _ (subst e y ξ E) (hρ l)
        (aux_lem_13462 e y ξ E hN)
    exact (aux_sym_8528.aux_lem_28497 _ N _ (2 * (b + c) + 2) _ 0 hN).1 h (by omega)
  · simp only [aux_sym_4716]
    obtain ⟨h1, h2⟩ := mvpoly_le_lem_265 (Sum.inr (E.symm (.inr (.inl t))) : Fin s ⊕ Fin r) (-2)
    refine ⟨h1.trans (by omega), h2.trans ?_⟩
    calc 1 + (-2 : ℤ).natAbs ≤ 2 ^ 2 := by norm_num
      _ ≤ N ^ 2 := Nat.pow_le_pow_left hN 2
      _ ≤ N ^ (2 * (b + c) + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  · have hs := (aux_sym_8528.aux_lem_28497 ι N c 1 (ξ i) (ξ i) hN).2.2.2.2.2 _ (subst e y ξ E)
        (aux_lem_2953 hN (hξ i))
      (aux_lem_13462 e y ξ E hN)
    have hn := (aux_sym_8528.aux_lem_28497 _ N 0 (c + c * 1) (aeval (subst e y ξ E) (ξ i)) 0 hN).2.1 hs
    have hsum := (aux_sym_8528.aux_lem_28497 _ N 1 (c + c * 1) (X (.inr (E.symm (.inr (.inr i)))))
      (-aeval (subst e y ξ E) (ξ i)) hN).2.2.1 (aux_lem_12292 hN _) hn
    simp only [aux_sym_4716]
    rw [sub_eq_add_neg]
    exact (aux_sym_8528.aux_lem_28497 _ N _ (2 * (b + c) + 2) _ 0 hN).1 hsum (by omega)

omit [Fintype Φ] in
theorem aeval_eq_zero_of_finset_lem (hy : ∀ a, y (e a) ≠ 0) (hT : mvpolyFinsetAevalDef_14 (Finset.univ.map e) ρ y)
    (q : AuxNs105 e y ξ) :
    aeval (aux_sym_296 e y ξ E) (aux_sym_4716 e y ξ E ρ q) = 0 := by
  rcases q with l | t | i
  · simp only [aux_sym_4716]
    rw [aeval_eq_of_mvpoly_lem_230 e y ξ E hy]
    refine hT.1 l fun hl => l.2 ?_
    obtain ⟨a, -, ha⟩ := Finset.mem_map.mp hl
    exact ⟨a, ha⟩
  · norm_num [aux_sym_4716, aux_sym_296, aux_sym_42]
  · simp only [aux_sym_4716]
    rw [map_sub, aeval_eq_of_mvpoly_lem_230 e y ξ E hy]
    simp [aux_sym_296, aux_sym_42]

omit [Fintype ι] [Fintype Φ] in
theorem aux_ne_zero_lem_1156 (hy : ∀ a, y (e a) ≠ 0) (k : Fin s ⊕ Fin r) : aux_sym_296 e y ξ E k ≠ 0 := by
  rcases k with a | k
  · exact hy a
  · obtain ⟨q, rfl⟩ := E.symm.surjective k
    rcases q with l | t | i
    · simpa [aux_sym_296, aux_sym_42] using aux_ne_zero_lem_1006 y l
    · norm_num [aux_sym_296, aux_sym_42]
    · simpa [aux_sym_296, aux_sym_42] using i.2

omit [Fintype ι] [Fintype Φ] in
theorem aux_lem_13398 {c : ℕ} (hξ : ∀ i, aux_sym_388 c (ξ i)) (k : Fin s ⊕ Fin r) :
    ∃ P : MvPolynomial ι ℤ, aux_sym_388 (c + 2) P ∧ aux_sym_296 e y ξ E k = aeval y P := by
  rcases k with a | k
  · exact ⟨X (e a), (aux_sym_8528.aux_lem_28497 ι 2 1 (c + 2) (X (e a)) 0 le_rfl).1 (aux_lem_12292 le_rfl _)
        (by omega),
      by simp [aux_sym_296]⟩
  · obtain ⟨q, rfl⟩ := E.symm.surjective k
    rcases q with l | t | i
    · refine ⟨X (l : ι) + C (shift y l), ?_, ?_⟩
      swap
      · simp only [map_add, aeval_X, aeval_C]
        simp [aux_sym_296, aux_sym_42]
      obtain ⟨h1, h2⟩ := mvpoly_le_lem_265 (l : ι) (shift y l)
      have := aux_le_lem_4990 y l
      refine ⟨h1.trans (by omega), h2.trans ?_⟩
      calc 1 + (shift y l).natAbs ≤ 2 ^ 1 := by omega
        _ ≤ 2 ^ (c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    · refine ⟨C 2, ⟨by rw [totalDegree_C]; omega, ?_⟩, by simp [aux_sym_296, aux_sym_42]⟩
      show mvpolyCoeffSumDef_18 (C 2 : MvPolynomial ι ℤ) ≤ 2 ^ (c + 2)
      rw [C_apply, aux_lem_10125]
      calc (2 : ℤ).natAbs = 2 ^ 1 := rfl
        _ ≤ 2 ^ (c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    · exact ⟨ξ i, (aux_sym_8528.aux_lem_28497 ι 2 c (c + 2) (ξ i) 0 le_rfl).1 (hξ i)
          (by omega), by simp [aux_sym_296, aux_sym_42]⟩

end System

end aux_sym_4781.aux_sym_2335.AuxStruct14.AuxNs4598

namespace aux_sym_4781.aux_sym_2335.AuxStruct14
open aux_sym_5167 aux_sym_5167.V aux_sym_5167.V.AuxNs5038 aux_sym_2335.AuxStruct14.AuxNs4598

theorem aux_lem_15287 : AuxNs4598 := by
  intro N b c s ι Φ _ _ e ρ y ξ hN hρ hT hξ hy
  obtain ⟨v, h_step_45439, h_step_25268⟩ := aux_lem_8704 e y hT
  let E := (Fintype.equivFin (AuxNs105 e y ξ)).symm
  refine ⟨v, Fintype.card (AuxNs105 e y ξ), fun k => aux_sym_4716 e y ξ E ρ (E k), aux_sym_296 e y ξ E,
    aux_decl_207 e y ξ E v, fun i => .inr (E.symm (.inr (.inr i))), lin_indep_lem_67 e h_step_45439,
    Fintype.card_pos_iff.mpr ⟨.inr (.inl ())⟩, ?_,
    fun k => ⟨aux_lem_4528 e y ξ E ρ hN hρ hξ (E k), aeval_eq_zero_of_finset_lem e y ξ E ρ hy hT (E k)⟩,
    aux_sym_2085 e y ξ E ρ hy hT, aux_ne_zero_lem_1156 e y ξ E hy, aux_lem_210 e y ξ E ρ hy h_step_45439 h_step_25268,
    fun a => rfl, fun i => ⟨by simp [aux_sym_296, aux_sym_42], fun a => by simp [aux_decl_207, auxDef_9978]⟩,
    aux_lem_13398 e y ξ E hξ⟩
  have h1 := aux_lem_335 e
  have h2 : Fintype.card (aux_sym_4546 y ξ) ≤ Fintype.card Φ := Fintype.card_subtype_le _
  simp only [AuxNs105, Fintype.card_sum, Fintype.card_unit]
  omega

end aux_sym_4781.aux_sym_2335.AuxStruct14

end
