import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation93
import Proofs.MvPolynomial.MvpolyMatrixDet114
import Proofs.Matrix.MatrixAlgHomComplexEq2
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288.aux_sym_2880
open Matrix Complex aux_sym_9078 Filter Topology
open Real (posLog)
open MvPolynomial (aeval)
variable {g r M : ℕ}

def aux_sym_5049 (o : aux_sym_6554 r) : Fin r → ℂ := fun j => (aux_sym_317 o j : ℂ)
def aux_sym_2814 (T : aux_sym_3628 (g + r)) (o : aux_sym_6554 r) : Fin g → ℂ := aux_sym_5578 T *ᵥ aux_sym_5049 o
def aux_sym_154 (S : aux_sym_3628 r) (o : aux_sym_6554 r) : ℂ := aux_sym_5049 o ⬝ᵥ S *ᵥ aux_sym_5049 o / 2
def aux_decl_238 (T : aux_sym_3628 (g + r)) (o : aux_sym_6554 r) : ℂ := aux_sym_154 (T.submatrix (Fin.natAdd g) (Fin.natAdd g)) o

theorem aux_sym_1413 {T : aux_sym_3628 (g + r)} (h : T.IsSymm) (p : Fin g → ℂ) (q : Fin r → ℂ) :
    Fin.append p q ⬝ᵥ T *ᵥ Fin.append p q = p ⬝ᵥ aux_sym_358 T *ᵥ p + 2 * (p ⬝ᵥ aux_sym_5578 T *ᵥ q) +
      q ⬝ᵥ T.submatrix (Fin.natAdd g) (Fin.natAdd g) *ᵥ q := by
  have e : ∑ i, q i * ∑ j, T (Fin.natAdd g i) (Fin.castAdd r j) * p j =
      ∑ j, p j * ∑ i, T (Fin.castAdd r j) (Fin.natAdd g i) * q i := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [h.apply (Fin.castAdd r j)]; ring
  simp only [dotProduct, mulVec, Fin.sum_univ_add, Fin.append_left, Fin.append_right, mul_add, Finset.sum_add_distrib,
    aux_sym_358, aux_sym_5578, submatrix_apply, e]
  ring
theorem eq_of_complex_lem_270 (p b : Fin g → ℂ) (q : Fin r → ℂ) : Fin.append p q ⬝ᵥ Fin.append b 0 = p ⬝ᵥ b := by
  simp [dotProduct, Fin.sum_univ_add]
theorem term {T : aux_sym_3628 (g + r)} (h : T.IsSymm) {u a b : Fin (g + r) → ℂ} {p a' b' : Fin g → ℂ} {q : Fin r → ℂ}
    (hu : u = Fin.append p q) (ha : a = Fin.append a' q) (hb : b = Fin.append b' 0) :
    ex (u ⬝ᵥ T *ᵥ u / 2 + u ⬝ᵥ b - a ⬝ᵥ b / 2) = ex (p ⬝ᵥ aux_sym_358 T *ᵥ p / 2 + p ⬝ᵥ (b' + aux_sym_5578 T *ᵥ q) - a' ⬝ᵥ b' / 2) *
      ex (q ⬝ᵥ T.submatrix (Fin.natAdd g) (Fin.natAdd g) *ᵥ q / 2) := by
  rw [hu, ha, hb, aux_sym_1413 h, eq_of_complex_lem_270, eq_of_complex_lem_270, ← AuxNs6879.aux_lem_32162, dotProduct_add]
  congr 1
  ring
theorem aux_sym_2649 {T : aux_sym_3628 (g + r)} (h : T.IsSymm) (o : aux_sym_6554 r) (c : aux_sym_6119 g M) :
    aux_sym_2832.co M T (o, c) = aux_sym_3795 M (aux_sym_358 T) c (aux_sym_2814 T o) * ex (aux_decl_238 T o) := by
  have e : ∀ j, -((o.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then -1 else 0 : ℚ) : ℂ) = aux_sym_5049 o j := fun j => by
    rcases o with _ | p
    · simp [aux_sym_5049, aux_sym_317]
    · simp only [aux_sym_5049, aux_sym_317, Option.elim]
      split_ifs <;> simp
  rw [aux_sym_3795, complexSumDef_17, ← tsum_mul_right]
  refine tsum_congr fun n => term h (funext fun j => ?_) (funext fun j => ?_) (funext fun j => ?_) <;>
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
    simp only [Fin.addCases_left, Fin.addCases_right, Fin.append_left, Fin.append_right, Sum.elim_inl, Sum.elim_inr, e,
      zero_add, Rat.cast_zero, Pi.zero_apply]
theorem complex_deriv_lem_195 {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) (c : aux_sym_6119 g M) (z v : Fin g → ℂ) :
    Differentiable ℂ fun s : ℂ => aux_sym_3795 M τ c (z + s • v) := by
  rw [aux_sym_10572.aux_eq_lem_539]
  exact aux_sym_10572.complex_deriv_lem_167 h _ z v
theorem aux_eq_lem_8891 {T : aux_sym_3628 (g + r)} (h : T.IsSymm) (c : aux_sym_6119 g M) : aux_sym_2832.co M T (none, c) = aux_sym_9136 M (aux_sym_358 T) c := by
  have : aux_sym_5049 (none : aux_sym_6554 r) = 0 := funext fun _ => Rat.cast_zero
  rw [aux_sym_2649 h, aux_decl_238, aux_sym_154, aux_sym_2814, this, mulVec_zero, mulVec_zero, dotProduct_zero, zero_div, AuxNs6879.aux_eq_lem_5043, mul_one]
  simp only [aux_sym_3795, complexSumDef_17, add_zero]
  rfl

def aux_sym_8474 (T Δ : aux_sym_3628 (g + r)) (S : aux_sym_3628 r) (s : ℂ) : aux_sym_3628 (g + r) := T + s • Δ + s ^ 2 • aux_sym_161 g S
theorem eq_of_complex_lem_693 (T Δ : aux_sym_3628 (g + r)) (s : ℂ) : aux_sym_8474 T Δ 0 s = T + s • Δ := by simp [aux_sym_8474, aux_sym_161]
theorem aux_eq_lem_8494 (T : aux_sym_3628 (g + r)) (S : aux_sym_3628 r) : aux_sym_8474 T 0 S 1 = T + aux_sym_161 g S := by simp [aux_sym_8474]
theorem aux_eq_lem_8306 (T Δ : aux_sym_3628 (g + r)) (S : aux_sym_3628 r) : aux_sym_8474 T Δ S 0 = T := by simp [aux_sym_8474]
theorem aux_lem_11520 {T Δ : aux_sym_3628 (g + r)} {S : aux_sym_3628 r} (hT : T ∈ aux_sym_10858 g r) (hΔ : Δ.IsSymm) (h0 : aux_sym_358 Δ = 0) (hS : S.IsSymm) (s : ℂ) :
    aux_sym_8474 T Δ S s ∈ aux_sym_10858 g r ∧ ∀ o (c : aux_sym_6119 g M), aux_sym_2832.co M (aux_sym_8474 T Δ S s) (o, c) =
      aux_sym_3795 M (aux_sym_358 T) c (aux_sym_2814 T o + s • aux_sym_2814 Δ o) * ex (aux_decl_238 T o + s * aux_decl_238 Δ o + s ^ 2 * aux_sym_154 S o) := by
  have a0 : (aux_sym_8474 T Δ S s).IsSymm := (hT.1.add (hΔ.smul s)).add
    (((IsSymm.fromBlocks isSymm_zero transpose_zero hS).submatrix _).smul _)
  have a1 : aux_sym_358 (aux_sym_8474 T Δ S s) = aux_sym_358 T := by
    ext i j
    have : Δ (Fin.castAdd r i) (Fin.castAdd r j) = 0 := congrFun (congrFun h0 i) j
    simp [aux_sym_358, aux_sym_8474, aux_sym_161, this]
  have a2 : aux_sym_5578 (aux_sym_8474 T Δ S s) = aux_sym_5578 T + s • aux_sym_5578 Δ := by
    ext i j
    simp [aux_sym_5578, aux_sym_8474, aux_sym_161]
  have a3 : (aux_sym_8474 T Δ S s).submatrix (Fin.natAdd g) (Fin.natAdd g) = T.submatrix (Fin.natAdd g) (Fin.natAdd g) +
      s • Δ.submatrix (Fin.natAdd g) (Fin.natAdd g) + s ^ 2 • S := by
    ext i j
    simp [aux_sym_8474, aux_sym_161]
  refine ⟨⟨a0, (show aux_sym_358 _ ∈ aux_sym_5808 g from a1.symm ▸ hT.2)⟩, fun o c => ?_⟩
  rw [aux_sym_2649 a0, a1, aux_sym_2814, a2, aux_decl_238, a3]
  simp only [aux_sym_2814, aux_decl_238, aux_sym_154, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, add_div, mul_div_assoc]

theorem eq_of_complex_lem_194 (a : aux_sym_6554 r → ℂ) (h : a none = 0) : ∃ S : aux_sym_3628 r, S.IsSymm ∧ ∀ o, aux_sym_154 S o = a o := by
  let b : Fin r → Fin r → ℂ := fun i j => a (some ⟨(min i j, max i j), min_le_max⟩)
  have bs : ∀ i j, b j i = b i j := fun i j => congrArg (fun p => a (some p)) (Subtype.ext (Prod.ext (min_comm _ _) (max_comm _ _)))
  refine ⟨Matrix.of fun i j => if i = j then 2 * b i i else b i j - b i i - b j j, Matrix.ext fun i j => ?_, ?_⟩
  · by_cases e : i = j
    · rw [e]; rfl
    · simp only [transpose_apply, of_apply, if_neg e, if_neg (Ne.symm e), bs i j]
      ring
  rintro (_ | ⟨⟨i, j⟩, hij⟩)
  · rw [h, aux_sym_154, show aux_sym_5049 (none : aux_sym_6554 r) = 0 from funext fun _ => Rat.cast_zero, zero_dotProduct, zero_div]
  have e0 : a (some ⟨(i, j), hij⟩) = b i j :=
    congrArg (fun p => a (some p)) (Subtype.ext (Prod.ext (min_eq_left hij).symm (max_eq_right hij).symm))
  rw [e0, aux_sym_154]
  clear_value b
  by_cases e : i = j
  · subst e
    have : aux_sym_5049 (some ⟨(i, i), hij⟩) = Pi.single i 1 := funext fun l => by
      by_cases h : l = i <;> simp [aux_sym_5049, aux_sym_317, h]
    rw [this]
    simp
  · have : aux_sym_5049 (some ⟨(i, j), hij⟩) = Pi.single i 1 + Pi.single j 1 := funext fun l => by
      by_cases h : l = i <;> by_cases h' : l = j <;> simp_all [aux_sym_5049, aux_sym_317]
    rw [this]
    simp only [mulVec_add, add_dotProduct, single_dotProduct, mulVec_single_one, Pi.add_apply, col_apply, of_apply, one_mul,
      if_true, if_neg e, if_neg (Ne.symm e), bs i j]
    ring

section line
variable {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) {c₁ : aux_sym_6119 g M} (z v : Fin g → ℂ)
def aux_sym_6270 (M : ℕ) (τ : aux_sym_3628 g) (c : aux_sym_6119 g M) (z v : Fin g → ℂ) : ℂ → ℂ := logDeriv fun s : ℂ => aux_sym_3795 M τ c (z + s • v)
include h
theorem complex_deriv_lem_172 {s : ℂ} (h0 : aux_sym_3795 M τ c₁ (z + s • v) ≠ 0) (e : aux_sym_6119 g M) :
    HasDerivAt (fun s : ℂ => aux_sym_3795 M τ e (z + s • v) / aux_sym_3795 M τ c₁ (z + s • v)) (aux_decl_452 M τ c₁ (z + s • v) v e) s := by
  unfold aux_decl_452
  rw [aux_sym_10572.aux_eq_lem_539] at h0 ⊢
  exact aux_sym_10572.complex_deriv_lem_172 h v h0 e
theorem aux_lem_19921 (h0 : aux_sym_3795 M τ c₁ z ≠ 0) : ∀ᶠ s in 𝓝 (0 : ℂ), aux_sym_3795 M τ c₁ (z + s • v) ≠ 0 :=
  (complex_deriv_lem_195 h _ z v).continuous.continuousAt.eventually_ne (by rwa [zero_smul, add_zero])
theorem complex_analytic_lem_116 {s : ℂ} (h0 : aux_sym_3795 M τ c₁ (z + s • v) ≠ 0) : AnalyticAt ℂ (aux_sym_6270 M τ c₁ z v) s :=
  ((complex_deriv_lem_195 h c₁ z v).analyticAt s).deriv.div ((complex_deriv_lem_195 h c₁ z v).analyticAt s) h0
theorem deriv_of_complex_lem_34 {s : ℂ} (h0 : aux_sym_3795 M τ c₁ (z + s • v) ≠ 0) : HasDerivAt (aux_sym_6270 M τ c₁ z v) (aux_decl_328 M τ c₁ (z + s • v) v) s := by
  refine (complex_analytic_lem_116 h z v h0).differentiableAt.hasDerivAt.congr_deriv (Eq.symm ?_)
  have e : (logDeriv fun t : ℂ => aux_sym_3795 M τ c₁ (z + s • v + t • v)) = fun t => aux_sym_6270 M τ c₁ z v (s + t) := funext fun t => by
    simp only [add_assoc, ← add_smul]
    exact congrArg (· / _) (deriv_comp_const_add (fun s : ℂ => aux_sym_3795 M τ c₁ (z + s • v)) s t)
  rw [aux_decl_328, e, deriv_comp_const_add, add_zero]
theorem eq_of_complex_lem_15 {s : ℂ} (h0 : aux_sym_3795 M τ c₁ (z + s • v) ≠ 0) {e : aux_sym_6119 g M} (h1 : aux_sym_3795 M τ e (z + s • v) ≠ 0) :
    (aux_sym_3795 M τ e (z + s • v) / aux_sym_3795 M τ c₁ (z + s • v))⁻¹ * aux_decl_452 M τ c₁ (z + s • v) v e = aux_sym_6270 M τ e z v s - aux_sym_6270 M τ c₁ z v s := by
  rw [← (complex_deriv_lem_172 h z v h0 e).deriv, ← div_eq_inv_mul]
  exact logDeriv_div s h1 h0 (complex_deriv_lem_195 h e z v s) (complex_deriv_lem_195 h c₁ z v s)
theorem complex_deriv_lem_112 {s : ℂ} (h0 : aux_sym_3795 M τ c₁ (z + s • v) ≠ 0) (a b c : ℂ) :
    HasDerivAt (fun s : ℂ => aux_sym_3795 M τ c₁ (z + s • v) * ex (a + s * b + s ^ 2 * c))
      (aux_sym_3795 M τ c₁ (z + s • v) * ex (a + s * b + s ^ 2 * c) * (aux_sym_6270 M τ c₁ z v s + 2 * Real.pi * I * (b + 2 * s * c))) s := by
  have a1 : HasDerivAt (fun s : ℂ => a + s * b + s ^ 2 * c) (b + 2 * s * c) s :=
    ((((hasDerivAt_id s).mul_const b).const_add a).add ((hasDerivAt_pow 2 s).mul_const c)).congr_deriv (by simp)
  refine ((complex_deriv_lem_195 h c₁ z v s).hasDerivAt.mul (a1.const_mul (2 * Real.pi * I)).cexp).congr_deriv ?_
  rw [aux_sym_6270, logDeriv_apply, ex]
  field_simp
end line

theorem deriv_sum_mem_of_complex_lem_2 {ι : Type} (t : Finset ι) (f : ι → ℂ → ℂ) (e : ι → ℤ) (L : ι → ℂ) {s : ℂ} (h0 : ∀ i, f i s ≠ 0)
    (h : ∀ i, HasDerivAt (f i) (f i s * L i) s) :
    HasDerivAt (fun s => ∏ i ∈ t, f i s ^ e i) ((∏ i ∈ t, f i s ^ e i) * ∑ i ∈ t, e i * L i) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hasDerivAt_const s (1 : ℂ)
  | insert a t ha ih =>
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    refine (((hasDerivAt_zpow (e a) (f a s) (.inl (h0 a))).comp s (h a)).mul ih).congr_deriv ?_
    rw [zpow_sub_one₀ (h0 a), Function.comp_apply]
    have := h0 a
    field_simp

section tr
variable {𝒰 : Ultrafilter ℕ} {F : Subfield (Germ (𝒰 : Filter ℕ) ℂ)}
abbrev aux_sym_157 (𝒰 : Ultrafilter ℕ) : (ℕ → ℂ) →+* Germ (𝒰 : Filter ℕ) ℂ := Germ.coeRingHom _
def aux_sym_1065 (δ : Derivation F (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)) : Subring (ℂ → ℕ → ℂ) where
  carrier := {φ | ∃ d : ℕ → ℂ, δ (aux_sym_157 𝒰 (φ 0)) = aux_sym_157 𝒰 d ∧ ∀ᶠ m in (𝒰 : Filter ℕ), HasDerivAt (φ · m) (d m) 0}
  mul_mem' := fun {φ ψ} ⟨d, a, b⟩ ⟨d', a', b'⟩ => ⟨d * ψ 0 + φ 0 * d', by
    rw [Pi.mul_apply, map_mul, δ.leibniz, a, a', map_add, map_mul, map_mul, smul_eq_mul, smul_eq_mul]; ring,
    (b.and b').mono fun _ h => h.1.mul h.2⟩
  add_mem' := fun ⟨d, a, b⟩ ⟨d', a', b'⟩ => ⟨d + d', by rw [Pi.add_apply, map_add, map_add, a, a', map_add],
    (b.and b').mono fun _ h => h.1.add h.2⟩
  neg_mem' := fun ⟨d, a, b⟩ => ⟨-d, by rw [Pi.neg_apply, map_neg, map_neg, a, map_neg], b.mono fun _ h => h.neg⟩
  one_mem' := ⟨0, by rw [Pi.one_apply, map_one, δ.map_one_eq_zero, map_zero], .of_forall fun _ => hasDerivAt_const _ _⟩
  zero_mem' := ⟨0, by rw [Pi.zero_apply, map_zero, map_zero], .of_forall fun _ => hasDerivAt_const _ _⟩
variable {δ : Derivation F (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)}
theorem of_complex_lem_259 {a : ℕ → ℂ} (h : δ (aux_sym_157 𝒰 a) = 0) : (fun _ => a) ∈ aux_sym_1065 δ :=
  ⟨0, h.trans (map_zero _).symm, .of_forall fun _ => hasDerivAt_const _ _⟩
theorem aeval_mem_of_mvpoly_complex_lem_2 {ι : Type} {x : ι → ℂ → ℕ → ℂ} (h : ∀ i, x i ∈ aux_sym_1065 δ) (P : MvPolynomial ι ℚ) :
    (fun s m => aeval (fun i => x i s m) P) ∈ aux_sym_1065 δ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C]
    exact of_complex_lem_259 ((congrArg δ ((aux_sym_157 𝒰).map_rat_algebraMap a)).trans
      (δ.map_algebraMap ⟨algebraMap ℚ _ a, by rw [eq_ratCast]; exact SubfieldClass.ratCast_mem _ a⟩))
  | add p q hp hq => simp only [map_add]; exact add_mem hp hq
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X]; exact mul_mem hp (h i)
theorem eq_of_complex_deriv_lem_5 {φ : ℂ → ℕ → ℂ} (h : φ ∈ aux_sym_1065 δ) {d : ℕ → ℂ} (hd : ∀ᶠ m in (𝒰 : Filter ℕ), HasDerivAt (φ · m) (d m) 0) :
    δ (aux_sym_157 𝒰 (φ 0)) = aux_sym_157 𝒰 d :=
  let ⟨_, a, b⟩ := h
  a.trans (Germ.coe_eq.2 ((b.and hd).mono fun _ h => h.1.unique h.2))
theorem aeval_eq_of_mvpoly_complex_lem_17 {ι : Type} (x : ι → ℕ → ℂ) (P : MvPolynomial ι ℚ) :
    aux_sym_157 𝒰 (fun m => aeval (fun i => x i m) P) = aeval (fun i => aux_sym_157 𝒰 (x i)) P := by
  rw [← aeval_eq_of_ring_hom_lem]
  exact congrArg _ (funext fun m => (aeval_eq_of_ring_hom_lem (Pi.evalRingHom (fun _ => ℂ) m) x P).symm)
end tr

def aux_sym_10007 {X : Type} (c₀ : aux_sym_6554 r → aux_sym_6119 g M) (e : X → aux_sym_6554 r → ℤ) (T : aux_sym_3628 (g + r)) : aux_sym_3063 g r M ⊕ X → ℂ :=
  Sum.elim (fun p => aux_sym_2832.co M T p / aux_sym_2832.co M T (p.1, c₀ p.1)) fun χ => ∏ o, aux_sym_2832.co M T (o, c₀ o) ^ e χ o
def aux_sym_8204 (𝔲 : Sub r) (e : aux_sym_6554 r → ℤ) : Prop := ∑ o, e o = 0 ∧ ∀ S ∈ 𝔲, ∑ o, (e o : ℚ) * o.elim 0 (aux_sym_7848 S) = 0
def AuxNs3165 : Prop := ∀ g r M (𝔲 : Sub r) (D : AuxNs462 g r M 𝔲) (E : AuxStruct297) V (c₀ : aux_sym_6554 r → aux_sym_6119 g M),
  F.aux_sym_223 (aux_sym_10858 g r) (F.mvpolyComplexCoeffDef_14 D.θ E) V → ∃ (e : Fin D.n → aux_sym_6554 r → ℤ)
    (𝒢 : Set (MvPolynomial (aux_sym_3063 g r M ⊕ Fin D.n) E.toSubfield)), (∀ i, aux_sym_8204 𝔲 (e i)) ∧ ∀ T ∈ V,
    (∀ o, aux_sym_2832.co M T (o, c₀ o) ≠ 0) → (∀ f ∈ 𝒢, aeval (aux_sym_10007 c₀ e T) f = 0) ∧ ∀ (Δ : aux_sym_3628 (g + r)) (S : aux_sym_3628 r), Δ.IsSymm →
      aux_sym_358 Δ = 0 → S.IsSymm → complexDistDef_24 𝔲 V T → (∀ f ∈ 𝒢, ∀ᶠ s in 𝓝 (0 : ℂ), aeval (aux_sym_10007 c₀ e (aux_sym_8474 T Δ S s)) f = 0) →
      ∀ (X : Type) (e' : X → aux_sym_6554 r → ℤ), (∀ χ, aux_sym_8204 𝔲 (e' χ)) → ∀ j, ∀ᶠ s in 𝓝 (0 : ℂ), aux_sym_10007 c₀ e' (aux_sym_8474 T Δ S s) j = aux_sym_10007 c₀ e' T j
def auxDef_7909 : Prop := ∀ r (𝔲 : Sub r) (s : Finset (aux_sym_9930 r)), Function.Bijective (fun (S : 𝔲) (m : s) => aux_sym_7848 S.1 m.1) →
  ∃ e : aux_sym_9930 r → aux_sym_6554 r → ℤ, ∀ μ, aux_sym_8204 𝔲 (e μ) ∧ (μ ∉ s → e μ (some μ) ≠ 0) ∧ ∀ μ' ∉ s, μ' ≠ μ → e μ (some μ') = 0

end aux_sym_2832.aux_sym_7288.aux_sym_2880
