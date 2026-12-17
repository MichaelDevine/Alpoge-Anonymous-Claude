import Proofs.MvPolynomial.MvpolyPolyMatrix214
import Proofs.IntermediateField.IntermediateFieldPolyMatrixEq7
import Proofs.Matrix.MatrixSubmoduleLinearMap16
import Proofs.Matrix.MatrixTraceSubmodule19

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace aux_sym_6671.aux_sym_2962.AuxNs5446
open Matrix Complex Filter Topology aux_sym_6671.L
variable {n : ℕ} {L : MatrixSumStruct n} {D : AuxStruct54} {y : aux_sym_3583 D.n ℝ}

theorem aux_eq_lem_10227 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : aux_sym_3583 n R) : (ad L R x).map φ = ad L S (φ ∘ x) := by
  refine Matrix.ext fun i j => ?_
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, map_mul, map_intCast,
    Function.comp_apply]
theorem aux_sym_192 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (M : aux_sym_5046 n R) (x : aux_sym_3583 n R) :
    φ ∘ (M *ᵥ x) = M.map φ *ᵥ (φ ∘ x) := by
  exact funext fun i => φ.map_mulVec M x i
theorem aux_sym_8728 (φ : ℂ →+* ℂ) {w : aux_sym_3583 n ℂ} (h : ad L ℂ w ^ 3 = -ad L ℂ w) : ad L ℂ (φ ∘ w) ^ 3 = -ad L ℂ (φ ∘ w) := by
  have := congrArg φ.mapMatrix h
  rwa [map_pow, map_neg, RingHom.mapMatrix_apply, aux_eq_lem_10227] at this
theorem aux_lem_5426 : Function.Injective (aux_sym_4062 : aux_sym_5046 n ℚ → aux_sym_5046 n ℝ) := by
  exact map_injective Rat.cast_injective
theorem aux_sym_1126 {w w' : aux_sym_3583 n ℝ} (h : ad L ℝ w *ᵥ w' = 0) :
    ad L ℂ (aux_sym_135 w) * ad L ℂ (aux_sym_135 w') = ad L ℂ (aux_sym_135 w') * ad L ℂ (aux_sym_135 w) := by
  rw [← sub_eq_zero, ← aux_eq_lem_5927, complex_eq_lem_106 w, ← eq_of_matrix_lem_759, h]
  exact aux_eq_zero_lem_1359
theorem aux_lem_29 {y : aux_sym_3583 n ℝ} (p : y ∈ aux_sym_8060 L) {w : aux_sym_3583 n ℂ} (h : ad L ℂ w ^ 3 = -ad L ℂ w) (c : ad L ℝ (re ∘ w) *ᵥ (im ∘ w) = 0)
    (k : ad L ℝ y *ᵥ (im ∘ w) = 0) : w = aux_sym_135 (re ∘ w) := by
  have h' := aux_sym_8728 (starRingEnd ℂ) h
  have e : w = aux_sym_135 (re ∘ w) + I • aux_sym_135 (im ∘ w) := funext fun i => by simp [aux_sym_135, mul_comm I]
  have e' : starRingEnd ℂ ∘ w = aux_sym_135 (re ∘ w) - I • aux_sym_135 (im ∘ w) := funext fun i => Complex.ext (by simp [aux_sym_135]) (by simp [aux_sym_135])
  replace c := aux_sym_1126 c
  generalize re ∘ w = a at *
  generalize im ∘ w = q at *
  have s : (ad L ℝ q)ᵀ * aux_sym_9137 L y = -(aux_sym_9137 L y * ad L ℝ q) := by
    have c := aux_eq_lem_5927 (L := L) y q
    rw [k, aux_eq_zero_lem_1359] at c
    simp only [aux_sym_9137, aux_sym_2332, two_smul]
    linear_combination (norm := noncomm_ring) 2 * (aux_sym_9261 L ℝ * (c * ad L ℝ y + ad L ℝ y * c)) -
      aux_eq_lem_351 (L := L) q * (1 + 2 * ad L ℝ y ^ 2)
  have z : ∀ (r : ℝ) x, ad L ℝ q *ᵥ x = r • x → r • x = 0 := fun r x a => by_contra fun n => by
    have b := (aux_lem_13689 p).dotProduct_mulVec_pos (right_ne_zero_of_smul n)
    have := congrArg (fun M => x ⬝ᵥ M *ᵥ x) s
    simp only [← mulVec_mulVec, neg_mulVec, dotProduct_mulVec x (ad L ℝ q)ᵀ, vecMul_transpose, a, mulVec_smul, smul_dotProduct,
      dotProduct_neg, dotProduct_smul, smul_eq_mul] at this
    exact mul_ne_zero (left_ne_zero_of_smul n) b.ne' (by rw [star_trivial]; linarith)
  rw [e', aux_sym_6328, aux_sym_8511] at h'
  rw [e, aux_sym_5935, aux_sym_8511] at h
  have : ad L ℂ (aux_sym_135 q) = 0 := eq_of_complex_lem_821 (h := fun b : Bool => ad L ℂ (aux_sym_135 a) + (if b then I else -I) • ad L ℂ (aux_sym_135 q))
    (fun b => ⟨by cases b <;> simpa only [if_true, if_false, Bool.false_eq_true, neg_smul, ← sub_eq_add_neg], fun b' => by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, c]; module⟩) fun ε v aux_sym_6589 => by
    obtain ⟨r, hr⟩ : ∃ r : ℝ, ε.1 true - ε.1 false = 2 * I * r := ⟨(ε.1 true - ε.1 false).im / 2, by
      rcases aux_sym_9805 (ε.2 true) with a | a | a <;> rcases aux_sym_9805 (ε.2 false) with b | b | b <;> rw [a, b] <;>
        apply Complex.ext <;> norm_num⟩
    have t : ad L ℂ (aux_sym_135 q) *ᵥ v = (r : ℂ) • v := smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) (by
      have a := aux_sym_6589 true
      have b := aux_sym_6589 false
      simp only [if_true, if_false, Bool.false_eq_true, add_mulVec, smul_mulVec] at a b
      linear_combination (norm := module) a - b + hr • v)
    rw [t, zero_mulVec]
    rw [complex_eq_lem_106] at t
    have t1 := z r (re ∘ v) (funext fun i => by simpa [mulVec, dotProduct] using congrArg re (congrFun t i))
    have t2 := z r (im ∘ v) (funext fun i => by simpa [mulVec, dotProduct] using congrArg im (congrFun t i))
    exact funext fun i => Complex.ext (by simpa using congrFun t1 i) (by simpa using congrFun t2 i)
  rw [e, aux_eq_zero_lem_300 p this, smul_zero, add_zero]

theorem aux_sym_288 (h : D.aux_sym_3590 y) : ∃ (Y : Type) (_ : Fintype Y) (w : Y → aux_sym_3583 D.n ℝ) (a₀ : Y) (π : ℂ ≃+* ℂ → Y ≃ Y), w a₀ = y ∧
    Function.Injective w ∧ (∀ a, w a ∈ aux_sym_4713 (D.aux_decl_364 y)) ∧ (∀ a, D.aux_sym_905 (w a) ^ 3 = -D.aux_sym_905 (w a) ∧
      ∀ b, D.aux_sym_905 (w a) * D.aux_sym_905 (w b) = D.aux_sym_905 (w b) * D.aux_sym_905 (w a)) ∧ ∀ (σ : ℂ ≃+* ℂ) a i, σ (w a i) = w (π σ a) i := by
  have p : y ∈ aux_sym_8060 D.L := connectedComponentIn_subset _ _ h.1
  have m := (aux_lem_32166 h.1).2.2
  have ci : Function.Injective (aux_sym_135 : aux_sym_3583 D.n ℝ → _) := fun a b e => funext fun i => ofReal_injective (congrFun e i)
  let Y := {w : aux_sym_3583 D.n ℝ // w ∈ aux_sym_4713 (D.aux_decl_364 y) ∧ D.aux_sym_905 w ^ 3 = -D.aux_sym_905 w}
  have c : ∀ a : Y, D.aux_sym_905 a ^ 3 = -D.aux_sym_905 a ∧ ∀ b : Y, D.aux_sym_905 a * D.aux_sym_905 b = D.aux_sym_905 b * D.aux_sym_905 a :=
    fun a => ⟨a.2.2, fun b => aux_sym_1126 (aux_eq_zero_lem_1726 h.2 _ a.2.1 _ b.2.1)⟩
  have := aux_lem_3214 c fun a b e => Subtype.ext (ci (aux_injective_lem_139 p e))
  have k : ∀ (σ : ℂ ≃+* ℂ) (a : Y), ∃ b : Y, ∀ i, σ (a.1 i) = b.1 i := fun σ a => by
    have r : ∀ f : ℂ →+ ℝ, f ∘ (σ : ℂ →+* ℂ) ∘ aux_sym_135 a.1 ∈ aux_sym_4713 (D.aux_decl_364 y) := fun f => aux_lem_33201.2 fun φ => aux_lem_33201.1 a.2.1
      (φ ∘ₗ (f.comp ((σ : ℂ →+* ℂ).comp ofRealHom).toAddMonoidHom).toRatLinearMap)
    have c := aux_sym_8728 (σ : ℂ →+* ℂ) a.2.2
    have e := aux_lem_29 p c (aux_eq_zero_lem_1726 h.2 _ (r reAddGroupHom) _ (r imAddGroupHom)) (aux_eq_zero_lem_1726 h.2 _ m _ (r imAddGroupHom))
    exact ⟨⟨_, r reAddGroupHom, by rw [e] at c; exact c⟩, congrFun e⟩
  choose π hπ using k
  exact ⟨Y, .ofFinite Y, (·.1), ⟨y, m, complex_eq_lem_155 p⟩, fun σ => .ofBijective (π σ) (Finite.injective_iff_bijective.1
    fun a b e => Subtype.ext (ci (funext fun i => σ.injective ((hπ σ a i).trans (e ▸ (hπ σ b i).symm))))), rfl,
    Subtype.val_injective, fun a => a.2.1, c, hπ⟩

theorem aux_decl_255 {x : aux_sym_3583 D.n ℚ} : D.Sub (LinearMap.ker (ad D.L ℚ x).mulVecLin) ∧ ∀ y, ad D.L ℝ y *ᵥ aux_sym_8218 x = 0 →
    y ∈ aux_sym_4713 (LinearMap.ker (ad D.L ℚ x).mulVecLin) := by
  refine ⟨fun a (c : ad D.L ℚ x *ᵥ a = 0) b (d : ad D.L ℚ x *ᵥ b = 0) => show ad D.L ℚ x *ᵥ _ = 0 by
    rw [aux_sym_211, c, d, aux_eq_zero_lem_1359, zero_mulVec, mulVec_zero, add_zero], fun y k => aux_lem_33201.2 fun φ => show ad D.L ℚ x *ᵥ _ = 0 from ?_⟩
  rw [aux_eq_lem_10312, ← aux_eq_lem_3564, k, neg_eq_zero]
  exact funext fun _ => map_zero φ
theorem aux_iff_lem_1971 {α : aux_sym_5046 D.n ℚ} : D.AuxNs199 D α ↔ aux_sym_10665.aux_sym_4497 D (aux_sym_4062 α) := by
  exact ⟨fun h => ⟨⟨(isUnit_iff_isUnit_det _).1 (mulVec_surjective_iff_isUnit.1 (matrix_subset_lem h).1.2), aux_eq_lem_6556 h.2.2⟩, h.2.2.2⟩,
    fun ⟨⟨u, a⟩, b⟩ => ⟨(rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 (Ne.isUnit fun z => u.ne_zero
      (((Rat.castHom ℝ).map_det _).symm.trans (by rw [z, map_zero]))))).trans (Fintype.card_fin _), rfl, fun x => aux_lem_5426 (by
        rw [aux_eq_lem_15563, aux_eq_lem_15563, ← aux_eq_lem_11692, ← aux_eq_lem_11692, a, eq_of_matrix_lem_481]), b⟩⟩
theorem eq_of_norm_exp_lem (h : D.aux_sym_3590 y) {Z : aux_sym_3583 D.n ℝ} (m : Z ∈ aux_sym_4713 (D.aux_decl_364 y)) {α : aux_sym_5046 D.n ℚ} (e : aux_sym_4062 α = NormedSpace.exp (ad D.L ℝ Z)) :
    aux_sym_9710 D α ∧ aux_sym_4062 α *ᵥ y = y := by
  have fx : ∀ v, ad D.L ℝ Z *ᵥ v = 0 → aux_sym_4062 α *ᵥ v = v := fun v k => by
    rw [e, (N.MatrixComplexNs6.aux_lem_21744.1 _ _).1 0 v (k.trans (zero_smul ℝ v).symm), Real.exp_zero, one_smul]
  refine ⟨⟨aux_iff_lem_1971.2 (e ▸ exp_mem_lem_10 D Z), fun x k => funext fun i => Rat.cast_injective (α := ℝ)
    (congrFun ((eq_of_matrix_lem_481 α x).symm.trans (fx _ ?_)) i)⟩, fx _ (aux_eq_zero_lem_1726 h.2 _ m _ (aux_lem_32166 h.1).2.2)⟩
  have : D.aux_decl_364 y ≤ LinearMap.ker (ad D.L ℚ x).mulVecLin := sInf_le ⟨aux_decl_255.1, aux_decl_255.2 y (k y h.1)⟩
  rw [aux_eq_lem_10312, neg_eq_zero]
  exact aux_sym_10238 (W := ⊥) (fun a c => (aux_eq_lem_7051 x a).trans ((congrArg aux_sym_8218 (this c)).trans (funext fun _ => Rat.cast_zero))) Z m

def aux_sym_7321 (σ : ℂ ≃+* ℂ) : AddSubgroup (ℝ × ℝ) where
  carrier := {p | σ (Real.cos p.1) = Real.cos p.2 ∧ σ (Real.sin p.1) = Real.sin p.2}
  add_mem' a b := by
    simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add, Real.cos_add, Real.sin_add, ofReal_add, ofReal_sub, ofReal_mul,
      map_add, map_sub, map_mul, a.1, a.2, b.1, b.2, and_self]
  zero_mem' := by simp
  neg_mem' a := by
    simp only [Set.mem_setOf_eq, Prod.fst_neg, Prod.snd_neg, Real.cos_neg, Real.sin_neg, ofReal_neg, map_neg, a.1, a.2, and_self]
section
variable {Y : Type} [Fintype Y] {N : Matrix Y Y ℤ} {t : Y → ℝ}
theorem eq_of_ring_hom_complex_lem_12 {σ : ℂ ≃+* ℂ} {π : Y ≃ Y} (n : ∀ a a', N (π a) (π a') = N a a') (c : ∀ a, σ (Real.cos (t a)) = Real.cos (t (π a)))
    (s : ∀ a, σ (Real.sin (t a)) = Real.sin (t (π a))) (a : Y) :
    σ (Real.cos ((N.map Int.cast).mulVecLin t a)) = Real.cos ((N.map Int.cast).mulVecLin t (π a)) ∧
      σ (Real.sin ((N.map Int.cast).mulVecLin t a)) = Real.sin ((N.map Int.cast).mulVecLin t (π a)) := by
  have k : ∀ a, (t a, t (π a)) ∈ aux_sym_7321 σ := fun a => ⟨c a, s a⟩
  have : ∑ a', N a a' • (t a', t (π a')) ∈ aux_sym_7321 σ := sum_mem fun a' _ => (aux_sym_7321 σ).zsmul_mem (k a') _
  rwa [show ∑ a', N a a' • (t a', t (π a')) = ((N.map Int.cast).mulVecLin t a, (N.map Int.cast).mulVecLin t (π a)) from
    Prod.ext (by simp [Prod.fst_sum, mulVec, dotProduct]) (by
      simp only [Prod.snd_sum, Prod.smul_snd, zsmul_eq_mul (t _), ← n a]
      exact π.sum_comp fun a' => (N (π a) a' : ℝ) * t a')] at this
variable (N t) in
theorem exp_sum_of_complex_lem (ε ε' : Y → ℂ) : exp (∑ a, (N.map Int.cast).mulVecLin t a * ε a) =
    exp (∑ a', t a' * ∑ a, N a a' * (ε a - ε' a)) * exp (∑ a, (N.map Int.cast).mulVecLin t a * ε' a) := by
  refine (congrArg exp (sub_eq_iff_eq_add.1 ?_)).trans (exp_add _ _)
  simp only [← Finset.sum_sub_distrib, ← mul_sub, mulVecLin_apply, mulVec, dotProduct, map_apply, ofReal_sum, ofReal_mul,
    ofReal_intCast]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
end
theorem tor (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (h : D.aux_sym_3590 y) : (∀ i, IsAlgebraic ℚ (y i)) ∧ ∃ (Y : Type) (_ : Fintype Y)
    (Z : (Y → ℝ) →ₗ[ℝ] aux_sym_3583 D.n ℝ) (Λ : Set (Y → ℝ)), y ∈ LinearMap.range Z ∧ (∀ t, Z t ∈ aux_sym_4713 (D.aux_decl_364 y)) ∧ Dense Λ ∧
    (∀ t ∈ Λ, ∃ α, aux_sym_4062 α = NormedSpace.exp (ad D.L ℝ (Z t))) ∧
    (∃ x ∈ D.aux_decl_364 y, ∀ t α, aux_sym_4062 α = NormedSpace.exp (ad D.L ℝ (Z t)) → α ∈ Algebra.adjoin ℚ {ad D.L ℚ x}) ∧ ∀ x ∈ D.aux_decl_364 y,
      ∃ (N : (Y → ℝ) →ₗ[ℝ] Y → ℝ) (U : Set (Y → ℝ)), IsOpen U ∧ Dense U ∧ (∀ t ∈ Λ, N t ∈ Λ) ∧ ∀ t ∈ U, ∀ α,
        aux_sym_4062 α = NormedSpace.exp (ad D.L ℝ (Z (N t))) → Algebra.adjoin ℚ {α} = Algebra.adjoin ℚ {ad D.L ℚ x} := by
  classical
  obtain ⟨Y, _, w, a₀, π, aux_sym_6643, wi, aux_sym_10673, c, hπ⟩ := aux_sym_288 h
  refine ⟨fun i => aux_sym_6176 a2 (Set.countable_range fun a => (w a i : ℂ)) fun σ => ⟨_, aux_sym_6643 ▸ (hπ σ a₀ i).symm⟩, ?_⟩
  let K : Subring (Y → ℝ) := ⨅ (σ : ℂ ≃+* ℂ) (a : Y), RingHom.eqLocus ((σ : ℂ →+* ℂ).comp (ofRealHom.comp
    (Pi.evalRingHom (fun _ => ℝ) a))) (ofRealHom.comp (Pi.evalRingHom (fun _ => ℝ) (π σ a)))
  have hK : ∀ b, b ∈ K ↔ ∀ (σ : ℂ ≃+* ℂ) a, σ (b a) = b (π σ a) := fun b => by
    simp only [K, Subring.mem_iInf]; rfl
  clear_value K
  have h_step_27540 : ∀ r : ℚ, (fun _ => (r : ℝ)) ∈ K := fun r => (hK _).2 fun σ _ => by rw [ofReal_ratCast, map_ratCast]
  have aux_sym_7216 := aux_decl_192 K h_step_27540 fun a b e =>
    (Function.ne_iff.1 (wi.ne e)).elim fun i e => ⟨fun a => w a i, (hK _).2 fun σ a => hπ σ a i, e⟩
  obtain ⟨Λ, h_step_36877, hΛ⟩ := lam K aux_sym_7216 fun f m => (hK _).2 fun σ a => by
    rw [Pi.inv_apply, Pi.inv_apply, ofReal_inv, ofReal_inv, map_inv₀, (hK _).1 m]
  have := aux_sym_8393 Y
  have aux_sym_2745 : ∀ B : aux_sym_5046 D.n ℚ, B.map (Rat.cast : ℚ → ℂ) = (aux_sym_4062 B).map ofReal := fun B =>
    Matrix.ext fun i j => (ofReal_ratCast _).symm
  have sZ : ∀ (t : Y → ℝ) (ε : aux_sym_7418 Y) v, (∀ a, D.aux_sym_905 (w a) *ᵥ v = ε.1 a • v) →
      (ad D.L ℝ (Fintype.linearCombination ℝ w t)).map ofReal *ᵥ v = (∑ a, t a * ε.1 a) • v := fun t ε v aux_sym_6589 => by
    rw [← complex_eq_lem_106, show aux_sym_135 (Fintype.linearCombination ℝ w t) = ∑ a, (t a : ℂ) • aux_sym_135 (w a) from funext fun i => by
      simp [aux_sym_135, Fintype.linearCombination_apply], sum_eq_of_finset_lem_161, sum_mulVec, Finset.sum_smul]
    exact Finset.sum_congr rfl fun a _ => by rw [aux_sym_8511, smul_mulVec, ← smul_smul, ← aux_sym_6589]; rfl
  have aux_sym_7081 : ∀ t, Fintype.linearCombination ℝ w t ∈ aux_sym_4713 (D.aux_decl_364 y) := fun t => sum_mem fun a _ => Submodule.smul_mem _ _ (aux_sym_10673 a)
  have z0 : Fintype.linearCombination ℝ w (Pi.single a₀ 1) = y := by simp [aux_sym_6643]
  have r2 : ∀ b ∈ K, ∃ x, aux_sym_8218 x = Fintype.linearCombination ℝ w b := fun b hb => by
    choose x hx using fun i => eq_of_complex_lem_251 a2 (c := (Fintype.linearCombination ℝ w b i : ℝ)) fun σ => by
      simp only [Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ofReal_sum, ofReal_mul,
        map_sum, map_mul, hπ, (hK _).1 hb]
      exact (π σ).sum_comp fun a => (b a : ℂ) * w a i
    exact ⟨x, funext fun i => ofReal_injective ((ofReal_ratCast _).trans (hx i))⟩
  have s1 := fun t α (e : aux_sym_4062 α = _) ε v aux_sym_6589 => (congrArg (· *ᵥ v) ((aux_sym_2745 α).trans (congrArg (·.map ofReal) e))).trans
    (aux_lem_30853 _ (sZ t ε v aux_sym_6589))
  have s2 := fun b x (e : aux_sym_8218 x = _) ε v aux_sym_6589 => (congrArg (· *ᵥ v) ((aux_sym_2745 _).trans (congrArg (·.map ofReal)
    ((aux_eq_lem_11692 x).symm.trans (congrArg (ad D.L ℝ) e))))).trans (sZ b ε v aux_sym_6589)
  refine ⟨Y, inferInstance, Fintype.linearCombination ℝ w, Λ, ⟨_, z0⟩, aux_sym_7081, h_step_36877, fun t ht => ?_, ?_, fun x hx => ?_⟩
  · have k : ∀ σ : ℂ ≃+* ℂ, ((NormedSpace.exp (ad D.L ℝ (Fintype.linearCombination ℝ w t))).map ofReal).map (σ : ℂ →+* ℂ) =
        (NormedSpace.exp (ad D.L ℝ (Fintype.linearCombination ℝ w t))).map ofReal := fun σ => eq_of_complex_lem_821 c fun ε v aux_sym_6589 => by
      obtain ⟨v, rfl⟩ : ∃ u, v = (σ : ℂ →+* ℂ) ∘ u := ⟨σ.symm ∘ v, funext fun i => (σ.apply_symm_apply _).symm⟩
      let ε' : aux_sym_7418 Y := ⟨fun a => σ.symm (ε.1 (π σ a)), fun a => by rw [← map_pow, ε.2, map_neg]⟩
      rw [aux_lem_30853 _ (sZ t ε _ aux_sym_6589), ← aux_sym_192, aux_lem_30853 _ (sZ t ε' v fun a => funext fun i => σ.injective ?_)]
      · refine funext fun i => (map_mul σ _ _).trans (congrArg (· * σ (v i)) ?_)
        rw [exp_sum, exp_sum, map_prod, ← (π σ).prod_comp fun a => exp (t a * ε.1 a)]
        refine Finset.prod_congr rfl fun a _ => ?_
        rw [aux_decl_153 (ε.2 _), aux_decl_153 (ε'.2 a)]
        simp only [ε', map_add, map_mul, map_sub, map_pow, map_one, RingEquiv.apply_symm_apply, (hK _).1 ((hΛ t).1 ht).1 σ a,
          (hK _).1 ((hΛ t).1 ht).2 σ a]
      · refine (congrFun (aux_sym_192 (σ : ℂ →+* ℂ) _ v) i).trans ?_
        rw [AuxStruct54.aux_sym_905, aux_eq_lem_10227, show (σ : ℂ →+* ℂ) ∘ aux_sym_135 (w a) = aux_sym_135 (w (π σ a)) from funext (hπ σ a), ← AuxStruct54.aux_sym_905, aux_sym_6589]
        simp [ε']
    choose α hα using fun i j => eq_of_complex_lem_251 a2 fun σ => congrFun (congrFun (k σ) i) j
    exact ⟨of α, Matrix.ext fun i j => ofReal_injective ((ofReal_ratCast _).trans (hα i j))⟩
  · obtain ⟨U, u1, aux_sym_8753, aux_sym_10939⟩ := gen fun p : aux_sym_7418 Y × aux_sym_7418 Y => p.1.1 - p.2.1
    obtain ⟨b, k, m⟩ := aux_sym_7216.exists_mem_open u1 aux_sym_8753.nonempty
    obtain ⟨x, e⟩ := r2 b k
    refine ⟨x, aux_iff_lem_1369.1 (e ▸ aux_sym_7081 b), fun t α a => aux_decl_76 c (fun ε ε' s => ?_) (fun ε v aux_sym_6589 => ⟨s2 b x e ε v aux_sym_6589, s1 t α a ε v aux_sym_6589⟩)
      (Algebra.self_mem_adjoin_singleton ℚ α)⟩
    rw [sub_eq_zero.1 (aux_sym_10939 b m (ε, ε') (by simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, s, sub_self, exp_zero]))]
  let V : aux_sym_5898 D.n := ⟨⟨⟨{x | ∃ b ∈ K, aux_sym_8218 x = Fintype.linearCombination ℝ w b}, fun ⟨b, p, q⟩ ⟨b', p', q'⟩ => ⟨b + b', add_mem p p',
    by rw [aux_eq_lem_16176, map_add, q, q']⟩⟩, 0, zero_mem _, (funext fun _ => Rat.cast_zero).trans (map_zero _).symm⟩,
    fun r x ⟨b, p, q⟩ => ⟨(r : ℝ) • b, mul_mem (h_step_27540 r) p, by rw [map_smul, ← q]; exact funext fun _ => Rat.cast_mul _ _⟩⟩
  obtain ⟨b, k, e⟩ := (sInf_le ⟨fun a ⟨b, _, q⟩ a' ⟨b', _, q'⟩ => aux_iff_lem_1369.1 (by
    rw [← aux_eq_lem_7051, q, q', aux_eq_zero_lem_1726 h.2 _ (aux_sym_7081 b) _ (aux_sym_7081 b')]; exact zero_mem _), z0 ▸ (aux_sym_4713 V).closed_of_finiteDimensional.closure_subset
      (map_mem_closure (LinearMap.continuous_of_finiteDimensional _) (aux_sym_7216 _) fun b k => (r2 b k).elim fun x e =>
        e ▸ aux_sym_7515 ⟨b, k, e⟩)⟩ : D.aux_decl_364 y ≤ V) hx
  obtain ⟨N, n1, aux_sym_6544⟩ := matrix_sum_iff_of_ring_hom_lem a2 ((hK b).1 k)
  obtain ⟨U, u1, aux_sym_8753, aux_sym_10939⟩ := gen fun (p : aux_sym_7418 Y × aux_sym_7418 Y) a' => ∑ a, N a a' * (p.1.1 a - p.2.1 a)
  refine ⟨(N.map (Int.cast : ℤ → ℝ)).mulVecLin, U, u1, aux_sym_8753, fun t ht => ?_, fun t ht α a => ?_⟩
  · have := fun σ => eq_of_ring_hom_complex_lem_12 (n1 σ) ((hK _).1 ((hΛ t).1 ht).1 σ) ((hK _).1 ((hΛ t).1 ht).2 σ)
    exact (hΛ _).2 ⟨(hK _).2 fun σ a => (this σ a).1, (hK _).2 fun σ a => (this σ a).2⟩
  have s := fun ε ε' : aux_sym_7418 Y => exp_sum_of_complex_lem N t ε.1 ε'.1
  refine le_antisymm (aux_decl_76 c (fun ε ε' p => ?_) fun ε v aux_sym_6589 => ⟨s2 b x e ε v aux_sym_6589, s1 _ α a ε v aux_sym_6589⟩)
    (aux_decl_76 c (fun ε ε' p => (aux_sym_6544 ε ε').2 (congrFun (aux_sym_10939 t ht (ε, ε') ?_))) fun ε v aux_sym_6589 => ⟨s1 _ α a ε v aux_sym_6589, s2 b x e ε v aux_sym_6589⟩)
  · simp only [s ε ε', (aux_sym_6544 ε ε').1 p, mul_zero, Finset.sum_const_zero, exp_zero, one_mul]
  · exact (mul_eq_right₀ (exp_ne_zero _)).1 ((s ε ε').symm.trans p)

theorem aux_lem_12259 (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (h : D.aux_sym_3590 y) : (∀ x ∈ D.aux_decl_364 y, ∀ O ∈ 𝓝 (1 : aux_sym_5046 D.n ℝ), ∃ α, aux_sym_10005 D α y x ∧ aux_sym_4062 α ∈ O) ∧
    ∀ t : ℝ, NormedSpace.exp (ad D.L ℝ (t • y)) ∈ closure (aux_sym_4062 '' {α | ∃ x ∈ D.aux_decl_364 y, AuxNs119 D α y x}) := by
  obtain ⟨-, Y, _, Z, Λ, ⟨t₀, z0⟩, aux_sym_7081, h_step_36877, r1, ⟨x₀, m, r2⟩, aux_sym_1252⟩ := tor a2 h
  have cF := (N.MatrixComplexNs6.aux_lem_21744.2 D).1.comp Z.continuous_of_finiteDimensional
  refine ⟨fun x hx O o => ?_, fun s => ?_⟩
  · obtain ⟨N, U, u1, aux_sym_8753, n, k⟩ := aux_sym_1252 x hx
    obtain ⟨t, a, c, d⟩ := h_step_36877.exists_mem_open (isOpen_interior.inter u1) (aux_sym_8753.inter_open_nonempty _ isOpen_interior
      ⟨0, mem_interior_iff_mem_nhds.2 ((cF.comp N.continuous_of_finiteDimensional).continuousAt.preimage_mem_nhds (t := O)
        (by simpa [aux_eq_zero_lem_1359] using o))⟩)
    obtain ⟨α, e⟩ := r1 _ (n t a)
    exact ⟨α, ⟨(eq_of_norm_exp_lem h (aux_sym_7081 _) e).1, h, (eq_of_norm_exp_lem h (aux_sym_7081 _) e).2, hx, k t d α e⟩, e ▸ (interior_subset c :)⟩
  · rw [show s • y = Z (s • t₀) by rw [map_smul, z0]]
    exact map_mem_closure (f := fun t => NormedSpace.exp (ad D.L ℝ (Z t))) cF (h_step_36877 _) fun t a => (r1 t a).imp fun α e =>
      ⟨⟨x₀, m, (eq_of_norm_exp_lem h (aux_sym_7081 _) e).1, (eq_of_norm_exp_lem h (aux_sym_7081 _) e).2, r2 t α e⟩, e⟩

section
variable {g g' : aux_sym_5046 D.n ℚ}
theorem aux_eq_lem_2456 (h : aux_sym_9710 D g) : g * g⁻¹ = 1 := by
  exact mul_nonsing_inv g (Ne.isUnit fun z => (aux_iff_lem_1971.1 h.1).1.1.ne_zero
    (((Rat.castHom ℝ).map_det _).symm.trans (by rw [z, map_zero])))
theorem aux_lem_692 (h : aux_sym_9710 D g) : aux_sym_9710 D g⁻¹ := by
  have e := aux_eq_lem_2456 h
  have e' := (aux_eq_lem_15563 _ _).symm.trans ((congrArg aux_sym_4062 e).trans aux_eq_lem_4667)
  refine ⟨aux_iff_lem_1971.2 ⟨⟨isUnit_det_of_left_inverse e', aux_sym_10576.aux_decl_130 (aux_iff_lem_1971.1 h.1).1.2 e'⟩, fun y hy => ?_⟩, fun x k => ?_⟩
  · obtain ⟨x, m, rfl⟩ := (matrix_subset_lem h.1).2 hy
    rwa [mulVec_mulVec, mul_eq_one_comm.1 e', one_mulVec]
  · conv_lhs => rw [← h.2 x k, mulVec_mulVec, mul_eq_one_comm.1 e, one_mulVec]
theorem aux_lem_23664 (h : aux_sym_9710 D g) (h' : aux_sym_9710 D g') : aux_sym_9710 D (g * g') := by
  obtain ⟨⟨a, b⟩, c⟩ := aux_iff_lem_1971.1 h.1
  obtain ⟨⟨a', b'⟩, c'⟩ := aux_iff_lem_1971.1 h'.1
  exact ⟨aux_iff_lem_1971.2 (aux_eq_lem_15563 g g' ▸ ⟨⟨det_mul (aux_sym_4062 g) _ ▸ a.mul a', aux_sym_10576.mul b b'⟩, fun y m => mulVec_mulVec y _ (aux_sym_4062 g') ▸ c _ (c' y m)⟩),
    fun x k => by rw [← mulVec_mulVec, h'.2 x k, h.2 x k]⟩
theorem aux_lem_1348 (h : aux_sym_9710 D g) {x : aux_sym_3583 D.n ℚ} (k : aux_sym_10005 D g' y x) : aux_sym_10005 D (g * g' * g⁻¹) (aux_sym_4062 g *ᵥ y) (g *ᵥ x) := by
  obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236, aux_sym_4183⟩ := k
  have e := aux_eq_lem_2456 h
  have e' := mul_eq_one_comm.1 e
  have m := (aux_lem_25332 D D g _ y h.1 (aux_lem_4423 (aux_lem_32166 aux_sym_5555.1))).2.2.2.1
  refine ⟨aux_lem_23664 (aux_lem_23664 h aux_sym_5336) (aux_lem_692 h), ⟨h.1.2.2.2 y aux_sym_5555.1, Submodule.span_eq_bot.2 ?_⟩, by
    rw [mulVec_mulVec, ← aux_eq_lem_15563, mul_assoc, e', mul_one, aux_eq_lem_15563, ← mulVec_mulVec, aux_sym_3657], m ▸ ⟨x, aux_sym_9236, rfl⟩, ?_⟩
  · rw [m]
    rintro _ ⟨_, ⟨a, p, rfl⟩, _, ⟨b, q, rfl⟩, rfl⟩
    exact (aux_sym_10576.aux_sym_1028 h.1.2.2.1 a b).symm.trans (by rw [Submodule.span_eq_bot.1 aux_sym_5555.2 _ ⟨a, p, b, q, rfl⟩, mulVec_zero])
  · let φ := AlgHom.ofLinearMap (LinearMap.mulLeftRight ℚ (g, g⁻¹)) ((congrArg (· * g⁻¹) (mul_one g)).trans e) fun a b => by
      simp only [LinearMap.mulLeftRight_apply]
      linear_combination (norm := noncomm_ring) -(g * a * e' * b * g⁻¹)
    rw [aux_sym_10576.aux_eq_lem_13733 h.1.2.2.1 e]
    exact (φ.map_adjoin_singleton _).symm.trans ((congrArg (Subalgebra.map φ) aux_sym_4183).trans (φ.map_adjoin_singleton _))
end

theorem aux_decl_380 (h : y ∈ D.X) {W : Submodule ℝ (aux_sym_3583 D.n ℝ)} (e : ∀ᶠ x in 𝓝[D.X] y, x - y ∈ W) : D.pp y ≤ W := by
  rintro _ ⟨w, rfl⟩
  obtain ⟨f, f1, f2⟩ := exp_eq_of_linear_map_lem_2 (aux_sym_5248 D.L ℝ) 0 y
  simp only [zero_mulVec, add_zero, zero_add] at f1 f2
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W _).1 fun l hl => ?_
  have t : Tendsto (fun v => NormedSpace.exp (aux_sym_5248 D.L ℝ v) *ᵥ y) (𝓝 0) (𝓝[D.X] y) := tendsto_nhdsWithin_iff.2
    ⟨by simpa using f2.continuousAt.tendsto, .of_forall fun v => exp_mem_lem_9 v h⟩
  have := (l.toContinuousLinearMap.hasFDerivAt.comp 0 f2.hasFDerivAt).unique ((hasFDerivAt_const (l y) 0).congr_of_eventuallyEq
    ((t.eventually e).mono fun v k => sub_eq_zero.1 ((map_sub l _ _).symm.trans ((Submodule.mem_dualAnnihilator l).1 hl _ k))))
  rw [mulVecLin_apply, aux_eq_lem_10312, map_neg, aux_eq_lem_15803, ← f1, neg_eq_zero]
  exact congrArg (· w) this
theorem aux_sym_8657 (h : y ∈ D.X) {U : aux_sym_5898 D.n} (s : D.Sub U) (p : D.pp y ≤ aux_sym_4713 U) : y ∈ aux_sym_4713 U := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun l hl => ?_
  have u := (det_ne_zero_lem_7 (R := ℝ) D.mem).isUnit
  obtain ⟨z, hz⟩ : ∃ z, ∀ v, l v = v ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ z := ⟨(aux_sym_9261 D.L ℝ)⁻¹ *ᵥ fun i => l (Pi.single i 1), fun v => by
    rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]
    conv_lhs => rw [pi_eq_sum_univ' v, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul l _ _⟩
  have k : aux_sym_9261 D.L ℝ * (ad D.L ℝ y * ad D.L ℝ z * ad D.L ℝ y) = aux_sym_9261 D.L ℝ * 0 := aux_lem_10768 fun a b => by
    have := (Submodule.mem_dualAnnihilator l).1 hl _ (aux_lem_13239 s _ (p ⟨b, rfl⟩) _ (p ⟨a, rfl⟩))
    change l (ad D.L ℝ (ad D.L ℝ y *ᵥ b) *ᵥ ad D.L ℝ y *ᵥ a) = 0 at this
    rw [hz, aux_eq_lem_8861, aux_eq_lem_10312 _ z, aux_eq_lem_8861] at this
    simpa [← mulVec_mulVec, mulVec_neg] using this
  replace k := congrArg (fun M => (ad D.L ℝ y * M).trace) (((isUnit_iff_isUnit_det _).2 u).mul_left_cancel k)
  simp only [mul_zero, trace_zero] at k
  rw [← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, ← pow_three', (aux_sym_10142 h).1, neg_mul, trace_neg, neg_eq_zero] at k
  rw [hz, trace_eq_lem_82, k]

theorem aux_lem_16455 (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (lv : F.aux_sym_3085) (aux_sym_5655 : F.AuxNs5713) (aux_sym_1033 : F.auxDef_6035) (c2 : F.aux_sym_2246) : nhdsNormExpDef := by
  refine fun D => ⟨fun y h => ⟨(tor a2 h).1, aux_lem_12259 a2 h⟩, fun g h => ⟨aux_lem_692 h, aux_iff_lem_1971.1 h.1, fun _ => aux_lem_23664 h,
    fun _ _ _ => aux_lem_1348 h⟩, fun γ m => ?_, fun c h Z m => ?_, fun U t e c h => ?_⟩
  · have aux_sym_3129 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
    have a := (((lv D 3).1 γ).1 m).1
    obtain ⟨U, -, t, e⟩ := (aux_sym_5655 D ⊤ _).1 ⟨aux_sym_3129, fun _ _ _ _ => trivial, fun _ _ => aux_lem_29828⟩
    replace e : D.aux_sym_179 U D.y₀ = D.X := e.trans (Set.sep_eq_self_iff_mem_true.2 fun _ _ => aux_lem_29828)
    refine ⟨(lv D 3).2 γ a, fun x k => (c2 D U _ γ m t (e ▸ a.2)).2 x (aux_iff_lem_1823.2 fun u hu => ?_)⟩
    rw [aux_eq_lem_10312, neg_eq_zero]
    exact ((aux_sym_5655 D U _).2 t).2.2 _ _ (aux_lem_4423 ⟨aux_sym_3129, aux_decl_255.1, aux_decl_255.2 _ (k _ aux_sym_3129)⟩)
      (fun v b => ⟨b.1, sub_mem (aux_decl_255.2 _ (k _ b.1)) (aux_decl_255.2 _ (k _ aux_sym_3129))⟩) hu
  · have sp : AuxNs2770.auxDef_191 := fun D y h => closure_mono (Set.image_mono fun _ k => k.elim fun _ k => k.2.1) ((aux_lem_12259 a2 h).2 _)
    have := map_mem_closure₂ (f := fun a b : aux_sym_5046 D.n ℝ => a * b) (u := aux_sym_4062 '' {g | aux_sym_9710 D g}) continuous_mul (AuxNs2770.aux_mem_lem_487 h sp)
      (AuxNs2770.aux_mem_lem_487 (exp_mem_lem_9 ((-2⁻¹ : ℝ) • Z) h) sp) (by
        rintro _ ⟨a, p, rfl⟩ _ ⟨b, q, rfl⟩
        exact ⟨_, aux_lem_23664 p q, aux_eq_lem_15563 a b⟩)
    beta_reduce at this
    rwa [(AuxNs2770.aux_lem_23029 ((aux_iff_lem_1958 (aux_sym_10142 h)).1 m) _).aux_sym_273 (aux_sym_10142 h) rfl, ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← aux_eq_lem_14178,
      ← aux_sym_5935, ← neg_smul, ← add_smul, show (- -2⁻¹ + - -2⁻¹ : ℝ) = 1 by norm_num, one_smul] at this
  · have w : ∀ x ∈ D.X, x - D.y₀ ∈ aux_sym_4713 U := fun x m => (e.ge m).2
    refine ⟨sInf_le ⟨t.1.2.1, aux_sym_8657 h t.1.2.1 (aux_decl_380 h (eventually_mem_nhdsWithin.mono fun x m =>
      sub_sub_sub_cancel_right x c D.y₀ ▸ sub_mem (w x m) (w c h)))⟩, fun S s V v k => ?_⟩
    obtain ⟨O, o, m, le⟩ := mem_nhdsWithin.1 s
    have r : ∀ x ∈ D.X ∩ O, x ∈ aux_sym_4713 V := fun x b => (aux_sym_4713 V).closed_of_finiteDimensional.closure_subset_iff.2
      (fun y q => aux_sym_2070.2 (k y (le ⟨q.1, q.2.2.1⟩) q.2.2) (aux_lem_32166 q.2.2.1).2.2)
      (o.inter_closure ⟨b.2, (aux_sym_1033 D).2.2 ⊤ x ⟨b.1, fun _ _ _ _ => trivial, aux_lem_29828⟩⟩)
    exact (((aux_sym_5655 D U _).2 t).1 c (e.ge h)).2 V v (inf_le_right.trans (aux_decl_380 h (mem_of_superset
      (inter_mem_nhdsWithin _ (o.mem_nhds m)) fun x b => sub_mem (r x b) (r c ⟨h, m⟩))))

end aux_sym_6671.aux_sym_2962.AuxNs5446
