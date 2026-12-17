import Proofs.Matrix.MatrixComplexExpLt2

set_option autoImplicit false
noncomputable section
namespace aux_sym_3620.P
open aux_sym_9078 Matrix Complex Filter Topology
open aux_sym_9078.aux_sym_5475 (complexDef_360 aux_sym_6959 sym aux_sym_1184 aux_sym_7103)
variable {g : ℕ}

theorem aux_lem_5282 (v : complexDef_360 g) (i j : Fin g) : sym v j i = sym v i j := by
  simp only [sym, of_apply]
  split_ifs with h1 h2 h2
  · obtain rfl := le_antisymm h1 h2; rfl
  · rfl
  · rfl
  · exact absurd (le_of_not_ge h1) h2
theorem aux_lem_21318 (v : complexDef_360 g) : (sym v)ᵀ = sym v := by ext i j; exact aux_lem_5282 v i j
theorem aux_eq_lem_13595 {X : aux_sym_3628 g} (h : Xᵀ = X) : sym (aux_sym_1184 X) = X := by
  ext i j; simp only [sym, aux_sym_1184, of_apply]; split_ifs
  · rfl
  · exact congrFun (congrFun h i) j
theorem complex_analytic_lem_51 (i j : Fin g) (v : complexDef_360 g) : AnalyticAt ℂ (fun u => sym u i j) v := by
  simp only [sym, of_apply]; split_ifs <;> exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : aux_sym_6959 g => ℂ) _).analyticAt v

def AuxNs242 (v Δ : complexDef_360 g) (f : complexDef_360 g → ℂ) (f' : ℂ) : Prop := AnalyticAt ℂ f v ∧ fderiv ℂ f v Δ = f'
namespace AuxNs242
variable {v Δ : complexDef_360 g} {f h : complexDef_360 g → ℂ} {f' h' : ℂ}
theorem const (z : ℂ) : AuxNs242 v Δ (fun _ => z) 0 := ⟨analyticAt_const, by simp⟩
theorem eq (a : AuxNs242 v Δ f f') (e : f' = h') : AuxNs242 v Δ f h' := e ▸ a
theorem congr (a : AuxNs242 v Δ f f') (e : f =ᶠ[𝓝 v] h) : AuxNs242 v Δ h f' := ⟨a.1.congr e, by rw [← e.fderiv_eq]; exact a.2⟩
theorem add (a : AuxNs242 v Δ f f') (b : AuxNs242 v Δ h h') : AuxNs242 v Δ (fun u => f u + h u) (f' + h') :=
  ⟨a.1.fun_add b.1, by rw [fderiv_fun_add a.1.differentiableAt b.1.differentiableAt]; simp [a.2, b.2]⟩
theorem mul (a : AuxNs242 v Δ f f') (b : AuxNs242 v Δ h h') : AuxNs242 v Δ (fun u => f u * h u) (f' * h v + f v * h') :=
  ⟨a.1.fun_mul b.1, by rw [fderiv_fun_mul a.1.differentiableAt b.1.differentiableAt]; simp [a.2, b.2]; ring⟩
theorem aux_sym_39 {ι : Type} (s : Finset ι) {F : ι → complexDef_360 g → ℂ} {F' : ι → ℂ} (a : ∀ i, AuxNs242 v Δ (F i) (F' i)) :
    AuxNs242 v Δ (fun u => ∑ i ∈ s, F i u) (∑ i ∈ s, F' i) :=
  ⟨Finset.analyticAt_fun_sum _ fun i _ => (a i).1, by
    rw [fderiv_fun_sum fun i _ => (a i).1.differentiableAt]; simp [fun i => (a i).2]⟩
theorem comp (a : AuxNs242 v Δ f f') {k : ℂ → ℂ} {k' : ℂ} (hk : AnalyticAt ℂ k (f v)) (d : HasDerivAt k k' (f v)) :
    AuxNs242 v Δ (fun u => k (f u)) (k' * f') :=
  ⟨hk.comp a.1, by
    have := (d.comp_hasFDerivAt v a.1.differentiableAt.hasFDerivAt).fderiv
    rw [show (fun u => k (f u)) = k ∘ f from rfl, this]; simp [a.2]⟩
theorem aux_decl_448 (a : AuxNs242 v Δ f f') (b : AuxNs242 v Δ h h') (n : h v ≠ 0) :
    AuxNs242 v Δ (fun u => f u / h u) (f' / h v - f v / h v * (h' / h v)) := by
  simp only [div_eq_mul_inv]
  exact (a.mul (b.comp (analyticAt_inv n) (hasDerivAt_inv n))).eq (by ring)
end AuxNs242
def AuxNs6498 {m n : Type} (v Δ : complexDef_360 g) (F : complexDef_360 g → Matrix m n ℂ) (F' : Matrix m n ℂ) : Prop :=
  ∀ i j, AuxNs242 v Δ (fun u => F u i j) (F' i j)
theorem AuxNs6498.mul {m n k : Type} [Fintype n] {v Δ : complexDef_360 g} {F : complexDef_360 g → Matrix m n ℂ} {H : complexDef_360 g → Matrix n k ℂ} {F' H'}
    (a : AuxNs6498 v Δ F F') (b : AuxNs6498 v Δ H H') : AuxNs6498 v Δ (fun u => F u * H u) (F' * H v + F v * H') := fun i j =>
  (AuxNs242.aux_sym_39 _ fun l => (a i l).mul (b l j)).eq (by simp [Matrix.mul_apply, Finset.sum_add_distrib])
theorem AuxNs6498.const {m n : Type} {v Δ : complexDef_360 g} (A : Matrix m n ℂ) : AuxNs6498 v Δ (fun _ => A) 0 := fun _ _ => AuxNs242.const _
theorem AuxNs6498.aux_sym_97 {v Δ : complexDef_360 g} {A B C D : complexDef_360 g → aux_sym_3628 g} {A' B' C' D'} (a : AuxNs6498 v Δ A A') (b : AuxNs6498 v Δ B B') (c : AuxNs6498 v Δ C C')
    (d : AuxNs6498 v Δ D D') : AuxNs6498 v Δ (fun u => fromBlocks (A u) (B u) (C u) (D u)) (fromBlocks A' B' C' D') := by
  rintro (i | i) (j | j)
  exacts [a i j, b i j, c i j, d i j]
theorem det_complex_of_matrix_lem_2 {n : Type} [Fintype n] [DecidableEq n] {v : complexDef_360 g} {F : complexDef_360 g → Matrix n n ℂ}
    (a : ∀ i j, AnalyticAt ℂ (fun u => F u i j) v) : AnalyticAt ℂ (fun u => (F u).det) v := by
  simp only [det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.fun_mul (Finset.analyticAt_fun_prod _ fun i _ => a _ _)
theorem aux_lem_13348 {n : Type} [Fintype n] [DecidableEq n] (B : Matrix n n ℂ) (i j : n) :
    B⁻¹ i j = B.det⁻¹ * (B.updateRow j (Pi.single i 1)).det := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_apply]
theorem AuxNs6498.aux_decl_130 {v Δ : complexDef_360 g} {B : complexDef_360 g → aux_sym_3628 g} {B'} (b : AuxNs6498 v Δ B B') (n : (B v).det ≠ 0) :
    AuxNs6498 v Δ (fun u => (B u)⁻¹) (-((B v)⁻¹ * B' * (B v)⁻¹)) := by
  have d := det_complex_of_matrix_lem_2 fun i j => (b i j).1
  have a : AuxNs6498 v Δ (fun u => (B u)⁻¹) (of fun i j => fderiv ℂ (fun u => (B u)⁻¹ i j) v Δ) := fun i j => ⟨by
    refine ((d.fun_inv n).fun_mul (det_complex_of_matrix_lem_2 (F := fun u => (B u).updateRow j (Pi.single i 1)) fun k l => ?_)).congr
      (Eventually.of_forall fun u => (aux_lem_13348 (B u) i j).symm)
    simp only [updateRow_apply]; split_ifs
    exacts [analyticAt_const, (b k l).1], rfl⟩
  have e : _ = (0 : aux_sym_3628 g) := Matrix.ext fun i j => ((a.mul b i j).congr (h := fun _ => (1 : aux_sym_3628 g) i j)
    ((d.continuousAt.eventually_ne n).mono fun u hu => by simp only [nonsing_inv_mul _ hu.isUnit])).2.symm.trans (AuxNs242.const _).2
  convert a using 1
  rw [← neg_mul, ← eq_neg_of_add_eq_zero_left e, Matrix.mul_assoc, mul_nonsing_inv _ n.isUnit, Matrix.mul_one]

theorem complex_lem_134 {τ A B A' B' h E ρ ρ' β : aux_sym_3628 g} (h1 : A * B = 1) (h2 : B * A = 1) (h3 : A' * B' = 1) :
    ((fromBlocks 0 (A * E * A') 0 0 : AuxNs196 g ℂ) * (fromBlocks 1 0 (B' * h * B) 1 : AuxNs196 g ℂ) + (fromBlocks 1 τ 0 1 : AuxNs196 g ℂ) *
      (fromBlocks 0 0 (B' * (β + h * E * h) * B) 0 : AuxNs196 g ℂ)) * (fromBlocks A 0 0 B' : AuxNs196 g ℂ) +
      (fromBlocks 1 τ 0 1 : AuxNs196 g ℂ) * (fromBlocks 1 0 (B' * h * B) 1 : AuxNs196 g ℂ) *
        (fromBlocks (-(A * (ρ + E * h))) 0 0 (B' * (ρ' + h * E)) : AuxNs196 g ℂ) =
    (fromBlocks 1 τ 0 1 : AuxNs196 g ℂ) * (fromBlocks 1 0 (B' * h * B) 1 : AuxNs196 g ℂ) * (fromBlocks A 0 0 B' : AuxNs196 g ℂ) *
      (fromBlocks (-ρ) E β ρ' : AuxNs196 g ℂ) := by
  have aux_sym_5555 : ∀ X : aux_sym_3628 g, B * (A * X) = X := fun X => by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  have aux_sym_3657 : ∀ X : aux_sym_3628 g, A' * (B' * X) = X := fun X => by rw [← Matrix.mul_assoc, h3, Matrix.one_mul]
  simp only [fromBlocks_multiply, fromBlocks_add, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero,
    zero_add, mul_add, add_mul, mul_neg, neg_add, Matrix.mul_assoc, aux_sym_5555, aux_sym_3657, h2, h3, fromBlocks_inj]
  refine ⟨by abel, by abel, by abel, by abel⟩

variable {M : ℕ}
structure AuxNs1114 (M : ℕ) (μ : (aux_sym_2711 g → ℂ) → complexDef_360 g → ℂ) : Prop where
  f : AuxNs1027 μ
  aux_sym_7167 : ∀ i, aux_sym_360 (aux_sym_4184 M) 1 fun v => μ (aux_sym_10534 M v i) v / aux_sym_8380 M v
  aux_sym_4350 : ∀ i j, aux_sym_360 (aux_sym_4184 M) 90 fun v => μ (aux_sym_2416 M v i j) v / aux_sym_8380 M v
  aux_sym_725 : ∀ i j k, aux_sym_360 (aux_sym_4184 M) 90 fun v => μ (aux_sym_9490 M v i j k) v / aux_sym_8380 M v
  aux_sym_5151 : ∀ i j k l, aux_sym_360 (aux_sym_4184 M) 90 fun v => μ (aux_sym_4648 M v i j k l) v / aux_sym_8380 M v
section
variable (aux_sym_7527 : convexComplexExpDef)
include aux_sym_7527
theorem aux_lem_10104 (v : complexDef_360 g) (i j : Fin g) : AuxNs790 (aux_sym_2416 M v i j) :=
  of_complex_lem_841 aux_sym_7527 (aux_lem_23421 aux_sym_7527 (aux_lem_2794 aux_sym_7527 M v i) (aux_lem_2794 aux_sym_7527 M v j)) (of_complex_lem_737 aux_sym_7527 _)
theorem aux_lem_19817 (v : complexDef_360 g) (i j k : Fin g) : AuxNs790 (aux_sym_9490 M v i j k) :=
  have c := fun z i => aux_lem_23421 aux_sym_7527 (of_complex_lem_737 aux_sym_7527 z) (aux_lem_2794 aux_sym_7527 M v i)
  of_complex_lem_841 aux_sym_7527 (aux_lem_23421 aux_sym_7527 (aux_lem_23421 aux_sym_7527 (aux_lem_2794 aux_sym_7527 M v i) (aux_lem_2794 aux_sym_7527 M v j)) (aux_lem_2794 aux_sym_7527 M v k))
    (aux_sym_5575 aux_sym_7527 (aux_sym_5575 aux_sym_7527 (c _ _) (c _ _)) (c _ _))
theorem aux_lem_24273 (v : complexDef_360 g) (i j k l : Fin g) : AuxNs790 (aux_sym_4648 M v i j k l) :=
  have c := fun z i j => aux_lem_23421 aux_sym_7527 (of_complex_lem_737 aux_sym_7527 z) (aux_lem_10104 (M := M) aux_sym_7527 v i j)
  of_complex_lem_841 aux_sym_7527 (of_complex_lem_841 aux_sym_7527 (aux_lem_23421 aux_sym_7527 (aux_lem_10104 aux_sym_7527 v i j) (aux_lem_10104 aux_sym_7527 v k l))
    (aux_sym_5575 aux_sym_7527 (aux_sym_5575 aux_sym_7527 (aux_sym_5575 aux_sym_7527 (c _ _ _) (c _ _ _)) (c _ _ _)) (c _ _ _))) (of_complex_lem_737 aux_sym_7527 _)
theorem aux_lem_19788 (aux_sym_7230 : aux_sym_8091) (hM : aux_sym_5128 g M) (c : aux_sym_6119 g M) : AuxNs1114 M (aux_sym_3296 M c) :=
  ⟨aux_lem_10128 aux_sym_7527 M c, fun i => aux_sym_360.aux_sym_353 (φ := aux_sym_4184 M) (.inr (.inl (c, i))), fun i j => (aux_sym_7230 g M hM c i j i i).1,
    fun i j k => (aux_sym_7230 g M hM c i j k i).2.1, fun i j k l => (aux_sym_7230 g M hM c i j k l).2.2⟩
theorem aux_lem_3604 (aux_sym_1193 : auxDef_3595) (aux_sym_7230 : aux_sym_8091) (hM : aux_sym_5128 g M) (k : Fin g → ℤ) (c : aux_sym_6975 g → ℕ) : AuxNs1114 M (aux_sym_4578 M k c) := by
  obtain ⟨z, -, hz⟩ := aux_sym_1193 g M k c hM.aux_sym_233 hM.aux_sym_105
  have t : ∀ {b} {F : complexDef_360 g → aux_sym_2711 g → ℂ}, (∀ v, AuxNs790 (F v)) → (∀ d, aux_sym_360 (aux_sym_4184 M) b fun v => aux_sym_3296 M d (F v) v / aux_sym_8380 M v) →
      aux_sym_360 (aux_sym_4184 M) b fun v => aux_sym_4578 M k c (F v) v / aux_sym_8380 M v := fun h1 h2 =>
    (aux_sym_360.aux_sym_39 Finset.univ fun d => (h2 d).aux_sym_828 (z d)).congr fun v aux_sym_6589 => by
      rw [hz _ (h1 v) v (aux_mem_lem_1557 aux_sym_7527 aux_sym_6589), Finset.sum_div]; simp only [mul_div_assoc]
  have J := aux_lem_19788 aux_sym_7527 aux_sym_7230 hM
  exact ⟨aux_lem_19156 aux_sym_7527 hM k c, fun i => t (fun v => aux_lem_2794 aux_sym_7527 M v i) fun d => (J d).aux_sym_7167 i,
    fun i j => t (fun v => aux_lem_10104 aux_sym_7527 v i j) fun d => (J d).aux_sym_4350 i j,
    fun i j k => t (fun v => aux_lem_19817 aux_sym_7527 v i j k) fun d => (J d).aux_sym_725 i j k,
    fun i j k l => t (fun v => aux_lem_24273 aux_sym_7527 v i j k l) fun d => (J d).aux_sym_5151 i j k l⟩

variable {μ : (aux_sym_2711 g → ℂ) → complexDef_360 g → ℂ} (f : AuxNs1027 μ) {v : complexDef_360 g} (aux_sym_6589 : v ∈ aux_sym_6687 g)
include f aux_sym_6589
theorem aux_sym_719 {F : aux_sym_2711 g → ℂ} (hF : AuxNs790 F) (k : Fin g) :
    μ (fun u => F u * aux_sym_10534 M v k u) v = ∑ j, μ (fun u => F u * u j) v * (aux_sym_5487 M v)⁻¹ j k := by
  simp only [mul_comm (μ _ v)]
  rw [← f.aux_sym_39 aux_sym_7527 (aux_mem_lem_1557 aux_sym_7527 aux_sym_6589) _ _ fun j => aux_lem_23421 aux_sym_7527 hF (aux_lem_2488 aux_sym_7527 j)]
  congr 1; funext u
  simp only [aux_sym_10534, vecMul, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring
omit f in
theorem aux_eq_zero_lem_2155 (aux_sym_4847 : auxDef_13114) (hM : aux_sym_5128 g M) (i j : Fin g) : aux_sym_4578 M 0 0 (aux_sym_2416 M v i j) v = 0 := by
  have := (aux_lem_19156 aux_sym_7527 hM 0 0).aux_sym_39 aux_sym_7527 (aux_mem_lem_1557 aux_sym_7527 aux_sym_6589) Finset.univ ![1 / 4, -1 / 4]
    fun r => aux_lem_21116 (M := M) aux_sym_7527 (![Pi.single i 1 + Pi.single j 1, Pi.single i 1 - Pi.single j 1] r) v 2
  simp only [aux_eq_zero_lem_581 aux_sym_7527 aux_sym_4847 hM _ aux_sym_6589, mul_zero, Finset.sum_const_zero] at this
  rw [← this]; congr 1; funext u
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, cons_val_zero, cons_val_succ, aux_sym_9913, sum_eq_lem_410, aux_decl_129, aux_sym_2416, mulVec_add, mulVec_sub,
    dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct, Pi.add_apply, Pi.sub_apply, add_mul, sub_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp [Pi.single_apply, aux_eq_lem_11870 M v i j]; ring
theorem sum_of_complex_lem_31 (aux_sym_4847 : auxDef_13114) (hM : aux_sym_5128 g M) (p : aux_sym_6959 g) {F : aux_sym_2711 g → ℂ} (hF : AuxNs790 F) :
    AuxNs242 v (aux_sym_7814 M p v) (fun u => μ F u / aux_sym_8380 M u) (∑ q : Fin g × Fin g, Real.pi * I * sym (Pi.single p 1) q.1 q.2 *
      (μ (fun u => aux_sym_2416 M v q.1 q.2 u * F u) v / aux_sym_8380 M v)) := by
  have hH := aux_mem_lem_1557 aux_sym_7527 aux_sym_6589
  have e : ∀ u : aux_sym_2711 g, u ⬝ᵥ sym (aux_sym_7814 M p v) *ᵥ u = ∑ q : Fin g × Fin g, sym (Pi.single p 1) q.1 q.2 * aux_sym_2416 M v q.1 q.2 u +
      ∑ q : Fin g × Fin g, sym (Pi.single p 1) q.1 q.2 * aux_sym_260 M v q.1 q.2 := fun u => by
    rw [aux_sym_7814, aux_eq_lem_13595 (by simp [transpose_mul, aux_lem_21318, Matrix.mul_assoc]), ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec u, mulVec_transpose, ← Finset.sum_add_distrib, Fintype.sum_prod_type]
    simp only [dotProduct, mulVec, Finset.mul_sum, aux_sym_2416, aux_sym_10534]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have d : ∀ {μ}, AuxNs1027 μ → ∀ {F}, AuxNs790 F → AuxNs242 v (aux_sym_7814 M p v) (μ F) (Real.pi * I * (∑ q : Fin g × Fin g,
      sym (Pi.single p 1) q.1 q.2 * μ (fun u => aux_sym_2416 M v q.1 q.2 u * F u) v +
      (∑ q : Fin g × Fin g, sym (Pi.single p 1) q.1 q.2 * aux_sym_260 M v q.1 q.2) * μ F v)) := fun f F hF =>
    ⟨f.aux_sym_5420 F hF v hH, by
      have t := fun q : Fin g × Fin g => aux_lem_23421 aux_sym_7527 (aux_lem_10104 (M := M) aux_sym_7527 v q.1 q.2) hF
      rw [f.fld_388 F hF v hH, ← f.aux_sym_39 aux_sym_7527 hH _ _ t, ← f.aux_sym_828 _ F,
        ← f.add' hH (sum_mem_of_complex_finset_lem_16 aux_sym_7527 _ fun q => aux_lem_23421 aux_sym_7527 (of_complex_lem_737 aux_sym_7527 _) (t q)) (aux_lem_23421 aux_sym_7527 (of_complex_lem_737 aux_sym_7527 _) hF)]
      simp only [e, add_mul, Finset.sum_mul _ _ (F _), mul_assoc]⟩
  have h0 : aux_sym_8380 M v ≠ 0 := aux_ne_zero_lem_332 aux_sym_4847 hM aux_sym_6589 0
  refine ((d f hF).aux_decl_448 (d (aux_lem_19156 aux_sym_7527 hM 0 0) (complex_lem_246 aux_sym_7527)) h0).eq ?_
  have z := aux_eq_zero_lem_2155 aux_sym_7527 aux_sym_6589 aux_sym_4847 hM
  simp only [Pi.one_apply, mul_one, z, mul_zero, Finset.sum_const_zero, zero_add, mul_assoc, ← Finset.mul_sum,
    ← mul_div_assoc, ← Finset.sum_div]
  change _ / aux_sym_8380 M v - _ * (_ * (_ * (_ * aux_sym_8380 M v))) / aux_sym_8380 M v = _
  change _ - _ / aux_sym_8380 M v * _ / _ = _
  field_simp; ring
end

end aux_sym_3620.P
