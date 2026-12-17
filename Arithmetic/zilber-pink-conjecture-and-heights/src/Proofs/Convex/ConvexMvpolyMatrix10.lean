import Proofs.Convex.ConvexDerivationMvpoly
import Proofs.MvPolynomial.MvpolyPolyMatrix224
import Proofs.Matrix.MatrixDetLinearMapLe6
import Proofs.Matrix.MatrixDetLinearMapEq20

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_7188.K
open Matrix MvPolynomial W Filter Topology

section
variable {e : ℕ} {R : Type} [CommRing R]
def aux_sym_197 (x : Fin (e + 1) → R) (l : Fin (e + 1) → Fin e → R) : R := (of fun j => (Fin.cons (x j) (l j) : Fin (e + 1) → R)).det
theorem aux_lem_1437 (x : Fin (e + 1) → R) (l : Fin (e + 1) → Fin e → R) (h : ∀ a, l 0 a = 0) :
    aux_sym_197 x l = x 0 * (of fun j => l j.succ).det := by
  rw [aux_sym_197, det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun a _ => by simp [h], add_zero, Fin.val_zero, pow_zero, one_mul]
  rfl
theorem aux_lem_24484 (g : R) (μ : Fin e → R) (x : Fin (e + 1) → R) (l : Fin (e + 1) → Fin e → R) :
    aux_sym_197 (fun j => g * x j) (fun j a => g * l j a + x j * μ a) = g ^ (e + 1) * aux_sym_197 x l := by
  have h : aux_sym_197 (Fin.cons g μ) (Fin.cons 0 (g • (1 : Matrix (Fin e) (Fin e) R))) = g * (g • (1 : Matrix (Fin e) (Fin e) R)).det :=
    aux_lem_1437 _ _ fun _ => rfl
  rw [det_smul, det_one, mul_one, Fintype.card_fin, ← pow_succ'] at h
  rw [← h, mul_comm]
  refine Eq.trans (congrArg det (Matrix.ext fun j a => ?_)) ((det_mul _ _).trans (congrArg _ (det_transpose _)))
  rw [mul_apply, Fin.sum_univ_succ]
  cases a using Fin.cases with
  | zero => exact ((add_eq_left.2 (Finset.sum_eq_zero fun i _ => mul_zero _)).trans (mul_comm _ _)).symm
  | succ a =>
    show g * l j a + x j * μ a = x j * μ a + ∑ i, l j i * (g * (1 : Matrix (Fin e) (Fin e) R) a i)
    simp only [one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
theorem sum_prod_eq_lem_27 {κ : Type} [Fintype κ] (A : Fin (e + 1) → κ → R) (x : κ → R) (l : κ → Fin e → R) :
    aux_sym_197 (fun j => ∑ i, A j i * x i) (fun j a => ∑ i, A j i * l i a) = ∑ J : Fin (e + 1) → κ, (∏ j, A j (J j)) * aux_sym_197 (x ∘ J) (l ∘ J) := by
  classical
  have h := (detRowAlternating (n := Fin (e + 1)) (R := R)).toMultilinearMap.map_sum
    fun j i => A j i • (Fin.cons (x i) (l i) : Fin (e + 1) → R)
  simp only [MultilinearMap.map_smul_univ, smul_eq_mul] at h
  refine Eq.trans (congrArg det (Matrix.ext fun j a => ?_)) h
  cases a using Fin.cases <;> simp
theorem mvpoly_deriv_of_complex_lem {σ : Type} [Fintype σ] {z : ℂ → σ → ℂ} {s : ℂ} {z' : σ → ℂ} (h : ∀ o, HasDerivAt (z · o) (z' o) s)
    (F : MvPolynomial σ ℂ) : HasDerivAt (fun s => eval (z s) F) (∑ o, eval (z s) (pderiv o F) * z' o) s := by
  classical
  induction F using MvPolynomial.induction_on with
  | C r => simpa using hasDerivAt_const s r
  | add p q hp hq => simpa only [map_add, add_mul, Finset.sum_add_distrib] using hp.fun_add hq
  | mul_X p o hp =>
    simp only [map_mul, eval_X]
    refine (hp.fun_mul (h o)).congr_deriv ?_
    simp only [pderiv_mul, map_add, map_mul, eval_X, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    refine congrArg₂ _ (Finset.sum_congr rfl fun _ _ => by ring) ?_
    rw [Finset.sum_eq_single o (fun i _ h => by rw [pderiv_X_of_ne h.symm]; simp) (by simp)]
    simp
end

variable {D : AuxStruct54} {M M' k k' : ℕ} {f g : aux_sym_3583 D.n ℝ → ℂ} {y : aux_sym_3583 D.n ℝ}
theorem aux_lem_7548 (h : D.AuxStruct153 M k f) (e : ∀ y ∈ D.X, g y = f y) : D.AuxStruct153 M k g := by
  refine ⟨aux_sym_10665.P.aux_sym_9876 h.1 e, fun γ hγ y hy => ?_⟩
  rw [e y hy, e _ (aux_sym_10665.P.aux_sym_9938 (aux_sym_298.aux_sym_9507.aux_lem_7335 hγ) hy), h.2 γ hγ y hy]
theorem aux_lem_17543 (c : ℂ) : D.AuxStruct153 M 0 fun _ => c := by
  exact ⟨(aux_sym_10665.P.aux_sym_10006 D).algebraMap_mem c, fun _ _ _ _ => by simp⟩
theorem aux_lem_6664 (h : D.AuxStruct153 M k f) (h' : D.AuxStruct153 M k' g) : D.AuxStruct153 M (k + k') fun y => f y * g y := by
  exact ⟨(aux_sym_10665.P.aux_sym_10006 D).mul_mem h.1 h'.1, fun γ hγ y hy => by simp only [h.2 γ hγ y hy, h'.2 γ hγ y hy]; ring⟩
theorem of_complex_lem_757 (c : ℂ) (h : D.AuxStruct153 M k f) : D.AuxStruct153 M k fun y => c * f y := by
  simpa using aux_lem_6664 (aux_lem_17543 c) h
theorem sum_of_finset_lem_4 {ι : Type} (s : Finset ι) {F : ι → aux_sym_3583 D.n ℝ → ℂ} (h : ∀ i ∈ s, D.AuxStruct153 M k (F i)) : D.AuxStruct153 M k fun y => ∑ i ∈ s, F i y := by
  refine ⟨Finset.sum_fn s F ▸ (aux_sym_10665.P.aux_sym_10006 D).sum_mem fun i hi => (h i hi).1, fun γ hγ y hy => ?_⟩
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => (h i hi).2 γ hγ y hy
theorem of_complex_lem_914 {ι : Type} (s : Finset ι) {F : ι → aux_sym_3583 D.n ℝ → ℂ} {a : ι → ℕ} (h : ∀ i ∈ s, D.AuxStruct153 M (a i) (F i)) :
    D.AuxStruct153 M (∑ i ∈ s, a i) fun y => ∏ i ∈ s, F i y := by
  refine ⟨Finset.prod_fn s F ▸ (aux_sym_10665.P.aux_sym_10006 D).prod_mem fun i hi => (h i hi).1, fun γ hγ y hy => ?_⟩
  simp only [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i hi => (h i hi).2 γ hγ y hy
theorem aux_sym_7250 (h : D.AuxStruct153 M k f) (n : ℕ) : D.AuxStruct153 M (n * k) fun y => f y ^ n := by
  simpa using of_complex_lem_914 (Finset.range n) fun _ _ => h
theorem eval_of_mvpoly_complex_lem {σ : Type} {wt : σ → ℕ} {u : aux_sym_3583 D.n ℝ → σ → ℂ} (h : ∀ o, D.AuxStruct153 M (k * wt o) (u · o)) {P : MvPolynomial σ ℂ} {j : ℕ}
    (hP : IsWeightedHomogeneous wt P j) : D.AuxStruct153 M (k * j) fun y => eval (u y) P := by
  simp only [eval_eq]
  refine sum_of_finset_lem_4 _ fun μ hμ => of_complex_lem_757 _ ?_
  rw [← hP (mem_support_iff.1 hμ), Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  exact of_complex_lem_914 _ fun o _ => by rw [smul_eq_mul, mul_left_comm]; exact aux_sym_7250 (h o) _
theorem aux_lem_14267 (h : D.AuxStruct153 M k f) (d : M ∣ M') : D.AuxStruct153 M' k f := by
  refine ⟨h.1, fun γ hγ => h.2 γ (Subgroup.closure_mono ?_ hγ)⟩
  rintro _ ⟨a, b⟩
  exact ⟨a, fun i j => (Int.natCast_dvd_natCast.2 d).trans (b i j)⟩

variable (D) in
def aux_decl_241 : Subalgebra ℂ (aux_sym_3583 D.n ℝ → ℂ) where
  carrier := {f | D.aux_sym_8435 f}
  mul_mem' := fun ⟨φ, a, b⟩ ⟨φ', a', b'⟩ => ⟨φ * φ', a.mul a', fun y hy => congrArg₂ (· * ·) (b y hy) (b' y hy)⟩
  add_mem' := fun ⟨φ, a, b⟩ ⟨φ', a', b'⟩ => ⟨φ + φ', a.add a', fun y hy => congrArg₂ (· + ·) (b y hy) (b' y hy)⟩
  algebraMap_mem' := fun r => ⟨fun _ => r, differentiableOn_const r, fun _ _ => rfl⟩
theorem eval_of_mvpoly_complex_lem_15 {σ K : Type} [CommRing K] (φ : K →+* ℂ) {u : aux_sym_3583 D.n ℝ → σ → ℂ} (h : ∀ o, D.aux_sym_8435 (u · o)) (P : MvPolynomial σ K) :
    D.aux_sym_8435 fun y => eval₂ φ (u y) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simpa using (show D.aux_sym_8435 fun _ => φ r from (aux_decl_241 D).algebraMap_mem _)
  | add p q hp hq => simp only [eval₂_add]; exact (aux_decl_241 D).add_mem hp hq
  | mul_X p o hp => simp only [eval₂_mul, eval₂_X]; exact (aux_decl_241 D).mul_mem hp (h o)

variable (D) in
structure AuxStruct245 (β : Fin (aux_decl_190 D) → aux_sym_3583 D.n ℂ) (cd : aux_sym_3583 D.n ℝ → Fin (aux_decl_190 D) → ℂ) : Prop where
  bs : AuxStruct50 D β
  op : IsOpen (aux_sym_1797 D β)
  aux_sym_3836 : Convex ℝ (aux_sym_1797 D β)
  cp : ContinuousOn (aux_sym_283 D β) (aux_sym_1797 D β)
  cc : ContinuousOn cd D.X
  co : ∀ y ∈ D.X, ∑ i, cd y i • β i = D.co D.y₀ y
  mem : ∀ v ∈ aux_sym_1797 D β, aux_sym_283 D β v ∈ D.X ∧ cd (aux_sym_283 D β v) = v
  inv : ∀ y ∈ D.X, cd y ∈ aux_sym_1797 D β ∧ aux_sym_283 D β (cd y) = y
variable {β : Fin (aux_decl_190 D) → aux_sym_3583 D.n ℂ} {cd : aux_sym_3583 D.n ℝ → Fin (aux_decl_190 D) → ℂ}
theorem ex (h : complexDef_243) (hβ : AuxStruct50 D β) : ∃ cd, AuxStruct245 D β cd := by
  obtain ⟨-, inj, h1⟩ := h D
  obtain ⟨a, b, -, c, cd, d, e⟩ := h1 β hβ
  refine ⟨cd, hβ, a, b, c, d, e, fun v aux_sym_6589 => ?_, fun y hy => ⟨⟨y, hy, (e y hy).symm⟩, ?_⟩⟩
  · obtain ⟨h2, h3⟩ := Function.invFunOn_pos (f := D.co D.y₀) (s := D.X) aux_sym_6589
    exact ⟨h2, hβ.1.fintypeLinearCombination_injective ((e _ h2).trans h3)⟩
  · rw [aux_sym_283, e y hy]
    exact inj.leftInvOn_invFunOn hy
variable (c : AuxStruct245 D β cd)
include c
theorem AuxStruct245.aux_sym_5811 : D.aux_sym_8435 f ↔ DifferentiableOn ℂ (fun v => f (aux_sym_283 D β v)) (aux_sym_1797 D β) := by
  refine ⟨fun ⟨φ, a, b⟩ => ?_, fun h => ?_⟩
  · refine (a.comp (f := fun v : Fin (aux_decl_190 D) → ℂ => ∑ i, v i • β i) (by fun_prop) fun v aux_sym_6589 => aux_sym_6589).congr fun v aux_sym_6589 => ?_
    rw [b _ (c.mem v aux_sym_6589).1, ← c.co _ (c.mem v aux_sym_6589).1, (c.mem v aux_sym_6589).2]
    rfl
  · obtain ⟨l, e⟩ := (Fintype.linearCombination ℂ β).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 c.bs.1.fintypeLinearCombination_injective)
    have e' : ∀ y ∈ D.X, l (D.co D.y₀ y) = cd y := fun y hy => by
      rw [← c.co y hy]; exact LinearMap.congr_fun e _
    exact ⟨fun ξ => f (aux_sym_283 D β (l ξ)), h.comp l.toContinuousLinearMap.differentiableOn (by
      rintro _ ⟨y, hy, rfl⟩; exact (e' y hy).symm ▸ (c.inv y hy).1), fun y hy => by simp only [e' y hy, (c.inv y hy).2]⟩
theorem AuxStruct245.aux_sym_5420 (h : D.aux_sym_8435 f) : AnalyticOnNhd ℂ (fun v => f (aux_sym_283 D β v)) (aux_sym_1797 D β) := by
  exact fun v aux_sym_6589 => aux_sym_2281.IntegralMatrixNs.aux_sym_5420 (c.aux_sym_5811.1 h) (c.op.mem_nhds aux_sym_6589)
theorem AuxStruct245.aux_decl_22 (h : D.aux_sym_8435 f) : ContinuousOn f D.X := by
  exact ((c.aux_sym_5811.1 h).continuousOn.comp c.cc fun y hy => (c.inv y hy).1).congr fun y hy => congrArg f (c.inv y hy).2.symm
theorem AuxStruct245.complex_deriv_eq_lem_36 (hy : y ∈ D.X) (i : Fin (aux_decl_190 D)) (f : aux_sym_3583 D.n ℝ → ℂ) :
    aux_decl_266 D (β i) f y = deriv (fun s : ℂ => f (aux_sym_283 D β (cd y + s • Pi.single i 1))) 0 := by
  simp [aux_decl_266, aux_sym_283, add_smul, Finset.sum_add_distrib, c.co y hy, Pi.single_apply, ite_smul]
theorem AuxStruct245.aux_sym_8054 (hy : y ∈ D.X) (i : Fin (aux_decl_190 D)) (h : DifferentiableAt ℂ (fun v => f (aux_sym_283 D β v)) (cd y)) :
    HasDerivAt (fun s : ℂ => f (aux_sym_283 D β (cd y + s • Pi.single i 1)))
      (fderiv ℂ (fun v => f (aux_sym_283 D β v)) (cd y) (Pi.single i 1)) 0 := by
  exact h.hasFDerivAt.hasLineDerivAt (Pi.single i 1)
theorem AuxStruct245.aux_decl_204 (h : D.aux_sym_8435 f) (hy : y ∈ D.X) (i : Fin (aux_decl_190 D)) :
    aux_decl_266 D (β i) f y = fderiv ℂ (fun v => f (aux_sym_283 D β v)) (cd y) (Pi.single i 1) := by
  rw [c.complex_deriv_eq_lem_36 hy, (c.aux_sym_8054 hy i (c.aux_sym_5420 h _ (c.inv y hy).1).differentiableAt).deriv]
theorem AuxStruct245.aux_sym_10975 (h : D.aux_sym_8435 f) (hy : y ∈ D.X) (i : Fin (aux_decl_190 D)) :
    HasDerivAt (fun s : ℂ => f (aux_sym_283 D β (cd y + s • Pi.single i 1))) (aux_decl_266 D (β i) f y) 0 := by
  exact c.aux_decl_204 h hy i ▸ c.aux_sym_8054 hy i (c.aux_sym_5420 h _ (c.inv y hy).1).differentiableAt
theorem AuxStruct245.aux_eq_lem_3894 (e : ∀ y ∈ D.X, f y = g y) (hy : y ∈ D.X) (i : Fin (aux_decl_190 D)) : aux_decl_266 D (β i) f y = aux_decl_266 D (β i) g y := by
  rw [c.complex_deriv_eq_lem_36 hy, c.complex_deriv_eq_lem_36 hy]
  refine EventuallyEq.deriv_eq ?_
  have : Tendsto (fun s : ℂ => cd y + s • (Pi.single i 1 : Fin (aux_decl_190 D) → ℂ)) (𝓝 0) (𝓝 (cd y)) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [this.eventually (c.op.mem_nhds (c.inv y hy).1)] with s hs
  exact e _ (c.mem _ hs).1
theorem AuxStruct245.mvpoly_eval_eq_of_complex_lem_17 {σ : Type} [Fintype σ] {u : aux_sym_3583 D.n ℝ → σ → ℂ} (h : ∀ o, D.aux_sym_8435 (u · o)) (P : MvPolynomial σ ℂ) (hy : y ∈ D.X)
    (i : Fin (aux_decl_190 D)) : aux_decl_266 D (β i) (fun x => eval (u x) P) y = ∑ o, eval (u y) (pderiv o P) * aux_decl_266 D (β i) (u · o) y := by
  rw [c.complex_deriv_eq_lem_36 hy, (mvpoly_deriv_of_complex_lem (z := fun s => u (aux_sym_283 D β (cd y + s • Pi.single i 1))) (fun o => c.aux_sym_10975 (h o) hy i) P).deriv,
    zero_smul, add_zero, (c.inv y hy).2]
theorem AuxStruct245.aux_eq_lem_12450 (h : D.aux_sym_8435 f) (h' : D.aux_sym_8435 g) (hy : y ∈ D.X) (i : Fin (aux_decl_190 D)) :
    aux_decl_266 D (β i) (fun x => f x * g x) y = f y * aux_decl_266 D (β i) g y + g y * aux_decl_266 D (β i) f y := by
  rw [c.complex_deriv_eq_lem_36 hy, ((c.aux_sym_10975 h hy i).fun_mul (c.aux_sym_10975 h' hy i)).deriv, zero_smul, add_zero, (c.inv y hy).2]
  ring
theorem AuxStruct245.sum_eq_of_complex_lem_69 {σ : Type} [Fintype σ] {u : aux_sym_3583 D.n ℝ → σ → ℂ} (h : ∀ o, D.aux_sym_8435 (u · o)) (a : σ → ℂ) (hy : y ∈ D.X)
    (i : Fin (aux_decl_190 D)) : aux_decl_266 D (β i) (fun x => ∑ o, a o * u x o) y = ∑ o, a o * aux_decl_266 D (β i) (u · o) y := by
  rw [c.complex_deriv_eq_lem_36 hy, (HasDerivAt.fun_sum fun o _ => (c.aux_sym_10975 (h o) hy i).const_mul (a o)).deriv]
theorem AuxStruct245.aux_lem_8414 (h : D.aux_sym_8435 f) (i : Fin (aux_decl_190 D)) : D.aux_sym_8435 (aux_decl_266 D (β i) f) := by
  refine c.aux_sym_5811.2 ((((c.aux_sym_5420 h).fderiv.differentiableOn).clm_apply (differentiableOn_const (Pi.single i 1))).congr fun v aux_sym_6589 => ?_)
  rw [c.aux_decl_204 h (c.mem v aux_sym_6589).1, (c.mem v aux_sym_6589).2]
theorem AuxStruct245.sum_prod_of_complex_lem_2 {κ : Type} [Fintype κ] {z : aux_sym_3583 D.n ℝ → κ → ℂ} (h : ∀ i, D.aux_sym_8435 (z · i)) (A : Fin (aux_decl_190 D + 1) → κ → ℂ)
    (hy : y ∈ D.X) : aux_decl_357 D β (fun x j => ∑ i, A j i * z x i) y =
      ∑ J : Fin (aux_decl_190 D + 1) → κ, (∏ j, A j (J j)) * aux_decl_357 D β (fun x => z x ∘ J) y := by
  refine Eq.trans ?_ (sum_prod_eq_lem_27 A (z y) fun i a => aux_decl_266 D (β a) (z · i) y)
  simp only [aux_decl_357, aux_sym_197, c.sum_eq_of_complex_lem_69 h _ hy]
theorem AuxStruct245.aux_eq_lem_6319 {s : aux_sym_3583 D.n ℝ → Fin (aux_decl_190 D + 1) → ℂ} (h : ∀ j, D.aux_sym_8435 (s · j)) (hg : D.aux_sym_8435 g) (hy : y ∈ D.X) :
    aux_decl_357 D β (fun x j => g x * s x j) y = g y ^ (aux_decl_190 D + 1) * aux_decl_357 D β s y := by
  refine Eq.trans ?_ (aux_lem_24484 (g y) (fun a => aux_decl_266 D (β a) g y) (s y) fun j a => aux_decl_266 D (β a) (s · j) y)
  simp only [aux_decl_357, aux_sym_197, c.aux_eq_lem_12450 hg (h _) hy]
theorem AuxStruct245.aux_sym_9042 {ι : Type} [Countable ι] (F : ι → aux_sym_3583 D.n ℝ → ℂ) (h : ∀ i, D.aux_sym_8435 (F i)) :
    ∃ y ∈ D.X, ∀ i, F i y = 0 → ∀ x ∈ D.X, F i x = 0 := by
  have := c.op.locallyCompactSpace
  have : Nonempty (aux_sym_1797 D β) := ⟨⟨_, (c.inv _ aux_sym_10665.P.aux_sym_4150).1⟩⟩
  obtain ⟨v, aux_sym_6589⟩ := (dense_iInter_of_isOpen (f := fun i : {i // ¬∀ x ∈ D.X, F i x = 0} => {v : aux_sym_1797 D β | F i (aux_sym_283 D β v) ≠ 0})
    (fun i => isOpen_ne_fun (c.aux_sym_5811.1 (h i)).continuousOn.restrict continuous_const) fun i v => by_contra fun hn => i.2 fun x hx => by
      rw [mem_closure_iff_frequently, not_frequently] at hn
      have h1 : ∀ᶠ w in 𝓝 v.1, F i (aux_sym_283 D β w) = 0 := by
        rw [← c.op.isOpenEmbedding_subtypeVal.map_nhds_eq]
        exact hn.mono fun w hw => not_not.1 hw
      rw [← (c.inv x hx).2]
      exact (c.aux_sym_5420 (h i)).eqOn_zero_of_preconnected_of_eventuallyEq_zero c.aux_sym_3836.isPreconnected v.2 h1 (c.inv x hx).1).nonempty
  exact ⟨_, (c.mem _ v.2).1, fun i h0 => by_contra fun hn => Set.mem_iInter.1 aux_sym_6589 ⟨i, hn⟩ h0⟩
theorem AuxStruct245.aux_sym_10829 (h : D.aux_sym_8435 f) (h' : D.aux_sym_8435 g) (e : ∀ y ∈ D.X, f y * g y = 0) : (∀ y ∈ D.X, f y = 0) ∨ ∀ y ∈ D.X, g y = 0 := by
  obtain ⟨y, hy, h1⟩ := c.aux_sym_9042 (fun b : Bool => cond b f g) fun b => by cases b <;> assumption
  exact (mul_eq_zero.1 (e y hy)).imp (h1 true) (h1 false)
theorem AuxStruct245.aux_sym_10448 {r w Δ : ℕ} {z : aux_sym_3583 D.n ℝ → Fin r → ℂ} (E : AuxNs79 D M w z Δ) (M0 : 0 < M') (aux_sym_5270 : 0 < k) {σ : Type} {wt : σ → ℕ}
    {u : aux_sym_3583 D.n ℝ → σ → ℂ} (h : ∀ o, D.AuxStruct153 M' (k * wt o) (u · o)) {Q Q' : ℕ} {S : Set _} (hS : AuxNs2084 D M' Q' S) (hQ : k * Q ≤ Q')
    {B : ℝ} (hB : ∀ y ∈ S, ∃ l : ℂ, l ≠ 0 ∧ ∀ i, aux_sym_1830 B (l ^ wt i * u y i)) {Δ' : ℕ} (hΔ : Δ * M' ^ D.n ^ 2 * k ^ aux_decl_190 D ≤ Δ') :
    aux_sym_10453 D.X wt u (aux_decl_190 D) Δ' Q B := by
  refine ⟨fun j j' P P' a b e => c.aux_sym_10829 (eval_of_mvpoly_complex_lem h a).1.1 (eval_of_mvpoly_complex_lem h b).1.1 fun y hy => (map_mul _ _ _).symm.trans (e y hy),
    fun j n P a b => (E.dim M' _ n _ M0 (fun i => eval_of_mvpoly_complex_lem h (a i)) b).trans (le_trans ?_ (Nat.mul_le_mul_right _ hΔ)),
    S, hS.1, hB, fun j hj P a => hS.2 _ ((Nat.mul_le_mul_left k hj).trans hQ) _ (eval_of_mvpoly_complex_lem h a)⟩
  rw [mul_assoc _ (k ^ _), ← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by rw [mul_add]; omega) _)

end aux_sym_6671.aux_sym_7188.K
