import Proofs.Convex.ConvexMvpolyMatrixNeZero
import Proofs.Matrix.MatrixDetSubmoduleEq48
import Proofs.Matrix.MatrixSubmoduleLinearMapEq38

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.Sc
open Matrix Complex aux_sym_6671 aux_sym_6671.L AuxNs1671.S AuxNs1671.AuxNs30 Set Filter Topology
open aux_sym_2832 (aux_sym_2758 aux_sym_267)
variable {n : ℕ} {D : aux_sym_2482 n} {μ₀ μ : aux_sym_3583 n ℂ} {k k' : ℕ} {χ χ' : aux_sym_3583 n ℚ} {f f' : aux_sym_2504 D μ₀ → ℂ} {F : aux_sym_3583 n ℂ → ℂ} {b : aux_sym_5046 n ℝ}
variable (D μ₀) in
def aux_sym_10449 : Subalgebra ℂ (aux_sym_5046 n ℝ → ℂ) where
  carrier := {φ | ∃ (C : ℝ) (N : ℕ), ∀ a, auxDef_4889 D μ₀ a → ‖φ a‖ ≤ C * aux_decl_53 a ^ N}
  mul_mem' := fun ⟨C, N, h⟩ ⟨C', N', h'⟩ => ⟨C * C', N + N', fun a u => ((norm_mul_le _ _).trans
    (mul_le_mul (h a u) (h' a u) (norm_nonneg _) ((norm_nonneg _).trans (h a u)))).trans_eq (by ring)⟩
  add_mem' := fun ⟨C, N, h⟩ ⟨C', N', h'⟩ => ⟨|C| + |C'|, N + N', fun a u => by
    have k : ∀ (C : ℝ) (j : ℕ), j ≤ N + N' → C * aux_decl_53 a ^ j ≤ |C| * aux_decl_53 a ^ (N + N') := fun C j l =>
      mul_le_mul (le_abs_self C) (pow_le_pow_right₀ (aux_le_lem_4498 a) l) (pow_nonneg (zero_le_one.trans (aux_le_lem_4498 a)) _) (abs_nonneg C)
    exact (norm_add_le _ _).trans ((add_le_add ((h a u).trans (k C N (by omega))) ((h' a u).trans (k C' N' (by omega)))).trans_eq
      (add_mul _ _ _).symm)⟩
  algebraMap_mem' := fun c => ⟨‖c‖, 0, fun _ _ => by simp⟩
theorem mk (h : aux_sym_4509 D μ₀ k χ f) (g : ∀ μ B, AuxNs564 D μ₀ μ B → (fun a => f (AuxNs30.aux_sym_192 (aux_sym_267 a) B)) ∈ aux_sym_10449 D μ₀) : MatrixDetComplexStruct D μ₀ k χ f :=
  ⟨h.holo, fun μ B u => h.wt B ⟨μ, u⟩, fun s v μ B u => h.index s v B ⟨μ, u⟩, g⟩
theorem aux_lem_502 (h : MatrixDetComplexStruct D μ₀ k χ f) (h' : MatrixDetComplexStruct D μ₀ k' χ' f') : MatrixDetComplexStruct D μ₀ (k + k') (χ + χ') (f * f') :=
  mk ((aux_lem_11445 h).mul (aux_lem_11445 h')) fun μ B u => (aux_sym_10449 D μ₀).mul_mem (h.aux_sym_6938 μ B u) (h'.aux_sym_6938 μ B u)
theorem of_complex_lem_81 (z : ℂ) : MatrixDetComplexStruct D μ₀ 0 0 fun _ => z := mk (aux_sym_4509.c z) fun _ _ _ => (aux_sym_10449 D μ₀).algebraMap_mem z
theorem aux_lem_25556 (h : MatrixDetComplexStruct D μ₀ k χ f) (h' : MatrixDetComplexStruct D μ₀ k χ f') : MatrixDetComplexStruct D μ₀ k χ (f + f') :=
  ⟨h.holo.add h'.holo, fun μ B u g v => (add_mul _ _ _).trans (congrArg₂ (· + ·) (h.wt μ B u g v) (h'.wt μ B u g v)),
    fun s v μ B u => (congrArg₂ (· + ·) (h.index s v μ B u) (h'.index s v μ B u)).trans (mul_add _ _ _).symm,
    fun μ B u => (aux_sym_10449 D μ₀).add_mem (h.aux_sym_6938 μ B u) (h'.aux_sym_6938 μ B u)⟩
variable (D μ₀) in
def aux_sym_4898 (k : ℕ) : Submodule ℂ (aux_sym_2504 D μ₀ → ℂ) := Submodule.span ℂ {f | ∃ χ, MatrixDetComplexStruct D μ₀ k χ f}
theorem aux_mem_lem_992 (h : MatrixDetComplexStruct D μ₀ k χ f) : f ∈ aux_sym_4898 D μ₀ k := Submodule.subset_span ⟨χ, h⟩
theorem aux_lem_7538 (T : (aux_sym_2504 D μ₀ → ℂ) →ₗ[ℂ] aux_sym_2504 D μ₀ → ℂ) (t : ∀ χ f, MatrixDetComplexStruct D μ₀ k χ f → T f ∈ aux_sym_4898 D μ₀ k') (h : f ∈ aux_sym_4898 D μ₀ k) :
    T f ∈ aux_sym_4898 D μ₀ k' := (Submodule.span_le (p := (aux_sym_4898 D μ₀ k').comap T)).2 (fun f u => u.elim fun χ => t χ f) h
theorem aux_lem_14446 (h : f ∈ aux_sym_4898 D μ₀ k) (h' : f' ∈ aux_sym_4898 D μ₀ k') : f * f' ∈ aux_sym_4898 D μ₀ (k + k') :=
  aux_lem_7538 (LinearMap.mulRight ℂ f') (fun _ f u => aux_lem_7538 (LinearMap.mulLeft ℂ f) (fun _ _ v => aux_mem_lem_992 (aux_lem_502 u v)) h') h
theorem aux_mem_lem_936 (h : f ∈ aux_sym_4898 D μ₀ k) (q : ℕ) : f ^ q ∈ aux_sym_4898 D μ₀ (k * q) := by
  induction q with
  | zero => exact aux_mem_lem_992 (of_complex_lem_81 1)
  | succ q ih => rw [pow_succ]; exact aux_lem_14446 ih h
theorem complex_finset_eq_lem_7 (h : f ∈ aux_sym_4898 D μ₀ k) : ∃ (s : Finset (aux_sym_3583 n ℚ)) (g : aux_sym_3583 n ℚ → aux_sym_2504 D μ₀ → ℂ),
    (∀ χ ∈ s, MatrixDetComplexStruct D μ₀ k χ (g χ)) ∧ f = ∑ χ ∈ s, g χ := by
  classical
  induction h using Submodule.span_induction with
  | mem F h => exact h.elim fun χ' u => ⟨{χ'}, fun _ => F, by simpa using u, by simp⟩
  | zero => exact ⟨∅, 0, by simp, by simp⟩
  | smul z F _ h =>
    obtain ⟨s, f, p, rfl⟩ := h
    exact ⟨s, fun χ => z • f χ, fun χ u => by
      have := aux_lem_502 (of_complex_lem_81 z) (p χ u)
      rw [zero_add, zero_add] at this
      exact this, Finset.smul_sum⟩
  | add F F' _ _ h h' =>
    obtain ⟨s, f, p, rfl⟩ := h
    obtain ⟨s', f', p', rfl⟩ := h'
    refine ⟨s ∪ s', fun χ => (if χ ∈ s then f χ else 0) + if χ ∈ s' then f' χ else 0, fun χ u => ?_, by
      simp [Finset.sum_add_distrib]⟩
    by_cases v : χ ∈ s <;> by_cases v' : χ ∈ s' <;> simp only [v, v', if_true, if_false, add_zero, zero_add]
    exacts [aux_lem_25556 (p χ v) (p' χ v'), p χ v, p' χ v', ((Finset.mem_union.1 u).elim v v').elim]
variable (D μ₀) in
def aux_sym_5734 : Subalgebra ℂ (aux_sym_3583 n ℂ → ℂ) where
  carrier := {F | ∃ f ∈ aux_sym_4898 D μ₀ 0, ∀ μ B, AuxNs564 D μ₀ μ B → f B = F μ}
  mul_mem' := fun ⟨_, a, h⟩ ⟨_, a', h'⟩ => ⟨_, (aux_lem_14446 a a' :), fun μ B u => congrArg₂ (· * ·) (h μ B u) (h' μ B u)⟩
  add_mem' := fun ⟨_, a, h⟩ ⟨_, a', h'⟩ => ⟨_, add_mem a a', fun μ B u => congrArg₂ (· + ·) (h μ B u) (h' μ B u)⟩
  algebraMap_mem' := fun c => ⟨_, aux_mem_lem_992 (of_complex_lem_81 c), fun _ _ _ => rfl⟩
theorem aux_lem_30635 (h : MatrixDetComplexStruct D μ₀ k χ f) : MatrixDetComplexStruct D.aux_decl_417 μ₀ k χ f := ⟨h.1, h.2, h.3, h.4⟩
theorem aux_mem_lem_1009 (h : F ∈ aux_sym_5734 D μ₀) : F ∈ aux_sym_4913 D.aux_decl_417 μ₀ := by
  obtain ⟨f, a, h⟩ := h
  obtain ⟨s, g, p, rfl⟩ := complex_finset_eq_lem_7 a
  exact ⟨0, s, g, fun χ o => ⟨aux_lem_30635 (p χ o), fun _ _ x v => by
    rw [(Submodule.mem_bot _).1 v, dotProduct_zero, dotProduct_zero]⟩, fun μ B u => Eq.congr_left ((h μ B u).symm.trans (Finset.sum_apply _ _ _))⟩
theorem complex_analytic_of_eventually_lem_2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ν : E → aux_sym_3583 n ℂ} {L : E → aux_sym_2504 D μ₀} {v : E} (h : F ∈ aux_sym_5734 D μ₀)
    (a : AnalyticAt ℂ L v) (e : ∀ᶠ w in 𝓝 v, AuxNs564 D μ₀ (ν w) (L w)) : AnalyticAt ℂ (fun w => F (ν w)) v := by
  obtain ⟨f, m, h⟩ := h
  obtain ⟨s, g, p, rfl⟩ := complex_finset_eq_lem_7 m
  refine AnalyticAt.congr (f := fun w => ∑ χ ∈ s, g χ (L w)) (Finset.analyticAt_fun_sum s fun χ t => analyticWithinAt_univ.1 ?_)
    (e.mono fun w t => (Finset.sum_apply _ _ _).symm.trans (h _ _ t))
  exact (((p χ t).holo _ ⟨_, e.self_of_nhds⟩).comp (s := {w | AuxNs564 D μ₀ (ν w) (L w)}) a.analyticWithinAt
    fun w t => ⟨_, t⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds e)
variable (c : AuxStruct232 D μ₀)
include c
theorem aux_eq_lem_4603 (h : f ∈ aux_sym_4898 D μ₀ 0) : ∃ F ∈ aux_sym_5734 D μ₀, ∀ μ B, AuxNs564 D μ₀ μ B → f B = F μ := by
  choose! B₁ h₁ using c.ex
  have k : ∀ μ B, AuxNs564 D μ₀ μ B → f B = f (B₁ μ) := fun μ B u => by
    obtain ⟨s, g, p, rfl⟩ := complex_finset_eq_lem_7 h
    obtain ⟨t, d, rfl⟩ := c.two μ _ _ (h₁ μ u.1) u
    rw [Finset.sum_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun χ v => (mul_one _).symm.trans ((p χ v).wt μ _ (h₁ μ u.1) t d)
  exact ⟨_, ⟨f, h, k⟩, k⟩
theorem aux_lem_8480 (u : auxDef_4889 D μ₀ b) (h : MatrixDetComplexStruct D μ₀ k χ f) : MatrixDetComplexStruct D μ₀ k χ (f ∘ AuxNs30.aux_sym_192 (aux_sym_267 b)) :=
  mk ⟨(aux_lem_11445 h).holo.comp (fun B _ => (analytic_of_complex_lem_5 _ B).analyticWithinAt) fun _ => aux_mem_lem_1343 u,
    fun B m g d => (congrArg (f · * _) (eq_of_complex_lem_928 _)).trans ((aux_lem_11445 h).wt _ (aux_mem_lem_1343 u m) g d), fun s v B m =>
      (congrArg f (by rw [AuxNs30.aux_lem_29333, AuxNs30.aux_lem_29333, eq_of_complex_lem_772 u v])).trans ((aux_lem_11445 h).index s v _ (aux_mem_lem_1343 u m))⟩ fun μ B m => by
    obtain ⟨C, N, g⟩ := h.aux_sym_6938 μ B m
    refine ⟨|C| * aux_decl_53 b ^ N, N, fun a w => ?_⟩
    show ‖f (AuxNs30.aux_sym_192 (aux_sym_267 b) (AuxNs30.aux_sym_192 (aux_sym_267 a) B))‖ ≤ _
    rw [AuxNs30.aux_lem_29333, ← aux_eq_lem_698, mul_assoc, ← mul_pow, mul_comm (aux_decl_53 b)]
    have p := zero_le_one.trans (aux_le_lem_4498 (a * b))
    exact (g _ (c.grp a b w u).1).trans (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ p (aux_sym_10792 a b) N) (pow_nonneg p N) (abs_nonneg C))
theorem complex_mem_of_subgroup_lem_2 {Γ : Subgroup (aux_sym_5527 n)} (A : AuxNs326 D μ₀ Γ) {γ} (u : γ ∈ Γ) (h : F ∈ aux_sym_5734 D μ₀) :
    (fun μ => F (aux_sym_7426 ℂ γ *ᵥ μ)) ∈ aux_sym_5734 D μ₀ := by
  obtain ⟨f, m, h⟩ := h
  have a : auxDef_4889 D μ₀ (aux_sym_7426 ℝ γ⁻¹) := A.1 _ (inv_mem u)
  refine ⟨_, aux_lem_7538 (LinearMap.funLeft ℂ ℂ (AuxNs30.aux_sym_192 (aux_sym_267 (aux_sym_7426 ℝ γ⁻¹)))) (fun _ _ v => aux_mem_lem_992 (aux_lem_8480 c a v)) m, fun μ B v => h (aux_sym_7426 ℂ γ *ᵥ μ)
    (AuxNs30.aux_sym_192 (aux_sym_267 (aux_sym_7426 ℝ γ⁻¹)) B) (of_det_complex_lem (aux_lem_10617 a.2.1) (det_ne_zero_lem_56 a) (complex_eq_lem_336 γ ▸ aux_mem_lem_2098 (A.1 γ u) v.1) ?_)⟩
  rwa [complex_eq_lem_336, mulVec_mulVec, (aux_eq_lem_10532 (R := ℂ) γ).2, one_mulVec]
variable {σ : MvPolynomial (Fin n × Fin (aux_sym_3558 D μ₀)) ℂ} {q : ℕ}
omit c in
def aux_sym_2167 (σ : MvPolynomial (Fin n × Fin (aux_sym_3558 D μ₀)) ℂ) (B : aux_sym_2504 D μ₀) : ℂ := MvPolynomial.eval (fun p => B p.1 p.2) σ
theorem eq_of_complex_lem_248 (d : ∀ μ B, AuxNs564 D μ₀ μ B → aux_sym_2167 σ B ≠ 0) {s} (u : s ∈ G D ℂ 2) {B} (m : AuxNs564 D μ₀ μ B) :
    aux_sym_2167 σ (AuxNs30.aux_sym_192 (aux_sym_344 D s) B) = aux_sym_2167 σ B := by
  obtain ⟨p, e⟩ : ∃ p : Polynomial ℂ, ∀ t, p.eval t = aux_sym_2167 σ (AuxNs30.aux_sym_192 (aux_sym_344 D (t • s)) B) :=
    ⟨σ.eval₂ Polynomial.C fun i => .C (B i.1 i.2) + .X * .C (AuxNs30.aux_sym_192 (ad D.L ℂ s) B i.1 i.2), fun t => by
      rw [MvPolynomial.polynomial_eval_eval₂, show (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℂ from
        RingHom.ext fun _ => Polynomial.eval_C]
      refine congrArg (fun x => MvPolynomial.eval x σ) (funext fun i => ?_)
      simp [AuxNs30.aux_sym_192, aux_sym_344, aux_sym_8511, transpose_add, Matrix.add_mul, mul_comm t]⟩
  have := Polynomial.eq_C_of_degree_le_zero (p := p) (not_lt.1 fun l => (exists_root l).elim fun t r =>
    d _ _ (c.of_complex_lem_632 ((G D ℂ 2).smul_mem t u) m) ((e t).symm.trans r))
  have e1 := e 1
  have e0 := e 0
  rw [this, Polynomial.eval_C] at e1 e0
  rw [one_smul] at e1
  rw [← e1, e0, zero_smul, aux_eq_lem_10280, AuxNs30.aux_sym_1759]
theorem mem_of_det_lem_2 (d1 : ∀ B g, aux_sym_2167 σ (aux_sym_9945 B g) = g.det ^ q * aux_sym_2167 σ B) (d : ∀ μ B, AuxNs564 D μ₀ μ B → aux_sym_2167 σ B ≠ 0) (h : f ∈ aux_sym_4898 D μ₀ k) :
    f ^ q * aux_sym_2167 σ ^ k ∈ aux_sym_4898 D μ₀ 0 := by
  refine aux_lem_7538 (LinearMap.mulRight ℂ (aux_sym_2167 σ ^ k)) (fun χ f h => aux_mem_lem_992 (χ := χ) (mk ⟨h.holo.mul fun B _ => (AnalyticAt.pow ?_ k).analyticWithinAt,
    fun B m g z => ?_, fun s v B ⟨μ, m⟩ => ?_⟩ fun μ B m => (aux_sym_10449 D μ₀).mul_mem (h.aux_sym_6938 μ B m) (pow_mem (aux_sym_911 (R := aux_sym_10449 D μ₀)
      (a := fun a (p : Fin n × Fin (aux_sym_3558 D μ₀)) => AuxNs30.aux_sym_192 (aux_sym_267 a) B p.1 p.2) (fun i => ?_) σ) k))) (aux_mem_lem_936 h q)
  · exact AnalyticAt.comp (g := fun x => MvPolynomial.eval x σ) (f := fun (B : aux_sym_2504 D μ₀) p => B p.1 p.2)
      (AnalyticOnNhd.eval_mvPolynomial σ _ (mem_univ _)) (AnalyticAt.pi fun i => aux_lem_11905 B i.1 i.2)
  · show f _ * aux_sym_2167 σ _ ^ k * _ = f B * aux_sym_2167 σ B ^ k
    rw [d1, ← (aux_lem_11445 h).wt B m g z]; ring
  · show f _ * aux_sym_2167 σ _ ^ k = _ * (f B * aux_sym_2167 σ B ^ k)
    rw [eq_of_complex_lem_248 c d v m, (aux_lem_11445 h).index s v B ⟨μ, m⟩, mul_assoc]
  · have : (fun a : aux_sym_5046 n ℝ => AuxNs30.aux_sym_192 (aux_sym_267 a) B i.1 i.2) = ∑ j, fun a : aux_sym_5046 n ℝ => (a j i.1 : ℂ) * B j i.2 := funext fun a => by
      rw [Finset.sum_apply]; rfl
    refine this ▸ sum_mem fun j _ => (aux_sym_10449 D μ₀).mul_mem (x := fun a => (a j i.1 : ℂ)) (y := algebraMap ℂ _ (B j i.2))
      ⟨1, 1, fun a _ => ?_⟩ ((aux_sym_10449 D μ₀).algebraMap_mem _)
    simpa using aux_sym_7684 a j i.1
open AuxNs383.aux_sym_5238 (aux_sym_9434)
variable {Γ Λ : Subgroup (aux_sym_5527 n)} {A W : Set (aux_sym_3583 n ℂ)}
omit c in
theorem aux_lem_15898 (a : AuxNs326 D μ₀ Γ) (h : aux_sym_744 D W) : aux_sym_744 D (aux_sym_6407 Γ W) := fun s u _ ⟨γ, v, p, w, e⟩ => ⟨γ, v, _, h s u p w, by
  rw [e, mulVec_mulVec, mulVec_mulVec, ← complex_eq_lem_336]
  exact congrArg (· *ᵥ p) (eq_of_complex_lem_772 (a.1 γ v) (complex_mem_lem_27 u)).symm⟩
omit c in
theorem aux_lem_26485 (m : μ ∈ aux_sym_94 D μ₀) {s} (u : s ∈ G D ℂ 2) : (1 + ad D.L ℂ s) *ᵥ μ = μ + s := by
  obtain ⟨J, v, t, a, b, c, (rfl : μ = aux_sym_6220 D J v t)⟩ := connectedComponentIn_subset _ _ m
  rw [complex_eq_lem_473 c u, complex_eq_lem_722 a b c, complex_eq_lem_722 a b (add_mem u c)]
  abel
theorem aux_sym_18 (d1 : ∀ B g, aux_sym_2167 σ (aux_sym_9945 B g) = g.det ^ q * aux_sym_2167 σ B)
    (d : ∀ μ B, AuxNs564 D μ₀ μ B → aux_sym_2167 σ B ≠ 0) {s : Finset (aux_sym_3583 n ℚ)} {f : aux_sym_3583 n ℚ → aux_sym_2504 D μ₀ → ℂ} (h : ∀ χ ∈ s, AuxNs2025 D μ₀ Γ k χ (f χ)) :
    ∃ ψ ∈ aux_sym_5734 D μ₀, ∀ μ B, AuxNs564 D μ₀ μ B → ψ μ = (∑ χ ∈ s, f χ B) ^ q * aux_sym_2167 σ B ^ k :=
  (aux_eq_lem_4603 c (mem_of_det_lem_2 c d1 d (sum_mem fun χ u => aux_mem_lem_992 (aux_lem_31840 (h χ u))))).imp fun _ u =>
    ⟨u.1, fun μ B v => by rw [← u.2 μ B v, Pi.mul_apply, Pi.pow_apply, Pi.pow_apply, Finset.sum_apply]⟩
theorem gen (aux_sym_4045 : auxDef_6583) (aux_sym_6886 : auxDef_8653) (h₀ : μ₀ ∈ aux_sym_8060 D) {G : aux_sym_298.AuxStruct92} {ν : aux_sym_298.complexDef_360 G → aux_sym_3583 n ℂ} (k : aux_sym_7290 D μ₀ Γ A (aux_sym_5734 D μ₀) ν) (aux_sym_1524 : auxDef_11238)
    (q0 : 0 < q) (d1 : ∀ B g, aux_sym_2167 σ (aux_sym_9945 B g) = g.det ^ q * aux_sym_2167 σ B)
    (d : ∀ μ B, AuxNs564 D μ₀ μ B → aux_sym_2167 σ B ≠ 0) (ne : A.Nonempty) (us : aux_sym_744 D A) (a : AuxNs326 D μ₀ Λ) :
    aux_sym_9078.F.auxDef_14139 (aux_sym_94 D μ₀) (aux_sym_4531 D μ₀ Λ) (aux_sym_2832.aux_decl_443 (Eqv D Λ) A) := by
  obtain ⟨Λ', le, a', -⟩ := (aux_sym_1524 n D μ₀ h₀).2.2 Λ Γ a k.ar
  have aux_sym_1771 := up (fun _ u _ => complex_mem_of_subgroup_lem_2 c a u) a a' (le.trans inf_le_left) 
    (aux_decl_44 (fun _ u _ => complex_mem_of_subgroup_lem_2 c k.ar u) aux_sym_4045 aux_sym_6886 h₀ k a' (le.trans inf_le_right))
  have z : ∀ Y, aux_sym_9078.F.aux_sym_223 (aux_sym_94 D μ₀) (aux_sym_4531 D μ₀ Λ) Y → ¬ aux_sym_2832.aux_decl_443 (Eqv D Λ) A ⊆ Y →
      ∃ ψ ∈ aux_sym_5734 D μ₀, (∃ v ∈ G.X, ψ (ν v) ≠ 0) ∧ ∀ p ∈ Y, ψ p = 0 := fun Y y u => by
    obtain ⟨_, ⟨p, w, r⟩, u⟩ := not_subset.1 u
    obtain ⟨F, ⟨j, s, f, f1, aux_sym_1305⟩, f2, aux_sym_2616⟩ := (aux_sym_9434.1 y).2 p (k.im.2.2 w) fun i => u ((c.aux_decl_443 a y).le ⟨p, i, r⟩)
    obtain ⟨ψ, p1, p2⟩ := aux_sym_18 c d1 d fun χ i => (f1 χ i).1
    replace p2 : ∀ μ ∈ aux_sym_94 D μ₀, ψ μ = 0 ↔ F μ = 0 := fun μ m => by
      obtain ⟨B, b⟩ := c.ex μ m
      simp [p2 μ B b, aux_sym_1305 μ B b, d μ B b, q0.ne']
    obtain ⟨v, i, rfl⟩ := k.im.2.1.ge w
    exact ⟨ψ, p1, ⟨v, i, mt (p2 _ (k.im.2.2 w)).1 f2⟩, fun p i => (p2 p ((aux_sym_9434.1 y).1 i)).2 (aux_sym_2616 p i)⟩
  rw [aux_eq_lem_139 us] at z ⊢
  refine ⟨(c.aux_lem_15976 a _).2 ⟨((aux_sym_6886 n D.aux_decl_417 μ₀ h₀ Λ a).1 _).2 ⟨aux_sym_9434.2 ⟨fun _ ⟨γ, u, p, w, e⟩ => e ▸ complex_mem_lem_17 a u (k.im.2.2 w), fun q m y =>
    (aux_sym_1771 q m y).imp fun F u => ⟨aux_mem_lem_1009 u.1, u.2⟩⟩, (aux_eq_lem_139 aux_lem_12649).trans aux_eq_lem_6028⟩, (aux_eq_lem_139 (aux_lem_15898 a us)).trans aux_eq_lem_6028⟩, ne.mono aux_subset_lem_210,
      fun Y Z y y' u => by_contra fun t => ?_⟩
  obtain ⟨ψ, p1, p2, aux_sym_838⟩ := z Y y fun i => t (.inl i)
  obtain ⟨ψ', p1', p2', h_step_9620⟩ := z Z y' fun i => t (.inr i)
  obtain ⟨v, i, j⟩ := aux_sym_105 G.op k.im.1.isPreconnected (k.aux_sym_5420 ψ p1) (k.aux_sym_5420 ψ' p1') p2 p2'
  exact j (mul_eq_zero.2 ((u (aux_subset_lem_210 (k.im.2.1.le ⟨v, i, rfl⟩))).imp (aux_sym_838 _) (h_step_9620 _)))
end AuxNs1671.Sc
