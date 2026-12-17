import Proofs.Matrix.MatrixSubmoduleLinearMap63
import Proofs.MvPolynomial.MvpolyPolyMatrixEq81
import Proofs.Matrix.MatrixDetTraceDefs7
import Proofs.Valuation.ValuationPadicMatrix

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5162.Q
open Matrix Complex aux_sym_6671.aux_sym_4504 aux_sym_6671.aux_sym_4504.aux_sym_6424 aux_sym_6671.aux_sym_4504.K aux_sym_6671.L Filter Topology
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38)
variable {D : AuxStruct54} {s : AuxStruct242} {E E' : aux_sym_2504 s D} {S : Matrix (Fin D.n) (Fin s.s.N) ℂ} {q : aux_sym_5046 s.s.N ℂ} {x y : aux_sym_3583 D.n ℝ}
  {Z : aux_sym_3583 s.s.N ℂ} {Λ : aux_sym_5566.AuxStruct24 s.l}

theorem aux_eq_lem_10596 (Z : aux_sym_3583 s.s.N ℂ) : ex s.H Z = aux_sym_7377 (ad s.H.L ℂ Z) := by rw [ex, Ring.inverse_eq_inv', aux_sym_7377]
theorem aux_lem_8271 (h : ad s.H.L ℂ Z ^ 3 = 0) : aux_sym_10576 s.H.L (ex s.H Z) ∧ ex s.H Z * ex s.H (-Z) = 1 := by
  rw [aux_eq_lem_10596, aux_eq_lem_10596, aux_eq_lem_14178]; exact ⟨complex_lem_91 h, aux_eq_lem_1726 h⟩
theorem complex_eq_zero_lem_43 (h : AuxNs1402 s.H s.μ Λ Z) : ad s.H.L ℂ Z ^ 3 = 0 := (pow_three _).trans ((aux_sym_1573 s).aux_sym_9805 h h h)
theorem aux_sym_8712 (h : ad s.H.L ℂ Z ^ 3 = 0) (z : ℂ) : ad s.H.L ℂ (z • Z) ^ 3 = 0 := by rw [aux_sym_8511, smul_pow, h, smul_zero]
theorem of_complex_lem_916 (h : AuxNs1402 s.H s.μ Λ Z) (z : ℂ) : AuxNs1402 s.H s.μ Λ (z • Z) := fun i e => h i (right_ne_zero_of_mul e)
theorem aux_lem_8932 (h : AuxNs1402 s.H s.μ Λ Z) : AuxNs1402 s.H s.μ ⊤ Z := fun i e => ⟨(h i e).1, trivial⟩
theorem aux_sym_8114 : ex s.H (0 : aux_sym_3583 s.s.N ℂ) = 1 := by simp [ex, aux_eq_zero_lem_1359]
theorem aux_iff_lem_1267 : AuxNs30 s (ex s.H (-Z) * E) 0 x ↔ AuxNs30 s E Z x := by rw [AuxNs30, neg_zero, aux_sym_8114, Matrix.one_mul, AuxNs30]
theorem aux_sym_1498 : AuxNs30 s E 0 y ↔ y ∈ D.X ∧ (∃ S, aux_sym_4509 E S) ∧ aux_sym_10408 s.H.L (aux_sym_65 s) (aux_sym_65 s - E *ᵥ aux_sym_135 y) := by
  rw [AuxNs30, neg_zero, aux_sym_8114, Matrix.one_mul]; exact and_congr_right aux_iff_lem_1463
theorem aux_eq_lem_4642 (a : AuxNs30 s E Z x) (b : AuxNs30 s E Z y) : x = y := by
  obtain ⟨m, ⟨S, h⟩, u⟩ := aux_sym_1498.1 (aux_iff_lem_1267.2 a)
  obtain ⟨k, -, v⟩ := aux_sym_1498.1 (aux_iff_lem_1267.2 b)
  have := congrArg (S *ᵥ ·) ((v.aux_sym_1626 complex_eq_lem_664.1 (h.aux_sym_3044 k) _).1 (v.aux_sym_60 u))
  simp only [← (h.eq_of_complex_lem_627 _ _).1, sub_sub_sub_cancel_left] at this
  rw [mulVec_sub S, h.aux_sym_3644 m, h.aux_sym_3644 k, show aux_sym_135 x - aux_sym_135 y = aux_sym_135 (x - y) from funext fun _ => (ofReal_sub _ _).symm] at this
  exact sub_eq_zero.1 (aux_eq_zero_lem_1588 (aux_sym_10408.wt (aux_lem_30361 (connectedComponentIn_subset _ _ k)) this))
theorem aux_lem_1256 (p : AuxNs30 s E 0 y) (a : Lie.AuxNs120 s.H.L q) (f : AuxNs6441 s.H s.μ q) : AuxNs30 s (q * E) 0 y := by
  obtain ⟨m, ⟨S, h⟩, u⟩ := aux_sym_1498.1 p
  obtain ⟨q', e⟩ := a.1.exists_right_inv
  have k := (aux_lem_23147 a.2 e).1 f
  refine aux_sym_1498.2 ⟨m, ⟨_, h.aux_decl_416 a.2 e⟩, ?_⟩
  simpa only [mulVec_sub, sub_add_sub_cancel, mulVec_mulVec] using
    k.add ((k.aux_sym_1626 complex_eq_lem_664.1 (aux_sym_10576.aux_sym_3044 a.2 e complex_eq_lem_664.1) _).2 (aux_sym_10576.up a.2 e u))
theorem aux_eq_lem_7591 (p : AuxNs30 s E 0 y) (p' : AuxNs30 s E' 0 y) : ∃ q, Lie.AuxNs120 s.H.L q ∧ AuxNs6441 s.H s.μ q ∧ E' = q * E := by
  obtain ⟨m, ⟨S, h⟩, u⟩ := aux_sym_1498.1 p
  obtain ⟨-, ⟨S', h'⟩, u'⟩ := aux_sym_1498.1 p'
  have k : ∀ v, E' *ᵥ S *ᵥ E *ᵥ v = E' *ᵥ v := fun v => by
    rw [← sub_eq_zero, ← mulVec_sub, h'.ker, ← h.ker, mulVec_sub, h.aux_sym_4847, sub_self]
  have e : E' * S * (E * S') = 1 := ext_iff_mulVec.2 fun z => by simp only [← mulVec_mulVec, k, h'.aux_sym_4847, one_mulVec]
  have a : aux_sym_10576 s.H.L (E' * S) := fun z => ext_iff_mulVec.2 fun v => by simp only [← mulVec_mulVec, ← h'.aux_sym_10896, h.as, h.aux_sym_4847]
  have w := a.up e u
  rw [mulVec_sub, ← mulVec_mulVec (E *ᵥ _), k] at w
  exact ⟨_, ⟨IsUnit.of_mul_eq_one _ e, a⟩, (aux_lem_23147 a e).2 (by
    simpa only [sub_sub_sub_cancel_right] using u'.aux_sym_60 ((u'.aux_sym_1626 complex_eq_lem_664.1 (h'.aux_sym_3044 m) _).2
      ((w.aux_sym_1626 (a.aux_sym_3044 e complex_eq_lem_664.1) (h'.aux_sym_3044 m) _).1 w))), ext_iff_mulVec.2 fun v =>
        (k v).symm.trans ((mulVec_mulVec _ _ _).trans (mulVec_mulVec _ _ _))⟩
theorem aux_lem_11211 {d α} (h : aux_sym_10430 D D d α) : aux_sym_10576 D.L (aux_decl_38 α) ∧ ∀ y, aux_sym_135 (aux_sym_79 α y) = aux_decl_38 α *ᵥ aux_sym_135 y := by
  rw [← show (aux_sym_4062 α).map ofReal = aux_decl_38 α from Matrix.ext fun i j => ofReal_ratCast _]
  exact ⟨(aux_sym_2902.Ab.aux_lem_19037 ⟨isUnit_det_of_right_inverse (B := aux_sym_4062 α⁻¹) (by rw [← aux_eq_lem_15563, aux_eq_lem_8832 h, aux_eq_lem_4667]), aux_eq_lem_6556 h.2.1⟩).2,
    eq_of_matrix_lem_759 _⟩
theorem aux_lem_31210 {d α} (p : AuxNs30 s E 0 y) (k : aux_sym_10430 D D d α) (e : E' * aux_decl_38 α = E) : AuxNs30 s E' 0 (aux_sym_79 α y) := by
  obtain ⟨m, ⟨S, h⟩, u⟩ := aux_sym_1498.1 p
  obtain ⟨a, b⟩ := aux_lem_11211 k
  have i : aux_decl_38 α * aux_decl_38 α⁻¹ = 1 := by rw [← K.aux_eq_lem_12289, aux_eq_lem_8832 k, K.aux_eq_lem_8533]
  have o : Function.Surjective (aux_decl_38 α).mulVec := fun v => ⟨aux_decl_38 α⁻¹ *ᵥ v, by rw [mulVec_mulVec, i, one_mulVec]⟩
  have g : ∀ v, E' *ᵥ aux_decl_38 α *ᵥ v = E *ᵥ v := fun v => by rw [mulVec_mulVec, e]
  refine aux_sym_1498.2 ⟨k.2.1.2 y m, ⟨aux_decl_38 α * S, fun z => by rw [← mulVec_mulVec, g, h.aux_sym_4847], o.forall₂.2 fun c v => by
    rw [← a.aux_sym_1028, g, g, g, h.aux_sym_10896], o.forall.2 fun c z => by rw [← mulVec_mulVec, ← mulVec_mulVec, ← a.aux_sym_1028, g, h.as],
    o.forall.2 fun v => ?_⟩, by rwa [b, g]⟩
  have t : ∀ x, D.aux_sym_905 (aux_sym_79 α x) *ᵥ aux_decl_38 α *ᵥ v = 0 ↔ D.aux_sym_905 x *ᵥ v = 0 := fun x => by
    rw [AuxStruct54.aux_sym_905, b, ← a.aux_sym_1028]
    exact map_eq_zero_iff (aux_decl_38 α).mulVecLin (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ i))
  rw [g, h.ker]
  exact ⟨fun c x n => by
    rw [← aux_lem_7875 x, ← aux_eq_lem_8832 k, aux_lem_12298, t]; exact c _ ((aux_lem_33225 k).2.1.2 x n), fun c x n => (t x).1 (c _ (k.2.1.2 x n))⟩

theorem aux_sym_4597 (aux_sym_1032 : N.auxDef_13518) (aux_sym_6753 : aux_sym_298.auxDef_11976) : complexAnalyticNhdsDef_3 := fun D s E y p => by
  refine ⟨fun x a => aux_eq_lem_4642 a p, fun q => aux_lem_1256 p, fun E' => aux_eq_lem_7591 p, fun d α E' => aux_lem_31210 p, fun Z h3 => ?_⟩
  obtain ⟨m, ⟨S, h⟩, u⟩ := aux_sym_1498.1 p
  obtain ⟨Φ, f1, -, f2⟩ := aux_sym_1032 D _ (mem_connectedComponentIn D.mem) y m
  have aux_sym_5420 : AnalyticAt ℂ (fun (z : ℂ) i j => lift E S (ex s.H (z • Z)) i j) 0 := analyticAt_pi_iff.2 fun i =>
    analyticAt_pi_iff.2 fun j => by
      simp only [lift, ex, aux_sym_8511, smul_pow, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      fun_prop
  have aux_sym_6713 : lift E S (ex s.H ((0 : ℂ) • Z)) = 1 := by rw [zero_smul, aux_sym_8114, aux_lem_411]
  have ev : ∀ᶠ z in 𝓝 (0 : ℂ), ∃ x, AuxNs30 s E (z • Z) x ∧ D.co D.y₀ x = Φ (lift E S (ex s.H (z • Z))) :=
    (aux_sym_5420.continuousAt.tendsto.eventually ((congrArg 𝓝 aux_sym_6713).le (f2 _ univ_mem))).mono fun z k => by
      obtain ⟨a, e⟩ := aux_lem_8271 (aux_sym_8712 h3 z)
      obtain ⟨x, -, b, c⟩ := k ⟨isUnit_det_of_right_inverse (h.aux_lem_264.trans (by rw [e, aux_lem_411])), h.aux_lem_18847 a⟩
      exact ⟨x, (h.aux_lem_20500 u m a e).2 b, c⟩
  refine ⟨ev.choice.imp fun w k => ⟨h3, k.mono fun z => And.left⟩, fun w k => ?_⟩
  have a : AnalyticAt ℂ (fun z => D.co D.y₀ (w z)) 0 := (f1.comp_of_eq aux_sym_5420 aux_sym_6713).congr ((ev.and k.2).mono
    fun z ⟨⟨x, b, c⟩, d⟩ => (aux_eq_lem_4642 b d ▸ c :).symm)
  obtain ⟨c, -⟩ := aux_sym_6753 D
  obtain ⟨l, hl⟩ := c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c.op.2.2.2.1)
  have e : ∀ x ∈ D.X, l (D.co D.y₀ x) = c.cd x := fun x n =>
    (congrArg l (c.bij.2 x n).2.2.symm).trans (LinearMap.congr_fun hl _)
  obtain rfl : w 0 = y := aux_eq_lem_4642 (zero_smul ℂ Z ▸ k.2.self_of_nhds) p
  have b : AnalyticAt ℝ w 0 := ((c.aux_sym_5420.1 _ (c.bij.2 _ m).1).comp_of_eq
    (((LinearMap.toContinuousLinearMap l).analyticAt _).comp a).restrictScalars (e _ m)).congr
      (k.2.mono fun z n => (congrArg c.pt (e _ n.1)).trans (c.bij.2 _ n.1).2.1)
  exact ⟨a, by simpa only [sub_zero] using b.differentiableAt.isBigO_sub⟩

def aux_sym_123 {N : ℕ} {ι : Type} (F : aux_sym_3583 N ℂ → ι → ℂ) : Prop := ∀ i, (F · i) ∈ (MvPolynomial.aeval (R := ℂ) fun j (Z : aux_sym_3583 N ℂ) => Z j).range
section
variable {N : ℕ} {ι κ : Type} {F G : aux_sym_3583 N ℂ → ι → ℂ}
theorem aux_sym_123.ev (h : aux_sym_123 F) (i : ι) : ∃ P, ∀ Z, MvPolynomial.eval Z P = F Z i := (h i).imp fun P e Z =>
  (MvPolynomial.comp_aeval_apply (fun j (Z : aux_sym_3583 N ℂ) => Z j) (Pi.evalAlgHom ℂ _ Z) P).symm.trans (congrFun e Z)
theorem aux_sym_123.const (v : ι → ℂ) : aux_sym_123 fun _ : aux_sym_3583 N ℂ => v := fun i => Subalgebra.algebraMap_mem _ (v i)
theorem aux_sym_123.aux_decl_6 : aux_sym_123 fun Z : aux_sym_3583 N ℂ => Z := fun i => ⟨.X i, MvPolynomial.aeval_X _ i⟩
theorem aux_sym_123.add (h : aux_sym_123 F) (k : aux_sym_123 G) : aux_sym_123 fun Z => F Z + G Z := fun i => add_mem (h i) (k i)
theorem aux_sym_123.aux_sym_60 (h : aux_sym_123 F) (k : aux_sym_123 G) : aux_sym_123 fun Z => F Z - G Z := fun i => sub_mem (h i) (k i)
theorem aux_sym_123.smul (h : aux_sym_123 F) (c : ℂ) : aux_sym_123 fun Z => c • F Z := fun i => Subalgebra.smul_mem _ (h i) c
theorem aux_sym_123.aux_sym_192 [Fintype ι] {M : aux_sym_3583 N ℂ → Matrix κ ι ℂ} (k : ∀ a, aux_sym_123 (M · a)) (h : aux_sym_123 F) : aux_sym_123 fun Z => M Z *ᵥ F Z := fun a =>
  (congrArg (· ∈ _) (funext fun Z => Finset.sum_apply Z _ _)).mp (sum_mem fun i _ => mul_mem (k a i) (h i))
theorem aux_sym_123.aux_sym_378 [Fintype ι] (h : aux_sym_123 F) (M : Matrix κ ι ℂ) : aux_sym_123 fun Z => M *ᵥ F Z := .aux_sym_192 (fun a => .const (M a)) h
theorem aux_sym_123.ex {F G : aux_sym_3583 N ℂ → aux_sym_3583 s.s.N ℂ} (h : aux_sym_123 F) (k : aux_sym_123 G) : aux_sym_123 fun Z => ex s.H (F Z) *ᵥ G Z := by
  have a : ∀ a, aux_sym_123 fun Z => ad s.H.L ℂ (F Z) a := fun a b => (congrArg (· ∈ _) (funext fun Z => (dotProduct_comm _ _).trans
    (sum_eq_lem_148 (F Z) a b).symm)).mp (h.aux_sym_378 (of fun (_ : Unit) c => (s.H.L.c c a b : ℂ)) ())
  simpa only [aux_sym_4504.ex, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec] using
    (k.add (.aux_sym_192 a k)).add ((aux_sym_123.aux_sym_192 a (.aux_sym_192 a k)).smul _)
theorem aux_sym_123.lift {F : aux_sym_3583 N ℂ → aux_sym_3583 s.s.N ℂ} {G : aux_sym_3583 N ℂ → aux_sym_3583 D.n ℂ} (h : aux_sym_123 F) (k : aux_sym_123 G) :
    aux_sym_123 fun Z => lift E S (aux_sym_4504.ex s.H (F Z)) *ᵥ G Z := by
  simpa only [eq_of_complex_lem_373] using ((h.ex (k.aux_sym_378 E)).aux_sym_378 S).add (k.aux_sym_60 ((k.aux_sym_378 E).aux_sym_378 S))
end
theorem proj {V : aux_sym_5898 D.n} (o : D.aux_sym_5787 V y) : ∃ π : aux_sym_5046 D.n ℝ, (∀ w, π *ᵥ w = 0 ↔ w ∈ aux_sym_4713 V) ∧
    ∀ t, (∀ z ∈ aux_sym_4713 V, ad D.L ℝ t *ᵥ z ∈ aux_sym_4713 V) → Commute (π.map ofReal) (ad D.L ℂ (aux_sym_135 t)) := by
  obtain ⟨N, v, p⟩ := aux_exists_lem_403 o
  have P : H.AuxNs2096.aux_sym_1158 D (aux_sym_4713 V) N _ := ⟨aux_sym_2902.aux_sym_463.aux_decl_233 p, fun a _ m => aux_sym_2902.aux_sym_463.aux_decl_287 p a m, aux_eq_zero_lem_1310 o⟩
  refine ⟨(N : ℝ) • 1 - _, fun w => ?_, fun t k => (congrArg (Commute _) (complex_eq_lem_106 t)).mpr
    ((((Commute.one_left _).smul_left _).sub_left (P.aux_decl_411 k)).map ofRealHom.mapMatrix)⟩
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]
  exact ⟨fun e => ((aux_sym_4713 V).smul_mem_iff (aux_sym_2902.aux_sym_463.aux_decl_421 p).ne').1 (e ▸ P.mem w), fun m => (P.aux_sym_35 m).symm⟩

theorem aux_sym_2787 (p : AuxNs30 s E 0 y) : ∃ g : aux_sym_3583 s.s.N ℂ → aux_sym_5046 D.n ℂ, (∀ (c : ℂ) F, aux_sym_123 F → aux_sym_123 fun Z => g (c • Z) *ᵥ F Z) ∧
    ∀ Z x, AuxNs1402 s.H s.μ ⊤ Z → AuxNs30 s E Z x → (∀ v, g Z *ᵥ g (-Z) *ᵥ v = v ∧ g (-Z) *ᵥ g Z *ᵥ v = v ∧
      (aux_sym_10408 D.L (aux_sym_135 x) v ↔ aux_sym_10408 D.L (aux_sym_135 y) (g (-Z) *ᵥ v))) ∧ aux_sym_10408 D.L (aux_sym_135 x) (aux_sym_135 x - g Z *ᵥ aux_sym_135 y) := by
  obtain ⟨m, ⟨S, h⟩, u⟩ := aux_sym_1498.1 p
  refine ⟨fun Z => lift E S (ex s.H Z), fun c F => (aux_sym_123.aux_decl_6.smul c).lift, fun Z x l k => ?_⟩
  obtain ⟨a, e⟩ := aux_lem_8271 (complex_eq_zero_lem_43 l)
  have b := ((h.aux_lem_20500 u m a e).1 k).2
  rw [aux_eq_lem_15987] at b
  have e1 := h.aux_lem_264.trans ((congrArg _ e).trans aux_lem_411)
  have e2 := mul_eq_one_comm.1 e1
  have g := h.aux_lem_18847 a
  refine ⟨fun v => ⟨by rw [mulVec_mulVec, e1, one_mulVec], by rw [mulVec_mulVec, e2, one_mulVec], (aux_sym_10408.aux_sym_1626
    (aux_lem_30361 (connectedComponentIn_subset _ _ k.1)) (g.aux_sym_3044 e1 (aux_lem_30361 (connectedComponentIn_subset _ _ m))) b v).trans
      ⟨fun c => ?_, fun c => ?_⟩⟩, b⟩
  · have := (g.aux_decl_130 e1).up e2 c
    rwa [mulVec_mulVec (aux_sym_135 y), e2, one_mulVec] at this
  · have := g.up e1 c
    rwa [mulVec_mulVec v, e1, one_mulVec] at this
theorem aux_lem_14639 : mvpolyComplexEvalDef_3 := fun D s E y p V y₁ o => by
  obtain ⟨π, p1, p2⟩ := proj o
  obtain ⟨g, aux_sym_6979, t⟩ := aux_sym_2787 p
  have aux_sym_838 := aux_sym_6979 1
  have aux_sym_2364 := aux_sym_6979 (-1)
  simp only [neg_smul, one_smul] at aux_sym_838 aux_sym_2364
  have cs : ∀ x, aux_sym_135 (π *ᵥ (x - y₁)) = π.map ofReal *ᵥ (aux_sym_135 x - aux_sym_135 y₁) := fun x =>
    (eq_of_matrix_lem_759 _ _).trans (congrArg _ (funext fun _ => ofReal_sub _ _))
  have aux_sym_4428 : ∀ x ∈ D.aux_sym_179 V y₁, ∀ v, aux_sym_10408 D.L (aux_sym_135 x) v → aux_sym_10408 D.L (aux_sym_135 x) (π.map ofReal *ᵥ v) := fun x n v c => by
    have := (p2 x (aux_sym_10238 (aux_lem_1286 o n).2.2)).smul_right I
    rw [aux_sym_10408, mulVec_mulVec, complexDef_523, aux_decl_427, ← (((this.mul_right this).sub_right this).smul_right _).eq, ← mulVec_mulVec]
    exact congrArg _ c
  generalize π.map ofReal = ϖ at cs aux_sym_4428
  refine ⟨{P | ∀ Z x, AuxNs1402 s.H s.μ ⊤ Z → AuxNs30 s E Z x → x ∈ D.aux_sym_179 V y₁ → MvPolynomial.eval Z P = 0}, fun Z x l k =>
    ⟨fun n P a => a Z x l k n, fun a => ⟨k.1, (p1 _).1 (aux_eq_zero_lem_1588 (aux_sym_10408.wt (aux_lem_30361 (connectedComponentIn_subset _ _ k.1)) ?_))⟩⟩⟩
  have us : ∀ F, aux_sym_123 F → (∀ Z x, AuxNs1402 s.H s.μ ⊤ Z → AuxNs30 s E Z x → x ∈ D.aux_sym_179 V y₁ → aux_sym_10408 D.L (aux_sym_135 x) (F Z)) → aux_sym_10408 D.L (aux_sym_135 x) (F Z) :=
    fun F f b => ((t Z x l k).1 _).2.2.2 (sub_eq_zero.1 (funext fun i => by
      obtain ⟨P, e⟩ := (((aux_sym_2364 F f).aux_sym_378 (complexDef_523 (aux_decl_427 D.L (aux_sym_135 y)))).aux_sym_60 (aux_sym_2364 F f)).ev i
      exact (e Z).symm.trans (a P fun Z x l k n => (e Z).trans (congrFun (sub_eq_zero.2
        (((t Z x l k).1 _).2.2.1 (b Z x l k n))) i))))
  have u1 := us _ (((aux_sym_838 _ (.const (aux_sym_135 y))).aux_sym_60 (.const (aux_sym_135 y₁))).aux_sym_378 ϖ) fun Z x l k n => by
    have := aux_sym_10408.aux_sym_60 (v := aux_sym_135 (π *ᵥ (x - y₁))) (by rw [(p1 _).2 n.2]; exact mulVec_zero _) (aux_sym_4428 x n _ (t Z x l k).2)
    rwa [cs, ← mulVec_sub, sub_sub_sub_cancel_left] at this
  have aux_sym_8753 := us _ ((aux_sym_838 _ (.const (g (-Z) *ᵥ (aux_sym_135 x - g Z *ᵥ aux_sym_135 y)))).aux_sym_378 ϖ) fun Z' x' l' k' n => aux_sym_4428 x' n _
    (((t Z' x' l' k').1 _).2.2.2 (by rw [((t Z' x' l' k').1 _).2.1]; exact ((t Z x l k).1 _).2.2.1 (t Z x l k).2))
  have aux_sym_10939 := aux_sym_8753.add u1
  rwa [((t Z x l k).1 _).1, ← mulVec_add, sub_add_sub_cancel, ← cs] at aux_sym_10939

theorem aux_sym_2358 (ln : complexAnalyticNhdsDef_3) (aux_sym_6849 : F.aux_sym_11004) : auxDef_13910 := fun D s E y p Λ M U y₀ o g => by
  classical
  have k := fun γ : D.aux_sym_5807 M => aux_sym_6849 D D _ U y₀ (aux_lem_9989 (aux_lem_11085 γ.2)) o
  simp only [show ∀ γ : aux_sym_5527 D.n, (aux_sym_4062 (aux_sym_5088 γ)).mulVec = aux_sym_47 γ from fun γ => funext (aux_eq_lem_2869 γ)] at k
  choose T hT using fun γ : D.aux_sym_5807 M => aux_lem_14639 D s E y p _ _ (k γ).1
  obtain ⟨A, a1, a2⟩ : ∃ A : aux_sym_3583 s.s.N ℂ →ₗ[ℂ] aux_sym_3583 s.s.N ℂ, (∀ v, AuxNs1402 s.H s.μ Λ (A v)) ∧ ∀ v, AuxNs1402 s.H s.μ Λ v → A v = v :=
    ⟨(diagonal fun i => if s.H.wt i ⬝ᵥ s.μ = -1 ∧ s.H.wt i ∈ Λ then 1 else 0).mulVecLin, fun v i e => by_contra fun n =>
      e ((mulVec_diagonal _ _ i).trans (by rw [if_neg n, zero_mul])), fun v l => funext fun i =>
        (mulVec_diagonal _ _ i).trans (by
          split_ifs with n
          exacts [one_mul _, (zero_mul _).trans (by_contra fun e => n (l i (Ne.symm e)))])⟩
  have : Countable (aux_sym_5046 D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  have : Countable (aux_sym_5527 D.n) := Units.val_injective.countable
  have aux_sym_5420 := fun (c : ℂ) => AnalyticOnNhd.eval_linearMap (c • A)
  obtain ⟨⟨γ, n⟩, v, aux_sym_6589⟩ := nonempty_interior_of_iUnion_of_closed (f := fun a : D.aux_sym_5807 M × ℕ => ⋂ P ∈ T a.1,
    {v | MvPolynomial.eval (((1 / ((a.2 : ℂ) + 1)) • A) v) P = 0}) (fun a => isClosed_biInter fun P _ =>
      isClosed_eq (aux_sym_5420 _ P).continuous continuous_const) (Set.eq_univ_of_forall fun v => by
      obtain ⟨w, l⟩ := ((ln D s E y p).2.2.2.2 _ (complex_eq_zero_lem_43 (a1 v))).1
      obtain ⟨n, b, γ, c, x, d, e⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (l.2.and (g _ w (a1 v) l))).exists
      exact Set.mem_iUnion.2 ⟨(⟨γ, c⟩, n), Set.mem_iInter₂.2 ((hT ⟨γ, c⟩ _ _ (aux_lem_8932 (of_complex_lem_916 (a1 v) _)) b).1
        ((k ⟨γ, c⟩).2.1.le ⟨x, d, e.symm⟩))⟩)
  refine ⟨γ, γ.2, fun x ⟨Z, l, b⟩ => (k γ).2.1.ge ((hT γ Z x (aux_lem_8932 l) b).2 fun P a => ?_)⟩
  have := congrFun ((aux_sym_5420 _ P).eq_of_eventuallyEq analyticOnNhd_const (Eventually.mono (mem_interior_iff_mem_nhds.1 aux_sym_6589)
    fun v c => Set.mem_iInter₂.1 c P a)) (((n : ℂ) + 1) • Z)
  rwa [LinearMap.smul_apply, map_smul, a2 Z l, one_div, inv_smul_smul₀ n.cast_add_one_ne_zero] at this

theorem aux_decl_164 (a : auxDef_3608 s.H Λ q) (u : IsUnit (aux_decl_406 s.H s.μ q)) (p : AuxNs30 s (q * E) 0 x) : x ∈ aux_sym_6424 s Λ E := by
  obtain ⟨Z, ⟨l, f⟩, -⟩ := (aux_sym_1573 s).aux_sym_7269 a u
  have b := aux_lem_31527 a ((aux_sym_1573 s).aux_lem_4144 l)
  have := aux_lem_1256 p (aux_lem_28887 b).1 (aux_lem_100 f (det_lem_27 b))
  rw [Matrix.mul_inv_rev, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ (det_lem_27 a), inv_eq_right_inv (aux_lem_8271 (complex_eq_zero_lem_43 l)).2]
    at this
  exact ⟨Z, l, aux_iff_lem_1267.1 this⟩
theorem eventually_nhds_of_complex_lem_2 {A : Type} [TopologicalSpace A] {a : A} {g : A → aux_sym_5046 s.s.N ℂ} {B : Set A} (c : ContinuousWithinAt g B a)
    (u : IsUnit (aux_decl_406 s.H s.μ (g a))) : ∀ᶠ z in 𝓝[B] a, IsUnit (aux_decl_406 s.H s.μ (g z)) :=
  (((show Continuous fun g : aux_sym_5046 s.s.N ℂ => (aux_decl_406 s.H s.μ g).det by unfold aux_decl_406; fun_prop).continuousAt.comp_continuousWithinAt
    c).eventually_ne ((isUnit_iff_isUnit_det _).1 u).ne_zero).mono fun _ h => (isUnit_iff_isUnit_det _).2 h.isUnit
theorem continuous_lem_131 : Continuous fun Z : aux_sym_3583 s.s.N ℂ => ex s.H Z := by
  have : Continuous (ad s.H.L ℂ) := (aux_sym_5248 s.H.L ℂ).continuous_of_finiteDimensional
  unfold ex; fun_prop
theorem aux_lem_26269 (a : auxDef_3608 s.H Λ q) (f : AuxNs6441 s.H s.μ q) : aux_sym_1905 s Λ (q * E) (aux_sym_6424 s Λ E) := fun Z w l k =>
  (k.2.and (nhdsWithin_univ (0 : ℂ) ▸ eventually_nhds_of_complex_lem_2 (g := fun z : ℂ => ex s.H (-(z • Z)) * q)
    ((continuous_lem_131.comp (by fun_prop)).mul continuous_const).continuousWithinAt (by
      simpa only [zero_smul, neg_zero, aux_sym_8114, one_mul] using (aux_sym_1573 s).aux_lem_27439 a f))).mono fun z b =>
    aux_decl_164 (aux_lem_31527 ((aux_sym_1573 s).aux_lem_4144 (neg_smul z Z ▸ of_complex_lem_916 l (-z))) a) b.2 (by rw [Matrix.mul_assoc]; exact aux_iff_lem_1267.2 b.1)
theorem of_subring_complex_lem_8 {A : Subring ℂ} (h : q ∈ aux_sym_5566.G s.H Λ A) : auxDef_3608 s.H Λ q := by
  have one : auxDef_3608 s.H Λ (1 : aux_sym_5046 s.s.N ℂ) := aux_lem_28096
  let M : Submonoid (aux_sym_5046 s.s.N ℂ) := ⟨⟨{g | aux_sym_5458 s.H Λ g}, fun a b => aux_sym_5458.mul a b fun _ s _ t => Λ.add_mem s t⟩, one.2⟩
  refine ⟨(aux_sym_10533 s.hH.1 ℂ).aux_lem_22736 h, (sup_le (aux_sym_5566.aux_sym_10381 fun _ _ _ _ => aux_lem_25459 Λ.zero_mem _) (aux_sym_5566.aux_sym_2393 fun i _ b _ _ => ?_) : _ ≤ M) h⟩
  have k : aux_sym_5458 s.H Λ (ad s.H.L ℂ (Pi.single i 1)) := aux_sym_8288.ad fun j e => by
    obtain rfl : j = i := by_contra fun c => e (Pi.single_eq_of_ne c _)
    exact b
  exact (aux_sym_5458.add one.2 (k.smul _)).add (aux_sym_5458.smul (M.pow_mem k 2) _)
theorem aux_lem_5805 : auxDef_6952 := fun _ _ _ _ _ _ _ h => aux_lem_26269 (of_subring_complex_lem_8 h)

end aux_sym_6671.aux_sym_5162.Q
