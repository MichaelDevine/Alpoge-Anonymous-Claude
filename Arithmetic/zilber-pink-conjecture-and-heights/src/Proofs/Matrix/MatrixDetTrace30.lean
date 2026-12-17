import Proofs.MvPolynomial.MvpolyMatrixDetEqZero12
import Proofs.Matrix.MatrixDetTrace

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2962.MatrixDetNs2
open Matrix Complex Filter Topology AuxNs2466
open aux_sym_9078.aux_sym_5475 (matrixDef_329 aux_sym_1133 aux_lem_19748 aux_lem_31045)
open aux_sym_6671.N.MatrixDetNs5 (aux_sym_9621 complex_analytic_iff_lem_4)
open aux_sym_6671.aux_sym_10665.P (aux_sym_4150)
section
variable {E l m n : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype m] {s : Set E} {F : E → Matrix m n ℂ} {q v : E}

omit [Fintype m] in
theorem of_complex_lem_155 (A : Matrix m n ℂ) : matrixDef_329 ℂ (fun _ : E => A) s := fun _ _ => analyticOnNhd_const
theorem aux_lem_571 (A : Matrix l m ℂ) (h : matrixDef_329 ℂ F s) :
    matrixDef_329 ℂ (fun x => A * F x) s ∧ ∀ x ∈ s, ∀ v, aux_sym_1133 ℂ (fun y => A * F y) x v = A * aux_sym_1133 ℂ F x v :=
  ((aux_lem_19748 ℂ E s).1 l m n _ F (of_complex_lem_155 A) h).imp_right fun k x hx v => by
    rw [k x hx, show aux_sym_1133 ℂ (fun _ : E => A) x v = 0 from Matrix.ext fun i j => by simp [aux_sym_1133], Matrix.zero_mul, zero_add]
theorem matrix_det_eq_lem_7 [Fintype n] [DecidableEq n] (A : Matrix n m ℂ) (G : Matrix m m ℂ) (h : matrixDef_329 ℂ F {q}) (u : (A * G * F q).det ≠ 0) :
    matrixDef_329 ℂ (fun p => G * F p * (A * G * F p)⁻¹) {q} ∧ ∀ v (X Y : Matrix m m ℂ) (W : Matrix n n ℂ), G * X = Y * G →
      aux_sym_1133 ℂ F q v = X * F q - F q * W →
      ∀ Z : Matrix m n ℂ, Z = G * F q * (A * G * F q)⁻¹ → aux_sym_1133 ℂ (fun p => G * F p * (A * G * F p)⁻¹) q v = Y * Z - Z * (A * (Y * Z)) ∧
        fderiv ℂ (fun p => (A * G * F p).det) q v = (A * G * F q).det * ((A * (Y * Z)).trace - W.trace) := by
  obtain ⟨a1, a2⟩ := aux_lem_571 G h
  obtain ⟨aux_sym_8407, aux_sym_6691⟩ := aux_lem_571 (A * G) h
  obtain ⟨c1, c2⟩ := (aux_lem_19748 ℂ E {q}).1 _ _ _ _ _ a1 (((aux_lem_19748 ℂ E {q}).2.2 n _ aux_sym_8407).2.2 fun x hx => hx ▸ u)
  refine ⟨c1, fun v X Y W e d Z z => ?_⟩
  obtain ⟨d1, d2⟩ := aux_lem_31045 ℂ E n _ q v aux_sym_8407 u
  have e1 : G * aux_sym_1133 ℂ F q v = Y * (G * F q) - G * F q * W := by
    rw [d, Matrix.mul_sub, ← Matrix.mul_assoc, e, Matrix.mul_assoc, Matrix.mul_assoc]
  have e2 : (A * G * F q)⁻¹ * (A * G * aux_sym_1133 ℂ F q v) = (A * G * F q)⁻¹ * (A * (Y * (G * F q))) - W := by
    rw [Matrix.mul_assoc A G (aux_sym_1133 _ _ _ _), e1, Matrix.mul_sub, Matrix.mul_sub, ← Matrix.mul_assoc A _ W, ← Matrix.mul_assoc A G,
      nonsing_inv_mul_cancel_left _ _ u.isUnit]
  rw [c2 q rfl, d1, d2, a2 q rfl, aux_sym_6691 q rfl, e1, e2, trace_sub, trace_mul_comm, z]
  generalize (A * G * F q)⁻¹ = R
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.mul_assoc, and_true]
  abel
end
section
variable {E l m n : Type} [Fintype m] {S : Subring ((E → ℂ) × (E → ℂ))}
def aux_sym_10006 (S : Subring ((E → ℂ) × (E → ℂ))) (F F' : E → Matrix l n ℂ) : Prop := ∀ i j, ((F · i j), (F' · i j)) ∈ S
theorem aux_sym_10006.mul {F F' : E → Matrix l m ℂ} {G G' : E → Matrix m n ℂ} (h : aux_sym_10006 S F F') (k : aux_sym_10006 S G G') :
    aux_sym_10006 S (fun q => F q * G q) fun q => F' q * G' q := fun i j => by
  convert S.sum_mem fun l (_ : l ∈ Finset.univ) => mul_mem (h i l) (k l j) using 1
  ext q <;> simp [mul_apply, Prod.fst_sum, Prod.snd_sum]
theorem aux_sym_10006.aux_sym_79 {F F' : E → Matrix m m ℂ} (h : aux_sym_10006 S F F') : (fun q => (F q).trace, fun q => (F' q).trace) ∈ S := by
  convert S.sum_mem fun l (_ : l ∈ Finset.univ) => h l l using 1
  ext q <;> simp [trace, Prod.fst_sum, Prod.snd_sum]
end
variable {D : AuxStruct54} (K : AuxStruct76 D) (aux_sym_1524 : N.auxDef_11238)

theorem complex_lem_324 (s : Set (ℂ × (Fin K.N → ℂ))) : matrixDef_329 ℂ K.aux_sym_304 s := ((aux_lem_19748 ℂ _ s).1 _ _ _ _ _ (fun i j _ _ =>
  aux_sym_9621.e2 (complex_analytic_iff_lem_4.2 ((aux_sym_298.MvpolyMatrixNs34.aux_sym_378 K.B.mulVecLin _).comp analyticAt_snd)) i j) (of_complex_lem_155 _)).1
include aux_sym_1524
theorem complex_eq_lem_571 (p q : ℂ × (Fin K.N → ℂ)) : aux_sym_1133 ℂ K.aux_sym_304 p q = D.e2 (K.B *ᵥ p.2) * ad D.L ℂ (K.B *ᵥ q.2) * K.B.map star := by
  have c : ad D.L ℂ (K.B *ᵥ q.2) * ad D.L ℂ (K.B *ᵥ p.2) = ad D.L ℂ (K.B *ᵥ p.2) * ad D.L ℂ (K.B *ᵥ q.2) := by
    rw [← sub_eq_zero, ← L.aux_eq_lem_5927, aux_lem_3051 (eq_of_complex_lem_8 K _) (eq_of_complex_lem_8 K _), L.aux_eq_zero_lem_1359]
  have t := aux_sym_9805 c (aux_sym_209 aux_sym_1524 (eq_of_complex_lem_8 K _)) (by rw [← L.aux_sym_5935, ← mulVec_add, aux_sym_209 aux_sym_1524 (eq_of_complex_lem_8 K _)])
    (by rw [← L.aux_sym_6328, ← mulVec_sub, aux_sym_209 aux_sym_1524 (eq_of_complex_lem_8 K _)])
  have e : ∀ s : ℂ, D.e2 (K.B *ᵥ (p.2 + s • q.2)) = D.e2 (K.B *ᵥ p.2) + s • (D.e2 (K.B *ᵥ p.2) * ad D.L ℂ (K.B *ᵥ q.2) +
      s • ((2 : ℂ)⁻¹ • ad D.L ℂ (K.B *ᵥ q.2) ^ 2)) := fun s => by
    simp only [AuxStruct54.e2, mulVec_add, mulVec_smul, L.aux_sym_5935, L.aux_sym_8511, sq, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
      one_mul, c, mul_assoc, t]
    module
  generalize D.e2 (K.B *ᵥ p.2) * ad D.L ℂ (K.B *ᵥ q.2) = M at e ⊢
  generalize (2 : ℂ)⁻¹ • ad D.L ℂ (K.B *ᵥ q.2) ^ 2 = M' at e
  ext i a
  refine (N.MatrixDetNs5.aux_decl_204 (c := K.aux_sym_304 p i a) (ψ := fun s => (M * K.B.map star) i a + s * (M' * K.B.map star) i a)
    (complex_lem_324 K {p} i a p rfl).differentiableAt (by fun_prop) fun s => ?_).trans (by simp)
  rw [AuxStruct76.aux_sym_304, Prod.snd_add, Prod.smul_snd, e, Matrix.add_mul, Matrix.smul_mul, Matrix.add_mul, Matrix.smul_mul]
  rfl
theorem trace_complex_eq_lem (x : ℂ × aux_sym_3583 D.n ℂ) (p : ℂ × (Fin K.N → ℂ)) : aux_sym_1133 ℂ K.aux_sym_304 p (K.V x p) =
    ad D.L ℂ x.2 * K.aux_sym_304 p - K.aux_sym_304 p * (K.A.map star * (ad D.L ℂ x.2 * K.aux_sym_304 p)) ∧
    (K.V x p).1 = p.1 * (x.1 - (K.A.map star * (ad D.L ℂ x.2 * K.aux_sym_304 p)).trace) := by
  obtain ⟨p1, p2⟩ := aux_eq_lem_15190 K
  have i := mul_eq_one_comm.1 (aux_sym_298.aux_sym_9507.aux_eq_lem_2314 D.mem (N.MatrixDetNs5.aux_eq_lem_7965 (N.MatrixDetNs5.aux_sym_8728 aux_sym_4150) (eq_of_complex_lem_8 K p.2)))
  rw [complex_eq_lem_571 K aux_sym_1524, aux_eq_lem_8122, eq_of_complex_lem_966]
  have g := ((aux_sym_1524 D).1 _ (aux_sym_209 aux_sym_1524 (eq_of_complex_lem_8 K p.2))).2 (D.e2 (-(K.B *ᵥ p.2)) *ᵥ x.2)
  rw [mulVec_mulVec, i, one_mulVec] at g
  generalize D.e2 (-(K.B *ᵥ p.2)) *ᵥ x.2 = b at g ⊢
  have m : D.pm D.y₀ *ᵥ D.pm D.y₀ *ᵥ b = D.pm D.y₀ *ᵥ b := by rw [← eq_of_complex_lem_966 K b, eq_of_complex_lem_8]
  have k := aux_decl_820 aux_sym_4150 (Z := b - D.pm D.y₀ *ᵥ b) (by rw [mulVec_sub, m, sub_self])
  have pb : D.aux_sym_68 D.y₀ * K.B.map star = K.B.map star := by rw [p1, Matrix.mul_assoc, p2, Matrix.mul_one]
  have ae : K.A.map star * D.e2 (K.B *ᵥ p.2) = K.A.map star := by
    have : K.A.map star * D.aux_sym_68 D.y₀ = K.A.map star := by rw [p1, ← Matrix.mul_assoc, p2, Matrix.one_mul]
    rw [← this, Matrix.mul_assoc, aux_sym_10665.P.aux_sym_10261 aux_sym_4150 (eq_of_complex_lem_8 K _)]
  replace k := congrArg (· * K.B.map star) k
  simp only [Matrix.mul_assoc, pb] at k
  rw [← Matrix.mul_assoc, L.aux_sym_6328, mul_sub, complex_eq_zero_lem_3 m, sub_zero, Matrix.sub_mul, p1] at k
  simp only [Matrix.mul_assoc] at k
  rw [AuxStruct76.aux_sym_304, ← Matrix.mul_assoc (ad D.L ℂ x.2), ← g, Matrix.mul_assoc _ (ad D.L ℂ b), ← Matrix.mul_assoc (K.A.map star), ae,
    Matrix.mul_assoc _ (K.B.map star), k, ← Matrix.mul_sub, sub_sub_cancel, Matrix.mul_assoc]
  refine ⟨rfl, congrArg (fun t => p.1 * (x.1 - t)) ?_⟩
  change (D.aux_sym_68 D.y₀ * ad D.L ℂ b).trace = _
  rw [p1, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]

omit K in
theorem aux_sym_304 (ch : N.aux_sym_8136) : aux_sym_10213 := by
  intro D K c n
  have u := c.ok.2.2.1.1
  have aux_sym_1305 : ∀ y ∈ D.X, ∀ s, K.aux_sym_304 (s, K.cd y) = aux_sym_10665.P.E D y * K.B.map star := fun y hy s =>
    congrArg (D.e2 · * K.B.map star) (K.bij.2 y hy).2.2
  obtain ⟨Λ, l1, aux_sym_1247⟩ : ∃ Λ : Matrix (Fin K.N) (Fin K.N) ℂ, K.lam c = c.s * det Λ ∧ (K.aux_sym_304 (1, K.cd c.y)).map c.σ = c.h⁻¹ * K.aux_sym_304 (c.s, K.cd c.y') * Λ :=
    ⟨_, rfl, by rw [aux_sym_1305 _ c.ok.1, aux_sym_1305 _ c.ok.2.1, Matrix.mul_assoc c.h⁻¹, ← aux_sym_288 K c aux_sym_1524 ch, nonsing_inv_mul_cancel_left _ _ u]⟩
  have aux_sym_2187 : n (c.s, K.cd c.y') * Λ = 1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc c.h⁻¹, ← aux_sym_1247, ← aux_decl_78, aux_sym_1305 _ c.ok.1, (AuxNs2466.aux_sym_304 K aux_sym_1524 ch c.ok.1).2.2, aux_lem_2764]
  have aux_sym_3490 : (n (c.s, K.cd c.y')).det * Λ.det = 1 := by rw [← det_mul, aux_sym_2187, det_one]
  have n0 := left_ne_zero_of_mul_eq_one aux_sym_3490
  have aux_sym_5420 : ∀ q, AnalyticAt ℂ (fun p => (n p).det) q := fun q =>
    ((aux_lem_19748 ℂ _ {q}).2.2 _ _ (aux_lem_571 _ (complex_lem_324 K _)).1).1 q rfl
  have R := fun q => matrix_det_eq_lem_7 ((K.A.map star).map c.σ) c.h⁻¹ (complex_lem_324 K {q})
  have g : ∀ x, c.h⁻¹ * ad D.L ℂ (c.τ x).2 = (ad D.L ℂ x.2).map c.σ * c.h⁻¹ := fun x => by
    have := c.ok.2.2.1.2 (c.σ ∘ x.2)
    rw [← mul_nonsing_inv_cancel_right _ (ad D.L ℂ (c.τ x).2) u, aux_sym_8668.τ, ← this, mul_assoc, nonsing_inv_mul_cancel_left _ _ u]
    exact congrArg (· * _) (aux_eq_lem_10227 (c.σ : ℂ →+* ℂ) x.2)
  have ev := (aux_sym_5420 _).continuousAt.eventually_ne n0
  obtain ⟨T, hT⟩ : ∃ T : Set ((ℂ × (Fin K.N → ℂ) → ℂ) × (ℂ × (Fin K.N → ℂ) → ℂ)), ∀ P : _ → Prop, (∀ a ∈ T, P a) ↔
      (∀ a, P (fun _ => a, fun _ => c.σ a)) ∧ (∀ i a, P ((K.aux_sym_304 · i a), fun p => (c.h⁻¹ * K.aux_sym_304 p * (n p)⁻¹) i a)) ∧
        P (Prod.fst, fun p => p.1 / ((n p).det * K.lam c)) :=
    ⟨{b | (∃ a, _ = b) ∨ (∃ i a, _ = b) ∨ _ = b}, fun P => ⟨fun h => ⟨fun a => h _ (.inl ⟨a, rfl⟩),
      fun i a => h _ (.inr (.inl ⟨i, a, rfl⟩)), h _ (.inr (.inr rfl))⟩, fun h b m =>
        m.elim (fun ⟨a, e⟩ => e ▸ h.1 a) fun m => m.elim (fun ⟨i, a, e⟩ => e ▸ h.2.1 i a) fun e => e ▸ h.2.2⟩⟩
  obtain ⟨t1, t2, aux_sym_9222⟩ := (hT (· ∈ Subring.closure T)).1 fun _ h => Subring.subset_closure h
  have m1 := fun x : aux_sym_3583 D.n ℂ => aux_sym_10006.mul (F := fun _ => ad D.L ℂ x) (F' := fun _ => (ad D.L ℂ x).map c.σ) (fun i j => t1 _) t2
  have aux_sym_1112 := fun x => aux_sym_10006.mul (F := fun _ => K.A.map star) (F' := fun _ => (K.A.map star).map c.σ) (fun i j => t1 _) (m1 x)
  refine ⟨n0, ((hT fun a => K.G c a.1 a.2).1 ((LinearMapRingHomNs2.aux_lem_3332 _ _ K.V (complex_analytic_lem_74 K) _ _ _ _).2.2.2.1 T ((hT _).2 ⟨fun a =>
    ⟨analyticAt_const, analyticAt_const, rfl, fun x => ⟨0, zero_mem _, .of_eq (LinearMapRingHomNs2.eq_zero_of_complex_lem_173 a), .of_eq (LinearMapRingHomNs2.eq_zero_of_complex_lem_173 _)⟩⟩,
    fun i a => ⟨complex_lem_324 K {_} i a _ rfl, (R _ n0).1 i a _ rfl, ?_, fun x => ⟨_, sub_mem (m1 x.2 i a) (aux_sym_10006.mul t2 (aux_sym_1112 x.2) i a),
      .of_forall fun q => congrFun₂ (trace_complex_eq_lem K aux_sym_1524 x q).1 i a, ev.mono fun q h =>
        congrFun₂ ((R q h).2 _ _ _ _ (g x) (trace_complex_eq_lem K aux_sym_1524 _ q).1 _ rfl).1 i a⟩⟩,
    analyticAt_fst, analyticAt_fst.div ((aux_sym_5420 _).mul analyticAt_const) ?_, ?_, fun x => ⟨_, mul_mem aux_sym_9222 (sub_mem (t1 x.1) (aux_sym_1112 x.2).aux_sym_79),
      .of_forall fun q => (DFunLike.congr_fun fderiv_fst (K.V x q)).trans (trace_complex_eq_lem K aux_sym_1524 x q).2, ev.mono fun q h => ?_⟩⟩))).2⟩
  · exact (congrFun₂ aux_sym_1247 i a).trans (by rw [← inv_eq_right_inv aux_sym_2187])
  · exact l1 ▸ mul_ne_zero n0 (mul_ne_zero c.ok.2.2.2.1 (right_ne_zero_of_mul_eq_one aux_sym_3490))
  · change c.σ 1 = c.s / _
    rw [l1, mul_left_comm, aux_sym_3490, mul_one, div_self c.ok.2.2.2.1, map_one]
  have := aux_sym_10745 (k := 1) ((K.lam c)⁻¹ • ContinuousLinearMap.fst ℂ ℂ _).differentiableAt (aux_sym_5420 q).differentiableAt h (K.V (c.τ x) q)
  rw [ContinuousLinearMap.fderiv, ((R q h).2 _ _ _ _ (g x) (trace_complex_eq_lem K aux_sym_1524 _ q).1 _ rfl).2, mul_div_cancel_left₀ _ h] at this
  refine ((congrArg (fderiv ℂ · q _) (funext fun p => show p.1 / (_ * _) = _ * p.1 / _ ^ 1 by ring)).trans this).trans ?_
  change (_ * (K.V (c.τ x) q).1 - _ * (_ * q.1)) / _ = q.1 / ((n q).det * K.lam c) * ((c.τ x).1 - trace ((K.A.map star).map c.σ *
    ((ad D.L ℂ x.2).map c.σ * (c.h⁻¹ * K.aux_sym_304 q * ((K.A.map star).map c.σ * c.h⁻¹ * K.aux_sym_304 q)⁻¹))))
  rw [(trace_complex_eq_lem K aux_sym_1524 _ q).2]
  push_cast
  ring

end aux_sym_6671.aux_sym_2962.MatrixDetNs2
