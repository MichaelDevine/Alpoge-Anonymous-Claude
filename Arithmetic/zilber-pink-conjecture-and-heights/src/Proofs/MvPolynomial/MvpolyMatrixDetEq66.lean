import Proofs.MvPolynomial.MvpolyPolyMatrix210
import Proofs.Matrix.MatrixComplexAnalytic15
import Proofs.Matrix.MatrixDetLinearMapLe6
import Proofs.Matrix.MatrixDetSubalgebra2
import Proofs.Matrix.MatrixDetTraceEq3

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2962.S
open Matrix Complex Filter Topology MvPolynomial
open aux_sym_10665 (aux_sym_364)
open aux_sym_10665.P (E aux_sym_10006 aux_lem_6142 aux_sym_7565 aux_eq_lem_10405 aux_sym_9938 aux_sym_4150)
variable {D : AuxStruct54} (K : AuxStruct76 D) {x y : aux_sym_3583 D.n ℝ} {f : aux_sym_6710 D} {k m r : ℕ} {S : Set (aux_sym_3583 D.n ℝ)} {s : ℂ}

theorem aux_eq_lem_15190 : D.aux_sym_68 D.y₀ = K.B.map star * K.A.map star ∧ K.A.map star * K.B.map star = 1 := by
  refine ⟨Eq.trans ?_ ((congrArg (·.map (starRingEnd ℂ)) K.aux_sym_1303.2.symm).trans Matrix.map_mul),
    (Matrix.map_mul (f := starRingEnd ℂ)).symm.trans
      ((congrArg (·.map (starRingEnd ℂ)) K.aux_sym_1303.1).trans (Matrix.map_one _ (map_zero _) (map_one _)))⟩
  rw [AuxStruct54.aux_sym_68, AuxStruct54.pm, N.MatrixDetNs5.aux_eq_lem_5369, show (ad D.L ℝ D.y₀).map ofReal ^ 2 = (ad D.L ℝ D.y₀ ^ 2).map ofReal from
    (map_pow ofRealHom.mapMatrix _ 2).symm]
  ext i j
  simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply, smul_eq_mul, map_mul,
    map_sub, conj_I, conj_ofReal, map_inv₀, map_ofNat]
  ring
def aux_sym_10149 (S : Set (aux_sym_3583 D.n ℝ)) : Set (ℂ × (Fin K.N → ℂ)) := {0}ᶜ ×ˢ (K.cd '' S)
theorem aux_lem_29820 : AuxNs231 D D.X := fun _ h => ⟨h, self_mem_nhdsWithin⟩
theorem nhds_mem_lem_3 (h : AuxNs231 D S) (hx : x ∈ S) (s0 : s ≠ 0) : aux_sym_10149 K S ∈ 𝓝 (s, K.cd x) := prod_mem_nhds (isOpen_ne.mem_nhds s0)
  ((((Ab.tendsto_nhds_lem_177 K.toAuxStruct68 (h x hx).1).eventually (h x hx).2).and (K.op.1.eventually_mem (K.bij.2 x (h x hx).1).1)).mono
    fun v a => ⟨_, a.1, (K.bij.1 v a.2).2⟩)
def aux_sym_165 (L : Matrix (Fin K.N) (Fin D.n) ℂ) (q : ℂ × (Fin K.N → ℂ)) : ℂ := q.1⁻¹ * (L * K.aux_sym_304 q).det
def aux_sym_8085 (Q : aux_sym_7951 D.n r) (k m : ℕ) (σ : ℂ →+* ℂ) (h : aux_sym_5046 D.n ℂ) (θ : aux_sym_3583 D.n ℝ → Fin r → ℂ) (G : aux_sym_3583 D.n ℝ → aux_sym_5046 D.n ℂ)
    (ω : Matrix (Fin K.N) (Fin D.n) ℂ → ℂ) (q : ℂ × (Fin K.N → ℂ)) : Prop :=
  aux_sym_10109 Q D.L.c (K.B.map star) k σ (fun i => K.hat k (θ · i) q) (of fun i j => K.hat (k * m) (G · i j) q)
    (fun l i => aux_sym_3308 K.V (0, h *ᵥ Pi.single l 1) (K.hat k (θ · i)) q)
    (fun l i j => aux_sym_3308 K.V (0, h *ᵥ Pi.single l 1) (K.hat (k * m) (G · i j)) q) ω
theorem sum_eq_of_complex_lem_12 (aux_sym_4658 : complexDef_624) (z : aux_sym_3583 D.n ℂ) : K.aux_sym_6987 k z f y = ∑ l, z l * K.aux_sym_6987 k (Pi.single l 1) f y :=
  (congrArg ((fderiv ℂ (K.hat k f) (1, K.cd y)).toLinearMap ∘ₗ ((aux_sym_4658 D K).2.1 (1, K.cd y)).1.mk' ∘ₗ LinearMap.inr ℂ ℂ _)
    (pi_eq_sum_univ' z)).trans (by simp only [map_sum, map_smul]; rfl)

section
variable (hy : y ∈ D.X)
include hy
theorem aux_eq_lem_9416 : K.hat k f (s, K.cd y) = s ^ k * f y := congrArg (s ^ k * f ·) (K.bij.2 y hy).2.1
theorem eq_of_complex_lem_844 (G : aux_sym_3583 D.n ℝ → aux_sym_5046 D.n ℂ) : (of fun i j => K.hat k (G · i j) (s, K.cd y)) = s ^ k • G y :=
  Matrix.ext fun i j => aux_eq_lem_9416 K (f := (G · i j)) hy
theorem aux_lem_7476 : K.aux_sym_304 (s, K.cd y) = E D y * K.B.map star := congrArg (D.e2 · * K.B.map star) (K.bij.2 y hy).2.2
theorem complex_analytic_lem_29 (h : complexEventuallyNhdsDef_25 D f y) : AnalyticAt ℂ (K.hat k f) (s, K.cd y) :=
  (analyticAt_fst.pow k).mul (((Ab.aux_sym_9192 K.toAuxStruct68 hy).1 h).comp_of_eq analyticAt_snd rfl)
theorem aux_eq_lem_14565 (aux_sym_4658 : complexDef_624) (h : complexEventuallyNhdsDef_25 D f y) (z : ℂ × aux_sym_3583 D.n ℂ) :
    aux_sym_3308 K.V z (K.hat k f) (s, K.cd y) = s ^ k * (k * z.1 * f y + K.aux_sym_6987 k z.2 f y) :=
  (((((aux_sym_4658 D K).2.2.2.2 y hy).2 s).2 k f).2 h z).self_of_nhds.trans (aux_eq_lem_9416 K hy)
theorem aux_decl_153 (aux_sym_4658 : complexDef_624) (h : complexEventuallyNhdsDef_25 D f y) (g : aux_sym_5046 D.n ℂ) :
    aux_sym_3308 K.V (1, g *ᵥ 0) (K.hat k f) (s, K.cd y) = k * K.hat k f (s, K.cd y) := by
  rw [aux_eq_lem_14565 K hy aux_sym_4658 h, aux_eq_lem_9416 K hy, sum_eq_of_complex_lem_12 K aux_sym_4658]
  simp [mul_left_comm]
theorem sum_of_complex_lem_27 (cn : aux_sym_10665.auxDef_10560) (it : auxDef_4442) (aux_sym_4658 : complexDef_624) (aux_sym_822 : aux_sym_7375) {γ : aux_sym_5527 D.n} (a : auxDef_4889 D.L D.y₀ γ) {ι : Type} [Fintype ι]
    {u : ι → aux_sym_6710 D} {c : ι → ℂ} (hf : f ∈ D.aux_sym_4913) (hu : ∀ i, u i ∈ D.aux_sym_4913)
    (e : ∀ x ∈ D.X, f (aux_sym_47 γ x) = D.aux_sym_9256 (aux_sym_364 D γ) x ^ k * ∑ i, c i * u i x) (G : aux_sym_5046 D.n ℂ) (b : Fin D.n) :
    ∑ l, (D.aux_sym_9256 (aux_sym_364 D γ) y ^ m • (aux_sym_364 D γ * G)) l b * K.aux_sym_6987 k (Pi.single l 1) f (aux_sym_47 γ y) =
      D.aux_sym_9256 (aux_sym_364 D γ) y ^ (m + k) * ∑ i, c i * ∑ l, G l b * K.aux_sym_6987 k (Pi.single l 1) (u i) y := by
  have t := fun x hx => aux_sym_822 D K _ (aux_eq_lem_10405 a).1 x hx _ ((aux_eq_lem_10405 a).2.2 x hx)
  have n := fun x hx => pow_ne_zero k (aux_sym_10665.P.aux_sym_8275 (y := x) cn a hx).1
  have q : K.aux_sym_6987 k (G · b) (aux_decl_659 D (aux_sym_364 D γ) k f) y = ∑ i, c i * K.aux_sym_6987 k (G · b) (u i) y :=
    aux_sym_3244 (fun i => complex_analytic_lem_29 K hy ((it D _).1.1 (hu i).1 y hy)) (Eventually.mono (nhds_mem_lem_3 K aux_lem_29820 hy one_ne_zero) (by
      rintro ⟨s, _⟩ ⟨-, x, hx, rfl⟩
      simp only [aux_eq_lem_9416 K hx, aux_decl_659, (t x hx).1, e x hx, mul_div_cancel_left₀ _ (n x hx), Finset.mul_sum _ _ (s ^ k),
        mul_left_comm (s ^ k)])) _
  rw [((t y hy).2.2.2 k f ((it D _).1.1 hf.1 _ (aux_sym_9938 a hy))).2, aux_decl_659, (t y hy).1, div_eq_iff (n y hy), sum_eq_of_complex_lem_12 K aux_sym_4658] at q
  simp only [sum_eq_of_complex_lem_12 K aux_sym_4658 (G · b)] at q
  rw [pow_add, mul_assoc, mul_comm (_ ^ k), ← q, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
variable (ch : N.aux_sym_8136) (aux_sym_1524 : N.auxDef_11238)
include ch aux_sym_1524
theorem aux_sym_304 : D.aux_sym_68 y * (E D y * K.B.map star) = E D y * K.B.map star ∧
    E D y * K.B.map star * (K.A.map star * D.aux_sym_68 y) = D.aux_sym_68 y ∧ K.A.map star * (E D y * K.B.map star) = 1 := by
  obtain ⟨p, q⟩ := aux_eq_lem_15190 K
  have b : D.aux_sym_68 D.y₀ * K.B.map star = K.B.map star := by rw [p, Matrix.mul_assoc, q, Matrix.mul_one]
  have a : K.A.map star * D.aux_sym_68 D.y₀ = K.A.map star := by rw [p, ← Matrix.mul_assoc, q, Matrix.one_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [← b, ← Matrix.mul_assoc (E D y), ← Matrix.mul_assoc, (aux_lem_6142 ch aux_sym_1524 hy).a]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (K.B.map star), ← p, aux_sym_10665.P.aux_sym_9366 ch aux_sym_1524 hy,
      mul_nonsing_inv_cancel_left _ _ (aux_lem_6142 ch aux_sym_1524 hy).u]
  · rw [← a, Matrix.mul_assoc, ← Matrix.mul_assoc (D.aux_sym_68 _), (aux_sym_7565 ch aux_sym_1524 hy).2.2, b, q]
theorem aux_sym_7649 {G : aux_sym_5046 D.n ℂ} (h : (1 - D.aux_sym_68 y) * G * D.aux_sym_68 D.y₀ = 0) :
    G * K.B.map star = E D y * K.B.map star * (K.A.map star * G * K.B.map star) := by
  have e := congrArg (· * K.B.map star) h
  simp only [(aux_eq_lem_15190 K).1, Matrix.mul_assoc, (aux_eq_lem_15190 K).2, Matrix.mul_one, Matrix.zero_mul, Matrix.sub_mul, Matrix.one_mul,
    sub_eq_zero] at e
  rw [Matrix.mul_assoc (K.A.map star), e, ← Matrix.mul_assoc (K.A.map star), ← Matrix.mul_assoc (E D y * _), (aux_sym_304 K hy ch aux_sym_1524).2.1]
end

theorem aux_sym_376 (ch : N.aux_sym_8136) (aux_sym_1524 : N.auxDef_11238) (cn : aux_sym_10665.auxDef_10560) (lv : F.aux_sym_3085) (aux_sym_6886 : aux_sym_10665.complexDef_430) (it : auxDef_4442) (aux_sym_4658 : complexDef_624) (aux_sym_822 : aux_sym_7375) : auxDef_11178 := by
  intro D K k r θ bs
  have ia := fun γ h => (((lv D 3).1 γ).1 h).1
  have d1 : ∀ γ ∈ D.aux_sym_5807 3, (aux_sym_364 D γ).det = 1 := fun γ h => aux_lem_25567 γ (((lv D 3).1 γ).1 h).2
  have aux_sym_4243 := fun j (f : aux_sym_6710 D) (a : f ∈ aux_sym_10006 D) (b : ∀ γ ∈ D.aux_sym_5807 3, ∀ y ∈ D.X, f (aux_sym_47 γ y) = D.aux_sym_9256 (aux_sym_364 D γ) y ^ (k * j) * f y) =>
    bs.2.2.2.2 j f ⟨a, b⟩
  have h1 := fun m G (h : AuxNs223 D (k * m) G) => aux_sym_4243 (m * D.n) _ (matrix_det_mem_of_subalgebra_lem h.1).1 fun γ a y b => by
    simp only [(h.2 y b).2 γ a, det_smul, det_mul, d1 γ a, one_mul, Fintype.card_fin, ← pow_mul, mul_assoc]
  have aux_sym_3558 := (aux_sym_4658 D K).2.2.2.1
  refine ⟨?_, fun m G h => ?_⟩
  · choose P _ hP using fun a : {a : ℕ × (aux_sym_3583 D.n ℝ → aux_sym_5046 D.n ℂ) // AuxNs223 D (k * a.1) a.2} => h1 _ _ a.2
    obtain ⟨T, t1, t2⟩ := AuxNs334 P
    refine ⟨_, t1.image Subtype.val, fun _ ⟨a, _, e⟩ => e ▸ a.2, fun y hy => ?_⟩
    obtain ⟨m, hm⟩ := eventually_atTop.1 (aux_sym_6886 D 3 three_pos dvd_rfl y hy)
    obtain ⟨G, g1, g2, aux_sym_8244⟩ := hm (k * m) (Nat.le_mul_of_pos_left m bs.2.1)
    obtain ⟨a, u, v⟩ := t2 (θ y) ⟨(m, G), g1, aux_sym_8244⟩ ((hP _ y hy).symm.trans_ne g2)
    exact ⟨a, ⟨a, u, rfl⟩, (hP a y hy).trans_ne v⟩
  have aux_sym_10106 := fun j w (F : aux_sym_3583 D.n ℝ → aux_sym_5046 D.n ℂ) (e : k * j = k * m * (D.n - 1) + w) (a : ∀ i j, (F · i j) ∈ aux_sym_10006 D)
      (b : ∀ y ∈ D.X, ∀ γ ∈ D.aux_sym_5807 3, F (aux_sym_47 γ y) = D.aux_sym_9256 (aux_sym_364 D γ) y ^ w • (aux_sym_364 D γ * F y)) i l =>
    aux_sym_4243 j (fun y => ((G y).adjugate * F y) i l) (aux_sym_5776 ((matrix_det_mem_of_subalgebra_lem h.1).2 i) fun p => a p l) fun γ u y v => by
      simp only [(h.2 y v).2 γ u, b y v γ u, adjugate_smul, adjugate_mul_distrib, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_assoc (G y).adjugate, ← Matrix.mul_assoc (aux_sym_364 D γ).adjugate, adjugate_mul, d1 γ u, one_smul,
        Matrix.one_mul, Matrix.smul_apply, smul_eq_mul, Fintype.card_fin, e]
      ring
  refine ⟨h1 m G h, aux_sym_4243 _ _ (pow_mem (matrix_det_mem_of_subalgebra_lem (F := fun y => K.A.map star * G y * K.B.map star) fun i j => aux_sym_5776
    (fun l => aux_sym_5776 (fun _ => (aux_sym_10006 D).algebraMap_mem _) fun p => h.1 p l) fun _ => (aux_sym_10006 D).algebraMap_mem _).1 k)
    fun γ u y v => ?_, fun a => ⟨fun i => aux_sym_4243 _ _ (aux_sym_5776 (fun l => h.1 l a) fun l => aux_sym_3558 _ _ _ (bs.2.2.1 i).1) fun γ u y v => ?_,
      fun i j => ?_⟩⟩
  · have e : K.A.map star * (aux_sym_364 D γ * G y) * K.B.map star =
        K.A.map star * aux_sym_364 D γ * E D y * K.B.map star * (K.A.map star * G y * K.B.map star) := by
      simpa only [Matrix.mul_assoc] using congrArg (K.A.map star * aux_sym_364 D γ * ·) (aux_sym_7649 K v ch aux_sym_1524 (h.2 y v).1)
    show (K.A.map star * G (aux_sym_47 γ y) * K.B.map star).det ^ k = _ * (K.A.map star * G y * K.B.map star).det ^ k
    rw [(h.2 y v).2 γ u, Matrix.mul_smul, Matrix.smul_mul, det_smul, e, det_mul, ← ((aux_sym_4658 D K).2.2.2.2 y v).1, Fintype.card_fin]
    ring
  · simp only [(h.2 y v).2 γ u]
    simpa only [Finset.univ_unique, Finset.sum_singleton, one_mul, Nat.mul_succ] using sum_of_complex_lem_27 K v cn it aux_sym_4658 aux_sym_822 (ia γ u)
      (u := fun _ : Unit => (θ · i)) (c := fun _ => 1) (bs.2.2.1 i).1 (fun _ => (bs.2.2.1 i).1) (fun x hx => by
        rw [Fintype.sum_unique, one_mul]
        exact (bs.2.2.1 i).2 γ u x hx) (G y) a
  have e : k * (m * (D.n + 1)) = k * m * (D.n - 1) + (k * m + k * m) := by
    rw [show D.n + 1 = D.n - 1 + 2 by have := a.pos; omega]
    ring
  refine ⟨aux_sym_10106 _ _ _ e (fun i j => aux_sym_5776 (fun l => h.1 l a) fun l => aux_sym_3558 _ _ _ (h.1 i j)) (fun y v γ u => Matrix.ext fun i j => ?_) i j,
    ?_, fun m' G' h' => aux_sym_10106 _ _ G' (by ring) h'.1 (fun y v => (h'.2 y v).2) i j⟩
  · simp only [(h.2 y v).2 γ u]
    exact sum_of_complex_lem_27 K v cn it aux_sym_4658 aux_sym_822 (ia γ u) (h.1 i j) (fun p => h.1 p j)
      (fun x hx => congrFun (congrFun ((h.2 x hx).2 γ u) i) j) (G y) a
  · simp only [Matrix.mul_assoc]
    refine aux_sym_10106 _ _ (fun y => ad D.L ℂ (G y · a) * G y) e (N.MatrixDetNs5.aux_sym_5904.mul (N.MatrixDetNs5.aux_sym_9621.ad fun l => h.1 l a) h.1) (fun y v γ u => ?_) i j
    simp only [(h.2 y v).2 γ u]
    refine (congrArg (· * _) (L.aux_sym_8511 _ (aux_sym_364 D γ *ᵥ (G y · a)))).trans ?_
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_add, ← Matrix.mul_assoc, (aux_eq_lem_10405 (ia γ u)).1.2]

variable {θ : aux_sym_3583 D.n ℝ → Fin r → ℂ} {G : aux_sym_3583 D.n ℝ → aux_sym_5046 D.n ℂ}
theorem aux_sym_3958 (ch : N.aux_sym_8136) (aux_sym_1524 : N.auxDef_11238) (it : auxDef_4442) (aux_sym_4658 : complexDef_624) (aux_sym_4960 : auxDef_11178) (bs : AuxStruct50 3 k θ) (h : AuxNs223 D (k * m) G) :
    (∀ x ∈ D.X, (∀ i, complexEventuallyNhdsDef_25 D (θ · i) x) ∧ ∀ a b, complexEventuallyNhdsDef_25 D (G · a b) x) ∧
      ∃ Q : aux_sym_7951 D.n r, ∀ q ∈ aux_sym_10149 K D.X, aux_sym_8085 K Q k m (.id ℂ) 1 θ G (aux_sym_165 K · q) q := by
  have h0 := fun x hx => And.intro (fun i => (it D _).1.1 (bs.2.2.1 i).1.1 x hx) fun a b => (it D _).1.1 (h.1 a b).1 x hx
  obtain ⟨⟨aux_sym_918, a1, aux_sym_8407⟩, ⟨aux_sym_3199, a2, aux_sym_6691⟩, c⟩ := (aux_sym_4960 D K k r θ bs).2 m G h
  choose aux_sym_7320 a3 aux_sym_5404 using fun a => (c a).1
  choose aux_sym_2948 aux_sym_6438 aux_sym_9087 using fun a i j => ((c a).2 i j).1
  choose aux_sym_2651 aux_sym_6135 aux_sym_7089 using fun a i j => ((c a).2 i j).2.1
  refine ⟨h0, ⟨aux_sym_918, aux_sym_3199, aux_sym_7320, aux_sym_2948, aux_sym_2651⟩, ?_⟩
  rintro ⟨s, _⟩ ⟨s0, y, hy, rfl⟩
  simp only [aux_sym_8085, aux_sym_165, aux_eq_lem_9416 K hy, aux_lem_7476 K hy, aux_eq_lem_14565 K hy aux_sym_4658 ((h0 y hy).1 _), aux_eq_lem_14565 K hy aux_sym_4658 ((h0 y hy).2 _ _), one_mulVec,
    mul_zero, zero_mul, zero_add]
  refine aux_sym_10109.smul (Q := ⟨aux_sym_918, aux_sym_3199, aux_sym_7320, aux_sym_2948, aux_sym_2651⟩) (t := θ y) (g := G y) (dt := fun l i => K.aux_sym_6987 k (Pi.single l 1) (θ · i) y)
    (dg := fun l i j => K.aux_sym_6987 (k * m) (Pi.single l 1) (G · i j) y) (ω := fun L => (L * (E D y * K.B.map star)).det)
    ⟨aux_sym_8407 y hy, fun L => ?_, (aux_sym_5404 · · y hy), (aux_sym_9087 · · · y hy), (aux_sym_7089 · · · y hy)⟩ a1 a2 a3 aux_sym_6438 aux_sym_6135 s0
  show (L * G y * K.B.map star).det ^ k = eval (θ y) aux_sym_3199 * (L * (E D y * K.B.map star)).det ^ k
  rw [← aux_sym_6691 y hy, Matrix.mul_assoc L, aux_sym_7649 K hy ch aux_sym_1524 (h.2 y hy).1, ← Matrix.mul_assoc L, det_mul, mul_pow, mul_comm]

abbrev aux_decl_347 (k m : ℕ) (θ : aux_sym_3583 D.n ℝ → Fin r → ℂ) (G : aux_sym_3583 D.n ℝ → aux_sym_5046 D.n ℂ) (w : aux_sym_5046 D.n ℂ) :=
  aux_sym_425 (fun i => K.hat k (θ · i)) (fun i j => K.hat (k * m) (G · i j)) w⁻¹
theorem aux_sym_205 (aux_sym_4658 : complexDef_624) (Q : aux_sym_7951 D.n r) (k m : ℕ) : ∃ R : ℂ × aux_sym_3583 D.n ℂ → _ → MvPolynomial (Fin r ⊕ (Fin D.n × Fin D.n) ⊕ Unit) ℂ,
    ∀ (σ : ℂ →+* ℂ) h θ G S (w : aux_sym_5046 D.n ℂ), w.det = 1 → AuxNs231 D S →
      (∀ x ∈ S, (∀ i, complexEventuallyNhdsDef_25 D (θ · i) x) ∧ ∀ a b, complexEventuallyNhdsDef_25 D (G · a b) x) → (∀ q ∈ aux_sym_10149 K S, ∃ ω, aux_sym_8085 K Q k m σ h θ G ω q) →
      ∀ s ≠ 0, ∀ x ∈ S, (G x).det ≠ 0 → ∀ j, AnalyticAt ℂ (aux_decl_347 K k m θ G w j) (s, K.cd x) ∧ ∀ z : ℂ × aux_sym_3583 D.n ℂ,
        aux_sym_3308 K.V (σ z.1, (h * w) *ᵥ (σ ∘ z.2)) (aux_decl_347 K k m θ G w j) =ᶠ[𝓝 (s, K.cd x)]
          fun q => eval₂ σ (aux_decl_347 K k m θ G w · q) (R z j) := by
  refine (aux_decl_17 (E := ℂ × (Fin K.N → ℂ)) Q D.L.c (K.B.map star) k (k * m)).imp fun R hR σ h θ G S w aux_sym_3055 op ho aux_sym_6198 s s0 x hx d => ?_
  have hX := (op x hx).1
  simp only [← mulVec_mulVec]
  refine hR σ _ (fun z => K.V (z.1, h *ᵥ z.2)) _ _ w aux_sym_3055
    (fun q => (((aux_sym_4658 D K).2.1 q).1.mk' ∘ₗ LinearMap.prodMap .id h.mulVecLin).isLinear) (fun i => complex_analytic_lem_29 K hX ((ho x hx).1 i))
    (fun i j => complex_analytic_lem_29 K hX ((ho x hx).2 i j)) ((congrArg det (eq_of_complex_lem_844 K hX G)).trans_ne ((det_smul _ _).trans_ne
      (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ s0)) d))) (Eventually.mono (nhds_mem_lem_3 K op hx s0) fun q hq => ⟨aux_sym_6198 q hq, ?_⟩)
  obtain ⟨s, _⟩ := q
  obtain ⟨-, x, hx, rfl⟩ := hq
  exact ⟨fun i => aux_decl_153 K (op x hx).1 aux_sym_4658 ((ho x hx).1 i) h, fun i j => aux_decl_153 K (op x hx).1 aux_sym_4658 ((ho x hx).2 i j) h⟩
theorem aux_sym_4696 (z : ℂ × aux_sym_3583 D.n ℂ) : (RingHom.id ℂ z.1, (1 * 1 : aux_sym_5046 D.n ℂ) *ᵥ (RingHom.id ℂ ∘ z.2)) = z :=
  Prod.ext rfl (by rw [mul_one, one_mulVec]; rfl)

end aux_sym_6671.aux_sym_2962.S
