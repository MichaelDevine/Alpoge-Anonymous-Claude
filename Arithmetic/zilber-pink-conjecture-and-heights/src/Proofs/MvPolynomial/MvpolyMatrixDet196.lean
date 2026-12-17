import Proofs.MvPolynomial.MvpolyMatrixDetEq66

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2962.S
open Matrix Complex Filter Topology MvPolynomial
open aux_sym_9078 (aux_sym_5591)
open aux_sym_10665.P (E aux_sym_10006 aux_lem_6142 aux_sym_7565 aux_eq_lem_10405 aux_sym_9938 aux_sym_4150)
variable {D : AuxStruct54} (K : AuxStruct76 D) {x y : aux_sym_3583 D.n ℝ} {f : aux_sym_6710 D} {k m r : ℕ} {S : Set (aux_sym_3583 D.n ℝ)} {s : ℂ}

theorem det_complex_of_matrix_lem_13 (M : Matrix (Fin K.N) (Fin D.n) ℂ) (q : ℂ × (Fin K.N → ℂ)) : AnalyticAt ℂ (fun q => (M * K.aux_sym_304 q).det) q :=
  (matrix_det_mem_of_subalgebra_lem (𝓡 := subalgebraComplexAnalyticDef q) (F := fun q => M * K.aux_sym_304 q) fun _ _ => aux_sym_5776 (fun _ => analyticAt_const) fun l => aux_sym_5776
    (N.MatrixDetNs5.aux_sym_9621.e2 (v := fun q : ℂ × (Fin K.N → ℂ) => K.B *ᵥ q.2) (fun i => aux_sym_5776 (W := fun j _ => K.B i j) (W' := fun j (q : ℂ × (Fin K.N → ℂ)) => q.2 j) (fun _ => analyticAt_const)
      (analyticAt_pi_iff.1 analyticAt_snd)) l) fun _ => analyticAt_const).1
theorem aux_lem_245 (aux_sym_4658 : complexDef_624) (s0 : s ≠ 0) (v : Fin K.N → ℂ) : Function.Surjective (K.V · (s, v)) := fun ⟨a, w⟩ => by
  have := ((aux_sym_4658 D K).2.1 (s, v)).1.map_add (a / s, 0) (0, K.B *ᵥ w)
  refine ⟨_, this.trans ?_⟩
  rw [((aux_sym_4658 D K).2.1 (s, v)).2]
  simp [AuxStruct76.V, L.aux_eq_zero_lem_1359, mul_div_cancel₀ _ s0]

variable {θ θ' : aux_sym_3583 D.n ℝ → Fin r → ℂ} {G G' : aux_sym_3583 D.n ℝ → aux_sym_5046 D.n ℂ}
theorem aux_sym_10485 (h_step_14905 : subringComplexAnalyticDef) (aux_sym_4658 : complexDef_624) (aux_sym_4350 : mvpolyTraceRingHomDef) (h_step_43162 : aux_sym_10213) (c : aux_sym_8668 D) (aux_sym_7167 : K.aux_sym_733 c k θ θ')
    (aux_sym_725 : ∀ a b, K.J c (k * m) (G · a b) (G' · a b)) (op : AuxNs231 D S) (pc : IsPreconnected S) (m0 : c.y' ∈ S)
    (ho : ∀ x ∈ S, (∀ i, complexEventuallyNhdsDef_25 D (θ' · i) x) ∧ ∀ a b, complexEventuallyNhdsDef_25 D (G' · a b) x) : ∀ q ∈ aux_sym_10149 K S,
    (∀ P, (∀ q ∈ aux_sym_10149 K D.X, eval (fun i => K.hat k (θ · i) q) P = 0) → eval₂ (c.σ : ℂ →+* ℂ) (fun i => K.hat k (θ' · i) q) P = 0) ∧
    ∀ Q, (∀ q ∈ aux_sym_10149 K D.X, aux_sym_8085 K Q k m (.id ℂ) 1 θ G (aux_sym_165 K · q) q) →
      aux_sym_8085 K Q k m c.σ c.h θ' G' (fun L => K.lam c * q.1⁻¹ * (L.map c.σ * c.h⁻¹ * K.aux_sym_304 q).det) q := fun q hq => by
  obtain ⟨⟨h_step_23764, s0⟩, a1, a2, -⟩ := h_step_14905 _ _ K.V (aux_sym_4658 D K).1 c.σ c.τ (1, K.cd c.y) (c.s, K.cd c.y')
  obtain ⟨𝒮, hS⟩ : ∃ 𝒮 : Subring ((ℂ × (Fin K.N → ℂ) → ℂ) × (ℂ × (Fin K.N → ℂ) → ℂ)), ∀ F F', (F, F') ∈ 𝒮 ↔
      K.G c F F' ∧ AnalyticOnNhd ℂ F' (aux_sym_10149 K S) := ⟨h_step_23764 ⊓ ⨅ q : aux_sym_10149 K S, (subalgebraComplexAnalyticDef q.1).toSubring.comap (RingHom.snd _ _),
    fun F F' => and_congr (s0 _) (Subring.mem_iInf.trans Subtype.forall)⟩
  have T : ∀ a ∈ 𝒮, (∀ q ∈ aux_sym_10149 K D.X, a.1 q = 0) → a.2 q = 0 := fun a u z =>
    ((hS a.1 a.2).1 u).2.eqOn_zero_of_preconnected_of_eventuallyEq_zero (z₀ := (c.s, K.cd c.y')) ((isConnected_compl_singleton_of_one_lt_rank
      (by simp) 0).isPreconnected.prod (pc.image _ (K.aux_sym_5420.2.mono fun x h => (op x h).1))) ⟨c.ok.2.2.2.1, _, m0, rfl⟩
      ((a2 _ _ ((hS a.1 a.2).1 u).1).2.2.2 ((aux_lem_245 K aux_sym_4658 c.ok.2.2.2.1 _).comp (aux_sym_4350 D K c).2.1.2)
        (Eventually.mono (nhds_mem_lem_3 K aux_lem_29820 c.ok.1 one_ne_zero) z)) hq
  have cs := fun a => (hS _ _).2 ⟨a1 a, analyticOnNhd_const⟩
  have aux_sym_5420 : ∀ k f, (∀ x ∈ S, complexEventuallyNhdsDef_25 D f x) → AnalyticOnNhd ℂ (K.hat k f) (aux_sym_10149 K S) := fun k f h => by
    rintro ⟨s, _⟩ ⟨-, x, hx, rfl⟩
    exact complex_analytic_lem_29 K (op x hx).1 (h x hx)
  have h1 := fun i => (hS _ _).2 ⟨aux_sym_7167 i, aux_sym_5420 _ _ fun x h => (ho x h).1 i⟩
  have h2 := fun i j => (hS _ _).2 ⟨aux_sym_725 i j, aux_sym_5420 _ _ fun x h => (ho x h).2 i j⟩
  have h3 : ∀ l F F', (F, F') ∈ 𝒮 → (aux_sym_3308 K.V (0, 1 *ᵥ Pi.single l 1) F, aux_sym_3308 K.V (0, c.h *ᵥ Pi.single l 1) F') ∈ 𝒮 :=
    fun l F F' u => by
      have e : c.τ (0, 1 *ᵥ Pi.single l 1) = (0, c.h *ᵥ Pi.single l 1) := Prod.ext (map_zero c.σ)
        (congrArg (c.h *ᵥ ·) (funext fun i => by simp [Pi.single_apply, one_apply, apply_ite c.σ]))
      exact (hS _ _).2 ⟨e ▸ (a2 _ _ ((hS _ _).1 u).1).1 _, fun q h => complex_analytic_lem_83 (((hS _ _).1 u).2 q h) ((aux_sym_4658 D K).1 _ _)⟩
  refine ⟨fun P => T _ (aux_mem_lem_410 (σ := c.σ) cs h1 P), fun Q => aux_sym_79 (Q := Q) (α := D.L.c) (B := K.B.map star) (k := k) (σ := c.σ) (ω := aux_sym_165 K) (ω' := fun L q => K.lam c * q.1⁻¹ *
    (L.map c.σ * c.h⁻¹ * K.aux_sym_304 q).det) cs T h1 h2 (fun l i => h3 l _ _ (h1 i)) (fun l i j => h3 l _ _ (h2 i j)) fun L =>
      (hS _ _).2 ⟨?_, fun q h => (analyticAt_const.mul (analyticAt_fst.inv h.1)).mul (det_complex_of_matrix_lem_13 K _ q)⟩⟩
  obtain ⟨f1, f2, aux_sym_2616⟩ := h_step_43162 D K c
  exact (a2 _ _ ((s0 _).1 (mul_mem ((s0 (_, _)).2 ((a2 _ _ aux_sym_2616).2.1 one_ne_zero)) (aux_sym_4457 (σ := c.σ) (fun a => (s0 _).2 (a1 a))
    (fun i a => (s0 (_, _)).2 (f2 i a)) L)))).2.2.1 _ _ .rfl
      (((det_complex_of_matrix_lem_13 K _ _).continuousAt.eventually_ne f1).mono fun q h => aux_sym_9247 h _ _ _ _ _)

theorem aux_sym_1704 (ch : N.aux_sym_8136) (aux_sym_1524 : N.auxDef_11238) (h_step_14905 : subringComplexAnalyticDef) (aux_sym_4658 : complexDef_624) (aux_sym_4350 : mvpolyTraceRingHomDef) (aux_sym_4960 : auxDef_11178) (it : auxDef_4442) (h_step_43162 : aux_sym_10213) : auxDef_11956 := by
  intro D K k r θ bs c θ' m G G' S hG aux_sym_7167 aux_sym_725 op pc m0 ho x hx
  have sp := aux_sym_10485 K h_step_14905 aux_sym_4658 aux_sym_4350 h_step_43162 c aux_sym_7167 aux_sym_725 op pc m0 ho
  have hX := (op x hx).1
  refine ⟨fun 𝒯 b ⟨T, t1, t2⟩ n => ?_, fun y hy d ⟨a, a0, e⟩ => ?_⟩
  · obtain ⟨y, hy, s, s0, e⟩ := b.model.image (c.σ.symm ∘ θ' x) (fun z => n (funext fun i => by simpa using congrFun z i))
      ⟨T, t1, (map_prod c.σ.symm _ _).symm.trans_ne ((map_ne_zero _).2 t2)⟩ fun j P p z => by
        have := (sp (1, K.cd x) ⟨one_ne_zero, x, hx, rfl⟩).1 P (by
          rintro ⟨s, _⟩ ⟨-, x, hx, rfl⟩
          simp only [aux_eq_lem_9416 K hx]
          exact (aux_sym_4595 p _ (θ x)).trans (by rw [z x hx, mul_zero]))
        simp only [aux_eq_lem_9416 K hX, one_pow, one_mul] at this
        refine (map_eq_zero (c.σ : ℂ →+* ℂ)).1 ((eval₂_comp_left _ (.id ℂ) _ P).trans (Eq.trans ?_ this))
        exact congrArg (eval₂ _ · P) (funext fun i => c.σ.apply_symm_apply _)
    refine ⟨y, hy, (c.σ s)⁻¹, by simpa using s0, funext fun i => (eq_inv_mul_iff_mul_eq₀ (by simpa using s0)).2 ?_⟩
    exact (map_mul c.σ _ _).symm.trans (c.σ.symm_apply_eq.1 (congrFun e i)).symm
  obtain ⟨s, rfl⟩ := IsAlgClosed.exists_pow_nat_eq a bs.2.1
  have s0 := ne_zero_pow bs.2.1.ne' a0
  obtain ⟨ho', Q, hQ⟩ := aux_sym_3958 K ch aux_sym_1524 it aux_sym_4658 aux_sym_4960 bs hG
  obtain ⟨R, hR⟩ := aux_sym_205 K aux_sym_4658 Q k m
  have aux_sym_4369 : (fun i => K.hat k (θ' · i) (s, K.cd x)) = c.σ ∘ fun i => K.hat k (θ · i) (1, K.cd y) := by
    simp only [aux_eq_lem_9416 K hX, aux_eq_lem_9416 K hy, one_pow, one_mul]
    exact e.symm
  have aux_sym_7370 := (sp (s, K.cd x) ⟨s0, x, hx, rfl⟩).2 Q hQ
  rw [aux_sym_8085, aux_sym_4369] at aux_sym_7370
  have eg := (eq_of_complex_lem_844 K (k := k * m) (s := 1) hy G).trans (by rw [one_pow, one_smul] : _ = G y)
  obtain ⟨w, aux_sym_3055, aux_sym_2416, aux_sym_9490, aux_sym_4648, h_step_39768⟩ := aux_sym_296 c.σ bs.2.1 (hQ (1, K.cd y) ⟨one_ne_zero, y, hy, rfl⟩) aux_sym_7370
    ((congrArg det (eq_of_complex_lem_844 K hX G')).trans_ne ((det_smul _ _).trans_ne (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ s0)) d)))
    (mul_ne_zero (aux_sym_4350 D K c).1 (inv_ne_zero s0)) c.ok.2.2.1.1 (aux_eq_lem_15190 K).2
    (by simp only [aux_sym_165, aux_lem_7476 K hy, (aux_sym_304 K hy ch aux_sym_1524).2.2, det_one, inv_one, one_mul])
    ((congrArg _ (aux_lem_7476 K hX)).trans (aux_sym_304 K hX ch aux_sym_1524).2.2) (eg.symm ▸ aux_sym_7649 K hy ch aux_sym_1524 (hG.2 y hy).1) fun _ => rfl
  have aux_sym_2875 := aux_sym_2416
  rw [eg, eq_of_complex_lem_844 K hX] at aux_sym_2875
  have d1 : (G y).det ≠ 0 := fun z => mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ s0)) d (by
    rw [← det_smul, ← aux_sym_2875, det_mul]
    exact mul_eq_zero_of_right _ ((c.σ.map_det _).symm.trans (by rw [z, map_zero])))
  have c1 := hR (.id ℂ) 1 θ G _ 1 det_one aux_lem_29820 ho' (fun q h => ⟨_, hQ q h⟩) 1 one_ne_zero y hy d1
  have c2 := hR c.σ c.h θ' G' S w aux_sym_3055 op ho (fun q h => ⟨_, (sp q h).2 Q hQ⟩) s s0 x hx d
  simp only [aux_sym_4696] at c1
  refine ⟨⟨c.σ, y, x, c.h * w, s, hy, hX, N.MatrixDetNs5.aux_sym_2164 c.ok.2.2.1 ⟨aux_sym_3055 ▸ isUnit_one, aux_sym_9490⟩, s0, ?_⟩, rfl, rfl, rfl,
    fun i => (h_step_14905 _ _ K.V (aux_sym_4658 D K).1 _ _ _ _).2.2.2.1 (Set.range (fun j => (aux_decl_347 K k m θ G 1 j, aux_decl_347 K k m θ' G' w j)) ∪
      Set.range fun a : ℂ => (fun _ => a, fun _ => c.σ a)) ?_ (_, _) (.inl ⟨.inl i, rfl⟩), ?_, ?_⟩
  · have : D.aux_sym_68 x * (c.h * w * (E D y * K.B.map star).map c.σ) = c.h * w * (E D y * K.B.map star).map c.σ := by
      rw [aux_sym_4648, aux_lem_7476 K hX, ← Matrix.mul_assoc (D.aux_sym_68 x), (aux_sym_304 K hX ch aux_sym_1524).1]
    rw [← (aux_sym_304 K hy ch aux_sym_1524).2.1, Matrix.map_mul (L := E D y * K.B.map star), Matrix.mul_assoc (D.aux_sym_68 x),
      ← Matrix.mul_assoc (c.h * w), ← Matrix.mul_assoc (D.aux_sym_68 x), this]
  · rintro _ (⟨j, rfl⟩ | ⟨a, rfl⟩)
    · exact ⟨(c1 j).1, (c2 j).1, val aux_sym_4369 aux_sym_3055 aux_sym_2416 j, fun z => ⟨_, aux_mem_lem_410 (σ := c.σ) (fun a => Subring.subset_closure (.inr ⟨a, rfl⟩))
        (fun j => Subring.subset_closure (.inl ⟨j, rfl⟩)) (R z j), (c1 j).2 z, (c2 j).2 z⟩⟩
    · exact ⟨analyticAt_const, analyticAt_const, rfl, fun z => ⟨0, zero_mem _, .of_forall fun _ => by simp [aux_sym_3308],
        .of_forall fun _ => by simp [aux_sym_3308]⟩⟩
  · show c.h * w * (G y).map c.σ = s ^ (k * m) • (c.h * G' x)
    rw [mul_assoc, aux_sym_2875, Matrix.mul_smul]
  · refine (mul_pow _ _ _).trans ((congrArg (s ^ k * ·) h_step_39768).trans ?_)
    simp only [← mul_pow, mul_comm s, inv_mul_cancel_right₀ s0]

end aux_sym_6671.aux_sym_2962.S
