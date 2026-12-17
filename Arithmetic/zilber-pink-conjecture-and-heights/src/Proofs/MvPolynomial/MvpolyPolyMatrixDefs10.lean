import Proofs.Derivation.DerivationPolyMatrixDefs
import Proofs.MvPolynomial.MvpolyPolySubmoduleLe7
import Proofs.IntermediateField.IntermediateFieldMatrixSubmoduleIff4

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_67.G
open Matrix Complex MvPolynomial aux_sym_6671.aux_sym_10665 aux_sym_6671.aux_sym_10665.P
open aux_sym_9078 (aux_sym_5591)
open aux_sym_6671.aux_sym_298 (AuxStruct68)
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38 aux_sym_3395)
variable {D D' : AuxStruct54} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {β : Matrix (Fin D.n) (Fin D'.n) ℚ} {M N w : ℕ} {j : aux_sym_3583 D.n ℝ → ℂ}
  {f : aux_sym_3583 D'.n ℝ → ℂ} {F : aux_decl_241 D}

structure aux_sym_9608 (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (j : aux_sym_3583 D.n ℝ → ℂ) : Prop where
  (m : j ∈ D.aux_sym_4913) (aux_sym_3 : j⁻¹ ∈ D.aux_sym_4913) (nz : ∀ y ∈ D.X, j y ≠ 0)
  aux_sym_7843 : ∀ g g', D.AuxNs199 D g → D'.AuxNs199 D' g' → α * g = g' * α → ∀ y ∈ D.X, D'.aux_sym_9256 (aux_decl_38 g') (aux_sym_79 α y) * j y = j (aux_sym_79 g y) * D.aux_sym_9256 (aux_decl_38 g) y
  wr : ∀ (c : AuxStruct68 D) (c' : AuxStruct68 D'), ∃ (e : c'.N + 1 = c.N + 1) (s : ℂ), s ≠ 0 ∧ ∀ f, (∀ i, f i ∈ D'.aux_sym_4913) → ∀ y ∈ D.X,
    aux_sym_2902.aux_decl_357 c (fun i x => f i (aux_sym_79 α x)) y * j y = s * aux_sym_2902.aux_decl_357 c' (f ∘ Fin.cast e) (aux_sym_79 α y)
variable (α j) in
def aux_sym_360 (w : ℕ) (f : aux_sym_3583 D'.n ℝ → ℂ) (F : aux_decl_241 D) : Prop := ∀ y : D.X, F.1 y = f (aux_sym_79 α y.1) * (j y)⁻¹ ^ w
theorem ext {F G : aux_decl_241 D} (h : ∀ y, ev y F = ev y G) : F = G := Subtype.ext (funext h)
theorem of_complex_lem_674 {κ : Type} {a b : κ → ℂ} (h : aux_sym_5591 a b) {s t : ℂ} (s0 : s ≠ 0) (t0 : t ≠ 0) : aux_sym_5591 (fun i => a i * s) fun i => b i * t := by
  obtain ⟨r, aux_sym_6612, rfl⟩ := h
  exact ⟨r * t / s, div_ne_zero (mul_ne_zero aux_sym_6612 t0) s0, funext fun i => by simp only [Pi.smul_apply, smul_eq_mul]; field_simp⟩
theorem aux_sym_299 {W E s t a l : ℂ} {n : ℕ} (k : W ^ w = a * E) (e : s = t ^ w * a) :
    E * (s * l ^ w) ^ (n * w + 1) = ((s * l ^ w) ^ n * (t * W * l)) ^ w := by
  rw [mul_pow _ (t * W * l), mul_pow _ l, mul_pow t, k, ← mul_assoc _ a, ← e, pow_succ, pow_mul]
  ring
theorem aux_ne_zero_lem_497 (a : aux_sym_3344) {y : a.Y} {f : Fin (a.n + 1) → a.H} (h : a.ev y (a.aux_decl_357 f) ≠ 0) :
    ∃ σ : Fin (a.n + 1) → Fin (a.n + 1), a.ev y (f (σ 0) * a.aux_decl_357 (f ∘ σ)) ≠ 0 := by
  obtain ⟨i, k⟩ := not_forall.1 fun z : ∀ i, a.ev y (f i) = 0 => h (((a.ev y).map_det _).trans (det_eq_zero_of_column_eq_zero 0 z))
  refine ⟨Equiv.swap 0 i, ?_⟩
  rw [Equiv.swap_apply_left, show a.aux_decl_357 (f ∘ Equiv.swap 0 i) = _ * a.aux_decl_357 f from det_permute (Equiv.swap 0 i)
    (of fun i => Fin.cons (f i) fun p => a.d p (f i) : Matrix (Fin (a.n + 1)) (Fin (a.n + 1)) a.H), map_mul, map_mul, map_intCast]
  exact mul_ne_zero k (mul_ne_zero (Int.cast_ne_zero.2 (Units.ne_zero _)) h)
variable (c : AuxStruct68 D) (Y : aux_sym_10496) (aux_sym_4077 : complexEventuallyNhdsDef_7) (h : AuxNs5709 D D' α β) (J : aux_sym_9608 α j)
theorem aux_lem_12619 (g : aux_sym_4202 D) : (aux_sym_10990 c Y aux_sym_4077).j g ^ w * (aux_sym_10990 c Y aux_sym_4077).π g F = F ↔ ∀ y : D.X, F.1 (g • y) = D.aux_sym_9256 (aux_decl_38 g.1.1) y ^ w * F.1 y := by
  have : ∀ y : D.X, ev (g • y) ((aux_sym_9735 c Y g).det ^ w * aux_decl_11 c Y g⁻¹ F) = D.aux_sym_9256 (aux_decl_38 g.1.1) y ^ w * F.1 y := fun y => by
    rw [map_mul, map_pow, det_eq_lem_29]; exact congrArg (_ * F.1 ·) (inv_smul_smul g y)
  exact ⟨fun e y => (congrArg (ev (g • y)) e).symm.trans (this y), fun e => ext ((MulAction.surjective g).forall.2 fun y =>
    (this y).trans (e y).symm)⟩
theorem aux_eq_lem_521 (f : Fin (c.N + 1) → aux_decl_241 D) (y : D.X) : ev y ((aux_sym_10990 c Y aux_sym_4077).aux_decl_357 f) = aux_sym_2902.aux_decl_357 c (fun i => aux_sym_6249 (f i).1) y :=
  ((ev y).map_det _).trans (congrArg det (Matrix.ext fun i => Fin.cases (eq_of_complex_lem_899 (f i).1 y.2).symm fun _ => rfl))
include h
theorem aux_sym_625 {x} (m : x ∈ D'.X) : ∃ y : D.X, aux_sym_79 α y.1 = x := ⟨⟨aux_sym_79 β x, h.2.1.2 x m⟩, h.symm.aux_sym_6869 x⟩
theorem inj {y y' : D.X} (e : aux_sym_79 α y.1 = aux_sym_79 α y'.1) : y = y' := Subtype.ext ((h.aux_sym_6869 _).symm.trans ((congrArg _ e).trans (h.aux_sym_6869 _)))
theorem aux_mem_lem_208 (p : 0 < M) : h.AuxNs34 M ∈ (aux_sym_10990 c Y aux_sym_4077).Op := aux_lem_1272.aux_sym_56 h p
theorem aux_le_lem_10259 {A} (o : A ∈ (aux_sym_10990 c Y aux_sym_4077).Op) (M : ℕ) : ∃ N, 0 < N ∧ h.AuxNs34 (M * N) ≤ A :=
  let ⟨_, p, l⟩ := o; (h.aux_sym_56 aux_lem_1272 p).imp fun N k => ⟨k.1, (h.le (dvd_mul_left N M)).trans (k.2.trans l)⟩
include Y J
theorem aux_lem_13450 (m : f ∈ D'.aux_sym_4913) (w : ℕ) : ∃ F, aux_sym_360 α j w f F := ⟨mk ((aux_sym_10006 D).mul_mem (mem_of_complex_lem_159 (Y.aux_sym_1771 D).choose (Y.aux_sym_1771 D').choose Y.hc Y.ce h.1 m)
  ((aux_sym_10006 D).pow_mem J.aux_sym_3 w)), fun _ => rfl⟩
theorem aux_mem_lem_659 (F : aux_decl_241 D) (w : ℕ) : ∃ f ∈ D'.aux_sym_4913, aux_sym_360 α j w f F := ⟨_, mem_of_complex_lem_159 (Y.aux_sym_1771 D').choose (Y.aux_sym_1771 D).choose Y.hc Y.ce h.2.1
  ((aux_sym_10006 D).mul_mem (aux_mem_lem_1173 F) ((aux_sym_10006 D).pow_mem J.m w)), fun y => by
    simp only [h.aux_sym_6869, Pi.mul_apply, Pi.pow_apply, eq_of_complex_lem_899 _ y.2, inv_pow, mul_inv_cancel_right₀ (pow_ne_zero w (J.nz _ y.2))]⟩
theorem aux_decl_3 (p : aux_sym_360 α j w f F) (γ : D'.aux_sym_5807 1) : (aux_sym_10990 c Y aux_sym_4077).j (h.lam γ) ^ w * (aux_sym_10990 c Y aux_sym_4077).π (h.lam γ) F = F ↔
    ∀ x ∈ D'.X, f (aux_sym_47 γ.1 x) = D'.aux_sym_9256 (aux_sym_364 D' γ.1) x ^ w * f x := by
  have : ∀ y : D.X, F.1 (h.lam γ • y) = D.aux_sym_9256 (aux_decl_38 (h.lam γ).1.1) y ^ w * F.1 y ↔
      f (aux_sym_47 γ.1 (aux_sym_79 α y.1)) = D'.aux_sym_9256 (aux_sym_364 D' γ.1) (aux_sym_79 α y.1) ^ w * f (aux_sym_79 α y.1) := fun y => by
    have e : D'.aux_sym_9256 (aux_decl_38 (aux_sym_3395 γ.1.1)) _ * _ = j (h.lam γ • y).1 * _ := J.aux_sym_7843 _ _ (aux_lem_5810 _).aux_sym_369 (aux_lem_10051 γ.2) (h.aux_iff_lem_820.1 rfl) _ y.2
    rw [p, p, h.aux_eq_lem_1348, show aux_sym_364 D' γ.1 = aux_decl_38 (aux_sym_3395 γ.1.1) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm,
      (eq_mul_inv_iff_mul_eq₀ (J.nz _ y.2)).2 e, inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero w (J.nz _ (h.lam γ • y).2))]
    exact Eq.congr_right (by ring)
  exact (aux_lem_12619 c Y aux_sym_4077 _).trans ⟨fun e x m => (aux_sym_625 h m).elim fun y k => k ▸ (this y).1 (e y), fun e y => (this y).2 (e _ (h.1.2 _ y.2))⟩
theorem aux_iff_lem_414 (m : f ∈ D'.aux_sym_4913) (p : aux_sym_360 α j w f F) : (aux_sym_10990 c Y aux_sym_4077).AuxStruct153 (h.AuxNs34 N) w F ↔ D'.AuxStruct153 N w f :=
  ⟨fun e => ⟨m, fun γ a => (aux_decl_3 c Y aux_sym_4077 h J p ⟨γ, aux_sym_2902.aux_sym_10111 (one_dvd N) a⟩).1 (e _ ⟨_, a, rfl⟩)⟩,
    fun e _ ⟨γ, a, k⟩ => k ▸ (aux_decl_3 c Y aux_sym_4077 h J p γ).2 (e.2 γ a)⟩
theorem aux_sym_8571 (C : D'.AuxNs171) (p : 0 < M) (d : 3 ∣ M) (wt : AuxStruct23.aux_sym_7418 D' M (C.θ M) w) : ∃ (s : ℂ) (θ : Fin (C.r M) → aux_decl_241 D), s ≠ 0 ∧
    (∀ y i, ev y (θ i) = C.θ M (aux_sym_79 α y.1) i * (s * (j y)⁻¹ ^ w)) ∧ (aux_sym_10990 c Y aux_sym_4077).AuxNs5612 (h.AuxNs34 M) w θ (C.𝒯 M) := by
  obtain ⟨c', -⟩ := Y.aux_sym_1771 D'
  obtain ⟨e, t, t0, W⟩ := J.wr c c'
  obtain ⟨a, a0, aux_sym_7043⟩ := aux_sym_7103.P.aux_sym_7043 c' Y.a2 L.aux_lem_8125 Y.aux_sym_10256 Y.aux_sym_1033 Y.aux_sym_9575 Y.wo Y.wz Y.aux_sym_8253 Y.pc Y.hk p d wt
  have B := (C.base M p d).1
  obtain ⟨s, hs⟩ : ∃ s, s = t ^ w * a := ⟨_, rfl⟩
  have s0 : s ≠ 0 := hs ▸ mul_ne_zero (pow_ne_zero w t0) a0
  choose θ hθ using fun i => aux_lem_13450 Y h J ((aux_sym_10006 D').mul_mem (B.aux_sym_5811 i) ((aux_sym_10006 D').algebraMap_mem s)) w
  replace hθ : ∀ y i, ev y (θ i) = C.θ M (aux_sym_79 α y.1) i * (s * (j y)⁻¹ ^ w) := fun y i => (hθ i y).trans (mul_assoc _ _ _)
  have aux_sym_7933 : ∀ y : D.X, s * (j y)⁻¹ ^ w ≠ 0 := fun y => mul_ne_zero s0 (pow_ne_zero w (inv_ne_zero (J.nz _ y.2)))
  have aux_sym_7835 : ∀ {i} {P : MvPolynomial _ ℂ}, P.IsHomogeneous i → ∀ y, aeval (fun l => ev y (θ l)) P =
      eval (C.θ M (aux_sym_79 α y.1)) P * (s * (j y)⁻¹ ^ w) ^ i := fun k y => by simp only [hθ]; exact aux_sym_2639.AuxNs222.aux_sym_10448 k _ _
  have wr : ∀ (I : Fin (c.N + 1) → _) y, ev y ((aux_sym_10990 c Y aux_sym_4077).aux_decl_357 (θ ∘ I)) = (s * (j y)⁻¹ ^ w) ^ (c.N + 1) *
      (t * aux_sym_2902.aux_decl_357 c' (fun i x => C.θ M x (I (Fin.cast e i))) (aux_sym_79 α y.1) * (j y)⁻¹) := fun I y => by
    refine (aux_eq_lem_521 c Y aux_sym_4077 (θ ∘ I) y).trans ((aux_sym_7103.P.aux_eq_lem_1532 c (F' := fun i x => s * (j x)⁻¹ ^ w * C.θ M (aux_sym_79 α x) (I i)) (fun i x m =>
      (eq_of_complex_lem_899 _ m).trans ((hθ ⟨x, m⟩ (I i)).trans (mul_comm _ _))) y.2).trans ?_)
    exact (aux_sym_7103.P.aux_eq_lem_6319 c Y.hc Y.ce Y.cn y.2 ((aux_sym_10006 D).mul_mem ((aux_sym_10006 D).algebraMap_mem s) ((aux_sym_10006 D).pow_mem J.aux_sym_3 w)).1 fun i =>
      (mem_of_complex_lem_159 c c' Y.hc Y.ce h.1 (B.aux_sym_5811 (I i))).1).trans (congrArg _ ((eq_mul_inv_iff_mul_eq₀ (J.nz _ y.2)).2
        (W (fun i x => C.θ M x (I i)) (fun i => B.aux_sym_5811 (I i)) _ y.2)))
  have X := fun y : D.X => h.1.2 _ y.2
  refine ⟨s, θ, s0, hθ, ⟨⟨aux_mem_lem_208 c Y aux_sym_4077 h p, wt.1⟩, fun i F => ⟨fun k => ?_, ?_⟩, fun y m i l => ?_, fun I => ?_, fun y => ?_⟩,
    fun A o => ?_, ?_, fun A l y y' n => ?_, fun y _ z => B.model.ne _ (X y) (funext fun i => (mul_eq_zero_iff_right (aux_sym_7933 y)).1
      ((hθ y i).symm.trans (congrFun z i))), fun y _ => (B.model.aux_sym_4076 _ (X y)).imp fun T k => ⟨k.1, Finset.prod_ne_zero_iff.2 fun i m =>
        (hθ y i).trans_ne (mul_ne_zero (Finset.prod_ne_zero_iff.1 k.2 i m) (aux_sym_7933 y))⟩, fun x u v z => ?_⟩
  · obtain ⟨f, m, q⟩ := aux_mem_lem_659 Y h J F (w * i)
    obtain ⟨P, b, k⟩ := (wt.2 i f).1 ((aux_iff_lem_414 c Y aux_sym_4077 h J m q).1 k)
    refine ⟨_, b.C_mul (s⁻¹ ^ i), ext fun y => (q y).trans (.symm ((comp_aeval_apply θ (ev y) _).trans ((aux_sym_7835 (b.C_mul _) y).trans ?_)))⟩
    rw [map_mul, eval_C, k (aux_sym_79 α y.1) (X y), mul_pow, pow_mul, mul_comm (_ ^ i), mul_assoc, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero i s0)]
  · rintro ⟨P, b, rfl⟩
    have k := (wt.2 i _).2 ⟨_, b.C_mul (s ^ i), fun _ _ => rfl⟩
    exact (aux_iff_lem_414 c Y aux_sym_4077 h J k.1 fun y => (comp_aeval_apply θ (ev y) P).trans ((aux_sym_7835 b y).trans (by rw [map_mul, eval_C]; ring))).2 k
  · exact ((congrArg₂ (· / ·) (hθ y i) (hθ y l)).trans (mul_div_mul_right _ _ (aux_sym_7933 y))).symm.subst (motive := (· ∈ aux_sym_4702.aux_sym_4014))
      (aux_sym_2902.AuxStruct26.aux_lem_6553 Y.a2 Y.aux_sym_1033 Y.aux_sym_9575 C p d (aux_lem_17789 Y h.aux_sym_369 m) i l)
  · obtain ⟨Q, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := aux_sym_7043 fun i => I (Fin.cast e i)
    obtain ⟨Q, rfl⟩ := mem_range_map_iff_coeffs_subset (f := algebraMap aux_sym_4702.aux_sym_4014 ℂ).2 fun x (m : x ∈ Q.coeffs) =>
      let ⟨ν, _, k⟩ := mem_coeffs_iff.1 m; ⟨⟨_, mem_algebraicClosure_iff.2 (aux_sym_1492 ν)⟩, k.symm⟩
    rw [e] at aux_sym_1323
    refine ⟨Q, aux_sym_1323.of_map (algebraMap aux_sym_4702.aux_sym_4014 ℂ).injective, ext fun y => (map_pow (ev y) _ w).trans ((congrArg (· ^ w) (wr I y)).trans
      (.symm ((comp_aeval_apply θ (ev y) _).trans ((aux_sym_7835 aux_sym_1323 y).trans ?_))))⟩
    exact aux_sym_299 (aux_sym_4257 (aux_sym_79 α y.1) (X y)) hs
  · obtain ⟨I, k⟩ := (Y.wz D' M _ _ _ p d B c' _ (X y)).2
    exact (aux_ne_zero_lem_497 (aux_sym_10990 c Y aux_sym_4077) (f := θ ∘ I ∘ Fin.cast e.symm) ((wr _ y).trans_ne (mul_ne_zero (pow_ne_zero _ (aux_sym_7933 y)) (mul_ne_zero
      (mul_ne_zero t0 k) (inv_ne_zero (J.nz _ y.2)))))).elim fun σ k => ⟨(I ∘ Fin.cast e.symm) ∘ σ, k⟩
  · obtain ⟨N, q, l⟩ := aux_le_lem_10259 c Y aux_sym_4077 h o 1
    have := ((Y.aux_sym_9982 D').1 _ (mul_pos one_pos q)).2
    have := Subgroup.finiteIndex_of_le (Subgroup.map_le_iff_le_comap.1 l)
    exact (Subgroup.relIndex_comap _ h.lam _).symm.trans_ne Subgroup.FiniteIndex.index_ne_zero
  · rintro _ ⟨γ, m, rfl⟩ y k
    rw [show γ = 1 from Subtype.ext (Y.aux_sym_2410 D' γ (aux_sym_2902.aux_sym_10111 d m) _ (X y) ((h.aux_eq_lem_1348 γ y).symm.trans (congrArg (aux_sym_79 α ·.1) k)))]
    exact h.lam.map_one
  · obtain ⟨b, -, aux_sym_6886⟩ := Y.aux_sym_6886 D' ((Subgroup.comap h.lam A).map (D'.aux_sym_5807 1).subtype) (Subgroup.map_subtype_le _)
    obtain ⟨f, ⟨k, u⟩, f1, aux_sym_1305⟩ := aux_sym_6886 _ (X y') {aux_sym_79 α y.1} (Set.singleton_subset_iff.2 (X y)) (Set.finite_singleton _) (by
      rintro ⟨_, ⟨γ, m, rfl⟩, _, rfl, z⟩
      exact n _ m (inj h (z.trans (h.aux_eq_lem_1348 γ y).symm)))
    obtain ⟨F, q⟩ := aux_lem_13450 Y h J (b ⟨k, u⟩) k
    refine ⟨k, F, fun g m => ?_, (q y').trans_ne (mul_ne_zero f1 (pow_ne_zero k (inv_ne_zero (J.nz _ y'.2)))),
      (q y).trans (mul_eq_zero_of_left (aux_sym_1305 _ rfl) _)⟩
    obtain ⟨γ, -, rfl⟩ := l m
    exact (aux_decl_3 c Y aux_sym_4077 h J q γ).2 (u.2.1 γ ⟨γ, m, rfl⟩)
  obtain ⟨τ, m, k⟩ := B.model.image x u v fun k P b n => z k P b fun y _ => (aux_sym_7835 b y).trans (mul_eq_zero_of_left (n _ (X y)) _)
  obtain ⟨y, rfl⟩ := aux_sym_625 h m
  have := of_complex_lem_674 k (aux_sym_7933 y) one_ne_zero
  simp only [mul_one, ← hθ] at this
  exact ⟨y, trivial, this⟩
theorem aux_sym_56 (C : D'.AuxNs171) (A) (o : A ∈ (aux_sym_10990 c Y aux_sym_4077).Op) : (∃ Γ ≤ A, ∃ (w r : ℕ) (θ : Fin r → aux_decl_241 D), (aux_sym_10990 c Y aux_sym_4077).AuxStruct50 Γ w θ) ∧
    ∀ w (f : Option (Fin (c.N + 1)) → aux_decl_241 D), (∀ o, (aux_sym_10990 c Y aux_sym_4077).AuxStruct153 A w (f o)) →
      ∃ (i : ℕ) (P : MvPolynomial _ ℂ), P ≠ 0 ∧ P.IsHomogeneous i ∧ aeval f P = 0 := by
  obtain ⟨N, q, l⟩ := aux_le_lem_10259 c Y aux_sym_4077 h o 3
  have p := mul_pos three_pos q
  have B := (C.base _ p (dvd_mul_right 3 N)).1
  obtain ⟨w, wt⟩ := B.full
  obtain ⟨_, θ, -, -, m⟩ := aux_sym_8571 c Y aux_sym_4077 h J C p (dvd_mul_right 3 N) wt
  refine ⟨⟨_, l, w, _, θ, m.toAuxStruct50⟩, fun w F k => ?_⟩
  choose f f1 f2 using fun o => aux_mem_lem_659 Y h J (F o) w
  obtain ⟨c', -⟩ := Y.aux_sym_1771 D'
  obtain ⟨P, P0, z⟩ := aux_sym_2902.MvpolyMatrixNs39.rel Y.sl Y.du p (dvd_mul_right 3 N) ((Y.wz D' _ _ _ _ p (dvd_mul_right 3 N) B c' _ aux_sym_4150).1.symm.trans
    (Nat.succ.inj (J.wr c c').1)) fun o => (aux_iff_lem_414 c Y aux_sym_4077 h J (f1 o) (f2 o)).1 fun g m => k o g (l m)
  obtain ⟨i, -, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((sum_homogeneousComponent P).trans_ne P0)
  refine ⟨i, _, n, homogeneousComponent_isHomogeneous i P, ext fun y => (comp_aeval_apply F (ev y) _).trans ((aux_sym_2639.AuxNs222.co _ P i).symm.trans
    (congrArg (·.coeff i) (Polynomial.funext (q := 0) fun s => (comp_aeval_apply _ (Polynomial.aeval s) P).trans (.trans
      (congrArg (aeval · P) (funext fun o => ?_)) ((z _ (h.1.2 _ y.2) (s * (j y)⁻¹ ^ w)).trans Polynomial.eval_zero.symm)))))⟩
  rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, mul_comm, mul_assoc, mul_comm _ (f o _)]
  exact congrArg _ (f2 o y)
theorem aux_sym_1274 (C : D'.AuxNs171) (p : 0 < M) (d : 3 ∣ M) {σ x x' u} (m : C.AuxNs1714 σ x x' u) :
    (aux_sym_10990 c Y aux_sym_4077).aux_sym_7954 σ (fun N => h.AuxNs34 (M * N)) fun N (y y' : D.X) => C.aux_sym_2561 σ u (M * N) (aux_sym_79 α y.1) (aux_sym_79 α y'.1) := by
  obtain ⟨⟨u', -, m', aux_sym_1850⟩, -, -, aux_sym_3185⟩ := aux_sym_2902.aux_lem_419 D' (aux_sym_2902.auxDef_13783 C) σ x x' u m
  have t : ∀ {σ x x' u}, C.AuxNs1714 σ x x' u → ∀ N, 0 < N → ∀ y : D.X, ∃ y' : D.X, C.aux_sym_2561 σ u (M * N) (aux_sym_79 α y.1) (aux_sym_79 α y'.1) :=
    fun m N q y => by
      obtain ⟨z, v, k⟩ := ((C.lin _ _ _ _ _ (mul_pos p q) (d.mul_right N) m).choose_spec.2 _ (h.1.2 _ y.2)).1
      obtain ⟨y', rfl⟩ := aux_sym_625 h (C.wf _ _ _ _ k.1).2.1
      exact ⟨y', v, k⟩
  have cm : ∀ {σ v} {y y' : D.X}, C.AuxNs1714 σ (aux_sym_79 α y.1) (aux_sym_79 α y'.1) v → D.aux_sym_3590 y → D.aux_sym_3590 y' := fun {_ _ _ y'} k a =>
    (h.aux_sym_6869 y'.1).subst (motive := D.aux_sym_3590) (aux_lem_17789 Y h.symm.aux_sym_369 (Y.aux_sym_9575 D' C _ _ _ _ k (aux_lem_17789 Y h.aux_sym_369 a)).1)
  refine ⟨fun A o => aux_le_lem_10259 c Y aux_sym_4077 h o M, fun N q => ⟨t m N q, fun y' => (t m' N q y').imp fun y => (aux_sym_1850 _ (mul_pos p q) _ _).2,
    fun y y' k => ⟨⟨cm k.choose_spec.1, cm (C.inv _ _ _ _ k.choose_spec.1).choose_spec.1⟩, fun L l =>
      (aux_sym_3185 _ _ _ (mul_pos p q) (d.mul_right N) k).1 _ (mul_dvd_mul_left M l)⟩⟩, fun N q => ?_⟩
  obtain ⟨w, wt⟩ := (C.base _ (mul_pos p q) (d.mul_right N)).1.full
  obtain ⟨s, θ, s0, e, b⟩ := aux_sym_8571 c Y aux_sym_4077 h J C (mul_pos p q) (d.mul_right N) wt
  obtain ⟨B, aux_sym_9577, k⟩ := C.lin _ _ _ _ _ (mul_pos p q) (d.mul_right N) m
  refine ⟨w, _, θ, B, b.toAuxStruct50, aux_sym_9577, fun (y y' : D.X) ⟨v, a⟩ => ?_⟩
  have aux_sym_7933 : ∀ y : D.X, s * (j y)⁻¹ ^ w ≠ 0 := fun y => mul_ne_zero s0 (pow_ne_zero w (inv_ne_zero (J.nz _ y.2)))
  have := of_complex_lem_674 ((k (aux_sym_79 α y.1) (h.1.2 _ y.2)).2 _ v a.1 a.2) ((map_ne_zero σ).2 (aux_sym_7933 y)) (aux_sym_7933 y')
  simp only [← map_mul, mulVec, dotProduct, Finset.sum_mul, mul_assoc _ (C.θ _ _ _), ← e] at this
  exact this

end aux_sym_6671.aux_sym_67.G
