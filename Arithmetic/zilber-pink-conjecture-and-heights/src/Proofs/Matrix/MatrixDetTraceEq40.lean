import Proofs.Matrix.MatrixDetFinrankMem3

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.aux_sym_5268
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_10278 aux_sym_6671.aux_sym_10278.A aux_sym_6671.aux_sym_10278.U aux_sym_6671.aux_sym_6529.aux_sym_7990 Submodule
open aux_sym_2962.AuxNs4467 (aux_sym_9224 aux_mem_lem_1004 aux_decl_445 aux_sym_3501)
open W (auxDef_2239 aux_sym_1372 aux_sym_816 auxDef_194 aux_sym_8415 matrixDef_334 aux_sym_2678 AuxNs5263 aux_sym_5458 aux_sym_4831 aux_sym_11009 aux_sym_995)
open N.A (aux_sym_6353 AuxStruct67 aux_eq_lem_14344)
open N.aux_sym_10325 (aux_sym_4428 aux_decl_176 aux_sym_1750)
open NormedSpace (exp)
open scoped N.aux_sym_10325
section
variable {D₀ D H : AuxStruct54} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {N X : ℕ} {ω A B : aux_sym_5046 D.n ℚ} {A₀ B₀ : aux_sym_5046 D₀.n ℚ}
theorem aux_sym_3042 {R : Type} [CommRing R] {a b : ℕ} {A B : Matrix (Fin a) (Fin b) R} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B :=
  Matrix.ext fun i j => by simpa using congrFun (h (Pi.single j 1)) i
theorem aux_sym_332 {a b : ℕ} {A : Matrix (Fin a) (Fin b) ℚ} : A.rank = b ↔ Function.Injective A.mulVec := by
  have := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at this
  exact ⟨fun h => (LinearMap.ker_eq_bot (f := A.mulVecLin)).1 (finrank_eq_zero.1 (by unfold rank at h; omega)), fun h => by
    rwa [(LinearMap.ker_eq_bot (f := A.mulVecLin)).2 h, finrank_bot] at this⟩
theorem aux_decl_336 {R : Type} [CommRing R] {a b c : ℕ} {φ : Matrix (Fin a) (Fin b) R} (h : Function.Injective φ.mulVec)
    {A B : Matrix (Fin b) (Fin c) R} (e : φ * A = φ * B) : A = B := aux_sym_3042 fun v => h (by rw [mulVec_mulVec, e, mulVec_mulVec])
theorem aux_decl_380 {n : ℕ} {V : Submodule ℝ (aux_sym_3583 n ℝ)} {A : aux_sym_5046 n ℝ} {x : aux_sym_3583 n ℝ} (h : ∀ t : ℝ, exp (t • A) *ᵥ x - x ∈ V) : A *ᵥ x ∈ V :=
  (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff V _).1 fun l hl => (aux_sym_3501 A x l).unique
    ((hasDerivAt_const 0 (l x)).congr_of_eventuallyEq (.of_forall fun t => sub_eq_zero.1 ((map_sub l _ _).symm.trans
      ((mem_dualAnnihilator l).1 hl _ (h t)))))
theorem aux_eq_lem_1207 (s : auxDef_194 D) : D.aux_sym_1508 ⊤ = ⊤ := (s.2 (D.aux_sym_1508 ⊤) fun x y _ => subset_span ⟨x, trivial, y, trivial, rfl⟩).resolve_left fun e =>
  s.1 (aux_eq_zero_lem_300 D.mem (aux_sym_3042 fun z => (aux_eq_zero_lem_1726 e _ aux_lem_29828 z aux_lem_29828).trans (zero_mulVec z).symm))
theorem aux_sym_138 (s : auxDef_194 D) {K : aux_sym_5898 D.n} (h : ∀ y ∈ D.X, ∀ y' ∈ D.X, y - y' ∈ aux_sym_4713 K) (v : aux_sym_3583 D.n ℚ) : v ∈ K := by
  have a : ∀ Z, ∀ v ∈ aux_sym_2962.AuxNs4467.aux_decl_187 D, ad D.L ℝ Z *ᵥ v ∈ aux_sym_4713 K := fun Z => (span_le (p := (aux_sym_4713 K).comap (ad D.L ℝ Z).mulVecLin)).2
    fun y m => aux_decl_380 fun t => h _ (by rw [← aux_sym_8511]; exact exp_mem_lem_9 _ m) y m
  have J := (s.2 (span ℚ {u | ∃ φ : ℝ →ₗ[ℚ] ℚ, ∃ v ∈ aux_sym_2962.AuxNs4467.aux_decl_187 D, φ ∘ v = u}) fun x y m => (span_le (p := comap (ad D.L ℚ x).mulVecLin
      (span ℚ {u | ∃ φ : ℝ →ₗ[ℚ] ℚ, ∃ v ∈ aux_sym_2962.AuxNs4467.aux_decl_187 D, φ ∘ v = u}))).2 (by
    rintro _ ⟨φ, v, m, rfl⟩
    exact subset_span ⟨φ, _, aux_sym_2962.AuxNs4467.aux_decl_323 (aux_sym_8218 x) m, by rw [aux_eq_lem_11692, eq_of_matrix_linear_map_lem_13]; rfl⟩) m).resolve_left fun e => s.1 (funext fun i =>
      (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => congrFun (e.le (subset_span ⟨φ, _, subset_span aux_mem_lem_1004, rfl⟩)) i)
  refine span_le.2 ?_ ((aux_eq_lem_1207 s).ge (mem_top (x := v)))
  rintro _ ⟨x, -, u, -, rfl⟩
  refine (span_le (p := K.comap (ad D.L ℚ x).mulVecLin)).2 ?_ (J.ge (mem_top (x := u)))
  rintro _ ⟨φ, v, m, rfl⟩
  exact (eq_of_matrix_linear_map_lem_13 φ _ v ▸ aux_lem_33201.1 (aux_eq_lem_11692 (L := D.L) x ▸ a _ v m) φ :)
theorem aux_lem_4078 (s : auxDef_194 D₀) (h : ∀ z, ∃ B : aux_sym_5046 D.n ℚ, ι * ad D₀.L ℚ z = B * ι) {v} (d : v ≠ 0) (e : ι *ᵥ v = 0) : ι = 0 :=
  aux_sym_3042 fun u => ((s.2 (LinearMap.ker ι.mulVecLin) fun x y m => show ι *ᵥ _ = 0 by
    obtain ⟨B, q⟩ := h x
    rw [mulVec_mulVec, q, ← mulVec_mulVec, show ι *ᵥ y = 0 from m, mulVec_zero]).resolve_left (fun z => d (z.le e))).ge trivial |>.trans
      (zero_mulVec u).symm
theorem aux_lem_3428 (s : auxDef_194 D) (w : ω ∈ auxDef_2239 D) (d : ω ≠ 0) : Function.Injective ω.mulVec :=
  (injective_iff_map_eq_zero ω.mulVecLin).2 fun _ e => by_contra fun z => d (aux_lem_4078 s (fun z => ⟨_, w z⟩) z e)
def aux_sym_2308 (D : AuxStruct54) : Subalgebra ℚ (aux_sym_5046 D.n ℚ) := Subalgebra.centralizer ℚ (Set.range (ad D.L ℚ))
theorem aux_sym_13 : ω ∈ aux_sym_2308 D ↔ ω ∈ auxDef_2239 D := Set.forall_mem_range.trans (forall_congr' fun _ => eq_comm)
theorem aux_sym_828 (a : A ∈ auxDef_2239 D) (b : B ∈ auxDef_2239 D) : A * B ∈ auxDef_2239 D := aux_sym_13.1 (mul_mem (aux_sym_13.2 a) (aux_sym_13.2 b))
theorem aux_sym_840 (a : A ∈ auxDef_2239 D) (b : B ∈ auxDef_2239 D) : A - B ∈ auxDef_2239 D := aux_sym_13.1 (sub_mem (aux_sym_13.2 a) (aux_sym_13.2 b))
theorem aux_decl_194 : 1 ∈ auxDef_2239 D := aux_sym_13.1 (one_mem _)
theorem aux_sym_3763 {V : aux_sym_5898 D.n} (h : ∀ w ∈ V, (∀ x ∈ V, w ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ x = 0) → w = 0) : ∃ π : aux_sym_5046 D.n ℚ, (∀ z, π *ᵥ z ∈ V) ∧
    (∀ z ∈ V, π *ᵥ z = z) ∧ ∀ A A' : aux_sym_5046 D.n ℚ, Aᵀ * aux_sym_9261 D.L ℚ = aux_sym_9261 D.L ℚ * A' → (∀ z ∈ V, A *ᵥ z ∈ V ∧ A' *ᵥ z ∈ V) → A * π = π * A := by
  choose b aux_sym_8407 aux_sym_6691 using fun i => eq_zero_of_submodule_lem_9 V h (Pi.single i 1)
  have p : ∀ z, (of b)ᵀ *ᵥ z ∈ V ∧ ∀ x ∈ V, (z - (of b)ᵀ *ᵥ z) ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ x = 0 := fun z => by
    rw [mulVec_transpose, vecMul_eq_sum]
    refine ⟨sum_mem fun i _ => smul_mem _ _ (aux_sym_8407 i), fun x m => ?_⟩
    nth_rw 1 [pi_eq_sum_univ' z]
    rw [← Finset.sum_sub_distrib, sum_dotProduct]
    exact Finset.sum_eq_zero fun i _ => by rw [← smul_sub, smul_dotProduct]; exact smul_eq_zero_of_right _ (aux_sym_6691 i x m)
  refine ⟨_, fun z => (p z).1, fun z m => (sub_eq_zero.1 (h _ (sub_mem m (p z).1) (p z).2)).symm, fun A A' a c => aux_sym_3042 fun z =>
    sub_eq_zero.1 (h _ (by simp only [← mulVec_mulVec]; exact sub_mem (c _ (p z).1).1 (p _).1) fun x m => ?_)⟩
  have := (p z).2 _ (c x m).2
  rw [mulVec_mulVec, ← a, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, mulVec_sub] at this
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← sub_sub_sub_cancel_left _ _ (A *ᵥ z), sub_dotProduct, this, (p _).2 x m, sub_self]
theorem aux_sym_215 (s : auxDef_194 D) : ∃ (x : aux_sym_3583 D.n ℚ) (π : aux_sym_5046 D.n ℚ), x ≠ 0 ∧ (∀ ω ∈ auxDef_2239 D, ω * π = π * ω) ∧ π *ᵥ x = x ∧
    ∀ z, ∃ ω ∈ auxDef_2239 D, ω *ᵥ x = π *ᵥ z := by
  obtain ⟨x, d⟩ : ∃ x, x ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ x ≠ 0 := by
    by_contra! c
    exact det_ne_zero_lem_7 (R := ℚ) D.mem ((congrArg det (aux_lem_10768 (B := 0) fun u v => by
      have := c (u + v)
      simp only [mulVec_add, add_dotProduct, dotProduct_add, c, aux_eq_lem_3627 v u, zero_mulVec, dotProduct_zero] at this ⊢
      linarith)).trans (have : Nonempty (Fin D.n) := ⟨⟨0, aux_sym_10535 s⟩⟩; det_zero))
  obtain ⟨π, p1, p2, aux_sym_838⟩ := aux_sym_3763 (V := (aux_sym_2308 D).toSubmodule.map (toLin'.toLinearMap.flip x)) (by
    rintro _ ⟨ω, w, rfl⟩ h
    by_contra z
    obtain ⟨u, rfl⟩ := mulVec_injective_iff_isUnit.1 (aux_lem_3428 s (aux_sym_13.1 w) fun e => z (by rw [e, map_zero]))
    have := h _ ⟨u⁻¹.1, aux_sym_13.2 fun z => Commute.units_inv_left (aux_sym_13.1 w z), rfl⟩
    change (u.1 *ᵥ x) ⬝ᵥ _ *ᵥ _ *ᵥ x = 0 at this
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, (aux_sym_7990.aux_sym_119 (aux_sym_13.1 w)).aux_sym_9261, mulVec_mulVec, mul_assoc, u.mul_inv, mul_one] at this
    exact d this)
  exact ⟨x, π, fun e => d (by simp [e]), fun ω w => aux_sym_838 ω ω (aux_sym_7990.aux_sym_119 w).aux_sym_9261 (by
    rintro _ ⟨ω', w', rfl⟩; exact and_self_iff.2 ⟨_, (aux_sym_2308 D).mul_mem (aux_sym_13.2 w) w', (mulVec_mulVec x ω ω').symm⟩), p2 x ⟨1, (aux_sym_2308 D).one_mem, one_mulVec x⟩,
    fun z => (p1 z).imp fun _ a => ⟨aux_sym_13.1 a.1, a.2⟩⟩
theorem aux_lem_12049 {P : aux_sym_5046 D.n ℝ → Prop} (o : P 1) (s : ∀ g x, P g → P (g * exp (ad D.L ℝ x))) : ∀ g ∈ aux_sym_11009 D, P g := fun g m =>
  isPreconnected_connectedComponentIn.induction₂' (fun a b => P a → P b) (fun a p => by
    have i := nonsing_inv_mul a (aux_sym_2952 p).1.1
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (((continuous_const.matrix_mul continuous_id).tendsto' a 1 i).eventually
      (aux_sym_3679 (D := D) Filter.univ_mem))] with b q r
    obtain ⟨x, -, e⟩ := r (aux_sym_2952 (aux_mem_lem_2090 (aux_mem_lem_502 p) q)).1
    obtain rfl : b = a * exp (ad D.L ℝ x) := by rw [e, id, ← mul_assoc, mul_eq_one_comm.1 i, one_mul]
    exact ⟨s a x, fun k => by simpa only [mul_assoc, aux_eq_lem_14178, aux_eq_lem_7269, mul_one] using s _ (-x) k⟩) (fun _ _ _ _ _ _ u v => v ∘ u) aux_mem_lem_1225 m o
theorem aux_lem_5426 {a b : ℕ} : Function.Injective (aux_sym_4062 : Matrix (Fin a) (Fin b) ℚ → _) := map_injective Rat.cast_injective
theorem aux_eq_lem_1224 {g P : aux_sym_5046 D.n ℝ} (m : g ∈ aux_sym_11009 D) (p : aux_sym_9224 D P) : P * g = g * P :=
  aux_lem_12049 (P := (Commute P ·)) (.one_right _) (fun _ x k => k.mul_right (Commute.exp_right (p x).symm)) g m
theorem aux_eq_lem_5959 (m : aux_sym_1372 A ∈ aux_sym_11009 D) : ∀ ω ∈ auxDef_2239 D, ω * A = A * ω := fun _ w => aux_lem_5426 (by rw [aux_eq_lem_15563, aux_eq_lem_15563]; exact aux_eq_lem_1224 m (aux_sym_2907 w))
variable (ι A₀ A) in
def aux_sym_1042 : Prop := A * ι = ι * A₀ ∧ ∀ ω ∈ auxDef_2239 D, ω * A = A * ω
theorem aux_sym_1042.aux_sym_62 : aux_sym_1042 ι 1 1 := ⟨by simp, by simp⟩
theorem aux_sym_1042.mul (a : aux_sym_1042 ι A A₀) (b : aux_sym_1042 ι B B₀) : aux_sym_1042 ι (A * B) (A₀ * B₀) :=
  ⟨by rw [Matrix.mul_assoc, b.1, ← Matrix.mul_assoc, a.1, Matrix.mul_assoc], fun ω w => Commute.mul_right (a.2 ω w) (b.2 ω w)⟩
theorem aux_sym_1042.add (a : aux_sym_1042 ι A A₀) (b : aux_sym_1042 ι B B₀) : aux_sym_1042 ι (A + B) (A₀ + B₀) :=
  ⟨by rw [Matrix.add_mul, a.1, b.1, Matrix.mul_add], fun ω w => Commute.add_right (a.2 ω w) (b.2 ω w)⟩
theorem aux_sym_1042.aux_sym_60 (a : aux_sym_1042 ι A A₀) (b : aux_sym_1042 ι B B₀) : aux_sym_1042 ι (A - B) (A₀ - B₀) :=
  ⟨by rw [Matrix.sub_mul, a.1, b.1, Matrix.mul_sub], fun ω w => Commute.sub_right (a.2 ω w) (b.2 ω w)⟩
theorem aux_sym_1042.smul (a : aux_sym_1042 ι A A₀) (c : ℚ) : aux_sym_1042 ι (c • A) (c • A₀) :=
  ⟨by rw [Matrix.smul_mul, a.1, Matrix.mul_smul], fun ω w => Commute.smul_right (a.2 ω w) c⟩
theorem aux_sym_1042.aux_sym_192 (a : aux_sym_1042 ι A A₀) (w : ω ∈ auxDef_2239 D) (x) : A *ᵥ ω *ᵥ ι *ᵥ x = ω *ᵥ ι *ᵥ A₀ *ᵥ x := by
  simp only [mulVec_mulVec, ← a.1, ← Matrix.mul_assoc, a.2 ω w]
variable (b : aux_sym_8415 D₀ D ι N X)
include b
theorem aux_sym_1042.ad (x) : aux_sym_1042 ι (ad D.L ℚ (ι *ᵥ x)) (ad D₀.L ℚ x) := ⟨(b.2.2.1 x).symm, fun _ w => w _⟩
theorem aux_sym_1042.eq (a : aux_sym_1042 ι A A₀) (c : aux_sym_1042 ι B B₀) (e : A₀ = B₀) : A = B := aux_lem_361 b a.2 c.2 (by rw [a.1, c.1, e])
theorem aux_sym_1042.aux_sym_1126 (s₀ : auxDef_194 D₀) (a : aux_sym_1042 ι A A₀) : ∀ ω ∈ auxDef_2239 D₀, ω * A₀ = A₀ * ω := fun _ w => let ⟨ω, w, e⟩ := aux_eq_lem_13612 s₀ b w
  aux_decl_336 (aux_sym_332.1 b.2.1) (by rw [← Matrix.mul_assoc, e, Matrix.mul_assoc, ← a.1, ← Matrix.mul_assoc, a.2 ω w, Matrix.mul_assoc, ← e,
    ← Matrix.mul_assoc,          a.1, Matrix.mul_assoc])
theorem aux_sym_1042.aux_sym_5416 {C A' B' C' : aux_sym_5046 D.n ℚ} {C₀ A₀' h_step_53442 C₀' : aux_sym_5046 D₀.n ℚ} (a : aux_sym_1042 ι A A₀) (c : aux_sym_1042 ι B B₀) (d : aux_sym_1042 ι C C₀) (a' : aux_sym_1042 ι A' A₀')
    (c' : aux_sym_1042 ι B' h_step_53442) (d' : aux_sym_1042 ι C' C₀') (h : ∀ x, A₀ * aux_sym_6671.ad D₀.L ℚ (B₀ *ᵥ x) * C₀ = A₀' * aux_sym_6671.ad D₀.L ℚ (h_step_53442 *ᵥ x) * C₀') (x) :
    A * aux_sym_6671.ad D.L ℚ (B *ᵥ x) * C = A' * aux_sym_6671.ad D.L ℚ (B' *ᵥ x) * C' := gen b (P := LinearMap.eqLocus
      (LinearMap.mulRight ℚ C ∘ₗ LinearMap.mulLeft ℚ A ∘ₗ aux_sym_5248 D.L ℚ ∘ₗ B.mulVecLin)
      (LinearMap.mulRight ℚ C' ∘ₗ LinearMap.mulLeft ℚ A' ∘ₗ aux_sym_5248 D.L ℚ ∘ₗ B'.mulVecLin)) (fun ω w x => by
    change A * aux_sym_6671.ad D.L ℚ (B *ᵥ _) * C = A' * aux_sym_6671.ad D.L ℚ (B' *ᵥ _) * C'
    rw [c.aux_sym_192 w, c'.aux_sym_192 w, (aux_sym_7990.aux_sym_119 w).ad, (aux_sym_7990.aux_sym_119 w).ad, ← mul_assoc, ← mul_assoc, ← a.2 ω w, ← a'.2 ω w, mul_assoc ω, mul_assoc ω, mul_assoc ω,
      mul_assoc ω, aux_sym_1042.eq b ((a.mul (.ad b _)).mul d) ((a'.mul (.ad b _)).mul d') (h x)]) x
theorem aux_lem_4573 (s₀ : auxDef_194 D₀) (s : auxDef_194 D) (a : aux_sym_1042 ι A A₀) (h : ∀ ω ∈ auxDef_2239 D₀, (ω * A₀).trace = 0) (w : ω ∈ auxDef_2239 D) : (ω * A).trace = 0 := by
  obtain ⟨r, e, t, p, e1, -, S, -⟩ := aux_decl_200 s₀ s b
  have tr : ∀ {k} (A : aux_sym_5046 k ℚ), (aux_sym_4062 A).trace = A.trace := fun A => by simp [aux_sym_4062, trace]
  rw [← Rat.cast_eq_zero (α := ℝ), ← tr, aux_eq_lem_15563, ← mul_one (aux_sym_4062 ω), ← e1, Finset.mul_sum, Finset.sum_mul, trace_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨c, q⟩ := (p i).2.2.2 _ (aux_sym_2907 w)
  rw [q, smul_mul_assoc, trace_smul, ← (S i).aux_sym_6886, Matrix.mul_assoc, aux_eq_lem_1286 (p i) (S i) (t₀ := aux_sym_4062 A₀) (by rw [← aux_eq_lem_15563, a.1, aux_eq_lem_15563])
    (fun _ => aux_lem_7364 a.2) (fun _ => aux_lem_7364 (a.aux_sym_1126 b s₀)), ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
  exact smul_eq_zero_of_right _ ((span_le (p := LinearMap.ker (traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulRight ℝ (aux_sym_4062 A₀)))).2 (by
    rintro _ ⟨ω, w, rfl⟩
    exact (congrArg trace (aux_eq_lem_15563 ω A₀).symm).trans ((tr _).trans (Rat.cast_eq_zero.2 (h ω w)))) (aux_sym_8584 (S i).pm.1))
theorem trace_eq_zero_lem_9 (s₀ : auxDef_194 D₀) (s : auxDef_194 D) {C : aux_sym_5046 D.n ℚ} {C₀ : aux_sym_5046 D₀.n ℚ} (a : aux_sym_1042 ι A A₀) (c : aux_sym_1042 ι B B₀) (d : aux_sym_1042 ι C C₀)
    (h : ∀ x y, (A₀ * ad D₀.L ℚ (B₀ *ᵥ x) * ad D₀.L ℚ (C₀ *ᵥ y)).trace = 0) (x y) :
    (A * ad D.L ℚ (B *ᵥ x) * ad D.L ℚ (C *ᵥ y)).trace = 0 := aux_decl_122 (V := ⊥) (((LinearMap.mul ℚ _).compl₁₂
      (LinearMap.mulLeft ℚ A ∘ₗ aux_sym_5248 D.L ℚ ∘ₗ B.mulVecLin) (aux_sym_5248 D.L ℚ ∘ₗ C.mulVecLin)).compr₂ (traceLinearMap _ ℚ ℚ)) (by
    rintro _ ⟨ω, x, w, rfl⟩ _ ⟨ω', y, w', rfl⟩
    change (A * ad D.L ℚ (B *ᵥ _) * ad D.L ℚ (C *ᵥ _)).trace = 0
    have k := a.mul (aux_sym_1042.ad b (B₀ *ᵥ x))
    rw [c.aux_sym_192 w, d.aux_sym_192 w', (aux_sym_7990.aux_sym_119 w).ad, (aux_sym_7990.aux_sym_119 w').ad, ← mul_assoc A, ← a.2 ω w, mul_assoc ω, mul_assoc ω, ← mul_assoc _ ω', ← k.2 ω' w',
      mul_assoc ω', ← mul_assoc ω]
    exact aux_lem_4573 b s₀ s (k.mul (.ad b _)) (fun ω w => by
      rw [← mul_assoc, ← mul_assoc, a.aux_sym_1126 b s₀ ω w, mul_assoc A₀, ← (aux_sym_7990.aux_sym_119 w).ad, mulVec_mulVec, c.aux_sym_1126 b s₀ ω w, ← mulVec_mulVec, h])
      (aux_sym_828 w w')) x (b.2.2.2.2.2 trivial) y (b.2.2.2.2.2 trivial)
end
variable {D H : AuxStruct54} {l : aux_sym_5046 D.n ℚ} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {ψ : Matrix (Fin H.n) (Fin D.n) ℚ} {c : aux_sym_3583 D.n ℝ} {q : ℚ}
  {y : aux_sym_3583 H.n ℝ} {n W : ℕ}
theorem eq_of_matrix_lem_110 {a b : ℕ} (q : ℚ) (A : Matrix (Fin a) (Fin b) ℚ) : aux_sym_4062 (q • A) = (q : ℝ) • aux_sym_4062 A := Matrix.ext fun _ _ => Rat.cast_mul _ _
theorem eq_of_matrix_lem_295 {a b : ℕ} (A B : Matrix (Fin a) (Fin b) ℚ) : aux_sym_4062 (A + B) = aux_sym_4062 A + aux_sym_4062 B := Matrix.ext fun _ _ => Rat.cast_add _ _
theorem aux_eq_lem_3976 (D : AuxStruct54) : aux_sym_4062 (aux_sym_9261 D.L ℚ) = aux_sym_9261 D.L ℝ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem eq_of_matrix_lem_288 {R : Type} [Field R] [CharZero R] {m : ℕ} {q : R} (d : q ≠ 0) {A B : Matrix (Fin H.n) (Fin m) R}
    (e : q • aux_sym_9261 H.L R * A = q • aux_sym_9261 H.L R * B) : A = B := aux_decl_336 (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2
      (by rw [det_smul]; exact (mul_ne_zero (pow_ne_zero _ d) (det_ne_zero_lem_7 H.mem)).isUnit))) e
theorem aux_decl_76 {R : Type} [Field R] [CharZero R] {q : R} (d : q ≠ 0) {φ : Matrix (Fin D.n) (Fin H.n) R} {ψ : Matrix (Fin H.n) (Fin D.n) R}
    (p : q • aux_sym_9261 H.L R * ψ = φᵀ * aux_sym_9261 D.L R) {A A' : aux_sym_5046 D.n R} {B B' : aux_sym_5046 H.n R} (a : A'ᵀ * aux_sym_9261 D.L R = aux_sym_9261 D.L R * A)
    (b : B'ᵀ * aux_sym_9261 H.L R = aux_sym_9261 H.L R * B) (e : A' * φ = φ * B') : ψ * A = B * ψ := eq_of_matrix_lem_288 d (by
  rw [← Matrix.mul_assoc, p, Matrix.mul_assoc, ← a, ← Matrix.mul_assoc, ← transpose_mul, e, transpose_mul, Matrix.mul_assoc, ← p,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_smul_comm, b, smul_mul_assoc])
theorem exp_eq_of_matrix_lem {a b : ℕ} {α : Matrix (Fin a) (Fin b) ℝ} {A : aux_sym_5046 b ℝ} {A' : aux_sym_5046 a ℝ} (h : α * A = A' * α) (y) :
    α *ᵥ exp A *ᵥ y = exp A' *ᵥ α *ᵥ y := sub_left_injective (b := α *ᵥ y) ((mulVec_sub _ _ _).symm.trans (aux_sym_2902.aux_sym_8566.aux_eq_lem_8174 (V := ⊤)
  (fun _ _ => trivial) trivial (fun v _ => by rw [mulVec_mulVec, h, mulVec_mulVec]) (by rw [mulVec_mulVec, h, mulVec_mulVec])))
theorem aux_lem_3031 {v : aux_sym_3583 D.n ℝ} (h : aux_sym_4062 l *ᵥ v = v) : v ∈ aux_sym_4713 (LinearMap.eqLocus l.mulVecLin .id) :=
  aux_lem_33201.2 fun f => (eq_of_matrix_linear_map_lem_13 f l v).symm.trans (congrArg _ h)
theorem linear_map_iff_lem_4 {v : aux_sym_3583 D.n ℝ} : v ∈ aux_sym_4713 (LinearMap.range φ.mulVecLin) ↔ ∃ u, aux_sym_4062 φ *ᵥ u = v := by
  rw [LinearMap.range_eq_map, aux_lem_7492]; exact ⟨fun ⟨u, _, e⟩ => ⟨u, e⟩, fun ⟨u, e⟩ => ⟨u, aux_lem_29828, e⟩⟩
theorem aux_eq_lem_15140 (h : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) (x) : aux_sym_4062 φ * ad H.L ℝ x = ad D.L ℝ (aux_sym_4062 φ *ᵥ x) * aux_sym_4062 φ :=
  (aux_lem_31391 (W := LinearMap.eqLocus (mulLinearMap ℝ (aux_sym_4062 φ) ∘ₗ aux_sym_5248 H.L ℝ) ((mulLinearMap ℝ).flip (aux_sym_4062 φ) ∘ₗ aux_sym_5248 D.L ℝ ∘ₗ (aux_sym_4062 φ).mulVecLin))).2
    (fun x _ => show aux_sym_4062 φ * ad H.L ℝ _ = ad D.L ℝ (aux_sym_4062 φ *ᵥ _) * aux_sym_4062 φ by rw [eq_of_matrix_lem_481, aux_eq_lem_11692, aux_eq_lem_11692, ← aux_eq_lem_15563, ← aux_eq_lem_15563, h]) aux_lem_29828
variable (D H l φ ψ c q) in
structure aux_sym_10140 : Prop where
  S : MatrixStruct4 D l H φ c
  i : D.AuxNs199 D l
  q0 : 0 < q
  k : φᵀ * aux_sym_9261 D.L ℚ * φ = q • aux_sym_9261 H.L ℚ
  p : q • aux_sym_9261 H.L ℚ * ψ = φᵀ * aux_sym_9261 D.L ℚ
namespace aux_sym_10140
variable (Y : aux_sym_10140 D H l φ ψ c q)
include Y
theorem aux_decl_182 : ψ * φ = 1 := eq_of_matrix_lem_288 Y.q0.ne' (by rw [← Matrix.mul_assoc, Y.p, Y.k, mul_one])
theorem aux_decl_167 (u) : aux_sym_4062 ψ *ᵥ aux_sym_4062 φ *ᵥ u = u := by rw [mulVec_mulVec, ← aux_eq_lem_15563, Y.aux_decl_182, aux_eq_lem_4667, one_mulVec]
theorem aux_lem_22192 : (q : ℝ) ≠ 0 := Rat.cast_ne_zero.2 Y.q0.ne'
theorem aux_sym_5381 : (q : ℝ) • aux_sym_9261 H.L ℝ * aux_sym_4062 ψ = (aux_sym_4062 φ)ᵀ * aux_sym_9261 D.L ℝ := by rw [← aux_eq_lem_3976, ← aux_eq_lem_3976, ← eq_of_matrix_lem_110, ← aux_eq_lem_15563, Y.p, aux_eq_lem_15563]; rfl
theorem aux_sym_2730 (u v) : aux_sym_4428 D (aux_sym_4062 φ *ᵥ u) v = q * aux_sym_4428 H u (aux_sym_4062 ψ *ᵥ v) := by
  change (aux_sym_4062 φ *ᵥ u) ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ v = q * (u ⬝ᵥ aux_sym_9261 H.L ℝ *ᵥ aux_sym_4062 ψ *ᵥ v)
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, ← Y.aux_sym_5381, ← mulVec_mulVec, smul_mulVec, dotProduct_smul, smul_eq_mul]
theorem aux_eq_lem_124 (u v) : aux_sym_4062 φ *ᵥ ⁅u, v⁆ = ⁅aux_sym_4062 φ *ᵥ u, aux_sym_4062 φ *ᵥ v⁆ :=
  (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ v) (aux_eq_lem_15140 (fun x => (Y.S.hom.2.2 x).1) u)).trans (mulVec_mulVec _ _ _).symm)
theorem aux_decl_24 (u) : ⁅c, aux_sym_4062 φ *ᵥ u⁆ = 0 := (aux_lem_31391 (W := LinearMap.ker (N.A.ad c ∘ₗ (aux_sym_4062 φ).mulVecLin))).2
  (fun x _ => (congrArg (⁅c, ·⁆) (eq_of_matrix_lem_481 φ x)).trans (Y.S.hom.2.2 x).2) aux_lem_29828
theorem aux_sym_208 (m : y ∈ H.X) : aux_sym_4062 φ *ᵥ y + c ∈ D.X ∧ aux_sym_4062 l *ᵥ (aux_sym_4062 φ *ᵥ y + c) = aux_sym_4062 φ *ᵥ y + c := Y.S.aux_sym_4418.le ⟨y, m, rfl⟩
theorem aux_sym_625 {x} (m : x ∈ D.X) (e : aux_sym_4062 l *ᵥ x = x) : ∃ y ∈ H.X, aux_sym_4062 φ *ᵥ y + c = x := Y.S.aux_sym_4418.ge ⟨m, e⟩
theorem all {A : aux_sym_5046 D.n ℚ} {K : aux_sym_5898 D.n} (h : ∀ x ∈ aux_sym_4831 D (aux_sym_1372 l), ∀ x' ∈ aux_sym_4831 D (aux_sym_1372 l), aux_sym_4062 A *ᵥ x - aux_sym_4062 A *ᵥ x' ∈ aux_sym_4713 K) (u) : A *ᵥ φ *ᵥ u ∈ K :=
  aux_sym_138 Y.S.hom.1 (K := (K.comap A.mulVecLin).comap φ.mulVecLin) (fun y m y' m' => comap_iff_of_matrix_lem.2 (comap_iff_of_matrix_lem.2 (by
    rw [mulVec_sub, ← add_sub_add_right_eq_sub _ _ c, mulVec_sub]; exact h _ (Y.aux_sym_208 m) _ (Y.aux_sym_208 m')))) u
theorem aux_decl_330 : l * φ = φ := aux_sym_3042 fun u => by
  simpa using Y.all (A := 1) (fun x m x' m' => aux_lem_3031 (by rw [aux_eq_lem_4667, one_mulVec, one_mulVec, mulVec_sub]; exact congrArg₂ _ m.2 m'.2)) u
theorem aux_lem_50 (u) : aux_sym_4062 l *ᵥ aux_sym_4062 φ *ᵥ u = aux_sym_4062 φ *ᵥ u := by rw [mulVec_mulVec, ← aux_eq_lem_15563, Y.aux_decl_330]
theorem aux_sym_2616 : aux_sym_4062 l *ᵥ c = c := by simpa only [mulVec_add, Y.aux_lem_50, add_right_inj] using (Y.aux_sym_208 aux_mem_lem_1004).2
theorem aux_sym_78 {x x'} (m : x ∈ aux_sym_4831 D (aux_sym_1372 l)) (m' : x' ∈ aux_sym_4831 D (aux_sym_1372 l)) : x - x' ∈ aux_sym_4713 (LinearMap.range φ.mulVecLin) := by
  obtain ⟨y, -, rfl⟩ := Y.aux_sym_625 m.1 m.2
  obtain ⟨y', -, rfl⟩ := Y.aux_sym_625 m'.1 m'.2
  exact linear_map_iff_lem_4.2 ⟨y - y', by rw [mulVec_sub, add_sub_add_right_eq_sub]⟩
theorem aux_decl_35 {a x} (e : aux_sym_4062 l *ᵥ a = a) (m : x ∈ aux_sym_4831 D (aux_sym_1372 l)) : ⁅a, x⁆ ∈ aux_sym_4713 (LinearMap.range φ.mulVecLin) := aux_decl_380 fun t => Y.aux_sym_78 ⟨by
  rw [← aux_sym_8511]; exact exp_mem_lem_9 _ m.1, (exp_eq_of_matrix_lem (by rw [mul_smul_comm, smul_mul_assoc, (aux_lem_29334 Y.i).1.2]; exact (congrArg
    (fun v => t • (ad D.L ℝ v * aux_sym_1372 l)) e)) x).trans (congrArg _ m.2)⟩ m
theorem aux_decl_63 {v} (m : v ∈ aux_sym_4713 (LinearMap.range φ.mulVecLin)) (h : ∀ u, aux_sym_4428 D (aux_sym_4062 φ *ᵥ u) v = 0) : v = 0 := by
  obtain ⟨b, rfl⟩ := linear_map_iff_lem_4.1 m
  rw [(aux_sym_1771 aux_mem_lem_1004).aux_sym_115 (x := b) fun u => by simpa [Y.aux_sym_2730, Y.aux_decl_167, Y.q0.ne'] using h u, mulVec_zero]
theorem aux_sym_9157 {a} (e : aux_sym_4062 l *ᵥ a = a) (u) : ⁅a, aux_sym_4062 φ *ᵥ u⁆ = aux_sym_4062 φ *ᵥ ⁅aux_sym_4062 ψ *ᵥ a, u⁆ := sub_eq_zero.1 (Y.aux_decl_63 (sub_mem (mem_of_submodule_lem_51 (by
    rintro a e _ ⟨u, rfl⟩
    have e : aux_sym_4062 l *ᵥ aux_sym_8218 a = aux_sym_8218 a := (eq_of_matrix_lem_481 l a).trans (congrArg aux_sym_8218 e)
    exact aux_sym_7515 (Y.all (fun x m x' m' => aux_eq_lem_11692 (L := D.L) a ▸ sub_mem (Y.aux_decl_35 e m) (Y.aux_decl_35 e m')) u)) a (aux_lem_3031 e) _ (linear_map_iff_lem_4.2 ⟨u, rfl⟩))
    (linear_map_iff_lem_4.2 ⟨_, rfl⟩)) fun v => by
  rw [Y.aux_eq_lem_124, ← sub_lie, ← lie_skew, map_neg, ← (aux_sym_1771 aux_mem_lem_1004).aux_decl_130, ← Y.aux_eq_lem_124, Y.aux_sym_2730, mulVec_sub, Y.aux_decl_167, sub_self, map_zero, mul_zero])
theorem aux_sym_3991 {a} (e : aux_sym_4062 l *ᵥ a = a) : ⁅c, a⁆ = 0 := Y.aux_decl_63 (by
    have := sub_mem (linear_map_iff_lem_4.2 ⟨_, (Y.aux_sym_9157 e H.y₀).symm⟩) (Y.aux_decl_35 e (Y.aux_sym_208 aux_mem_lem_1004))
    rwa [lie_add, sub_add_cancel_left, lie_skew] at this) fun u => by
  rw [← neg_eq_zero, ← (aux_sym_1771 aux_mem_lem_1004).aux_decl_130, Y.aux_decl_24, map_zero, LinearMap.zero_apply]
theorem aux_sym_2362 {a} (e : aux_sym_4062 l *ᵥ a = a) (v) : aux_sym_4062 ψ *ᵥ ⁅a, v⁆ = ⁅aux_sym_4062 ψ *ᵥ a, aux_sym_4062 ψ *ᵥ v⁆ := sub_eq_zero.1 ((aux_sym_1771 aux_mem_lem_1004).aux_sym_115 fun u =>
  mul_left_cancel₀ Y.aux_lem_22192 (by
    rw [map_sub, mul_sub, ← Y.aux_sym_2730, ← neg_neg (aux_sym_4428 D _ _), ← (aux_sym_1771 aux_mem_lem_1004).aux_decl_130, Y.aux_sym_9157 e, Y.aux_sym_2730, (aux_sym_1771 aux_mem_lem_1004).aux_decl_130]; ring))
theorem aux_sym_6272 : aux_sym_4062 ψ *ᵥ c = 0 := (aux_sym_1771 aux_mem_lem_1004).aux_lem_4078 fun u => by rw [← Y.aux_decl_167 u, ← Y.aux_sym_2362 Y.aux_sym_2616, Y.aux_decl_24, mulVec_zero]
theorem aux_sym_154 (v u) : 𝐐[D, aux_sym_4062 φ *ᵥ y + c] v (aux_sym_4062 φ *ᵥ u) = q * 𝐐[H, y] (aux_sym_4062 ψ *ᵥ v) u := by
  rw [AuxStruct67.aux_sym_1750, AuxStruct67.aux_sym_1750, (aux_lem_18148 D).aux_sym_5344, add_lie, add_lie, Y.aux_decl_24, add_zero, ← Y.aux_eq_lem_124, Y.aux_decl_24, add_zero, ← Y.aux_eq_lem_124, ← mulVec_smul, ← mulVec_add,
    ← (aux_lem_18148 H).aux_sym_5344, (aux_sym_1771 aux_mem_lem_1004).symm, Y.aux_sym_2730, (aux_sym_1771 aux_mem_lem_1004).symm, mul_neg]
theorem up (d : matrixDef_334 1 φ) (w : q ≤ W) {T : ℝ} {u} (m : u ∈ aux_sym_9112 H y T) (m' : y ∈ H.X) : aux_sym_4062 φ *ᵥ u ∈ aux_sym_9112 D (aux_sym_4062 φ *ᵥ y + c) (W * T) := by
  obtain ⟨⟨a, rfl⟩, b⟩ := m
  obtain ⟨k, aux_sym_5270, aux_sym_5336, e⟩ := aux_le_lem_5732 d
  obtain rfl : k = 1 := by omega
  exact ⟨(e a).imp fun z e => (congrArg aux_sym_8218 (by simpa using e)).trans (eq_of_matrix_lem_481 φ _).symm, by
    rw [Y.aux_sym_154, Y.aux_decl_167]; exact mul_le_mul (by exact_mod_cast w) b ((aux_sym_1771 m').aux_sym_4426 _) W.cast_nonneg⟩
theorem aux_sym_9054 (d : matrixDef_334 W ψ) (w : 1 ≤ W * q) (m' : y ∈ H.X) : ∃ k : ℝ, k ≠ 0 ∧ ∀ T, ∀ v ∈ aux_sym_9112 D (aux_sym_4062 φ *ᵥ y + c) T,
    k • aux_sym_4062 ψ *ᵥ v ∈ aux_sym_9112 H y (W ^ 3 * T) := by
  obtain ⟨k, aux_sym_5270, aux_sym_5336, e⟩ := aux_le_lem_5732 d
  refine ⟨k, Nat.cast_ne_zero.2 aux_sym_5270.ne', ?_⟩
  rintro T _ ⟨⟨a, rfl⟩, b⟩
  have p := (aux_le_lem_587 (Y.aux_sym_208 m').1 (v := aux_sym_4062 φ *ᵥ aux_sym_4062 ψ *ᵥ aux_sym_1027 _ a) (by rw [Y.aux_sym_154, mulVec_sub, Y.aux_decl_167, sub_self]; simp)).trans b
  have z := (aux_sym_1771 m').aux_sym_4426 (aux_sym_4062 ψ *ᵥ aux_sym_1027 _ a)
  rw [Y.aux_sym_154, Y.aux_decl_167] at p
  refine ⟨(e a).imp fun z e => (congrArg aux_sym_8218 e).trans ((aux_eq_lem_3820 _ _).trans (congrArg₂ _ (Rat.cast_natCast k) (eq_of_matrix_lem_481 ψ _).symm)),
    (aux_eq_lem_14344 _ _).trans_le ?_⟩
  rw [pow_succ _ 2, mul_assoc]
  exact mul_le_mul (pow_le_pow_left₀ k.cast_nonneg (Nat.cast_le.2 aux_sym_5336) 2) ((le_mul_of_one_le_left z (by exact_mod_cast w)).trans
    ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left p W.cast_nonneg))) z (by positivity)
end aux_sym_10140

end aux_sym_6671.aux_sym_6529.aux_sym_5268
