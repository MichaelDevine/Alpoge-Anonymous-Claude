import Proofs.Matrix.MatrixSubmoduleLinearMap115
import Proofs.General.AuxDefs62

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace AuxNs1671.S
open Matrix Complex aux_sym_6671 aux_sym_6671.L Set Filter Topology
open aux_sym_9078 (aux_sym_6975 AuxNs196 aux_sym_2941 aux_sym_5808 aux_sym_822 AuxNs382)
open aux_sym_2832 (aux_sym_241 aux_sym_6869 auxDef_11792 auxDef_13014 auxDef_11251 aux_sym_267 aux_sym_358 aux_sym_4028 aux_sym_9323 aux_sym_10858)
variable {n m g r : ℕ} {D : aux_sym_2482 n} {y y₀ v v₀ : aux_sym_3583 n ℝ} {s s₀ μ : aux_sym_3583 n ℂ}

theorem aux_eq_zero_lem_1397 (h : AuxNs94 D y) : aux_sym_8248 D ℝ y = 0 := by_contra fun c => by
  have a : ∀ s ∈ G D ℝ 2, s = 0 := fun s q =>
    (smul_eq_zero.1 ((aux_eq_lem_7754 (aux_sym_9502 h) y q).symm.trans (h.2.2.2 s q))).resolve_left (mul_ne_zero two_ne_zero c)
  have b : ∀ v ∈ G D ℝ 1, v = 0 := fun v q => by_contra fun z => by
    simpa [a _ (aux_lem_12509 q (aux_lem_12509 (j := 0) h.1 q)), -mulVec_mulVec] using (h.2.2.1.choose_spec v q).2 z
  have e : W D ℝ = 0 := aux_eq_lem_4159 fun u => by rw [← aux_decl_456 (D := D) u, a _ (aux_sym_1112 u), b _ (aux_sym_341 u), add_zero, add_zero, aux_iff_lem_718.1 (aux_lem_419 u)]; simp
  exact c (by rw [aux_eq_lem_5002, trace_eq_lem_82 y, ← W, e]; simp)
theorem complex_eq_zero_lem_59 (h : AuxNs94 D y) : aux_sym_8248 D ℂ (aux_sym_135 y) = 0 := (aux_eq_lem_4965 ofRealHom y).symm.trans (by rw [aux_eq_zero_lem_1397 h, map_zero])
theorem AuxNs378 {k : ℕ} (h : v ∈ G D ℝ k) : aux_sym_135 v ∈ G D ℂ k := aux_sym_5801 ofRealHom h
theorem eventually_nhds_lem_3 (h : aux_sym_7951 D y v) : ∀ᶠ χ in 𝓝 v, aux_sym_7951 D y χ := by
  have := ((isCompact_sphere (0 : aux_sym_3583 n ℝ) 1).inter_right (G D ℝ 1).closed_of_finiteDimensional).eventually_forall_of_forall_eventually
    (x₀ := v) (P := fun χ u => 0 < χ ⬝ᵥ ad D.L ℝ u *ᵥ ad D.L ℝ y *ᵥ u) fun u q => continuous_const.continuousAt.eventually_lt
      (continuous_fst.dotProduct (((aux_sym_5248 D.L ℝ).continuous_of_finiteDimensional.comp continuous_snd).matrix_mulVec
        (continuous_const.matrix_mulVec continuous_snd))).continuousAt (h u q.2 (by rintro rfl; simpa using q.1))
  refine this.mono fun χ a u q z => ?_
  have p := norm_pos_iff.2 z
  have := a (‖u‖⁻¹ • u) ⟨by simp [norm_smul, p.ne'], (G D ℝ 1).smul_mem _ q⟩
  rw [aux_sym_8511, smul_mulVec, mulVec_smul, mulVec_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this
  exact (mul_pos_iff_of_pos_left (inv_pos.2 p)).1 ((mul_pos_iff_of_pos_left (inv_pos.2 p)).1 this)
def AuxNs163 (D : aux_sym_2482 n) (χ : Fin r → aux_sym_3583 n ℚ) : Prop := (r = 0 ∧ D.w = 0) ∨ (r ≠ 0 ∧ aux_sym_8248 D ℚ D.w = 1 ∧
  ∃ N : ℕ, ∀ i, ∃ j j', ∀ x : aux_sym_3583 n ℚ, x i = N * (2 * (2 * χ j ⬝ᵥ x) - 2 * (2 * χ j' ⬝ᵥ x)))
theorem aux_sym_4076 (h : AuxNs94 D y) : ∃ (r : ℕ) (χ : Fin r → aux_sym_3583 n ℚ), (∀ j, aux_sym_7951 D y (aux_decl_221 ℝ (χ j))) ∧ AuxNs163 D χ := by
  obtain w | w := aux_sym_9502 h
  · exact ⟨0, isEmptyElim, isEmptyElim, .inl ⟨rfl, w⟩⟩
  obtain ⟨χ, p⟩ := (DenseRange.piMap fun _ => Rat.denseRange_cast (𝕜 := ℝ)).mem_nhds
    (eventually_nhds_lem_3 (D := D) (y := y) fun u q => (h.2.2.1.choose_spec u q).2)
  obtain ⟨N, q⟩ := (eventually_all.2 fun i : Fin n => (show Tendsto (fun N : ℕ => aux_decl_221 ℝ χ + (1 / ((N : ℝ) + 1)) • Pi.single i 4⁻¹)
    atTop (𝓝 (aux_decl_221 ℝ χ)) by
      simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const (Pi.single i 4⁻¹ : aux_sym_3583 n ℝ)).const_add (aux_decl_221 ℝ χ)).eventually
      (eventually_nhds_lem_3 p)).exists
  refine ⟨n + 1, Fin.cons χ fun i => χ + (1 / ((N : ℚ) + 1)) • Pi.single i 4⁻¹, Fin.cases p fun i => ?_,
    .inr ⟨n.succ_ne_zero, w, N + 1, fun i => ⟨i.succ, 0, fun x => ?_⟩⟩⟩
  · convert q i using 1
    funext j
    by_cases e : j = i <;> simp [aux_decl_221, e]
  · simp only [Fin.cons_succ, Fin.cons_zero, add_dotProduct, smul_dotProduct, single_dotProduct, smul_eq_mul]
    push_cast; field_simp; ring

def aux_sym_6220 (D : aux_sym_2482 n) (y v : aux_sym_3583 n ℝ) (s : aux_sym_3583 n ℂ) : aux_sym_3583 n ℂ :=
  ((1 + ad D.L ℂ s) * (1 + ad D.L ℝ v + (2 : ℝ)⁻¹ • ad D.L ℝ v ^ 2).map ofReal) *ᵥ fun i => -I * y i - D.w i / 2
theorem complex_eq_lem_154 (h : AuxNs94 D y) (aux_sym_6589 : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) :
    AuxNs49 D ℂ *ᵥ aux_sym_6220 D y v s = -I • aux_sym_135 y - (2 : ℂ)⁻¹ • aux_decl_221 ℂ D.w ∧
    aux_sym_918 D ℂ *ᵥ aux_sym_6220 D y v s = I • ad D.L ℂ (aux_sym_135 y) *ᵥ aux_sym_135 v + (2 : ℂ)⁻¹ • aux_sym_135 v ∧
    aux_sym_3199 D ℂ *ᵥ aux_sym_6220 D y v s = (I / 2) • ad D.L ℂ (aux_sym_135 v) *ᵥ ad D.L ℂ (aux_sym_135 y) *ᵥ aux_sym_135 v + s := by
  have a := AuxNs378 (k := 0) h.1
  have b := AuxNs378 aux_sym_6589
  have c : _ ∈ G D ℂ 1 := aux_lem_12509 (j := 0) (k := 1) a b
  have d : _ ∈ G D ℂ 2 := aux_lem_12509 (j := 1) (k := 1) b c
  have := aux_lem_361 (sub_mem (Submodule.smul_mem _ (-I) a) (Submodule.smul_mem _ (2 : ℂ)⁻¹ aux_sym_6643)) (add_mem (Submodule.smul_mem _ I c)
    (Submodule.smul_mem _ (2 : ℂ)⁻¹ b)) (add_mem (Submodule.smul_mem _ (I / 2) d) hs)
  refine (congrArg (fun z => AuxNs49 D ℂ *ᵥ z = _ ∧ aux_sym_918 D ℂ *ᵥ z = _ ∧ aux_sym_3199 D ℂ *ᵥ z = _) ?_).mp this
  have e : (1 + ad D.L ℝ v + (2 : ℝ)⁻¹ • ad D.L ℝ v ^ 2).map ofReal = 1 + ad D.L ℂ (aux_sym_135 v) + (2 : ℂ)⁻¹ • ad D.L ℂ (aux_sym_135 v) ^ 2 := by
    change ofRealHom.mapMatrix _ = _
    rw [map_add, map_add, map_one, aux_eq_lem_11633, map_pow, complex_eq_lem_106]; rfl
  rw [aux_sym_6220, e, show (fun i => -I * y i - D.w i / 2) = -I • aux_sym_135 y - (2 : ℂ)⁻¹ • aux_decl_221 ℂ D.w from
    funext fun i => by simp [aux_sym_135, aux_decl_221, div_eq_inv_mul]]
  simp only [← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_add, mulVec_sub, mulVec_smul, mulVec_neg, aux_eq_lem_3853 b,
    aux_eq_lem_3853 hs, aux_eq_lem_10312 (aux_sym_135 v) (aux_sym_135 y), aux_eq_lem_10312 s (aux_sym_135 y), aux_sym_6513, aux_sym_2068 hs b, aux_sym_2068 hs c, aux_sym_6960 hs d,
    aux_eq_lem_7754 (aux_sym_9502 h) _ hs, complex_eq_zero_lem_59 h, mulVec_zero]
  module
theorem complex_iff_lem_17 (h : AuxNs94 D y₀) (aux_sym_6589 : v₀ ∈ G D ℝ 1) (hs : s₀ ∈ G D ℂ 2) :
    μ ∈ aux_sym_94 D (aux_sym_6220 D y₀ v₀ s₀) ↔ ∃ y ∈ aux_sym_7783 D y₀, ∃ v ∈ G D ℝ 1, ∃ s ∈ G D ℂ 2, μ = aux_sym_6220 D y v s := by
  have p : ∀ {y v s}, AuxNs94 D y → v ∈ G D ℝ 1 → s ∈ G D ℂ 2 → (fun i => -((AuxNs49 D ℂ *ᵥ aux_sym_6220 D y v s) i).im) = y := fun a b c => by
    rw [(complex_eq_lem_154 a b c).1]; funext i; simp [aux_sym_135, aux_decl_221]
  refine ⟨fun q => ?_, ?_⟩
  · obtain ⟨y, v, s, a, b, c, rfl⟩ := connectedComponentIn_subset _ _ q
    refine ⟨y, (isPreconnected_connectedComponentIn.image (fun μ i => -((AuxNs49 D ℂ *ᵥ μ) i).im) (by fun_prop)).subset_connectedComponentIn
      ⟨_, mem_connectedComponentIn (F := aux_sym_8060 D) ⟨_, _, _, h, aux_sym_6589, hs, rfl⟩, p h aux_sym_6589 hs⟩ ?_ ⟨_, q, p a b c⟩, v, b, s, c, rfl⟩
    rintro _ ⟨_, q, rfl⟩
    obtain ⟨y, v, s, a, b, c, rfl⟩ := connectedComponentIn_subset _ _ q
    exact (congrArg (AuxNs94 D) (p a b c)).mpr a
  · rintro ⟨y, a, v, b, s, c, rfl⟩
    refine ((isPreconnected_connectedComponentIn.prod ((G D ℝ 1).convex.isPreconnected.prod
      ((G D ℂ 2).restrictScalars ℝ).convex.isPreconnected)).image (fun t => aux_sym_6220 D t.1 t.2.1 t.2.2)
      (Continuous.continuousOn ?_)).subset_connectedComponentIn ⟨(y₀, v₀, s₀), ⟨mem_connectedComponentIn h, aux_sym_6589, hs⟩, rfl⟩ ?_
        ⟨(y, v, s), ⟨a, b, c⟩, rfl⟩
    · unfold aux_sym_6220 ad; fun_prop
    · rintro _ ⟨t, q, rfl⟩
      exact ⟨_, _, _, aux_sym_7783.aux_lem_276 q.1, q.2.1, q.2.2, rfl⟩
theorem aux_eq_lem_10035 {X : AuxNs196 g ℝ} (h : X * X = -1) (p : (-(J (Fin g) ℝ * X)).PosDef) : ∃ τ ∈ aux_sym_5808 g, aux_sym_822 τ = X := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, X = fromBlocks a b c d := ⟨_, _, _, _, X.fromBlocks_toBlocks.symm⟩
  have e : -(J (Fin g) ℝ * fromBlocks a b c d) = fromBlocks c d (-a) (-b) := by simp [J, fromBlocks_multiply, fromBlocks_neg]
  rw [e] at p
  have pc : c.PosDef := p.submatrix Sum.inl_injective
  have u := pc.det_pos.ne'.isUnit
  have s1 : cᵀ = c := pc.1
  have s2 : dᵀ = -a := (isHermitian_fromBlocks_iff.1 p.1).2.1
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg, fromBlocks_inj, neg_zero] at h
  have e1 : d = -(c * (a * c⁻¹)) := by
    rw [← mul_assoc, eq_neg_of_add_eq_zero_left h.2.2.1, neg_mul, neg_neg, mul_nonsing_inv_cancel_right _ _ u]
  have e2 : (a * c⁻¹)ᵀ = a * c⁻¹ := by
    rw [transpose_mul, transpose_nonsing_inv, s1, ← neg_neg aᵀ, ← transpose_neg, ← s2, transpose_transpose, e1, neg_neg,
      nonsing_inv_mul_cancel_left _ _ u]
  have aux_sym_7858 : c⁻¹ᵀ = c⁻¹ := pc.inv.1
  obtain ⟨τ, r, i⟩ : ∃ τ : aux_sym_9078.aux_sym_3628 g, τ.map re = a * c⁻¹ ∧ τ.map im = c⁻¹ := ⟨Matrix.of fun i j => ⟨_, _⟩, rfl, rfl⟩
  refine ⟨τ, ⟨Matrix.ext fun k l => Complex.ext ?_ ?_, i ▸ pc.inv⟩, ?_⟩
  · rw [← r] at e2; exact congrFun (congrFun e2 k) l
  · rw [← i] at aux_sym_7858; exact congrFun (congrFun aux_sym_7858 k) l
  rw [aux_sym_822, r, i, nonsing_inv_nonsing_inv _ u, nonsing_inv_mul_cancel_right _ _ u, ← e1, ← mul_assoc,
    eq_sub_of_add_eq h.1, sub_mul, mul_nonsing_inv_cancel_right _ _ u]
  simp
theorem aux_eq_lem_5520 (l : AuxNs382) {τ τ' : aux_sym_9078.aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) (h' : τ' ∈ aux_sym_5808 g) (c : aux_sym_822 τ * aux_sym_822 τ' = aux_sym_822 τ' * aux_sym_822 τ) : τ = τ' := by
  obtain ⟨a, -, b, -⟩ := (l g).1 τ h
  obtain ⟨a', -, b', -⟩ := (l g).1 τ' h'
  refine (l g).2.1 h h' (sub_eq_zero.1 ((b.add b').isUnit.mul_right_eq_zero.1 ?_))
  simp only [aux_sym_9078.aux_sym_9137]
  linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (c - a + a')
theorem aux_lem_7522 {a b : Type} : Function.Injective (aux_sym_267 : Matrix a b ℝ → _) := map_injective ofReal_injective
theorem aux_lem_7235 {a b c : Type} [Fintype b] (A : Matrix a b ℝ) (B : Matrix b c ℝ) : aux_sym_267 (A * B) = aux_sym_267 A * aux_sym_267 B :=
  Matrix.map_mul (f := ofRealHom)
theorem aux_lem_13777 (l : AuxNs382) (M : auxDef_11792) (aux_sym_7414 : auxDef_13014) (aux_sym_9823 : auxDef_11251) : InjOn aux_sym_2832.aux_sym_8744 (aux_sym_10858 g r) := fun T h T' h' e => by
  rw [(aux_sym_9823 g r T h).2.2.1, (aux_sym_9823 g r T' h').2.2.1, ((M g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.1] at e
  have a : aux_sym_358 T = aux_sym_358 T' := (l g).2.1 h.2 h'.2 (aux_lem_7522 e.2.1)
  have b : aux_sym_4028 T = aux_sym_4028 T' := Matrix.ext fun i j => by simpa [aux_sym_267] using congrArg im (congrFun (congrFun e.2.2.1 i) j)
  have c := e.2.2.2
  rw [a, b, sub_left_inj] at c
  rw [← ((aux_sym_7414 g r).1 T h).1, ← ((aux_sym_7414 g r).1 T' h').1, a, b, smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) c]

namespace aux_sym_9860
variable (k : aux_sym_9860 D g r)
theorem aux_eq_lem_11592 (h : AuxNs94 D y) (p : ∀ j, aux_sym_7951 D y (aux_decl_221 ℝ (k.χ j))) : ∃ τ ∈ aux_sym_5808 g, aux_sym_822 τ = (2 : ℝ) • k.a ℝ y := by
  have e : ∀ j, ∀ u ∈ G D ℝ 1, k.a ℝ y *ᵥ aux_sym_3042 ℝ (k.E j) *ᵥ u = aux_sym_3042 ℝ (k.E j) *ᵥ ad D.L ℝ y *ᵥ u := fun j u q => by
    rw [k.aux_sym_8030 _ q, aux_eq_zero_lem_1397 h, (aux_eq_zero_lem_1977 h.1).1, zero_smul, sub_zero]
  refine aux_eq_lem_10035 (k.ext1 fun j u q => ?_) (PosDef.of_dotProduct_mulVec_pos ?_ fun u z => ?_)
  · have := congrArg (aux_sym_3042 ℝ (k.E j) *ᵥ ·) (h.2.2.1.choose_spec u q).1
    simp only [← mulVec_mulVec, smul_mulVec, mulVec_smul, pow_two, e j _ q, e j _ (aux_lem_12509 (j := 0) h.1 q), neg_mulVec, one_mulVec,
      mulVec_neg] at this ⊢
    linear_combination (norm := module) this
  · refine (conjTranspose_eq_transpose_of_trivial _).trans ?_
    have := k.aux_lem_30172 (aux_sym_9502 h) y
    simp only [aux_sym_2941, two_smul, transpose_neg, transpose_mul, transpose_add, J_transpose] at this ⊢
    linear_combination (norm := noncomm_ring) this + this
  · obtain ⟨j, c⟩ : ∃ j, aux_sym_3042 ℝ (k.F j) *ᵥ u ≠ 0 := by_contra fun c => z (by
      rw [← k.aux_decl_369 u]; exact Finset.sum_eq_zero fun j _ => by rw [not_not.1 fun q => c ⟨j, q⟩, mulVec_zero])
    rw [star_trivial, ← k.aux_decl_369 u, sum_dotProduct]
    simp only [neg_mulVec, ← mulVec_mulVec, smul_mulVec, mulVec_sum, mulVec_smul, e _ _ (k.aux_sym_6514 u), dotProduct_neg, dotProduct_smul,
      dotProduct_sum, k.aux_eq_lem_16030, smul_ite, smul_zero, neg_ite, neg_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, smul_neg, neg_neg, (aux_lem_15571 (k.aux_sym_6514 u)).2.1,
      (aux_lem_15571 (aux_lem_12509 (j := 0) h.1 (k.aux_sym_6514 u))).2.1]
    refine Finset.sum_pos' (fun i _ => mul_nonneg two_pos.le ?_) ⟨j, Finset.mem_univ j, mul_pos two_pos (p j _ (k.aux_sym_6514 u) c)⟩
    by_cases c : aux_sym_3042 ℝ (k.F i) *ᵥ u = 0
    exacts [by simp [c, -mulVec_mulVec], (p i _ (k.aux_sym_6514 u) c).le]
variable {R : Type} [Field R] [CharZero R] (S : AuxNs163 D k.χ) (M : auxDef_11792)
theorem aux_eq_lem_7353 (x : aux_sym_3583 n R) : k.ρ R M x = aux_sym_241 (-aux_sym_8248 D R (AuxNs49 D R *ᵥ x)) (k.a R (AuxNs49 D R *ᵥ x)) (k.v R (aux_sym_918 D R *ᵥ x)) (k.s R (aux_sym_3199 D R *ᵥ x)) := by
  rw [aux_lem_6188, aux_decl_275, aux_decl_395, aux_decl_131]; rfl
theorem aux_iff_lem_1398 {c : R} {a v S x} : aux_sym_241 c a v S = k.ρ R M x ↔ (r = 0 ∨ c = -aux_sym_8248 D R x) ∧ a = k.a R x ∧ v = k.v R x ∧ S = k.s R x :=
  ((M g r).1 R _ _ 0 _ _ _ _ _ _).2.1
theorem aux_iff_lem_704 {x y : aux_sym_3583 n R} : k.ρ R M y = k.ρ R M x ↔ (r = 0 ∨ -aux_sym_8248 D R y = -aux_sym_8248 D R x) ∧ k.a R y = k.a R x ∧ k.v R y = k.v R x ∧
    k.s R y = k.s R x := k.aux_iff_lem_1398 M
theorem aux_sym_5470 {x : aux_sym_3583 n R} (h : x ∈ G D R 2) : k.ρ R M x = aux_sym_241 0 0 0 (k.s R x) := by simp [k.aux_eq_lem_7353, aux_sym_8228 h, aux_sym_8248]
include S
theorem aux_eq_zero_lem_1731 : r = 0 ∨ aux_sym_8248 D R (aux_decl_221 R D.w) = 1 :=
  S.imp And.left fun q => (aux_eq_lem_4965 (Rat.castHom R) _).symm.trans (by rw [q.2.1, map_one])
theorem aux_sym_7481 : k.a R (aux_decl_221 R D.w) = 0 := k.ext1 fun j u q => by
  rw [k.aux_sym_8030 _ q, (k.aux_eq_zero_lem_1731 S).resolve_left j.pos.ne', (aux_eq_zero_lem_1977 aux_sym_6643).1, ← W, aux_iff_lem_718.1 q]; simp
theorem aux_sym_110 (aux_sym_7414 : auxDef_13014) (aux_sym_9823 : auxDef_11251) (h : AuxNs94 D y) (aux_sym_6589 : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) {τ : aux_sym_9078.aux_sym_3628 g} (t : τ ∈ aux_sym_5808 g)
    (e : aux_sym_822 τ = (2 : ℝ) • k.a ℝ y) : ∃ T ∈ aux_sym_10858 g r, aux_sym_358 T = τ ∧ aux_sym_4028 T = k.v ℝ v ∧ aux_sym_2832.aux_sym_8744 T = (2 * I) • k.ρ ℂ M (aux_sym_6220 D y v s) := by
  obtain ⟨a, b, c, d, -⟩ := (aux_sym_7414 g r).2.1 τ t (k.v ℝ v) (k.s ℂ s) (isSymm_diagonal _)
  obtain ⟨aux_sym_1305, f1, f2⟩ := complex_eq_lem_154 h aux_sym_6589 hs
  have aux_sym_3129 := AuxNs378 (k := 0) h.1
  have v1 := AuxNs378 aux_sym_6589
  have e1 : aux_sym_267 (aux_sym_822 τ) = (2 : ℂ) • k.a ℂ (aux_sym_135 y) := by rw [e, two_smul, two_smul, ← map_add, ← map_add]; exact (k.aux_lem_20448 ofRealHom _).trans (congrArg _ (funext fun _ => ofReal_add _ _))
  have e2 : aux_sym_267 (k.v ℝ v) = k.v ℂ (aux_sym_135 v) := k.aux_eq_lem_11887 ofRealHom v
  have aux_sym_7858 : k.v ℂ (ad D.L ℂ (aux_sym_135 y) *ᵥ aux_sym_135 v) = k.a ℂ (aux_sym_135 y) * k.v ℂ (aux_sym_135 v) := by
    rw [k.aux_lem_9634, ← k.aux_decl_395 (aux_sym_135 y), (aux_eq_zero_lem_1977 aux_sym_3129).2.1, complex_eq_zero_lem_59 h]; simp
  refine ⟨_, a, b, c, ?_⟩
  rw [(aux_sym_9823 g r _ a).2.2.1, b, c, d, ← map_smul (k.ρ ℂ M), k.aux_eq_lem_7353, mulVec_smul, mulVec_smul, mulVec_smul, aux_sym_1305, f1, f2,
    ((M g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.1, aux_lem_7235, show aux_sym_267 (aux_sym_6869 _ _) = aux_sym_6869 (aux_sym_267 _) (aux_sym_267 _) from aux_eq_lem_7659 ofRealHom _ _, aux_lem_7235, e1, e2]
  simp only [map_smul, map_sub, map_add, k.aux_sym_7481 S, aux_sym_7858, k.aux_lem_16305 (aux_sym_9502 h) (aux_sym_135 v), aux_eq_zero_lem_352, aux_eq_zero_lem_767 v1, aux_sym_6869, Matrix.smul_mul, Matrix.mul_smul,
    transpose_smul]
  refine ⟨(k.aux_eq_zero_lem_1731 (R := ℂ) S).imp_right fun q => ?_, ?_, ?_, ?_⟩
  · rw [aux_sym_8248, smul_dotProduct, sub_dotProduct, smul_dotProduct, smul_dotProduct, ← aux_sym_8248, ← aux_sym_8248, q, complex_eq_zero_lem_59 h]; simp only [smul_eq_mul]; ring
  all_goals match_scalars <;> ring_nf <;> simp
variable {L' : MatrixSumStruct m} {α : Matrix (Fin m) (Fin n) ℚ} {β : Matrix (Fin n) (Fin m) ℚ} (A : AuxStruct17 D L' α β) (h : AuxNs94 D y₀)
include A h
theorem inj (x : aux_sym_3583 n ℚ) (e : k.ρ ℚ M x = 0) (q : α *ᵥ x = 0) : x = 0 := by
  suffices t : x ∈ G D ℚ 0 ∧ ad D.L ℚ x = 0 by
    have z : ad D.L ℝ (aux_decl_221 ℝ x) = 0 := (aux_eq_lem_10227 (Rat.castHom ℝ) x).symm.trans (by rw [t.2, Matrix.map_zero _ (map_zero _)])
    exact funext fun i => Rat.cast_eq_zero.1 (congrFun (A.aux_sym_7755 (d := aux_decl_221 ℝ x) h (aux_sym_5801 (Rat.castHom ℝ) t.1)
      (A.aux_sym_3937.2 (by rw [z, mul_zero])) (by simp [trace_eq_lem_82, z]) (by simp [trace_eq_lem_82, z])) i)
  obtain ⟨-, w⟩ | ⟨aux_sym_6612, -, N, p⟩ := S
  · exact ⟨aux_decl_409 w x, aux_eq_lem_4159 fun u => ((A.aux_sym_7989 (aux_decl_409 w x)).1 q u (aux_decl_409 w u)).trans (zero_mulVec u).symm⟩
  obtain ⟨c, e0, e1, e2⟩ := (k.aux_iff_lem_704 M).1 (e.trans (map_zero (k.ρ ℚ M)).symm)
  rw [map_zero] at e0 e1 e2
  have c : aux_sym_8248 D ℚ x = 0 := by simpa [aux_sym_8248] using c.resolve_left aux_sym_6612
  obtain ⟨j⟩ := Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero aux_sym_6612)
  have u : ∀ z, aux_sym_3042 ℚ (k.E j) *ᵥ z = 0 → aux_sym_918 D ℚ *ᵥ z = 0 := fun z a => by
    simpa [a, -mulVec_mulVec] using (k.aux_eq_lem_12591 (i := j) (j := j) z).symm
  have aux_sym_9368 : aux_sym_3199 D ℚ *ᵥ x = 0 := funext fun i => by
    obtain ⟨j, j', p⟩ := p i
    have := fun j => (diagonal_apply_eq _ j).symm.trans (congrFun (congrFun e2 j) j)
    rw [p (aux_sym_3199 D ℚ *ᵥ x), ← aux_eq_lem_7805 (k.χ j), ← aux_eq_lem_7805 (k.χ j'), this, this]; simp
  have x0 : x ∈ G D ℚ 0 := by
    rw [← aux_decl_456 (D := D) x, aux_sym_9368, u x (funext fun i => congrFun (congrFun e1 i) j), add_zero, add_zero]; exact aux_lem_419 x
  refine ⟨x0, aux_eq_lem_4159 fun z => ?_⟩
  have := k.aux_sym_8030 (j := j) x (aux_sym_341 z)
  rw [e0, c, (aux_eq_zero_lem_1977 x0).1, zero_smul, sub_zero, zero_mulVec] at this
  rw [← aux_decl_456 (D := D) z, mulVec_add, mulVec_add, (A.aux_sym_7989 x0).1 q _ (aux_lem_419 z), aux_eq_lem_7754 (aux_sym_9502 h) _ (aux_sym_1112 z), c, ← (aux_lem_15571 (aux_lem_12509 x0 (aux_sym_341 z))).2.1,
    u _ this.symm]
  simp
theorem aux_eq_lem_2563 {x x' : aux_sym_3583 n R} (e : k.ρ R M x = k.ρ R M x') (q : aux_sym_3042 R α *ᵥ x = aux_sym_3042 R α *ᵥ x') : x = x' :=
  sub_eq_zero.1 (eq_zero_of_linear_map_lem_18 fun φ => k.inj S M A h _ (by
    rw [← sub_eq_zero, ← map_sub, ← k.sum_eq_lem_586] at e
    rw [← k.sum_eq_lem_586, ← Matrix.map_zero φ φ.map_zero, ← e]
    exact (Finset.sum_congr rfl fun i _ => (eq_of_matrix_lem_18 φ _ _).symm).trans (map_sum φ.mapMatrix _ _).symm)
    (by rw [← aux_eq_lem_13155, mulVec_sub, q, sub_self]; exact funext fun _ => φ.map_zero))
theorem rel (l : AuxNs382) (aux_sym_7414 : auxDef_13014) (aux_sym_9823 : auxDef_11251) (p : ∀ j, aux_sym_7951 D y₀ (aux_decl_221 ℝ (k.χ j))) (aux_sym_6589 : v₀ ∈ G D ℝ 1) (hs : s₀ ∈ G D ℂ 2) :
    μ ∈ aux_sym_94 D (aux_sym_6220 D y₀ v₀ s₀) ↔ ∃ x ∈ aux_sym_10858 g r ×ˢ aux_sym_6671.aux_sym_94 L' (aux_sym_3042 ℝ α *ᵥ y₀), aux_sym_135 x.2 = I • aux_sym_3042 ℂ α *ᵥ μ ∧
      aux_sym_2832.aux_sym_8744 x.1 = (2 * I) • k.ρ ℂ M μ := by
  have c : ∀ y, aux_sym_135 (aux_sym_3042 ℝ α *ᵥ y) = aux_sym_3042 ℂ α *ᵥ aux_sym_135 y := fun y => by rw [eq_of_matrix_lem_759, ← eq_of_ring_hom_lem_161 ofRealHom]; rfl
  have f : ∀ {y v s}, AuxNs94 D y → v ∈ G D ℝ 1 → s ∈ G D ℂ 2 → aux_sym_135 (aux_sym_3042 ℝ α *ᵥ y) = I • aux_sym_3042 ℂ α *ᵥ aux_sym_6220 D y v s := fun a b d => by
    rw [← A.aux_eq_lem_9396 (R := ℂ), ← mulVec_mulVec, (complex_eq_lem_154 a b d).1, mulVec_sub, mulVec_smul, mulVec_smul, A.aux_sym_7481, c]; simp [smul_smul]
  rw [complex_iff_lem_17 h aux_sym_6589 hs]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, a, v, b, s, d, rfl⟩
    obtain ⟨τ, t, e⟩ := k.aux_eq_lem_11592 (aux_sym_7783.aux_lem_276 a) fun j => (A.aux_sym_3262 h a).1 _ (p j)
    obtain ⟨T, q, -, -, u⟩ := k.aux_sym_110 S M aux_sym_7414 aux_sym_9823 (aux_sym_7783.aux_lem_276 a) b d t e
    exact ⟨(T, _), ⟨q, A.aux_lem_221 h a⟩, f (aux_sym_7783.aux_lem_276 a) b d, u⟩
  rintro ⟨⟨T, z⟩, ⟨q, o⟩, e1, e2⟩
  obtain ⟨y, a, rfl, u⟩ := A.aux_sym_1139 h o
  have hy := aux_sym_7783.aux_lem_276 a
  have aux_sym_3129 := AuxNs378 (k := 0) hy.1
  obtain ⟨τ, t, e⟩ := k.aux_eq_lem_11592 hy fun j => u.1 _ (p j)
  obtain ⟨v, b, b'⟩ : ∃ v ∈ G D ℝ 1, k.v ℝ v = k.v ℝ fun i => (((2 * I) • μ) i).im := ⟨_, aux_sym_341 _, k.aux_decl_395 _⟩
  obtain ⟨s, d, d'⟩ : ∃ s ∈ G D ℂ 2, (I / 2) • ad D.L ℂ (aux_sym_135 v) *ᵥ ad D.L ℂ (aux_sym_135 y) *ᵥ aux_sym_135 v + s = aux_sym_3199 D ℂ *ᵥ μ :=
    ⟨_, sub_mem (aux_sym_1112 μ) (Submodule.smul_mem _ _ (aux_lem_12509 (j := 1) (k := 1) (AuxNs378 b) (aux_lem_12509 (j := 0) (k := 1) aux_sym_3129 (AuxNs378 b)))), add_sub_cancel _ _⟩
  obtain ⟨T', q', t1, t2, aux_sym_7858⟩ := k.aux_sym_110 S M aux_sym_7414 aux_sym_9823 hy b d t e
  refine ⟨y, a, _, b, _, d, smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) 
    (k.aux_eq_lem_2563 (x := (2 * I) • μ) (x' := (2 * I) • aux_sym_6220 D y v s) S M A h ?_ ?_)⟩
  swap
  · rw [mulVec_smul, mulVec_smul, mul_smul, mul_smul, ← e1, ← f hy b d]
  rw [← map_smul] at e2 aux_sym_7858
  obtain ⟨a0, a1, a2, -⟩ := (k.aux_iff_lem_1398 M).1 ((aux_sym_9823 g r T q).2.2.1.symm.trans e2)
  obtain ⟨aux_sym_3389, aux_sym_8407, aux_sym_6691, -⟩ := (k.aux_iff_lem_1398 M).1 ((aux_sym_9823 g r T' q').2.2.1.symm.trans aux_sym_7858)
  have g1 : aux_sym_358 T = τ := aux_eq_lem_5520 l q.2 t (aux_lem_7522 (by
    have := k.aux_eq_lem_4042 (AuxNs49 D ℂ *ᵥ (2 * I) • μ - (2 : ℂ) • aux_sym_135 y) (aux_sym_135 y)
    rw [(A.aux_sym_7989 (sub_mem (aux_lem_419 _) (Submodule.smul_mem _ _ aux_sym_3129))).1 (by
      rw [mulVec_sub, mulVec_mulVec, A.aux_eq_lem_9396, mulVec_smul, mulVec_smul, mul_smul, ← e1, c, sub_self]) _ aux_sym_3129, map_zero, map_sub, k.aux_decl_275,
      two_smul ℂ (aux_sym_135 y), map_add, ← show aux_sym_267 (k.a ℝ y) = k.a ℂ (aux_sym_135 y) from k.aux_lem_20448 ofRealHom y] at this
    rw [aux_lem_7235, aux_lem_7235, a1, e, two_smul ℝ, show aux_sym_267 (k.a ℝ y + k.a ℝ y) = aux_sym_267 _ + aux_sym_267 _ from Matrix.map_add _ ofReal_add _ _]
    linear_combination (norm := noncomm_ring) -this - this))
  have g2 : aux_sym_4028 T = aux_sym_4028 T' := by
    rw [t2, b']
    ext i j
    have := congrArg im (congrFun (congrFun a2 i) j)
    generalize (2 * I) • μ = ν at this ⊢
    simpa [aux_sym_267, aux_sym_9860.v, aux_sym_3042, mulVec, dotProduct] using this
  refine (k.aux_iff_lem_704 M).2 ⟨a0.elim .inl fun a0 => aux_sym_3389.imp_right a0.symm.trans, by rw [← a1, ← aux_sym_8407, g1, t1],
    by rw [← a2, ← aux_sym_6691, g1, g2, t1], ?_⟩
  rw [map_smul, map_smul, ← k.aux_decl_131, ← k.aux_decl_131 (aux_sym_6220 _ _ _ _), (complex_eq_lem_154 hy b d).2.2, d']
end aux_sym_9860

theorem aux_lem_17483 (l : AuxNs382) (M : auxDef_11792) (aux_sym_7414 : auxDef_13014) (aux_sym_9823 : auxDef_11251) (sp : aux_sym_2902.linearMapDef_113) (pd : aux_sym_2902.AuxNs217) : auxDef_6233 := by
  rintro n D _ ⟨y₀, v₀, s₀, h, aux_sym_6589, hs, rfl⟩
  obtain ⟨m, L', α, β, A⟩ := aux_decl_76 D
  obtain ⟨r, _, p, S⟩ := aux_sym_4076 h
  obtain ⟨g, k, rfl⟩ := aux_eq_lem_14881 h _ p
  obtain ⟨aux_sym_9779, ρ, π, sg⟩ := sp g
  obtain ⟨E, e, pr⟩ := pd aux_sym_9779 ⟨m, L', _, A.aux_sym_8060 h⟩
  have c : ∀ x i j, k.ρ ℚ M x (aux_sym_2832.aux_sym_7858 g r (.inl i)) (aux_sym_2832.aux_sym_7858 g r (.inr (.inr j))) = (aux_sym_3042 ℚ (k.E j) *ᵥ x) i := fun x i j => by
    simp [aux_sym_9860.ρ, aux_sym_9860.ρ₀, aux_sym_241, aux_sym_2832.aux_sym_7739, aux_sym_9860.v]
  have c' : ∀ (v : Fin r → aux_sym_3583 n ℚ), (fun i => ∑ j, k.ρ ℚ M (v j) (aux_sym_2832.aux_sym_7858 g r (.inl i)) (aux_sym_2832.aux_sym_7858 g r (.inr (.inr j)))) =
      ∑ j, aux_sym_3042 ℚ (k.E j) *ᵥ v j := fun v => funext fun i => by simp only [c, Finset.sum_apply]
  refine ⟨g, r, ⟨_, aux_sym_9779, E, ρ, π, e, sg, pr⟩, D.u.map (k.s ℚ), ⟨⟨k.ρ ℚ M, α, fun μ => Classical.epsilon fun x =>
    x ∈ aux_sym_10858 g r ×ˢ aux_sym_6671.aux_sym_94 L' (aux_sym_3042 ℝ α *ᵥ y₀) ∧ aux_sym_135 x.2 = I • aux_sym_3042 ℂ α *ᵥ μ ∧ aux_sym_2832.aux_sym_8744 x.1 = (2 * I) • k.ρ ℂ M μ, ⟨?_, fun B => ?_⟩,
    fun x => ⟨?_, A.hom x, k.aux_eq_lem_2228 M (aux_sym_9502 h) x⟩, ⟨A.aux_decl_128, k.inj S M A h, ?_, fun x q => (A.aux_sym_7989 (R := ℚ) q).1⟩, fun μ x => ?_,
    ⟨mapsTo_univ _ _, fun u a v b q => funext fun j => ?_, fun u _ => ⟨_, fun j => k.aux_sym_6514 u, (c' _).trans (k.aux_decl_369 u)⟩⟩, fun s q d i => ?_⟩⟩⟩
  · rintro _ ⟨x, -, rfl⟩
    exact isSymm_diagonal _
  · rw [(M g r).2.2.1]
    exact ⟨fun ⟨_, ⟨x, a, b⟩, d⟩ => ⟨x, a, by rw [d, ← b, k.aux_sym_5470 M (D.low a)]⟩, fun ⟨x, a, b⟩ => ⟨_, ⟨x, a, rfl⟩, b.trans (k.aux_sym_5470 M (D.low a))⟩⟩
  · exact (((M g r).2.1 ℚ _ _).2 ⟨_, _, _, k.aux_lem_30172 (aux_sym_9502 h) x, isSymm_diagonal _, rfl⟩).imp_right fun q => ⟨_, q⟩
  · rw [eq_neg_iff_add_eq_zero, ← map_zero (k.ρ ℚ M), ← one_smul ℚ (aux_sym_2832.aux_sym_237 g r), ← aux_eq_lem_7805 D.w, k.aux_eq_lem_7353, aux_sym_2832.aux_sym_237,
      ((M g r).1 ℚ _ _ _ _ _ _ _ _ _).1]
    refine (k.aux_iff_lem_1398 M).2 ⟨(k.aux_eq_zero_lem_1731 (R := ℚ) S).imp_right fun q => ?_, ?_⟩
    · rw [aux_lem_6188, q]; simp [aux_sym_8248]
    · simp [aux_eq_zero_lem_1977 aux_sym_6643, k.aux_sym_7481 S]
  · have := k.rel (μ := μ) S M A h l aux_sym_7414 aux_sym_9823 p aux_sym_6589 hs
    rw [show ∑ i, μ i • aux_sym_2832.toC (k.ρ ℚ M (Pi.single i 1)) = _ from k.sum_eq_lem_586 M μ]
    refine ⟨fun q => q.2 ▸ Classical.epsilon_spec (this.1 q.1), fun q => ⟨this.2 ⟨x, q⟩, ?_⟩⟩
    have q' := Classical.epsilon_spec (this.1 (this.2 ⟨x, q⟩))
    exact Prod.ext (aux_lem_13777 l M aux_sym_7414 aux_sym_9823 q.1.1 q'.1.1 (q.2.2.trans q'.2.2.symm))
      (funext fun i => ofReal_injective (congrFun (q.2.1.trans q'.2.1.symm) i))
  · simpa [mulVec_sum, k.aux_eq_lem_12591, aux_lem_15571 (a j), aux_lem_15571 (b j), -mulVec_mulVec] using
      congrArg (aux_sym_3042 ℚ (k.F j) *ᵥ ·) ((c' u).symm.trans (q.trans (c' v)))
  · obtain ⟨-, w⟩ | ⟨-, -, N, p⟩ := S
    · rw [← (aux_sym_8228 q).2.2, (aux_eq_zero_lem_1977 (aux_decl_409 w s)).2.2]; rfl
    obtain ⟨j, j', p⟩ := p i
    have t : ∀ j, ∃ z : ℤ, 2 * (2 * k.χ j ⬝ᵥ s) = z := fun j => ⟨_, (Rat.coe_int_num_of_den_eq_one (by
      simpa [k.aux_sym_5470 M q, aux_sym_241, aux_sym_2832.aux_sym_7739, aux_sym_9860.s, aux_sym_8228 q, aux_eq_lem_7805] using d (aux_sym_2832.aux_sym_7858 g r (.inr (.inl j))) (aux_sym_2832.aux_sym_7858 g r (.inr (.inr j))))).symm⟩
    obtain ⟨z, a⟩ := t j
    obtain ⟨z', b⟩ := t j'
    rw [p s, a, b]
    exact_mod_cast Rat.den_intCast (N * (z - z'))
theorem aux_lem_9840 (a : AuxStruct182) (y : AuxStruct119) : auxDef_6233 := aux_lem_17483 a.G.f.fld_267 a.l.aux_sym_1008 a.l.fld_558 a.l.aux_sym_8447 y.aux_sym_8210 y.pd
end AuxNs1671.S
