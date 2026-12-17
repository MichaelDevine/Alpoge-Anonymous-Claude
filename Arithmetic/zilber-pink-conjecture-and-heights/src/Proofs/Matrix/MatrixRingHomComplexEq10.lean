import Proofs.Matrix.MatrixSubmoduleLinearMapExists2

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace AuxNs1671.aux_sym_7646
open Matrix Complex aux_sym_6671 aux_sym_6671.L AuxNs1671.S
open aux_sym_9078 (aux_sym_6975 aux_sym_2941 AuxNs196 aux_sym_822 aux_sym_345 aux_sym_5458 AuxNs1460)
open aux_sym_2832 (aux_sym_241 aux_sym_6869 aux_sym_7739 aux_sym_175 aux_sym_7858 aux_sym_8656 AuxNs4330 aux_sym_358 aux_sym_267 AuxNs3229 aux_decl_405)
variable {n g r : ℕ} {D : aux_sym_2482 n} {μ₀ μ μ' : aux_sym_3583 n ℂ} {B : AuxNs6218 g} {𝔲 : aux_sym_2832.Sub r} (e : AuxNs79 D μ₀ r B 𝔲)

theorem aux_lem_1323 {a b : Type} {A A' : Matrix a b ℤ} (h : A.map (Int.castRingHom ℚ) = A'.map (Int.castRingHom ℚ)) : A = A' :=
  Matrix.map_injective Int.cast_injective h
theorem aux_eq_lem_15875 {u u' : aux_sym_5046 n ℚ} (h : AuxStruct101 1 u) (h' : AuxStruct101 1 u') (i : u * u' = 1) : ∃ γ : aux_sym_5527 n, aux_sym_5088 γ = u := by
  obtain ⟨Z, rfl⟩ := h.lift
  obtain ⟨Z', rfl⟩ := h'.lift
  have : Z * Z' = 1 := aux_lem_1323 (by rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]; exact i)
  exact ⟨⟨Z, Z', this, mul_eq_one_comm.1 this⟩, rfl⟩
theorem aux_eq_lem_7816 {β : AuxNs196 (g + r) ℚ} (h : AuxStruct101 1 β) (p : aux_decl_405 β) : ∃ γ : aux_sym_5458 (g + r), AuxNs3229 γ ∧ aux_sym_345 γ.1 = β := by
  obtain ⟨Z, rfl⟩ := h.lift
  have j : (J (Fin (g + r)) ℤ).map (Int.castRingHom ℚ) = J _ ℚ := by ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite]
  refine ⟨⟨Z, SymplecticGroup.mem_iff.2 (aux_lem_1323 ?_)⟩, fun k => funext fun i => Int.cast_injective (α := ℚ) ?_, rfl⟩
  · rw [Matrix.map_mul, Matrix.map_mul, j]; exact SymplecticGroup.mem_iff.1 p.1
  · simpa [aux_sym_2832.low, Pi.single_apply] using congrFun (p.2 k) i
theorem aux_lem_11536 {E : AuxStruct54} {δ : aux_sym_5527 E.n} (h : aux_sym_10576 E.L (aux_sym_5088 δ)) {y} (m : y ∈ E.X) (m' : aux_sym_47 δ y ∈ E.X) : aux_sym_6671.auxDef_4889 E.L E.y₀ δ := by
  have sub : ∀ {δ : aux_sym_5527 E.n}, aux_sym_10576 E.L (aux_sym_5088 δ) → ∀ y ∈ E.X, aux_sym_47 δ y ∈ E.X → aux_sym_47 δ '' E.X ⊆ E.X := fun {δ} h y m m' => by
    refine .trans ((isPreconnected_connectedComponentIn.image _ (continuous_const.matrix_mulVec continuous_id).continuousOn).subset_connectedComponentIn
      ⟨y, m, rfl⟩ ?_) (connectedComponentIn_eq m').ge
    rintro _ ⟨x, o, rfl⟩
    exact aux_sym_10576.aux_sym_8060 (by rw [aux_sym_7426, ← aux_eq_lem_12438]; exact aux_sym_1714.1 h) (aux_eq_lem_10532 δ).1 (connectedComponentIn_subset _ _ o)
  refine ⟨fun x => aux_lem_1323 ?_, (sub h y m m').antisymm fun z o => ⟨aux_sym_47 δ⁻¹ z, sub (h.aux_decl_130 (aux_lem_692 δ).1) _ m' ?_ ⟨z, o, rfl⟩, ?_⟩⟩
  · have c : ∀ x, (ad E.L ℤ x).map (Int.castRingHom ℚ) = ad E.L ℚ (Int.castRingHom ℚ ∘ x) := fun x => by
      ext; simp only [ad, map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]; simp
    rw [Matrix.map_mul, Matrix.map_mul, c, c, show Int.castRingHom ℚ ∘ (δ.1 *ᵥ x) = _ from funext (RingHom.map_mulVec _ _ _)]
    exact h _
  · rwa [aux_sym_47, aux_sym_47, mulVec_mulVec, (aux_eq_lem_10532 δ).2, one_mulVec]
  · rw [aux_sym_47, aux_sym_47, mulVec_mulVec, (aux_eq_lem_10532 δ).1, one_mulVec]
theorem sum_lem_263 {a ι : Type} [Fintype a] [DecidableEq a] [Fintype ι] {Q : Matrix a a ℝ} {E : ι → Matrix a a ℝ} (p : Q.PosDef)
    (h : ∑ j, E j = 1) : (∑ j, (E j)ᵀ * Q * E j).PosDef :=
  .of_dotProduct_mulVec_pos (show _ᵀ = _ by simp [transpose_sum, transpose_mul, eq_of_matrix_lem_578 p, mul_assoc]) fun x z => by
    simp only [sum_mulVec, dotProduct_sum, ← mulVec_mulVec, star_trivial, dotProduct_mulVec x, vecMul_transpose]
    obtain ⟨j, o⟩ := not_forall.1 fun c : ∀ j, E j *ᵥ x = 0 => z (by rw [← one_mulVec x, ← h, sum_mulVec]; simp [c])
    exact Finset.sum_pos' (fun j _ => p.posSemidef.dotProduct_mulVec_nonneg _) ⟨j, Finset.mem_univ _, p.dotProduct_mulVec_pos o⟩
theorem aux_sym_10745 {a : Type} [Fintype a] [DecidableEq a] {K K' : Matrix a a ℚ} {θ} (s : Kᵀ = -K) (s' : K'ᵀ = -K') (p : (aux_sym_3042 ℝ K * θ).PosDef)
    (p' : (aux_sym_3042 ℝ K' * θ).PosDef) : aux_sym_3042 ℝ (K⁻¹ * K') * θ = θ * aux_sym_3042 ℝ (K⁻¹ * K') := by
  have k : aux_sym_3042 ℝ K⁻¹ * aux_sym_3042 ℝ K = 1 := by rw [← eq_of_matrix_lem_643, aux_sym_8819 p, aux_eq_lem_9661]
  have t : ∀ {K : Matrix a a ℚ}, Kᵀ = -K → (aux_sym_3042 ℝ K * θ).PosDef → aux_sym_3042 ℝ K * θ = -(θᵀ * aux_sym_3042 ℝ K) := fun s p => by
    rw [← eq_of_matrix_lem_578 p, transpose_mul, ← eq_of_matrix_lem_739, s, ← mul_neg]; exact congrArg _ (Matrix.ext fun _ _ => Rat.cast_neg _)
  rw [eq_of_matrix_lem_643]
  linear_combination (norm := noncomm_ring) aux_sym_3042 ℝ K⁻¹ * t s' p' - aux_sym_3042 ℝ K⁻¹ * t s p * aux_sym_3042 ℝ K⁻¹ * aux_sym_3042 ℝ K' + k * θ * aux_sym_3042 ℝ K⁻¹ * aux_sym_3042 ℝ K' +
    aux_sym_3042 ℝ K⁻¹ * θᵀ * mul_eq_one_comm.1 k * aux_sym_3042 ℝ K'
theorem aux_sym_92 (j : Fin r) (x y : aux_sym_3583 n ℚ) : (aux_decl_224 e j *ᵥ x) ⬝ᵥ (-J (Fin g) ℚ) *ᵥ aux_decl_224 e j *ᵥ y = 2⁻¹ * aux_sym_6869 (aux_sym_2167 e x) (aux_sym_2167 e y) j j := by
  rw [aux_sym_6869, Matrix.sub_apply, ← transpose_apply ((aux_sym_2167 e y)ᵀ * _ * _), transpose_mul, transpose_mul, J_transpose, transpose_transpose,
    Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg, neg_mulVec, dotProduct_neg, aux_lem_8259, aux_lem_8259, Matrix.neg_apply]
  exact (show ∀ t : ℚ, -t = 2⁻¹ * (-t - t) from fun _ => by ring) _

variable (D μ₀) in
structure aux_sym_3342 (u : aux_sym_5046 n ℚ) : Prop where
  hm : aux_sym_10576 D.L u
  fix : ∀ s ∈ G D ℚ 2, u *ᵥ s = s
  hi : ∀ y, AuxNs49 D ℚ *ᵥ y = 0 → AuxNs49 D ℚ *ᵥ u *ᵥ y = 0
  w : AuxNs49 D ℚ *ᵥ u *ᵥ D.w = D.w
  mem : aux_sym_3042 ℂ u *ᵥ μ₀ ∈ aux_sym_94 D μ₀
theorem aux_sym_9569 : AuxNs49 D ℚ *ᵥ D.w = D.w := (aux_eq_zero_lem_1977 aux_sym_6643).1
theorem aux_sym_5994 (x : aux_sym_3583 n ℚ) : ad D.L ℚ D.w *ᵥ x = aux_sym_918 D ℚ *ᵥ x + (2 : ℚ) • aux_sym_3199 D ℚ *ᵥ x := by
  conv_lhs => rw [← aux_decl_456 (D := D) x, mulVec_add, mulVec_add, show ad D.L ℚ D.w *ᵥ _ = _ from aux_lem_419 x, show ad D.L ℚ D.w *ᵥ _ = _ from aux_sym_341 x,
    show ad D.L ℚ D.w *ᵥ _ = _ from aux_sym_1112 x]
  simp
def aux_sym_9587 (F : Fin r → Matrix (Fin n) (aux_sym_6975 g) ℚ) (u : aux_sym_5046 n ℚ) : AuxNs196 g ℚ := ∑ j, aux_decl_224 e j * u * F j
variable {u u' : aux_sym_5046 n ℚ}
theorem aux_sym_3342.aux_sym_8248 (q : aux_sym_3342 D μ₀ u) (i : u * u' = 1) (x : aux_sym_3583 n ℚ) : aux_sym_8248 D ℚ (u *ᵥ x) = aux_sym_8248 D ℚ x := by
  have : aux_sym_9261 D.L ℚ *ᵥ D.w = aux_sym_9261 D.L ℚ *ᵥ u *ᵥ D.w := by
    have := congrArg (· *ᵥ (aux_sym_918 D ℚ *ᵥ u *ᵥ D.w + (2 : ℚ)⁻¹ • aux_sym_3199 D ℚ *ᵥ u *ᵥ D.w)) (aux_sym_6175 (D := D) (R := ℚ))
    simp only [← mulVec_mulVec, mulVec_add (W D ℚ), mulVec_smul (W D ℚ), aux_iff_lem_718.1 (aux_sym_341 _), aux_iff_lem_718.1 (aux_sym_1112 _), smul_smul, zero_mulVec] at this
    rw [← aux_decl_456 (D := D) (u *ᵥ D.w), q.w, add_assoc, mulVec_add, left_eq_add]
    simpa using this
  rw [aux_eq_lem_5002, aux_eq_lem_5002, aux_eq_lem_7805, show (u *ᵥ x) ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ D.w = _ by
    rw [this, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, q.hm.aux_sym_9261 i]]
theorem aux_sym_3342.aux_decl_274 (q : aux_sym_3342 D μ₀ u) (i : u * u' = 1) {s : Matrix (Fin n) (Fin B.D.n) ℚ} (hs : e.α * s = 1) : e.α * u = e.α * u * s * e.α :=
  aux_eq_lem_4159 fun v => by
    have := (aux_iff_lem_1817 e).1 (show e.α *ᵥ (v - s *ᵥ e.α *ᵥ v) = 0 by rw [mulVec_sub, mulVec_mulVec, hs, one_mulVec, sub_self])
    simp only [← mulVec_mulVec]
    rw [← sub_eq_zero, ← mulVec_sub, ← mulVec_sub, aux_iff_lem_1817, q.hm.aux_eq_lem_13733 i]
    exact aux_eq_lem_4159 fun t => by
      simp only [← mulVec_mulVec, zero_mulVec]
      exact q.hi _ (by rw [mulVec_mulVec, this, zero_mulVec])
variable (a : AuxStruct182) (h₀ : μ₀ ∈ aux_sym_8060 D)
include a h₀
include e in
theorem aux_sym_4055 {γ : aux_sym_5527 n} (h : auxDef_4889 D μ₀ (γ.1.map Int.cast)) : aux_sym_3342 D μ₀ (aux_sym_5088 γ) := by
  rw [← aux_eq_lem_12438] at h
  generalize aux_sym_5088 γ = u at h
  have m := mem_connectedComponentIn h₀
  have m' : aux_sym_3042 ℂ u *ᵥ μ₀ ∈ aux_sym_94 D μ₀ := h.2.2.2.subset ⟨_, m, congrArg (· *ᵥ μ₀) (eq_of_ring_hom_lem_161 ofRealHom u)⟩
  have hm : aux_sym_10576 D.L u := aux_sym_1714.2 h.2.1
  have fix : ∀ s ∈ G D ℚ 2, u *ᵥ s = s := fun s o => funext fun i => Rat.cast_injective (α := ℝ)
    (congrFun ((aux_sym_4256 u s).symm.trans (h.2.2.1 _ (aux_sym_5801 (Rat.castHom ℝ) o))) i)
  obtain ⟨φ, q⟩ := aux_lem_9409 e a
  have p := (q _ m _ rfl).2
  have p' := (q _ m' _ (by rw [← mulVec_smul, aux_eq_lem_13155])).2
  generalize φ ∘ ((2 * I) • μ₀) = x at p p'
  have k : ∀ x z, AuxNs49 D ℚ *ᵥ x = -D.w → AuxNs49 D ℚ *ᵥ ad D.L ℚ x *ᵥ z = 0 := fun x z p => by
    rw [(aux_sym_2134 x z).1, p, aux_eq_lem_14178, neg_mulVec, show ad D.L ℚ D.w *ᵥ _ = _ from aux_lem_419 z]; simp
  have hi : ∀ y, AuxNs49 D ℚ *ᵥ y = 0 → AuxNs49 D ℚ *ᵥ u *ᵥ y = 0 := fun y o => by
    have d := aux_decl_456 (D := D) (ad D.L ℚ x *ᵥ aux_sym_918 D ℚ *ᵥ y)
    rw [k _ _ p, (aux_sym_2134 x _).2.1, p, (aux_lem_15571 (aux_sym_341 y)).1, (aux_lem_15571 (aux_sym_341 y)).2.1, aux_eq_lem_14178, neg_mulVec, show ad D.L ℚ D.w *ᵥ _ = _ from aux_sym_341 y, mulVec_zero] at d
    have s := add_mem (aux_sym_1112 (D := D) (ad D.L ℚ x *ᵥ aux_sym_918 D ℚ *ᵥ y)) (aux_sym_1112 y)
    rw [show y = aux_sym_3199 D ℚ *ᵥ ad D.L ℚ x *ᵥ aux_sym_918 D ℚ *ᵥ y + aux_sym_3199 D ℚ *ᵥ y - ad D.L ℚ x *ᵥ aux_sym_918 D ℚ *ᵥ y by
      linear_combination (norm := module) o - d - aux_decl_456 (D := D) y, mulVec_sub, fix _ s, hm.aux_sym_1028, mulVec_sub, k _ _ p', (aux_sym_8228 s).1, sub_zero]
  refine ⟨hm, fix, hi, ?_, m'⟩
  have := hi (x + D.w) (by rw [mulVec_add, p, aux_sym_9569, neg_add_cancel])
  rwa [mulVec_add, mulVec_add, p', neg_add_eq_zero, eq_comm] at this
section
variable {e} {F : Fin r → Matrix (Fin n) (aux_sym_6975 g) ℚ} (hF : AuxNs5709 e F)
include hF
omit a h₀ in
theorem AuxNs5709.ext {A A' : AuxNs196 g ℚ} (h : ∀ y, AuxNs49 D ℚ *ᵥ y = 0 → A * aux_sym_2167 e y = A' * aux_sym_2167 e y) : A = A' := aux_eq_lem_4159 fun v => by
  rw [← one_mulVec v, ← hF.1, sum_mulVec, mulVec_sum, mulVec_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mulVec_mulVec, aux_lem_8259]
  exact funext fun i => congrFun (congrFun (h _ (aux_lem_15571 (hF.2.1 j v)).1) i) j
omit a h₀ in
theorem AuxNs5709.aux_lem_162 (j) : aux_sym_9587 e F u * aux_decl_224 e j = aux_decl_224 e j * (u * aux_sym_918 D ℚ) := by
  rw [aux_sym_9587, Matrix.sum_mul, Finset.sum_eq_single j (fun k _ o => ?_) (by simp)] <;> rw [Matrix.mul_assoc, hF.2.2]
  exacts [by rw [if_pos rfl, Matrix.mul_assoc], by simp [o]]
variable (q : aux_sym_3342 D μ₀ u) (i : u * u' = 1)
include q
omit h₀ in
theorem AuxNs5709.aux_sym_10943 (y) : aux_sym_9587 e F u * aux_sym_2167 e y = aux_sym_2167 e (u *ᵥ aux_sym_918 D ℚ *ᵥ y) ∧ (AuxNs49 D ℚ *ᵥ y = 0 → aux_sym_9587 e F u * aux_sym_2167 e y = aux_sym_2167 e (u *ᵥ y)) := by
  have := (aux_sym_9434 e (A := aux_sym_9587 e F u) (x := y) (y := u *ᵥ aux_sym_918 D ℚ *ᵥ y)).2 fun j => by simp only [mulVec_mulVec, hF.aux_lem_162]
  refine ⟨this, fun o => ?_⟩
  conv_rhs => rw [← aux_decl_456 (D := D) y, o, zero_add, mulVec_add, q.fix _ (aux_sym_1112 y), map_add, (aux_decl_453 e a (aux_decl_48 e a (aux_sym_1112 y))).2.1, add_zero, ← this]
theorem AuxNs5709.aux_sym_8570 : (aux_sym_9587 e F u)ᵀ * (∑ j, (aux_decl_224 e j * F j)ᵀ * -J (Fin g) ℚ * (aux_decl_224 e j * F j)) * aux_sym_9587 e F u =
    ∑ j, (aux_decl_224 e j * F j)ᵀ * -J (Fin g) ℚ * (aux_decl_224 e j * F j) := by
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => aux_lem_10768 fun x y => ?_
  have o := fun x => (aux_lem_15571 (hF.2.1 j x)).1
  rw [← mul_assoc, ← mul_assoc, ← transpose_mul, mul_assoc _ _ (aux_sym_9587 e F u), ← (hF.aux_sym_5505 a).1 ⟨_, hF.aux_lem_162⟩]
  simp only [← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose, (aux_sym_9434 e).1 ((hF.aux_sym_10943 a q _).2 (o _)), aux_sym_92]
  rw [aux_sym_4233 e a h₀ (o _) (o _), aux_sym_4233 e a h₀ (q.hi _ (o _)) (q.hi _ (o _)), ← q.hm.aux_sym_1028, q.fix _ (aux_lem_12509 (hF.2.1 j x) (hF.2.1 j y))]
include i
theorem AuxNs5709.aux_decl_181 (x) : aux_sym_9587 e F u * aux_decl_77 e x = aux_decl_77 e (u *ᵥ x) * aux_sym_9587 e F u := hF.ext fun y o => by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, aux_sym_7835 e a h₀ x o, (hF.aux_sym_10943 a q y).2 o, aux_sym_7835 e a h₀ _ (q.hi _ o), q.aux_sym_8248 i, ← q.hm.aux_sym_1028, ← mulVec_smul, ← mulVec_sub,
    (hF.aux_sym_10943 a q _).2 (by rw [mulVec_sub, mulVec_smul, (aux_sym_2134 x y).1, o]; simp)]
theorem AuxNs5709.rel (s : aux_sym_9587 e F u ∈ symplecticGroup (Fin g) ℚ) (x) : e.ρ (u *ᵥ x) * aux_sym_175 (aux_sym_9587 e F u) (-aux_sym_2167 e (u *ᵥ D.w)) (-(2 : ℚ)⁻¹ • aux_sym_6886 e (u *ᵥ D.w)) =
    aux_sym_175 (aux_sym_9587 e F u) (-aux_sym_2167 e (u *ᵥ D.w)) (-(2 : ℚ)⁻¹ • aux_sym_6886 e (u *ᵥ D.w)) * e.ρ x := by
  have w := (aux_sym_198 e a h₀ (u *ᵥ D.w)).trans (((a.l.aux_sym_1008 g r).1 ℚ _ (-1) 0 _ _ _ _ _ _).2.1.2 ⟨by
    rw [q.aux_sym_8248 i]; exact (((a.l.aux_sym_1008 g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.1.1 ((aux_sym_198 e a h₀ _).symm.trans (aux_sym_1666 e a))).1, rfl, rfl, rfl⟩)
  have k := fun x => (aux_decl_453 e a (aux_lem_26601 e a w (aux_sym_198 e a h₀ (u *ᵥ x)))).2
  simp only [← q.hm.aux_sym_1028, q.aux_sym_8248 i, show aux_decl_77 e (u *ᵥ D.w) = 0 by rw [← (aux_sym_5409 e a _).1, q.w, (aux_decl_453 e a (aux_sym_1666 e a)).1], aux_sym_5994, mulVec_add, mulVec_smul,
    q.fix _ (aux_sym_1112 _), map_add, map_smul, (aux_sym_5409 e a _).2.2, (aux_decl_453 e a (aux_decl_48 e a (aux_sym_1112 _))).2.1, ← (hF.aux_sym_10943 a q _).1] at k
  obtain ⟨aux_sym_5336, aux_sym_5555⟩ := k x
  have aux_sym_3657 := (k (aux_sym_918 D ℚ *ᵥ x)).2
  rw [(aux_lem_15571 (aux_sym_341 x)).2.1, (aux_decl_453 e a (aux_decl_137 e a (aux_sym_341 x))).2.2, aux_eq_zero_lem_767 (k := 0) (aux_sym_341 x), ← (hF.aux_sym_10943 a q _).1] at aux_sym_3657
  rw [aux_sym_198 e a h₀ x, aux_sym_4629 a s _ _ _ _ _ (aux_sym_5602 e a x).2.1, aux_sym_198 e a h₀ (u *ᵥ x), q.aux_sym_8248 i, hF.aux_decl_181 a h₀ q i,
    mul_nonsing_inv_cancel_right _ _ (SymplecticGroup.symplectic_det s)]
  replace aux_sym_5336 : aux_sym_2167 e (u *ᵥ x) = aux_sym_9587 e F u * aux_sym_2167 e x - aux_decl_77 e (u *ᵥ x) * -aux_sym_2167 e (u *ᵥ D.w) + -aux_sym_8248 D ℚ x • -aux_sym_2167 e (u *ᵥ D.w) := by
    rw [Matrix.mul_neg]; rw [Matrix.zero_mul] at aux_sym_5336; linear_combination (norm := module) -aux_sym_5336
  rw [aux_sym_5336] at aux_sym_5555 ⊢
  congr 2
  simp only [aux_sym_6869, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_neg, Matrix.mul_smul, Matrix.add_mul, Matrix.sub_mul, Matrix.neg_mul, Matrix.smul_mul,
    transpose_add, transpose_sub, transpose_neg, transpose_smul] at aux_sym_5555 aux_sym_3657 ⊢
  linear_combination (norm := module) -(2 : ℚ)⁻¹ • aux_sym_5555 - (2 : ℚ)⁻¹ • aux_sym_3657
end
theorem lift : ∃ N, 0 < N ∧ ∀ γ : aux_sym_5527 n, auxDef_4889 D μ₀ (γ.1.map Int.cast) → auxDef_4889 D μ₀ (γ⁻¹.1.map Int.cast) → aux_sym_2711 N γ.1 1 →
    ∃ (β : aux_sym_5458 (g + r)) (δ : aux_sym_5527 B.D.n), AuxNs3229 β ∧ aux_sym_6671.auxDef_4889 B.D.L B.D.y₀ δ ∧ AuxNs297 e (aux_sym_345 β.1) (aux_sym_5088 δ) (aux_sym_5088 γ) := by
  obtain ⟨F, hF⟩ := aux_decl_695 e a
  obtain ⟨s, hs⟩ := aux_decl_349 e
  generalize hK : ∑ j, (aux_decl_224 e j * F j)ᵀ * -J (Fin g) ℚ * (aux_decl_224 e j * F j) = K
  have pd : ∀ μ ∈ aux_sym_94 D μ₀, (aux_sym_3042 ℝ K * aux_sym_822 (aux_sym_358 (e.σ μ).1)).PosDef := fun μ m => by
    convert sum_lem_263 (aux_lem_11738 e a m) (E := fun j => aux_sym_3042 ℝ (aux_decl_224 e j * F j))
      ((map_sum (Rat.castHom ℝ).mapMatrix _ _).symm.trans (by rw [hF.1, map_one])) using 1
    rw [← hK, show aux_sym_3042 ℝ _ = _ from map_sum (Rat.castHom ℝ).mapMatrix _ _, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    change aux_sym_3042 ℝ _ * _ = _
    rw [eq_of_matrix_lem_643 _ (aux_decl_224 e j * F j), eq_of_matrix_lem_643 _ (-J _ ℚ), eq_of_matrix_lem_739, mul_assoc, hF.aux_eq_lem_9485 a h₀ m]
    simp only [mul_assoc]
  have cm := fun μ (m : μ ∈ aux_sym_94 D μ₀) => aux_sym_10745 (by simp [← hK, transpose_sum, mul_assoc, -transpose_mul, transpose_mul (_ : AuxNs196 g ℚ)])
    (by simp) (pd μ m) (aux_lem_11738 e a m)
  obtain ⟨M, hM, h⟩ := aux_lt_lem_1085 (aux_sym_5093 K (K⁻¹ * -J (Fin g) ℚ))
  have aux_sym_7392 : IsLinearMap ℚ (aux_sym_9587 e F) := ⟨by simp [aux_sym_9587, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib], by simp [aux_sym_9587, Finset.smul_sum]⟩
  obtain ⟨N, hN, ⟨h1, h2⟩, h3, h4⟩ := aux_lt_lem_1085 (aux_lem_9112 (aux_lem_9112 (of_matrix_lem_22 aux_sym_7392 hM) (of_matrix_lem_22 (f := fun X : aux_sym_5046 n ℚ => e.α * X * s)
    ⟨by simp [Matrix.mul_add, Matrix.add_mul], by simp⟩ one_pos)) (aux_lem_9112
    (of_matrix_lem_22 (f := fun X : aux_sym_5046 n ℚ => aux_sym_2167 e (X *ᵥ D.w)) ⟨by simp [add_mulVec], by simp [smul_mulVec]⟩ two_pos)
    (of_matrix_lem_22 (f := fun X : aux_sym_5046 n ℚ => aux_sym_6886 e (X *ᵥ D.w)) ⟨by simp [add_mulVec], by simp [smul_mulVec]⟩ two_pos)))
  refine ⟨N, hN, fun γ A A' c => ?_⟩
  have q := aux_sym_4055 e a h₀ A
  have q' := aux_sym_4055 e a h₀ A'
  obtain ⟨i, i'⟩ := aux_lem_692 γ
  have c : AuxStruct101 N (aux_sym_5088 γ - 1) := of_matrix_lem_380 c
  have c' : AuxStruct101 N (aux_sym_5088 γ⁻¹ - 1) := by simpa [sub_mul, i] using (c.aux_sym_1372 (B := aux_sym_5088 γ⁻¹) (aux_lem_29562 _)).aux_sym_191
  generalize aux_sym_5088 γ = u, aux_sym_5088 γ⁻¹ = u' at q q' i i' c c'
  have m := mem_connectedComponentIn h₀
  replace h1 : ∀ X, AuxStruct101 N (X - 1) → AuxStruct101 M (aux_sym_9587 e F X - 1) ∧ AuxStruct101 1 (aux_sym_9587 e F X) ∧ AuxStruct101 1 (e.α * X * s) := fun X c => by
    have := h1 _ c
    rw [aux_sym_7392.map_sub, show aux_sym_9587 e F 1 = 1 by simpa [aux_sym_9587] using hF.1] at this
    exact ⟨this, by simpa using this.aux_sym_62.add aux_lem_851, by simpa [Matrix.mul_sub, Matrix.sub_mul, hs] using (h2 _ c).aux_sym_62.add aux_lem_851⟩
  have aux_sym_4775 : aux_sym_10170 (aux_sym_3042 ℂ u *ᵥ μ₀) = aux_sym_3042 ℝ u *ᵥ aux_sym_10170 μ₀ := eq_of_linear_map_lem_10 fun φ => by
    rw [aux_eq_lem_13155]
    exact .trans (by rw [mulVec_smul]; rfl) (aux_eq_lem_13155 (φ ∘ₗ reLm.restrictScalars ℚ) u ((2 * I) • μ₀))
  have sp : aux_sym_9587 e F u ∈ symplecticGroup (Fin g) ℚ := SymplecticGroup.mem_iff'.2 (by
    have k := hK ▸ hF.aux_sym_8570 a h₀ q
    have k' := mul_eq_one_comm.1 (aux_sym_8819 (pd _ m))
    have := h _ _ _ _ (hF.ext fun y o => by
      rw [Matrix.mul_assoc, (hF.aux_sym_10943 a q' y).2 o, (hF.aux_sym_10943 a q _).2 (q'.hi _ o), mulVec_mulVec, i, one_mulVec, Matrix.one_mul])
      (h1 _ c).1 (h1 _ c').2.1 k (pd _ q.mem) (cm _ m) (cm _ q.mem)
      (of_linear_map_lem_17 fun φ => by rw [aux_eq_lem_4021, aux_sym_6485, eq_of_linear_map_lem_11 e a m, eq_of_linear_map_lem_11 e a q.mem, aux_sym_4775, aux_eq_lem_13155, hF.aux_decl_181 a h₀ q i])
    linear_combination (norm := noncomm_ring) (aux_sym_9587 e F u)ᵀ * K * this + k * K⁻¹ * J (Fin g) ℚ + k' * J (Fin g) ℚ -
      (aux_sym_9587 e F u)ᵀ * k' * J (Fin g) ℚ * aux_sym_9587 e F u)
  have b := (h3 _ c).aux_sym_191
  have d := (h4 _ c).aux_sym_10448 (-2⁻¹)
  rw [sub_mulVec, one_mulVec, map_sub] at b d
  rw [(aux_decl_453 e a (aux_sym_1666 e a)).2.1, sub_zero] at b
  rw [(aux_decl_453 e a (aux_sym_1666 e a)).2.2, sub_zero] at d
  obtain ⟨β, p, e1⟩ := aux_eq_lem_7816 (by simpa using AuxStruct101.add (aux_lem_22816 (h1 _ c).1.aux_sym_62 b.aux_sym_62 ((b.aux_sym_62.aux_sym_79.aux_sym_1372 aux_lem_13385).aux_sym_1372 (h1 _ c).2.1)
      ((d.mono (-1) (by simp)).aux_sym_60 ((((b.aux_sym_79.aux_sym_1372 aux_lem_13385).aux_sym_1372 b.aux_sym_62).aux_sym_10448 _).mono 1 (by simp)))) aux_lem_851)
    ((((a.l.fld_164 g r).1 ℚ).1 _).2 ⟨_, sp, -aux_sym_2167 e (u *ᵥ D.w), -(2 : ℚ)⁻¹ • aux_sym_6886 e (u *ᵥ D.w), (aux_sym_5602 e a _).2.2.smul _, rfl⟩)
  obtain ⟨δ, e2⟩ := aux_eq_lem_15875 (h1 _ c).2.2 (h1 _ c').2.2 (by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← q.aux_decl_274 e i hs, Matrix.mul_assoc e.α, i, Matrix.mul_one, hs])
  have R : AuxNs297 e (aux_sym_345 β.1) (aux_sym_5088 δ) u := ⟨e2 ▸ q.aux_decl_274 e i hs, e1 ▸ hF.rel a h₀ q i sp⟩
  refine ⟨β, δ, p, aux_lem_11536 (fun x => aux_eq_lem_4159 fun y => ?_) (aux_sym_653 e m).1.2 ?_, R⟩
  · rw [← one_mulVec x, ← one_mulVec y, ← hs]
    simp only [← mulVec_mulVec, ← aux_eq_lem_4675, ← R.aux_decl_274, q.hm.aux_sym_1028]
  · convert (aux_sym_653 e q.mem).1.2 using 1
    refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
    simp only [aux_sym_47, ← aux_eq_lem_12438, ← mulVec_smul, ← aux_sym_7256 e m, ← aux_sym_7256 e q.mem, aux_sym_4775, mulVec_mulVec, ← eq_of_matrix_lem_643, R.1]
end AuxNs1671.aux_sym_7646
