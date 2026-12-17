import Proofs.Matrix.MatrixDetSubmodule37
import Proofs.Polynomial.PolyMatrixSubmoduleEq11
import Proofs.Matrix.MatrixSubmoduleLinearMap13
import Proofs.Matrix.MatrixLinearMapRingHom12
import Proofs.Matrix.MatrixSubmoduleLinearMapMem4
import Proofs.Matrix.MatrixDetTrace45
import Proofs.Polynomial.PolyMatrixIdeal3

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs406
open Matrix Complex aux_sym_6671.L
open NormedSpace (exp)
open W (aux_sym_11009 aux_sym_1372)
open aux_sym_10278 (auxDef_144 aux_decl_452 aux_sym_8639)
open aux_sym_10665 (aux_sym_4497)
open scoped ComplexOrder

section
variable {n : ℕ} {L : MatrixSumStruct n} {y : aux_sym_3583 n ℝ} {g : aux_sym_5046 n ℝ}
theorem aux_sym_8819 {R : Type} [CommRing R] {g g' : aux_sym_5046 n R} (h : aux_sym_10576 L g) (e : g * g' = 1) (u v : aux_sym_3583 n R) :
    (g *ᵥ u) ⬝ᵥ aux_sym_9261 L R *ᵥ g *ᵥ v = u ⬝ᵥ aux_sym_9261 L R *ᵥ v := by
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h.aux_sym_9261 e]
abbrev aux_sym_822 : aux_sym_5046 n ℝ →+* aux_sym_5046 n ℂ := ofRealHom.mapMatrix
theorem aux_lem_26493 : Function.Injective (aux_sym_822 (n := n)) := Matrix.map_injective ofReal_injective
theorem aux_eq_lem_5799 (A : aux_sym_5046 n ℝ) : (aux_sym_822 A)ᴴ = aux_sym_822 Aᵀ := Matrix.ext fun _ _ => conj_ofReal _
theorem complex_eq_lem_638 (A : aux_sym_5046 n ℝ) : (aux_sym_822 A).map (starRingEnd ℂ) = aux_sym_822 A := Matrix.ext fun _ _ => conj_ofReal _
theorem complex_eq_lem_92 (A : aux_sym_5046 n ℂ) (v : aux_sym_3583 n ℂ) : star (A *ᵥ v) = A.map (starRingEnd ℂ) *ᵥ star v := by
  ext i; simp [mulVec, dotProduct]
theorem complex_eq_lem_192 (x : aux_sym_3583 n ℂ) : (ad L ℂ x).map (starRingEnd ℂ) = ad L ℂ (star x) := by
  ext p q; simp [ad, Matrix.sum_apply]
theorem aux_lem_29 {x : aux_sym_3583 n ℂ} (h : star x = x) : ∃ a, x = aux_sym_135 a := ⟨fun i => (x i).re, funext fun i => (conj_eq_iff_re.1 (congrFun h i)).symm⟩
theorem complex_exp_eq_lem_17 (a : aux_sym_3583 n ℝ) : aux_sym_822 (exp (ad L ℝ a)) = exp (ad L ℂ (aux_sym_135 a)) := by
  rw [complex_eq_lem_106]; exact exp_eq_of_matrix_ring_hom_lem ofRealHom continuous_ofReal _
theorem aux_lem_10617 (h : aux_sym_10576 L g) : aux_sym_10576 L (aux_sym_822 g) := fun x => by
  have e : ∀ a, aux_sym_822 g * ad L ℂ (aux_sym_135 a) = ad L ℂ (aux_sym_822 g *ᵥ aux_sym_135 a) * aux_sym_822 g := fun a => by
    rw [show aux_sym_822 g *ᵥ aux_sym_135 a = _ from (eq_of_matrix_lem_759 g a).symm, complex_eq_lem_106, complex_eq_lem_106]
    exact (map_mul aux_sym_822 _ _).symm.trans ((congrArg aux_sym_822 (h a)).trans (map_mul aux_sym_822 _ _))
  have : x = aux_sym_135 (fun i => (x i).re) + I • aux_sym_135 fun i => (x i).im := funext fun i => by simp [aux_sym_135, mul_comm I]
  rw [this, mulVec_add, mulVec_smul, aux_sym_5935, aux_sym_5935, aux_sym_8511, aux_sym_8511, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, e, e]
theorem complex_eq_lem_315 (h : aux_sym_10576 L g) (a b : aux_sym_3583 n ℂ) : aux_sym_822 g *ᵥ star (ad L ℂ a *ᵥ b) = ad L ℂ (aux_sym_822 g *ᵥ star a) *ᵥ aux_sym_822 g *ᵥ star b := by
  rw [complex_eq_lem_92, complex_eq_lem_192, (aux_lem_10617 h).aux_sym_1028]
theorem aux_eq_lem_14519 (e : g * g = 1) (v : aux_sym_3583 n ℂ) : aux_sym_822 g *ᵥ star (aux_sym_822 g *ᵥ star v) = v := by
  rw [complex_eq_lem_92, complex_eq_lem_638, star_star, mulVec_mulVec, ← map_mul, e, map_one, one_mulVec]
theorem complex_exp_eq_lem_10 (h : aux_sym_10576 L g) {w : aux_sym_3583 n ℂ} (e : aux_sym_822 g *ᵥ star w = w) :
    aux_sym_822 g * (exp (ad L ℂ w)).map (starRingEnd ℂ) = exp (ad L ℂ w) * aux_sym_822 g := by
  rw [exp_eq_of_matrix_ring_hom_lem _ continuous_conj, complex_eq_lem_192]
  exact exp_eq_of_matrix_lem_6 (by rw [aux_lem_10617 h, e])
variable (h : y ∈ aux_sym_8060 L)
include h
theorem aux_lem_7816 : (aux_sym_822 (aux_sym_9137 L y)).PosDef := by
  obtain ⟨P, P', -, e, q, -⟩ := aux_lem_15494 (aux_lem_13689 h) (T := 1) (by simp)
  rw [q, map_mul, ← aux_eq_lem_5799]
  exact PosDef.conjTranspose_mul_self _ (mulVec_injective_iff_isUnit.2 ((IsUnit.of_mul_eq_one_right P e).map aux_sym_822))
theorem aux_sym_1508 {c : aux_sym_5046 n ℂ} (a : aux_sym_10576 L c) (d : aux_sym_235 c) {ψ : ℂ → ℂ} (p : ∀ a ∈ aux_sym_9184 c, ∀ b ∈ aux_sym_9184 c, ψ (a * b) = ψ a + ψ b) (m : aux_sym_10576 L g)
    (e : g * g = 1) (t : ∀ a ∈ aux_sym_9184 c, ∃ b, ψ b = star (ψ a) ∧ ∀ v, c *ᵥ v = a • v → c *ᵥ aux_sym_822 g *ᵥ star v = b • aux_sym_822 g *ᵥ star v) :
    ∃ Z, aux_sym_822 g *ᵥ star Z = Z ∧ ∀ a v, c *ᵥ v = a • v → exp (ad L ℂ Z) *ᵥ v = Complex.exp (ψ a) • v := by
  obtain ⟨δ, q⟩ := aux_sym_3081 c ψ
  obtain ⟨Z, rfl⟩ := eq_of_matrix_lem_467 h (δ := δ) (d _ _ (fun u v => by rw [mulVec_add, aux_sym_5935])
    (fun u v => by rw [aux_sym_5935]; noncomm_ring) fun s hs x ex => d.ext fun b hb v ev => by
      rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, q _ _ ex, q _ _ ev, q (s * b) _ (by
        rw [a.aux_sym_1028, ex, ev, aux_sym_8511, smul_mulVec, mulVec_smul, mul_smul]), p s hs b hb, aux_sym_8511, smul_mulVec, mulVec_smul]
      module)
  refine ⟨Z, aux_injective_lem_139 h (mulVec_injective (funext fun v => ?_)), fun s v ev => exp_eq_lem_94 (q s v ev)⟩
  rw [← aux_eq_lem_14519 e v, ← complex_eq_lem_315 m]
  refine d (fun v => aux_sym_822 g *ᵥ star (ad L ℂ Z *ᵥ v)) (fun v => ad L ℂ Z *ᵥ aux_sym_822 g *ᵥ star v) (fun u v => by
    rw [mulVec_add, star_add, mulVec_add]) (fun u v => by rw [star_add, mulVec_add, mulVec_add]) (fun s hs v ev => ?_) _
  obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := t s hs
  rw [q _ _ ev, q _ _ (aux_sym_6691 v ev), aux_sym_8407, star_smul, mulVec_smul]
theorem complex_exp_eq_lem_6 {Z₀ : aux_sym_3583 n ℂ} (t : aux_sym_822 (aux_sym_2332 L y) *ᵥ star Z₀ = Z₀) (f : exp (ad L ℂ Z₀) *ᵥ aux_sym_135 y = aux_sym_135 y) :
    ∃ x, exp (ad L ℂ Z₀) = aux_sym_822 (exp (ad L ℝ x)) := by
  have m := aux_lem_19859 h.1
  have H : ∀ Z, aux_sym_822 (aux_sym_2332 L y) *ᵥ star Z = Z → star Z ⬝ᵥ aux_sym_822 (aux_sym_9137 L y) *ᵥ Z = -(Z ⬝ᵥ aux_sym_9261 L ℂ *ᵥ Z) := fun Z e => by
    rw [aux_sym_9137, ← aux_eq_lem_3989 h, map_neg, map_mul, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, dotProduct_mulVec,
      show aux_sym_822 (aux_sym_2332 L y)ᵀ = (aux_sym_822 (aux_sym_2332 L y))ᵀ from rfl, vecMul_transpose, e, complex_eq_lem_278]
    rfl
  obtain ⟨Z, ⟨aux_sym_7014, aux_sym_619, aux_sym_2634⟩, aux_sym_6281⟩ := (compact_of_complex_lem (aux_lem_7816 h) (-(Z₀ ⬝ᵥ aux_sym_9261 L ℂ *ᵥ Z₀)).re (S := {Z | aux_sym_822 (aux_sym_2332 L y) *ᵥ star Z = Z ∧
      exp (ad L ℂ Z) = exp (ad L ℂ Z₀) ∧ Z ⬝ᵥ aux_sym_9261 L ℂ *ᵥ Z = Z₀ ⬝ᵥ aux_sym_9261 L ℂ *ᵥ Z₀})
    ((isClosed_eq (continuous_const.matrix_mulVec continuous_star) continuous_id).inter ((isClosed_eq
      (aux_lem_23175.comp (aux_sym_5248 L ℂ).continuous_of_finiteDimensional) continuous_const).inter (isClosed_eq
      (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)) continuous_const)))
    fun Z z => by rw [H Z z.1, z.2.2]).exists_isMinOn ⟨Z₀, t, rfl, rfl⟩ (f := fun Z => (aux_sym_135 y ⬝ᵥ aux_sym_9261 L ℂ *ᵥ Z).re)
    (continuous_re.comp (continuous_const.dotProduct (continuous_const.matrix_mulVec continuous_id))).continuousOn
  obtain ⟨w, hw⟩ : ∃ w, w = ad L ℂ Z *ᵥ aux_sym_135 y := ⟨_, rfl⟩
  have aux_sym_3055 : aux_sym_822 (aux_sym_2332 L y) *ᵥ star w = w := by
    rw [hw, complex_eq_lem_315 m, aux_sym_7014, show star (aux_sym_135 y) = aux_sym_135 y from funext fun _ => conj_ofReal _,
      show aux_sym_822 _ *ᵥ aux_sym_135 y = _ from (eq_of_matrix_lem_759 _ y).symm, aux_eq_lem_13542]
  have aux_sym_2416 : exp (ad L ℂ Z) *ᵥ w = w := by
    rw [hw, (exp_lem_16 Z).aux_sym_1028, exp_eq_lem_94 (a := 0) (by rw [aux_sym_6513, zero_smul]), aux_sym_619, f, Complex.exp_zero, one_smul]
  have := aux_sym_1002 (ad L ℂ w) 0 1 ⟨⟨fun M => (aux_sym_135 y ⬝ᵥ aux_sym_9261 L ℂ *ᵥ M *ᵥ Z).re, fun A B => by
    rw [add_mulVec, mulVec_add, dotProduct_add, add_re]⟩, fun r A => by
      simp only [smul_mulVec, mulVec_smul, dotProduct_smul, smul_re, RingHom.id_apply]⟩ fun s => by
    rw [smul_zero, NormedSpace.exp_zero, mul_one, mul_one, ← coe_smul, ← aux_sym_8511]
    have i := exp_eq_lem_88 (ad L ℂ ((s : ℂ) • w))
    have a := exp_lem_16 (L := L) ((s : ℂ) • w)
    refine (congrArg (fun v => (aux_sym_135 y ⬝ᵥ aux_sym_9261 L ℂ *ᵥ v).re) (one_mulVec Z)).trans_le (aux_sym_6281 ⟨?_, ?_, (aux_sym_8819 a i _ _).trans aux_sym_2634⟩)
    · rw [complex_eq_lem_92, mulVec_mulVec, complex_exp_eq_lem_10 m (by rw [star_smul, mulVec_smul, aux_sym_3055]; simp), ← mulVec_mulVec, aux_sym_7014]
    · rw [← mul_one (exp (ad L ℂ (_ *ᵥ Z))), ← i, ← mul_assoc, ← exp_eq_of_matrix_lem_6 (a Z), ← exp_eq_of_matrix_lem_6 (g := exp (ad L ℂ Z))
        (A := ad L ℂ ((s : ℂ) • w)) (by rw [exp_lem_16 Z, mulVec_smul, aux_sym_2416]), mul_assoc, i, mul_one, aux_sym_619]
  have aux_sym_6643 : w = 0 := by_contra fun o => by
    have p := (pos_iff.1 ((aux_lem_7816 h).dotProduct_mulVec_pos o)).1
    change (aux_sym_135 y ⬝ᵥ aux_sym_9261 L ℂ *ᵥ _ *ᵥ Z).re = 0 at this
    rw [mul_one, mul_zero, add_zero, aux_eq_lem_10312, mulVec_neg, dotProduct_neg, ← aux_eq_lem_8861, ← hw] at this
    rw [H w aux_sym_3055, neg_re, this] at p
    simp at p
  have aux_sym_6603 : aux_sym_822 (aux_sym_2332 L y) *ᵥ Z = Z := by
    have : aux_sym_822 (ad L ℝ y) *ᵥ Z = 0 := by rw [show aux_sym_822 _ = _ from (complex_eq_lem_106 y).symm, aux_eq_lem_10312, ← hw, aux_sym_6643, neg_zero]
    simp only [aux_sym_2332, two_smul, sq, map_add, map_mul, map_one, add_mulVec, one_mulVec, ← mulVec_mulVec, this, mulVec_zero, add_zero]
  obtain ⟨x, rfl⟩ := aux_lem_29 (x := Z) (by have := aux_eq_lem_14519 (aux_eq_lem_5418 h.1) (star Z); rwa [star_star, aux_sym_6603, aux_sym_7014, eq_comm] at this)
  exact ⟨x, aux_sym_619.symm.trans (complex_exp_eq_lem_17 x).symm⟩
end

variable {D : AuxStruct54} (gp : auxDef_144) {x x' : aux_sym_3583 D.n ℝ} {g : aux_sym_5046 D.n ℝ}
theorem aux_sym_283 (h : x ∈ D.X) : x ∈ aux_sym_8060 D.L := connectedComponentIn_subset _ _ h
theorem aux_eq_lem_9594 (x v : aux_sym_3583 D.n ℝ) : aux_sym_8639 D x v = -(v ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ aux_sym_2332 D.L x *ᵥ v) := by
  rw [mulVec_mulVec, ← dotProduct_neg, ← neg_mulVec]; rfl
theorem aux_eq_zero_lem_1808 (h : x ∈ D.X) {v : aux_sym_3583 D.n ℝ} (l : aux_sym_8639 D x v ≤ 0) : v = 0 :=
  by_contra fun o => ((aux_lem_13689 (aux_sym_283 h)).dotProduct_mulVec_pos o).not_ge l
theorem aux_sym_6450 {g' : aux_sym_5046 D.n ℝ} (a : aux_sym_4497 D g) (b : aux_sym_4497 D g') : aux_sym_4497 D (g * g') :=
  ⟨⟨det_mul g g' ▸ a.1.1.mul b.1.1, aux_sym_10576.mul a.1.2 b.1.2⟩, fun y m => mulVec_mulVec y g g' ▸ a.2 _ (b.2 _ m)⟩
theorem exp_eq_lem_83 (h : x ∈ D.X) {v : aux_sym_3583 D.n ℝ} (p : v ∈ D.pp x) : aux_sym_2332 D.L x *ᵥ exp (ad D.L ℝ v) *ᵥ x = exp (-ad D.L ℝ v) *ᵥ x := by
  obtain ⟨w, rfl⟩ := p
  rw [mulVecLin_apply, mulVec_mulVec, exp_eq_of_matrix_lem_6 (((aux_lem_13238 (aux_sym_283 h) w).aux_sym_19 (aux_sym_283 h)).trans (neg_mul _ _).symm), ← mulVec_mulVec, aux_eq_lem_13542]
include gp
theorem aux_lem_29185 (h : x ∈ D.X) : aux_sym_4497 D (aux_sym_2332 D.L x) := ⟨⟨isUnit_det_of_right_inverse (aux_eq_lem_5418 (aux_sym_283 h).1), aux_lem_19859 (aux_sym_283 h).1⟩, fun z m => by
  obtain ⟨v, p, rfl, -⟩ := ((gp D).2.2.2.2 x h).2.2.1 z m
  rw [exp_eq_lem_83 h p, ← aux_eq_lem_14178]; exact exp_mem_lem_9 _ h⟩
theorem aux_sym_35 (h : x ∈ D.X) (h' : x' ∈ D.X) (e : aux_sym_2332 D.L x *ᵥ x' = x') : x' = x := by
  obtain ⟨_, ⟨w, rfl⟩, q, u⟩ := ((gp D).2.2.2.2 x h).2.2.1 x' h'
  rw [q, aux_sym_8482 ((u _ (aux_lem_29185 gp h) e aux_eq_lem_13542).symm.trans (aux_lem_13238 (aux_sym_283 h) w)), aux_eq_zero_lem_1359, NormedSpace.exp_zero, one_mulVec]
theorem mid (h : x ∈ D.X) (h' : x' ∈ D.X) : ∃ v, x' = exp (ad D.L ℝ v) *ᵥ exp (ad D.L ℝ v) *ᵥ x ∧
    aux_sym_8639 D x (exp (ad D.L ℝ v) *ᵥ x) = -(x ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ x') := by
  obtain ⟨v, p, q, -⟩ := ((gp D).2.2.2.2 x h).2.2.1 x' h'
  have e : x' = exp (ad D.L ℝ ((2⁻¹ : ℝ) • v)) *ᵥ exp (ad D.L ℝ ((2⁻¹ : ℝ) • v)) *ᵥ x := by
    rw [mulVec_mulVec, ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← aux_sym_5935, ← add_smul, q]; norm_num
  refine ⟨_, e, ?_⟩
  rw [aux_eq_lem_9594, exp_eq_lem_83 h (Submodule.smul_mem _ _ p), ← aux_sym_8819 (exp_lem_16 ((2⁻¹ : ℝ) • v)) (exp_eq_lem_88 _), ← e, mulVec_mulVec x, exp_eq_lem_88,
    one_mulVec, aux_eq_lem_3627]
theorem aux_decl_321 (h : x ∈ D.X) (h' : x' ∈ D.X) (l : (x - x') ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ (x - x') ≤ 0) : x = x' := by
  obtain ⟨v, e, q⟩ := mid gp h h'
  have k := aux_sym_8819 (exp_lem_16 (L := D.L) v) (exp_eq_lem_88 _)
  have aux_sym_5336 := k x x
  have hm : exp (ad D.L ℝ v) *ᵥ x ∈ D.X := exp_mem_lem_9 v h
  generalize hm' : exp (ad D.L ℝ v) *ᵥ x = m at *
  have aux_sym_5555 := k m m
  have aux_sym_3657 := aux_sym_8819 (aux_lem_19859 (aux_sym_283 h).1) (aux_eq_lem_5418 (aux_sym_283 h).1) m m
  rw [← e] at aux_sym_5555
  rw [aux_eq_lem_9594] at q
  have := aux_sym_35 gp h hm (sub_eq_zero.1 (aux_eq_zero_lem_1808 h (by
    simp only [aux_eq_lem_9594, mulVec_sub, sub_dotProduct, dotProduct_sub, aux_decl_268 (aux_sym_283 h)] at l ⊢
    linarith [aux_eq_lem_3627 (L := D.L) x x', aux_eq_lem_3627 (L := D.L) m (aux_sym_2332 D.L x *ᵥ m)])))
  rw [e, this, hm', this]

theorem aux_sym_2804 {P : Set (aux_sym_5046 D.n ℝ)} (cl : IsClosed P) (aux_sym_4629 : ∀ c ∈ P, ∀ u u', u * u' = 1 → u * c * u' ∈ P) (a : aux_sym_4497 D g) (aux_sym_5436 : aux_sym_4497 D g⁻¹)
    (m : g ∈ P) : ∃ c ∈ P, ∃ c', aux_sym_4497 D c ∧ c * c' = 1 ∧ (c ∈ aux_sym_11009 D → g ∈ aux_sym_11009 D) ∧
      c * (aux_sym_2332 D.L D.y₀ * c' * aux_sym_2332 D.L D.y₀) = aux_sym_2332 D.L D.y₀ * c' * aux_sym_2332 D.L D.y₀ * c := by
  have h : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨g1, g2, aux_sym_8244, -, aux_sym_10718⟩ := gp D
  obtain ⟨aux_sym_10718, -, aux_sym_1654, -⟩ := aux_sym_10718 _ h
  obtain ⟨v, -, q, -⟩ := aux_sym_1654 _ (a.2 _ h)
  obtain ⟨k, hk⟩ : ∃ k, k = exp (-ad D.L ℝ v) * g := ⟨_, rfl⟩
  have aux_sym_5270 : exp (ad D.L ℝ v) * k = g := by rw [hk, ← mul_assoc, exp_eq_lem_88, one_mul]
  have aux_sym_5336 : aux_sym_4497 D k := hk ▸ aux_sym_6450 (aux_eq_lem_14178 (L := D.L) v ▸ exp_mem_lem_10 D _) a
  have aux_sym_5555 : k *ᵥ D.y₀ = D.y₀ := by rw [hk, ← mulVec_mulVec, q, mulVec_mulVec, mul_eq_one_comm.1 (exp_eq_lem_88 _), one_mulVec]
  let l : aux_sym_5046 D.n ℝ →ₗ[ℝ] ℝ := ⟨⟨fun M => -(D.y₀ ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ M *ᵥ D.y₀), fun A B => by
    rw [add_mulVec, mulVec_add, dotProduct_add, neg_add]⟩, fun r A => by
      simp only [smul_mulVec, mulVec_smul, dotProduct_smul, smul_neg, RingHom.id_apply]⟩
  have aux_sym_8218 : Continuous (aux_decl_452 D D.y₀) := (continuous_sub_right _).dotProduct (continuous_const.matrix_mulVec (continuous_sub_right _))
  obtain ⟨R, hR⟩ := (aux_sym_1588 (aux_lem_13689 D.mem) (l g) (S := {u | aux_sym_8639 D D.y₀ u ≤ l g}) (isClosed_le (continuous_id.dotProduct
    (continuous_const.matrix_mulVec continuous_id)) continuous_const) fun _ => id).bddAbove_image aux_sym_8218.continuousOn
  obtain ⟨R', hR'⟩ := (aux_sym_10718 R).bddAbove_image (f := fun u => aux_decl_452 D D.y₀ (u *ᵥ u *ᵥ D.y₀))
    (aux_sym_8218.comp (continuous_id.matrix_mulVec (continuous_id.matrix_mulVec continuous_const))).continuousOn
  have h_step_55972 : Continuous fun s => l (s * k) := l.continuous_of_finiteDimensional.comp (continuous_mul_const k)
  obtain ⟨s, ⟨s1, s2, aux_sym_7098⟩, aux_sym_6281⟩ := ((aux_sym_10718 R').of_isClosed_subset (t := {s | s ∈ aux_sym_11009 D ∧ s * k ∈ P ∧ l (s * k) ≤ l g})
    (g1.inter ((cl.preimage (continuous_mul_const k)).inter (isClosed_le h_step_55972 continuous_const))) fun s ⟨s1, _, aux_sym_7098⟩ => ⟨s1, by
      obtain ⟨u, e, q⟩ := mid gp h ((aux_sym_8244 s s1).1.2 _ h)
      change -(_ ⬝ᵥ _ *ᵥ _ *ᵥ _) ≤ _ at aux_sym_7098
      rw [← mulVec_mulVec D.y₀ s, aux_sym_5555, ← q] at aux_sym_7098
      rw [e]; exact hR' ⟨_, ⟨g2 u, hR ⟨_, aux_sym_7098, rfl⟩⟩, rfl⟩⟩).exists_isMinOn ⟨_, g2 v, aux_sym_5270.symm ▸ m, aux_sym_5270.symm ▸ le_rfl⟩ h_step_55972.continuousOn
  obtain ⟨r1, r2, -⟩ := aux_sym_8244 s s1
  have c1 := aux_sym_6450 r1 aux_sym_5336
  have c2 := aux_sym_6450 (aux_sym_6450 aux_sym_5436 (exp_mem_lem_10 D v)) (aux_sym_8244 _ r2).1
  have aux_sym_10146 : s * k * (g⁻¹ * exp (ad D.L ℝ v) * s⁻¹) = 1 := mul_eq_one_comm.1 (by
    rw [mul_assoc, nonsing_inv_mul_cancel_left _ _ r1.1.1, mul_assoc, aux_sym_5270, nonsing_inv_mul _ a.1.1])
  refine ⟨_, s2, _, c1, aux_sym_10146, fun o => ?_, ?_⟩
  · rw [← aux_sym_5270, ← nonsing_inv_mul_cancel_left s k r1.1.1]
    exact (aux_sym_8244 _ (g2 v)).2.2 _ ((aux_sym_8244 _ r2).2.2 _ o)
  have cr : ∀ w, l (ad D.L ℝ w * (s * k) + s * k * -ad D.L ℝ w) = 0 := fun w => aux_sym_1002 _ _ _ l fun t => by
    rw [smul_neg, ← aux_sym_8511]
    have p := aux_sym_4629 _ s2 _ _ (exp_eq_lem_88 (ad D.L ℝ (t • w)))
    rw [← aux_eq_lem_14178, mul_assoc, mul_assoc, exp_eq_of_matrix_lem_6 (aux_sym_5336.1.2 _), ← mul_assoc, ← mul_assoc] at p ⊢
    exact (le_total _ (l g)).elim (fun o => aux_sym_6281 ⟨(aux_sym_8244 _ ((aux_sym_8244 _ (g2 _)).2.2 _ s1)).2.2 _ (g2 _), p, o⟩) aux_sym_7098.trans
  clear * - cr c1 c2 aux_sym_10146 gp h
  generalize s * k = c, g⁻¹ * exp (ad D.L ℝ v) * s⁻¹ = c' at *
  have t1 := aux_lem_29185 gp h
  have t2 := aux_eq_lem_5418 D.mem.1
  have aux_sym_10046 := mul_eq_one_comm.1 aux_sym_10146
  have z : ad D.L ℝ D.y₀ *ᵥ (c *ᵥ D.y₀ + c' *ᵥ D.y₀) = 0 := eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_7 D.mem) (dotProduct_eq_zero _ fun w => by
    have e : -(D.y₀ ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ (ad D.L ℝ w * c + c * -ad D.L ℝ w) *ᵥ D.y₀) = 0 := cr w
    have e1 := aux_sym_8819 c1.1.2 aux_sym_10146 (c' *ᵥ D.y₀) (ad D.L ℝ w *ᵥ D.y₀)
    have e2 := aux_eq_lem_8861 (L := D.L) D.y₀ w (c *ᵥ D.y₀ + c' *ᵥ D.y₀)
    rw [mulVec_mulVec D.y₀ c c', aux_sym_10146, one_mulVec, aux_eq_lem_3627 (c' *ᵥ _)] at e1
    rw [aux_eq_lem_10312, neg_dotProduct, mulVec_add (aux_sym_9261 _ _), dotProduct_add, aux_eq_lem_8861 w D.y₀ (c *ᵥ _)] at e2
    rw [mul_neg, add_mulVec, neg_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_add, mulVec_neg, dotProduct_add,
      dotProduct_neg] at e
    rw [dotProduct_comm]; linarith)
  have aux_sym_7014 : aux_sym_2332 D.L D.y₀ *ᵥ (c *ᵥ D.y₀ + c' *ᵥ D.y₀) = c *ᵥ D.y₀ + c' *ᵥ D.y₀ := by
    rw [aux_sym_2332, add_mulVec, smul_mulVec, sq, ← mulVec_mulVec, z, mulVec_zero, smul_zero, add_zero, one_mulVec]
  have aux_sym_619 := aux_decl_321 gp (c1.2 _ h) (t1.2 _ (c2.2 _ h)) (by
    have e : 0 ≤ aux_sym_8639 D D.y₀ (c *ᵥ D.y₀ - aux_sym_2332 D.L D.y₀ *ᵥ c' *ᵥ D.y₀) := (aux_lem_13689 D.mem).posSemidef.dotProduct_mulVec_nonneg _
    rw [mulVec_add] at aux_sym_7014
    rwa [aux_eq_lem_9594, mulVec_sub (aux_sym_2332 _ _), aux_decl_268 D.mem, sub_eq_sub_iff_add_eq_add.2 aux_sym_7014, neg_nonneg] at e)
  have aux_sym_2634 := congrArg (aux_sym_2332 D.L) aux_sym_619
  rw [aux_sym_10576.aux_sym_2332 c1.1.2 aux_sym_10146, aux_sym_10576.aux_sym_2332 t1.1.2 t2, aux_sym_10576.aux_sym_2332 c2.1.2 aux_sym_10046] at aux_sym_2634
  linear_combination (norm := noncomm_ring) aux_sym_2634 * aux_sym_2332 D.L D.y₀ + aux_sym_2332 D.L D.y₀ * c' * aux_sym_2332 D.L D.y₀ * c * t2

theorem aux_sym_2757 (T : Subgroup ℂˣ) (hT : ∀ u ∈ T, ∀ d, 0 < d → u ^ d = 1 → u = 1) {P : Set (aux_sym_5046 D.n ℝ)} (cl : IsClosed P)
    (aux_sym_4629 : ∀ c ∈ P, ∀ u u', u * u' = 1 → u * c * u' ∈ P) (ev : ∀ c ∈ P, ∀ a ∈ aux_sym_9184 (aux_sym_822 c), ∃ u ∈ T, ↑u = a) (a : aux_sym_4497 D g)
    (aux_sym_5436 : aux_sym_4497 D g⁻¹) (m : g ∈ P) : g ∈ aux_sym_11009 D := by
  obtain ⟨c, m, c', r, i, o, k⟩ := aux_sym_2804 gp cl aux_sym_4629 a aux_sym_5436 m
  have t1 := aux_lem_19859 D.mem.1
  have t2 := aux_eq_lem_5418 D.mem.1
  obtain ⟨n1, d⟩ := aux_lem_415 (aux_lem_7816 D.mem) (c := aux_sym_822 c) (c' := aux_sym_822 (aux_sym_2332 D.L D.y₀ * c' * aux_sym_2332 D.L D.y₀)) (by
    rw [aux_eq_lem_5799, ← map_mul, ← map_mul, aux_sym_9137]
    congr 1
    linear_combination (norm := noncomm_ring) aux_sym_9261 D.L ℝ * t2 * c' * aux_sym_2332 D.L D.y₀ + cᵀ * aux_sym_9261 D.L ℝ * i * aux_sym_2332 D.L D.y₀ -
      aux_sym_10576.aux_sym_9261 r.1.2 i * c' * aux_sym_2332 D.L D.y₀) (by rw [← map_mul, k, map_mul _ _ c])
  obtain ⟨φ, hφ⟩ := aux_sym_3732 T hT (aux_lem_17061 (aux_sym_822 c)) (ev c m)
  have z : ∀ a ∈ aux_sym_9184 (aux_sym_822 c), a ≠ 0 := fun a ha => (hφ a ha).1 ▸ exp_ne_zero _
  have aux_sym_6360 : ∀ a ∈ aux_sym_9184 (aux_sym_822 c), ∀ b ∈ aux_sym_9184 (aux_sym_822 c), (Real.log ‖a * b‖ : ℂ) = Real.log ‖a‖ + Real.log ‖b‖ := fun a ha b hb => by
    rw [norm_mul, Real.log_mul (norm_ne_zero_iff.2 (z a ha)) (norm_ne_zero_iff.2 (z b hb)), ofReal_add]
  have st : ∀ (a : ℂ) v, aux_sym_822 c *ᵥ v = a • v → aux_sym_822 c *ᵥ star v = star a • star v := fun a v e => by
    rw [← star_smul, ← e, complex_eq_lem_92, complex_eq_lem_638]
  obtain ⟨A, a1, a2⟩ := aux_sym_1508 D.mem (aux_lem_10617 r.1.2) d (ψ := fun a => Real.log ‖a‖) aux_sym_6360 (g := 1) (fun x => by simp) (mul_one _) fun a _ =>
    ⟨star a, by rw [norm_star]; exact (conj_ofReal _).symm, fun v e => by rw [map_one, one_mulVec, st a v e]⟩
  obtain ⟨Z, aux_sym_7014, aux_sym_619⟩ := aux_sym_1508 D.mem (aux_lem_10617 r.1.2) d (ψ := fun a => φ a - Real.log ‖a‖) (fun a ha b hb => by
    rw [(hφ a ha).2.2 b hb, aux_sym_6360 a ha b hb]; ring) t1 t2 fun a ha => ⟨a⁻¹, by
      have : Real.log ‖a‖ = (φ a).re := by rw [← Real.log_exp (φ a).re, ← norm_exp, (hφ a ha).1]
      rw [(hφ a ha).2.1, norm_inv, Real.log_inv, this]
      apply Complex.ext <;> simp, fun v e => by
      have := congrArg (aux_sym_822 (c * aux_sym_2332 D.L D.y₀) *ᵥ ·) (n1 _ _ (st a v e))
      simp only [mulVec_mulVec, ← map_mul, star_star, mulVec_smul] at this ⊢
      rw [show c * aux_sym_2332 D.L D.y₀ * (aux_sym_2332 D.L D.y₀ * c' * aux_sym_2332 D.L D.y₀) = aux_sym_2332 D.L D.y₀ by
        linear_combination (norm := noncomm_ring) c * t2 * c' * aux_sym_2332 D.L D.y₀ + i * aux_sym_2332 D.L D.y₀] at this
      rw [this, inv_smul_smul₀ (z a ha)]⟩
  rw [map_one, one_mulVec] at a1
  obtain ⟨A, rfl⟩ := aux_lem_29 a1
  have e : aux_sym_822 c = aux_sym_822 (exp (ad D.L ℝ A)) * exp (ad D.L ℂ Z) := d.ext fun a ha v ev => by
    rw [← mulVec_mulVec, aux_sym_619 a v ev, mulVec_smul, complex_exp_eq_lem_17, a2 a v ev, smul_smul, ← Complex.exp_add, sub_add_cancel, (hφ a ha).1, ev]
  have e' : exp (ad D.L ℂ Z) = aux_sym_822 (exp (-ad D.L ℝ A) * c) := by
    rw [map_mul, e, ← mul_assoc, ← map_mul, mul_eq_one_comm.1 (exp_eq_lem_88 (ad D.L ℝ A)), map_one, one_mul]
  have h : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have cm := complex_exp_eq_lem_10 t1 aux_sym_7014
  rw [e', complex_eq_lem_638, ← map_mul, ← map_mul] at cm
  obtain ⟨x, hx⟩ := complex_exp_eq_lem_6 D.mem aux_sym_7014 (e' ▸ (eq_of_matrix_lem_759 _ _).symm.trans (congrArg aux_sym_135 (aux_sym_35 gp h
    ((aux_sym_6450 (aux_eq_lem_14178 (L := D.L) A ▸ exp_mem_lem_10 D _) r).2 _ h) (by rw [mulVec_mulVec, aux_lem_26493 cm, ← mulVec_mulVec, aux_eq_lem_13542]))))
  rw [hx, ← map_mul] at e
  exact o (aux_lem_26493 e ▸ ((gp D).2.2.1 _ ((gp D).2.1 A)).2.2 _ ((gp D).2.1 x))

theorem aux_mem_lem_706 {α : aux_sym_5046 D.n ℚ} {q : ℕ} (i : D.AuxNs199 D α) (c : q.Coprime 3) (h : IsIntegral ℤ (((q : ℚ) / 3) • (α - 1))) :
    aux_sym_1372 α ∈ aux_sym_11009 D := by
  obtain ⟨p, p1, p2⟩ := h
  have aux_sym_10939 : ∀ b : ℂ, IsIntegral ℤ b → 1 + 3 * b ≠ 0 := fun b hb => by
    simpa using (aux_sym_2962.AuxNs5166.aux_lem_4637 1 (by norm_num) b hb).ne_zero
  have aux_sym_5959 : IsIntegral ℤ (3 : ℂ) := by simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := 3)
  let T : Subgroup ℂˣ := {
    carrier := {u | ∃ a b : ℂ, IsIntegral ℤ a ∧ IsIntegral ℤ b ∧ u * (1 + 3 * b) = 1 + 3 * a}
    one_mem' := ⟨0, 0, isIntegral_zero, isIntegral_zero, one_mul _⟩
    mul_mem' := fun {u v} ⟨a, b, ha, hb, e⟩ ⟨a', b', ha', hb', e'⟩ => ⟨_, _, (ha.add ha').add (aux_sym_5959.mul (ha.mul ha')),
      (hb.add hb').add (aux_sym_5959.mul (hb.mul hb')), by
        rw [Units.val_mul]; linear_combination (v * (1 + 3 * b')) * e + (1 + 3 * a) * e'⟩
    inv_mem' := fun ⟨a, b, ha, hb, e⟩ => ⟨b, a, hb, ha, by rw [← e, Units.inv_mul_cancel_left]⟩ }
  obtain ⟨m, hm⟩ : ∃ m : ℕ, q ^ 2 = 1 + 3 * m := ⟨q ^ 2 / 3, by
    have := (Nat.coprime_comm.trans Nat.prime_three.coprime_iff_not_dvd).1 c
    have : q % 3 = 1 ∨ q % 3 = 2 := by omega
    have : q ^ 2 % 3 = 1 := by rcases this with h | h <;> simp [Nat.pow_mod, h]
    omega⟩
  have hm' : (q : ℂ) ^ 2 = 1 + 3 * m := by exact_mod_cast hm
  have r : aux_sym_4497 D (aux_sym_1372 α) := ⟨⟨by
    have : α.det ≠ 0 := ((isUnit_iff_isUnit_det α).1 (linearIndependent_rows_iff_isUnit.1 (by
      rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
      exact i.1.symm.trans (rank_eq_finrank_span_row α)))).ne_zero
    exact IsUnit.mk0 _ fun z => this (Rat.cast_eq_zero.1 (((Rat.castHom ℝ).map_det α).trans z)), aux_eq_lem_6556 i.2.2⟩, i.2.2.2⟩
  refine aux_sym_2757 gp T (fun u ⟨a, b, ha, hb, e⟩ d d0 o => ?_) (P := {c | Polynomial.aeval (((q : ℝ) / 3) • (c - 1)) p = 0})
    (isClosed_eq (p.continuous_aeval.comp ((continuous_sub_right 1).const_smul ((q : ℝ) / 3))) continuous_const)
    (fun c (hc : _ = _) u u' e => ?_) (fun c (hc : _ = _) a ⟨v, z, e⟩ => ?_) r (aux_sym_10665.P.aux_lem_2217 r) ?_
  · obtain rfl := aux_sym_2962.AuxNs5166.aux_sym_9206 d d0 a b ha hb (by rw [← e, mul_pow, ← Units.val_pow_eq_pow_val, o, Units.val_one, one_mul])
    exact Units.ext (mul_right_cancel₀ (aux_sym_10939 a ha) (e.trans (one_mul _).symm))
  · have e' := mul_eq_one_comm.1 e
    let f : aux_sym_5046 D.n ℝ →+* aux_sym_5046 D.n ℝ := ⟨⟨⟨fun A => u * A * u', by rw [mul_one, e]⟩, fun A B => by
      linear_combination (norm := noncomm_ring) -u * A * e' * B * u'⟩, by simp, fun A B => by noncomm_ring⟩
    have := Polynomial.aeval_algHom_apply f.toIntAlgHom (((q : ℝ) / 3) • (c - 1)) p
    rw [hc, map_zero] at this
    refine Eq.trans (congrArg (Polynomial.aeval · p) ?_) this
    change _ = u * _ * u'
    rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, e]
  · have := Polynomial.aeval_algHom_apply (aux_sym_822 (n := D.n)).toIntAlgHom (((q : ℝ) / 3) • (c - 1)) p
    rw [hc, map_zero] at this
    have e2 := aux_sym_5461 (c := aux_sym_822 (((q : ℝ) / 3) • (c - 1))) (a := q / 3 * (a - 1)) (v := v) (by
      rw [show aux_sym_822 (((q : ℝ) / 3) • (c - 1)) = ((q : ℂ) / 3) • aux_sym_822 (c - 1) from Matrix.ext fun _ _ => by simp, map_sub, map_one,
        smul_mulVec, sub_mulVec, one_mulVec, e, mul_smul, sub_smul, one_smul]) p
    have b : IsIntegral ℤ ((q : ℂ) / 3 * (a - 1)) := ⟨p, p1, (smul_eq_zero.1 (e2.symm.trans
      ((congrArg (· *ᵥ v) this).trans (zero_mulVec v)))).resolve_right z⟩
    have b' := (isIntegral_natCast (R := ℤ) (B := ℂ) m).add ((isIntegral_natCast q).mul b)
    have aux_sym_7858 : a * (1 + 3 * m) = 1 + 3 * (m + q * (q / 3 * (a - 1))) := by linear_combination (1 - a) * hm'
    exact ⟨Units.mk0 a (left_ne_zero_of_mul (aux_sym_7858 ▸ aux_sym_10939 _ b')), ⟨_, _, b', isIntegral_natCast m, aux_sym_7858⟩, rfl⟩
  · have := Polynomial.aeval_algHom_apply (Rat.castHom ℝ).mapMatrix.toIntAlgHom (((q : ℚ) / 3) • (α - 1)) p
    rw [(Polynomial.aeval_def _ p).trans p2, map_zero] at this
    refine Eq.trans (congrArg (Polynomial.aeval · p) (Matrix.ext fun i j => ?_)) this
    by_cases h : i = j <;> simp [aux_sym_1372, h]

theorem aux_sym_4294 : aux_sym_10278.auxDef_5343 := fun _ _ _ i c h _ _ w => w _ (aux_mem_lem_706 gp i c h)
theorem aux_sym_9570 : aux_sym_6529.auxDef_4023 ∧ aux_sym_10278.auxDef_4023 := ⟨fun _ _ _ _ => aux_mem_lem_706 gp, fun D α q _ _ i c h => aux_mem_lem_706 gp i c (by
  choose k hk using h
  have := (Algebra.IsIntegral.isIntegral (R := ℤ) (of fun i j => ((α - 1) i j / 3).num * k i j : aux_sym_5046 D.n ℤ)).map
    (Int.castRingHom ℚ).mapMatrix.toIntAlgHom
  convert this using 1
  ext i j
  have e := Rat.mul_den_eq_num ((α - 1) i j / 3)
  have e' : (q : ℚ) = _ * _ := (congrArg Nat.cast (hk i j)).trans (Nat.cast_mul _ _)
  change _ * _ = ((_ * _ : ℤ) : ℚ)
  push_cast
  rw [← e]
  linear_combination (α - 1) i j / 3 * e')⟩
end aux_sym_6671.AuxNs406
