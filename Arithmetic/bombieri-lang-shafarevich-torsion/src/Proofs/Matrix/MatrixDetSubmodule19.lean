import Proofs.Convex.ConvexMatrixDet
import Proofs.Matrix.MatrixLinearMapRingHom12
import Proofs.Matrix.MatrixDetFinrankIff2
import Proofs.Matrix.MatrixDetComplex32
import Proofs.Convex.ConvexIntermediateFieldMatrix

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.L
open Matrix Complex Finset Topology
open NormedSpace (exp)
open scoped ComplexOrder
variable {n : ℕ} {D : AuxStruct54} {y y' b v : aux_sym_3583 D.n ℝ} {w ξ : aux_sym_3583 D.n ℂ}

def linearMapComplexDef_12 (n : ℕ) : aux_sym_3583 n ℝ →ₗ[ℝ] aux_sym_3583 n ℂ := ofRealAm.toLinearMap.compLeft _
theorem aux_lem_28124 (x : aux_sym_3583 n ℝ) : aux_sym_135 x = linearMapComplexDef_12 n x := rfl
theorem aux_eq_lem_7300 (x z : aux_sym_3583 D.n ℝ) : D.aux_sym_905 x *ᵥ aux_sym_135 z = aux_sym_135 (ad D.L ℝ x *ᵥ z) := by rw [AuxStruct54.aux_sym_905, complex_eq_lem_106, eq_of_matrix_lem_759]
theorem aux_sym_10142 (h : y ∈ D.X) : y ∈ aux_sym_8060 D.L := connectedComponentIn_subset _ _ h
theorem aux_eq_lem_12938 (h : y ∈ D.X) : aux_sym_94 D.L y = D.X := (connectedComponentIn_eq h).symm
theorem aux_iff_lem_1958 (h : y ∈ aux_sym_8060 D.L) : b ∈ D.pp y ↔ aux_sym_8204 D.L y b :=
  ⟨fun ⟨z, e⟩ => e ▸ aux_lem_13238 h z, fun p => ⟨-(ad D.L ℝ y *ᵥ b), by rw [mulVecLin_apply, mulVec_neg, aux_iff_lem_1984.1 p, neg_neg]⟩⟩
theorem aux_iff_lem_679 : b ∈ Lie.pp D.L y ↔ aux_sym_8204 D.L y b := by
  rw [aux_iff_lem_1984, Lie.pp, LinearMap.mem_ker, mulVecLin_apply, add_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, add_eq_zero_iff_neg_eq,
    eq_comm]
theorem aux_eq_lem_3024 (h : y ∈ aux_sym_8060 D.L) : Lie.aux_decl_65 D.L y = aux_sym_3452 D.L y := Set.ext fun b => (and_congr_left' aux_iff_lem_679).trans
  (and_congr_right fun p => by
    obtain ⟨c⟩ := aux_nonempty_lem_25 (aux_lem_13689 h) (p.sym h)
    refine ⟨fun q => ?_, fun q => ?_⟩
    · have := c.pos (1 - id) fun a m => by
        obtain ⟨v, d, k⟩ := c.aux_sym_7358 a m
        have := aux_lt_lem_806 (a := 1 - a * a) (aux_lem_13689 h) q (by
          rw [sub_mulVec, pow_two, ← mulVec_mulVec, k, mulVec_smul, k, one_mulVec]; module) d
        change 0 < 1 - a
        nlinarith
      rwa [map_sub, map_one, c.id] at this
    · have l : ∀ (a : ℝ) v, ad D.L ℝ b *ᵥ v = a • v → v ≠ 0 → 0 < 1 - a := fun a v k d =>
        aux_lt_lem_806 (aux_lem_13689 h) q (by rw [sub_mulVec, k, one_mulVec]; module) d
      have := c.pos (1 - id ^ 2) fun a m => by
        obtain ⟨v, d, k⟩ := c.aux_sym_7358 a m
        have := mul_pos (l a v k d) (l _ _ (p.aux_sym_7358 h k) fun q => d (by rw [← aux_decl_268 h v, q, mulVec_zero]))
        change 0 < 1 - a ^ 2
        nlinarith
      rwa [map_sub, map_one, map_pow, c.id] at this)
theorem eq_of_complex_lem_859 {s : ℂ} (e : D.aux_sym_905 y *ᵥ w = s • w) :
    D.pm y *ᵥ w = (2⁻¹ * (I * s - s * s)) • w ∧ D.aux_sym_68 y *ᵥ w = -(2⁻¹ * (I * s + s * s)) • w := by
  simp only [AuxStruct54.pm, AuxStruct54.aux_sym_68, neg_mulVec, smul_mulVec, sub_mulVec, add_mulVec, pow_two, ← mulVec_mulVec, e, mulVec_smul]
  constructor <;> module
theorem aux_lem_21281 (e : D.aux_sym_905 y *ᵥ w = I • w) : D.pm y *ᵥ w = 0 ∧ D.aux_sym_68 y *ᵥ w = w :=
  ⟨by rw [(eq_of_complex_lem_859 e).1, sub_self, mul_zero, zero_smul], by rw [(eq_of_complex_lem_859 e).2, I_mul_I]; module⟩
theorem aux_eq_lem_6000 (e : D.aux_sym_905 y *ᵥ w = -I • w) : D.pm y *ᵥ w = w := by
  rw [(eq_of_complex_lem_859 e).1, neg_mul_neg, mul_neg, I_mul_I]; module
theorem aux_eq_lem_1828 (p : aux_sym_8204 D.L y v) : D.aux_sym_905 y *ᵥ (aux_sym_135 (ad D.L ℝ y *ᵥ v) + I • aux_sym_135 v) = I • (aux_sym_135 (ad D.L ℝ y *ᵥ v) + I • aux_sym_135 v) := by
  rw [mulVec_add, mulVec_smul, aux_eq_lem_7300, aux_eq_lem_7300, aux_iff_lem_1984.1 p, smul_add, smul_smul, I_mul_I, aux_lem_28124 (-v), map_neg, aux_lem_28124 v]; module
theorem aux_eq_lem_15311 (p : aux_sym_8204 D.L y b) : D.aux_sym_905 y *ᵥ Lie.aux_sym_6817 D.L y b = -I • Lie.aux_sym_6817 D.L y b := by
  rw [Lie.aux_sym_6817, Lie.aux_sym_1028, mulVec_add, mulVec_smul, aux_eq_lem_7300, aux_eq_lem_7300, aux_iff_lem_1984.1 p, smul_add, smul_smul, neg_mul, I_mul_I, aux_lem_28124 (-b), map_neg,
    aux_lem_28124 b]
  module
theorem aux_lem_23687 (e : D.aux_sym_905 y *ᵥ ξ = -I • ξ) : D.e2 ξ *ᵥ aux_sym_135 y = aux_sym_135 y + I • ξ := by
  have : ad D.L ℂ ξ *ᵥ aux_sym_135 y = I • ξ := by rw [aux_eq_lem_10312, show ad D.L ℂ (aux_sym_135 y) *ᵥ ξ = _ from e, neg_smul, neg_neg]
  rw [AuxStruct54.e2, add_mulVec, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, this, mulVec_smul, aux_sym_6513, one_mulVec]; simp
theorem aux_lem_22542 {Y : aux_sym_3583 D.n ℝ} (h : y ∈ aux_sym_8060 D.L) (p : aux_sym_8204 D.L y Y) (q : aux_sym_8204 D.L y b) (e : ad D.L ℝ Y *ᵥ b = 0) :
    aux_sym_8204 D.L (exp (ad D.L ℝ Y) *ᵥ y) b := by
  have k := (p.ex h).2.2.2 b e
  rw [aux_iff_lem_1984, ← k, ← (p.ex h).1.aux_sym_1028, ← (p.ex h).1.aux_sym_1028, aux_iff_lem_1984.1 q, mulVec_neg]
theorem aux_lem_750 (h : y ∈ aux_sym_8060 D.L) (m : b ∈ aux_sym_3452 D.L y) : D.aux_sym_905 (aux_sym_4184 D.L y b) *ᵥ (aux_sym_135 (aux_sym_4184 D.L y b) - (aux_sym_135 y + I • Lie.aux_sym_6817 D.L y b)) =
    I • (aux_sym_135 (aux_sym_4184 D.L y b) - (aux_sym_135 y + I • Lie.aux_sym_6817 D.L y b)) := by
  obtain ⟨Y, p, e, k⟩ := exp_eq_zero_lem_11 h m
  have q := aux_eq_lem_1828 (aux_lem_22542 h p m.1 k)
  have r := congrArg (linearMapComplexDef_12 _) ((aux_iff_lem_883 m).1 (rfl : aux_sym_4184 D.L y b = _))
  rw [← e] at q
  rw [show _ - _ = -(aux_sym_135 (ad D.L ℝ (aux_sym_4184 D.L y b) *ᵥ b) + I • aux_sym_135 b) from ?_, mulVec_neg, q, smul_neg]
  simp only [sub_mulVec, add_mulVec, one_mulVec, aux_eq_lem_10312 b, map_sub, map_add, map_neg] at r
  simp only [Lie.aux_sym_6817, Lie.aux_sym_1028, aux_lem_28124]
  linear_combination (norm := module) r - I_mul_I • linearMapComplexDef_12 _ (ad D.L ℝ y *ᵥ b)
theorem aux_sym_5219 {M : aux_sym_5046 n ℝ} (h : M.PosDef) : (M.map ofReal).PosDef := by
  obtain ⟨P, P', -, e, rfl, -⟩ := aux_lem_15494 h (T := 1) (by simp)
  have := congrArg ofRealHom.mapMatrix (mul_eq_one_comm.1 e)
  rw [map_mul, map_one] at this
  convert PosDef.conjTranspose_mul_self _ (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ this)) using 1
  ext i j
  simp [Matrix.mul_apply]
theorem eq_zero_of_complex_lem_54 {Q G G' P : aux_sym_5046 n ℂ} (q : (Q * G').PosDef) (e : G' * G = 1) (i : P * P = P) (s : Pᴴ * Q = Q * P) {u : aux_sym_3583 n ℂ}
    (z : (G * P * G' * P) *ᵥ u = 0) : P *ᵥ u = 0 := by_contra fun d => (q.dotProduct_mulVec_pos d).ne' (by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, show Pᴴ * (Q * G') * P = Q * G' * (G * P * G' * P) by
    linear_combination (norm := noncomm_ring) s * G' * P - Q * e * P * G' * P, ← mulVec_mulVec, z, mulVec_zero, dotProduct_zero])
theorem aux_eq_lem_10668 (h : y ∈ aux_sym_8060 D.L) : D.pm y * D.pm y = D.pm y := by
  have a : D.aux_sym_905 y * D.aux_sym_905 y ^ 2 = -D.aux_sym_905 y := (pow_succ' _ 2).symm.trans (complex_eq_lem_155 h)
  have a' : D.aux_sym_905 y ^ 2 * D.aux_sym_905 y = -D.aux_sym_905 y := (pow_succ _ 2).symm.trans (complex_eq_lem_155 h)
  have a2 : D.aux_sym_905 y ^ 2 * D.aux_sym_905 y ^ 2 = -D.aux_sym_905 y ^ 2 := by linear_combination (norm := noncomm_ring) a' * D.aux_sym_905 y
  simp only [AuxStruct54.pm, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, a, a', a2]
  rw [← pow_two]
  linear_combination (norm := module) (4 : ℂ)⁻¹ • I_mul_I • D.aux_sym_905 y ^ 2
theorem det_ne_zero_lem_32 (h : y ∈ aux_sym_8060 D.L) (m : b ∈ aux_sym_3452 D.L y) :
    (D.pm (aux_sym_4184 D.L y b) * D.pm y + (1 - D.pm (aux_sym_4184 D.L y b)) * (1 - D.pm y)).det ≠ 0 := by
  obtain ⟨Y, p, k, -⟩ := exp_eq_zero_lem_11 h m
  have e := congrArg ofRealHom.mapMatrix (aux_eq_lem_7269 (ad D.L ℝ Y))
  have q : (ofRealHom.mapMatrix _).PosDef := aux_sym_5219 (p.ex h).2.2.1
  have a : D.aux_sym_905 (aux_sym_4184 D.L y b) = _ := (complex_eq_lem_106 _).trans (congrArg ofRealHom.mapMatrix (k ▸ (p.ex h).1.aux_eq_lem_13733 (aux_eq_lem_7269 _) y))
  have s := congrArg ofRealHom.mapMatrix (show (ad D.L ℝ y)ᵀ * aux_sym_9137 D.L y = -(aux_sym_9137 D.L y * ad D.L ℝ y) by
    rw [aux_sym_9137]
    linear_combination (norm := noncomm_ring) aux_sym_9261 D.L ℝ * aux_eq_lem_15868 h.1 - aux_sym_9261 D.L ℝ * aux_eq_lem_10332 h.1 - aux_eq_lem_351 (L := D.L) y * aux_sym_2332 D.L y)
  have t : ofRealHom.mapMatrix (ad D.L ℝ y) = D.aux_sym_905 y := (complex_eq_lem_106 y).symm
  have t' : ofRealHom.mapMatrix (ad D.L ℝ y)ᵀ = (D.aux_sym_905 y)ᴴ := by rw [← t]; ext i j; simp
  simp only [map_mul, map_one, map_neg, t, t'] at e q a s
  generalize ofRealHom.mapMatrix (exp (ad D.L ℝ Y)) = G at *
  generalize ofRealHom.mapMatrix (exp (-ad D.L ℝ Y)) = G' at *
  generalize ofRealHom.mapMatrix (aux_sym_9137 D.L y) = Q at *
  have e' := mul_eq_one_comm.1 e
  have i := aux_eq_lem_10668 h
  have c : D.pm (aux_sym_4184 D.L y b) = G * D.pm y * G' := by
    simp only [AuxStruct54.pm, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, a]
    congr 2
    linear_combination (norm := noncomm_ring) G * D.aux_sym_905 y * e' * D.aux_sym_905 y * G'
  have r : (D.pm y)ᴴ * Q = Q * D.pm y := by
    have : (D.aux_sym_905 y)ᴴ ^ 2 * Q = Q * D.aux_sym_905 y ^ 2 := by linear_combination (norm := noncomm_ring) (D.aux_sym_905 y)ᴴ * s - s * D.aux_sym_905 y
    simp [AuxStruct54.pm, sub_mul, mul_sub, add_mul, s, this]
  rw [c]
  generalize D.pm y = P at *
  intro z
  obtain ⟨u, d, z⟩ := exists_mulVec_eq_zero_iff.2 z
  have aux_sym_7014 := eq_zero_of_complex_lem_54 q e' i r (u := u) (by
    rw [show G * P * G' * P = G * P * G' * (G * P * G' * P + (1 - G * P * G') * (1 - P)) by
      linear_combination (norm := noncomm_ring) G * P * e' * P * G' * (1 - 2 * P) + G * i * G' * (1 - 2 * P), ← mulVec_mulVec, z,
      mulVec_zero])
  have aux_sym_619 := eq_zero_of_complex_lem_54 q e' (P := 1 - P) (by linear_combination (norm := noncomm_ring) i) (by
    rw [conjTranspose_sub, conjTranspose_one, sub_mul, r]; noncomm_ring) (u := u) (by
    rw [add_mulVec, ← mulVec_mulVec, aux_sym_7014, mulVec_zero, zero_add] at z
    rwa [mul_sub G, sub_mul, mul_one, e])
  rw [sub_mulVec, aux_sym_7014, one_mulVec, sub_zero] at aux_sym_619
  exact d aux_sym_619
theorem aux_eq_lem_4620 (h : y ∈ aux_sym_8060 D.L) (m : b ∈ aux_sym_3452 D.L y) : D.co y (aux_sym_4184 D.L y b) = Lie.aux_sym_6817 D.L y b := by
  have a := (aux_lem_21281 (aux_lem_750 h m)).1
  have c := (eq_of_complex_lem_859 (D := D) (y := aux_sym_4184 D.L y b) ((aux_sym_6513 _).trans (zero_smul ℂ _).symm)).1
  have x := aux_eq_lem_6000 (aux_eq_lem_15311 m.1)
  rw [AuxStruct54.co, ← mulVec_smul, show I • _ = (D.pm (aux_sym_4184 D.L y b) * D.pm y + (1 - D.pm (aux_sym_4184 D.L y b)) * (1 - D.pm y)) *ᵥ Lie.aux_sym_6817 D.L y b from ?_,
    mulVec_mulVec, nonsing_inv_mul _ (det_ne_zero_lem_32 h m).isUnit, one_mulVec]
  rw [mulVec_sub, mulVec_add, mulVec_smul, c] at a
  rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec 1 (D.pm y), x, one_mulVec, sub_self, mulVec_zero]
  linear_combination (norm := module) -I • a - I_mul_I • D.pm (aux_sym_4184 D.L y b) *ᵥ Lie.aux_sym_6817 D.L y b
theorem nhds_mem_lem_5 (h : y ∈ aux_sym_8060 D.L) (m : b ∈ aux_sym_3452 D.L y) : {x | aux_sym_8204 D.L y x → x ∈ aux_sym_3452 D.L y} ∈ 𝓝 b := by
  refine Filter.mem_of_superset ((isCompact_sphere (0 : aux_sym_3583 D.n ℝ) 1).eventually_forall_of_forall_eventually
    (P := fun x v => 0 < v ⬝ᵥ (aux_sym_9137 D.L y * (1 - ad D.L ℝ x)) *ᵥ v) fun v s => (isOpen_lt continuous_const (by fun_prop)).mem_nhds
      (m.2.dotProduct_mulVec_pos (Metric.ne_of_mem_sphere s one_ne_zero))) fun x a p => ⟨p, .of_dotProduct_mulVec_pos ?_ fun v d => ?_⟩
  · change (aux_sym_9137 D.L y * (1 - ad D.L ℝ x))ᵀ = _
    rw [transpose_mul, show (aux_sym_9137 D.L y)ᵀ = aux_sym_9137 D.L y from (aux_lem_13689 h).1, transpose_sub, transpose_one, sub_mul, p.sym h, mul_sub, one_mul, mul_one]
  · have := a _ (mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) d))
    have k : 0 < ‖v‖⁻¹ := inv_pos.2 (norm_pos_iff.2 d)
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul] at this
    exact (mul_pos_iff_of_pos_left k).1 ((mul_pos_iff_of_pos_left k).1 this)
theorem aux_eq_lem_8471 (y b : aux_sym_3583 D.n ℝ) : (fun i => (Lie.aux_sym_6817 D.L y b i).re) = b := funext fun i => by simp [Lie.aux_sym_6817, aux_sym_135]
theorem aux_lem_22097 (h : y ∈ D.X) (m : b ∈ aux_sym_3452 D.L y) : D.aux_sym_1065 (Lie.aux_sym_6817 D.L y b) y (aux_sym_4184 D.L y b) :=
  ⟨(aux_eq_lem_12938 h).le ((aux_lem_2630 (aux_sym_10142 h)).1.ge ⟨b, m, rfl⟩), by rw [aux_lem_23687 (aux_eq_lem_15311 m.1)]; exact (aux_lem_21281 (aux_lem_750 (aux_sym_10142 h) m)).2⟩
theorem aux_lem_31058 : Lie.AuxNs2224 := fun _ _ h => ⟨aux_eq_lem_12938 h, Submodule.ext fun _ => aux_iff_lem_679.trans (aux_iff_lem_1958 (aux_sym_10142 h)).symm, fun _ m =>
  ⟨aux_eq_lem_4620 (aux_sym_10142 h) ((aux_eq_lem_3024 (aux_sym_10142 h)).le m), aux_lem_22097 h ((aux_eq_lem_3024 (aux_sym_10142 h)).le m)⟩⟩

end aux_sym_6671.L
