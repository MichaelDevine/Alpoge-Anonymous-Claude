import Proofs.Matrix.MatrixDetComplexEq40
import Proofs.Convex.ConvexIntermediateFieldMatrix
import Proofs.Matrix.MatrixDetTraceEq3
import Proofs.Matrix.MatrixDetFinrankLt

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10665.P
open Matrix Complex Filter Topology aux_sym_2281.B aux_sym_2281.MatrixDetNs56
open aux_sym_6671.N (AuxNs120 complexDef_122 aux_sym_8136 auxDef_11238)
open aux_sym_6671.Lie (aux_sym_8163 AuxNs2224 auxDef_12162 AuxNs6120)
variable {D : AuxStruct54} {x y : aux_sym_3583 D.n ℝ}

theorem aux_lem_15204 : Continuous (ad D.L ℂ) := (aux_sym_5248 D.L ℂ).continuous_of_finiteDimensional
theorem aux_lem_23687 : Continuous D.e2 := (continuous_const.add aux_lem_15204).add ((aux_lem_15204.pow 2).const_smul (2 : ℂ)⁻¹)
theorem aux_lem_28124 {n : ℕ} : Continuous (aux_sym_135 (n := n)) := continuous_pi fun i => continuous_ofReal.comp (continuous_apply i)
theorem aux_lem_21281 : Continuous D.aux_sym_68 :=
  ((((aux_lem_15204.comp aux_lem_28124).const_smul I).add ((aux_lem_15204.comp aux_lem_28124).pow 2)).const_smul (2 : ℂ)⁻¹).neg
theorem continuous_lem_88 : Continuous (aux_sym_92 D) :=
  continuous_const.matrix_mul (continuous_id.matrix_conjTranspose.matrix_mul continuous_const)
theorem continuous_of_complex_lem (P : aux_sym_5046 D.n ℂ) : Continuous (aux_decl_406 P) :=
  ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).add continuous_const

theorem size {ι : Type} {g : ι → aux_sym_5046 D.n ℂ} {y : ι → aux_sym_3583 D.n ℝ} (c : aux_sym_7783 g) (m : ∀ i, aux_sym_8306 (D.aux_sym_68 x) (D.aux_sym_68 (y i)) (g i)) :
    ∃ C, ∀ i, ‖y i‖ * ‖(aux_decl_406 (D.aux_sym_68 x) (aux_sym_92 D (g i) * g i)).det‖ ≤ C := by
  have aux_sym_6792 := c.map (continuous_id'.matrix_mul (((continuous_of_complex_lem (D.aux_sym_68 x)).comp' (continuous_lem_88.matrix_mul
    continuous_id')).matrix_adjugate.matrix_mul (continuous_const.matrix_mul continuous_lem_88))) fun i => (m i).aux_decl_76 (m i).aux_sym_92
  have c1 := aux_sym_7783.of_matrix_linear_map_lem_8 (aux_sym_5248 D.L ℝ) ((injective_iff_map_eq_zero _).2 fun _ => aux_eq_zero_lem_300 D.mem)
    (f := fun i => ‖(aux_decl_406 (D.aux_sym_68 x) (aux_sym_92 D (g i) * g i)).det‖ • y i) (aux_sym_7783.aux_decl_151 fun p => aux_sym_7783.aux_decl_151 fun q => by
      obtain ⟨C, e⟩ := (aux_sym_6792.map (φ := fun M => 2 * ‖M p q‖)
        (continuous_const.mul (continuous_id.matrix_elem p q).norm) fun _ => rfl).le
      refine aux_sym_7783.aux_lem_229 fun i => le_trans ?_ (e i)
      rw [map_smul, Matrix.smul_apply, Matrix.smul_apply, norm_smul, norm_smul, norm_norm, mul_left_comm, aux_eq_lem_9843 (y i), aux_eq_lem_5369]
      exact mul_le_mul_of_nonneg_left (norm_le_of_matrix_lem_3 _ p q) (norm_nonneg _))
  exact (c1.map continuous_norm fun i => by rw [norm_smul, norm_norm, mul_comm]).le

theorem aux_lem_15938 (hc : aux_sym_8163) (co : AuxNs2224) : aux_sym_7783 fun y : D.X => D.co D.y₀ y := by
  obtain ⟨b, -, o, -⟩ := hc _ D.L _ D.mem
  refine ⟨_, o.isCompact_closure.image (f := Lie.aux_sym_6817 D.L D.y₀) (aux_lem_28124.add ((aux_lem_28124.comp
    (continuous_const.matrix_mulVec continuous_id)).const_smul I)), fun y => ?_⟩
  obtain ⟨v, h, e⟩ := b.surjOn y.2
  exact ⟨v, subset_closure h, ((co D _ aux_sym_4150).2.2 v h).1.symm.trans (congrArg _ e)⟩

theorem aux_sym_288 : ∃ B, AuxNs564 D.L D.y₀ D.y₀ B := by
  have p := D.mem
  have t := trace_lem_5 (e := -(ad D.L ℝ D.y₀ * ad D.L ℝ D.y₀)) (by
    rw [neg_mul_neg, ← mul_assoc, ← pow_three', p.1, neg_mul])
  have r : (-(ad D.L ℝ D.y₀ * ad D.L ℝ D.y₀)).rank = (ad D.L ℝ D.y₀).rank := le_antisymm
    (by rw [← mul_neg]; exact rank_mul_le_left _ _) (le_of_eq_of_le (by rw [mul_neg, ← pow_three, p.1, neg_neg])
      (rank_mul_le_right (ad D.L ℝ D.y₀) _))
  have u := congrArg re (trace_lem_5 (aux_eq_lem_9013 (aux_sym_4150 (D := D))))
  have aux_sym_5862 : (D.aux_sym_68 D.y₀).trace.re = 2⁻¹ * (-(ad D.L ℝ D.y₀ * ad D.L ℝ D.y₀)).trace := by
    rw [aux_eq_lem_9843, aux_eq_lem_5369, aux_sym_297, ← map_mul, ← map_neg]
    simp [trace, Finset.mul_sum]
  rw [aux_sym_5862, t, r, natCast_re] at u
  have v : (ad D.L ℝ D.y₀).rank = 2 * (D.aux_sym_68 D.y₀).rank := by
    have : ((ad D.L ℝ D.y₀).rank : ℝ) = 2 * (D.aux_sym_68 D.y₀).rank := by linarith
    exact_mod_cast this
  let b := Module.finBasisOfFinrankEq ℂ (D.aux_sym_68 D.y₀).mulVecLin.range (n := aux_sym_3558 D.L D.y₀)
    (show (D.aux_sym_68 D.y₀).rank = (ad D.L ℝ D.y₀).rank / 2 by omega)
  refine ⟨fun i j => (b j).1 i, aux_sym_4150, Matrix.ext fun i j => ?_, ?_⟩
  · obtain ⟨w, e⟩ := (b j).2
    refine congrFun (?_ : aux_sym_9701 (ad D.L ℝ D.y₀) *ᵥ (b j).1 = I • (b j).1) i
    rw [← e, mulVecLin_apply, mulVec_mulVec, ← aux_eq_lem_5369, aux_eq_lem_6851 aux_sym_4150, smul_mulVec]
  · rw [← rank_transpose]
    exact (LinearIndependent.rank_matrix (b.linearIndependent.map' _ (Submodule.ker_subtype _))).trans (Fintype.card_fin _)

theorem det_complex_eq_lem_14 {B : aux_sym_2504 D.L D.y₀} (h : AuxNs564 D.L D.y₀ D.y₀ B) (M : aux_sym_5046 D.n ℂ) :
    (aux_decl_406 (D.aux_sym_68 D.y₀) M).det * ((of B)ᴴ * aux_sym_9261 D.L ℂ * of B).det = ((of B)ᴴ * aux_sym_9261 D.L ℂ * (M * of B)).det := by
  have s := complex_lem_213 h
  have a := aux_eq_lem_1168 (D := aux_sym_9701 _) h.2.1
  rw [← aux_eq_lem_5369, ← aux_eq_lem_9843] at s a
  have e : aux_decl_406 (D.aux_sym_68 D.y₀) M = 1 + of B * (((of B)ᴴ * aux_sym_9261 D.L ℂ * of B)⁻¹ * ((of B)ᴴ * aux_sym_9261 D.L ℂ) * ((M - 1) * D.aux_sym_68 D.y₀)) := by
    rw [← Matrix.mul_assoc (of B), ← s, aux_decl_406, sub_mul, mul_sub, one_mul, aux_eq_lem_9013 aux_sym_4150, mul_assoc]
    abel
  rw [e, det_one_add_mul_comm, mul_comm, ← det_mul, Matrix.mul_assoc (_ * _)⁻¹, Matrix.mul_assoc (_ * _)⁻¹,
    Matrix.mul_add, mul_nonsing_inv_cancel_left _ _ (aux_sym_2281.MatrixDetNs56.aux_decl_156 h).isUnit, Matrix.mul_one,
    Matrix.mul_assoc _ (_ * D.aux_sym_68 _), Matrix.mul_assoc (M - 1), a,
    Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, add_sub_cancel]

theorem aux_lt_lem_1301 (hc : aux_sym_8163) (co : AuxNs2224) (fr : auxDef_12162) (aux_sym_10648 : AuxNs6120) (hy : y ∈ D.X) (ne : y ≠ D.y₀) : aux_decl_156 D y < 1 := by
  obtain ⟨b, h, rfl⟩ := (hc _ D.L _ D.mem).1.surjOn hy
  obtain ⟨s, t, c, f, ht, -⟩ := fr _ D.L _ D.mem b h.1
  obtain ⟨B, hB⟩ := aux_sym_288 (D := D)
  have e := aux_sym_10648 _ D.L _ D.mem b h s t c f B hB
  have a := det_complex_eq_lem_14 hB (aux_sym_92 D (Lie.aux_sym_1440 D.L (Lie.aux_sym_6817 D.L D.y₀ b)) * Lie.aux_sym_1440 D.L (Lie.aux_sym_6817 D.L D.y₀ b))
  rw [Matrix.mul_assoc (aux_sym_92 _ _), ← Matrix.mul_assoc _ (aux_sym_92 _ _), Matrix.mul_assoc _ _ (aux_sym_92 _ _),
    show ∀ M, aux_sym_9261 D.L ℂ * aux_sym_92 D M = Mᴴ * aux_sym_9261 D.L ℂ from fun M => mul_nonsing_inv_cancel_left _ _ aux_sym_5271,
    ← Matrix.mul_assoc (of B)ᴴ, ← conjTranspose_mul, e] at a
  have q : ∀ i, 0 < 1 - t i ^ 2 := fun i => sub_pos.2 (pow_lt_one₀ (f.pos i).1.le (ht.1 h i) two_ne_zero)
  rw [aux_lem_5700, E, ((co D _ aux_sym_4150).2.2 b h).1]
  refine (congrArg norm (mul_right_cancel₀ (aux_sym_2281.MatrixDetNs56.aux_decl_156 hB) a)).trans_lt ?_
  rw [norm_real, Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => (Real.rpow_pos_of_pos (q i) _).le)]
  refine (Finset.prod_lt_prod_of_nonempty₀ (g := fun _ => 1) (fun i _ => Real.rpow_pos_of_pos (q i) _) (fun i _ =>
    Real.rpow_lt_one (q i).le (sub_lt_self _ (pow_pos (f.pos i).1 2)) ?_)
    (Finset.nonempty_iff_ne_empty.2 fun z => ne ?_)).trans_eq Finset.prod_const_one
  · have p := D.mem.2.dotProduct_mulVec_pos (f.pos i).2.1
    have k : (1 + ad D.L ℝ D.y₀ ^ 2) *ᵥ c i = 0 := (f.pos i).2.2.1
    rwa [star_trivial, neg_mulVec, ← mulVec_mulVec, two_smul, ← add_assoc, add_mulVec, k, zero_add,
      eq_neg_of_add_eq_zero_right ((add_mulVec _ _ _).symm.trans k), one_mulVec, mulVec_neg, neg_neg] at p
  · rw [f.sum, z, Finset.sum_empty, Lie.AuxNs3026, aux_eq_lem_15803, map_zero]
    simp

abbrev aux_sym_8370 (hx : x ∈ D.X) : AuxStruct54 := ⟨D.n, D.L, x, aux_sym_283 hx⟩
theorem aux_eq_lem_1843 (hx : x ∈ D.X) : (aux_sym_8370 hx).X = D.X := (connectedComponentIn_eq hx).symm
theorem aux_decl_255 (ch : aux_sym_8136) (aux_sym_1524 : auxDef_11238) (hx : x ∈ D.X) (hy : y ∈ D.X) :
    aux_decl_156 (aux_sym_8370 hx) y * ‖D.aux_sym_9256 (aux_sym_6806 D x) y‖ ^ 2 = aux_decl_156 D x * aux_decl_156 D y := by
  obtain ⟨a, t, p⟩ := aux_sym_7565 (D := aux_sym_8370 hx) ch aux_sym_1524 ((aux_eq_lem_1843 hx).ge hy)
  have m : ∀ M, ‖D.aux_sym_9256 (aux_sym_92 D (E D x) * M) x‖ = aux_decl_156 D x * ‖(aux_decl_406 (D.aux_sym_68 x) M).det‖ := fun M => by
    rw [eq_of_complex_lem_1033, (aux_lem_6142 ch aux_sym_1524 hx).det (aux_lem_6142 ch aux_sym_1524 hx).aux_sym_92, norm_mul, aux_lem_5700]
  have e1 := m (E (aux_sym_8370 hx) y)
  have e2 := m (aux_sym_92 D (E (aux_sym_8370 hx) y) * E (aux_sym_8370 hx) y)
  rw [aux_eq_lem_16433 ch aux_sym_1524 hx a ⟨hy, t.2⟩, aux_eq_lem_16056 ((congrArg (· * D.aux_sym_68 x) (show D.aux_sym_68 x * _ = D.aux_sym_68 x from p)).trans (aux_eq_lem_9013 hx)), det_one, norm_one, mul_one, norm_mul,
    eq_of_complex_lem_149] at e1
  rw [← mul_assoc, norm_eq_lem_96 ch aux_sym_1524 hx a ⟨hy, t.2⟩] at e2
  refine mul_left_cancel₀ (aux_lt_lem_909 ch aux_sym_1524 hx).ne' ?_
  rw [← mul_assoc, (congrArg _ (aux_lem_5700 (D := aux_sym_8370 hx) y)).trans e2.symm, ← e1, aux_sym_6806]
  ring

theorem aux_sym_2014 : aux_sym_7783 fun y : aux_sym_3583 D.n ℝ => ((1 + ‖y‖)⁻¹, (1 + ‖y‖)⁻¹ • y) :=
  have p : ∀ y : aux_sym_3583 D.n ℝ, 0 < 1 + ‖y‖ := fun y => by positivity
  (aux_sym_7783.aux_lem_229 fun y => (Real.norm_of_nonneg (inv_pos.2 (p y)).le).trans_le
    (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (norm_nonneg y)))).aux_decl_100 (aux_sym_7783.aux_lem_229 (C := 1) fun y => by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 (p y)).le]
      exact (inv_mul_le_one₀ (p y)).2 (le_add_of_nonneg_left zero_le_one))

theorem low (P : aux_sym_5046 D.n ℂ) : ∃ C, ∀ y : aux_sym_3583 D.n ℝ, ‖(aux_decl_406 P (D.aux_sym_68 y)).det‖ ≤ C * (1 + ‖y‖) ^ (2 * D.n) := by
  have aux_sym_741 := (aux_lem_15204 (D := D)).comp (aux_lem_28124.comp (continuous_snd (X := ℝ)))
  have cr := continuous_ofReal.comp (continuous_fst (Y := aux_sym_3583 D.n ℝ))
  obtain ⟨C, h⟩ := (aux_sym_2014.map (φ := fun p => ‖(P * -((2 : ℂ)⁻¹ • (((p.1 : ℂ) * I) • D.aux_sym_905 p.2 + D.aux_sym_905 p.2 ^ 2)) * P +
      (p.1 : ℂ) ^ 2 • (1 - P)).det‖) (((continuous_const.matrix_mul ((((cr.mul continuous_const).smul aux_sym_741).add
        (aux_sym_741.pow 2)).const_smul (2 : ℂ)⁻¹).neg).matrix_mul continuous_const).add
          ((cr.pow 2).smul continuous_const)).matrix_det.norm
    (f' := fun y => (1 + ‖y‖)⁻¹ ^ (2 * D.n) * ‖(aux_decl_406 P (D.aux_sym_68 y)).det‖) fun y => by
      dsimp only
      generalize (1 + ‖y‖)⁻¹ = s
      rw [show D.aux_sym_905 (s • y) = (s : ℂ) • D.aux_sym_905 y from (congrArg (ad D.L ℂ) (funext fun _ => ofReal_mul _ _)).trans
        (L.aux_sym_8511 (s : ℂ) (aux_sym_135 y)), pow_mul, ← sq_abs, ← Real.norm_eq_abs, ← norm_real, ← norm_pow, ← norm_pow, ← norm_mul]
      refine congrArg _ (((det_smul _ _).trans (by rw [Fintype.card_fin])).symm.trans (congrArg _ ?_))
      simp only [aux_decl_406, AuxStruct54.aux_sym_68, smul_pow, mul_neg, neg_mul, Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul]
      module).le
  exact ⟨C, fun y => by rw [mul_comm, ← inv_mul_le_iff₀ (by positivity), ← inv_pow]; exact h y⟩

theorem aux_sym_6188 {ι κ : Type} [Fintype κ] {A : ι → Matrix κ κ ℝ} (h : aux_sym_7783 A) : ∃ C, ∀ i p q, |A i p q| ≤ C :=
  let ⟨C, e⟩ := (h.map (continuous_norm (E := κ → κ → ℝ)) fun _ => rfl).le
  ⟨C, fun i p q => ((norm_le_pi_norm (A i p) q).trans (norm_le_pi_norm (G := fun _ => κ → ℝ) (A i) p)).trans (e i)⟩

theorem aux_eq_lem_12043 {g : aux_sym_5046 D.n ℝ} (a : AuxNs120 D g) (y : aux_sym_3583 D.n ℝ) : D.aux_sym_6532 (g *ᵥ y) = g⁻¹ᵀ * (D.aux_sym_6532 y * g⁻¹) := by
  have e := mul_nonsing_inv g a.1
  have k := (L.aux_sym_10576.aux_decl_130 a.2 e).aux_sym_9261 (nonsing_inv_mul g a.1)
  refine (congrArg (fun M => -(aux_sym_9261 D.L ℝ * M)) (L.aux_sym_10576.aux_sym_2332 (y := y) a.2 e)).trans ?_
  rw [AuxStruct54.aux_sym_6532, neg_mul, mul_neg, ← L.aux_sym_2332]
  nth_rw 1 [← k]
  simp only [mul_assoc, nonsing_inv_mul_cancel_left _ _ a.1]

theorem aux_decl_373 : ∃ C, ∀ g, AuxNs120 D g → ∀ i j, |g i j| ≤ C * (1 + ‖g *ᵥ D.y₀‖) ∧ |g⁻¹ i j| ≤ C * (1 + ‖g *ᵥ D.y₀‖) := by
  obtain ⟨C, h⟩ := aux_sym_6188 (aux_sym_2014.map (φ := fun p => -(aux_sym_9261 D.L ℝ * (p.1 ^ 2 • 1 + (2 : ℝ) • ad D.L ℝ p.2 ^ 2)))
    (continuous_const.matrix_mul (((continuous_fst.pow 2).smul continuous_const).add
      ((((aux_sym_5248 D.L ℝ).continuous_of_finiteDimensional.comp continuous_snd).pow 2).const_smul (2 : ℝ)))).neg
    (f' := fun y => (1 + ‖y‖)⁻¹ ^ 2 • D.aux_sym_6532 y) fun y => by
      simp only [AuxStruct54.aux_sym_6532, L.aux_sym_8511, smul_pow, mul_add, Matrix.mul_smul]
      module)
  have c1 : aux_sym_7783 fun g : {g : aux_sym_5046 D.n ℝ // AuxNs120 D g} => (1 + ‖g.1 *ᵥ D.y₀‖)⁻¹ • g.1⁻¹ :=
    aux_sym_7783.aux_decl_151 fun p => aux_sym_7783.aux_decl_151 fun q => aux_sym_7783.aux_lem_229 fun g => by
      have := h (g.1 *ᵥ D.y₀) q q
      rw [aux_eq_lem_12043 g.2, sq, ← smul_mul_smul_comm, ← Matrix.mul_smul, ← transpose_smul] at this
      exact (AuxNs383.aux_sym_4958.aux_sym_9849 D.mem.2 (fun k => ((1 + ‖g.1 *ᵥ D.y₀‖)⁻¹ • g.1⁻¹) k q) p).trans
        (add_le_add le_rfl (le_of_abs_le this))
  obtain ⟨C₁, h₁⟩ := aux_sym_6188 c1
  obtain ⟨C₂, h₂⟩ := aux_sym_6188 (c1.map (φ := fun M => (aux_sym_9261 D.L ℝ)⁻¹ * (Mᵀ * aux_sym_9261 D.L ℝ)) (continuous_const.matrix_mul
    (continuous_id.matrix_transpose.matrix_mul continuous_const)) (f' := fun g => (1 + ‖g.1 *ᵥ D.y₀‖)⁻¹ • g.1) fun g => by
      have k := congrArg (· * g.1) ((L.aux_sym_10576.aux_decl_130 g.2.2 (mul_nonsing_inv _ g.2.1)).aux_sym_9261 (nonsing_inv_mul _ g.2.1))
      simp only [nonsing_inv_mul_cancel_right _ _ g.2.1] at k
      simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, k,
        nonsing_inv_mul_cancel_left _ _ (det_ne_zero_lem_7 (R := ℝ) D.mem).isUnit])
  have u : ∀ s a : ℝ, 0 < s → |s⁻¹ * a| ≤ max C₂ C₁ → |a| ≤ max C₂ C₁ * s := fun s a p e => by
    rwa [abs_mul, abs_of_pos (inv_pos.2 p), inv_mul_le_iff₀' p] at e
  exact ⟨_, fun g a i j => ⟨u _ _ (by positivity) (le_max_of_le_left (h₂ ⟨g, a⟩ i j)),
    u _ _ (by positivity) (le_max_of_le_right (h₁ ⟨g, a⟩ i j))⟩⟩

theorem aux_lem_2217 {g : aux_sym_5046 D.n ℝ} (a : aux_sym_4497 D g) : aux_sym_4497 D g⁻¹ := by
  have i := L.aux_sym_10576.aux_decl_130 a.1.2 (mul_nonsing_inv g a.1.1)
  refine ⟨⟨isUnit_nonsing_inv_det _ a.1.1, i⟩, fun y hy => ?_⟩
  exact (isPreconnected_connectedComponentIn.image (g⁻¹ *ᵥ ·)
    (continuous_const.matrix_mulVec continuous_id).continuousOn).subset_connectedComponentIn
      ⟨_, a.2 _ aux_sym_4150, by simp only [mulVec_mulVec, nonsing_inv_mul _ a.1.1, one_mulVec]⟩
      (by rintro _ ⟨w, h, rfl⟩; exact i.aux_sym_8060 (nonsing_inv_mul g a.1.1) (aux_sym_283 h)) ⟨y, hy, rfl⟩

theorem aux_lem_13551 (ch : aux_sym_8136) (aux_sym_1524 : auxDef_11238) (hc : aux_sym_8163) (co : AuxNs2224) (fr : auxDef_12162) (aux_sym_10648 : AuxNs6120) : auxDef_10560 := fun D => by
  refine ⟨fun g a x hx y t => ⟨fun z => ?_, aux_eq_lem_16433 ch aux_sym_1524 hx a t, ?_⟩,
    fun g a => ⟨aux_lem_2217 a, fun y hy => ⟨a.2 y hy, by rw [L.eq_of_matrix_lem_759, sub_self, mulVec_zero]⟩⟩,
    fun γ h => ⟨⟨isUnit_det_of_right_inverse (aux_eq_lem_10532 γ).1, aux_eq_lem_13218 h⟩, fun y hy => h.2.subset ⟨y, hy, rfl⟩⟩,
    fun x hx y hy ne => ?_, ?_⟩
  · have := aux_eq_lem_16433 ch aux_sym_1524 hx a t g⁻¹
    rw [z, mul_zero, nonsing_inv_mul _ a.1, eq_of_complex_lem_1033, one_mul, aux_eq_lem_16056 (by rw [(aux_sym_7565 ch aux_sym_1524 hx).2.2, aux_eq_lem_9013 aux_sym_4150]), det_one] at this
    exact one_ne_zero this
  · have k := congrArg conjTranspose (congrArg transpose (congrArg transpose
      (L.aux_sym_10576.aux_sym_9261 a.2 (mul_nonsing_inv g a.1))))
    rw [transpose_transpose, transpose_transpose, conjTranspose_mul, conjTranspose_mul, complex_eq_lem_80] at k
    rw [← norm_eq_lem_96 ch aux_sym_1524 hx a t, eq_of_complex_lem_149, aux_sym_6806, inv_eq_left_inv (B := aux_sym_92 D g) (by
      rw [aux_sym_92, mul_assoc, mul_assoc]
      exact (congrArg _ k).trans (nonsing_inv_mul _ aux_sym_5271))]
  · have k := aux_decl_255 ch aux_sym_1524 hx hy
    have p := mul_pos (aux_lt_lem_909 ch aux_sym_1524 hx) (aux_lt_lem_909 ch aux_sym_1524 hy)
    rw [← k] at p ⊢
    exact mul_lt_of_lt_one_left (pos_of_mul_pos_right p (norm_nonneg _))
      (aux_lt_lem_1301 (D := aux_sym_8370 hx) hc co fr aux_sym_10648 ((aux_eq_lem_1843 hx).ge hy) ne.symm)
  obtain ⟨C₁, h₁⟩ := size ((aux_lem_15938 (D := D) hc co).map aux_lem_23687 fun _ => rfl) fun y => aux_lem_6142 ch aux_sym_1524 y.2
  obtain ⟨C₂, h₂⟩ := low (D.aux_sym_68 D.y₀)
  obtain ⟨C₃, h₃⟩ := ((aux_lem_15938 (D := D) hc co).map continuous_norm fun _ => rfl).le
  obtain ⟨C₄, h₄⟩ := aux_decl_373 (D := D)
  obtain ⟨C, b₁, b₂, b₃, b₄⟩ : ∃ C, C₁ ≤ C ∧ C₂ ≤ C ∧ C₃ ≤ C ∧ C₄ ≤ C := ⟨max (max C₁ C₂) (max C₃ C₄), by simp⟩
  refine ⟨C, 2 * D.n, fun y hy => ⟨aux_lt_lem_909 ch aux_sym_1524 hy, ?_, (aux_lem_5700 y ▸ h₁ ⟨y, hy⟩ :).trans b₁, ?_, (h₃ ⟨y, hy⟩).trans b₃⟩,
    fun g a i j => (h₄ g a.1 i j).imp (·.trans (by gcongr)) (·.trans (by gcongr))⟩
  · rcases eq_or_ne y D.y₀ with rfl | ne
    · have := det_norm_eq_lem_6 (D := D) ch aux_sym_1524 aux_sym_4150
      rw [aux_eq_lem_16056 (by rw [aux_eq_lem_9013 aux_sym_4150, aux_eq_lem_9013 aux_sym_4150]), det_one, norm_one, mul_one] at this
      exact this.le
    · exact (aux_lt_lem_1301 hc co fr aux_sym_10648 hy ne).le
  · refine ((det_norm_eq_lem_6 ch aux_sym_1524 hy).symm.trans (mul_comm _ _)).trans_le
      (mul_le_mul_of_nonneg_right ((h₂ y).trans (by gcongr)) (norm_nonneg _))

end aux_sym_6671.aux_sym_10665.P
