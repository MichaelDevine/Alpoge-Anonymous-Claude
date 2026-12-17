import Proofs.Matrix.MatrixDetTraceEq43

set_option autoImplicit false
noncomputable section
namespace aux_sym_2281.MatrixTraceNs6
open Matrix AuxNs383 aux_sym_2281.B
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_5808 aux_sym_822 aux_sym_4713 aux_sym_2941 AuxNs382 aux_sym_1764)
open aux_sym_6671 (MatrixSumStruct ad aux_sym_9261 aux_sym_8060 aux_sym_94)

lemma aux_decl_194 {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
    {E : Set (X × V)} (cl : IsClosed E) (aux_sym_10448 : ∀ x v (s : ℝ), (x, v) ∈ E → (x, s • v) ∈ E) {x₀ : X}
    (h : ∀ v, (x₀, v) ∈ E → v = 0) : ∀ᶠ x in nhds x₀, ∀ v, (x, v) ∈ E → v = 0 :=
  ((isCompact_sphere (0 : V) 1).eventually_forall_of_forall_eventually (x₀ := x₀) (P := fun x v => (x, v) ∉ E)
    fun v aux_sym_6589 => cl.isOpen_compl.mem_nhds fun e => Metric.ne_of_mem_sphere aux_sym_6589 one_ne_zero (h v e)).mono
      fun x hx v e => by_contra fun v0 =>
        hx _ (mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) v0)) (aux_sym_10448 x v _ e)

section
variable {κ : Type} [Fintype κ] [DecidableEq κ]

open scoped MatrixOrder in
lemma aux_sym_5927 {S Z : Matrix κ κ ℝ} (p : S.PosDef) (s : Zᵀ * S = S * Z) (t : (Z * Z).trace = 0) : Z = 0 := by
  obtain ⟨y, hy, rfl⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp p.isStrictlyPositive
  obtain ⟨v, a, b⟩ := isUnit_iff_exists.1 hy
  have c : vᵀ * yᵀ = 1 := by rw [← transpose_mul, a, transpose_one]
  change Zᵀ * (yᵀ * y) = yᵀ * y * Z at s
  have e : (y * Z * v)ᴴ = y * Z * v :=
    calc (y * Z * v)ᴴ = vᵀ * (Zᵀ * (yᵀ * y)) * v := by
          rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul]
          simp only [mul_assoc, a, mul_one]
      _ = _ := by rw [s, ← mul_assoc, ← mul_assoc, c, one_mul]
  have z : y * Z * v = 0 := trace_conjTranspose_mul_self_eq_zero_iff.1 (by
    rw [e, show y * Z * v * (y * Z * v) = y * (Z * (v * y) * Z) * v by simp only [mul_assoc], trace_mul_cycle, b,
      one_mul, mul_one, t])
  calc Z = v * y * Z * (v * y) := by rw [b, one_mul, mul_one]
    _ = v * (y * Z * v) * y := by simp only [mul_assoc]
    _ = 0 := by rw [z, mul_zero, zero_mul]

def aux_sym_1028 (Y A : Matrix κ κ ℝ) : Matrix κ κ ℝ := Y * A - A * Y
def aux_sym_376 (Y Z A : Matrix κ κ ℝ) : Matrix κ κ ℝ := Y * Z * A - A * (Y * Z) + (3 : ℝ) • (Y * A * Z - Z * A * Y)

lemma eq_of_matrix_lem_674 (Y A : Matrix κ κ ℝ) : aux_sym_376 Y (Y * Y + 1) A = aux_sym_1028 Y (aux_sym_1028 Y (aux_sym_1028 Y A)) + (4 : ℝ) • aux_sym_1028 Y A := by
  simp only [aux_sym_376, aux_sym_1028, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, mul_one, one_mul]
  module

lemma aux_lem_15725 (Y Z A : Matrix κ κ ℝ) (s : ℝ) : aux_sym_376 Y (s • Z) A = s • aux_sym_376 Y Z A := by
  simp only [aux_sym_376, Matrix.mul_smul, Matrix.smul_mul]
  module

lemma eq_of_matrix_lem_80 {Y Z A : Matrix κ κ ℝ} (h : Y * Y = -1) (c : Y * Z = Z * Y) (e : aux_sym_376 Y Z A = 0) :
    Y * Z * A = A * (Y * Z) := by
  have e1 : Y * (Y * Z * A - A * (Y * Z)) * Y = Y * A * Z - Z * A * Y :=
    calc _ = Y * Y * Z * A * Y - Y * A * Y * (Z * Y) := by noncomm_ring
      _ = Y * Y * Z * A * Y - Y * A * (Y * Y) * Z := by rw [← c]; noncomm_ring
      _ = _ := by rw [h]; noncomm_ring
  have e2 : Y * (Y * A * Z - Z * A * Y) * Y = Y * Z * A - A * (Y * Z) :=
    calc _ = Y * Y * A * (Z * Y) - Y * Z * A * (Y * Y) := by noncomm_ring
      _ = _ := by rw [h, ← c]; noncomm_ring
  have aux_sym_7858 := congrArg (fun M => Y * M * Y) e
  simp only [aux_sym_376, mul_zero, zero_mul] at e aux_sym_7858
  rw [mul_add, add_mul, e1, Matrix.mul_smul, Matrix.smul_mul, e2] at aux_sym_7858
  refine sub_eq_zero.1 ?_
  generalize Y * Z * A - A * (Y * Z) = a at *
  generalize Y * A * Z - Z * A * Y = b at *
  calc a = (1 / 8 : ℝ) • ((3 : ℝ) • (b + (3 : ℝ) • a) - (a + (3 : ℝ) • b)) := by module
    _ = 0 := by rw [e, aux_sym_7858, smul_zero, sub_zero, smul_zero]

theorem aux_sym_64 {X : Type} [TopologicalSpace X] [PreconnectedSpace X] {Y : X → Matrix κ κ ℝ} (aux_sym_2906 : Continuous Y)
    {W : Matrix κ κ ℝ} (aux_sym_3055 : Wᵀ = -W) (aux_sym_2416 : IsUnit W) (sp : ∀ x, (Y x)ᵀ * W + W * Y x = 0) (𝒜 : Set (Matrix κ κ ℝ))
    (mem : ∀ x, Y x ∈ 𝒜) (aux_sym_1134 : ∀ x, ∀ A ∈ 𝒜, aux_sym_1028 (Y x) (aux_sym_1028 (Y x) (aux_sym_1028 (Y x) A)) + (4 : ℝ) • aux_sym_1028 (Y x) A = 0)
    (tr : ∀ C, (∀ A ∈ 𝒜, C * A = A * C) → ∀ x y, (C * Y x).trace = (C * Y y).trace)
    {x₁ : X} (h1 : Y x₁ * Y x₁ = -1) (h2 : (-(W * Y x₁)).PosDef) (x : X) :
    Y x * Y x = -1 ∧ (-(W * Y x)).PosDef := by
  have h_step_34343 : ∀ x, (Y x)ᵀ * W = -(W * Y x) := fun x => eq_neg_of_add_eq_zero_left (sp x)
  have aux_sym_4960 : ∀ x, (-(W * Y x))ᵀ = -(W * Y x) := fun x => by
    rw [transpose_neg, transpose_mul, aux_sym_3055, mul_neg, neg_neg, h_step_34343]
  have un : ∀ x, Y x * Y x = -1 → IsUnit (Y x) := fun x h =>
    isUnit_iff_exists.2 ⟨-Y x, by rw [mul_neg, h, neg_neg], by rw [neg_mul, h, neg_neg]⟩
  have pd : ∀ x, Y x * Y x = -1 → (∀ v, 0 ≤ v ⬝ᵥ (-(W * Y x)) *ᵥ v) → (-(W * Y x)).PosDef := fun x h p =>
    (PosSemidef.of_dotProduct_mulVec_nonneg (aux_sym_4960 x) p).posDef_iff_isUnit.2 (aux_sym_2416.mul (un x h)).neg
  have cS : Continuous fun x => -(W * Y x) := (continuous_const.matrix_mul aux_sym_2906).neg
  have k : IsClopen ({x | Y x * Y x = -1} ∩ ⋂ v, {x | 0 ≤ v ⬝ᵥ (-(W * Y x)) *ᵥ v}) := by
    refine ⟨(isClosed_eq (aux_sym_2906.matrix_mul aux_sym_2906) continuous_const).inter (isClosed_iInter fun v => isClosed_le
      continuous_const (continuous_const.dotProduct (cS.matrix_mulVec continuous_const))),
      isOpen_iff_mem_nhds.2 fun x₀ ⟨a, b⟩ => ?_⟩
    have a : Y x₀ * Y x₀ = -1 := a
    have p := pd x₀ a (Set.mem_iInter.1 b)
    have c1 : Continuous fun q : X × (κ → κ → ℝ) => Y q.1 := aux_sym_2906.comp continuous_fst
    have c2 : Continuous fun q : X × (κ → κ → ℝ) => of q.2 := continuous_snd
    have aux_sym_10280 := aux_decl_194 (V := κ → ℝ) (E := {q | q.2 ⬝ᵥ (-(W * Y q.1)) *ᵥ q.2 ≤ 0})
      (isClosed_le (continuous_snd.dotProduct ((cS.comp continuous_fst).matrix_mulVec continuous_snd)) continuous_const)
      (fun x v s h => by
        change (s • v) ⬝ᵥ (-(W * Y x)) *ᵥ (s • v) ≤ 0
        rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_smul, smul_eq_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) h) (x₀ := x₀)
      fun v h => by_contra fun v0 => (p.dotProduct_mulVec_pos v0).not_ge h
    have E2 := aux_decl_194 (V := κ → κ → ℝ) (E := ((⋂ A ∈ 𝒜, {q | aux_sym_376 (Y q.1) (of q.2) A = 0}) ∩
        {q | Y q.1 * of q.2 = of q.2 * Y q.1}) ∩ ({q | (of q.2)ᵀ * W = W * of q.2} ∩
        ⋂ C ∈ {C | ∀ A ∈ 𝒜, C * A = A * C}, {q | (C * of q.2 * adjugate (Y q.1 + Y x₀)).trace = 0}))
      (((isClosed_biInter fun A _ => isClosed_eq ((((c1.matrix_mul c2).matrix_mul continuous_const).sub
          (continuous_const.matrix_mul (c1.matrix_mul c2))).add ((((c1.matrix_mul continuous_const).matrix_mul c2).sub
          ((c2.matrix_mul continuous_const).matrix_mul c1)).const_smul (3 : ℝ))) continuous_const).inter
        (isClosed_eq (c1.matrix_mul c2) (c2.matrix_mul c1))).inter
        ((isClosed_eq (c2.matrix_transpose.matrix_mul continuous_const) (continuous_const.matrix_mul c2)).inter
        (isClosed_biInter fun C _ => isClosed_eq ((continuous_const.matrix_mul c2).matrix_mul
          (c1.add continuous_const).matrix_adjugate).matrix_trace continuous_const)))
      (fun x v s ⟨⟨aux_sym_7635, aux_sym_4725⟩, aux_sym_5959, aux_sym_6145⟩ => by
        simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_setOf_eq, ← smul_of] at aux_sym_7635 aux_sym_4725 aux_sym_5959 aux_sym_6145 ⊢
        refine ⟨⟨fun A h => by rw [aux_lem_15725, aux_sym_7635 A h, smul_zero], by rw [Matrix.mul_smul, Matrix.smul_mul, aux_sym_4725]⟩,
          by rw [transpose_smul, Matrix.mul_smul, Matrix.smul_mul, aux_sym_5959], fun C h => ?_⟩
        rw [Matrix.mul_smul, Matrix.smul_mul, trace_smul, aux_sym_6145 C h, smul_zero]) (x₀ := x₀)
      fun v ⟨⟨aux_sym_7635, aux_sym_4725⟩, aux_sym_5959, aux_sym_6145⟩ => by
        simp only [Set.mem_iInter, Set.mem_setOf_eq] at aux_sym_7635 aux_sym_4725 aux_sym_5959 aux_sym_6145
        change of v = 0
        generalize of v = Z at *
        refine aux_sym_5927 p (by rw [mul_neg, ← mul_assoc, aux_sym_5959, mul_assoc, ← aux_sym_4725, neg_mul, mul_assoc]) ?_
        have := aux_sym_6145 ((Y x₀ + Y x₀) * Z) fun A h => by rw [add_mul, add_mul, mul_add, eq_of_matrix_lem_80 a aux_sym_4725 (aux_sym_7635 A h)]
        rw [mul_assoc (Y x₀ + Y x₀), trace_mul_cycle, adjugate_mul, Matrix.smul_mul, one_mul, trace_smul, smul_eq_mul,
          ← two_smul ℝ, det_smul] at this
        exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero (pow_ne_zero _ two_ne_zero)
          ((isUnit_iff_isUnit_det _).1 (un x₀ a)).ne_zero)
    filter_upwards [aux_sym_10280, E2] with x e1 e2
    refine ⟨eq_neg_of_add_eq_zero_left (e2 (of.symm (Y x * Y x + 1)) ?_), Set.mem_iInter.2 fun v => ?_⟩
    · simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_setOf_eq, Equiv.apply_symm_apply]
      refine ⟨⟨fun A h => by rw [eq_of_matrix_lem_674, aux_sym_1134 x A h], by noncomm_ring⟩, ?_, fun C h => ?_⟩
      · rw [transpose_add, transpose_mul, transpose_one, add_mul, mul_assoc, h_step_34343, mul_neg, ← mul_assoc, h_step_34343]
        noncomm_ring
      · have c : C * (Y x + Y x₀) = (Y x + Y x₀) * C := by rw [mul_add, add_mul, h _ (mem x), h _ (mem x₀)]
        have z : Y x * Y x + 1 = Y x * (Y x + Y x₀) - (Y x + Y x₀) * Y x₀ := by rw [add_mul, a]; noncomm_ring
        rw [z]
        generalize Y x + Y x₀ = G at *
        rw [mul_sub, sub_mul, trace_sub, ← mul_assoc C G, c, mul_assoc G, trace_mul_cycle G, adjugate_mul, ← mul_assoc C,
          mul_assoc _ G, mul_adjugate, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul, trace_smul, trace_smul,
          tr C h x x₀, sub_self]
    · change 0 ≤ v ⬝ᵥ (-(W * Y x)) *ᵥ v
      rcases le_total 0 (v ⬝ᵥ (-(W * Y x)) *ᵥ v) with h | h
      · exact h
      · rw [e1 v h, zero_dotProduct]
  have := (k.eq_univ ⟨x₁, h1, Set.mem_iInter.2 fun v => h2.posSemidef.dotProduct_mulVec_nonneg v⟩).ge (Set.mem_univ x)
  exact ⟨this.1, pd x this.1 (Set.mem_iInter.1 this.2)⟩
end

variable {g n m : ℕ} {L : MatrixSumStruct n} {J₀ : Fin n → ℝ}

lemma aux_lem_10087 {Y : AuxNs196 g ℝ} (h1 : Y * Y = -1) (h : (-(J (Fin g) ℝ * Y)).PosDef) : ∃ τ ∈ aux_sym_5808 g, aux_sym_822 τ = Y := by
  obtain ⟨p, q, r, s, rfl⟩ : ∃ p q r s, Y = fromBlocks p q r s := ⟨_, _, _, _, (fromBlocks_toBlocks Y).symm⟩
  rw [show -(J (Fin g) ℝ * fromBlocks p q r s) = fromBlocks r s (-p) (-q) by
    simp [J, fromBlocks_multiply, fromBlocks_neg]] at h
  have pr : r.PosDef := h.submatrix Sum.inl_injective
  have aux_sym_4960 : (fromBlocks r s (-p) (-q))ᵀ = fromBlocks r s (-p) (-q) := h.1
  rw [fromBlocks_transpose, fromBlocks_inj] at aux_sym_4960
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg, fromBlocks_inj, neg_zero] at h1
  obtain ⟨a, -, b, -⟩ := h1
  obtain ⟨sr, rfl, -⟩ := aux_sym_4960
  have u := (isUnit_iff_isUnit_det _).1 pr.isUnit
  have b' : r * p = pᵀ * r := by rw [transpose_neg, neg_mul, add_neg_eq_zero] at b; exact b
  have s1 : (r⁻¹)ᵀ = r⁻¹ := by rw [transpose_nonsing_inv, sr]
  have e1 : r * (p * r⁻¹) = pᵀ := by rw [← mul_assoc, b', mul_nonsing_inv_cancel_right _ _ u]
  have s2 : (p * r⁻¹)ᵀ = p * r⁻¹ := by rw [transpose_mul, s1, ← e1, nonsing_inv_mul_cancel_left _ _ u]
  refine ⟨of fun i j => ⟨(p * r⁻¹) i j, r⁻¹ i j⟩, ⟨IsSymm.ext fun i j =>
    Complex.ext (congrFun (congrFun s2 i) j) (congrFun (congrFun s1 i) j), pr.inv⟩, ?_⟩
  change fromBlocks (p * r⁻¹ * r⁻¹⁻¹) (-(r⁻¹ + p * r⁻¹ * r⁻¹⁻¹ * (p * r⁻¹))) r⁻¹⁻¹ (-(r⁻¹⁻¹ * (p * r⁻¹))) = _
  rw [nonsing_inv_nonsing_inv _ u, nonsing_inv_mul_cancel_right _ _ u, e1, transpose_neg, ← mul_assoc,
    eq_sub_of_add_eq a, sub_mul, neg_mul, one_mul, mul_nonsing_inv_cancel_right _ _ u]
  congr 1; abel

lemma aux_lem_1435 (h : J₀ ∈ aux_sym_8060 L) (φ : (Fin n → ℝ) →ₗ[ℝ] ℝ) (e : ∀ x y, φ (ad L ℝ x *ᵥ y) = 0) (u : Fin n → ℝ) :
    φ u = 0 := by
  obtain ⟨v, aux_sym_6589⟩ : ∃ v, ∀ u, φ u = u ⬝ᵥ aux_sym_9261 L ℝ *ᵥ v := ⟨(aux_sym_9261 L ℝ)⁻¹ *ᵥ fun i => φ (Pi.single i 1), fun u => by
    rw [mulVec_mulVec, mul_nonsing_inv _ (det_ne_zero_lem_7 h).isUnit, one_mulVec]
    conv_lhs => rw [pi_eq_sum_univ' u, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _⟩
  have : v = 0 := aux_eq_zero_lem_300 h (aux_lem_10768 fun w y => congrArg _ (by
    rw [aux_eq_lem_10312, zero_mulVec, neg_eq_zero]
    refine eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_7 (R := ℝ) h) (dotProduct_self_eq_zero.1 ?_)
    generalize hx : aux_sym_9261 L ℝ *ᵥ ad L ℝ y *ᵥ v = x
    conv_lhs => rw [dotProduct_comm]; congr; rfl; rw [← hx]
    have := e x y
    rw [aux_sym_6589, trace_eq_lem_82, aux_eq_lem_5927, sub_mul, trace_sub, trace_mul_cycle (ad L ℝ y), trace_mul_cycle (ad L ℝ v)] at this
    rw [trace_eq_lem_82, aux_eq_lem_5927, mul_sub, trace_sub, ← mul_assoc, ← mul_assoc]
    exact this))
  rw [aux_sym_6589, this, mulVec_zero, dotProduct_zero]

theorem aux_sym_1139 (l1 : AuxNs382) (aux_sym_3490 : aux_sym_1764) : auxDef_3747 := by
  intro g n m L J₀ c h x hx
  haveI : PreconnectedSpace (aux_sym_94 L J₀) := Subtype.preconnectedSpace isPreconnected_connectedComponentIn
  obtain ⟨𝔰, s1, s2⟩ := (aux_sym_3490 g).2.1
  obtain ⟨aux_sym_7167, -, aux_sym_4350, -⟩ := (l1 g).1 _ c.mem
  rw [aux_sym_9078.aux_sym_9137] at aux_sym_4350
  rw [(aux_lem_16505 c l1).2] at aux_sym_7167 aux_sym_4350
  obtain ⟨aux_sym_5336, aux_sym_5555⟩ := aux_sym_64 (X := aux_sym_94 L J₀) (Y := fun x => c.aux_sym_180 x.1)
    ((((aux_sym_3178 ℝ c).continuous_of_finiteDimensional.const_smul (2 : ℝ)).add continuous_const).comp continuous_subtype_val)
    (J_transpose _ _) (isUnit_iff_exists.2 ⟨-J (Fin g) ℝ, by rw [mul_neg, J_squared, neg_neg],
      by rw [neg_mul, J_squared, neg_neg]⟩)
    (fun x => (s2 _).1 (Submodule.span_mono (Set.image_mono fun A a => (s1 A).2 (aux_lem_26047 c aux_sym_3490 A a)) (aux_mem_lem_1796 c x.1)))
    (aux_sym_4713 c.aux_sym_260) (fun x => aux_mem_lem_1796 c x.1) (fun x A a => by
      obtain ⟨y, w, rfl⟩ := (aux_lem_33201 c A).1 a
      have aux_sym_1945 := (connectedComponentIn_subset _ _ x.2).1
      have b : ∀ (s : ℝ) y, aux_sym_1028 (c.aux_sym_180 x.1) (s • aux_sym_3178 ℝ c y) = (s * 2) • aux_sym_3178 ℝ c (ad L ℝ x.1 *ᵥ y) := fun s y => by
        rw [aux_sym_1028, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, aux_eq_lem_9753, smul_smul]
      rw [show aux_sym_1028 (c.aux_sym_180 x.1) (aux_sym_3178 ℝ c y + aux_sym_10856 ℝ c w) = _ from aux_lem_15014 c x.1 y w, b, b, mulVec_mulVec, mulVec_mulVec,
        ← pow_three' (ad L ℝ x.1), aux_sym_1945, neg_mulVec, map_neg]
      module) (fun C hC x y => by
      have cm : ∀ u, C * aux_sym_3178 ℝ c u = aux_sym_3178 ℝ c u * C := fun u => hC _ ((aux_lem_33201 c _).2 ⟨u, 0, by rw [map_zero, add_zero]⟩)
      have : ∀ u, (C * aux_sym_3178 ℝ c u).trace = 0 :=
        aux_lem_1435 h (traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulLeft ℝ C ∘ₗ aux_sym_3178 ℝ c) fun x y => by
          change (C * aux_sym_3178 ℝ c _).trace = 0
          rw [aux_eq_lem_9621, mul_sub, trace_sub, ← mul_assoc, ← mul_assoc, trace_mul_cycle C (aux_sym_3178 ℝ c y), cm x, sub_self]
      simp only [aux_eq_lem_5116, mul_add, trace_add, Matrix.mul_smul, trace_smul, this])
    (x₁ := ⟨J₀, mem_connectedComponentIn h⟩) aux_sym_7167 aux_sym_4350 ⟨x, hx⟩
  obtain ⟨τ, t1, t2⟩ := aux_lem_10087 aux_sym_5336 aux_sym_5555
  exact ⟨τ, aux_lem_25057 c l1 t1 t2⟩

end aux_sym_2281.MatrixTraceNs6
