import Proofs.Derivation.DerivationMvpolyMatrixDefs4
import Proofs.Matrix.MatrixTraceSubmoduleEqZero4
import Proofs.Matrix.MatrixDetLinearMapEq20

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_7961.aux_sym_8303
open Matrix Complex Filter Topology aux_sym_6671.L
open AuxNs6498 (AuxNs38 Frame)

theorem aux_sym_111 {F : Type} [Field F] {n : ℕ} {p : aux_sym_5046 n F} (h : p * p = p) :
    ∃ (A : Matrix (Fin p.rank) (Fin n) F) (B : Matrix (Fin n) (Fin p.rank) F), A * B = 1 ∧ B * A = p := by
  let V := LinearMap.range p.mulVecLin
  let b : Module.Basis (Fin p.rank) F V := Module.finBasis F V
  refine ⟨LinearMap.toMatrix (Pi.basisFun F _) b p.mulVecLin.rangeRestrict,
    LinearMap.toMatrix b (Pi.basisFun F _) V.subtype, ?_, ?_⟩
  · rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_id b]
    congr 1
    refine LinearMap.ext fun ⟨_, x, rfl⟩ => Subtype.ext ?_
    show p *ᵥ p *ᵥ x = p *ᵥ x
    rw [mulVec_mulVec, h]
  · rw [← LinearMap.toMatrix_comp]; ext i j; simp
theorem aux_sym_7941 {F : Type} [Field F] {n : ℕ} {p : aux_sym_5046 n F} (h : p * p = p) : p.trace = p.rank := by
  obtain ⟨A, B, a, b⟩ := aux_sym_111 h
  exact (congrArg trace b).symm.trans (by rw [trace_mul_comm, a]; simp)
variable {D : AuxStruct54}
theorem aux_sym_3752 (x : aux_sym_3583 D.n ℂ) : (ad D.L ℂ x)ᵀ * aux_sym_9261 D.L ℂ = -(aux_sym_9261 D.L ℂ * ad D.L ℂ x) := aux_lem_10768 fun u v => by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, aux_eq_lem_8861, neg_mulVec, dotProduct_neg, mulVec_mulVec]
theorem aux_sym_1558 (x : aux_sym_3583 D.n ℂ) : (ad D.L ℂ x).trace = 0 := by
  have u := (det_ne_zero_lem_7 (R := ℂ) D.mem).isUnit
  have := congrArg (fun M => trace (M * (aux_sym_9261 D.L ℂ)⁻¹)) (aux_sym_3752 x)
  simp only [mul_nonsing_inv_cancel_right _ _ u, trace_transpose, neg_mul, trace_neg] at this
  rw [trace_mul_comm, nonsing_inv_mul_cancel_left _ _ u] at this
  linear_combination this / 2
theorem trace_eq_lem_43 (D : AuxStruct54) : (D.aux_sym_68 D.y₀).rank = aux_sym_3558 D.L D.y₀ ∧ (D.pm D.y₀).trace = (D.aux_sym_68 D.y₀).rank := by
  have t := aux_sym_7941 (aux_sym_298.aux_sym_9507.aux_eq_lem_1629 (D := D) D.mem)
  have z : (D.aux_sym_905 D.y₀).trace = 0 := aux_sym_1558 _
  have c := D.mem.1
  have q : -ad D.L ℝ D.y₀ * ad D.L ℝ D.y₀ * ad D.L ℝ D.y₀ = ad D.L ℝ D.y₀ := by rw [neg_mul, neg_mul, ← pow_three', c, neg_neg]
  have r : (-ad D.L ℝ D.y₀ * ad D.L ℝ D.y₀).rank = (ad D.L ℝ D.y₀).rank :=
    (rank_mul_le_right _ _).antisymm ((congrArg rank q).ge.trans (rank_mul_le_left _ _))
  have s := aux_sym_7941 (p := -ad D.L ℝ D.y₀ * ad D.L ℝ D.y₀) (by rw [← mul_assoc, mul_neg, q])
  have s' : (D.aux_sym_905 D.y₀ ^ 2).trace = -((ad D.L ℝ D.y₀).rank : ℂ) := by
    rw [r, neg_mul, trace_neg, neg_eq_iff_eq_neg] at s
    rw [AuxStruct54.aux_sym_905, aux_sym_298.aux_sym_9507.aux_eq_lem_5369, ← map_pow, sq, ← ofReal_natCast, ← ofReal_neg, ← s]
    simp [trace, Matrix.mul_apply]
  have p : (D.aux_sym_68 D.y₀).trace = 2⁻¹ * ((ad D.L ℝ D.y₀).rank : ℂ) := by
    rw [AuxStruct54.aux_sym_68, trace_neg, trace_smul, trace_add, trace_smul, z, s']; simp
  refine ⟨?_, by rw [← t, p, AuxStruct54.pm, trace_smul, trace_sub, trace_smul, z, s']; simp⟩
  have : ((ad D.L ℝ D.y₀).rank : ℂ) = (2 * (D.aux_sym_68 D.y₀).rank : ℕ) := by push_cast; rw [← t, p]; ring
  rw [aux_sym_3558, Nat.cast_injective this]; omega
theorem aux_sym_5619 {e : aux_sym_5046 D.n ℝ} (aux_sym_1889 : aux_sym_2962.submoduleDef_111 D e) (v : aux_sym_3583 D.n ℂ) (h : ad D.L ℂ v * D.aux_sym_905 D.y₀ = 0) : e.map ofReal *ᵥ v = 0 := by
  have c := complex_eq_lem_155 D.mem
  refine aux_sym_2962.AuxNs4467.aux_sym_407 aux_sym_1889 aux_sym_2962.AuxNs4467.aux_mem_lem_1004 one_ne_zero (W := {v | ad D.L ℂ v * ad D.L ℂ (aux_sym_135 D.y₀) = 0}) (fun Z w m => ?_) (fun w m => ?_) v h
  · have m : ad D.L ℂ w * ad D.L ℂ (aux_sym_135 D.y₀) = 0 := m
    have k : ad D.L ℂ (aux_sym_135 D.y₀) *ᵥ (aux_sym_135 Z + ad D.L ℂ (aux_sym_135 D.y₀) *ᵥ ad D.L ℂ (aux_sym_135 D.y₀) *ᵥ aux_sym_135 Z) = 0 := by
      rw [mulVec_add, aux_sym_298.aux_sym_9507.aux_sym_8728 D.mem, add_neg_cancel]
    have e : ad D.L ℂ (aux_sym_135 Z) *ᵥ w = ad D.L ℂ (aux_sym_135 Z + ad D.L ℂ (aux_sym_135 D.y₀) *ᵥ ad D.L ℂ (aux_sym_135 D.y₀) *ᵥ aux_sym_135 Z) *ᵥ w := by
      rw [aux_sym_5935, add_mulVec, aux_eq_lem_10312 (_ *ᵥ _) w, mulVec_mulVec, m]; simp
    replace k := congrArg (ad D.L ℂ) k
    rw [aux_eq_lem_5927, aux_eq_zero_lem_1359, sub_eq_zero] at k
    show _ * _ = 0
    rw [e, aux_eq_lem_5927, sub_mul, mul_assoc, m, mul_assoc, ← k, ← mul_assoc, m]; simp
  · have m : ad D.L ℂ w * ad D.L ℂ (aux_sym_135 D.y₀) = 0 := m
    have m' : ad D.L ℂ (aux_sym_135 D.y₀) * ad D.L ℂ w = 0 := by
      have := congrArg (·ᵀ * aux_sym_9261 D.L ℂ) m
      simp only [transpose_mul, mul_assoc, aux_sym_3752, mul_neg, transpose_zero, zero_mul] at this
      rw [← mul_assoc, aux_sym_3752, neg_mul, neg_neg, mul_assoc] at this
      exact ((isUnit_iff_isUnit_det _).2 (det_ne_zero_lem_7 (R := ℂ) D.mem).isUnit).mul_right_eq_zero.1 this
    have : ad D.L ℂ (aux_sym_135 D.y₀) *ᵥ w = 0 := aux_eq_zero_lem_300 D.mem (by rw [aux_eq_lem_5927, m, m', sub_zero])
    simp [this]

theorem aux_sym_216 (s0 : detTraceComplexDef_3) (sq : auxDef_13993) {N : ℕ} {A : Matrix (Fin N) (Fin D.n) ℂ} {B : Matrix (Fin D.n) (Fin N) ℂ} (aux_sym_1303 : A * B = 1)
    (l : ∀ x, B * A * ad D.L ℂ x = ad D.L ℂ ((B * A) *ᵥ x) ∧ ad D.L ℂ x * (B * A) = ad D.L ℂ ((B * A) *ᵥ x))
    (kl : (B * A)ᵀ * aux_sym_9261 D.L ℂ = aux_sym_9261 D.L ℂ * (B * A)) (aux_sym_5653 : ∀ x, aux_sym_2312 D x ↔ (B * A) *ᵥ x = 0)
    (id : ∀ v, ad D.L ℂ v * D.aux_sym_905 D.y₀ = 0 → (B * A) *ᵥ v = 0) (aux_sym_5223 : (B * A) *ᵥ aux_sym_135 D.y₀ = aux_sym_135 D.y₀) :
    ∃ (s : AuxNs38) (l : ℕ) (H : aux_sym_7836.AuxNs4060 s.N l), ∃ ν 𝒬 E₀, AuxStruct242 s H ν 𝒬 ∧ aux_sym_5171 D s E₀ := by
  let c : Fin N → aux_sym_5046 N ℂ := fun i => A * ad D.L ℂ (B *ᵥ Pi.single i 1) * B
  have ae : A * (B * A) = A := by rw [← Matrix.mul_assoc, aux_sym_1303, Matrix.one_mul]
  have aux_sym_8738 : B * A * B = B := by rw [Matrix.mul_assoc, aux_sym_1303, Matrix.mul_one]
  have hc : ∀ x, aux_decl_296 c x = A * ad D.L ℂ (B *ᵥ x) * B := fun x => by
    have : B *ᵥ x = ∑ i, x i • B *ᵥ Pi.single i 1 := by
      ext j; simp [mulVec, dotProduct, mul_comm, Finset.sum_apply]
    rw [this, sum_eq_of_finset_lem_161, Matrix.mul_sum, Matrix.sum_mul]; simp only [aux_sym_8511, Matrix.mul_smul, Matrix.smul_mul]; rfl
  have aux_sym_5336 : ∀ x, A * ad D.L ℂ x * B * A = A * ad D.L ℂ x := fun x => by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, (l x).2, ← (l x).1, ← Matrix.mul_assoc, ae]
  have aux_sym_5555 : ∀ x, aux_decl_296 c (A *ᵥ x) = A * ad D.L ℂ x * B := fun x => by rw [hc, mulVec_mulVec, ← (l x).1, ← Matrix.mul_assoc, ae]
  have aux_sym_3657 : ∀ x (M : aux_sym_5046 D.n ℂ), A * ad D.L ℂ x * B * (A * M * B) = A * (ad D.L ℂ x * M) * B := fun x M => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, aux_sym_5336, Matrix.mul_assoc A]
  have en : ∀ i k j, c i k j = (A *ᵥ ad D.L ℂ (B *ᵥ Pi.single i 1) *ᵥ B *ᵥ Pi.single j 1) k := fun i k j => by
    rw [mulVec_mulVec, mulVec_mulVec, mulVec_single_one]; rfl
  have aux_sym_9766 : ad D.L ℂ (-I • aux_sym_135 D.y₀) = -I • D.aux_sym_905 D.y₀ := aux_sym_8511 _ _
  have aux_sym_1945 : aux_decl_296 c (A *ᵥ (-I • aux_sym_135 D.y₀)) ^ 3 = aux_decl_296 c (A *ᵥ (-I • aux_sym_135 D.y₀)) := by
    rw [aux_sym_5555, pow_three, aux_sym_3657, aux_sym_3657, ← pow_three, aux_sym_9766, smul_pow, AuxStruct54.aux_sym_905, complex_eq_lem_155 D.mem]
    congr 2; rw [smul_neg, ← neg_smul]; congr 1; rw [pow_three]; linear_combination I * I_mul_I
  obtain ⟨r, H, ν, g, st, aux_sym_9835, aux_sym_8265, aux_sym_1573⟩ := s0 N c (A *ᵥ (-I • aux_sym_135 D.y₀))
    ⟨fun i j k => by rw [en, en, aux_eq_lem_10312, mulVec_neg]; rfl, fun i j => by
      rw [show ∑ k, c i k j • c k = aux_decl_296 c _ from Finset.sum_congr rfl fun k _ => congrArg (· • c k) (en i k j), aux_sym_5555, aux_eq_lem_5927,
        aux_sym_3657, aux_sym_3657, Matrix.mul_sub, Matrix.sub_mul]⟩
    (fun d => by
      obtain ⟨x, x0, hx⟩ := exists_mulVec_eq_zero_iff.2 d
      have e : (of fun i j => (c i * c j).trace) = Bᵀ * aux_sym_9261 D.L ℂ * B := by
        ext i j
        rw [of_apply, aux_sym_3657, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, (l _).2, mulVec_mulVec, aux_sym_8738, ← trace_eq_lem_82,
          mulVec_mulVec, mulVec_single_one, mulVec_single_one, Matrix.mul_assoc]; rfl
      have := congrArg (Aᵀ *ᵥ ·) hx
      simp only [e, mulVec_mulVec, mulVec_zero] at this
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, kl, Matrix.mul_assoc, aux_sym_8738, ← mulVec_mulVec] at this
      have := congrArg (A *ᵥ ·) (eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_7 D.mem) this)
      exact x0 (by simpa [aux_sym_1303] using this)) aux_sym_1945
    (fun z hz => by
      rw [aux_sym_5555, hc, aux_sym_3657] at hz
      have := congrArg (B * · * A) hz
      simp only [Matrix.mul_zero, Matrix.zero_mul] at this
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (l _).1, mulVec_mulVec, aux_sym_8738, Matrix.mul_assoc, Matrix.mul_assoc,
        (l _).2, mulVec_smul, aux_sym_5223, aux_sym_9766, Matrix.mul_smul, smul_eq_zero_iff_right (neg_ne_zero.2 I_ne_zero)] at this
      have := congrArg (A *ᵥ ·) (id _ this)
      simpa [aux_sym_1303, aux_sym_8738, ae] using this)
  obtain ⟨𝒬, aux_sym_1850⟩ := sq N r H st
  have d3 : ∀ i, -(H.wt i ⬝ᵥ ν) = -1 ∨ -(H.wt i ⬝ᵥ ν) = 0 ∨ -(H.wt i ⬝ᵥ ν) = 1 := fun i => by
    have := congrArg (g * ·) aux_sym_1945
    simp only [pow_three] at this
    rw [← mul_assoc, aux_sym_1573, mul_assoc, ← mul_assoc g, aux_sym_1573, mul_assoc, aux_sym_1573, ← mul_assoc, ← mul_assoc, aux_sym_9835.mul_left_inj,
      diagonal_mul_diagonal, diagonal_mul_diagonal] at this
    have := congrFun (diagonal_injective this) i
    generalize -(H.wt i ⬝ᵥ ν) = d at this ⊢
    have e : (d + 1) * d * (d - 1) = 0 := by
      have : d * d * d = d := by exact_mod_cast this
      linear_combination this
    simp only [mul_eq_zero] at e; omega
  let w : Fin N → Fin 3 := fun i => ⟨(1 - H.wt i ⬝ᵥ ν).toNat, by have := d3 i; omega⟩
  have hw : ∀ i, ((w i : ℕ) : ℤ) = 1 - H.wt i ⬝ᵥ ν := fun i => Int.toNat_of_nonneg (by have := d3 i; omega)
  let s : AuxNs38 := ⟨N, H.L, w, fun a b c h => by
    have := congrArg (· ⬝ᵥ ν) (H.aux_sym_8744 a b c h)
    simp only [add_dotProduct] at this
    have := hw a; have := hw b; have := hw c; omega, _, (Fintype.equivFin _).symm⟩
  have gi : g * A * (B * g⁻¹) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, aux_sym_1303, Matrix.one_mul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 aux_sym_9835)]
  have aux_sym_6690 : B * g⁻¹ * (g * A) = B * A := by
    rw [Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 aux_sym_9835)]
  have aux_sym_8744 : g * A * (-I • D.aux_sym_905 D.y₀) = (diagonal fun a => ((w a : ℕ) : ℂ) - 1) * (g * A) := by
    rw [Matrix.mul_assoc, ← aux_sym_9766, ← aux_sym_5336, ← aux_sym_5555, ← Matrix.mul_assoc, aux_sym_1573, Matrix.mul_assoc]
    congr 2; funext a
    have := congrArg (Int.cast : ℤ → ℂ) (hw a)
    push_cast at this ⊢
    rw [this]; ring
  have g1 : ∀ a, (g * A) a ᵥ* D.aux_sym_905 D.y₀ = (I * (((w a : ℕ) : ℂ) - 1)) • (g * A) a := fun a => funext fun k => by
    have := congrFun (congrFun aux_sym_8744 a) k
    rw [Matrix.mul_smul, diagonal_mul] at this
    have e : -I * ((g * A) a ᵥ* D.aux_sym_905 D.y₀) k = _ := this
    rw [Pi.smul_apply, smul_eq_mul]
    linear_combination I * e + ((g * A) a ᵥ* D.aux_sym_905 D.y₀) k * I_mul_I
  have g2 : ∀ a, (g * A) a ᵥ* D.aux_sym_68 D.y₀ = (if w a = 2 then (1 : ℂ) else 0) • (g * A) a ∧
      (g * A) a ᵥ* D.pm D.y₀ = (if w a = 0 then (1 : ℂ) else 0) • (g * A) a := fun a => by
    simp only [AuxStruct54.aux_sym_68, AuxStruct54.pm, Matrix.vecMul_neg, vecMul_smul, vecMul_add, vecMul_sub, pow_two, ← vecMul_vecMul, g1, smul_vecMul, smul_smul,
      ← add_smul, ← sub_smul, ← neg_smul]
    generalize w a = t
    constructor <;> congr 1 <;> fin_cases t <;> simp <;> norm_num
  have aux_sym_10896 : B * A * D.aux_sym_905 D.y₀ = D.aux_sym_905 D.y₀ := by rw [AuxStruct54.aux_sym_905, (l _).1, aux_sym_5223]
  have m1 : (Fintype.card {a // w a = 0}) = (D.aux_sym_68 D.y₀).rank := by
    have e : g * A * D.pm D.y₀ = (diagonal fun a => if w a = 0 then (1 : ℂ) else 0) * (g * A) := by
      ext a k; rw [diagonal_mul]; exact congrFun (g2 a).2 k
    have := congrArg (fun M => trace (B * g⁻¹ * M)) e
    rw [← Matrix.mul_assoc, aux_sym_6690, trace_mul_comm (B * g⁻¹), Matrix.mul_assoc (diagonal _), gi, Matrix.mul_one, AuxStruct54.pm, mul_smul_comm,
      mul_sub, mul_smul_comm, pow_two, ← mul_assoc, aux_sym_10896, ← pow_two, ← AuxStruct54.pm, (trace_eq_lem_43 D).2, trace_diagonal, Finset.sum_boole] at this
    rw [Fintype.card_subtype]; exact_mod_cast this.symm
  refine ⟨s, r, H, ν, 𝒬, g * A, ⟨⟨rfl, st, hw⟩, aux_sym_1850⟩, m1.trans (trace_eq_lem_43 D).1, ⟨?_, fun x => ?_, fun x => ?_, ?_, fun a => ⟨fun h => ?_, fun h => ?_⟩⟩, aux_sym_8744⟩
  · exact (rank_le_height _).antisymm (by simpa [gi] using rank_mul_le_left (g * A) (B * g⁻¹))
  · show g * A * _ = ad H.L ℂ ((g * A) *ᵥ x) * (g * A)
    rw [Matrix.mul_assoc, ← aux_sym_5336, ← aux_sym_5555, ← Matrix.mul_assoc, aux_sym_8265, mulVec_mulVec, Matrix.mul_assoc]
  · refine .trans ⟨fun h => ?_, fun h => ?_⟩ (aux_sym_5653 x).symm
    · have h : (g * A) *ᵥ x = 0 := h
      rw [← aux_sym_6690, ← mulVec_mulVec, h, mulVec_zero]
    · show (g * A) *ᵥ x = 0
      rw [← ae, ← Matrix.mul_assoc, ← mulVec_mulVec, h, mulVec_zero]
  · have e : B * g⁻¹ * (g * A * D.aux_sym_68 D.y₀) = D.aux_sym_68 D.y₀ := by
      rw [← Matrix.mul_assoc, aux_sym_6690, AuxStruct54.aux_sym_68, mul_neg, mul_smul_comm, mul_add, mul_smul_comm, pow_two, ← mul_assoc, aux_sym_10896]
    exact ((rank_mul_le_right _ _).antisymm ((congrArg rank e).ge.trans (rank_mul_le_right _ _))).trans m1.symm
  · exact (g2 a).1.trans (by rw [ite_eq_right h, zero_smul])
  · exact (g2 a).2.trans (by rw [ite_eq_left h, one_smul])

theorem aux_sym_10918 (s0 : detTraceComplexDef_3) (sq : auxDef_13993) : auxDef_6810 := fun D => by
  obtain ⟨e, aux_sym_1889⟩ := aux_sym_2962.AuxNs4467.ex D
  have E := aux_sym_2962.AuxNs4467.aux_sym_8116 D e aux_sym_1889
  have aux_sym_2758 : e.map ofReal * e.map ofReal = e.map ofReal := by
    have := congrArg ofRealHom.mapMatrix E.1
    rwa [map_mul] at this
  obtain ⟨A, B, aux_sym_1303, aux_sym_10261⟩ := aux_sym_111 aux_sym_2758
  refine aux_sym_216 s0 sq aux_sym_1303 (by rw [aux_sym_10261]; exact E.2.1) (by rw [aux_sym_10261]; exact (aux_sym_2962.AuxNs4467.aux_sym_9789 aux_sym_1889).aux_sym_9261) (fun x => ?_) (by rw [aux_sym_10261]; exact aux_sym_5619 aux_sym_1889)
    (by rw [aux_sym_10261]; exact aux_sym_2962.AuxNs4467.aux_eq_lem_1708 aux_sym_1889 aux_sym_2962.AuxNs4467.aux_mem_lem_1004)
  rw [aux_sym_10261]
  refine ⟨fun h => aux_sym_2962.AuxNs4467.aux_sym_407 aux_sym_1889 aux_sym_2962.AuxNs4467.aux_mem_lem_1004 (neg_ne_zero.2 I_ne_zero) aux_sym_2962.AuxNs4467.complex_mem_lem_40
    (fun w m => m.self_of_nhdsWithin aux_sym_2962.AuxNs4467.aux_mem_lem_1004) x (eventually_mem_nhdsWithin.mono fun z m => by
      simp [show ad D.L ℂ (aux_sym_135 z) *ᵥ x = 0 from h z m]), fun h y hy => ?_⟩
  rw [AuxStruct54.aux_sym_905, ← aux_sym_2962.AuxNs4467.aux_eq_lem_1708 aux_sym_1889 hy, ← (E.2.1 _).2, ← mulVec_mulVec, h, mulVec_zero]

end aux_sym_6671.aux_sym_7961.aux_sym_8303
