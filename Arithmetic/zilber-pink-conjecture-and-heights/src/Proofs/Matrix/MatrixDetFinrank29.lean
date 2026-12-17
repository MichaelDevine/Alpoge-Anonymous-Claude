import Proofs.Matrix.MatrixTraceComplex3
import Proofs.Matrix.MatrixSubmoduleLinearMapEq34
import Proofs.Matrix.MatrixDetSubmodule19
import Proofs.Matrix.MatrixDetLinearMapMem3

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.C
open Matrix Complex
open aux_sym_6671 (MatrixSumStruct ad aux_sym_9261 aux_sym_135 aux_sym_47)
open aux_sym_6671.L (aux_sym_10576 aux_eq_lem_351 det_ne_zero_lem_7 aux_eq_lem_13520 complex_eq_lem_106 eq_of_matrix_lem_759 complex_eq_lem_278 aux_sym_8511 aux_eq_zero_lem_1359 aux_sym_7426 aux_eq_lem_10532 aux_eq_lem_13218)
variable {n : ℕ} {L : MatrixSumStruct n} {J₀ J : Fin n → ℝ}

def aux_sym_4184 (J : Fin n → ℝ) : Fin n → ℂ := fun i => -I * J i
def aux_sym_6886 (μ : Fin n → ℂ) : Fin n → ℝ := fun i => -(μ i).im
theorem aux_eq_lem_4479 (J : Fin n → ℝ) : aux_sym_6886 (aux_sym_4184 J) = J := funext fun i => by simp [aux_sym_6886, aux_sym_4184]
theorem aux_injective_lem_104 : Function.Injective (aux_sym_4184 (n := n)) := Function.LeftInverse.injective aux_eq_lem_4479
theorem aux_lem_2620 (J : Fin n → ℝ) : aux_sym_4184 J = -I • aux_sym_135 J := rfl
theorem eq_of_matrix_lem_709 (a : Matrix (Fin n) (Fin n) ℝ) (J : Fin n → ℝ) : a.map ofReal *ᵥ aux_sym_4184 J = aux_sym_4184 (a *ᵥ J) := by
  rw [aux_lem_2620, aux_lem_2620, eq_of_matrix_lem_759, mulVec_smul]
theorem aux_lem_8145 {R : Type} [Field R] [CharZero R] {k : ℕ} (hk : k ≠ 0) {x : Fin n → R} (h : x ∈ aux_sym_8744 L 0 R k) : x = 0 :=
  (smul_eq_zero.1 ((aux_lem_27122 L R k x).1 h)).resolve_left (Nat.cast_ne_zero.2 hk)

theorem aux_eq_lem_12365 : AuxNs1671.aux_sym_8060 (auxDef_10108 L) = aux_sym_4184 '' aux_sym_6671.aux_sym_8060 L := by
  refine Set.Subset.antisymm ?_ (by rintro _ ⟨J, h, rfl⟩; exact aux_sym_8783 L J h)
  rintro _ ⟨J, v, s, p, aux_sym_6589, hs, rfl⟩
  obtain rfl := aux_lem_8145 one_ne_zero aux_sym_6589
  obtain rfl := aux_lem_8145 two_ne_zero hs
  have q := fun x => p.2.1 x ((aux_lem_27122 L ℝ 0 x).2 (by simp))
  refine ⟨J, ⟨Matrix.ext_of_mulVec_single fun i => ?_, PosDef.of_dotProduct_mulVec_pos (IsHermitian.neg ?_) fun x hx => ?_⟩, ?_⟩
  · rw [neg_mulVec]; exact (q _).1
  · show (aux_sym_9261 L ℝ * (1 + (2 : ℝ) • ad L ℝ J ^ 2))ᵀ = _
    rw [transpose_mul, aux_eq_lem_13520, transpose_add, transpose_one, transpose_smul, pow_two, transpose_mul, add_mul, mul_add,
      smul_mul_assoc, mul_assoc, aux_eq_lem_351, mul_neg, ← mul_assoc, aux_eq_lem_351, neg_mul, neg_neg, mul_assoc, one_mul, mul_one,
      mul_smul_comm]
  · rw [neg_mulVec, dotProduct_neg, star_trivial]
    refine neg_pos.2 ((q x).2 hx ?_)
    rw [show aux_decl_221 ℝ (auxDef_10108 L).w = 0 from funext fun i => by simp [aux_decl_221, auxDef_10108], mulVec_zero, dotProduct_zero]
  · funext i; simp [auxDef_10108, ad, aux_sym_4184]

theorem aux_lem_2630 (h : J₀ ∈ aux_sym_6671.aux_sym_8060 L) : AuxNs1671.aux_sym_94 (auxDef_10108 L) (aux_sym_4184 J₀) = aux_sym_4184 '' aux_sym_6671.aux_sym_94 L J₀ := by
  have c1 : Continuous (aux_sym_4184 (n := n)) := continuous_pi fun i => by unfold aux_sym_4184; fun_prop
  have c2 : Continuous (aux_sym_6886 (n := n)) := continuous_pi fun i => by unfold aux_sym_6886; fun_prop
  unfold AuxNs1671.aux_sym_94 aux_sym_6671.aux_sym_94
  rw [aux_eq_lem_12365]
  refine Set.Subset.antisymm (fun μ m => ?_) ((isPreconnected_connectedComponentIn.image _ c1.continuousOn).subset_connectedComponentIn
    ⟨_, mem_connectedComponentIn h, rfl⟩ (Set.image_mono (connectedComponentIn_subset _ _)))
  obtain ⟨J, -, rfl⟩ := connectedComponentIn_subset _ _ m
  refine ⟨J, (isPreconnected_connectedComponentIn.image _ c2.continuousOn).subset_connectedComponentIn
    ⟨_, mem_connectedComponentIn (Set.mem_image_of_mem _ h), aux_eq_lem_4479 _⟩ ?_ ⟨_, m, aux_eq_lem_4479 _⟩, rfl⟩
  rintro _ ⟨μ, m, rfl⟩
  obtain ⟨J, j, rfl⟩ := connectedComponentIn_subset _ _ m
  rwa [aux_eq_lem_4479]

theorem aux_lem_9343 (h : J₀ ∈ aux_sym_6671.aux_sym_8060 L) : aux_sym_4184 J ∈ AuxNs1671.aux_sym_94 (auxDef_10108 L) (aux_sym_4184 J₀) ↔ J ∈ aux_sym_6671.aux_sym_94 L J₀ := by
  rw [aux_lem_2630 h, aux_injective_lem_104.mem_set_image]

theorem matrix_det_iff_lem_2 (h : J₀ ∈ aux_sym_6671.aux_sym_8060 L) {a : Matrix (Fin n) (Fin n) ℝ} : AuxNs1671.auxDef_4889 (auxDef_10108 L) (aux_sym_4184 J₀) a ↔
    a.det ≠ 0 ∧ aux_sym_10576 L a ∧ a.mulVec '' aux_sym_6671.aux_sym_94 L J₀ = aux_sym_6671.aux_sym_94 L J₀ := by
  unfold AuxNs1671.auxDef_4889
  rw [aux_lem_2630 h, Set.image_image, ← aux_injective_lem_104.image_injective.eq_iff (a := a.mulVec '' _), Set.image_image]
  simp only [eq_of_matrix_lem_709]
  exact ⟨fun e => ⟨e.1, e.2.1, e.2.2.2⟩, fun e => ⟨e.1, e.2.1, fun s hs => by rw [aux_lem_8145 two_ne_zero hs, mulVec_zero], e.2.2⟩⟩

theorem aux_iff_lem_1330 (h : J₀ ∈ aux_sym_6671.aux_sym_8060 L) {γ : GL (Fin n) ℤ} :
    AuxNs1671.auxDef_4889 (auxDef_10108 L) (aux_sym_4184 J₀) (γ.1.map (Int.cast : ℤ → ℝ)) ↔ aux_sym_6671.auxDef_4889 L J₀ γ := by
  rw [matrix_det_iff_lem_2 h]
  refine ⟨fun e => ⟨fun x => ?_, e.2.2⟩, fun e => ⟨(isUnit_det_of_right_inverse (aux_eq_lem_10532 (R := ℝ) γ).1).ne_zero, aux_eq_lem_13218 e, e.2⟩⟩
  have a : ∀ x : Fin n → ℤ, ad L ℝ (fun i => x i) = (ad L ℤ x).map (Int.castRingHom ℝ) := fun x => by
    ext p q
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, map_mul, eq_intCast, Int.cast_id]
  have b := e.2.1 fun i => x i
  rw [show γ.1.map (Int.cast : ℤ → ℝ) *ᵥ (fun i => (x i : ℝ)) = fun i => ((γ.1 *ᵥ x) i : ℝ) from
    funext fun i => by simp [mulVec, dotProduct], a, a] at b
  refine Matrix.map_injective (f := Int.castRingHom ℝ) Int.cast_injective ?_
  simp only [Matrix.map_mul]
  exact b

theorem aux_lem_221 {a a' : Matrix (Fin n) (Fin n) ℝ} (m : aux_sym_10576 L a) (e : a * a' = 1) (h : J ∈ aux_sym_6671.aux_sym_94 L J₀) (h' : a *ᵥ J ∈ aux_sym_6671.aux_sym_94 L J₀) :
    a.mulVec '' aux_sym_6671.aux_sym_94 L J₀ ⊆ aux_sym_6671.aux_sym_94 L J₀ := by
  refine subset_of_subset_of_eq ((isPreconnected_connectedComponentIn.image _
    a.mulVecLin.continuous_of_finiteDimensional.continuousOn).subset_connectedComponentIn ⟨_, h, rfl⟩ ?_)
    (connectedComponentIn_eq h').symm
  rintro _ ⟨y, p, rfl⟩
  exact m.aux_sym_8060 e (connectedComponentIn_subset _ _ p)

theorem trans (h : J₀ ∈ aux_sym_6671.aux_sym_8060 L) (j : J ∈ aux_sym_6671.aux_sym_94 L J₀) : ∃ a, AuxNs1671.auxDef_4889 (auxDef_10108 L) (aux_sym_4184 J₀) a ∧ a *ᵥ J = J₀ := by
  obtain ⟨Y, -, ⟨u, m⟩, e⟩ := (aux_sym_6671.L.aux_lem_25823 _ L _ h).2.2.2.2.2.1 J j
  generalize NormedSpace.exp (ad L ℝ Y) = a at u m e
  have u' := (isUnit_iff_isUnit_det _).1 u
  have e1 := mul_nonsing_inv a u'
  have e2 := nonsing_inv_mul a u'
  have e' : a⁻¹ *ᵥ J = J₀ := by rw [e, mulVec_mulVec, e2, one_mulVec]
  have aux_sym_3336 : J₀ ∈ aux_sym_6671.aux_sym_94 L J₀ := mem_connectedComponentIn h
  refine ⟨a⁻¹, (matrix_det_iff_lem_2 h).2 ⟨(isUnit_det_of_right_inverse e2).ne_zero, aux_sym_10576.aux_decl_130 m e1,
    (aux_lem_221 (aux_sym_10576.aux_decl_130 m e1) e2 j (e' ▸ aux_sym_3336)).antisymm fun y p => ⟨a *ᵥ y, aux_lem_221 m e1 aux_sym_3336 (e ▸ j) ⟨y, p, rfl⟩, ?_⟩⟩, e'⟩
  rw [mulVec_mulVec, e2, one_mulVec]

variable (L J₀) in
def auxDef_241 {d : ℕ} (J : Fin n → ℝ) (B : Fin n → Fin d → ℂ) : Prop :=
  J ∈ aux_sym_6671.aux_sym_94 L J₀ ∧ (ad L ℝ J).map ofReal * of B = I • of B ∧ (of B).rank = d

theorem frames (h : J₀ ∈ aux_sym_6671.aux_sym_8060 L) {d : ℕ} (hd : d = aux_sym_6671.aux_sym_3558 L J₀) (j : J ∈ aux_sym_6671.aux_sym_94 L J₀) : ∃ B : Fin n → Fin d → ℂ, auxDef_241 L J₀ J B ∧
    ∀ F : Fin n → Fin d → ℂ, auxDef_241 L J₀ J F → ((of F)ᴴ * aux_sym_9261 L ℂ * of F).det ≠ 0 ∧
      ∃ u : Matrix (Fin d) (Fin d) ℂ, u.det ≠ 0 ∧ of F = of B * u := by
  subst hd
  obtain ⟨B₀, T, d, c, -, -, -, f⟩ := aux_sym_6671.AuxStruct23.aux_sym_4794 aux_sym_6671.L.aux_lem_25823 aux_sym_6671.L.aux_lem_31058 ⟨n, L, J₀, h⟩
  obtain ⟨f1, -, -, -, -, f2⟩ := f J j
  exact ⟨_, f1, fun F p => ⟨aux_sym_2281.MatrixDetNs56.aux_decl_156 p, (f2 F p).2.imp fun u q => ⟨q.1, q.2.1⟩⟩⟩

theorem complex_eq_lem_13 (J : Fin n → ℝ) : ad L ℂ (aux_sym_4184 J) = -I • (ad L ℝ J).map ofReal := by rw [aux_lem_2620, aux_sym_8511, complex_eq_lem_106]

theorem aux_sym_7358 {d : Type} (A : Matrix (Fin n) (Fin n) ℂ) (F : Matrix (Fin n) d ℂ) : (-I • A) * F = F ↔ A * F = I • F := by
  rw [Matrix.smul_mul]
  refine ⟨fun e => ?_, fun e => by rw [e, smul_smul]; simp⟩
  conv_rhs => rw [← e, smul_smul]
  simp

theorem aux_eq_lem_14501 (h : J₀ ∈ aux_sym_6671.aux_sym_8060 L) : AuxNs1671.aux_sym_3558 (auxDef_10108 L) (aux_sym_4184 J₀) = aux_sym_6671.aux_sym_3558 L J₀ := by
  have k := (det_ne_zero_lem_7 (R := ℂ) h).isUnit
  obtain ⟨B, b, -⟩ := frames h rfl (mem_connectedComponentIn h)
  have e : (ad L ℂ (aux_sym_4184 J₀) + 1).rank = (1 - ad L ℂ (aux_sym_4184 J₀)).rank := by
    rw [← rank_transpose, ← rank_mul_eq_left_of_isUnit_det _ _ k, ← rank_mul_eq_right_of_isUnit_det _ (1 - _) k,
      transpose_add, transpose_one, add_mul, aux_eq_lem_351, mul_sub, mul_one, one_mul, neg_add_eq_sub]
  have r := (1 - ad L ℂ (aux_sym_4184 J₀)).mulVecLin.finrank_range_add_finrank_ker
  have s : (1 - ad L ℂ (aux_sym_4184 J₀)).mulVecLin.ker = (of B).mulVecLin.range := by
    refine le_antisymm (fun x hx => ?_) ?_
    · have hx' : ad L ℂ (aux_sym_4184 J₀) * replicateCol Unit x = replicateCol Unit x := by
        rw [← replicateCol_mulVec]
        rw [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero] at hx
        rw [← hx]
      rw [complex_eq_lem_13, aux_sym_7358] at hx'
      have := aux_sym_2281.MatrixDetNs56.aux_eq_lem_1168 (D := aux_sym_2281.MatrixDetNs56.aux_sym_9701 (ad L ℝ J₀)) hx'
      rw [aux_sym_2281.MatrixDetNs56.complex_lem_213 (B := B) b, ← replicateCol_mulVec, ← mulVec_mulVec] at this
      exact ⟨_, replicateCol_injective this⟩
    · rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, Matrix.sub_mul, complex_eq_lem_13, (aux_sym_7358 _ _).2 b.2.1,
        Matrix.one_mul, sub_self, zero_mulVec]
  rw [s, show Module.finrank ℂ (of B).mulVecLin.range = _ from b.2.2, Module.finrank_fin_fun] at r
  show n - (ad L ℂ (aux_sym_4184 J₀) + 1).rank = _
  rw [e]
  change (1 - ad L ℂ (aux_sym_4184 J₀)).rank + _ = n at r
  omega

theorem aux_iff_lem_1463 (h : J₀ ∈ aux_sym_6671.aux_sym_8060 L) (F : aux_sym_2504 (auxDef_10108 L) (aux_sym_4184 J₀)) :
    AuxNs1671.AuxNs564 (auxDef_10108 L) (aux_sym_4184 J₀) (aux_sym_4184 J) (aux_sym_9261 L ℂ * of F :) ↔ auxDef_241 L J₀ J F := by
  have k := (det_ne_zero_lem_7 (R := ℂ) h).isUnit
  refine and_congr (aux_lem_9343 h) (and_congr ?_ ?_)
  · show (ad L ℂ (aux_sym_4184 J))ᵀ * (aux_sym_9261 L ℂ * of F) = -(aux_sym_9261 L ℂ * of F) ↔ _
    rw [← Matrix.mul_assoc, aux_eq_lem_351, Matrix.neg_mul, neg_inj, Matrix.mul_assoc, ← aux_sym_7358, ← complex_eq_lem_13]
    refine ⟨fun e => ?_, fun e => by rw [e]⟩
    rw [← nonsing_inv_mul_cancel_left _ (ad L ℂ (aux_sym_4184 J) * of F) k, e, nonsing_inv_mul_cancel_left _ _ k]
  · show (aux_sym_9261 L ℂ * of F).rank = _ ↔ _
    rw [rank_mul_eq_right_of_isUnit_det _ _ k]

theorem aux_lem_5061 (h : J₀ ∈ aux_sym_6671.aux_sym_8060 L) {μ : Fin n → ℂ} {B : aux_sym_2504 (auxDef_10108 L) (aux_sym_4184 J₀)} (f : AuxNs1671.AuxNs564 (auxDef_10108 L) (aux_sym_4184 J₀) μ B) :
    ∃ (J : Fin n → ℝ) (F : aux_sym_2504 (auxDef_10108 L) (aux_sym_4184 J₀)), auxDef_241 L J₀ J F ∧ μ = aux_sym_4184 J ∧ B = (aux_sym_9261 L ℂ * of F :) := by
  obtain ⟨J, -, rfl⟩ := (aux_lem_2630 h).le f.1
  have e : B = (aux_sym_9261 L ℂ * ((aux_sym_9261 L ℂ)⁻¹ * of B) :) := (mul_nonsing_inv_cancel_left _ (of B) (det_ne_zero_lem_7 (R := ℂ) h).isUnit).symm
  refine ⟨J, ((aux_sym_9261 L ℂ)⁻¹ * of B :), (aux_iff_lem_1463 h _).1 ?_, rfl, e⟩
  rw [e] at f
  exact f

theorem complex_lem_254 (h : J₀ ∈ aux_sym_6671.aux_sym_8060 L) {a : Matrix (Fin n) (Fin n) ℝ} (m : AuxNs1671.auxDef_4889 (auxDef_10108 L) (aux_sym_4184 J₀) a) {d : ℕ}
    {F : Fin n → Fin d → ℂ} (f : auxDef_241 L J₀ J F) : ∃ (J' : Fin n → ℝ) (F' : Fin n → Fin d → ℂ), auxDef_241 L J₀ J' F' ∧ a *ᵥ J' = J ∧
      of F = a.map ofReal * of F' ∧ (a.map ofReal)ᵀ * (aux_sym_9261 L ℂ * of F) = aux_sym_9261 L ℂ * of F' ∧
      (of F)ᴴ * aux_sym_9261 L ℂ * of F = (of F')ᴴ * aux_sym_9261 L ℂ * of F' := by
  obtain ⟨u, m, s⟩ := (matrix_det_iff_lem_2 h).1 m
  obtain ⟨J', j, rfl⟩ := s.ge f.1
  have e := mul_nonsing_inv a u.isUnit
  have mm : ∀ x y : Matrix (Fin n) (Fin n) ℝ, (x * y).map ofReal = x.map ofReal * y.map ofReal := fun x y =>
    Matrix.map_mul (f := ofRealHom)
  have e1 : a.map ofReal * a⁻¹.map ofReal = 1 := by rw [← mm, e, Matrix.map_one _ ofReal_zero ofReal_one]
  have e2 := mul_eq_one_comm.1 e1
  have k : (a.map ofReal)ᵀ * aux_sym_9261 L ℂ * a.map ofReal = aux_sym_9261 L ℂ := by rw [complex_eq_lem_278, ← transpose_map, ← mm, ← mm, m.aux_sym_9261 e]
  obtain ⟨F', hF⟩ : ∃ F' : Fin n → Fin d → ℂ, of F = a.map ofReal * of F' :=
    ⟨(a⁻¹.map ofReal * of F :), show _ = a.map ofReal * (a⁻¹.map ofReal * of F) by rw [← Matrix.mul_assoc, e1, Matrix.one_mul]⟩
  obtain ⟨-, f2, aux_sym_2616⟩ := f
  rw [hF] at f2 aux_sym_2616
  refine ⟨J', F', ⟨j, ?_, ?_⟩, rfl, hF, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, ← mm, ← m J', mm, Matrix.mul_assoc, ← Matrix.mul_smul] at f2
    rw [← Matrix.one_mul (_ * of F'), ← e2, Matrix.mul_assoc, f2, ← Matrix.mul_assoc, e2, Matrix.one_mul]
  · rwa [rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_of_right_inverse e1)] at aux_sym_2616
  · rw [hF, ← Matrix.mul_assoc, ← Matrix.mul_assoc, k]
  · conv_rhs => rw [← k]
    rw [hF, conjTranspose_mul, show (a.map ofReal)ᴴ = (a.map ofReal)ᵀ from Matrix.ext fun i j => by simp]
    simp only [Matrix.mul_assoc]
end AuxNs1671.C
