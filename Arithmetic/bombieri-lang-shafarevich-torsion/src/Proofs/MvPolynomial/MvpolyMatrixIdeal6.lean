import Proofs.General.AuxDefs4
import Proofs.MvPolynomial.MvpolyMatrixIdealEq3
import Proofs.Valuation.ValuationMatrixDetEq
import Proofs.MvPolynomial.MvpolyMatrixIdeal22
import Proofs.MvPolynomial.MvpolyMatrixDetLe2
set_option autoImplicit false

noncomputable section
open MvPolynomial aux_sym_4033
namespace aux_sym_7646.AuxNs4680
variable {N n d a b e e' : ℕ} {L : Type} [Field L] {I I' : Ideal (aux_sym_123 N L)}

theorem of_ring_hom_lem_174 {k : Type} [Field k] (h : AuxNs6188 n d a b I) {φ : L →+* k} {x : Fin N → k} (o : aux_sym_7508 I φ x) {s : k} (z : s ≠ 0) : aux_sym_7508 I φ (s • x) := by
  refine ⟨smul_ne_zero z o.1, fun f hf => ?_⟩
  obtain ⟨l, hl⟩ := Function.ne_iff.1 o.1
  obtain ⟨e, he⟩ := (h.cut f).1 hf l
  have : Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d} ≤ RingHom.ker (eval₂Hom φ (s • x)) := Ideal.span_le.2 fun g q => by
    show eval₂ φ (s • x) g = 0
    rw [AuxNs81.aux_sym_5205 φ s x q.2, o.2 g q.1, mul_zero]
  have q : eval₂ φ (s • x) (X l ^ e * f) = 0 := this he
  rw [eval₂_mul, eval₂_pow, eval₂_X] at q
  exact (mul_eq_zero.1 q).resolve_left (pow_ne_zero _ (mul_ne_zero z hl))

theorem aux_sym_389 (vb : matrixDetLinIndepDef_11) {O : ValuationSubring L} {γ γ' : aux_decl_973 N n a L} {D₁ D₂ c₀ : L} {M : Matrix (Fin N) (Fin N) O}
    (can : AuxNs3658 n a b e I γ) (aux_sym_10497 : AuxNs3658 n a b e' I' γ') (aux_sym_5355 : AuxNs6188 n d a b I') (hγ : ∀ l S α, (γ l S).coeff α ∈ O)
    (h1 : aux_sym_7087 n a b O D₁ I) (h2 : ∀ (L' : Type) [Field L'] (φ : L →+* L') (O' : ValuationSubring L') (x : Fin N → L'), O'.comap φ = O → aux_sym_7508 I' φ x →
      (∀ i, x i ∈ O') → (∃ i, O'.valuation (x i) = 1) → ∃ l S, O'.valuation (φ D₂) ≤ O'.valuation (eval₂ φ x (γ' l S)))
    (u : ∃ i j, IsUnit (M i j)) (r : AuxNs2918 e e' I I' γ γ' (RingHom.id L) (M.map O.subtype) c₀) :
    O.valuation (D₂ * D₁ ^ (a * (n + 1) + b)) ≤ O.valuation c₀ := by
  obtain ⟨i, j, u⟩ := u
  obtain ⟨k, _, φ, O', x, hO, o, hx, h1⟩ := h1.2 (fun j => M i j) (fun j => (M i j).2) ⟨j, (O.valuation_eq_one_iff _).1 u⟩
  have mem : ∀ z ∈ O, φ z ∈ O' := fun z h => ValuationSubring.mem_comap.1 (by rw [hO]; exact h)
  obtain ⟨w₀, _, li, sp, -⟩ := can.2 k φ x o.1 o.2
  obtain ⟨w, S, hS, hw⟩ := aux_sym_5021.aux_lem_30067 O' li
  obtain ⟨hS', h_step_19150⟩ := aux_sym_5021.matrix_lin_indep_eq_of_ring_hom_lem O'.subtype hS
  have fr : AuxNs564 I φ x fun i j => O'.subtype (w i j) := ⟨h_step_19150, by rw [aux_sym_5021.aux_sym_4680 h_step_19150 hw]; exact sp⟩
  obtain ⟨c, -, v⟩ := ((vb N n a e L k γ φ x _).2.2 b I can).2 o fr
  replace r := r k φ x fun i j => O'.subtype (w i j)
  rw [RingHom.comp_id] at r
  obtain ⟨aux_sym_9003, -, v1⟩ := r o fr
  refine aux_lem_474 hO ?_
  rw [map_mul φ, map_pow φ]
  refine low vb O' aux_sym_10497 (v1 c v) (fun i j => ?_) (up vb O' can (fun l S α => mem _ (hγ l S α)) o.1 hx hS' v) aux_sym_9003.1 i h1
    fun s z => h2 k φ O' _ hO (of_ring_hom_lem_174 aux_sym_5355 aux_sym_9003 z)
  show ∑ t, φ (M j t) * (w i t : k) ∈ O'
  exact sum_mem fun t _ => mul_mem (mem _ (M j t).2) (w i t).2

open AuxNs4961 in
theorem aux_decl_21 (aux_sym_6682 : derivationMvpolyMatrixDef_4) (st : idealRingHomEvalDef_2) (mv : matrixIdealRingHomDef_3) (aux_sym_9701 : matrixIdealRingHomDef_2) (vb : matrixDetLinIndepDef_11) (aux_sym_5026 : auxDef_5211) : idealDef_57 := by
  intro N n d a b L _ O D I g aux_sym_3389 hD m' n' aux_sym_10648
  rcases isEmpty_or_nonempty (Fin N) with _ | ⟨⟨l⟩⟩
  · exact ⟨1, fun i => isEmptyElim i⟩
  obtain ⟨e, γ, can, hγ, lo⟩ := aux_sym_10648.1
  obtain ⟨e', γ', aux_sym_10497, hγ', lo'⟩ := n'.1
  obtain ⟨t, M, hM, aux_sym_3999⟩ := aux_sym_168 O l g
  obtain ⟨t', M', hM', h_step_40190⟩ := aux_sym_168 O l g⁻¹
  have m : AuxNs6188 n d a b (move g I) := (aux_sym_9701 N n a b L _ g).2 d m'
  obtain ⟨c₀, r⟩ := aux_sym_5026 N n d a b e e' L L (RingHom.id L) _ I γ γ' (aux_decl_721 t g) can aux_sym_10497 (by rwa [ring_hom_eq_lem_61 st m])
    (by rw [ring_hom_eq_lem_61 st m, ring_hom_eq_lem_61 st m', eq_of_ideal_lem_62 aux_sym_6682 mv m'])
  obtain ⟨c₁, r'⟩ := aux_sym_5026 N n d a b e' e L L (RingHom.id L) I _ γ' γ (aux_decl_721 t' g⁻¹) aux_sym_10497 can (by rwa [ring_hom_eq_lem_61 st m']) (by
    rw [ring_hom_eq_lem_61 st m, ring_hom_eq_lem_61 st m', eq_of_ideal_lem_62 aux_sym_6682 mv m, (mv N L _ g).2.2.1, mul_inv_cancel, (mv N L _ g).1])
  have h0 := aux_sym_389 vb can aux_sym_10497 m' hγ aux_sym_10648 lo' aux_sym_3999 (hM ▸ r)
  have h1 := aux_sym_389 vb aux_sym_10497 can m hγ' n' lo h_step_40190 (hM' ▸ r')
  have pr : (aux_decl_721 t' g⁻¹).val * (aux_decl_721 t g).val = ((t' : L) * t) • (1 : Matrix (Fin N) (Fin N) L) := by simp [aux_decl_721, smul_smul, mul_comm]
  have la : (t' : L) * t ∈ O := by
    have := congrFun (congrFun pr l) l
    rw [← hM, ← hM', ← Matrix.map_mul, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at this
    exact this ▸ ((M' * M) l l).2
  obtain ⟨k, _, φ, x, o⟩ := aux_sym_296 st m l
  obtain ⟨w, c, li, sp, c0, v⟩ := can.2 k _ x o.1 o.2
  replace r := r k φ
  replace r' := r' k φ
  rw [RingHom.comp_id] at r r'
  obtain ⟨aux_sym_9003, f1, v1⟩ := r x w o ⟨li, sp⟩
  obtain ⟨aux_sym_6212, f2, v2⟩ := r' _ _ aux_sym_9003 f1
  have v3 := v2 _ (v1 c v)
  have sc : ∀ y : Fin N → k, ((aux_decl_721 t' g⁻¹).val.map φ).mulVec (((aux_decl_721 t g).val.map φ).mulVec y) = φ ((t' : L) * t) • y := fun y => by
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, pr, Matrix.map_smul' _ _ _ (map_mul φ), Matrix.map_one _ (map_zero φ) (map_one φ),
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have aux_sym_5719 := ((vb N n a e L k γ _ x w).2.2 b _ can).1 c (φ ((t' : L) * t)) v
  have q := (vb N n a e L k γ φ _ _).2.1 aux_sym_6212.1 f2.1 _ (φ ((t' : L) * t) ^ b * c) v3 (by simpa only [sc] using aux_sym_5719)
  rw [← mul_assoc, mul_left_inj' c0, ← map_mul, ← map_pow] at q
  replace q := φ.injective q
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero aux_sym_3389.ne'
  obtain ⟨z₀, h0⟩ := (O.valuation_le_iff _ _).1 h0
  obtain ⟨z₁, h1⟩ := (O.valuation_le_iff _ _).1 h1
  rw [one_mul] at h0
  rw [one_pow, mul_one] at h1
  refine ⟨t, fun i j => ?_⟩
  have e1 : (t : L) * g.val i j = M i j := (congrFun (congrFun hM i) j).symm
  have e2 : (t' : L) * (g⁻¹).val i j = M' i j := (congrFun (congrFun hM' i) j).symm
  have aux_sym_7858 : D ^ (a * (n + 1) + b.succ + 1) * (t : L)⁻¹ = z₀ * z₁ * ((t' : L) * t) ^ b * t' := by
    rw [mul_inv_eq_iff_eq_mul₀ t.ne_zero, pow_succ, ← h0]
    rw [pow_succ] at q
    linear_combination (z₀ : L) * z₁ * q - (z₀ : L) * c₀ * h1
  rw [e1, aux_sym_7858, mul_assoc, e2]
  exact ⟨(M i j).2, mul_mem (mul_mem (mul_mem z₀.2 z₁.2) (pow_mem la b)) (M' i j).2⟩

end aux_sym_7646.AuxNs4680

namespace aux_sym_7646

theorem aux_lem_32205 : AuxStruct3 → idealDef_57 := fun o => AuxNs4680.aux_decl_21 o.subst o.sat o.move o.fld_939 o.fld_1941 o.ratio

end aux_sym_7646
