module
public import Proofs.WittVector.WittIntermediateFieldPoly
public import Proofs.IntermediateField.IntermediateFieldPolyTraceEq6
public import Proofs.IntermediateField.IntermediateFieldValuationPolyEq26

@[expose] public section

noncomputable section

open aux_sym_4249 aux_sym_6463.V AuxNs4718 Polynomial IntermediateField Module aux_sym_5167.aux_sym_3096.AuxNs2295
open scoped WithZero Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {s : AuxNs1294} {A : Type} [CommRing A] {p : ℕ} [Fact p.Prime] {b : AuxNs1848 s A} {x : AuxNs2342 p A}

omit [Fact p.Prime] in
private theorem poly_le_of_witt_lem {R : Type} [CommRing R] (w : WittVector p R) :
    (AuxNs150.wittPolyCoeffDef p w).natDegree ≤ p := by
  unfold AuxNs150.wittPolyCoeffDef AuxNs150.aux_decl_454
  refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
  rw [natDegree_neg]
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  have hm' := (Finset.mem_Ioo.1 hm).2
  refine natDegree_mul_le.trans ?_
  have h1 : (((p.choose m / p : ℕ) : (R)[X]) * (X - C (w.coeff 0)) ^ m).natDegree ≤ m := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_natCast, zero_add]
    refine natDegree_pow_le.trans ?_
    have := natDegree_X_sub_C_le (w.coeff 0)
    nlinarith
  have h2 : (C (w.coeff 0) ^ (p - m)).natDegree = 0 := by rw [← C_pow, natDegree_C]
  omega

private theorem aeval_eq_of_witt_lem {k K : Type} [Field k] [Field K] [Algebra k K] (w : WittVector p k) (t : K) :
    algHomDef_181 (trunc w) t = aeval t (AuxNs150.wittPolyCoeffDef p w) := by
  simp only [algHomDef_181, AuxNs150.wittPolyCoeffDef, AuxNs150.aux_decl_454, aux_sym_5167.aux_sym_3096.aux_decl_454, coeff_eq_of_witt_lem_44, coeff_eq_of_witt_lem_22, map_add,
    map_neg, map_sum, map_mul, map_pow, map_sub, aeval_X, aeval_C, map_natCast]
  congr 2
  exact Finset.sum_congr rfl fun m _ => by ring

private theorem trace_alg_hom_eq_of_intermediate_field_lem_2 {k K : Type} [Field k] [Field K] [Algebra k K] {M M' : IntermediateField k K}
    (e : M = M') (y : K) : algebraMap M K (Algebra.trace M K y) = algebraMap M' K (Algebra.trace M' K y) := by
  subst e
  rfl

namespace AuxNs4184

variable (C : AuxNs4184 b x)

abbrev auxDef_236 : C.aux_sym_5632.K := (b.ringHomDef_94 x.aux_sym_269).aevalDef_28 C.aux_sym_5632

def traceDef_8 (u : aux_sym_1256.aux_sym_7932 p) (i j : auxDef_13761 s.σ.g) (m : ℕ) : (aux_sym_1256.aux_sym_7932 p)⟮C.auxDef_236⟯ :=
  Algebra.trace (aux_sym_1256.aux_sym_7932 p)⟮C.auxDef_236⟯ C.aux_sym_5632.K
    (u • (C.aux_sym_4787 i ^ m * C.aux_sym_4787 j) / aux_sym_1376 (aux_sym_1256.aux_sym_7932 p) C.aux_sym_5632.ξ C.auxDef_236 ^ (p + 1))

variable (hb : b.AuxNs5487)
include hb

theorem aux_lem_6576 : auxDef_12956 (aux_sym_1256.aux_sym_7932 p) C.auxDef_236 :=
  ((hb.map x.aux_sym_269).aux_lem_14109 C.aux_sym_5632).aux_sym_4098

theorem coeff_aeval_eq_of_trace_lem (hp : s.σ.auxDef_1669 * s.β.d < p)
    {res : aux_sym_1256.aux_sym_7932 p → (aux_sym_1256.aux_sym_7932 p)⟮C.auxDef_236⟯ →ₗ[aux_sym_1256.aux_sym_7932 p] aux_sym_1256.aux_sym_7932 p}
    (hres : ∀ a g, sumDef_32 (aux_sym_1256.aux_sym_7932 p) C.auxDef_236 (algHomDef_64 C.auxDef_236 a g) =
      res a (Algebra.trace (aux_sym_1256.aux_sym_7932 p)⟮C.auxDef_236⟯ C.aux_sym_5632.K g))
    (u : aux_sym_1256.aux_sym_7932 p) {i j : auxDef_13761 s.σ.g} {m : ℕ} (hm : i.1.1 * m + j.1.1 = p + 1) (l₀ : Fin s.β.r) :
    u * C.auxDef_4657 i j m = ∑ l, res ((x (b.aux_sym_42 l)).coeff 0) (C.traceDef_8 u i j m *
      aeval (AdjoinSimple.gen (aux_sym_1256.aux_sym_7932 p) C.auxDef_236)
        (AuxNs150.wittPolyCoeffDef p (x (b.aux_sym_42 l)) - AuxNs150.wittPolyCoeffDef p (x (b.aux_sym_42 l₀)))) := by
  classical
  have hk : AuxNs2901 (aux_sym_1256.aux_sym_7932 p) (s.σ.auxDef_1669 * s.β.d) := aux_lem_32392 _ hp
  have aux_sym_4142 : s.β.d < p := by
    have h_step_21241 : 8 ≤ s.σ.auxDef_1669 := by
      have := s.σ.two_le
      unfold AuxNs38.auxDef_1669
      omega
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega)) hp
  have hd : ((s.β.d : ℕ) : aux_sym_1256.aux_sym_7932 p) ≠ 0 := aux_lem_32392 _ aux_sym_4142 _ s.β.d_pos le_rfl
  have hf := C.aux_mem_lem hm
  have hW := C.fld_1831.aeval_sum_eq_lem_15 (hb.map x.auxDef_48).branch hk C.family (C.aux_sym_1131 ▸ hf)
  rw [aux_eq_lem_3647, C.aux_sym_1131] at hW
  have aux_sym_1515 : ∀ l, AuxNs4401.auxDef_7728 (b.ringHomDef_94 x.auxDef_48).branch l = trunc (x (b.aux_sym_42 l)) :=
    fun _ => rfl
  simp only [aux_sym_1515, coeff_eq_of_witt_lem_44, aeval_eq_of_witt_lem] at hW
  have h0 := ((hb.map x.aux_sym_269).aux_lem_14109 C.aux_sym_5632).aeval_sum_eq_zero_of_poly_lem_2
    ((b.ringHomDef_94 x.aux_sym_269).aux_lem_20657 C.aux_sym_5632) hd hf (poly_le_of_witt_lem (x (b.aux_sym_42 l₀)))
  have h_step_12445 : ∀ l, (b.ringHomDef_94 x.aux_sym_269).aux_sym_42 l = (x (b.aux_sym_42 l)).coeff 0 := fun _ => rfl
  simp only [h_step_12445] at h0
  have aux_sym_6778 : ∀ (g : C.aux_sym_5632.K) (E : (aux_sym_1256.aux_sym_7932 p)[X]),
      Algebra.trace (aux_sym_1256.aux_sym_7932 p)⟮C.auxDef_236⟯ C.aux_sym_5632.K (g * aeval C.auxDef_236 E) =
        Algebra.trace (aux_sym_1256.aux_sym_7932 p)⟮C.auxDef_236⟯ C.aux_sym_5632.K g *
          aeval (AdjoinSimple.gen (aux_sym_1256.aux_sym_7932 p) C.auxDef_236) E := by
    intro g E
    have hE : aeval C.auxDef_236 E = algebraMap (aux_sym_1256.aux_sym_7932 p)⟮C.auxDef_236⟯ C.aux_sym_5632.K
        (aeval (AdjoinSimple.gen (aux_sym_1256.aux_sym_7932 p) C.auxDef_236) E) := by
      rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
    rw [hE, mul_comm g, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  have hmt : C.traceDef_8 u i j m = u • Algebra.trace (aux_sym_1256.aux_sym_7932 p)⟮C.auxDef_236⟯ C.aux_sym_5632.K
      (C.aux_sym_4787 i ^ m * C.aux_sym_4787 j / aux_sym_1376 (aux_sym_1256.aux_sym_7932 p) C.aux_sym_5632.ξ C.auxDef_236 ^ (p + 1)) := by
    rw [traceDef_8, smul_div_assoc, LinearMap.map_smul_of_tower]
  simp only [hres, aux_sym_6778] at h0
  rw [auxDef_4657, hW, hmt]
  simp only [hres, aux_sym_6778]
  have key : ∀ l, res ((x (b.aux_sym_42 l)).coeff 0) (u • Algebra.trace (aux_sym_1256.aux_sym_7932 p)⟮C.auxDef_236⟯ C.aux_sym_5632.K
      (C.aux_sym_4787 i ^ m * C.aux_sym_4787 j / aux_sym_1376 (aux_sym_1256.aux_sym_7932 p) C.aux_sym_5632.ξ C.auxDef_236 ^ (p + 1)) *
        aeval (AdjoinSimple.gen (aux_sym_1256.aux_sym_7932 p) C.auxDef_236)
          (AuxNs150.wittPolyCoeffDef p (x (b.aux_sym_42 l)) - AuxNs150.wittPolyCoeffDef p (x (b.aux_sym_42 l₀)))) =
      u * res ((x (b.aux_sym_42 l)).coeff 0) (Algebra.trace (aux_sym_1256.aux_sym_7932 p)⟮C.auxDef_236⟯ C.aux_sym_5632.K
        (C.aux_sym_4787 i ^ m * C.aux_sym_4787 j / aux_sym_1376 (aux_sym_1256.aux_sym_7932 p) C.aux_sym_5632.ξ C.auxDef_236 ^ (p + 1)) *
          aeval (AdjoinSimple.gen (aux_sym_1256.aux_sym_7932 p) C.auxDef_236) (AuxNs150.wittPolyCoeffDef p (x (b.aux_sym_42 l)))) -
      u * res ((x (b.aux_sym_42 l)).coeff 0) (Algebra.trace (aux_sym_1256.aux_sym_7932 p)⟮C.auxDef_236⟯ C.aux_sym_5632.K
        (C.aux_sym_4787 i ^ m * C.aux_sym_4787 j / aux_sym_1376 (aux_sym_1256.aux_sym_7932 p) C.aux_sym_5632.ξ C.auxDef_236 ^ (p + 1)) *
          aeval (AdjoinSimple.gen (aux_sym_1256.aux_sym_7932 p) C.auxDef_236) (AuxNs150.wittPolyCoeffDef p (x (b.aux_sym_42 l₀)))) := by
    intro l
    simp only [map_sub, mul_sub, smul_mul_assoc, map_smul, smul_eq_mul]
  rw [Finset.sum_congr rfl fun l _ => key l, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h0,
    mul_zero, sub_zero]

theorem alg_hom_aeval_eq_of_trace_lem (sc : auxDef_12251 s.σ.g → aux_sym_1256.aux_sym_7932 p) {i j : auxDef_13761 s.σ.g} {m : ℕ}
    (hm : i.1.1 * m + j.1.1 = p + 1) (v : auxDef_58 (Fin s.β.r)) {Q : (aux_sym_1256.aux_sym_7932 p)[X]}
    (hQ : Algebra.trace (aux_sym_1256.aux_sym_7932 p)⟮(b.ringHomDef_94 x.aux_sym_269).auxDef_5747 C.aux_sym_5632 (.inr v)⟯ C.aux_sym_5632.K
        ((b.ringHomDef_94 x.aux_sym_269).aux_decl_524 C.aux_sym_5632 sc (.inr v) (.inl i) ^ m *
          (b.ringHomDef_94 x.aux_sym_269).aux_decl_524 C.aux_sym_5632 sc (.inr v) (.inl j)) =
      aeval (AdjoinSimple.gen (aux_sym_1256.aux_sym_7932 p) ((b.ringHomDef_94 x.aux_sym_269).auxDef_5747 C.aux_sym_5632 (.inr v))) Q)
    {a : Fin s.β.r → aux_sym_1256.aux_sym_7932 p} (ha : a = fun l => (x (b.aux_sym_42 l)).coeff 0) {T : (aux_sym_1256.aux_sym_7932 p)⟮C.auxDef_236⟯}
    (hT : T = (AdjoinSimple.gen (aux_sym_1256.aux_sym_7932 p) C.auxDef_236 - algebraMap _ _ (a v.1.2.1)) /
      algebraMap _ _ (a v.1.2.2 - a v.1.2.1)) :
    C.traceDef_8 (sc (.inl i) ^ m * sc (.inl j)) i j m * algebraMap _ _ (a v.1.2.2 - a v.1.2.1) ^ (p + 1) *
      aeval T (polyDef_109 (AuxNs150.auxDef_3910 a) v) ^ (p + 1) = aeval T Q := by
  subst ha
  beta_reduce at hT ⊢
  have hb' := hb.map x.aux_sym_269
  have hinj := (hb'.aux_lem_14109 C.aux_sym_5632).injective
  have hρ : (x (b.aux_sym_42 v.1.2.2)).coeff 0 - (x (b.aux_sym_42 v.1.2.1)).coeff 0 ≠ 0 :=
    sub_ne_zero.2 fun e => v.2.1 (hinj e).symm
  have h_step_19964 : algebraMap (aux_sym_1256.aux_sym_7932 p) C.aux_sym_5632.K
      ((x (b.aux_sym_42 v.1.2.2)).coeff 0 - (x (b.aux_sym_42 v.1.2.1)).coeff 0) ≠ 0 :=
    (_root_.map_ne_zero _).2 hρ
  have h_step_19466 : (b.ringHomDef_94 x.aux_sym_269).auxDef_5747 C.aux_sym_5632 (.inr v) =
      (C.auxDef_236 - algebraMap (aux_sym_1256.aux_sym_7932 p) C.aux_sym_5632.K ((x (b.aux_sym_42 v.1.2.1)).coeff 0)) /
        algebraMap (aux_sym_1256.aux_sym_7932 p) C.aux_sym_5632.K ((x (b.aux_sym_42 v.1.2.2)).coeff 0 - (x (b.aux_sym_42 v.1.2.1)).coeff 0) :=
    hb'.alg_hom_lem_23 C.aux_sym_5632 v
  have htT : C.auxDef_236 = (b.ringHomDef_94 x.aux_sym_269).auxDef_5747 C.aux_sym_5632 (.inr v) *
      algebraMap (aux_sym_1256.aux_sym_7932 p) C.aux_sym_5632.K ((x (b.aux_sym_42 v.1.2.2)).coeff 0 - (x (b.aux_sym_42 v.1.2.1)).coeff 0) +
        algebraMap (aux_sym_1256.aux_sym_7932 p) C.aux_sym_5632.K ((x (b.aux_sym_42 v.1.2.1)).coeff 0) := by
    rw [h_step_19466, div_mul_cancel₀ _ h_step_19964, sub_add_cancel]
  have hadj : (aux_sym_1256.aux_sym_7932 p)⟮(b.ringHomDef_94 x.aux_sym_269).auxDef_5747 C.aux_sym_5632 (.inr v)⟯ =
      (aux_sym_1256.aux_sym_7932 p)⟮C.auxDef_236⟯ := by
    refine le_antisymm ((adjoin_simple_le_iff).2 ?_) ((adjoin_simple_le_iff).2 ?_)
    · rw [h_step_19466]
      exact div_mem (sub_mem (mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ _))
        (IntermediateField.algebraMap_mem _ _)
    · rw [htT]
      exact add_mem (mul_mem (mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ _))
        (IntermediateField.algebraMap_mem _ _)
  have h_step_23329 : algebraMap (aux_sym_1256.aux_sym_7932 p)⟮C.auxDef_236⟯ C.aux_sym_5632.K T =
      (b.ringHomDef_94 x.aux_sym_269).auxDef_5747 C.aux_sym_5632 (.inr v) := by
    rw [hT, map_div₀, map_sub, AdjoinSimple.algebraMap_gen, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply, h_step_19466]
  have h_step_50840 : aux_sym_1376 (aux_sym_1256.aux_sym_7932 p) C.aux_sym_5632.ξ ((b.ringHomDef_94 x.aux_sym_269).auxDef_5747 C.aux_sym_5632 (.inr v)) ≠ 0 :=
    (aux_iff_lem_1412 ((b.ringHomDef_94 x.aux_sym_269).aux_lem_20657 C.aux_sym_5632)).1 (hb'.aux_lem_22042 C.aux_sym_5632 _)
  have h_step_21322 : aux_sym_1376 (aux_sym_1256.aux_sym_7932 p) C.aux_sym_5632.ξ C.auxDef_236 =
      algebraMap (aux_sym_1256.aux_sym_7932 p) C.aux_sym_5632.K ((x (b.aux_sym_42 v.1.2.2)).coeff 0 - (x (b.aux_sym_42 v.1.2.1)).coeff 0) *
        aux_sym_1376 (aux_sym_1256.aux_sym_7932 p) C.aux_sym_5632.ξ ((b.ringHomDef_94 x.aux_sym_269).auxDef_5747 C.aux_sym_5632 (.inr v)) := by
    conv_lhs => rw [htT]
    rw [map_add, Derivation.leibniz, Derivation.map_algebraMap, Derivation.map_algebraMap]
    simp only [smul_eq_mul, mul_zero, zero_add, add_zero]
  have hμ : (b.ringHomDef_94 x.aux_sym_269).auxDef_12983 C.aux_sym_5632 (.inr v) = algebraMap (aux_sym_1256.aux_sym_7932 p)⟮C.auxDef_236⟯ C.aux_sym_5632.K
      (aeval T (polyDef_109 (AuxNs150.auxDef_3910 fun l => (x (b.aux_sym_42 l)).coeff 0) v)) := by
    rw [hb'.aeval_eq_lem_70, ← aeval_algebraMap_apply, h_step_23329]
    rfl
  have aux_sym_6996 := eq_div_of_mul_eq (pow_ne_zero _ h_step_50840) (hb'.alg_hom_lem_179 C.aux_sym_5632 sc (.inr v) i)
  have aux_sym_2324 := eq_div_of_mul_eq (pow_ne_zero _ h_step_50840) (hb'.alg_hom_lem_179 C.aux_sym_5632 sc (.inr v) j)
  have hK : (b.ringHomDef_94 x.aux_sym_269).aux_decl_524 C.aux_sym_5632 sc (.inr v) (.inl i) ^ m *
      (b.ringHomDef_94 x.aux_sym_269).aux_decl_524 C.aux_sym_5632 sc (.inr v) (.inl j) =
      ((sc (.inl i) ^ m * sc (.inl j)) • (C.aux_sym_4787 i ^ m * C.aux_sym_4787 j) /
        aux_sym_1376 (aux_sym_1256.aux_sym_7932 p) C.aux_sym_5632.ξ C.auxDef_236 ^ (p + 1)) *
      algebraMap (aux_sym_1256.aux_sym_7932 p)⟮C.auxDef_236⟯ C.aux_sym_5632.K
        (algebraMap (aux_sym_1256.aux_sym_7932 p) (aux_sym_1256.aux_sym_7932 p)⟮C.auxDef_236⟯
          ((x (b.aux_sym_42 v.1.2.2)).coeff 0 - (x (b.aux_sym_42 v.1.2.1)).coeff 0) ^ (p + 1) *
          aeval T (polyDef_109 (AuxNs150.auxDef_3910 fun l => (x (b.aux_sym_42 l)).coeff 0) v) ^ (p + 1)) := by
    rw [map_mul, map_pow, map_pow, ← hμ, ← IsScalarTower.algebraMap_apply, h_step_21322, aux_sym_6996, aux_sym_2324, Algebra.smul_def, ← hm]
    simp only [div_pow, mul_pow, ← pow_mul, pow_add, map_mul, map_pow, aux_sym_4787]
    field_simp
  have aux_sym_6778 : Algebra.trace (aux_sym_1256.aux_sym_7932 p)⟮C.auxDef_236⟯ C.aux_sym_5632.K
      ((b.ringHomDef_94 x.aux_sym_269).aux_decl_524 C.aux_sym_5632 sc (.inr v) (.inl i) ^ m *
        (b.ringHomDef_94 x.aux_sym_269).aux_decl_524 C.aux_sym_5632 sc (.inr v) (.inl j)) =
      C.traceDef_8 (sc (.inl i) ^ m * sc (.inl j)) i j m *
        (algebraMap (aux_sym_1256.aux_sym_7932 p) (aux_sym_1256.aux_sym_7932 p)⟮C.auxDef_236⟯
          ((x (b.aux_sym_42 v.1.2.2)).coeff 0 - (x (b.aux_sym_42 v.1.2.1)).coeff 0) ^ (p + 1) *
          aeval T (polyDef_109 (AuxNs150.auxDef_3910 fun l => (x (b.aux_sym_42 l)).coeff 0) v) ^ (p + 1)) := by
    rw [hK, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    rfl
  apply (algebraMap (aux_sym_1256.aux_sym_7932 p)⟮C.auxDef_236⟯ C.aux_sym_5632.K).injective
  rw [mul_assoc, ← aux_sym_6778, trace_alg_hom_eq_of_intermediate_field_lem_2 hadj.symm, hQ, ← aeval_algebraMap_apply,
    AdjoinSimple.algebraMap_gen, ← aeval_algebraMap_apply, h_step_23329]

end AuxNs4184

end aux_sym_5167.aux_sym_3096
