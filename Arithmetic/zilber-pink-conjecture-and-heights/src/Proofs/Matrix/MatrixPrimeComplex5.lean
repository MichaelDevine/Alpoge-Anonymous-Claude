import Proofs.Valuation.ValuationMvpolyMatrix6
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Matrix.MatrixRingHomSubring6
import Proofs.Matrix.MatrixRingHomPrime2
import Proofs.Derivation.DerivationMatrixIdeal3
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.A
open Matrix AuxStruct54 K
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38 aux_sym_5458 auxDef_8790 AuxStruct121)
variable {D : AuxStruct54} {C : D.AuxNs171} {p d : ℕ} [Fact p.Prime] {e : aux_sym_6649 D C p} {P Q T : aux_sym_3628 e} {y y' : aux_sym_3583 D.n ℝ} {α : aux_sym_5046 D.n ℚ}
  {a a' η : aux_sym_5046 D.n (aux_sym_1633 p)} {c c' : AuxStruct121 e.w C e.s 3} {h h' : aux_sym_5046 e.s.N ℂ}
variable (h3 : 3 < p)
include h3
omit h3
theorem aux_lem_29553 (grp : coprimeDef_27) (aux_sym_3660 : subringComplexDef_3) (aux_sym_7314 : auxDef_6781) (aux_sym_9957 : auxDef_8135) (aux_sym_2674 : ringHomDef_30) (fb : derivationIdealRingHomDef) (aux_sym_5282 : aux_sym_5566.subringDef_17) : auxDef_6625 := fun D C g aux_sym_10991 => by
  obtain ⟨c1, -, grp⟩ := grp D C g aux_sym_10991
  obtain ⟨c2, -, aux_sym_3660⟩ := aux_sym_3660 D C g aux_sym_10991
  obtain ⟨aux_sym_10146, -, aux_sym_2674⟩ := aux_sym_2674 D C g aux_sym_10991
  obtain ⟨aux_sym_10046, -, fb⟩ := fb _ _ g.H g.hH.1
  obtain ⟨aux_sym_4544, -, aux_sym_5282⟩ := aux_sym_5282 _ _ g.H g.hH.1
  refine ⟨c1 + c2 + aux_sym_10146 + aux_sym_10046 + aux_sym_4544 + 3, by omega, fun p _ e he hc => ?_⟩
  obtain ⟨aux_sym_10825, G2, aux_sym_8878, -⟩ := grp p e he (by omega)
  replace aux_sym_3660 := aux_sym_3660 p e he (by omega)
  replace aux_sym_2674 := aux_sym_2674 p e he (by omega)
  subst he
  have h3 : 3 < p := by omega
  have n := of_coprime_lem_7 aux_sym_8878
  refine ⟨fun P o => ?_, fun P Q => ⟨aux_lem_8412, fun r => ⟨aux_lem_6399 h3 r, fun T t => t.elim (aux_lem_15017 h3 r) fun t => ?_,
    fun η => aux_lem_7399 h3 n r⟩⟩, fun P c x h u => ⟨fun η g => ?_, fun Q c' x' h' r v => ?_, fun x' t => aux_exists_lem_293 h3 u (iff_of_ring_hom_lem_3.1 t),
      fun Q => aux_lem_6074 h3 u, fun η g c' x' h' v => ?_⟩⟩
  · obtain ⟨y, a, u, k⟩ := n _ o.2 P.y
    obtain ⟨c, m, x, E, w⟩ := aux_sym_5928 (u.aux_sym_6690 o.1)
    obtain ⟨F, v⟩ := aux_exists_lem_265 (P := (⟨y, a, (1 : aux_sym_5046 e.s.N ℂ) * E⟩ : aux_sym_3628 e)) u
    have t := aux_sym_4421 m v k w
    refine ⟨aux_lem_19898 u u k (aux_sym_7579.aux_sym_169 (u.aux_sym_6690 o.1)), ⟨F, c, x, t⟩, ?_, fun η => aux_eq_lem_7999 h3 n o⟩
    obtain ⟨x', aux_sym_8270⟩ := ring_hom_exists_of_mvpoly_ideal_lem aux_sym_7314 aux_sym_9957 e.toLoc c.t ⟨c.aux_sym_6746, c.aux_sym_7045⟩ c.aux_sym_4369 x
    obtain ⟨Q, ⟨_, _, s, s', j, r⟩, t'⟩ := aux_exists_lem_293 h3 t aux_sym_8270 ((1 : aux_sym_5046 e.s.N e.K).map e.K.subtype)
    obtain ⟨⟨φ, l⟩, ok⟩ := aux_sym_2674 3 c m
    obtain ⟨-, aux_sym_9569, -, aux_sym_4565, -⟩ := aux_sym_7314.2 p e.toLoc
    obtain ⟨⟨G, f, -⟩, wn⟩ := fb ⊤ p e.μ aux_decl_168 (by omega) (aux_sym_6537 _) _ _ _ (ok φ l).1 _ e.ringHomDef_149 x' aux_sym_9569 aux_sym_4565
    obtain ⟨g, ⟨⟨i, -⟩, -⟩, rfl⟩ := (wn G f).1
    refine ⟨Q, (p : e.K) • ((aux_sym_2935 p e.H e.μ e.W * g).map e.W.subtype)⁻¹, aux_lem_19898 (aux_lem_21268 s :) (aux_lem_21268 s') j r, one_mem _, c, x', t', φ, _, l,
      f, ?_⟩
    rw [Matrix.map_one _ (map_zero _) (map_one _), mul_one, smul_mul_assoc, nonsing_inv_mul]
    rw [← isUnit_iff_isUnit_det, Matrix.map_mul, aux_sym_2935, diagonal_map (map_zero _)]
    refine .mul (isUnit_diagonal.2 (Pi.isUnit_iff.2 fun i => ?_)) (i.map e.W.subtype.mapMatrix)
    rw [map_pow, map_natCast, ← e.hϖ]
    exact e.ϖ.isUnit.pow _
  · obtain ⟨_, _, s, s', j, r⟩ := r
    exact ⟨_, _, s, aux_lem_291 (aux_lem_8412 t) s', j, r⟩
  · obtain ⟨y, a, E, w, k, o⟩ := aux_mem_lem_1410 u
    exact aux_lem_30891 h3 n u.1 (aux_lem_11999 w η) (aux_mem_lem_2510 k.1 (G2 g)) o
  · obtain ⟨x'', h'', s, t⟩ := aux_exists_lem_365 h3 u r v
    exact ⟨x'', h'', s, iff_of_ring_hom_lem_3.2 t⟩
  obtain ⟨y, a, E, w, k, o⟩ := aux_mem_lem_1410 u
  obtain ⟨y', a', E', w', k', o'⟩ := aux_mem_lem_1410 v
  obtain ⟨d, cd, α, hk, (rfl : y' = aux_sym_79 α y), (rfl : a' = aux_sym_4055 p α * (a * η)), f⟩ := aux_lem_291 (aux_lem_8412 (aux_lem_11999 w η)) w'
  obtain ⟨j, -, fl, t⟩ := of_coprime_lem_9 h3 u.1 v.1 cd hk o o'
  have aux_sym_5736 : ∀ k ∈ aux_sym_8795 D p 3, k ∈ e.aux_sym_6952 := fun k u => ⟨1, 1, k, u, aux_lem_5485, by rw [aux_eq_lem_7028, one_mul],
    fun _ _ _ _ E _ => ⟨1, one_mem _, by rw [aux_eq_lem_8533, Matrix.mul_one, Matrix.one_mul]⟩⟩
  have I := (aux_sym_10825 e.aux_sym_6952 (.inl (.inr rfl))).2
  have s := (I _ (aux_sym_5736 a k)).2.2 η g
  obtain ⟨d₀, α₀, κ, k₀, hk₀, f₀, aux_sym_9570⟩ := (I _ (aux_sym_5736 _ k')).2.2 _ (I _ s).2.1
  rw [mul_assoc, aux_eq_lem_4967 h3 (G2 s), mul_one] at f₀
  obtain ⟨g₁, m₁, e₁⟩ := aux_sym_9570 c u.1 x y E o
  obtain ⟨g₂, m₂, e₂⟩ := aux_sym_3660 _ _ (aux_lem_5129 (aux_lem_33225 hk₀) hk) (by rwa [aux_eq_lem_7517, f₀, ← mul_assoc, aux_eq_lem_12667 hk₀, one_mul]) c u.1 x y E o
  obtain ⟨g₃, m₃, rfl⟩ := e.fld_1150.aux_sym_9570 3 3 c u.1 c' v.1 _ _ _ _ _ _ o o'
  refine ⟨j.map e.w.V.subtype, (aux_sym_5282 ⊤ ℂ e.w.V (aux_lem_23501 e.toLoc (by omega)) _ ?_).1 fun i i' => (j i i').2, fun i i' l => ?_,
    eq_of_complex_lem_511 o (f.symm.trans ((Matrix.mul_assoc _ _ _).trans (by rw [t, Matrix.mul_assoc])))⟩
  · rw [eq_of_complex_lem_511 o (t.symm.trans (show _ = g₃ * (g₁ * g₂) * E by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← e₂, ← Matrix.mul_assoc g₁, ← e₁, Matrix.mul_assoc, ← aux_eq_lem_12289,
        ← mul_assoc, aux_eq_lem_8832 hk₀, one_mul]))]
    exact mul_mem m₃ (mul_mem m₁ m₂)
  · have := e.hH.2.2 i
    have := e.hH.2.2 i'
    exact (congrArg e.w.V.subtype (fl i i' (Fin.lt_def.2 (by omega)))).trans (map_zero _)
end aux_sym_6671.aux_sym_4504.A
