import Proofs.Valuation.ValuationMatrixDetIff
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Matrix.MatrixRingHomPrime2
import Proofs.Matrix.MatrixFinsetCard16
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix36
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504
open Matrix AuxStruct54
section
variable {n l : ℕ} {H : aux_sym_7836.AuxNs4060 n l} {Λ : aux_sym_5566.AuxStruct24 l} {μ : Fin l → ℤ} {R : Type} [CommRing R] {g g' : aux_sym_5046 n R}
end
section
variable {p : ℕ} {e : Loc p} {Λ : aux_sym_5566.AuxStruct24 e.l} {b h h' : aux_sym_5046 e.s.N e.K}
end
variable {D : AuxStruct54} {C : D.AuxNs171} {p : ℕ} [Fact p.Prime] {e : aux_sym_6649 D C p}
omit [Fact p.Prime] in
theorem aux_lem_7868 (good : ringHomSubringComplexDef_3) (grp : coprimeDef_27) (red : auxDef_6625) (aux_sym_847 : auxDef_715) (aux_sym_2177 : ringHomDef_84) (aux_sym_8326 : auxDef_9384) (aux_sym_4405 : auxDef_10141) (aux_sym_9205 : auxDef_8612) : auxDef_11100 :=
    fun D C g aux_sym_10991 => by
  obtain ⟨cG, hG, good⟩ := good g.toAuxStruct242
  obtain ⟨c1, -, grp⟩ := grp D C g aux_sym_10991
  obtain ⟨c2, -, red⟩ := red D C g aux_sym_10991
  obtain ⟨aux_sym_10146, -, aux_sym_847⟩ := aux_sym_847 D C g aux_sym_10991
  obtain ⟨aux_sym_10046, -, aux_sym_2177⟩ := aux_sym_2177 D C g aux_sym_10991
  obtain ⟨aux_sym_4544, -, aux_sym_8326⟩ := aux_sym_8326 D C g aux_sym_10991
  obtain ⟨aux_sym_6327, -, aux_sym_4405⟩ := aux_sym_4405 D C g aux_sym_10991
  obtain ⟨aux_sym_6317, -, aux_sym_9205⟩ := aux_sym_9205 D C g aux_sym_10991
  obtain ⟨aux_sym_5270, aux_sym_6142⟩ : ∃ aux_sym_5270, aux_sym_5270 = c1 + c2 + aux_sym_10146 + aux_sym_10046 + aux_sym_4544 + aux_sym_6327 + aux_sym_6317 + cG + 3 := ⟨_, rfl⟩
  have := aux_sym_4729.Y.aux_sym_6738.aux_sym_3724 aux_sym_6142.le
  have hk : 0 < cG * aux_sym_5270 := Nat.mul_pos hG (by omega)
  have le : aux_sym_5270 ≤ cG * (cG * aux_sym_5270) := (Nat.le_mul_of_pos_left _ hG).trans (Nat.le_mul_of_pos_left _ hG)
  refine ⟨cG * (cG * aux_sym_5270), Nat.mul_pos hG hk,
    fun p hp e eg hc c₀ Y aux_sym_886 Λ P b γ ϱ B ⟨_, ⟨h₀, hW, _, _, m0⟩, σb, h_step_28931, aux_sym_4629, _⟩ aux_sym_7898 t1 t2 hB => ?_⟩
  have aux_sym_4684 := aux_lem_16213 (p := p) (c := cG) hk
  generalize cG * (cG * aux_sym_5270) = c at *
  have gi := (grp p e eg (by omega)).1 _ (.inl (.inr rfl))
  obtain ⟨-, -, aux_sym_1252⟩ := red p e eg (by omega)
  obtain ⟨n1, aux_sym_6544⟩ := aux_sym_847 p e eg (by omega)
  replace aux_sym_2177 := aux_sym_2177 p e eg (by omega)
  have σ := e.hH.1
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.out.one_lt
  obtain ⟨h₁, x1, sz, fx, ⟨f, aux_sym_1305, f1, f2, aux_sym_2616⟩, aux_sym_987, aux_sym_10449⟩ := good p e.toLoc (congrArg AuxStruct292.toAuxStruct242 eg) (by omega) Λ b ϱ B aux_sym_7898 t1 t2 hB
  have hb : b ∈ aux_sym_5566.G e.H Λ ⊤ := by
    obtain ⟨-, k, a, k', a', d⟩ := aux_sym_7898
    rw [inv_one, Matrix.one_mul, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one] at d
    exact d ▸ mul_mem (mul_mem (aux_lem_22657 le_rfl le_top a) (aux_sym_5566.aux_lem_7219 (aux_sym_5566.aux_mem_lem_1549 _ trivial trivial))) (aux_lem_22657 le_rfl le_top a')
  obtain ⟨Q, y⟩ := aux_sym_886.ex (c * (B + 1)) P h₀ b h₁ m0 (let ⟨a, k, c, k', c', d⟩ := x1
    ⟨aux_lem_22657 le_top le_rfl a, k, aux_lem_22657 le_top le_rfl c, k', aux_lem_22657 le_top le_rfl c', d⟩) fun i j => by
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.mul_le_mul_right (B + 1) (show cG ≤ c by omega))
      rw [hr, pow_add, Matrix.mul_apply, Finset.mul_sum]
      exact sum_mem fun k _ => by
        rw [mul_comm (h₀⁻¹ i k), mul_mul_mul_comm]
        exact mul_mem (sz k j) (mul_mem (pow_mem (natCast_mem _ p) r) (aux_sym_5566.aux_mem_lem_2079 (e.aux_sym_105 (by omega)) (aux_lem_26682 σ hW).1 i k))
  obtain ⟨h'', aux_sym_3042, s1⟩ := aux_sym_886.mk' _ _ _ _ _ _ m0 y
  obtain ⟨h, hΛ, s2, k, aux_sym_6175, aux_sym_6527⟩ := aux_eq_lem_4860 (aux_lem_13175 hb σb x1 (c * (B + 1)))
  obtain ⟨Δ, rfl⟩ := aux_sym_8326 p e eg (by omega) Λ Q h'' b h aux_sym_3042 (s1.symm.trans s2) hΛ ⟨k, aux_sym_6175, aux_sym_6527⟩
  obtain ⟨w, hw, aux_sym_10449⟩ := aux_sym_10449 (c * (B + 1))
  obtain ⟨z, aux_sym_7392, aux_sym_490, aux_sym_403⟩ := aux_sym_10449 _ hΛ s2 ⟨k, aux_lem_22657 le_top le_rfl aux_sym_6175, aux_sym_6527⟩
  have aux_sym_6713 : (0 : ℝ) < cG := Nat.cast_pos.2 hG
  obtain ⟨Z, ev, g', h_step_53987, aux_sym_8639, on, fg⟩ := aux_sym_4405 p e eg (by omega) Λ Q Δ z (p ^ (-1 / cG : ℝ)) aux_sym_7392 (fun i =>
    le_of_pow_le_pow_left₀ hG.ne' (by positivity) (by
      rw [← Real.rpow_natCast (p ^ _), ← Real.rpow_mul p.cast_nonneg, div_mul_cancel₀ _ aux_sym_6713.ne', Real.rpow_neg_one]; exact aux_sym_490 i))
    (by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le p1.le (by rw [le_div_iff₀ aux_sym_6713]; linarith [(Nat.one_le_cast (α := ℝ)).2 hG]))
    (by
      rw [← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul p.cast_nonneg]
      refine Real.rpow_lt_rpow_of_exponent_lt p1 ?_
      rw [div_mul_eq_mul_div, div_lt_iff₀ aux_sym_6713]
      linarith [(Nat.cast_lt (α := ℝ)).2 (show cG < p - 1 by omega)])
  have az := on.2.2.2.2.2
  have h_step_14061 := of_subring_lem_10 σ t1.1
  have aux_sym_10248 := of_subring_lem_10 σ on.2.2.2.2.1
  have h_step_19516 := ((of_subring_lem_10 σ hΛ).map e.K.subtype.mapMatrix).mul (aux_lem_24209 aux_sym_7392)
  have aux_sym_849 : aux_sym_8988 e.H e.μ (ϱ * w) (g' * Δ.k.map fun f => (ev f).1) :=
    ((aux_sym_8988.aux_decl_157 (h_step_14061.mul (of_subring_lem_10 σ hw.1)) h_step_19516 (by rw [← Matrix.mul_assoc]; exact aux_sym_403)).trans (aux_sym_8988.aux_decl_157 aux_sym_10248 h_step_19516 fg).symm).trans
      ⟨aux_sym_10248, _, Δ.iso.1.1.map (e.w.V.subtype.comp ev).mapMatrix, Δ.iso.2.1.map (e.w.V.subtype.comp ev), rfl⟩
  have aux_sym_5369 : ∀ η ∈ e.aux_sym_6952, ∀ c x h, aux_sym_6738 (Z.aux_decl_212 η) c x h → aux_sym_8988 e.H e.μ h (ϱ * w) := fun η m c x h a =>
    let ⟨k, a, b, d⟩ := (aux_sym_1252 _ _ _ _ az).2.2.2.2 η m c x h a
    aux_sym_8988.trans ⟨isUnit_of_mul_isUnit_left (d ▸ aux_sym_849.u), k, of_subring_lem_10 σ a, b, d⟩ aux_sym_849.symm
  have h_step_30457 : ∀ n : ℕ, γ ^ n ∈ e.aux_sym_6952 ∧ γ ^ n ∈ aux_sym_8795 D p 3 := fun n => by
    have : γ ^ n ∈ aux_sym_8795 D p 3 := Nat.rec (pow_zero γ ▸ K.aux_mem_lem_2615) (fun n ih => pow_succ γ n ▸ K.aux_lem_15787 ih h_step_28931) n
    exact ⟨aux_mem_lem_2506 this, this⟩
  have it : ∀ n : ℕ, ∃ Q', aux_sym_8668 (e.v.σ ^ n) Q Q' ∧ Y (c * (B + 1)) (P.aux_decl_212 (γ ^ n)) (h₁.map (e.σ ^ n : e.K ≃+* e.K)) Q' := fun n => by
    induction n with
    | zero =>
      obtain ⟨-, _, _, a, -⟩ := aux_sym_3042
      exact ⟨Q, aux_lem_27051 a, by rw [pow_zero, aux_eq_lem_9541]; exact y⟩
    | succ n ih =>
      obtain ⟨Q', a, a'⟩ := ih
      obtain ⟨_, _, _, _, -, a2, -⟩ := id a
      have aux_sym_5336 := aux_sym_2177 1
      rw [pow_one] at aux_sym_5336
      obtain ⟨Q'', a3⟩ := (aux_sym_5336 Q').1 _ _ _ a2
      refine ⟨Q'', ((aux_sym_2177 n Q).2 _ a).2.2.2.1 _ a3, ?_⟩
      rw [pow_succ', pow_succ', ← aux_eq_lem_12382]
      exact aux_sym_886.aux_sym_4629 _ _ _ _ _ _ a' (((aux_sym_5336 P).2 _ aux_sym_4629).2.1 _ (h_step_30457 n).1) a3
  refine ⟨f * cG, h₁, Q, Z, Δ, ⟨y, x1⟩, ⟨h_step_53987, ev, g', on.1, on.2.1, fun i => (on.2.2.1 i).trans (Real.rpow_le_rpow_of_exponent_le p1.le ?_),
    Real.rpow_lt_one_of_one_lt_of_neg p1 (div_neg_of_neg_of_pos neg_one_lt_zero (Nat.cast_pos.2 (by omega))), on.2.2.2.2⟩,
    ⟨_, _, _, az, aux_sym_849.u, L.aux_sym_10576.mul ((aux_sym_10533 σ ℂ).aux_lem_22736 on.2.2.2.2.1).2 (aux_lem_29620 Δ.iso.1.2 (e.w.V.subtype.comp ev))⟩, fun η j pp aux_sym_2646 => ?_, Nat.mul_pos aux_sym_1305 hG, ?_, (mul_dvd_mul f2 (dvd_mul_right _ _)).trans aux_sym_4684, fun i => ?_⟩
  · rw [neg_div, neg_div]
    exact neg_le_neg (one_div_le_one_div_of_le aux_sym_6713 (Nat.cast_le.2 (by omega)))
  · have h1 := aux_sym_886.uniq _ _ _ _ _ _ _ (aux_sym_886.hk _ _ _ _ η pp.1.1 y) (aux_sym_886.fr _ _ _ _ j pp.1.2.1 y) pp.1.2.2 (fx j aux_sym_2646 (aux_lem_9518 h_step_14061 aux_sym_2646 pp.2.2))
    have h2 := (n1 _ _ ((n1 _ _ (n1 _ _ ((n1 _ _ aux_sym_8639).2.2.1 η pp.1.1)).1).2.1 _ (.inl h1))).2.1 _ (.inl ((n1 _ _ aux_sym_8639).2.2.2.1 j))
    obtain ⟨c', x', h', a'⟩ := (aux_sym_1252 _ _ _ _ az).1 η pp.1.1
    have h3 := (of_ring_hom_complex_lem_46 (μ := e.μ) σ hw aux_sym_2646.2 (RingHom.id ℂ)).left h_step_14061
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (aux_lem_13553 h_step_14061).1, Matrix.one_mul, Matrix.mul_assoc] at h3
    have h4 := ((aux_sym_5369 η pp.1.1 _ _ _ a').trans h3).trans (aux_sym_849.left ((of_subring_lem_10 σ pp.1.2.1).map e.K.subtype.mapMatrix))
    exact (n1 _ _ h2).2.2.2.2 _ _ _ _ _ _ a' (az.aux_sym_53 j) h4.1 h4.f
  · exact (Nat.mul_le_mul f1 (show cG ≤ p by omega)).trans (pow_succ p cG ▸ Nat.pow_le_pow_right hp.out.pos (by omega))
  · have aux_sym_7098 := aux_sym_2616.aux_decl_214 (cG * i)
    have aux_sym_9222 := ring_hom_complex_mem_lem h_step_14061 aux_sym_987 (f * i)
    rw [← pow_mul, mul_left_comm, ← mul_assoc f] at aux_sym_9222
    rw [← mul_assoc] at aux_sym_7098
    generalize f * cG * i = n at *
    obtain ⟨Q', a, a'⟩ := it n
    have h1 := aux_sym_886.uniq _ _ _ _ _ _ _ (aux_sym_886.hk _ _ _ _ _ (h_step_30457 n).1 y) a' ((n1 _ _ (aux_sym_6544 _ _ _ m0).1).2.2.1 _ (h_step_30457 n).1) aux_sym_7098
    obtain ⟨Z', aux_sym_7014⟩ := (aux_sym_2177 n Z).1 _ _ _ az
    have h2 := (n1 _ _ ((n1 _ _ (n1 _ _ ((n1 _ _ aux_sym_8639).2.2.1 _ (h_step_30457 n).1)).1).2.1 _ (.inl h1))).2.1 _
      (.inl ((((aux_sym_2177 n Q).2 _ a).1 _ _ aux_sym_7014).2.2 aux_sym_8639))
    obtain ⟨c', x', h', a1⟩ := (aux_sym_1252 _ _ _ _ az).1 _ (h_step_30457 n).1
    obtain ⟨c₂, x₂, x₃, h₂, a2, a3, -, y', u, u', E, m, aux_sym_6587, d₂, cd₂, α₂, k₂, e1, e2, -⟩ := aux_sym_7014
    have h3 := (of_ring_hom_complex_lem_46 (μ := e.μ) σ hw aux_sym_9222 (e.v.σ ^ n : ℂ ≃+* ℂ).toRingHom).left h_step_14061
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (aux_lem_13553 h_step_14061).1, Matrix.one_mul] at h3
    have h5 := ((aux_sym_5369 1 gi.1 _ _ _ (by rw [aux_eq_lem_9541]; exact a2)).map (e.v.σ ^ n : ℂ ≃+* ℂ).toRingHom).symm
    rw [Matrix.map_mul] at h5
    have h4 := ((aux_sym_5369 _ (h_step_30457 n).1 _ _ _ a1).trans h3).trans h5
    obtain ⟨d₁, cd₁, α₁, k₁, aux_sym_7858, aux_sym_755, -⟩ := (n1 _ _ h2).2.2.2.2 _ _ _ _ _ _ a1 a3 h4.1 h4.f
    have aux_sym_838 : 3 < p := by omega
    obtain ⟨u'', aux_sym_2527, h_step_46877⟩ := aux_sym_9205 p e eg (by omega) n _ _ _ m
    obtain rfl : u' = u'' := eq_of_prime_lem_114 hp.out aux_sym_838 fun M l => aux_sym_2605.2 fun q =>
      (aux_sym_2605.1 (aux_sym_6587 M l.1 l.2.2) q).symm.trans (aux_sym_2605.1 (h_step_46877 M l.1 l.2.2) q)
    have aux_sym_6595 : aux_sym_4055 p (α₁⁻¹ * α₂) * (u' * Z.a) = Z.a * γ ^ n := by
      rw [aux_eq_lem_7517, Matrix.mul_assoc, ← show Z'.a = aux_sym_4055 p α₂ * (u' * Z.a) from e2, aux_sym_755, ← Matrix.mul_assoc, K.aux_eq_lem_12667 k₁, Matrix.one_mul]
      rfl
    have aux_sym_10895 := K.aux_lem_15787 aux_sym_2527 h_step_53987
    obtain ⟨γ₀, aux_sym_7933, aux_sym_8197⟩ := K.aux_lem_24660 (K.aux_lem_5129 (K.aux_lem_33225 k₁) k₂) (cd₁.mul_left cd₂) three_pos (K.aux_sym_10146 aux_sym_838) (by
      rw [← Matrix.mul_one (aux_sym_4055 p _), ← K.aux_eq_lem_4967 aux_sym_838 aux_sym_10895.1, ← Matrix.mul_assoc, aux_sym_6595]
      exact K.aux_lem_15787 (K.aux_lem_15787 h_step_53987 (h_step_30457 n).2) (K.aux_lem_17792 aux_sym_838 aux_sym_10895))
    have h_step_33036 : Z.y = aux_sym_47 γ₀ y' := by
      rw [← K.aux_eq_lem_2869, ← aux_sym_8197, aux_lem_12298, ← show Z'.y = AuxNs6498.aux_sym_79 α₂ y' from e1, aux_sym_7858, ← aux_lem_12298, K.aux_eq_lem_14076 k₁, aux_lem_7875]
      rfl
    refine ⟨fun N => γ₀.1 * u N, aux_sym_4055 p (aux_sym_5088 γ₀) * u', C.mul _ (RingEquiv.refl ℂ) _ _ _ _ (fun _ => γ₀.1) m
      ((C.one _ (C.wf _ _ _ _ m).2.1 _ _).2 ⟨γ₀, aux_sym_7933, h_step_33036, fun _ _ i j => by simp⟩), fun M a a' => aux_sym_2605.2 fun q => ?_,
      by rw [← aux_sym_8197, Matrix.mul_assoc, aux_sym_6595]⟩
    rw [show AuxNs6498.aux_sym_3395 (γ₀.1 * u M) = aux_sym_5088 γ₀ * AuxNs6498.aux_sym_3395 (u M) from aux_eq_lem_7136 _ _, aux_eq_lem_7517]
    exact (aux_lem_8454 (norm_nonneg _)).aux_sym_828 (aux_sym_2605.1 (aux_sym_6587 M a a') q) (norm_nonneg _) (K.aux_lem_24390 _) aux_sym_6587.int
end aux_sym_6671.aux_sym_4504
