import Proofs.IntermediateField.IntermediateFieldMatrixSubmoduleEq14
import Proofs.Polynomial.PolyMatrixSubmoduleEq10
import Proofs.Matrix.MatrixSubmoduleLinearMapMem3
import Proofs.Matrix.MatrixRingHomSubgroup5

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5162.AuxNs4929
open Matrix aux_sym_6671.aux_sym_4504 aux_sym_6671.aux_sym_4504.aux_sym_6424 aux_sym_6671.aux_sym_4504.K aux_sym_6671.L aux_sym_6671.aux_sym_5162.Q Filter Topology
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38)
open Lie (AuxNs120)
variable {D : AuxStruct54} {C : D.AuxNs171} {s : AuxStruct242} {E : aux_sym_2504 s D} {q c : aux_sym_5046 s.s.N ℂ} {x y : aux_sym_3583 D.n ℝ} {Z a z : aux_sym_3583 s.s.N ℂ} {Λ : aux_sym_5566.AuxStruct24 s.l}
  {U : aux_sym_5898 D.n} {t : aux_sym_3583 D.n ℤ} {N M : ℕ} {θ : aux_sym_5046 D.n ℚ} {K : IntermediateField ℚ ℂ} {g : AuxNs6498.DerivationMatrixDetStruct C s.s K N} {ξ : g.R →+* ℂ}
  {σ : ℂ ≃+* ℂ} {u : ℕ → aux_sym_5046 D.n ℤ}

theorem aux_decl_759 (f : FiniteDimensional ℚ K) (on : g.aux_sym_7508 ξ y E) (h : ∀ r, σ (ξ r) = ξ r) : ∀ b ∈ K, σ b = b := fun b m => by
  have : NumberField K := ⟨⟩
  obtain ⟨p, r, -, e⟩ := IsFractionRing.div_surjective (NumberField.RingOfIntegers K) (⟨b, m⟩ : K)
  have k := (g.all ξ).1 ⟨y, E, on⟩
  rw [show b = ξ (g.o p) / ξ (g.o r) by rw [k, k]; exact congrArg Subtype.val e.symm, map_div₀, h, h]
theorem aux_sym_6215 (on : g.aux_sym_7508 ξ y E) (h : ∀ r, σ (ξ r) = ξ r) (e : σ (C.ζ 3) = C.ζ 3) : ∃ u, C.AuxNs1714 σ y y u := by
  obtain ⟨⟨x, u, m, c⟩, k⟩ := (C.ex 3 σ three_pos dvd_rfl e).imp_left (· y (aux_lem_900 on).1)
  obtain ⟨aux_sym_2778, x1, r, aux_sym_6612, k⟩ := k y x u m c
  have n := (aux_ne_zero_lem_481 on).1
  have n' := mul_ne_zero aux_sym_6612 (σ.map_ne_zero_iff.2 n)
  obtain ⟨γ, l, rfl⟩ := ((aux_sym_5404 C).sep x x1 y aux_sym_2778).1 ⟨_, div_ne_zero n n', funext fun b => by
    rw [k, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← (g.fr _ _ _ on).2.2.1 b, map_mul, h, mul_left_comm r,
      mul_left_comm, div_mul_cancel₀ _ n']⟩
  exact ⟨_, ((aux_sym_2902.aux_lem_419 D (aux_sym_2902.auxDef_13783 C) σ _ x u m).2.2.1 γ l).1⟩
theorem aux_lem_32014 {w} (a : AuxNs120 s.H.L q) (f : AuxNs6441 s.H s.μ q) (h : aux_sym_5109 s (q * E) (q *ᵥ Z) w) : aux_sym_5109 s E Z w := by
  refine ⟨a.1.mul_left_cancel (((show SemiconjBy _ _ _ from a.2 Z).pow_right 3).eq.trans (by rw [h.1, zero_mul, mul_zero])),
    h.2.mono fun z p => aux_iff_lem_1267.1 ?_⟩
  have := aux_lem_1256 (aux_iff_lem_1267.2 p) (aux_lem_28887 (aux_decl_274 a)).1 (aux_lem_100 f (det_lem_27 (aux_decl_274 a)))
  rwa [← mulVec_smul, ← mulVec_neg, ← Matrix.mul_assoc _ q, show ex s.H _ * q = q * ex s.H (-(z • Z)) by
    rw [ex, ex, mul_add, mul_add, add_mul, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, pow_two, pow_two, ← mul_assoc, a.2,
      mul_assoc _ q, a.2, mul_assoc], ← Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ (det_lem_27 (aux_decl_274 a))] at this
theorem of_ring_hom_complex_lem_16 (σ : ℂ ≃+* ℂ) (h : AuxNs1402 s.H s.μ Λ Z) : AuxNs1402 s.H s.μ Λ (σ ∘ Z) := fun i e => h i (σ.map_ne_zero_iff.1 e)
theorem of_ring_hom_complex_lem_15 (σ : ℂ ≃+* ℂ) (h : aux_sym_6854 s Λ a) : aux_sym_6854 s Λ (σ ∘ a) := fun Z l i w e => h _ (of_ring_hom_complex_lem_16 σ.symm l) i w fun k => e (by
  have := congrFun (aux_eq_lem_1058 σ.toRingHom (ex s.H (-(σ.symm ∘ Z))) a) i
  rw [(aux_sym_1573 s).aux_eq_lem_8174, show σ.toRingHom ∘ (-(σ.symm ∘ Z)) = -Z from funext fun j => by simp] at this
  exact this.trans ((congrArg σ k).trans (map_zero σ)))
theorem aux_subset_lem_140 {S : aux_sym_10109} (aux_sym_4629 : finrankDef_51) (aux_sym_8463 : aux_sym_2902.auxDef_10222) (m : (S.C D).AuxNs1714 σ y y u) (T : D.AuxNs458 U y) (M0 : 0 < M) (aux_sym_7414 : 3 ∣ M) :
    aux_sym_9078.F.aux_sym_4418 ((S.C D).aux_sym_2561 σ u M) (aux_sym_1032 (D.aux_sym_5807 M) (D.aux_sym_179 U y)) ⊆ aux_sym_1032 (D.aux_sym_5807 M) (D.aux_sym_179 U y) := by
  obtain ⟨U', -, aux_sym_741, rk, -, h⟩ := (aux_sym_4629 S D σ y y u m).2.2 U T
  obtain ⟨⟨u', w, -⟩, -, -, k⟩ := aux_sym_2902.aux_lem_419 D (aux_sym_2902.auxDef_13783 _) σ y y u m
  obtain rfl : U = U' := Submodule.eq_of_le_of_finrank_le (inf_eq_left.1 (Submodule.eq_of_le_of_finrank_le inf_le_left
    (aux_sym_2902.k D u u' w _ _ (inf_idem U ▸ ((aux_sym_2902.k D u u' w _ _ (aux_sym_8463 D _ σ y u U m T)).2.1 _ _ aux_sym_741).1 :)).1)) rk.le
  rintro z ⟨_, ⟨β, b, x, n, rfl⟩, r⟩
  obtain ⟨x', n', v, mv, h⟩ := h x n
  obtain ⟨γ, l, e, c⟩ := h M M0
  obtain ⟨x₁, n₁, rfl⟩ := e.ge n'
  have := ((aux_sym_2902.aux_lem_419 D (aux_sym_2902.auxDef_13783 _) σ _ _ v mv).2.2.1 _ (inv_mem l)).1
  rw [← aux_sym_10665.P.aux_sym_10662, inv_mul_cancel, aux_sym_10665.P.aux_sym_324] at this
  obtain ⟨δ, d, _, rfl, rfl⟩ := ((k M x x₁ M0 aux_sym_7414 ⟨_, this, by
    simpa only [Units.inv_mul_cancel_left] using aux_lem_7282 γ⁻¹.1 c⟩).2 _ z r).1 ⟨β, b, x, rfl, rfl⟩
  exact ⟨δ, d, _, n₁, rfl⟩
theorem aux_subset_lem_75 (aux_sym_5655 : F.AuxNs5713) (aux_sym_6849 : F.aux_sym_11004) (aux_sym_3939 : F.compactDef_3) (T : D.AuxNs458 U y) {B : Set (aux_sym_3583 D.n ℝ)} (m : y ∈ B)
    (h : ∀ M, 0 < M → ∃ γ ∈ D.aux_sym_5807 M, B ⊆ aux_sym_47 γ '' D.aux_sym_179 U y) : B ⊆ D.aux_sym_179 U y := by
  have f := (aux_sym_3939 D U y T.1).1 {y} (Set.singleton_subset_iff.2 T.1.1) isCompact_singleton
  obtain ⟨Y, r⟩ : ∃ Y, ∀ M, 0 < M → ∃ γ ∈ D.aux_sym_5807 M, B ⊆ Y ∧ aux_sym_47 γ '' D.aux_sym_179 U y = Y := by
    by_contra! c
    choose M p k using c
    obtain ⟨γ, l, b⟩ := h _ (Finset.prod_pos fun a (_ : a ∈ f.toFinset) => p a)
    exact k _ γ (aux_sym_10111 (Finset.dvd_prod_of_mem _ (f.mem_toFinset.2 ⟨⟨γ, (aux_iff_lem_611.1 l).1, rfl⟩, y, b m, rfl⟩)) l) b rfl
  have k := fun {M γ} (l : γ ∈ D.aux_sym_5807 M) => aux_sym_6849 D D _ U y (aux_lem_9989 (aux_lem_11085 l)) T.1
  simp only [show ∀ γ : aux_sym_5527 D.n, (aux_sym_4062 (aux_sym_5088 γ)).mulVec = aux_sym_47 γ from fun γ => funext (aux_eq_lem_2869 γ)] at k
  obtain ⟨δ, d, b, rfl⟩ := r 1 one_pos
  have c : AuxNs339 (fun _ => 1) U (U.map (aux_sym_5088 δ).mulVecLin) := fun M p v n => by
    obtain ⟨γ, l, -, e⟩ := r M p
    exact ⟨γ.1 *ᵥ v, ((aux_sym_5655 D _ _).2 ((k l).2.2.2.2 T)).2.2 _ _ (k d).1 ((k l).2.1.symm.trans (e.trans (k d).2.1)).le
      ⟨_, n, (aux_sym_2902.aux_eq_lem_11509 _ _).symm⟩, aux_sym_2902.aux_lem_32960 (aux_sym_2902.aux_lem_4726 (aux_iff_lem_611.1 l).2) v⟩
  rw [(k d).2.1, ← Submodule.eq_of_le_of_finrank_le (fun v n => aux_sym_2902.aux_iff_lem_1497.1 (by
    simpa [aux_sym_2902.aux_lem_25729] using (aux_sym_2902.aux_iff_lem_713 (.const 1)).1 c _ (aux_sym_2902.aux_iff_lem_1497.2 n))) (Submodule.finrank_map_le _ U)] at b
  exact fun v n => ⟨(b n).1, sub_sub_sub_cancel_right v y _ ▸ sub_mem (b n).2 (b m).2⟩

theorem aux_sym_7940 (aux_sym_4629 : finrankDef_51) (aux_sym_8463 : aux_sym_2902.auxDef_10222) (aux_sym_7413 : auxDef_10135) (aux_sym_4870 : auxDef_9491) (aux_sym_10622 : auxDef_4396) (aux_sym_5655 : F.AuxNs5713) (aux_sym_6849 : F.aux_sym_11004) (aux_sym_3939 : F.compactDef_3) (ta : auxDef_9208)
    (ln : complexAnalyticNhdsDef_3) (aux_sym_1028 : auxDef_13910) (aux_sym_4002 : eventuallyNhdsDef_12) (aux_sym_7356 : auxDef_2341) (gt : complexDef_303) (kt : mvpolyComplexEvalDef_30) (aux_sym_3044 : ringHomComplexEventuallyDef) (S : aux_sym_10109) : matrixRingHomComplexDef_13 S := by
  intro D G aux_sym_10991 g hg ξ y E U t σ on ge hσ z hz
  have aux_sym_8265 := G.aux_sym_7617.2.2.2
  have p := aux_lem_900 (s := G.toAuxStruct242) on
  obtain ⟨q, aux_sym_1323, aux_sym_1492, Λ, A⟩ := aux_sym_7356 D _ E y p U t ge
  have aux_sym_1323 := of_subring_complex_lem_8 aux_sym_1323
  refine (aux_sym_8241 gt A aux_sym_1323.1).2 ⟨?_, ?_⟩
  · obtain ⟨θ, N, -, T⟩ := (ta D).choose_spec y p.1 t (∑ i, (t i).natAbs) (fun i => by
      rw [Int.abs_eq_natAbs]; exact_mod_cast Finset.single_le_sum (f := fun i => (t i).natAbs) (by simp) (Finset.mem_univ i)) (aux_lem_313 ge)
    obtain ⟨f, c, -, -, e, k⟩ := aux_sym_5344 T p (aux_lem_313 ge)
    have hK := aux_decl_759 aux_sym_8265.fin.2.1 on hσ
    obtain ⟨u, m⟩ := aux_sym_6215 on hσ (hK _ aux_sym_8265.fin.2.2)
    obtain ⟨u', w, -⟩ := (aux_sym_2902.aux_lem_419 D (aux_sym_2902.auxDef_13783 _) σ y y u m).1
    obtain ⟨Q, rfl⟩ := Algebra.adjoin_singleton_eq_range_aeval ℚ (ad D.L ℚ (aux_sym_7755 t)) ▸ T.2.1
    have aux_sym_4166 : σ.toRingHom.comp ξ = ξ := RingHom.ext hσ
    have := aux_decl_336 p (e.symm.trans (aux_sym_8265.aux_sym_7594 g hg g hg σ N _ _ ξ ξ y y E E E E u u c hK T.1 m (f.symm ▸ m) ((aux_sym_2902.aux_sym_3262 D u u' w).2.2.2 _ _ Q
      ((aux_sym_2902.aux_sym_3262 D u u' w).1 _ _ ⟨1, t, t, one_pos, by simp, by simp, fun N p i => aux_sym_7413 D _ σ y u m t (aux_lem_313 ge) N i p⟩).2.2.2.2.1)
      on (f.symm ▸ on) (aux_sym_4166.symm ▸ on) (f.symm ▸ aux_sym_4166.symm ▸ on) e))
    have h := (k z).1 ((aux_sym_8241 gt A aux_sym_1323.1).1 hz).1
    rw [sub_mulVec, sub_eq_zero, one_mulVec] at h
    rw [k, sub_mulVec, sub_eq_zero, one_mulVec, this]
    exact (aux_eq_lem_1058 σ.toRingHom c z).trans (congrArg _ h)
  have hτ : ∀ r, σ.symm (ξ r) = ξ r := fun r => σ.symm_apply_eq.2 (hσ r).symm
  have ζ := aux_decl_759 aux_sym_8265.fin.2.1 on hτ _ aux_sym_8265.fin.2.2
  obtain ⟨u, m⟩ := aux_sym_6215 on hτ ζ
  obtain ⟨V, -, T, e⟩ := (aux_sym_5655 D U y).1 (aux_lem_4423 ge.1)
  obtain ⟨f1, -, f2⟩ := aux_sym_4002 D _ U t y Λ _ A
  have r1 := of_ring_hom_lem_48 aux_sym_1323 σ.symm.toRingHom
  have r2 := aux_decl_667 aux_sym_1492 σ.symm.toRingHom
  have aux_sym_1252 := aux_eq_lem_1058 σ.symm.toRingHom q
  generalize q.map σ.symm.toRingHom = r at r1 r2 aux_sym_1252
  have p' := aux_lem_1256 p r1.1 r2
  have i : ∀ v : aux_sym_3583 G.s.N ℂ, σ.symm.toRingHom ∘ σ ∘ v = v := fun v => funext fun j => σ.symm_apply_apply _
  have aux_sym_4565 : aux_sym_6424 G.toAuxStruct242 Λ (r * E) ⊆ D.aux_sym_179 U y := e ▸ aux_subset_lem_75 aux_sym_5655 aux_sym_6849 aux_sym_3939 T ⟨0, fun _ b => (b rfl).elim, p'⟩ fun M M0 => by
    have M0 : 0 < 3 * M := by omega
    have aux_sym_7414 := dvd_mul_right 3 M
    have b := ((S.C D).base _ M0 aux_sym_7414).1
    refine (aux_sym_1028 D _ _ y p' Λ (3 * M) V y T.1 fun Z w' l L' => ?_).imp fun γ => .imp_left fun h => aux_sym_10111 (dvd_mul_left M 3) h
    obtain ⟨w, L⟩ := ((ln D _ _ y A.2.1).2.2.2.2 _ (complex_eq_zero_lem_43 (of_ring_hom_complex_lem_16 σ l))).1
    have v : q *ᵥ q⁻¹ *ᵥ (σ ∘ Z) = σ ∘ Z := by rw [mulVec_mulVec, mul_nonsing_inv _ (det_lem_27 aux_sym_1323), one_mulVec]
    exact (aux_sym_3044 D _ _ _ _ g ξ y E _ u _ _ _ w w' aux_sym_10991 M0 aux_sym_7414 on hτ ζ m ((aux_sym_10622 D _ _ _ _ M0 aux_sym_7414 b _).1 (aux_sym_4870 D _ _ _ _ M0 aux_sym_7414 b V y T.1).1.1)
      (aux_lem_32014 aux_sym_1323.1 aux_sym_1492 (v.symm ▸ L)) (aux_lem_32014 r1.1 r2 (((aux_sym_1252 _).trans ((congrArg _ v).trans (i Z))).symm ▸ L')) (L.2.mono fun z h =>
        ⟨1, one_mem _, _, e.ge (f1 ⟨_, of_complex_lem_916 (of_ring_hom_complex_lem_16 σ l) z, h⟩), (aux_sym_10665.P.aux_sym_324 _).symm⟩)).mono fun z h => aux_subset_lem_140 aux_sym_4629 aux_sym_8463 m T M0 aux_sym_7414 h
  have := of_ring_hom_complex_lem_15 σ (kt G.toAuxStruct242 Λ (q * r⁻¹) {Z | AuxNs1402 G.H G.μ Λ Z ∧ ∃ Z', AuxNs1402 G.H G.μ Λ Z' ∧ AuxNs6441 G.H G.μ (ex G.H (-Z') * (q * r⁻¹) * ex G.H Z)}
    (aux_lem_31527 aux_sym_1323 (aux_lem_28887 r1)).1 (fun _ h => h) (fun P h Z l => ?_) (r *ᵥ z) (by
      rw [mulVec_mulVec, nonsing_inv_mul_cancel_right _ _ (det_lem_27 r1)]; exact (aux_sym_5023 A aux_sym_1323.1).1 hz))
  · rw [← i z, aux_sym_1252] at this
    exact (funext fun j => σ.apply_symm_apply _ : σ ∘ σ.symm.toRingHom ∘ (q *ᵥ σ ∘ z) = _) ▸ this
  obtain ⟨⟨w, L⟩, o⟩ := (ln D _ _ y p').2.2.2.2 _ (complex_eq_zero_lem_43 l)
  have := congrFun ((AnalyticOnNhd.eval_linearMap (LinearMap.toSpanSingleton ℂ _ Z) P).eq_of_eventuallyEq analyticOnNhd_const
    ((L.2.and ((tendsto_nhdsWithin_iff.2 ⟨tendsto_sub_nhds_zero_iff.1 ((o w L).2.trans_tendsto tendsto_id), L.2.mono fun z h =>
      aux_sym_4565 ⟨_, of_complex_lem_916 l z, h⟩⟩).eventually f2)).mono fun z ⟨b, Z', l', b'⟩ => h (z • Z) ⟨of_complex_lem_916 l z, Z', l', ?_⟩)) 1
  · simpa using this
  obtain ⟨f, -, k, v⟩ := aux_eq_lem_7591 (aux_iff_lem_1267.2 b) (aux_iff_lem_1267.2 b')
  rwa [← mul_assoc, aux_decl_336 p (q := ex G.H (-Z') * q) (c := f * ex G.H (-(z • Z)) * r) (by simp only [Matrix.mul_assoc]; exact v),
    mul_nonsing_inv_cancel_right _ _ (det_lem_27 r1), mul_assoc, (aux_sym_1573 _).aux_eq_lem_14751 (of_complex_lem_916 l z), mul_one]

end aux_sym_6671.aux_sym_5162.AuxNs4929
