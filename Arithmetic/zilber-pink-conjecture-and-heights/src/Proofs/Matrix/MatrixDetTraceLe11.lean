import Proofs.Matrix.MatrixSubmoduleLinearMapEq51

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3199.aux_sym_8546
open Matrix Finset aux_sym_6671.AuxNs5964 aux_sym_6671.L aux_sym_6671.aux_sym_3199.A Filter Topology
variable {D : AuxStruct54} {U V : aux_sym_5898 D.n} {x y : aux_sym_3583 D.n ℝ}
theorem aux_le_lem_7734 (h : U ≤ V) : D.aux_sym_5619 V ≤ D.aux_sym_5619 U := aux_lem_28480 (h.trans (aux_lem_28480 le_rfl))
theorem aux_sym_115 (aux_sym_10256 : F.aux_sym_3740) (h : D.aux_sym_5787 U y) {e} (n : ∀ u ∈ U, ad D.L ℚ u *ᵥ e ∈ U) : ∃ a ∈ U, e - a ∈ D.aux_sym_5619 U := by
  obtain ⟨N, aux_sym_3759, aux_sym_9054⟩ := (aux_sym_10256 D U y h).1
  obtain ⟨d, A, -, d0, q, -⟩ := aux_sym_2902.aux_lt_lem_566 e e
  obtain ⟨b, m, o⟩ := aux_sym_9054 A
  have k := U.smul_mem (N * d : ℚ)⁻¹ m
  refine ⟨_, k, aux_iff_lem_1823.2 fun u p => aux_sym_122.aux_sym_5360 h (mulVec_sub _ e _ ▸ sub_mem (n u p) (h.2.1 u p _ k)) fun u' p' => ?_⟩
  rw [aux_eq_lem_8861, ← inv_smul_smul₀ (a := (N * d : ℚ)) (by positivity) e, ← smul_sub, mul_smul, ← q, smul_dotProduct, o _ (h.2.1 u p u' p'),
    smul_zero, neg_zero]
theorem aux_decl_166 (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5655 : F.AuxNs5713) (aux_sym_1033 : F.auxDef_6035) (aux_sym_9828 : aux_sym_2902.auxDef_11408) (Y : y ∈ D.X) : ∃ U x, D.AuxNs458 U y ∧ x ∈ D.aux_sym_179 U y ∧ D.aux_sym_3590 x ∧
    D.aux_decl_364 x ≤ D.aux_decl_364 y ∧ U ≤ D.aux_decl_364 y ∧ D.aux_decl_364 y ≤ U ⊔ D.aux_decl_364 x ∧ D.aux_decl_364 y ≤ aux_sym_5578 y ⊔ U ∧ ∀ e, (∀ u ∈ U, ad D.L ℚ u *ᵥ e ∈ U) →
      e ∈ D.aux_sym_5619 (D.aux_sym_5619 (D.aux_decl_364 y)) → (∀ s ∈ D.aux_sym_5619 (D.aux_decl_364 y) ⊓ D.aux_sym_5619 (D.aux_sym_5619 (D.aux_decl_364 y)), e ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ s = 0) → e ∈ U := by
  have A := aux_lem_32166 Y
  obtain ⟨U, le, t, w⟩ := (aux_sym_5655 D _ y).1 (aux_lem_4423 A)
  obtain ⟨x, m, c⟩ := Set.Nonempty.of_closure ⟨y, (aux_sym_1033 D).2.2 _ y A⟩
  have lx : D.aux_decl_364 x ≤ D.aux_decl_364 y := sInf_le ⟨A.2.1, sub_add_cancel x y ▸ add_mem m.2 A.2.2⟩
  rw [← w] at m
  obtain ⟨s1, s2, aux_sym_7098⟩ := (aux_sym_9828 D).2 y Y
  have o : ∀ a ∈ U, ∀ c ∈ D.aux_sym_5619 U, a ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ c = 0 := fun a p c q => Rat.cast_eq_zero.1
    ((aux_sym_122.aux_eq_lem_5730 a c).symm.trans (aux_sym_7098 U ((aux_sym_5655 D U y).2 t).2.1 _ (aux_sym_7515 p) _ (aux_sym_7515 q)))
  have aux_sym_10648 : ∀ a ∈ D.aux_decl_364 y, ∀ u ∈ U, ad D.L ℚ u *ᵥ a ∈ U := fun a p => by
    have k : ∀ {a}, a ∈ ⨅ u ∈ U, U.comap (ad D.L ℚ u).mulVecLin ↔ ∀ u ∈ U, ad D.L ℚ u *ᵥ a ∈ U := by simp
    exact k.1 (sInf_le (s := {U | D.Sub U ∧ y ∈ aux_sym_4713 U}) ⟨fun a p b q => k.2 fun u r => by
      rw [aux_sym_211, aux_eq_lem_10312 a]
      exact add_mem (k.1 q _ (k.1 p u r)) (neg_mem (k.1 p _ (k.1 q u r))), aux_lem_33201.2 fun φ => k.2 fun u r => by
        rw [aux_eq_lem_10312, ← aux_eq_lem_3564]; exact neg_mem (aux_lem_33201.1 (t.1.2.2 u r) φ)⟩ p)
  have aux_sym_1028 : ∀ a ∈ U ⊔ D.aux_decl_364 x, ∀ b ∈ U ⊔ D.aux_decl_364 x, ad D.L ℚ a *ᵥ b ∈ U := fun a p b q => by
    obtain ⟨u, z, a, p', rfl⟩ := Submodule.mem_sup.1 p
    obtain ⟨v, q', b, r, rfl⟩ := Submodule.mem_sup.1 q
    rw [aux_sym_5935, add_mulVec, mulVec_add (ad D.L ℚ a), aux_iff_lem_1823.1 (aux_lem_29013 c.2 r) a p', add_zero, aux_eq_lem_10312 a]
    exact add_mem (aux_sym_10648 _ (sup_le le lx q) u z) (neg_mem (aux_sym_10648 _ (lx p') v q'))
  have l1 : D.aux_decl_364 y ≤ U ⊔ D.aux_decl_364 x := sInf_le ⟨fun a p b q => Submodule.mem_sup_left (aux_sym_1028 a p b q), by
    rw [aux_eq_lem_6613]
    simpa using Submodule.add_mem_sup (neg_mem m.2) (aux_lem_32166 c.1).2.2⟩
  have aux_sym_1247 : D.aux_decl_364 y ≤ aux_sym_5578 y ⊔ U := fun a p => by
    obtain ⟨u, q, r⟩ := aux_sym_115 aux_sym_10256 t.1 (aux_sym_10648 a p)
    have k := sub_mem p (le q)
    refine sub_add_cancel a u ▸ Submodule.add_mem_sup ⟨k, aux_iff_lem_1823.2 fun b s => aux_sym_122.aux_sym_5360 t.1 (aux_sym_1028 b (l1 s) _ (l1 k)) fun v z => ?_⟩ q
    rw [aux_eq_lem_8861, aux_eq_lem_3627, aux_eq_lem_10312, o _ (neg_mem (aux_sym_10648 b s v z)) _ r, neg_zero]
  refine ⟨U, x, t, m, c, lx, le, l1, aux_sym_1247, fun e n k z => ?_⟩
  obtain ⟨u, q, r⟩ := aux_sym_115 aux_sym_10256 t.1 n
  have aux_sym_5336 := sub_mem k (aux_lem_28480 le_rfl (le q))
  have aux_sym_5555 : e - u ∈ D.aux_sym_5619 (D.aux_decl_364 y) := aux_lem_28480 (aux_sym_1247.trans (sup_le (inf_le_right.trans (aux_lem_28480 inf_le_left)) (aux_lem_28480 inf_le_right))) ⟨aux_sym_5336, r⟩
  have := s2 _ ((s1 _).1 aux_sym_5555) ((aux_sym_122.aux_eq_lem_5730 _ _).trans (by rw [sub_dotProduct, z _ ⟨aux_sym_5555, aux_sym_5336⟩, o u q _ r]; simp)).ge
  exact sub_eq_zero.1 (_root_.funext fun i => Rat.cast_eq_zero.1 (congrFun this i) : e - u = 0) ▸ q
variable {l : ℕ} [Fact l.Prime] (aux_sym_6360 : auxDef_13449) (P : aux_sym_360 l) (t1 : auxDef_10135) (aux_sym_8463 : aux_sym_2902.auxDef_10222) {S : aux_sym_10109} {σ : aux_sym_5908} {g g' : aux_sym_5046 D.n ℚ_[l]} {X X' : aux_sym_3583 D.n ℚ_[l]}
include aux_sym_6360 t1 aux_sym_8463
theorem aux_sym_10007 (r : aux_sym_9917 (S.C D) y σ g X) (t : D.AuxNs458 U y) (φ : ℂ →ₗ[ℚ] ℚ) : (∀ u ∈ U, ad D.L ℚ u *ᵥ (φ ∘ P.j ∘ X) ∈ U) ∧
    φ ∘ P.j ∘ X ∈ D.aux_sym_5619 (D.aux_sym_5619 (D.aux_decl_364 y)) := by
  have d := aux_sym_92 aux_sym_6360 P r.2
  have e : ∀ u, ad D.L ℚ u *ᵥ (φ ∘ P.j ∘ X) = _ := fun u => (aux_eq_lem_10312 _ _).trans (congrArg _ (eq_of_linear_map_lem_71 (φ ∘ₗ P.j.toRatAlgHom.toLinearMap) X u).symm)
  obtain ⟨u, m, s⟩ := r.1
  exact ⟨fun a p => e a ▸ neg_mem (aux_sym_4674.1 (d.int d (B := 1) (fun a p => ⟨s.aux_sym_1814 (aux_sym_8463 D _ σ y u U m t) a p, by simp⟩)
    (Submodule.subset_span ⟨a, p, rfl⟩)).1 _), aux_iff_lem_1823.2 fun a p => by rw [e, d.aux_decl_178 (r.1.aux_sym_35 t1 a p), aux_sym_1870, neg_zero]⟩
theorem aux_sym_752 (pl : auxDef_6416) (aux_sym_4629 : finrankDef_51) (lv : F.aux_sym_3085) (c2 : F.aux_sym_2246) (aux_sym_10146 : F.aux_sym_6164) (m0 : aux_sym_2902.aux_sym_67) (r : aux_sym_9917 (S.C D) y σ g X) (r' : aux_sym_9917 (S.C D) x σ g' X')
    (t : D.AuxNs458 U y) (m : x ∈ D.aux_sym_179 U y) {s} (s1 : s ∈ D.aux_sym_5619 U) (s2 : s ∈ D.aux_sym_5619 (D.aux_decl_364 y)) (aux_sym_7098 : s ∈ D.aux_sym_5619 (D.aux_decl_364 x)) {π} (p : aux_sym_1158 π)
    (c : ∀ Z, Commute Z (ad D.L ℂ (aux_sym_2124 ℂ s)) → Commute π Z) : (ad D.L ℂ (P.j ∘ X) * π).trace = (ad D.L ℂ (P.j ∘ X') * π).trace := by
  obtain ⟨v, aux_sym_6589⟩ := (pl l).2 P (.refl ℂ)
  obtain ⟨F, _, e, he⟩ : ∃ (F : Type) (_ : NormedField F) (e : ℂ →+* F), ∀ a, ‖e a‖ = v.ν a :=
    ⟨ℂ, v.ν.toNormedField, RingHom.id ℂ, fun _ => rfl⟩
  have aux_sym_2291 := (AddMonoidHomClass.isometry_of_norm (e.comp P.j) fun a => (he _).trans (aux_sym_6589 a)).continuous
  have n1 : ‖(l : F)‖ < 1 := by rw [← map_natCast e, he]; exact aux_lem_102 v
  have := charZero_of_injective_ringHom e.injective
  have cm : ∀ G : aux_sym_5046 D.n ℚ_[l], aux_sym_10576 D.L G → G *ᵥ aux_sym_2124 _ s = aux_sym_2124 _ s → π * G.map P.j = G.map P.j * π := fun G h f => c _ (by
    have := congrArg (·.map P.j) (h (aux_sym_2124 _ s))
    simp only [f, Matrix.map_mul, aux_decl_282, aux_sym_10603] at this
    exact this)
  have cF : ∀ G : aux_sym_5046 D.n ℚ_[l], π * G.map P.j = G.map P.j * π → π.map e * G.map (e.comp P.j) = G.map (e.comp P.j) * π.map e := fun G h =>
    (Matrix.map_mul.symm.trans (congrArg (·.map e) h)).trans Matrix.map_mul
  have i : π.map e * π.map e = π.map e := by rw [← Matrix.map_mul, p.1]
  have d1 : ∀ γ ∈ D.aux_sym_5807 3, aux_sym_10578 l γ.1 *ᵥ aux_sym_2124 _ s = aux_sym_2124 _ s → (aux_sym_23 (π.map e) ((aux_sym_10578 l γ.1).map (e.comp P.j))).det = 1 := fun γ h f => by
    obtain ⟨a, b⟩ := ((lv D 3).1 γ).1 h
    have z : (aux_sym_10578 l γ.1).map P.j = γ.1.map Int.cast := Matrix.ext fun _ _ => map_intCast P.j _
    rw [← map_one e, ← aux_lem_25567 b (det_ne_zero_lem_7 D.mem) (aux_eq_lem_15457 a) p.1 (z ▸ cm _ (aux_eq_lem_13218 a) f) p.2, aux_eq_lem_10818, ← z]; rfl
  have f := r.1.aux_sym_35 t1 s s2
  have f' := r'.1.aux_sym_35 t1 s aux_sym_7098
  have a := cF _ (cm _ r.1.aux_sym_41 f)
  have a' := cF _ (cm _ r'.1.aux_sym_41 f')
  obtain ⟨u, k, T⟩ := r.1
  obtain ⟨u', k', T'⟩ := r'.1
  obtain ⟨U', -, aux_sym_8407, aux_sym_6691, -, aux_sym_5404⟩ := (aux_sym_4629 S D σ y y u k).2.2 U t
  have aux_sym_9087 := (aux_sym_10146 D _ σ y y u U _ k ((aux_sym_10146 D _ σ y y u U U k (aux_sym_8463 D _ σ y u U k t)).2.1 U' aux_sym_8407)).1
  obtain rfl : U = U' := (Submodule.eq_of_le_of_finrank_le inf_le_left aux_sym_9087).symm.trans (Submodule.eq_of_le_of_finrank_le inf_le_right (aux_sym_6691.trans_le aux_sym_9087))
  obtain ⟨x', -, v, aux_sym_4640, aux_sym_7089⟩ := aux_sym_5404 x m
  choose! γ g1 g2 aux_sym_8244 using aux_sym_7089
  obtain ⟨β, aux_sym_4226, -, aux_sym_3940⟩ := (m0 D (aux_sym_2902.auxDef_13783 (S.C D)) σ x x u' k').2.1 1 (one_mem _) x' v (by rwa [aux_sym_122.aux_sym_324])
  obtain ⟨w, kw, aux_sym_5892⟩ := (S.C D).inv _ _ _ _ k
  obtain ⟨h, aux_sym_6157⟩ := aux_exists_lem_558 (l := l) ((S.C D).wf _ _ _ _ kw).2.2.2.1
  have hg : h * g = 1 := tendsto_nhds_unique ((aux_sym_6157.mul T).aux_decl_314 (u' := fun _ => 1) aux_sym_5892)
    (tendsto_const_nhds.congr fun _ => (Matrix.map_one _ (map_zero _) (map_one _)).symm)
  have h_step_33216 : aux_sym_9411 (fun N => (γ N).1) (aux_sym_10578 l β.1 * g' * h) := ((aux_sym_9411.mul (u := fun _ => β.1) tendsto_const_nhds T').mul aux_sym_6157).aux_decl_314 fun N aux_sym_3759 =>
    aux_sym_2902.aux_sym_6501.aux_iff_lem_1224.2 (by
      have := aux_sym_2902.aux_sym_6501.aux_iff_lem_1224.1 (aux_sym_5892 N aux_sym_3759)
      rw [map_mul, map_one, mul_eq_one_comm] at this
      rw [map_mul, ← aux_sym_2902.aux_sym_6501.aux_iff_lem_1224.1 (aux_sym_3940 N aux_sym_3759), Units.val_one, mul_one, aux_sym_2902.aux_sym_6501.aux_iff_lem_1224.1 (aux_sym_8244 N aux_sym_3759), map_mul, mul_assoc, this, mul_one])
  have fγ : ∀ k, aux_sym_10578 l (γ (l ^ k)).1 *ᵥ aux_sym_2124 _ s = aux_sym_2124 _ s := fun k => by
    conv_rhs => rw [← (c2 D U y _ (g1 _ (aux_sym_3262 (l := l) k)) t (g2 _ (aux_sym_3262 (l := l) k))).2 s s1, ← eq_of_matrix_lem_36]
    exact congrArg (· *ᵥ _) (Matrix.ext fun _ _ => (Rat.cast_intCast _).symm)
  have aux_sym_10434 := tendsto_nhds_unique (((continuous_id.matrix_mulVec continuous_const).tendsto _).comp h_step_33216) (tendsto_const_nhds.congr fun k => (fγ k).symm)
  have aux_sym_1602 := tendsto_nhds_unique ((((continuous_const.add (((continuous_id.matrix_map aux_sym_2291).sub continuous_const).matrix_mul
    continuous_const)).matrix_det).tendsto _).comp h_step_33216) (tendsto_const_nhds.congr fun k => (d1 _ (g1 _ (aux_sym_3262 (l := l) k)) (fγ k)).symm)
  have q : aux_sym_10578 l β.1 * g' * h * g = aux_sym_10578 l β.1 * g' := by rw [mul_assoc, hg, mul_one]
  have := congrArg (fun G : aux_sym_5046 D.n ℚ_[l] => (aux_sym_23 (π.map e) (G.map (e.comp P.j))).det) q
  rw [Matrix.map_mul, aux_eq_lem_10888 i a, det_mul, show (aux_sym_23 (π.map e) ((aux_sym_10578 l β.1 * g' * h).map (e.comp P.j))).det = 1 from aux_sym_1602,
    Matrix.map_mul, aux_eq_lem_10888 i a', det_mul, d1 β aux_sym_4226 (by
    rw [← f', mulVec_mulVec, ← q, ← mulVec_mulVec, f, f']; exact aux_sym_10434), one_mul, one_mul] at this
  have L := det_trace_of_tendsto_lem n1 ((aux_sym_92 aux_sym_6360 P r.2).map aux_sym_2291) i a
  rw [this] at L
  refine e.injective ?_
  rw [AddMonoidHom.map_trace, AddMonoidHom.map_trace, ← aux_decl_282, ← aux_decl_282, Matrix.map_mul, Matrix.map_mul]
  exact tendsto_nhds_unique L (det_trace_of_tendsto_lem n1 ((aux_sym_92 aux_sym_6360 P r'.2).map aux_sym_2291) i a')
theorem aux_sym_3635 (pl : auxDef_6416) (aux_sym_4629 : finrankDef_51) (lv : F.aux_sym_3085) (aux_sym_5655 : F.AuxNs5713) (c2 : F.aux_sym_2246) (aux_sym_10146 : F.aux_sym_6164) (m0 : aux_sym_2902.aux_sym_67) (sep : auxDef_13919) (aux_sym_1524 : detNormAevalDef)
    (a : aux_sym_9917 (S.C D) y σ g X) (a' : aux_sym_9917 (S.C D) x σ g' X') (t : D.AuxNs458 U y) (m : x ∈ D.aux_sym_179 U y) (lx : D.aux_decl_364 x ≤ D.aux_decl_364 y) (le : U ≤ D.aux_decl_364 y)
    (aux_sym_4537 : aux_sym_4504.AuxNs6081 D V x) (lt : D.aux_sym_5619 (D.aux_decl_364 y) ⊓ D.aux_sym_5619 (D.aux_sym_5619 (D.aux_decl_364 y)) ≤ V) (aux_sym_7769 : ∀ e, (∀ u ∈ U, ad D.L ℚ u *ᵥ e ∈ U) →
      e ∈ D.aux_sym_5619 (D.aux_sym_5619 (D.aux_decl_364 y)) → (∀ s ∈ D.aux_sym_5619 (D.aux_decl_364 y) ⊓ D.aux_sym_5619 (D.aux_sym_5619 (D.aux_decl_364 y)), e ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ s = 0) → e ∈ U) :
    P.j ∘ X - P.j ∘ X' ∈ aux_sym_13 U := aux_lem_3956.2 fun φ => by
  obtain ⟨R, f, ω, r, f1, f2, aux_sym_2616⟩ := aux_sym_288 sep aux_sym_1524 aux_sym_4537
  obtain ⟨aux_sym_8407, aux_sym_6691⟩ := aux_sym_10007 aux_sym_6360 P t1 aux_sym_8463 a t φ
  obtain ⟨aux_sym_5404, aux_sym_9087⟩ := aux_sym_10007 aux_sym_6360 P t1 aux_sym_8463 a' (((aux_sym_5655 D U y).2 t).1 x m) φ
  have e : φ ∘ (P.j ∘ X - P.j ∘ X') = φ ∘ P.j ∘ X - φ ∘ P.j ∘ X' := _root_.funext fun _ => map_sub φ _ _
  refine aux_sym_7769 _ (fun u p => by rw [e, mulVec_sub]; exact sub_mem (aux_sym_8407 u p) (aux_sym_5404 u p)) (e ▸ sub_mem aux_sym_6691 (aux_le_lem_7734 (aux_le_lem_7734 lx) aux_sym_9087)) fun s p => ?_
  have q := complex_mem_lem_55 (lt p)
  have z : (P.j ∘ X - P.j ∘ X') ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ aux_sym_2124 ℂ s = 0 := by
    rw [trace_eq_lem_82, ← mul_one (ad D.L ℂ (aux_sym_2124 ℂ s)), ← f1, ← sum_fiberwise_of_maps_to (g := (ω · (aux_sym_2124 ℂ s))) fun b => mem_image_of_mem _,
      mul_sum, mul_sum, trace_sum]
    refine sum_eq_zero fun v _ => ?_
    obtain ⟨aux_sym_7635, aux_sym_4725⟩ := aux_sym_2616 _ (filter_subset (ω · (aux_sym_2124 ℂ s) = v) R)
    rw [mul_sum, sum_congr rfl fun b n => ((f2 b (mem_filter.1 n).1).2.2.2 _ q).1.trans (congrArg (· • f b) (mem_filter.1 n).2), ← smul_sum,
      mul_smul_comm, trace_smul, aux_sym_6328, sub_mul, trace_sub, aux_sym_752 aux_sym_6360 P t1 aux_sym_8463 pl aux_sym_4629 lv c2 aux_sym_10146 m0 a a' t m (aux_le_lem_7734 le p.1) p.1
        (aux_le_lem_7734 lx p.1) aux_sym_7635 fun Z n => aux_sym_4725 Z fun b u c w o => ⟨_, q, fun e => o (mem_filter.2 ⟨w, e ▸ (mem_filter.1 u).2⟩), n⟩,
      sub_self, smul_zero]
  rw [show aux_sym_9261 D.L ℂ = aux_sym_7848 ℂ (aux_sym_9261 D.L ℚ) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, eq_of_matrix_lem_36, dotProduct_comm] at z
  rw [← map_zero φ, ← z, dotProduct_comm]
  simp [dotProduct, ← Rat.smul_def]
omit t1 aux_sym_8463 aux_sym_6360
theorem aux_lem_22825 (pl : auxDef_6416) (lv : F.aux_sym_3085) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5655 : F.AuxNs5713) (aux_sym_1033 : F.auxDef_6035) (c2 : F.aux_sym_2246) (aux_sym_10146 : F.aux_sym_6164) (m0 : aux_sym_2902.aux_sym_67) (aux_sym_8421 : aux_sym_2902.aux_sym_3388)
    (aux_sym_9828 : aux_sym_2902.auxDef_11408) (sep : auxDef_13919) (aux_sym_1524 : detNormAevalDef) (fin : auxDef_5734) (aux_sym_1573 : AuxNs5964.auxDef_1748) (ln : auxDef_7493) (S : aux_sym_10109) : auxDef_623 S := by
  intro aux_sym_6360 aux_sym_4629 _ t1 aux_sym_8463 en rc D y k l _ P h
  classical
  refine ⟨?_, aux_lem_27836 aux_sym_6360 P, fun k' a _ => aux_eq_lem_13660 aux_sym_6360 P a⟩
  obtain ⟨U, x, t, m, c, lx, le, l1, aux_sym_1247, aux_sym_7769⟩ := aux_decl_166 aux_sym_10256 aux_sym_5655 aux_sym_1033 aux_sym_9828 h.1
  obtain ⟨k', h', -⟩ := (aux_sym_1573 D (S.C D)).2 x c
  obtain ⟨H1, H2⟩ := aux_sym_3069 aux_sym_6360 t1 aux_sym_8421 fin aux_sym_1573 aux_sym_9828 en ln rc D x k' l P h' c
  obtain ⟨𝔱, aux_sym_4537, lt⟩ := aux_sym_10757 c.1 (U := D.aux_decl_364 x ⊔ D.aux_sym_5619 (D.aux_decl_364 y) ⊓ D.aux_sym_5619 (D.aux_sym_5619 (D.aux_decl_364 y))) (aux_sym_2070.2 le_sup_left (aux_lem_32166 c.1).2.2)
    (aux_le_lem_7581 (aux_lem_29013 c.2) (inf_le_right.trans (aux_le_lem_7734 inf_le_left)) (lx.trans (aux_lem_28480 inf_le_left)))
  obtain ⟨R, f, ω, r, f1, f2, aux_sym_2616⟩ := aux_sym_288 sep aux_sym_1524 aux_sym_4537
  have aux_sym_3724 : ∀ {σ g X g' X'}, aux_sym_9917 (S.C D) y σ g X → aux_sym_9917 (S.C D) x σ g' X' → P.j ∘ X - P.j ∘ X' ∈ aux_sym_13 U := fun a a' =>
    aux_sym_3635 aux_sym_6360 P t1 aux_sym_8463 pl aux_sym_4629 lv aux_sym_5655 c2 aux_sym_10146 m0 sep aux_sym_1524 a a' t m lx le aux_sym_4537 (le_sup_right.trans lt) aux_sym_7769
  have aux_sym_10825 : aux_sym_284 (S.C D) k y P ≤ aux_sym_13 (D.aux_decl_364 y) := both aux_sym_6360 P aux_sym_8421 fin h h' fun σ g X g' X' a a' q =>
    sub_add_cancel (P.j ∘ X) (P.j ∘ X') ▸ add_mem (aux_lem_27600 le (aux_sym_3724 a a')) (aux_lem_27600 lx (H1 q))
  refine ⟨aux_sym_10825, fun s n w η hw hz => ?_⟩
  have aux_sym_9820 : aux_sym_13 (aux_sym_5578 y) ≤ aux_sym_13 𝔱 := aux_lem_27600 ((le_inf inf_le_right (inf_le_left.trans (aux_lem_28480 le_rfl))).trans (le_sup_right.trans lt))
  have aux_sym_6249 : aux_sym_13 (D.aux_decl_364 x) ≤ aux_sym_13 𝔱 := aux_lem_27600 (le_sup_left.trans lt)
  obtain ⟨T, aux_sym_4469⟩ : ∃ T : Fin s → Finset ℂ, ∀ {i c}, c ∈ T i ↔ c ∈ R ∧ ∀ z ∈ aux_sym_13 (aux_sym_5578 y), ω c z = η i z := ⟨_, Finset.mem_filter⟩
  have p0 : ∀ i, ((∑ c ∈ T i, r c : ℕ) : ℂ) ≠ 0 := fun i => by
    obtain ⟨b, p, q⟩ := exists_ne_zero_of_sum_ne_zero (s := R) (f := (f · *ᵥ w i)) (by rw [← sum_mulVec, f1, one_mulVec]; exact (hw i).1)
    exact Nat.cast_ne_zero.2 (sum_pos (fun c u => (f2 c (aux_sym_4469.1 u).1).2.1) ⟨b, aux_sym_4469.2 ⟨p, fun z u => smul_left_injective ℂ q (by
      dsimp only
      rw [← smul_mulVec, ← ((f2 b p).2.2.2 z (aux_sym_9820 u)).2, ← mulVec_mulVec, show ad D.L ℂ z *ᵥ _ = _ from (hw i).2 z u, mulVec_smul])⟩⟩).ne'
  obtain ⟨Λ, ev⟩ : ∃ Λ : aux_sym_3583 D.n ℂ →ₗ[ℂ] ℂ, ∀ t, Λ t = ∑ i, (n i / (∑ c ∈ T i, r c : ℕ) : ℂ) * (ad D.L ℂ t * ∑ c ∈ T i, f c).trace :=
    ⟨∑ i, (_ : ℂ) • traceLinearMap _ ℂ ℂ ∘ₗ LinearMap.mulRight ℂ (∑ c ∈ T i, f c) ∘ₗ aux_sym_5248 D.L ℂ, fun t => LinearMap.sum_apply _ _ _⟩
  have e1 : ∀ t ∈ aux_sym_13 𝔱, Λ t = ∑ i, (n i / (∑ c ∈ T i, r c : ℕ) : ℂ) * ∑ c ∈ T i, r c * ω c t := fun t p => (ev t).trans (sum_congr rfl fun i _ => by
    rw [mul_sum (T i) f, trace_sum]
    exact congrArg _ (sum_congr rfl fun c u => by
      rw [((f2 c (aux_sym_4469.1 u).1).2.2.2 t p).1, trace_smul, (f2 c (aux_sym_4469.1 u).1).2.2.1, smul_eq_mul, mul_comm]))
  have e2 : ∀ z ∈ aux_sym_13 (aux_sym_5578 y), Λ z = ∑ i, n i * η i z := fun z p => (e1 z (aux_sym_9820 p)).trans (sum_congr rfl fun i _ => by
    rw [sum_congr rfl fun c u => congrArg ((r c : ℂ) * ·) ((aux_sym_4469.1 u).2 z p), ← sum_mul, ← Nat.cast_sum, ← mul_assoc, div_mul_cancel₀ _ (p0 i)])
  have aux_sym_1904 : U ≤ D.aux_sym_1508 (D.aux_decl_364 y) := ((aux_sym_5655 D U y).2 t).2.1.ge.trans (Submodule.span_mono fun _ ⟨a, p, b, q, e⟩ => ⟨a, le p, b, le q, e⟩)
  have aux_sym_7858 : aux_sym_13 U ≤ LinearMap.ker Λ := aux_lem_4604 fun a p => Submodule.span_le (p := (Submodule.restrictScalars ℚ (LinearMap.ker Λ)).comap
      ((Algebra.linearMap ℚ ℂ).compLeft _)).2 (by
    rintro _ ⟨a, -, b, q, rfl⟩
    refine (ev (aux_sym_2124 ℂ _)).trans (sum_eq_zero fun i _ => ?_)
    rw [← eq_of_matrix_lem_36, aux_sym_7848, aux_decl_282, aux_eq_lem_5927, sub_mul, trace_sub, mul_assoc _ (ad D.L ℂ (aux_sym_2124 ℂ b)), ← ((aux_sym_2616 _ fun _ u => (aux_sym_4469.1 u).1).2 _ fun c u c' u' o => ?_).eq,
      ← mul_assoc, trace_mul_comm, ← mul_assoc, sub_self, mul_zero]
    obtain ⟨z, v, e⟩ : ∃ z ∈ aux_sym_13 (aux_sym_5578 y), ω c' z ≠ η i z := by_contra fun e => o (aux_sym_4469.2 ⟨u', fun z v => by_contra fun n => e ⟨z, v, n⟩⟩)
    exact ⟨z, aux_sym_9820 v, fun e' => e (e' ▸ (aux_sym_4469.1 u).2 z v), aux_lem_1505 (complex_eq_zero_lem_23 inf_le_right (complex_mem_lem_55 q) v)⟩) (aux_sym_1904 p)
  choose v aux_sym_6589 using fun c : R => not_forall.1 (mt Matrix.ext_iff_mulVec.2 (f2 c c.2).1)
  have aux_sym_755 : ∀ t ∈ aux_sym_13 (D.aux_decl_364 x), (∑ j : Σ i, T i, (((n j.1 / (∑ c ∈ T j.1, r c : ℕ)) * r j.2 : ℚ) : ℂ) • ω j.2) t = Λ t := fun t p => by
    rw [e1 t (aux_sym_6249 p), LinearMap.sum_apply, Fintype.sum_sigma]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, ← sum_coe_sort (T i)]
    exact sum_congr rfl fun c _ => by simp [mul_assoc]
  have := H2 (Σ i, T i) _ (fun j => f j.2 *ᵥ v ⟨j.2, (aux_sym_4469.1 j.2.2).1⟩) (fun j => ω j.2) (fun j _ => ⟨fun z =>
      aux_sym_6589 ⟨j.2, _⟩ (z.trans (zero_mulVec _).symm), fun z p => by
      rw [mulVec_mulVec, ((f2 _ (aux_sym_4469.1 j.2.2).1).2.2.2 z (aux_sym_6249 p)).1, smul_mulVec]⟩)
    (fun a p => (aux_sym_755 a (H1 p)).trans (both aux_sym_6360 P aux_sym_8421 fin h' h (W := LinearMap.ker Λ) (fun σ g' X' g X a' a q => by
      obtain ⟨z, p1, u, p2, e⟩ := Submodule.mem_sup.1 (aux_lem_30431 (aux_lem_27600 aux_sym_1247 (aux_sym_10825 q)))
      refine sub_sub_cancel (P.j ∘ X) (P.j ∘ X') ▸ sub_mem (e ▸ add_mem ((e2 z p1).trans (hz z ⟨p1, ?_⟩)) (aux_sym_7858 p2)) (aux_sym_7858 (aux_sym_3724 a a'))
      exact eq_sub_of_add_eq e ▸ sub_mem (Submodule.mem_sup_left q) (Submodule.mem_sup_right (aux_lem_27600 aux_sym_1904 p2))) p))
  exact fun z p => (e2 z p).symm.trans (sup_le aux_sym_7858 (fun t q => (aux_sym_755 t q).symm.trans (this q)) (aux_lem_30431 (aux_lem_27600 (inf_le_left.trans l1) p)))
theorem aux_sym_5907 (pl : auxDef_6416) (lv : F.aux_sym_3085) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5655 : F.AuxNs5713) (aux_sym_1033 : F.auxDef_6035) (c2 : F.aux_sym_2246) (aux_sym_10146 : F.aux_sym_6164) (aux_sym_2616 : aux_sym_2902.aux_sym_10335) (m0 : aux_sym_2902.aux_sym_67) (k : aux_sym_2902.K)
    (aux_sym_1771 : aux_sym_2902.aux_sym_9258) (aux_sym_2096 : aux_sym_2902.auxDef_9101) (pc : aux_sym_2902.aux_sym_5976) (aux_sym_8421 : aux_sym_2902.aux_sym_3388) (aux_sym_9828 : aux_sym_2902.auxDef_11408) (sep : auxDef_13919) (aux_sym_1524 : detNormAevalDef) (fin : auxDef_5734) (aux_sym_1573 : AuxNs5964.auxDef_1748) (S : aux_sym_10109) :
    auxDef_623 S := aux_lem_22825 pl lv aux_sym_10256 aux_sym_5655 aux_sym_1033 c2 aux_sym_10146 m0 aux_sym_8421 aux_sym_9828 sep aux_sym_1524 fin aux_sym_1573 (aux_sym_8784 aux_sym_2616 aux_sym_10256 m0 k aux_sym_1771 aux_sym_2096 pc) S

end aux_sym_6671.aux_sym_3199.aux_sym_8546
