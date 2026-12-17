import Proofs.Measure.MeasurableMeasureIntegral20
noncomputable section
open Filter Topology UniformSpace
open scoped InnerProductSpace
open aux_sym_4033 aux_sym_4033.aux_sym_8701
namespace aux_sym_7646.aux_sym_8701
namespace aux_sym_1183
variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
def algHomComplexDef_17 : (S →L[ℂ] S) →ₐ[ℂ] Module.End ℂ S where
  toFun := aux_sym_261
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
theorem aux_sym_135 (x : S →L[ℂ] S) (s : S) : x.completion (s : Completion S) = (x s : S) := by simp
theorem aux_sym_828 (x y : S →L[ℂ] S) (u : Completion S) : (x * y).completion u = x.completion (y.completion u) := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (x * y).completion.continuous (x.completion.continuous.comp y.completion.continuous)
  | ih a => rw [aux_sym_135, aux_sym_135, aux_sym_135]; rfl
theorem aux_sym_216 (pl : algHomComplexListDef) (aux_sym_5736 : normDef_6) (aux_sym_8367 : auxDef_1936) (aux_sym_2765 : finrankComplexNormDef_3) (P : AuxNs1780 S) (aux_sym_8905 : P.auxDef_9438) {r : ℕ} {b : Fin r → Completion S}
    (fb : P.AuxNs564 b) {n k : ℕ} (aux_sym_1756 : finsetAevalDef_2 n (P.N - P.h)) (aux_sym_9892 : finsetAevalDef_2 n (P.N + P.h)) {a : S} (ha : (a : Completion S) ∈ P.AuxNs5091ᗮ)
    (h0 : P.aux_sym_2528 a = 0) (h1 : aux_sym_297 n 1 (P.N - P.h) a = a) (h2 : aux_sym_297 n k (P.N + P.h) a = a)
    (reg : ∀ u, AuxNs1780.AuxNs6770 P.aux_sym_2528 u a → (aux_sym_297 n 0 (P.N - P.h)).completion u = u → ∃ s : S, (s : Completion S) = u ∧ P.aux_sym_2528 s = a) :
    ∃ s : S, (s : Completion S) ∈ P.AuxNs5091ᗮ ∧ P.aux_sym_2528 s = a ∧ aux_sym_297 n 0 (P.N - P.h) s = s ∧ aux_sym_297 n k (P.N + P.h) s = s := by
  obtain ⟨aux_sym_10199, -, -, -, -, -, hm, -, h_step_28287, -, aux_sym_1808, -⟩ := aux_sym_5736 S P aux_sym_8905.1
  obtain ⟨-, -, m1, -, -, -, -, aux_sym_1112, -⟩ := aux_sym_2765 S P aux_sym_8905 r b fb
  unfold aux_sym_7418 at h_step_28287 aux_sym_1808
  have nm : P.N ∈ P.aux_sym_299 := Algebra.subset_adjoin (Set.mem_insert _ _)
  have aux_sym_4428 : ∀ j, ∀ y ∈ P.aux_sym_299, ∀ u ∈ P.AuxNs5091ᗮ, (aux_sym_297 n j y).completion u ∈ P.AuxNs5091ᗮ := fun j y hy u hu => (aux_sym_1112 _).2.2.1 (by
    rw [(m1 (aux_sym_297 n j y) (Algebra.adjoin_le (Set.singleton_subset_iff.2 hy) (Polynomial.aeval_mem_adjoin_singleton ℂ y))).2 u, (aux_sym_1112 u).2.2.2 hu,
      Matrix.mulVec_zero])
  have aux_sym_2 : ∀ j (y : S →L[ℂ] S), aux_sym_297 n j (aux_sym_261 y) = aux_sym_261 (aux_sym_297 n j y) := fun j y => Polynomial.aeval_algHom_apply algHomComplexDef_17 y _
  have h_step_20475 : aux_sym_7418 (aux_sym_261 (P.N - P.h)) P.aux_sym_2528 (-2) := by
    show (aux_sym_261 P.N - aux_sym_261 P.h) * P.aux_sym_2528 - P.aux_sym_2528 * (aux_sym_261 P.N - aux_sym_261 P.h) = _
    rw [sub_mul, mul_sub, sub_sub_sub_comm, h_step_28287, aux_sym_1808, ← sub_smul]
    norm_num
  have h_step_45774 : aux_sym_261 (P.N + P.h) * P.aux_sym_2528 = P.aux_sym_2528 * aux_sym_261 (P.N + P.h) := sub_eq_zero.1 (by
    show (aux_sym_261 P.N + aux_sym_261 P.h) * P.aux_sym_2528 - P.aux_sym_2528 * (aux_sym_261 P.N + aux_sym_261 P.h) = _
    rw [add_mul, mul_add, add_sub_add_comm, h_step_28287, aux_sym_1808, ← add_smul, neg_add_cancel, zero_smul])
  have h_step_15799 : finsetAevalDef_2 n (aux_sym_261 (P.N - P.h)) := (Polynomial.aeval_algHom_apply algHomComplexDef_17 (P.N - P.h) _).trans ((congrArg algHomComplexDef_17 aux_sym_1756).trans (map_zero _))
  have aux_sym_5053 : ∀ s, aux_sym_297 n 1 (P.N - P.h) (P.aux_sym_2528 s) = P.aux_sym_2528 (aux_sym_297 n 0 (P.N - P.h) s) := fun s => by
    have := (((pl _ n _).2.2.1 h_step_15799).2.2.2.2.2.2.1 _ h_step_20475).2.1 0
    rw [aux_sym_2, aux_sym_2] at this
    exact LinearMap.congr_fun this s
  have aux_sym_5718 : ∀ s, aux_sym_297 n k (P.N + P.h) (P.aux_sym_2528 s) = P.aux_sym_2528 (aux_sym_297 n k (P.N + P.h) s) := fun s => by
    have := ((pl _ n _).1 _ _ h_step_45774).1 k
    rw [aux_sym_2] at this
    exact LinearMap.congr_fun this s
  have aux_sym_10014 : Commute P.N P.h := aux_sym_8905.1.sl.aux_sym_10223 ▸ (aux_sym_8905.1.aux_sym_1420.mul_right aux_sym_8905.1.aux_sym_6417).sub_right (aux_sym_8905.1.aux_sym_6417.mul_right aux_sym_8905.1.aux_sym_1420)
  have aux_sym_1303 : Commute (P.N + P.h) (P.N - P.h) := ((Commute.refl _).sub_right aux_sym_10014).add_left (aux_sym_10014.symm.sub_right (Commute.refl _))
  have cm := ((pl _ n _).1 _ _ (((pl _ n _).1 _ _ aux_sym_1303.eq).1 k).symm).1 0
  have iA := (((pl _ n _).2.2.1 aux_sym_1756).1 0 0).trans (if_pos rfl)
  have aux_sym_6562 := (((pl _ n _).2.2.1 aux_sym_9892).1 k k).trans (if_pos rfl)
  obtain ⟨u, hu, s, s1, s2⟩ := aux_sym_8367 S P aux_sym_8905 a ha (P.aux_sym_2528, P.complexDef_181) (.tail _ (.tail _ (.head _))) fun s => by
    rw [Completion.inner_coe]
    exact (aux_sym_10199.adj.symm s a).trans (by rw [h0, inner_zero_right])
  obtain ⟨t, t1, t2⟩ := reg ((aux_sym_297 n 0 (P.N - P.h)).completion u) ⟨fun j => aux_sym_297 n 0 (P.N - P.h) (s j),
    (((aux_sym_297 n 0 (P.N - P.h)).completion.continuous.tendsto u).comp s1).congr fun j => aux_sym_135 _ _, by
      have := ((aux_sym_297 n 1 (P.N - P.h)).completion.continuous.tendsto _).comp s2
      rw [aux_sym_135, h1] at this
      exact this.congr fun j => (aux_sym_135 _ _).trans (congrArg _ (aux_sym_5053 _))⟩ (by rw [← aux_sym_828, iA])
  have aux_sym_9222 : aux_sym_297 n 0 (P.N - P.h) t = t := Completion.coe_injective S (by rw [← aux_sym_135, t1, ← aux_sym_828, iA])
  refine ⟨aux_sym_297 n k (P.N + P.h) t, ?_, by rw [← aux_sym_5718, t2, h2], ?_, ContinuousLinearMap.ext_iff.1 aux_sym_6562 t⟩
  · rw [← aux_sym_135, t1]
    exact aux_sym_4428 _ _ (add_mem nm hm) _ (aux_sym_4428 _ _ (sub_mem nm hm) _ hu)
  · exact (ContinuousLinearMap.ext_iff.1 cm t).trans (congrArg (fun v => aux_sym_297 n k (P.N + P.h) v) aux_sym_9222)
end aux_sym_1183

theorem aux_lem_2222 : AuxStruct228 → AuxNs315 → eventuallyNhdsDef_6 := by
  intro H reg n V _ _ _ G Z K k a ha ty loc
  obtain ⟨aux_sym_9003, -, -, -, -, -, aux_sym_6212, -, aux_sym_2337⟩ := H.AuxNs4719 n V G Z K
  obtain ⟨g1, g2, aux_sym_8244, -⟩ := H.AuxNs6370 n V G
  obtain ⟨aux_sym_8905, b, fb⟩ := (H.aux_sym_3143 n V G Z).2 K
  have aux_sym_5446 : K.aux_decl_536 K.P.N fun _ => G.N := aux_sym_9003 _ ((H.aux_sym_753 n V G Z).2.2.2.1 _ (.head _))
  have aux_sym_9766 : K.aux_decl_536 K.P.h fun _ => G.h := aux_sym_9003 _ ((H.aux_sym_753 n V G Z).2.2.2.1 _ (.tail _ (.head _)))
  have aux_sym_5130 : K.aux_decl_536 (K.P.N - K.P.h) fun _ => G.N - G.h := fun s x => by
    rw [ContinuousLinearMap.sub_apply, map_sub, Pi.sub_apply, aux_sym_5446, aux_sym_9766, ContinuousLinearMap.sub_apply]
  have aux_sym_2081 : K.aux_decl_536 (K.P.N + K.P.h) fun _ => G.N + G.h := fun s x => by
    rw [ContinuousLinearMap.add_apply, map_add, Pi.add_apply, aux_sym_5446, aux_sym_9766, ContinuousLinearMap.add_apply]
  have aux_sym_8744 : ∀ X (T : V →L[ℂ] V), K.aux_decl_536 X (fun _ => T) → finsetAevalDef_2 n T → finsetAevalDef_2 n X := fun X T h g =>
    ContinuousLinearMap.ext fun s => K.inj (funext fun x => (aux_sym_6212 _ _ _ h s x).trans
      ((ContinuousLinearMap.ext_iff.1 g _).trans (congrFun (map_zero K.ι) x).symm))
  have h1 : aux_sym_297 n 1 (K.P.N - K.P.h) a = a := K.inj (funext fun x => (aux_sym_6212 _ _ _ aux_sym_5130 a x).trans (ty x).1)
  have h0 : K.P.aux_sym_2528 a = 0 := K.inj (funext fun x => by
    obtain ⟨c, f, hc, hx, ev⟩ := loc x
    have e : fderiv ℝ (G.auxDef_4781 f) (c x) = fderiv ℝ (G.rep (K.ι a) c) (c x) := EventuallyEq.fderiv_eq (ev.mono fun y h => h.2.2)
    have z := (H.aux_sym_10280 n V G f _ ev.self_of_nhds.1).2.2.2.1
    have e' : G.auxDef_4781 (G.rep (K.ι a) c) (c x) = G.auxDef_4781 (G.auxDef_4781 f) (c x) := Finset.sum_congr rfl fun j _ => by rw [aux_decl_11, aux_decl_11, e]
    rw [(((H.D2 n V G Z).1 (K.ι (K.P.aux_sym_2528 a)) x).2 c ((H.D1 n Z).1 c hc).1 hx).1, (aux_sym_2337 c a hc _ (c.map_source hx)).1, e', z, map_zero, map_zero]
    rfl)
  obtain ⟨s, s1, s2, aux_sym_7098, aux_sym_9858⟩ := aux_sym_1183.aux_sym_216 H.A1 H.aux_sym_10729 H.aux_sym_6350 H.AuxNs3085 K.P aux_sym_8905 fb (aux_sym_8744 _ _ aux_sym_5130 g1) (aux_sym_8744 _ _ aux_sym_2081 g2) ha h0 h1
    (K.inj (funext fun x => (aux_sym_6212 _ _ _ aux_sym_2081 a x).trans (ty x).2)) fun u l p => reg n V G Z K u a l p h1 loc
  exact ⟨s, s1, s2, fun x => ⟨(aux_sym_8244 _).1 ((aux_sym_6212 _ _ _ aux_sym_5130 s x).symm.trans (congrFun (congrArg K.ι aux_sym_7098) x)),
    (aux_sym_6212 _ _ _ aux_sym_2081 s x).symm.trans (congrFun (congrArg K.ι aux_sym_9858) x)⟩⟩
end aux_sym_7646.aux_sym_8701
