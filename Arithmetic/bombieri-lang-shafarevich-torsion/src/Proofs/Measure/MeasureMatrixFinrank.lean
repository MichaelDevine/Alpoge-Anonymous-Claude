import Proofs.Measure.MeasurableMeasureIntegral18

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open aux_sym_4033 aux_sym_4033.aux_sym_8701

namespace aux_sym_7646.aux_sym_8701
namespace AuxNs1805
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {G : AuxNs3443 n V} {Z : AuxNs6851 n} {K : AuxNs400 G Z}
  {X Y : K.S →L[ℂ] K.S} {a b : Z.M → V →L[ℂ] V}

theorem mul (h : K.aux_decl_536 X a) (h' : K.aux_decl_536 Y b) : K.aux_decl_536 (X * Y) fun x => a x * b x := fun s x =>
  (h _ x).trans (congrArg (a x) (h' s x))
theorem aux_sym_60 (h : K.aux_decl_536 X a) (h' : K.aux_decl_536 Y b) : K.aux_decl_536 (X - Y) fun x => a x - b x := fun s x => by
  rw [ContinuousLinearMap.sub_apply, map_sub, Pi.sub_apply, h, h']; rfl
theorem smul (c : ℂ) (h : K.aux_decl_536 X a) : K.aux_decl_536 (c • X) fun x => c • a x := fun s x => by
  rw [ContinuousLinearMap.smul_apply, map_smul, Pi.smul_apply, h]; rfl
theorem aux_sym_256 : K.aux_decl_536 0 fun _ => 0 := fun s x => by simp
theorem pow (h : K.aux_decl_536 X a) (m : ℕ) : K.aux_decl_536 (X ^ m) fun x => a x ^ m := by
  induction m with
  | zero => exact fun s x => by simp
  | succ m ih => simpa only [pow_succ] using mul ih h
theorem aux_lem_361 (h : K.aux_decl_536 X a) (h' : K.aux_decl_536 Y b) (e : ∀ x, a x = b x) : X = Y :=
  ContinuousLinearMap.ext fun s => K.inj (funext fun x => by rw [h, h', e])
theorem aux_sym_209 [FiniteDimensional ℂ V] {T : V →L[ℂ] V} (h : IsNilpotent T) : T ^ Module.finrank ℂ V = 0 := by
  obtain ⟨m, hm⟩ := h
  ext v
  have h1 : ∀ k : ℕ, ((T : Module.End ℂ V) ^ k) v = (T ^ k) v := fun k => by
    rw [Module.End.pow_apply, ContinuousLinearMap.coe_pow']; rfl
  have := Module.End.ker_pow_le_ker_pow_finrank (T : Module.End ℂ V) m (show v ∈ _ by rw [LinearMap.mem_ker, h1, hm]; rfl)
  rwa [LinearMap.mem_ker, h1] at this
theorem eq_of_nhds_lem_11 {f f' : E n → V} {y : E n} (h : f =ᶠ[𝓝 y] f') : G.sumDef_89 f y = G.sumDef_89 f' y := by
  simp only [AuxNs3443.sumDef_89, aux_sym_874, h.fderiv_eq]
theorem aux_eq_lem_10742 {f f' : E n → V} {y : E n} (h : f =ᶠ[𝓝 y] f') : G.auxDef_4781 f y = G.auxDef_4781 f' y := by
  simp only [AuxNs3443.auxDef_4781, aux_decl_11, h.fderiv_eq]
theorem eq_of_nhds_lem_5 {f f' : E n → V} {y : E n} (h : f =ᶠ[𝓝 y] f') : G.aux_sym_6275 f y = G.aux_sym_6275 f' y := by
  rw [AuxNs3443.aux_sym_6275, eq_of_nhds_lem_11 h, aux_eq_lem_10742 h]; rfl
theorem aux_eq_lem_2647 (s s' : K.S) (c : AuxStruct121 n Z.M) (y : E n) : G.rep (K.ι (s - s')) c y = G.rep (K.ι s) c y - G.rep (K.ι s') c y := by
  simp only [AuxNs3443.rep, map_sub, Pi.sub_apply]

theorem aux_sym_216 [FiniteDimensional ℂ V] (aux_sym_8878 : complexSumDef_33) (aux_sym_2249 : detComplexDef_5) (aux_sym_6404 : auxDef_11205) (aux_sym_10280 : complexDerivSumDef)
    (hN : K.aux_decl_536 K.P.N fun _ => G.N) (hh : K.aux_decl_536 K.P.h fun _ => G.h) (hL : K.aux_decl_536 K.P.L fun x => G.L (Z.g x))
    (hΛ : K.aux_decl_536 K.P.Λ fun x => G.Λ (Z.g x)) (hgr : finsetAevalDef_2 K.P.n K.P.T) (hst : ∀ u v, K.P.Q (K.d u) v = -K.P.Q u (K.d v))
    (hloc : ∀ x, ∃ c : AuxStruct121 n Z.M, (∀ s s', G.rep (K.ι s) c (c x) = G.rep (K.ι s') c (c x) → K.ι s x = K.ι s' x) ∧
      (∀ᶠ y in 𝓝 (c x), ∀ s, ContDiffAt ℝ ∞ (G.rep (K.ι s) c) y ∧ G.rep (K.ι (K.d s)) c y = G.aux_sym_6275 (G.rep (K.ι s) c) y ∧
        G.rep (K.ι (K.P.N s)) c y = G.N (G.rep (K.ι s) c y) ∧ G.rep (K.ι (K.P.h s)) c y = G.h (G.rep (K.ι s) c y) ∧
        G.rep (K.ι (K.P.L s)) c y = G.L (auxDef_9352 Z.g c y) (G.rep (K.ι s) c y)) ∧
      ∀ f : E n → V, ContDiffAt ℝ ∞ f (c x) →
        G.aux_sym_6275 (fun z => G.L (auxDef_9352 Z.g c z) (f z)) (c x) = G.L (auxDef_9352 Z.g c (c x)) (G.aux_sym_6275 f (c x))) : K.P.AuxNs6412 := by
  have aux_sym_3490 := fun x => aux_sym_2249 n V G (Z.g x) (Z.pos x)
  have aux_sym_10256 := fun x => aux_sym_6404 n V G (Z.g x) (Z.pos x)
  have h_step_15625 : G.complexDef_106 G.N G.N := (aux_sym_8878 n V G).2.2.2.2.2.2.2.1
  refine ⟨⟨aux_lem_361 (aux_sym_60 (mul hL hΛ) (mul hΛ hL)) hh fun x => (aux_sym_3490 x).1.aux_sym_10223,
      aux_lem_361 (aux_sym_60 (mul hh hL) (mul hL hh)) (smul _ hL) fun x => (aux_sym_3490 x).1.hL,
      aux_lem_361 (aux_sym_60 (mul hh hΛ) (mul hΛ hh)) (smul _ hΛ) fun x => (aux_sym_3490 x).1.hΛ,
      _, aux_lem_361 (pow hΛ _) aux_sym_256 fun x => aux_sym_209 (aux_sym_3490 x).1.nil⟩,
    aux_lem_361 (mul hN hL) (mul hL hN) fun x => (aux_sym_3490 x).2.1, aux_lem_361 (mul hN hΛ) (mul hΛ hN) fun x => (aux_sym_3490 x).2.2.1, hgr,
    fun u v => ?_, fun u v => ?_, ?_, ?_, ?_, ?_, hst⟩
  · change ⟪K.P.N u, v⟫_ℂ = ⟪u, K.P.N v⟫_ℂ
    rw [K.inner, K.inner]
    refine congrArg _ (funext fun x => ?_)
    rw [hN, hN, h_step_15625]
    exact congrArg (fun w => G.q _ w / _) (DFunLike.congr_fun (aux_sym_10256 x).2.2.2.2.eq _)
  · change ⟪K.P.L u, v⟫_ℂ = ⟪u, K.P.Λ v⟫_ℂ
    rw [K.inner, K.inner]
    refine congrArg _ (funext fun x => ?_)
    rw [hL, hΛ, (aux_sym_3490 x).2.2.2.2.1]
    exact congrArg (fun w => G.q _ w / _) (DFunLike.congr_fun (aux_sym_10256 x).2.2.2.1 _).symm
  all_goals
    refine LinearMap.ext fun s => K.inj (funext fun x => ?_)
    obtain ⟨c, h1, h2, h3⟩ := hloc x
    have h0 := h2.self_of_nhds
    have e1 := aux_sym_10280 n V G _ _ (h0 s).1
    refine h1 _ _ ?_
  · change G.rep (K.ι (K.d (K.d s))) c (c x) = G.rep (K.ι 0) c (c x)
    rw [(h0 _).2.1, eq_of_nhds_lem_5 (h2.mono fun y hy => (hy s).2.1), e1.2.2.1]
    simp [AuxNs3443.rep]
  · change G.rep (K.ι (K.P.L (K.d s))) c (c x) = G.rep (K.ι (K.d (K.P.L s))) c (c x)
    rw [(h0 _).2.2.2.2, (h0 _).2.1, (h0 _).2.1, eq_of_nhds_lem_5 (h2.mono fun y hy => (hy s).2.2.2.2), h3 _ (h0 s).1]
  · change G.rep (K.ι (K.P.h (K.d s) - K.d (K.P.h s))) c (c x) = G.rep (K.ι ((1 : ℂ) • K.d s)) c (c x)
    rw [one_smul, aux_eq_lem_2647, (h0 _).2.2.2.1, (h0 _).2.1, (h0 _).2.1, eq_of_nhds_lem_5 (h2.mono fun y hy => (hy s).2.2.2.1)]
    exact e1.2.2.2.2.2.2.2.1
  · have hc : ∀ r, G.rep (K.ι (K.P.aux_sym_7769 r)) c (c x) = G.sumDef_89 (G.rep (K.ι r) c) (c x) - G.auxDef_4781 (G.rep (K.ι r) c) (c x) := fun r => by
      change G.rep (K.ι (K.P.N (K.d r) - K.d (K.P.N r))) c (c x) = _
      rw [aux_eq_lem_2647, (h0 _).2.2.1, (h0 _).2.1, (h0 _).2.1, eq_of_nhds_lem_5 (h2.mono fun y hy => (hy r).2.2.1)]
      exact (aux_sym_10280 n V G _ _ (h0 r).1).2.2.2.2.1
    change G.rep (K.ι (K.P.N (K.P.aux_sym_7769 s) - K.P.aux_sym_7769 (K.P.N s))) c (c x) = G.rep (K.ι (K.d s)) c (c x)
    have hn := h2.mono fun y hy => (hy s).2.2.1
    rw [aux_eq_lem_2647, (h0 _).2.2.1, hc, hc, eq_of_nhds_lem_11 hn, aux_eq_lem_10742 hn, (h0 _).2.1, map_sub, sub_sub_sub_comm, e1.2.2.2.2.2.1,
      e1.2.2.2.2.2.2.1, sub_neg_eq_add]
    rfl
end AuxNs1805
end aux_sym_7646.aux_sym_8701
