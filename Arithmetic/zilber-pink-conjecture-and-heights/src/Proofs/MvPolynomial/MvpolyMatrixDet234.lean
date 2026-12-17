import Proofs.MvPolynomial.MvpolyMatrixTrace8
import Proofs.MvPolynomial.MvpolyMatrixComplex64
import Proofs.Matrix.MatrixDetSubmoduleEq49

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_220
open Matrix Complex aux_sym_9078 MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n : ℕ} {Γ : Subgroup (aux_sym_5458 g)} {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (aux_sym_6119 g M))}

def subgroupDef_44 (H : AuxNs165) : Prop := ∀ g n M c 𝒯, aux_sym_8606 g M c 𝒯 → ∀ (D : AuxNs462 g (n + 1) M (aux_sym_1326 n)) (Γ : Subgroup (aux_sym_5458 g)),
  ∀ h ∈ D.aux_sym_4243, ∃ f ∈ subgroupComplexFinsetDef Γ n, ∀ p ∈ aux_decl g n, f p = 0 ↔ ∃ γ ∈ aux_sym_5986 H Γ n, h (aux_sym_178 (aux_sym_692 γ p)) = 0

variable (H : AuxNs165) {γ : aux_sym_5458 (g + (n + 1))} {p q : complexDef_126 g n}
include H
theorem aux_eq_lem_16542 {r : ℕ} (aux_sym_9404 : DetComplexDerivStruct g r M 𝒯) {γ : aux_sym_5458 (g + r)} (a : AuxNs3229 γ) {Z : Set (aux_sym_3628 (g + r))} (aux_sym_5944 : Z ⊆ aux_sym_10858 g r) :
    aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_47 γ.1 '' Z) = aux_sym_47 γ.1 '' aux_sym_1032 (aux_sym_5353 g r M) Z := by
  obtain ⟨S, nm⟩ := aux_sym_9404.fin
  have aux_sym_6129 := fun δ h => ((aux_sym_9404.mem δ).1 h).1
  ext T
  constructor
  · rintro ⟨δ, h, _, ⟨z, hz, rfl⟩, rfl⟩
    have k := (nm _ (AuxNs3229.aux_decl_130 a)).1 δ h
    refine ⟨_, ⟨_, k, z, hz, rfl⟩, ?_⟩
    rw [← H.aux_lem_31527 (aux_sym_6129 _ k) a (aux_sym_5944 hz), ← H.aux_lem_31527 a (aux_sym_6129 δ h) (aux_sym_5944 hz)]
    congr 2
    group
  · rintro ⟨_, ⟨δ, h, z, hz, rfl⟩, rfl⟩
    have k := (nm γ a).1 δ h
    refine ⟨_, k, _, ⟨z, hz, rfl⟩, ?_⟩
    rw [← H.aux_lem_31527 a (aux_sym_6129 _ k) (aux_sym_5944 hz), ← H.aux_lem_31527 (aux_sym_6129 δ h) a (aux_sym_5944 hz), inv_mul_cancel_right]

variable (aux_sym_2324 : matrixSubgroupComplexDef_3)
include aux_sym_2324
theorem eq_zero_of_complex_lem_97 {f : complexDef_126 g n → ℂ} (hf : f ∈ subgroupComplexFinsetDef Γ n) (a : γ ∈ aux_sym_5986 H Γ n) (h : p ∈ aux_decl g n) (z : f p = 0) :
    f (aux_sym_692 γ p) = 0 := by
  obtain ⟨k, m, s, u, hu, rfl⟩ := hf
  obtain ⟨τ, hτ, v, y, -, rfl⟩ := aux_ne_zero_lem_99 aux_sym_2324 h
  obtain ⟨γ₀, b, l, x, d⟩ := aux_sym_8795 H a
  rw [of_complex_lem_247 H d hτ]
  have e : ∀ α ∈ s, aux_sym_10603 m (u α) (aux_sym_47 γ₀.1 τ) (toR (aux_sym_345 γ₀.1) *ᵥ v + fun i => (l i : ℝ)) = _ * (_ * aux_sym_10603 m (u α) τ v) :=
    fun α hα => by
      obtain ⟨-, aux_sym_7167, aux_sym_4350, -⟩ := ((aux_sym_2324 g).2 Γ k m (u α)).1 (hu α hα)
      exact (aux_sym_4350 _ (aux_sym_918.aux_sym_9938 H.aux_sym_1247 γ₀ hτ) _ l).trans (congrArg _ (aux_sym_7167 γ₀ b τ hτ v))
  simp only [aux_sym_10603] at e z ⊢
  generalize (toR (aux_sym_345 γ₀.1) *ᵥ v + fun i => (l i : ℝ)) = w at e ⊢
  have e0 : aux_sym_2758 (-(m * aux_decl_318 (aux_sym_47 γ₀.1 τ) w)) ≠ 0 := exp_ne_zero _
  refine (mul_eq_zero.1 ?_).resolve_right e0
  rw [Finset.sum_mul, ← mul_zero (aux_sym_2758 (m * ((fun i => (l i : ℝ)) ⬝ᵥ J (Fin g) ℝ *ᵥ toR (aux_sym_345 γ₀.1) *ᵥ v : ℝ)) *
    (den γ₀.1 τ).det ^ k * aux_sym_2758 (-(m * aux_decl_318 τ v))), ← z, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α hα => by linear_combination (∏ j, y j ^ α j) * e α hα

variable (aux_sym_8362 : finrankComplexIInfDef) (aux_sym_9404 : DetComplexDerivStruct g (n + 1) M 𝒯) (D : AuxNs462 g (n + 1) M (aux_sym_1326 n))
include aux_sym_8362 aux_sym_9404
theorem aux_sym_1975 {Y : Set (complexDef_126 g n)} (hY : Y ⊆ aux_decl g n) : up (aux_sym_10858 g (n + 1)) D.θ aux_sym_178 Y =
    aux_sym_1032 (aux_sym_5353 g (n + 1) M) {T | ∃ p ∈ Y, ∃ t, T = aux_sym_178 p + aux_sym_119 g n t} := by
  ext T
  constructor
  · rintro ⟨h, p, hp, e⟩
    obtain ⟨δ, a, t, e⟩ := (aux_iff_lem_1136 H aux_sym_8362 D (aux_sym_3387 H aux_sym_2324 (hY hp)).1 h).1 e
    exact ⟨δ, a, _, ⟨p, hp, t, rfl⟩, e⟩
  · rintro ⟨δ, a, _, ⟨p, hp, t, rfl⟩, rfl⟩
    have m := (aux_sym_3387 H aux_sym_2324 (hY hp)).1
    have m' := H.aux_sym_7798 ((aux_sym_9404.mem δ).1 a).1 (aux_sym_2460 H m t)
    exact ⟨m', p, hp, (aux_iff_lem_1136 H aux_sym_8362 D m m').2 ⟨δ, a, t, rfl⟩⟩

theorem aux_eq_lem_9401 (a : γ ∈ aux_sym_5986 H Γ n) {Y : Set (complexDef_126 g n)} (hY : Y ⊆ aux_decl g n) :
    up (aux_sym_10858 g (n + 1)) D.θ aux_sym_178 (aux_sym_692 γ '' Y) = aux_sym_47 γ.1 '' up (aux_sym_10858 g (n + 1)) D.θ aux_sym_178 Y := by
  rw [aux_sym_1975 H aux_sym_2324 aux_sym_8362 aux_sym_9404 D hY, aux_sym_1975 H aux_sym_2324 aux_sym_8362 aux_sym_9404 D (by rintro _ ⟨p, hp, rfl⟩; exact (aux_sym_8085 H aux_sym_2324 a (hY hp)).1),
    ← aux_eq_lem_16542 H aux_sym_9404 a.1.1 (by rintro _ ⟨p, hp, t, rfl⟩; exact aux_sym_2460 H (aux_sym_3387 H aux_sym_2324 (hY hp)).1 t)]
  have k : ∀ p ∈ Y, ∃ u, ∀ t, aux_sym_178 (aux_sym_692 γ p) + aux_sym_119 g n t = aux_sym_47 γ.1 (aux_sym_178 p + aux_sym_119 g n (u + t)) := fun p hp => by
    have m := (aux_sym_3387 H aux_sym_2324 (hY hp)).1
    exact (aux_sym_8085 H aux_sym_2324 a (hY hp)).2.imp fun u e t => by rw [e, ← eq_of_complex_lem_1010 H a.1.1 (aux_sym_2460 H m u), eq_of_complex_lem_490 H m]
  congr 1
  ext T
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, t, rfl⟩
    obtain ⟨u, e⟩ := k p hp
    exact ⟨_, ⟨p, hp, _, rfl⟩, (e t).symm⟩
  · rintro ⟨_, ⟨p, hp, t, rfl⟩, rfl⟩
    obtain ⟨u, e⟩ := k p hp
    exact ⟨_, ⟨p, hp, rfl⟩, t - u, by rw [e, add_sub_cancel]⟩

theorem aux_eq_lem_14246 (aux_sym_8407 : aux_sym_10729) (hΓ : ∀ γ₀ : aux_sym_5458 g, AuxNs1940 (2 * M) γ₀.1 1 → γ₀ ∈ Γ) (hp : p ∈ aux_decl g n) (hq : q ∈ aux_decl g n)
    (h : aux_sym_5591 (D.θ (aux_sym_178 p)) (D.θ (aux_sym_178 q))) : ∃ γ ∈ aux_sym_5986 H Γ n, q = aux_sym_692 γ p := by
  obtain ⟨δ, a, t, e⟩ := (aux_iff_lem_1136 H aux_sym_8362 D (aux_sym_3387 H aux_sym_2324 hp).1 (aux_sym_3387 H aux_sym_2324 hq).1).1 h
  obtain ⟨τ, hτ, v, y, hy, rfl⟩ := aux_ne_zero_lem_99 aux_sym_2324 hp
  obtain ⟨τ', hτ', v', y', hy', rfl⟩ := aux_ne_zero_lem_99 aux_sym_2324 hq
  obtain ⟨aux_sym_6129, pr⟩ := (aux_sym_9404.mem δ).1 a
  obtain ⟨γ₀, b, κ, d⟩ := H.aux_decl_456 aux_sym_6129
  rw [eq_of_complex_lem_151, eq_of_complex_lem_151, aux_sym_119, ← H.aux_eq_lem_15556 hτ _ (of_complex_lem_309 y _), add_assoc, ← add_smul] at e
  obtain ⟨s, -, hs⟩ := pr _ (H.aux_sym_208 hτ (aux_sym_3836 n v) (of_complex_lem_309 y (aux_decl_318 τ v + t)))
  rw [← e] at hs
  obtain ⟨x, hx⟩ := (aux_sym_9404.off _ (H.aux_sym_208 hτ' (aux_sym_3836 n v') (of_complex_lem_309 y' (aux_decl_318 τ' v')))).2 none
  obtain rfl : y' = y := funext fun j => mul_left_cancel₀ hx (by
    rw [← of_complex_lem_673 H aux_sym_8407 hτ' v' hy', hs, Pi.smul_apply, Pi.smul_apply, of_complex_lem_673 H aux_sym_8407 hτ v hy, smul_mul_assoc])
  rw [H.aux_lem_22877 hτ _ (of_complex_lem_309 y' _) d] at e
  have aux_sym_4960 := (of_complex_lem_309 y' (aux_decl_318 τ v + t)).add (aux_lem_20493 (H.aux_lem_8711 (aux_sym_345 γ₀.1) (aux_sym_6010 b) d.aux_sym_4960 (aux_sym_3836 n v)))
  have e1 := congrArg aux_sym_358 e
  have e2 := congrArg aux_sym_4028 e
  rw [H.aux_eq_lem_6941 hτ' _ (of_complex_lem_309 y' _), H.aux_eq_lem_6941 (aux_sym_918.aux_sym_9938 H.aux_sym_1247 γ₀ hτ) _ aux_sym_4960] at e1
  rw [H.aux_eq_lem_12786 hτ' _ (of_complex_lem_309 y' _), H.aux_eq_lem_12786 (aux_sym_918.aux_sym_9938 H.aux_sym_1247 γ₀ hτ) _ aux_sym_4960, eq_of_matrix_lem_222] at e2
  obtain ⟨γ, u, w⟩ := aux_sym_10787 (n := n) H (hΓ γ₀ (H.aux_eq_lem_10275 d ▸ (aux_sym_9404.aux_sym_6874 δ a).1.resolve_right fun c => n.succ_ne_zero c.1))
    fun i => b i 0
  refine ⟨γ, u, ?_⟩
  rw [of_complex_lem_247 H w hτ, e1, show v' = toR (aux_sym_345 γ₀.1) *ᵥ v + fun i => (b i 0 : ℝ) from funext fun i => by
    simpa [aux_sym_3836, aux_sym_4062, aux_sym_6010] using congrFun (congrFun e2 i) 0]

omit aux_sym_9404 in
theorem aux_lem_32894 (aux_sym_1305 : AuxNs6594) (aux_sym_4723 : auxDef_8349) (tr : auxDef_13267) (aux_sym_8407 : aux_sym_10729) (go : auxDef_1748) (hb : aux_sym_7922) (mu' : auxDef_8166) (aux_sym_10135 : auxDef_9635) (al : schemeFinrankDef)
    (aux_sym_10622 : complexDef_390) (aux_sym_9922 : auxDef_7539) (f2 : subgroupDef_44 H) : auxDef_3938 := by
  rintro z g n Γ ⟨N, aux_sym_3759, hN⟩
  obtain ⟨M₀, p₀, h⟩ := (((go g).aux_decl_400 (mu' g)).aux_decl_400 (al g)).aux_decl_400 (z g)
  have aux_sym_3308 : N ∣ M₀ * N := Dvd.intro_left M₀ rfl
  obtain ⟨⟨⟨⟨c, 𝒯, G⟩, mu'⟩, al⟩, z⟩ := h _ (Nat.mul_pos p₀ aux_sym_3759) (Dvd.intro N rfl)
  generalize M₀ * N = M at *
  obtain ⟨D⟩ := mu' (n + 1) (aux_sym_1326 n) aux_mem_lem_51
  have aux_sym_9404 := hb g (n + 1) M c 𝒯 G
  obtain ⟨sp, aux_sym_3558⟩ := al _ _ D
  obtain ⟨u1, 𝔥, T, v1, v2, v3, aux_sym_5719⟩ := aux_sym_9922 g n M c 𝒯 G D
  have aux_sym_10448 := fun p (h : p ∈ aux_decl g n) => (aux_sym_3387 H aux_sym_2324 h).1
  have aux_sym_3644 := fun p (a : p ∈ aux_decl g n) q (b : q ∈ aux_decl g n) =>
    aux_eq_lem_14246 (Γ := Γ) H aux_sym_2324 aux_sym_8362 aux_sym_9404 D aux_sym_8407 (fun γ₀ h => hN γ₀ (aux_sym_918.aux_sym_7137 (aux_sym_3308.mul_left 2) h)) a b
  have hl : ∀ Y ⊆ aux_decl g n, ∀ Y' ⊆ aux_decl g n, up (aux_sym_10858 g (n + 1)) D.θ aux_sym_178 Y = up (aux_sym_10858 g (n + 1)) D.θ aux_sym_178 Y' →
      aux_decl_443 (subgroupDef_53 Γ) Y ⊆ aux_decl_443 (subgroupDef_53 Γ) Y' := by
    rintro Y a Y' b e q ⟨p, hp, k⟩
    obtain ⟨γ, x, rfl⟩ := (aux_iff_lem_1753 H aux_sym_2324 (a hp)).1 k
    obtain ⟨-, p', hp', k⟩ := e.subset ⟨aux_sym_10448 p (a hp), p, hp, aux_sym_10057 _⟩
    obtain ⟨δ, y, rfl⟩ := aux_sym_3644 p' (b hp') p (a hp) k
    exact ⟨p', hp', (aux_iff_lem_1753 H aux_sym_2324 (b hp')).2 ⟨_, mul_mem x y, (aux_eq_lem_7150 H aux_sym_2324 y x (b hp')).symm⟩⟩
  have dX : ∀ 𝔥 B v₀ L w₀, aux_sym_10990 𝔥 B v₀ L w₀ ⊆ aux_decl g n := fun 𝔥 B v₀ L w₀ p ⟨a, _, w, _, e⟩ =>
    ⟨a.1, fun j => (congrFun e j).trans_ne (exp_ne_zero _)⟩
  refine fin aux_sym_1305.fld_1254 aux_sym_1305.fld_476 aux_sym_1305.fld_560 aux_sym_1305.fld_2446 tr (a := aux_sym_692) (Γ := aux_sym_5986 H Γ n) (σ := aux_sym_178) (θ := D.θ)
    (aux_sym_1305.fld_1818 _ _ _ _ _ D.model).1 (aux_sym_1305.fld_2746 _ _ _ _ _ _ _ _ _ D.model sp).1 (fun V h => z _ _ D V h trivial) D.model.ne
    aux_sym_10448 ⟨𝔥, T, v1, v2, v3⟩ ?_
    (fun p a => ⟨by rw [aux_sym_692, aux_sym_918.aux_sym_324 H.aux_sym_1247, (aux_sym_3387 H aux_sym_2324 a).2], fun γ b => ⟨(aux_sym_8085 H aux_sym_2324 b a).1,
      fun δ d => aux_eq_lem_7150 H aux_sym_2324 b d a⟩⟩) (fun p a q => aux_iff_lem_1753 H aux_sym_2324 a) (fun γ a W cl => ?_) ?_ aux_sym_3644
    (fun f hf => ⟨eq_zero_of_subgroup_complex_lem_3 H aux_sym_1305.fld_245 aux_sym_8362 aux_sym_8407 aux_sym_10622 aux_sym_10135 aux_sym_2324 G aux_sym_9404 D aux_sym_3759 hN aux_sym_3308 hf, fun γ a p b => eq_zero_of_complex_lem_97 H aux_sym_2324 hf a b⟩) (f2 g n M c 𝒯 G D Γ)
    {Y | Y ⊆ aux_decl g n ∧ D.aux_sym_1043 (up (aux_sym_10858 g (n + 1)) D.θ aux_sym_178 Y)} ?_ (fun S => ⟨?_, ?_⟩) fun S' s => ⟨fun h => ?_, ?_⟩
  · have := aux_sym_3558 𝔥 T v1 v2
    rw [show Module.finrank ℚ (aux_sym_1326 n) = 1 from finrank_span_singleton fun e => by
      simpa using congrFun (congrFun e 0) 0, aux_sym_5719, ← v3] at this
    exact Nat.succ_injective this
  · have k : F.aux_sym_223 (aux_sym_10858 g (n + 1)) D.aux_sym_4243 {T ∈ aux_sym_10858 g (n + 1) | aux_sym_47 γ.1 T ∈ W} :=
      aux_lem_6636 (fun _ h => h.1) fun T t aux_sym_4826 => by
        obtain ⟨f', x, y, w⟩ := ne_zero_of_complex_lem_74 cl (H.aux_sym_7798 a.1.1 t) fun c => aux_sym_4826 ⟨t, c⟩
        obtain ⟨f, x', e⟩ := ((aux_sym_10135 g _ M c 𝒯 G _ D).2.2 γ a.1.1).bwd f' x
        exact ⟨f, x', fun q hq => (e q _ ⟨hq.1, rfl⟩).2 (y _ hq.2), fun c => w ((e T _ ⟨t, rfl⟩).1 c)⟩
    convert aux_decl_44 aux_sym_10448 k using 1
    refine Set.ext fun p => and_congr_right fun hp => ?_
    obtain ⟨x, t, e⟩ := aux_sym_8085 H aux_sym_2324 a hp
    have m := H.aux_sym_7798 a.1.1 (aux_sym_10448 p hp)
    exact (aux_lem_14402 cl m (aux_sym_10448 _ x) ((aux_iff_lem_1136 H aux_sym_8362 D m (aux_sym_10448 _ x)).2 ⟨1, one_mem _, t, by
      rw [aux_sym_918.aux_sym_324 H.aux_sym_1247, e, eq_of_complex_lem_1010 H a.1.1 (aux_sym_10448 p hp)]⟩)).trans (and_iff_right (aux_sym_10448 p hp)).symm
  · obtain ⟨S, nm⟩ := aux_sym_9404.fin
    obtain ⟨S', x, y⟩ := mem_of_subgroup_lem_27 (Γ := aux_sym_5986 H Γ n) (Γ₁ := aux_sym_5353 g (n + 1) M) S.finite_toSet fun γ a =>
      (nm γ a.1.1).2.imp fun _ h => ⟨h.1, h.2.2⟩
    refine ⟨S', x, fun γ a => (y γ a).imp fun γ' h => ⟨h.1, h.2.1, fun p hp => ?_⟩⟩
    obtain ⟨w, e⟩ := aux_sym_8085 H aux_sym_2324 (mul_mem (inv_mem h.2.1) a) hp
    exact (aux_iff_lem_1136 H aux_sym_8362 D (aux_sym_10448 p hp) (aux_sym_10448 _ w)).2 ⟨_, h.2.2, e⟩
  · rintro Y ⟨hY, 𝔨, T', a, b, e⟩
    refine ⟨hY, fun γ x => ⟨by rintro _ ⟨p, hp, rfl⟩; exact (aux_sym_8085 H aux_sym_2324 x (hY hp)).1, ?_⟩⟩
    have aux_sym_9366 := ((H.aux_sym_1112 g _).2.2.1 γ x.1.1).1
    obtain ⟨h_step_22272, j⟩ := aux_sym_6390.exists_of_det_lem_2 (aux_sym_6390.det_lem_19 aux_sym_9366) 𝔨
    obtain ⟨-, aux_sym_5336, -, aux_sym_5555⟩ := aux_sym_4723 g _ _ aux_sym_9366
    obtain ⟨-, aux_sym_3657, aux_sym_9236, -⟩ := (aux_sym_5555 𝔨 h_step_22272 j).2.2 T' a.1
    refine ⟨h_step_22272, _, aux_sym_3657 a, (aux_sym_6390.iff_of_det_lem_3 (aux_sym_6390.det_lem_19 aux_sym_9366) (aux_sym_5336 _) j).1 b, ?_⟩
    rw [aux_eq_lem_9401 H aux_sym_2324 aux_sym_8362 aux_sym_9404 D x hY, e, ← aux_eq_lem_16542 H aux_sym_9404 x.1.1 fun _ h => h.1, ← aux_sym_9236,
      show aux_sym_47 γ.1 = complexDef_601 (aux_sym_345 γ.1) from funext (aux_sym_4863 _)]
  · rintro ⟨𝔨, B, v₀, L, w₀, a, b, e⟩
    exact ⟨aux_sym_10990 𝔨 B v₀ L w₀, ⟨dX _ _ _ _ _, ((u1 _).2 ⟨𝔨, B, v₀, L, w₀, a, b, rfl⟩).2⟩, e⟩
  · rintro ⟨Y, ⟨hY, s⟩, rfl⟩
    obtain ⟨𝔨, B, v₀, L, w₀, a, b, e⟩ := (u1 (up (aux_sym_10858 g (n + 1)) D.θ aux_sym_178 Y)).1
      ⟨fun _ ⟨t, p, hp, k⟩ => ⟨t, p, hY hp, k⟩, s⟩
    exact ⟨𝔨, B, v₀, L, w₀, a, b, (hl _ hY _ (dX _ _ _ _ _) e).antisymm (hl _ (dX _ _ _ _ _) _ hY e.symm)⟩
  · have e := aux_eq_lem_127 aux_sym_10448 (sp.sub S' h).1.1 s
    exact ⟨_, ⟨fun _ h => h.1, e.symm ▸ h⟩, e.symm⟩
  · rintro ⟨Y, h, rfl⟩
    exact h.2

end aux_sym_2832.aux_sym_220
