import Proofs.Convex.ConvexMatrixDetEqZero
import Proofs.Matrix.MatrixFinrankSubmoduleEq8
import Proofs.Matrix.MatrixDetLinearMap21

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.aux_sym_1764
open Matrix Complex aux_sym_6671 Filter Topology Module AuxNs6218 AuxNs1671.L
open aux_sym_9078 (aux_sym_3628 aux_sym_1179 aux_sym_2528)
open aux_sym_2832 (aux_sym_358 aux_sym_10858 aux_sym_7649)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} {T T' Y Y' : aux_sym_3628 (g + r)} {B : AuxNs6218 g} {x : B.P r}

def AuxNs297 (T T' Y : aux_sym_3628 (g + r)) : Prop := ∃ k : aux_sym_3628 (g + r), k.det ≠ 0 ∧ aux_sym_1179 T' * k = aux_sym_7649 T * fromRows (1 : aux_sym_3628 (g + r)) Y
theorem AuxNs297.aux_sym_1303 (d : (aux_sym_7649 T).det ≠ 0) (h : AuxNs297 T T' Y) : ((aux_sym_7649 T)⁻¹ * aux_sym_1179 T').toRows₁.det ≠ 0 ∧
    Y * ((aux_sym_7649 T)⁻¹ * aux_sym_1179 T').toRows₁ = ((aux_sym_7649 T)⁻¹ * aux_sym_1179 T').toRows₂ := by
  obtain ⟨k, -, e⟩ := h
  replace e := congrArg (fun X : Matrix (aux_sym_9078.aux_sym_6975 (g + r)) (Fin (g + r)) ℂ => (aux_sym_7649 T)⁻¹ * X) e
  simp only [← Matrix.mul_assoc, nonsing_inv_mul _ d.isUnit, Matrix.one_mul] at e
  rw [← fromRows_toRows ((aux_sym_7649 T)⁻¹ * aux_sym_1179 T'), fromRows_mul, fromRows_ext_iff] at e
  exact ⟨det_ne_zero_of_right_inverse e.1, by rw [← e.2, mul_assoc, mul_eq_one_comm.1 e.1, mul_one]⟩
theorem AuxNs297.aux_lem_361 (d : (aux_sym_7649 T).det ≠ 0) (h : AuxNs297 T T' Y) (h' : AuxNs297 T T' Y') : Y = Y' :=
  ((isUnit_iff_isUnit_det _).2 (h.aux_sym_1303 d).1.isUnit).mul_right_cancel ((h.aux_sym_1303 d).2.trans (h'.aux_sym_1303 d).2.symm)
theorem AuxNs297.aux_lem_276 (h : AuxNs297 T T' Y) : aux_sym_358 T' * (1 + aux_sym_358 Y) = aux_sym_358 T + aux_sym_2528 (aux_sym_358 T) * aux_sym_358 Y := by
  obtain ⟨k, -, e⟩ := h
  have n : ∀ (i : Fin g) (j : Fin r), Fin.natAdd g j ≠ Fin.castAdd r i := fun i j e => by have := congrArg Fin.val e; simp at this; omega
  rw [aux_sym_7649, fromCols_mul_fromRows, Matrix.mul_one, aux_sym_1179, fromRows_mul, Matrix.one_mul] at e
  have e1 : ∀ i j, k (Fin.castAdd r i) (Fin.castAdd r j) = (1 + aux_sym_358 Y) i j := fun i j => by
    simpa [mul_apply, Fin.sum_univ_add, aux_sym_1179, aux_sym_2832.low, aux_sym_358, one_apply] using congrFun (congrFun e (.inr (Fin.castAdd r i))) (Fin.castAdd r j)
  have e2 : ∀ i j, k (Fin.natAdd g i) (Fin.castAdd r j) = 0 := fun i j => by
    simpa [mul_apply, Fin.sum_univ_add, aux_sym_1179, aux_sym_2832.low, one_apply, n] using congrFun (congrFun e (.inr (Fin.natAdd g i))) (Fin.castAdd r j)
  ext i j
  simpa [mul_apply, Fin.sum_univ_add, aux_sym_1179, aux_sym_2832.low, aux_sym_358, aux_sym_2528, e1, e2, (n _ _).symm] using
    congrFun (congrFun e (.inl (Fin.castAdd r i))) (Fin.castAdd r j)

theorem aux_decl_61 (a : AuxStruct182) (y : AuxStruct44) (h : x ∈ B.X r) : ∃ (m : ℕ) (ch : B.P r → Fin m ⊕ Fin B.D.n → ℂ) (V₀ V φ : _)
    (Y : (Fin m → ℂ) →ₗ[ℂ] aux_sym_3628 (g + r)) (L : _ →ₗ[ℂ] aux_sym_3583 B.E.n ℂ), AuxNs573 (B.X r) x aux_decl_368 ch V₀ V φ ∧ (∀ v, v ∘ Sum.inr = 0 → v ∈ V) ∧
    (∀ z ∈ B.X r, L (ch z) = B.E.co (B.aux_decl_311 x) (B.aux_decl_311 z) ∧ ch z ∘ Sum.inr = B.D.co x.2 z.2 ∧ ∀ w, ch z ∘ Sum.inl = w ↔ AuxNs297 x.1 z.1 (Y w)) ∧
    ∀ 𝔨, aux_sym_2832.aux_sym_5787 𝔨 x.1 → ∃ U : Submodule ℂ (Fin m → ℂ), finrank ℂ U = aux_sym_2832.aux_sym_5355 𝔨 x.1 ∧
      ∀ z ∈ B.X r, z.1 ∈ aux_sym_2832.aux_sym_179 𝔨 x.1 ↔ ch z ∘ Sum.inl ∈ U := by
  obtain ⟨𝔭, p, q⟩ := (a.l.fld_1691 g r).2.1
  obtain ⟨aux_sym_1323, aux_sym_1492, -⟩ := q _ h.1
  obtain ⟨Ω, Φ, Ξ, ⟨o, aux_sym_3836, aux_sym_543, h_step_13866, im⟩, aux_sym_5420, ind, aux_sym_638, -, sub⟩ := a.l.fld_1393 g r 𝔭 _ (aux_sym_1323.aux_sym_9307 a.l)
  have d := (a.l.aux_sym_8447 g r _ h.1).1
  have aux_sym_3129 : B.D.y₀ ∈ B.D.X := mem_connectedComponentIn B.D.mem
  let Y := Fintype.linearCombination ℂ Ξ
  have iY : Function.Injective Y := (injective_iff_map_eq_zero Y).2 fun w e => funext (Fintype.linearIndependent_iff.1 ind w e)
  replace aux_sym_638 : ∀ w ∈ Ω, AuxNs297 x.1 (Φ w) (Y w) := aux_sym_638
  let ω := Function.invFunOn Φ Ω
  have aux_sym_3055 : ∀ T ∈ aux_sym_10858 g r, ω T ∈ Ω ∧ Φ (ω T) = T := fun T m => Function.invFunOn_pos ((im.trans aux_sym_1492).ge m)
  have aux_sym_2416 : ∀ T ∈ aux_sym_10858 g r, AuxNs297 x.1 T (Y (ω T)) := fun T m => by simpa only [(aux_sym_3055 T m).2] using aux_sym_638 _ (aux_sym_3055 T m).1
  have aux_sym_9490 : ∀ w ∈ Ω, Φ w ∈ aux_sym_10858 g r ∧ ω (Φ w) = w := fun w m =>
    have := (im.trans aux_sym_1492).le ⟨w, m, rfl⟩
    ⟨this, iY ((aux_sym_2416 _ this).aux_lem_361 d (aux_sym_638 w m))⟩
  obtain ⟨b, -, s⟩ := aux_sym_2902.AuxNs2056.eq_of_linear_map_lem_29 B.aux_sym_10830
  obtain ⟨Λ, hΛ⟩ := aux_sym_7086 s a.G.f.fld_267 a.G.f.fld_1845 y.ch y.aut (τ := aux_sym_358 x.1) h.1.2
  obtain ⟨ψ, hψ⟩ := complex_analytic_eq_lem_2 fun k => of_complex_lem_324 y.ch y.aut h.2 aux_sym_3129 (p := id) (fun _ => id) (.aux_decl_151 fun i => .aux_decl_157 (aux_mem_lem_1389 i)) (LinearMap.proj k)
  obtain ⟨l, hl⟩ := Y.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 iY)
  let ch := fun z : B.P r => Sum.elim (ω z.1) (B.D.co x.2 z.2)
  have h_step_46155 : ch '' B.X r = LinearMap.funLeft ℝ ℂ Sum.inl ⁻¹' Ω ∩ LinearMap.funLeft ℝ ℂ Sum.inr ⁻¹' (B.D.co x.2 '' B.D.X) :=
    Set.ext fun v => ⟨fun ⟨z, m, e⟩ => e ▸ ⟨(aux_sym_3055 _ m.1).1, _, m.2, rfl⟩, fun ⟨m, u, m', e⟩ => ⟨(Φ _, u), ⟨(aux_sym_9490 _ m).1, m'⟩,
      funext (Sum.rec (congrFun (aux_sym_9490 _ m).2) (congrFun e))⟩⟩
  have aux_sym_1771 : ∀ {α β : Type} (f : α → β) (v : β → ℂ), Tendsto (· ∘ f) (𝓝 v) (𝓝 (v ∘ f)) := fun f v =>
    (continuous_pi fun i => continuous_apply (f i)).tendsto v
  have aux_sym_2072 : ∀ {α β : Type} [Fintype α] [Fintype β] (f : α → β) (v : β → ℂ), AnalyticAt ℂ (fun v : β → ℂ => v ∘ f) v := fun f v =>
    (LinearMap.toContinuousLinearMap (LinearMap.funLeft ℂ ℂ f)).analyticAt v
  let F := fun {α : Type} u => (LinearMap.eqLocus (B.D.pm u).mulVecLin .id).comap (LinearMap.funLeft ℂ ℂ (Sum.inr (α := α)))
  refine ⟨_, ch, LinearMap.eqLocus (LinearMap.funLeft ℂ ℂ (Sum.inl ∘ Prod.swap)) (LinearMap.funLeft ℂ ℂ Sum.inl) ⊓ F B.D.y₀, F x.2,
    fun v => Sum.elim (aux_sym_2832.aux_sym_261 (Φ (v ∘ Sum.inl))) (ψ (v ∘ Sum.inr)), Y, aux_sym_2902.aux_sym_6279.linearMapDef_122 ℂ B.e ∘ₗ LinearMap.prod
      (Λ ∘ₗ ⟨⟨aux_sym_358, fun _ _ => rfl⟩, fun _ _ => rfl⟩ ∘ₗ Y ∘ₗ LinearMap.funLeft ℂ ℂ Sum.inl) (LinearMap.funLeft ℂ ℂ Sum.inr),
    ⟨h, funext (Sum.rec (congrFun ((congrArg ω h_step_13866).symm.trans (aux_sym_9490 0 aux_sym_543).2)) (congrFun aux_eq_zero_lem_1764)), fun z m z' m' e => Prod.ext ?g1
      (aux_lem_12599 y.ch y.aut h.2 m.2 m'.2 (congrArg (· ∘ Sum.inr) e)), h_step_46155 ▸ (aux_sym_3836.linear_preimage _).inter
        ((convex_lem_11 y.hc y.coe h.2).linear_preimage _), fun z m => ⟨(eventually_nhds_eq_lem_11 y.ch h.2 m.2).1, ?g2⟩,
      ⟨fun z m => ⟨funext fun i => m.1.1.apply i.1 i.2, (eventually_nhds_eq_lem_11 y.ch aux_sym_3129 m.2).1⟩, ?aux_sym_8244⟩, .aux_decl_151 (Sum.rec (fun i => ?aux_sym_10718) fun i => ?aux_sym_1654),
      fun z m => ⟨analyticAt_pi_iff.2 (Sum.rec (fun i => ?aux_sym_4651) fun i => ?aux_sym_421), ?aux_sym_9160⟩⟩, fun v e => ?aux_sym_712,
    fun z m => ⟨?aux_sym_8560, rfl, fun w => ⟨fun e => e ▸ aux_sym_2416 _ m.1, fun e => iY ((aux_sym_2416 _ m.1).aux_lem_361 d e)⟩⟩, fun 𝔨 n => ?aux_sym_2047⟩
  case g1 => exact (aux_sym_3055 _ m.1).2.symm.trans ((congrArg (fun v => Φ (v ∘ Sum.inl)) e).trans (aux_sym_3055 _ m'.1).2)
  case g2 =>
    rw [h_step_46155]
    filter_upwards [(aux_sym_1771 Sum.inl (ch z)).eventually (o.mem_nhds (aux_sym_3055 _ m.1).1), (aux_sym_1771 Sum.inr (ch z)).eventually (eventually_nhds_eq_lem_11 y.ch h.2 m.2).2]
      with v i j k using ⟨i, j k⟩
  case aux_sym_8244 =>
    filter_upwards [(aux_sym_1771 Sum.inr (aux_decl_368 x)).eventually (eventually_nhds_eq_lem_11 y.ch aux_sym_3129 h.2).2, ((continuous_pi fun i => continuous_pi fun j =>
      continuous_apply (Sum.inl (Fin.castAdd r i, Fin.castAdd r j))).tendsto (aux_decl_368 x)).eventually
        (AuxNs383.aux_sym_4958.aux_lem_1473 ((AuxNs383.aux_sym_4958.aux_eq_lem_9959 h.1.2).symm ▸ h.1.2))] with v i j k
    obtain ⟨u, m, e⟩ := i k.2
    have s : ∀ i j, v (.inl (j, i)) = v (.inl (i, j)) := fun i j => congrFun k.1 (i, j)
    refine ⟨(of fun i j => v (.inl (i, j)), u), ⟨⟨Matrix.ext s, ?_⟩, m⟩, funext (Sum.rec (fun _ => rfl) (congrFun e))⟩
    convert j using 1
    ext i j
    simp only [AuxNs383.aux_sym_4958.aux_sym_4960, of_apply, submatrix_apply, s (Fin.castAdd r i)]
    ring
  case aux_sym_10718 =>
    have aux_sym_6612 : aux_sym_9292 (aux_sym_138 (B.X r) aux_decl_368) fun z => aux_sym_1179 z.1 :=
      .aux_decl_151 (Sum.rec (fun i => .aux_decl_151 fun j => .aux_decl_157 (aux_mem_lem_1389 (Sum.inl (i, j)))) fun i => .const ((1 : aux_sym_3628 (g + r)) i))
    have r1 := aux_sym_6612.aux_sym_378 (mulLeftLinearMap _ ℂ (aux_sym_7649 x.1)⁻¹)
    have r2 : aux_sym_9292 (aux_sym_138 (B.X r) aux_decl_368) fun z => Y (ω z.1) := .aux_decl_151 fun i => .solve (M := fun z : B.P r => ((aux_sym_7649 x.1)⁻¹ * aux_sym_1179 z.1).toRows₁ᵀ)
      (b := fun z : B.P r => ((aux_sym_7649 x.1)⁻¹ * aux_sym_1179 z.1).toRows₂ i)
      (.aux_decl_151 fun i => .aux_decl_151 fun j => .aux_decl_157 (r1 (entryLinearMap ℂ ℂ (Sum.inl j) i))) (.aux_decl_151 fun j => .aux_decl_157 (r1 (entryLinearMap ℂ ℂ (Sum.inr i) j)))
      fun z m => ⟨(det_transpose _).trans_ne ((aux_sym_2416 _ m.1).aux_sym_1303 d).1, (mulVec_transpose _ _).trans (congrFun ((aux_sym_2416 _ m.1).aux_sym_1303 d).2 i)⟩
    replace r2 := (r2.aux_sym_378 l).aux_sym_378 (LinearMap.proj i)
    simp only [← LinearMap.comp_apply l, hl] at r2
    exact r2
  case aux_sym_1654 =>
    exact (of_complex_lem_324 y.ch y.aut aux_sym_3129 h.2 (S := B.X r) (c := aux_decl_368) (fun _ m => m.2) (.aux_decl_151 fun i => .aux_decl_157 (aux_mem_lem_1389 (Sum.inr i)))).aux_sym_378 (LinearMap.proj i)
  case aux_sym_4651 => exact (aux_sym_5420 i.1 i.2 _ (aux_sym_3055 _ m.1).1).comp_of_eq (aux_sym_2072 Sum.inl (ch z)) rfl
  case aux_sym_421 => exact (analyticAt_pi_iff.1 (hψ _ m.2).1 i).comp_of_eq (aux_sym_2072 Sum.inr (ch z)) rfl
  case aux_sym_9160 => exact congrArg₂ Sum.elim (congrArg aux_sym_2832.aux_sym_261 (aux_sym_3055 _ m.1).2) (hψ _ m.2).2
  case aux_sym_712 =>
    change B.D.pm x.2 *ᵥ (v ∘ Sum.inr) = v ∘ Sum.inr
    rw [e, mulVec_zero]
  case aux_sym_8560 =>
    exact ((aux_sym_2902.aux_sym_6279.aux_eq_lem_3846 B.aux_sym_10405 y.ch (aux_mem_lem_2124 h.1) (aux_mem_lem_2124 m.1) h.2 m.2).trans
      (congrArg (aux_sym_2902.aux_sym_6279.aux_sym_5035 B.e · _) (hΛ _ m.1.2 _ (aux_sym_2416 _ m.1).aux_lem_276))).symm
  case aux_sym_2047 =>
    obtain ⟨U, u1, aux_sym_8753, -⟩ := sub 𝔨 n
    rw [inf_eq_right.2 fun A u => (p A).2 (n.2.1 A u)] at u1
    exact ⟨U, u1, fun z m => (aux_sym_3055 _ m.1).2.subst (motive := fun T => T ∈ _ ↔ _) (aux_sym_8753 _ (aux_sym_3055 _ m.1).1)⟩

theorem aux_lem_3530 (a : AuxStruct182) (y : AuxStruct44) (d : auxDef_4049) (h : x ∈ B.X r) : ∃ (m : ℕ) (ch : B.P r → Fin m ⊕ Fin B.D.n → ℂ) (V₀ V φ : _)
    (Y : (Fin m → ℂ) →ₗ[ℂ] aux_sym_3628 (g + r)), AuxNs573 (B.X r) x aux_decl_368 ch V₀ V φ ∧
    (∀ z ∈ B.X r, ch z ∘ Sum.inr = B.D.co x.2 z.2 ∧ ∀ w, ch z ∘ Sum.inl = w ↔ AuxNs297 x.1 z.1 (Y w)) ∧
    ∀ l, aux_sym_5787 l x → ∃ W ≤ V, finrank ℂ W = aux_sym_5355 l x ∧ aux_sym_179 l x = {z ∈ B.X r | ch z ∈ W} := by
  obtain ⟨m, ch, V₀, V, φ, Y, L, t, v0, c, sub⟩ := aux_decl_61 a y h
  refine ⟨m, ch, V₀, V, φ, Y, t, fun z u => (c z u).2, fun l n => ?_⟩
  obtain ⟨U, -, u⟩ := sub _ n.1
  obtain ⟨n', e', -⟩ := (a.l.fld_256 g r _ _ n.1).2.2.2.1 _ (aux_lem_6245 a h.1)
  obtain ⟨U', r', u'⟩ := sub _ n'
  obtain ⟨f1, f2, aux_sym_2616⟩ := aux_eq_lem_16618 a d n
  have s := fun U n => (y.aux_sym_10256 B.E U (B.aux_decl_311 x) n).2.2.2.2.2
  let p := LinearMap.funLeft ℂ ℂ (Sum.inl : Fin m → Fin m ⊕ Fin B.D.n)
  let W := V ⊓ (U.comap p ⊓ (B.E.slice l.2 (B.aux_decl_311 x)).comap L)
  have e : ∀ z ∈ B.X r, ch z ∈ W ↔ z ∈ aux_sym_179 l x := fun z m => (and_iff_right (t.op z m).1).trans (and_congr (u z m).symm
    (((s _ n.2).1 _ (aux_lem_4089 m)).trans (by rw [← (c z m).1]; rfl)).symm)
  have X : ∀ z ∈ aux_sym_179 l x, z ∈ B.X r := fun z k => aux_mem_lem_1638 k.1.1 k.2.1
  refine ⟨W, inf_le_left, ?_, Set.ext fun z => ⟨fun k => ⟨X z k, (e z (X z k)).2 k⟩, fun k => (e z k.1).1 k.2⟩⟩
  have aux_sym_5336 : W ⊓ LinearMap.ker L = U'.comap p ⊓ LinearMap.ker (LinearMap.funLeft ℂ ℂ Sum.inr) := by
    refine le_antisymm (t.le (inf_le_left.trans inf_le_left) fun z m k => ?_) (t.le (fun v k => v0 v k.2) fun z m k => ?_)
    · obtain ⟨i, j⟩ := (aux_sym_2902.aux_sym_6279.aux_iff_lem_1301 _ _ _ _).1 (aux_lem_12599 y.ch y.aut (aux_lem_4089 h) (aux_lem_4089 m) (aux_lem_4089 h)
        (((c z m).1.symm.trans k.2).trans aux_eq_zero_lem_1764.symm))
      exact ⟨(u' z m).1 (e'.ge ⟨((e z m).1 k.1).1, aux_mem_lem_797 a h.1 m.1 (B.aux_sym_10830.2.2.2.2.1.injOn m.1.2 h.1.2 i)⟩),
        (c z m).2.1.trans (j ▸ aux_eq_zero_lem_1764)⟩
    · obtain ⟨i, i'⟩ := e'.le ((u' z m).2 k.1)
      have j := ((aux_eq_lem_559 (B := B) a d (aux_lem_6245 a h.1)).2.2 _ i').2
      rw [aux_decl_220, aux_eq_lem_6371, le_bot_iff.1 (aux_le_lem_7343 a), LieSubalgebra.bot_toSubmodule, Submodule.comap_bot, LinearMap.ker_eq_bot.2 B.aux_sym_10830.1, aux_lem_2528,
        Submodule.mem_bot, sub_eq_zero] at j
      have j' : B.aux_decl_311 z = B.aux_decl_311 x := congrArg₂ _ j (aux_lem_12599 y.ch y.aut h.2 m.2 h.2 (((c z m).2.1.symm.trans k.2).trans aux_eq_zero_lem_1764.symm))
      exact ⟨(e z m).2 ⟨i, aux_lem_4089 m, by rw [j', sub_self]; exact zero_mem _⟩, (c z m).1.trans (j' ▸ aux_eq_zero_lem_1764)⟩
  have aux_sym_5555 : W.map L = B.E.slice (aux_sym_4565 l) (B.aux_decl_311 x) := by
    refine le_antisymm (Submodule.map_le_iff_le_comap.2 (t.le inf_le_left fun z m k => ?_)) fun ζ k => ?_
    · exact (c z m).1.symm.subst (motive := (· ∈ _)) (((s _ f1).1 _ (aux_lem_4089 m)).1 (f2 z ((e z m).1 k)))
    · obtain ⟨q, i, j⟩ := ((((complex_tendsto_lem_2 _ ζ).eventually (eventually_nhds_eq_lem_11 y.ch f1.1 f1.1).2).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := {0}ᶜ))).exists
      obtain ⟨ξ, rfl⟩ := k.2
      rw [aux_eq_zero_lem_1764, zero_add, mulVec_smul, mulVecLin_apply, mulVec_mulVec, (aux_sym_6671.L.aux_eq_lem_16336 f1.1).1] at i
      obtain ⟨b, i, i'⟩ := i rfl
      obtain ⟨z, o, rfl⟩ := aux_sym_2616 b (((s _ f1).1 b i).2 (i' ▸ Submodule.smul_mem _ q k))
      exact (Submodule.smul_mem_iff _ j).1 ⟨_, (e z (X z o)).2 o, (c z (X z o)).1.trans i'⟩
  rw [aux_decl_128 L W, aux_eq_lem_13396 a n.1.2.1, ← r', ← (s _ f1).2.1, aux_sym_5336, aux_sym_5555, aux_decl_128 p, add_left_inj, ← zero_add (finrank ℂ U')]
  exact congrArg₂ _ (Submodule.finrank_eq_zero.2 (le_bot_iff.1 fun v k => funext (Sum.rec (congrFun k.2) (congrFun k.1.2))))
    (congrArg (fun U : Submodule ℂ (Fin m → ℂ) => finrank ℂ U)
      (le_antisymm (Submodule.map_le_iff_le_comap.2 inf_le_left) fun w k => ⟨Sum.elim w 0, ⟨k, rfl⟩, rfl⟩))

theorem aux_lem_26774 (a : AuxStruct182) (y : AuxStruct44) (d : auxDef_4049) : convexMvpolyDetDef := fun g r B l x n => by
  obtain ⟨m, ch, V₀, V, φ, Y, t, c, s⟩ := aux_lem_3530 a y d (aux_mem_lem_1638 n.1.1 n.2.1)
  obtain ⟨W, w, k, e⟩ := s l n
  have ta : ∀ W ≤ V, aux_decl_380 {z ∈ B.X r | ch z ∈ W} x = W.map (fderiv ℂ φ (ch x)).toLinearMap := fun W w => t.aux_decl_380 w
  refine ⟨?_, ?_, fun l' n' => ?_, {P | ∀ z ∈ aux_sym_179 l x, MvPolynomial.eval (aux_decl_368 z) P = 0}, fun _ => id, fun Δ u => ?_⟩
  · obtain ⟨Ω, Φ, aux_sym_9003, aux_sym_6212, aux_sym_2337, aux_sym_4882, aux_sym_2799, aux_sym_10425, aux_sym_6012, b, aux_sym_7354⟩ := t.aux_sym_7565 w k
    refine ⟨Ω, Φ, aux_sym_9003, aux_sym_6212, aux_sym_2337, aux_sym_4882, aux_sym_2799.trans e.symm, aux_sym_10425, aux_sym_6012, fun i => Y (b i ∘ Sum.inl), fun i => b i ∘ Sum.inr,
      fun u z m => (aux_sym_7354 u z m).trans ?_⟩
    simp only [← map_smul, ← map_sum]
    rw [← (c z m).1]
    exact .trans (by simp [funext_iff]) (and_congr_left' ((c z m).2 _))
  · rw [e, ta W w, ← k, aux_decl_128 (fderiv ℂ φ (ch x)).toLinearMap W, right_eq_add, Submodule.finrank_eq_zero]
    exact le_bot_iff.1 fun v i => t.eq_zero_of_complex_deriv_lem_21 t.mem (w i.1) i.2
  · obtain ⟨W', w', -, e'⟩ := s l' n'
    rw [(aux_sym_8084 a n n').2, e, e', ta W w, ta W' w', ← Set.sep_and]
    refine (ta (W ⊓ W') (inf_le_left.trans w)).trans (le_antisymm (Submodule.map_inf_le _) ?_)
    rintro _ ⟨⟨v, i, rfl⟩, v', i', j⟩
    obtain rfl := sub_eq_zero.1 (t.eq_zero_of_complex_deriv_lem_21 t.mem (sub_mem (w' i') (w i)) ((map_sub _ _ _).trans (sub_eq_zero.2 j)))
    exact ⟨_, ⟨i, i'⟩, rfl⟩
  · rw [e] at u ⊢
    exact (ta W w).ge (t.aux_sym_2835 fun P i => u P fun z m => i z m.1 m.2)

theorem aux_lem_30089 (a : AuxStruct182) (y : AuxStruct44) (d : auxDef_4049) : complexEventuallyNhdsDef_6 := fun g r B κ _ Ω β 𝒳 o k aux_sym_5420 s c h => aux_lem_32623 o k.2 c fun Z m => by
  obtain ⟨l, x, n, rfl⟩ := h Z m
  obtain ⟨m, ch, V₀, V, φ, Y, t, -, u⟩ := aux_lem_3530 a y d (aux_mem_lem_1638 n.1.1 n.2.1)
  obtain ⟨W, -, -, e⟩ := u l n
  exact e ▸ t.aux_sym_5811 aux_sym_5420 s
end AuxNs1671.aux_sym_1764
