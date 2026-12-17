import Proofs.MvPolynomial.MvpolyMatrixLinearMap25
import Proofs.MvPolynomial.MvpolyMatrixDet248
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixEq21
import Proofs.MvPolynomial.MvpolyMatrixLinearMap24

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.aux_sym_1764
open Matrix Complex aux_sym_6671 Filter Topology AuxNs6218 AuxNs1671.L
open aux_sym_9078 (aux_sym_3628 aux_sym_5591)
open aux_sym_9078.aux_sym_5475 (sym aux_sym_1184 linearMapDef_78 aux_eq_lem_13595 aux_eq_lem_569)
variable {g r M : ℕ} {B : AuxNs6218 g} {x z : B.P r} {l : B.L r} {γ : aux_sym_9078.aux_sym_5458 (g + r)} {δ : aux_sym_5527 B.D.n}

structure aux_sym_924 : Prop where
  (aux_sym_4350 : aux_sym_9078.aux_sym_5475.complexAnalyticDef_5) (aux_sym_3657 : aux_sym_9078.aux_sym_5475.complexDerivNormDef_19) (h_step_30325 : aux_sym_2832.aux_sym_5475.complexNormDef_22) (aux_sym_2578 : aux_sym_2832.aux_sym_5475.complexDerivOptionDef) (aux_sym_9921 : aux_sym_2832.aux_sym_5475.auxDef_10099) (aux_sym_6905 : aux_sym_2832.aux_sym_5475.subalgebraComplexDerivDef_3)
variable (M) in
structure aux_sym_1905 (W : Set (B.P r)) (G : aux_sym_298.AuxStruct92) (Φ : aux_sym_298.complexDef_360 G → B.P r) (π : aux_sym_298.aux_sym_5458 G →* aux_sym_9078.aux_sym_5458 (g + r) × aux_sym_5527 B.D.n) : Prop where
  aux_sym_680 : Convex ℝ G.X
  im : Φ '' G.X = W ∧ W ⊆ B.X r
  aux_sym_4391 : ∀ h, h ∈ π.range ↔ (h.1 ∈ aux_sym_2832.aux_sym_5353 g r M ∧ h.2 ∈ B.D.aux_sym_5807 M) ∧ ∀ z ∈ B.X r, z ∈ W ↔ aux_sym_192 h.1 h.2 z ∈ W
  aux_sym_5420 : ∀ v ∈ G.X, AnalyticAt ℂ (fun v => aux_decl_368 (Φ v)) v ∧ Function.Injective (fderiv ℂ (fun v => aux_decl_368 (Φ v)) v) ∧
    ∀ h, Φ (aux_sym_298.auxDef_2809 h v) = aux_sym_192 (π h).1 (π h).2 (Φ v)
  aux_sym_8427 : ∀ K ⊆ B.X r, IsCompact K → ∃ K' ⊆ G.X ∩ Φ ⁻¹' aux_sym_1032 M K, IsCompact K' ∧ ∀ v ∈ G.X, ∀ γ ∈ aux_sym_2832.aux_sym_5353 g r M, ∀ δ ∈ B.D.aux_sym_5807 M,
    aux_sym_192 γ δ (Φ v) ∈ K → ∃ h, aux_sym_298.auxDef_2809 h v ∈ K'
theorem aux_mem_lem_1151 (h : z ∈ aux_sym_179 l x) : z ∈ B.X r := aux_mem_lem_1638 h.1.1 h.2.1
theorem continuous_lem_133 (y : AuxStruct44) : ContinuousOn aux_decl_368 (B.X r) := continuousOn_pi.2 (Sum.rec
  (fun i => (continuous_fst.matrix_elem i.1 i.2).continuousOn)
  fun i => continuousOn_pi.1 ((y.h_step_19599 B.D).1.comp continuousOn_snd fun _ m => m.2) i)
theorem split (c : aux_sym_298.AuxStruct68 B.D) : ∃ (L₁ : _ →L[ℂ] aux_sym_9078.aux_sym_5475.complexDef_360 (g + r)) (L₂ : _ →L[ℂ] Fin c.N → ℂ) (R : _ × _ →L[ℂ] _),
    ∀ z ∈ B.X r, L₁ (aux_decl_368 z) = aux_sym_1184 z.1 ∧ L₂ (aux_decl_368 z) = c.cd z.2 ∧ R (aux_sym_1184 z.1, c.cd z.2) = aux_decl_368 z := by
  obtain ⟨L, h⟩ := c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c.op.2.2.2.1)
  refine ⟨LinearMap.toContinuousLinearMap (LinearMap.funLeft ℂ ℂ fun p => Sum.inl p.1),
    LinearMap.toContinuousLinearMap (L ∘ₗ LinearMap.funLeft ℂ ℂ Sum.inr), LinearMap.toContinuousLinearMap (LinearMap.pi (Sum.elim
      (fun p : aux_sym_2832.AuxNs119 (g + r) => entryLinearMap ℂ ℂ p.1 p.2 ∘ₗ linearMapDef_78 ∘ₗ .fst ℂ _ _) fun i => .proj i ∘ₗ c.B.mulVecLin ∘ₗ .snd ℂ _ _)),
    fun z m => ⟨rfl, (congrArg L (c.bij.2 _ m.2).2.2).symm.trans (LinearMap.congr_fun h _), funext (Sum.rec
      (fun p => congrFun (congrFun (aux_eq_lem_13595 m.1.1) p.1) p.2) (congrFun (c.bij.2 _ m.2).2.2))⟩⟩
variable (a : AuxStruct182)
include a
theorem aux_sym_3930 (h : aux_sym_2832.AuxNs3229 γ) {T : aux_sym_3628 (g + r)} (m : T ∈ aux_sym_2832.aux_sym_10858 g r) : (aux_sym_9078.den γ.1 T).det ≠ 0 := by
  obtain ⟨-, γ₀, -, -, e, -⟩ := (a.l.fld_164 g r).2.2.1 γ h
  rw [(a.l.fld_558 g r).2.2.1 γ h, ← e]
  exact (((a.G.f.fld_1768 g).2.1 γ₀).2 _ m.2).1
variable (y : AuxStruct44)
include y
theorem aux_mem_lem_1095 (h : γ ∈ aux_sym_2832.aux_sym_5353 g r M) (h' : δ ∈ B.D.aux_sym_5807 M) (m : z ∈ B.X r) : aux_sym_192 γ δ z ∈ B.X r :=
  ⟨aux_sym_2832.aux_sym_9938 a.G a.l (aux_sym_2832.aux_sym_9218 a.l h) m.1, (((y.lv _ M).1 δ).1 h').1.2.le ⟨_, m.2, rfl⟩⟩
omit y in
theorem aux_iff_lem_1749 (h : γ ∈ aux_sym_2832.aux_sym_5353 g r M) (m : z ∈ B.X r) : z ∈ aux_sym_192 γ δ '' aux_sym_179 l x ↔ aux_sym_192 γ⁻¹ δ⁻¹ z ∈ aux_sym_179 l x :=
  ⟨fun ⟨_, u, e⟩ => by rwa [← e, aux_lem_25809 a (aux_sym_2832.aux_sym_9218 a.l h) _ (aux_mem_lem_1151 u)],
    fun u => ⟨_, u, by simpa only [inv_inv] using aux_lem_25809 a (aux_sym_2832.aux_sym_9218 a.l (inv_mem h)) δ⁻¹ m⟩⟩
theorem complex_analytic_eq_lem_18 (j : aux_sym_9078.aux_sym_5475.complexAnalyticDef_5) (h : γ ∈ aux_sym_2832.aux_sym_5353 g r M) (h' : δ ∈ B.D.aux_sym_5807 M) : ∃ ψ : _ → aux_sym_2832.AuxNs119 (g + r) ⊕ Fin B.D.n → ℂ,
    ∀ z ∈ B.X r, AnalyticAt ℂ ψ (aux_decl_368 z) ∧ ψ (aux_decl_368 z) = aux_decl_368 (aux_sym_192 γ δ z) := by
  obtain ⟨c, -⟩ := y.aux_sym_6753 B.D
  obtain ⟨L₁, L₂, R, s⟩ := split (r := r) c
  refine ⟨fun u => R (aux_sym_9078.aux_sym_5475.auxDef_2809 γ (L₁ u), c.cd (aux_sym_47 δ (c.pt (L₂ u)))), fun z m => ⟨(R.analyticAt _).comp (.prod
    (((j _ _).2 γ ((aux_eq_lem_13595 m.1.1).symm ▸ aux_sym_3930 a (aux_sym_2832.aux_sym_9218 a.l h) m.1)).1.comp_of_eq (L₁.analyticAt _) (s z m).1)
    ((c.aux_sym_5811 δ (((y.lv _ M).1 δ).1 h').1 _ (c.bij.2 _ m.2).1).comp_of_eq (L₂.analyticAt _) (s z m).2.1)), ?_⟩⟩
  simp only [(s z m).1, (s z m).2.1, (c.bij.2 _ m.2).2.1, aux_sym_9078.aux_sym_5475.auxDef_2809, aux_eq_lem_13595 m.1.1]
  exact (s _ (aux_mem_lem_1095 a y h h' m)).2.2
variable (M) in
def aux_sym_472 (W : Set (B.P r)) : Subgroup (aux_sym_9078.aux_sym_5458 (g + r) × aux_sym_5527 B.D.n) where
  carrier := {h | (h.1 ∈ aux_sym_2832.aux_sym_5353 g r M ∧ h.2 ∈ B.D.aux_sym_5807 M) ∧ ∀ z ∈ B.X r, z ∈ W ↔ aux_sym_192 h.1 h.2 z ∈ W}
  one_mem' := ⟨⟨one_mem _, one_mem _⟩, fun z _ => (aux_sym_1759 z).symm.subst (motive := fun u => z ∈ W ↔ u ∈ W) .rfl⟩
  mul_mem' := fun u v => ⟨⟨mul_mem u.1.1 v.1.1, mul_mem u.1.2 v.1.2⟩, fun z m => ((v.2 z m).trans (u.2 _ (aux_mem_lem_1095 a y v.1.1 v.1.2 m))).trans
    (by rw [← aux_lem_29333 a (aux_sym_2832.aux_sym_9218 a.l v.1.1) (aux_sym_2832.aux_sym_9218 a.l u.1.1) _ _ m]; rfl)⟩
  inv_mem' := fun u => ⟨⟨inv_mem u.1.1, inv_mem u.1.2⟩, fun z m => ((u.2 _ (aux_mem_lem_1095 a y (inv_mem u.1.1) (inv_mem u.1.2) m)).trans
    (by rw [← aux_lem_29333 a (aux_sym_2832.aux_sym_9218 a.l (inv_mem u.1.1)) (aux_sym_2832.aux_sym_9218 a.l u.1.1) _ _ m, mul_inv_cancel, mul_inv_cancel, aux_sym_1759])).symm⟩
theorem aux_sym_3431 (d : auxDef_4049) (t : auxDef_6380) (lc : compactDef_2) (j : aux_sym_9078.aux_sym_5475.complexAnalyticDef_5) (M0 : 0 < M) (aux_sym_7414 : 3 ∣ M) (n : aux_sym_5787 l x) :
    ∃ G Φ π, aux_sym_1905 M (aux_sym_179 l x) G Φ π := by
  obtain ⟨m, ch, V₀, V, φ, -, A, -, s⟩ := aux_lem_3530 a y d (aux_mem_lem_1638 n.1.1 n.2.1)
  obtain ⟨W, w, k, e⟩ := s l n
  obtain ⟨Ω, Φ, aux_sym_9003, aux_sym_6212, aux_sym_2337, aux_sym_4882, aux_sym_2799, aux_sym_10425, aux_sym_6012, b, aux_sym_7354⟩ := A.aux_sym_7565 w k
  rw [← e] at aux_sym_2799
  obtain ⟨ψ, p⟩ := A.aux_sym_18
  obtain ⟨L, hL⟩ := (Fintype.linearCombination ℂ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun u e => aux_sym_6012 0 aux_sym_2337
    (((aux_decl_49 (aux_sym_10425 0 aux_sym_2337) (aux_sym_215 0 u) (by simp)).unique ((hasDerivAt_const 0 (aux_decl_368 x)).congr_of_eventuallyEq (.of_forall fun q =>
      congrArg aux_decl_368 ((aux_sym_7354 _ x A.mem).2 (A.zero.trans (show Fintype.linearCombination ℂ b _ = 0 by simp [e]).symm)).2))).trans
        (map_zero _).symm))
  have aux_sym_7635 : ∀ v ∈ Ω, Φ v ∈ aux_sym_179 l x := fun v m => aux_sym_2799.le ⟨v, m, rfl⟩
  have aux_sym_4725 : ∀ v ∈ Ω, L (ψ (aux_decl_368 (Φ v))) = v := fun v m => by
    rw [(p _ (aux_mem_lem_1151 (aux_sym_7635 v m))).2, (aux_sym_7354 v _ (aux_mem_lem_1151 (aux_sym_7635 v m))).1 ⟨m, rfl⟩]; exact LinearMap.congr_fun hL v
  have aux_sym_5959 : ∀ z ∈ aux_sym_179 l x, L (ψ (aux_decl_368 z)) ∈ Ω ∧ Φ (L (ψ (aux_decl_368 z))) = z := fun z m => by
    obtain ⟨v, m', rfl⟩ := aux_sym_2799.ge m
    rw [aux_sym_4725 v m']; exact ⟨m', rfl⟩
  have aux_sym_6145 := fun (h : aux_sym_472 M a y (aux_sym_179 l x)) v m => aux_sym_5959 _ ((h.2.2 _ (aux_mem_lem_1151 (aux_sym_7635 v m))).1 (aux_sym_7635 v m))
  have aux_sym_5420 : ∀ γ ∈ aux_sym_2832.aux_sym_5353 g r M, ∀ δ ∈ B.D.aux_sym_5807 M, ∃ ρ : _ → Fin (aux_sym_5355 l x) → ℂ, ∀ z ∈ B.X r, AnalyticAt ℂ ρ (aux_decl_368 z) ∧
      ρ (aux_decl_368 z) = L (ψ (aux_decl_368 (aux_sym_192 γ δ z))) := fun γ u δ v =>
    let ⟨ρ, h⟩ := complex_analytic_eq_lem_18 a y j u v
    ⟨fun q => L (ψ (ρ q)), fun z m => ⟨((LinearMap.toContinuousLinearMap L).analyticAt _).comp
      ((p _ (aux_mem_lem_1095 a y u v m)).1.comp_of_eq (h z m).1 (h z m).2), congrArg (L ∘ ψ) (h z m).2⟩⟩
  let G : aux_sym_298.AuxStruct92 := ⟨_, Empty, aux_sym_472 M a y (aux_sym_179 l x), Ω, fun h v => L (ψ (aux_decl_368 (aux_sym_192 h.1.1 h.1.2 (Φ v)))), 1, 1, 1, 1, aux_sym_9003, fun v m =>
    ⟨(congrArg (L ∘ ψ ∘ aux_decl_368) (aux_sym_1759 _)).trans (aux_sym_4725 v m), fun h => ⟨(aux_sym_6145 h v m).1,
      let ⟨ρ, k⟩ := aux_sym_5420 _ h.2.1.1 _ h.2.1.2
      ((k _ (aux_mem_lem_1151 (aux_sym_7635 v m))).1.comp (f := fun v => aux_decl_368 (Φ v)) (aux_sym_10425 v m)).congr ((aux_sym_9003.eventually_mem m).mono fun v m =>
        (k _ (aux_mem_lem_1151 (aux_sym_7635 v m))).2), fun h' => by
      rw [(aux_sym_6145 h v m).2, ← aux_lem_29333 a (aux_sym_2832.aux_sym_9218 a.l h.2.1.1) (aux_sym_2832.aux_sym_9218 a.l h'.2.1.1) _ _ (aux_mem_lem_1151 (aux_sym_7635 v m))]; rfl⟩⟩,
    one_mul _, one_mul _⟩
  refine ⟨G, Φ, Subgroup.subtype _, aux_sym_6212, ⟨aux_sym_2799, fun _ => aux_mem_lem_1151⟩, Subgroup.ext_iff.1 (Subgroup.range_subtype _), fun v m => ⟨aux_sym_10425 v m, aux_sym_6012 v m, fun h =>
    (congrArg Φ (aux_sym_298.aux_eq_lem_5262 (g := G) h m)).trans (aux_sym_6145 h v m).2⟩, fun K s k => ?_⟩
  have f := (lc g r B M l x M0 n K s k).1
  choose! β u δ v e using fun Z (h : Z ∈ {Z | (∃ γ ∈ aux_sym_2832.aux_sym_5353 g r M, ∃ δ ∈ B.D.aux_sym_5807 M, Z = aux_sym_192 γ δ '' aux_sym_179 l x) ∧ (Z ∩ K).Nonempty}) => h.1
  have aux_sym_8537 := fun Z h z m => (Set.ext_iff.1 (e Z h) z).trans (aux_iff_lem_1749 a (u Z h) m)
  refine ⟨⋃ Z ∈ _, (fun z => L (ψ (aux_decl_368 (aux_sym_192 (β Z)⁻¹ (δ Z)⁻¹ z)))) '' (Z ∩ K), Set.iUnion₂_subset fun Z h => Set.image_subset_iff.2
    fun z m => ?_, f.isCompact_biUnion fun Z h => IsCompact.image_of_continuousOn ?_ ?_, fun w m γ' u' δ' v' q => ?_⟩
  · have := aux_sym_5959 _ ((aux_sym_8537 Z h z (s m.2)).1 m.1)
    exact ⟨this.1, _, inv_mem (u Z h), _, inv_mem (v Z h), z, m.2, this.2⟩
  · obtain ⟨η, -, -, -, t⟩ := (t g r B).1 _ (aux_sym_2832.aux_sym_9218 a.l (u Z h)) _ (aux_sym_10111 y.lv _ aux_sym_7414 (v Z h))
    obtain ⟨l', -, -, -, t⟩ := t l
    rw [e Z h, (t x n).2.2.1]
    exact k.of_isClosed_subset (lc g r B M l' _ M0 (t x n).1 K s k).2 Set.inter_subset_right
  · obtain ⟨ρ, k⟩ := aux_sym_5420 _ (inv_mem (u Z h)) _ (inv_mem (v Z h))
    exact ContinuousOn.congr (f := fun z => ρ (aux_decl_368 z)) (fun z m => (k z (s m.2)).1.continuousAt.comp_continuousWithinAt
      ((continuous_lem_133 y z (s m.2)).mono fun _ m => s m.2)) fun z m => (k z (s m.2)).2.symm
  · have h : aux_sym_192 γ' δ' '' aux_sym_179 l x ∈ {Z | (∃ γ ∈ aux_sym_2832.aux_sym_5353 g r M, ∃ δ ∈ B.D.aux_sym_5807 M, Z = aux_sym_192 γ δ '' aux_sym_179 l x) ∧ (Z ∩ K).Nonempty} :=
      ⟨⟨γ', u', δ', v', rfl⟩, _, ⟨_, aux_sym_7635 w m, rfl⟩, q⟩
    have mu := fun z m => aux_lem_29333 a (aux_sym_2832.aux_sym_9218 a.l u') (aux_sym_2832.aux_sym_9218 a.l (inv_mem (u _ h))) δ' (δ (aux_sym_192 γ' δ' '' aux_sym_179 l x))⁻¹ (x := z) m
    refine ⟨⟨(_, _), ⟨mul_mem (inv_mem (u _ h)) u', mul_mem (inv_mem (v _ h)) v'⟩, fun z m => ?_⟩,
      Set.mem_biUnion h ⟨_, ⟨⟨_, aux_sym_7635 w m, rfl⟩, q⟩, by rw [aux_sym_298.aux_eq_lem_5262 (g := G) _ m]; simp only [G, mu _ (aux_mem_lem_1151 (aux_sym_7635 w m))]⟩⟩
    rw [mu z m, ← aux_sym_8537 _ h _ (aux_mem_lem_1095 a y u' v' m), aux_iff_lem_1749 a u' (aux_mem_lem_1095 a y u' v' m), aux_lem_25809 a (aux_sym_2832.aux_sym_9218 a.l u') _ m]
end AuxNs1671.aux_sym_1764
