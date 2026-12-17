import Proofs.General.AuxLemmas118
import Proofs.General.CardLe7
import Proofs.Topology.ContinuousDistNnrealEq
import Proofs.ZMod.ZmodNnrealEq
import Proofs.General.AuxLemmas511

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349
open aux_sym_5167.E (auxDef_263 aux_sym_10349 auxDef_1178 zmodDef_125)
open aux_sym_5167.E.AuxStruct286 (aux_sym_387)

private theorem aux_eq_lem_4066 {K : Type} [Field K] (W : AuxStruct53 K) (g : aux_sym_4202) (z : W.M.F) :
    aux_sym_2804 (W.aux_sym_192 g z).aux_sym_2728 = aux_sym_2804 z.aux_sym_2728 := by
  have e : (W.aux_sym_192 g z).aux_sym_2728 = W.aux_sym_192 g z.aux_sym_2728 := by rw [aux_sym_6440.aux_sym_2728, W.aux_eq_lem_14757]; rfl
  rw [e, aux_sym_10020.aux_sym_2804, aux_sym_10020.aux_sym_2804, ← (W.aux_lem_11934 g).dist_eq z.aux_sym_2728 0, W.aux_sym_4690]

private theorem dist_le_lem_371 {K : Type} [Field K] (W : AuxStruct53 K) (g : aux_sym_4202) (z : W.M.F) :
    dist z (W.aux_sym_192 g z) ≤ 2 * aux_sym_2804 z.aux_sym_2728 := by
  have e : dist z (W.aux_sym_192 g z) = dist z.aux_sym_2728 (W.aux_sym_192 g z.aux_sym_2728) := by
    rw [← aux_sym_6440.dist_eq_lem_94 z (W.aux_sym_192 g z) (-z.aux_sym_181)]
    rfl
  have e0 : dist 0 (W.aux_sym_192 g z.aux_sym_2728) = aux_sym_2804 z.aux_sym_2728 := by
    rw [← W.aux_sym_4690 g, (W.aux_lem_11934 g).dist_eq, dist_comm]
    rfl
  rw [e]
  calc dist z.aux_sym_2728 (W.aux_sym_192 g z.aux_sym_2728) ≤ dist z.aux_sym_2728 0 + dist 0 (W.aux_sym_192 g z.aux_sym_2728) := dist_triangle _ _ _
    _ = 2 * aux_sym_2804 z.aux_sym_2728 := by rw [e0, two_mul]; rfl

private theorem aux_eq_lem_16067 {A : AuxStruct6} (P : A.aux_sym_7730) (y : A.M.F) :
    aux_sym_2804 (A.auxDef_6224 P y).aux_sym_2728 = aux_sym_2804 y.aux_sym_2728 := by
  change aux_sym_2804 ((A.auxDef_6224 P y).aux_sym_366 (-(A.auxDef_6224 P y).aux_sym_181)) = aux_sym_2804 (y.aux_sym_366 (-y.aux_sym_181))
  rw [AuxStruct6.aux_eq_lem_3563, ← AuxStruct6.aux_eq_lem_16622, AuxStruct6.aux_eq_lem_7953]

private def aux_sym_5004 {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (q : ℕ) (ψ : (𝒜 → ℤ) → 𝒜 → ℤ) :
    (𝒜 → ZMod q) →+ (𝒜 → ZMod q) where
  toFun u β := ∑ α, u α * (ψ (Pi.single α 1) β : ZMod q)
  map_zero' := by
    funext β
    simp
  map_add' u u' := by
    funext β
    simp [add_mul, Finset.sum_add_distrib]

private theorem zmod_eq_lem_150 {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (q : ℕ)
    {ψ : (𝒜 → ℤ) → 𝒜 → ℤ} (hψ : ∀ v v', ψ (v + v') = ψ v + ψ v') (v : 𝒜 → ℤ) :
    aux_sym_5004 q ψ (fun α => (v α : ZMod q)) = fun β => (ψ v β : ZMod q) := by
  let f : (𝒜 → ℤ) →+ (𝒜 → ℤ) := AddMonoidHom.mk' ψ hψ
  have aux_sym_6589 : ψ v = ∑ α, v α • ψ (Pi.single α 1) := by
    change f v = ∑ α, v α • f (Pi.single α 1)
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← map_zsmul]
    congr 1
    funext β
    by_cases hb : β = α <;> simp [hb]
  funext β
  rw [aux_sym_6589]
  simp [aux_sym_5004, Finset.sum_apply]

private theorem aux_sym_1472 {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (q : ℕ)
    {ψ : (𝒜 → ℤ) → 𝒜 → ℤ} (hψ : AuxNs3403 ψ) : Function.Surjective (aux_sym_5004 q ψ) := by
  intro u
  choose k hk using fun α => ZMod.intCast_surjective (n := q) (u α)
  obtain ⟨v, aux_sym_6589⟩ := hψ.2 k
  refine ⟨fun α => (v α : ZMod q), ?_⟩
  rw [zmod_eq_lem_150 q hψ.1, aux_sym_6589]
  exact funext hk

theorem aux_lem_3118 : auxDef_3949 := by
  intro hM hT h_step_26073 A n S 𝒜 _ _ F
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_step_19752, h_step_36607, h_step_3387, -⟩ :=
    aux_sym_5167.E.aux_lem_24737
  refine ⟨?rep, ?mono, ?box, ?comp, ?move, ?sym⟩
  case rep =>
    intro σ _ _ w a y e p m h
    obtain ⟨B, hB, hw⟩ := h
    refine ⟨B, hB, fun P hP h_step_55255 E hE => ?_⟩
    obtain ⟨hfr, hd⟩ := hw P hP h_step_55255
    exact ⟨S.aux_sym_283 w a P E, fun g hg => (h_step_26073 S P w E hP hfr hE.1).fix a g hg, hd E hE⟩
  case mono =>
    intro y e p m e' p' m' h he hp hm
    exact (hM S).mono h hm fun P _ hq E hE => by
      obtain ⟨x, hx, hd⟩ := hq E ⟨hE.1, hE.2.trans hp⟩
      exact ⟨x, hx, hd.trans he⟩
  case box =>
    intro y y' e e' p m m' h h' hy hy'
    obtain ⟨-, -, hC⟩ := hT S y y' hy hy'
    refine (hM S).mono ((hM S).and ((hM S).and h h') hC) le_rfl fun P _ hq E hE => ?_
    obtain ⟨⟨hq, hq'⟩, -, ht, -⟩ := hq
    obtain ⟨u, hu, d1⟩ := hq E hE
    obtain ⟨u', hu', d2⟩ := hq' E hE
    refine ⟨u ⊞₂ u', fun g hg => ?_, ?_⟩
    · change (A.aux_sym_81 P).aux_sym_192 g (u ⊞₂ u') = u ⊞₂ u'
      rw [AuxStruct53.aux_eq_lem_10995]
      exact congrArg₂ (· ⊞₂ ·) (hu g hg) (hu' g hg)
    · have aux_sym_3409 := aux_sym_10020.dist_lem_19 (A.auxDef_6224 P y) (A.auxDef_6224 P y') u u'
      have aux_sym_9805 := dist_triangle (A.auxDef_6224 P (y ⊞₂ y')) (A.auxDef_6224 P y ⊞₂ A.auxDef_6224 P y') (u ⊞₂ u')
      linarith
  case comp =>
    intro y e p m φ hφ hL h
    refine (hM S).mono h le_rfl fun P _ hq E hE => ?_
    obtain ⟨u, hu, d1⟩ := hq E hE
    refine ⟨aux_sym_6440.comp φ hφ u, fun g hg => ?_, ?_⟩
    · have e0 := aux_sym_5167.E.AuxNs96.aux_sym_8188.AuxNs3684.eq_of_continuous_lem_5
        (⟨((A.aux_sym_81 P).act.hom g).app Unit, OrderHomClass.mono _⟩ :
          (A.aux_sym_81 P).M.Sub Unit →o (A.aux_sym_81 P).M.Sub Unit) ((A.aux_sym_81 P).fld_1840 g Unit)
        (((A.aux_sym_81 P).act.hom g).app Unit).map_top' hφ hL.continuous u
      exact e0.trans (congrArg (aux_sym_6440.comp φ hφ) (hu g hg))
    · have e1 : A.auxDef_6224 P (aux_sym_6440.comp φ hφ y) = aux_sym_6440.comp φ hφ (A.auxDef_6224 P y) :=
        aux_sym_5167.E.AuxNs96.aux_sym_8188.AuxNs3684.eq_of_continuous_lem_5 (A.aux_sym_27 P) (A.aux_sym_9838 P) (A.aux_eq_lem_1295 P) hφ
          hL.continuous y
      rw [e1]
      refine ((aux_sym_6440.of_nnreal_lem_489 hφ hL).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul]
      exact d1
  case move =>
    intro φ ψ g y e p p' m hloc hoff hψ hψφ h
    refine (hM S).mono h le_rfl fun P _ hq E hE => ?_
    have h_step_5022 := h_step_19752 _ (auxDef_1178 g F) (aux_sym_387 φ F) _ p p' (h_step_36607 _ F E p hE hloc g) hoff
    have h_step_42058 := h_step_3387 _ (aux_sym_387 φ F) (fun α => aux_decl_574 g (E α)) (p + p') F (aux_sym_5004 _ ψ) h_step_5022
      (aux_sym_1472 _ hψ) fun ω => by
        rw [zmod_eq_lem_150 _ hψ.1]
        exact funext fun β => by
          rw [show (fun α => aux_sym_387 φ F α ω) = φ fun α => F α ω from rfl, hψφ]
    obtain ⟨x, hx, hd⟩ := hq _ h_step_42058
    refine ⟨g⁻¹ • x, fun h hh => ?_, ?_⟩
    · have hk : (g * h * g⁻¹) • x = x := by
        refine hx _ fun β => ?_
        funext ω
        change aux_sym_5004 _ ψ (fun α => aux_decl_574 g (E α) ((g * h * g⁻¹).1.symm ω)) β =
          aux_sym_5004 _ ψ (fun α => aux_decl_574 g (E α) ω) β
        refine congrArg (fun v => aux_sym_5004 _ ψ v β) (funext fun α => ?_)
        exact congrFun ((aux_sym_5167.E.AuxStruct286.aux_lem_20530 g h (E α)).trans (congrArg (aux_decl_574 g) (hh α))) ω
      rw [← mul_smul, show h * g⁻¹ = g⁻¹ * (g * h * g⁻¹) by group, mul_smul, hk]
    · rw [show A.auxDef_6224 P (g⁻¹ • y) = g⁻¹ • A.auxDef_6224 P y from AuxStruct6.aux_lem_31005 P g⁻¹ y, _root_.dist_smul]
      exact hd
  case sym =>
    intro I g y e p m m' h hf
    refine (hM S).mono ((hM S).and h hf) le_rfl fun P _ ⟨hq, E, hE, hI⟩ => ?_
    obtain ⟨u, hu, hd⟩ := hq E hE
    have hr : A.auxDef_6224 P (g • y) = g • A.auxDef_6224 P y := AuxStruct6.aux_lem_31005 P g y
    have hd' : dist (g • A.auxDef_6224 P y) (g • u) ≤ e := by rwa [_root_.dist_smul]
    refine ⟨_, fun ω α => aux_decl_574 g (E α) ω, g • u, hI, fun h hh => ?_, fun g' _ => ?_, hr ▸ hd'⟩
    · have hk : ∀ α, aux_decl_574 (g⁻¹ * h * g) (E α) = E α := fun α => by
        funext ω
        have e1 := congrFun (congrFun hh (g.1 ω)) α
        have hω : (g⁻¹ * h * g).1.symm ω = g.1.symm (h.1.symm (g.1 ω)) := by
          rw [Equiv.symm_apply_eq]
          simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
        change E α ((g⁻¹ * h * g).1.symm ω) = E α ω
        rw [hω]
        simpa [aux_decl_574] using e1
      rw [← mul_smul, show h * g = g * (g⁻¹ * h * g) by group, mul_smul, hu _ hk]
    · have hz := dist_le_lem_371 (A.aux_sym_81 P) g' (g • A.auxDef_6224 P y)
      rw [show (A.aux_sym_81 P).aux_sym_192 g' (g • A.auxDef_6224 P y) = g' • g • A.auxDef_6224 P y from rfl] at hz
      have hc : aux_sym_2804 (g • A.auxDef_6224 P y).aux_sym_2728 = aux_sym_2804 y.aux_sym_2728 :=
        (aux_eq_lem_4066 (A.aux_sym_81 P) g (A.auxDef_6224 P y)).trans (aux_eq_lem_16067 P y)
      have h1 := dist_triangle4 (g • u) (g • A.auxDef_6224 P y) (g' • g • A.auxDef_6224 P y) (g' • g • u)
      have h2 : dist (g' • g • A.auxDef_6224 P y) (g' • g • u) ≤ e := by rwa [_root_.dist_smul]
      rw [dist_comm] at hd'
      linarith

end aux_sym_5167.aux_sym_10058.AuxNs4887
