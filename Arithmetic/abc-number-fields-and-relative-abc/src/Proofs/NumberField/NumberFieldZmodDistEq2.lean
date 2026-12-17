import Proofs.NumberField.NumberFieldPlaceFinrank67
import Proofs.NumberField.NumberFieldNnrealDefs
import Proofs.Topology.ContinuousDistNnrealEq3
import Proofs.General.Nnreal27
import Proofs.General.AuxLemmas511
import Proofs.Measure.MeasureFinsetCardEq
import Proofs.Measure.MeasurableMeasureFinset2
import Proofs.Measure.MeasureFilterContinuousEq
import Proofs.Measure.MeasureInnerProdTendstoLe
import Proofs.Metric.DistFinset6
import Proofs.Metric.DistSqrtNnrealEq2

section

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

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 AuxNs355
open aux_sym_4249.aux_sym_1256 (aux_sym_352 AuxNs2429)

namespace AuxNs2321
variable {Γ : Type}
theorem aux_lem_5038 {E₁ E₂ E₃ E₄ : aux_sym_1797 → Γ} (h : Indep (aux_sym_352 E₄ E₃) (aux_sym_352 E₂ E₁))
    (h_step_9818 : Indep E₄ E₃) (h₂₁ : Indep E₂ E₁)
    (l : AuxNs2429 E₃ E₁) : AuxNs2429 (aux_sym_352 (aux_sym_352 E₄ E₃) (aux_sym_352 E₂ E₁))
        (aux_sym_352 (aux_sym_352 E₄ E₁) (aux_sym_352 E₂ E₃)) := by
  have all : ∀ a b c d : Γ, aux_sym_297 (fun ω => (E₄ ω = a ∧ E₃ ω = b) ∧ E₂ ω = c ∧ E₁ ω = d) =
      aux_sym_297 (fun ω => E₄ ω = a) * aux_sym_297 (fun ω => E₁ ω = b) *
               (aux_sym_297 (fun ω => E₂ ω = c) * aux_sym_297 fun ω => E₁ ω = d) := fun a b c d => by
    have e := h.2.2 (a, b) (c, d)
    simp only [Prod.mk.injEq] at e
    rw [e, h_step_9818.2.2, h₂₁.2.2, l b]
  rintro ⟨⟨a, b⟩, c, d⟩
  simp only [Prod.mk.injEq]
  refine (all a b c d).trans (Eq.trans ?_
      ((all a d c b).symm.trans (aux_sym_1256.aux_sym_1069.aux_eq_lem_4678 fun ω => by tauto)))
  ring

theorem aux_eq_lem_7773 (g : aux_sym_4202) (E : aux_sym_1797 → Γ) : aux_decl_574 g⁻¹ (aux_decl_574 g E) = E :=
  funext fun ω => congrArg E (g.1.symm_apply_apply ω)
end AuxNs2321
open AuxNs2321

theorem aux_lem_23855 : auxDef_1321 := by
  intro K _ W Γ E x δ loc fix aux_sym_10485
  have aux_sym_1626 : ∀ a b : aux_sym_4202, aux_decl_574 a E = aux_decl_574 b E → a • x = b • x := fun a b e => by
    have := fix (b⁻¹ * a) ((congrArg (aux_decl_574 b⁻¹) e).trans (aux_eq_lem_7773 b E))
    rwa [mul_smul, inv_smul_eq_iff] at this
  have aux_sym_6434 : ∀ a b : aux_sym_4202, Indep (aux_decl_574 a E) (aux_decl_574 b E) → dist (b • x) (a • x) ≤ δ := fun a b h => by
    have h' := h.aux_decl_574 b⁻¹
    rw [aux_eq_lem_7773] at h'
    have := aux_sym_10485 (b⁻¹ * a) h'
    rwa [← _root_.dist_smul b, mul_smul, smul_inv_smul] at this
  refine ⟨fun h => ?_, fun g g' h₂₁ h => ?_⟩
  · obtain ⟨I, hE, hh⟩ := aux_sym_1256.aux_sym_1069.finset_exists_lem_9 loc (loc.aux_decl_574 h)
    obtain ⟨g, I', aux_sym_9193, aux_sym_8974⟩ := aux_sym_1256.finset_exists_lem_3 I ∅
    rw [Finset.union_empty] at aux_sym_9193
    have hg := aux_sym_8974.finset_lem (Finset.disjoint_empty_left _) (Z := E) (by rwa [Finset.empty_union])
    rw [Finset.empty_union] at hg
    have d₁ := aux_sym_10485 g (aux_sym_1256.of_finset_lem_76 hg hE aux_sym_9193)
    have d₂ := aux_sym_6434 g h (aux_sym_1256.of_finset_lem_76 hg hh aux_sym_9193)
    linarith [dist_triangle_right x (h • x) (g • x)]
  · have h' : Indep (aux_sym_352 (aux_decl_574 (g' * g) E) (aux_decl_574 g' E)) (aux_sym_352 (aux_decl_574 g E) E) := h
    have h_step_1492 : dist x (g' • x) ≤ δ :=
      aux_sym_10485 g' (h'.mono (aux_sym_1256.aux_sym_1069.aux_sym_2975 _ _)
          (aux_sym_1256.aux_sym_1069.aux_sym_2975 _ _))
    have h_step_40609 : dist (g • x) ((g' * g) • x) ≤ δ :=
      aux_sym_6434 _ g (h'.mono (aux_sym_1256.aux_sym_1069.aux_sym_10186 _ _)
          (aux_sym_1256.aux_sym_1069.aux_sym_10186 _ _))
    obtain ⟨γ, hγ⟩ := aux_sym_1256.conj' (h'.1.aux_sym_352 h'.2.1)
        (((loc.aux_decl_574 (g' * g)).aux_sym_352 loc).aux_sym_352 ((loc.aux_decl_574 g).aux_sym_352 (loc.aux_decl_574 g')))
      (aux_lem_5038 h' (h₂₁.aux_decl_574 g') h₂₁ (aux_sym_1256.aux_sym_1069.aux_lem_28442 loc g'))
    have e₄ : γ • (g' * g) • x = (g' * g) • x :=
      (mul_smul γ _ x).symm.trans (aux_sym_1626 _ _ (funext fun ω => congrArg (·.1.1) (congrFun hγ ω)))
    have e₃ : γ • g' • x = x :=
      (mul_smul γ _ x).symm.trans (fix _ (funext fun ω => congrArg (·.1.2) (congrFun hγ ω)))
    have e₂ : γ • g • x = g • x := (mul_smul γ _ x).symm.trans
        (aux_sym_1626 _ _ (funext fun ω => congrArg (·.2.1) (congrFun hγ ω)))
    have e₁ : γ • x = g' • x := aux_sym_1626 _ _ (funext fun ω => congrArg (·.2.2) (congrFun hγ ω))
    have box : ∀ (a : aux_sym_4202) (y z : W.M.F), a • (y ⊞₂ z) = a • y ⊞₂ a • z := W.aux_eq_lem_10995
    have diag : dist (g' • x ⊞₂ g • x) (x ⊞₂ (g' * g) • x) =
        dist (x ⊞₂ g • x) (g' • x ⊞₂ (g' * g) • x) := by
      rw [← _root_.dist_smul γ (x ⊞₂ g • x), box, box, e₁, e₂, e₃, e₄]
    have left : ∀ z : W.M.F, dist (x ⊞₂ z) (g' • x ⊞₂ z) ≤ δ := fun z =>
      (dist_lem_19 _ _ _ _).trans (by rwa [dist_self, add_zero])
    have right : ∀ y : W.M.F, dist (y ⊞₂ g • x) (y ⊞₂ (g' * g) • x) ^ 2 ≤ δ ^ 2 := fun y =>
      pow_le_pow_left₀ dist_nonneg ((dist_lem_19 _ _ _ _).trans (by rwa [dist_self, zero_add])) 2
    have δ0 : 0 ≤ δ := dist_nonneg.trans h_step_1492
    have q := aux_sym_1413 (x ⊞₂ g • x) (g' • x ⊞₂ g • x) (x ⊞₂ (g' * g) • x) (g' • x ⊞₂ (g' * g) • x)
    have prod := mul_le_mul (left (g • x)) (left ((g' * g) • x)) dist_nonneg δ0
    rw [box, ← mul_smul]
    refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt zero_le_two]
    rw [diag] at q
    linarith [right x, right (g' • x)]

end aux_sym_5167.aux_sym_10058.AuxNs4887

end

end

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020

namespace AuxNs6151

theorem aux_lem_1427 {A : AuxStruct6} {n : ℕ} (S : AuxNs218 A n) {y : A.M.F} (hy : S.AuxNs1402 y) (g : aux_sym_4202) :
    S.AuxNs1402 (g • y) :=
  ⟨hy.1.aux_sym_192 g, AuxNs2793.aux_lem_1490 hy.2.1 g, (A.aux_eq_lem_5493 g hy.1).trans_le hy.2.2⟩

end AuxNs6151

open AuxNs6151 in
theorem aux_lem_18384 : auxDef_13580 := by
  classical
  intro hM hT h_step_49945 A n S I y δ e m h_step_16022 h_step_19722
  have hK := hM S
  have h_step_27897 : ∀ (P : A.aux_sym_7730) (k : aux_sym_4202), A.auxDef_6224 P (k • y) = k • A.auxDef_6224 P y := fun P k => A.aux_lem_31005 P k y
  refine ⟨?_, fun h_step_4520 h => ?_⟩
  · obtain ⟨aux_sym_10729, hB1, h1⟩ := h_step_19722
    obtain ⟨N₀, hN₀⟩ := aux_sym_5167.E.AuxNs96.aux_sym_8188.AuxNs284.AuxNs334 S.W (fun P J => P ∉ aux_sym_10729 →
        ∃ (Γ : Type) (V : aux_sym_1797 → Γ) (w : (A.aux_sym_81 P).M.F), DependsOn V (J : Set aux_sym_247) ∧
        Indep V (aux_sym_1256.aux_sym_9859 I) ∧
        (∀ h : aux_sym_4202, aux_decl_574 h V = V → h • w = w) ∧ (∀ g : aux_sym_4202, Indep (aux_decl_574 g V) V → dist w (g • w) ≤ δ) ∧
        dist (A.auxDef_6224 P y) w ≤ e)
      (fun P J J' aux_sym_5952 hq hP => by
        obtain ⟨Γ, V, w, hE, h_step_12352⟩ := hq hP
        exact ⟨Γ, V, w, aux_sym_5167.E.AuxNs96.aux_sym_8188.AuxNs284.of_finset_lem_222 hE aux_sym_5952, h_step_12352⟩)
      (fun P hP => by
        by_cases h_step_55255 : P ∈ aux_sym_10729
        · exact ⟨∅, fun h => absurd h_step_55255 h⟩
        · obtain ⟨Γ, V, w, h_step_23585, h_step_12352⟩ := h1 P hP h_step_55255
          obtain ⟨J, aux_sym_5952⟩ := h_step_23585.1
          exact ⟨J, fun _ => ⟨Γ, V, w, aux_sym_5952, h_step_23585, h_step_12352⟩⟩)
    obtain ⟨g, K', hK', h_step_9502⟩ := aux_sym_1256.finset_exists_lem_3 ((I ∪ N₀) \ I) (I ∪ (I ∪ N₀))
    have aux_sym_1538 : Disjoint I ((I ∪ N₀) \ I ∪ K') := Finset.disjoint_left.2 fun x hxI hx => by
      rcases Finset.mem_union.1 hx with h | h
      · exact (Finset.mem_sdiff.1 h).2 hxI
      · exact Finset.disjoint_left.1 hK' h (Finset.mem_union_right _ (Finset.mem_union_left _ hxI))
    have aux_sym_5488 : Disjoint K' ((I ∪ N₀) \ I) :=
      Finset.disjoint_left.2 fun x hx hx' =>
        Finset.disjoint_left.1 hK' hx (Finset.mem_union_left _ hx')
    have hsub : I ∪ N₀ ⊆ I ∪ ((I ∪ N₀) \ I) := fun x hx => by
      simp only [Finset.mem_union, Finset.mem_sdiff] at hx ⊢; tauto
    have aux_sym_5603 : aux_sym_5167.E.AuxNs96.auxDef_12172 I g := ⟨(I ∪ N₀) \ I ∪ K', aux_sym_1538, (aux_sym_1256.AuxNs4454.renaming h_step_9502).1⟩
    refine ⟨g, aux_sym_5603, ?_⟩
    obtain ⟨-, -, h_step_19766⟩ := hT S y (g • y) h_step_16022 (aux_lem_1427 S h_step_16022 g)
    have h_step_29999 : S.AuxNs6603 m fun P => ∃ (Γ : Type) (V : aux_sym_1797 → Γ) (w : (A.aux_sym_81 P).M.F),
        DependsOn V (N₀ : Set aux_sym_247) ∧ Indep V (aux_sym_1256.aux_sym_9859 I) ∧
        (∀ h : aux_sym_4202, aux_decl_574 h V = V → h • w = w) ∧
        (∀ g : aux_sym_4202, Indep (aux_decl_574 g V) V → dist w (g • w) ≤ δ) ∧ dist (A.auxDef_6224 P y) w ≤ e :=
      ⟨aux_sym_10729, hB1, fun P hP h_step_55255 => hN₀ P hP h_step_55255⟩
    refine hK.mono (hK.and h_step_29999 h_step_19766) le_rfl fun Q _ hQ => ?_
    obtain ⟨⟨Γ, V, w, h_step_29946, h_step_23585, hfix, aux_sym_4717, hdist⟩, -, h2b, -⟩ := hQ
    rw [h_step_27897 Q g] at h2b
    have h_step_55461 : DependsOn V ((I ∪ ((I ∪ N₀) \ I) : Finset aux_sym_247) : Set aux_sym_247) :=
      aux_sym_5167.E.AuxNs96.aux_sym_8188.AuxNs284.of_finset_lem_222 h_step_29946 (Finset.subset_union_right.trans hsub)
    have h_step_22154 := aux_sym_5167.E.AuxNs96.aux_sym_8188.Indep.aux_lem_18341 V I ((I ∪ N₀) \ I) K' g aux_sym_1538 aux_sym_5488 h_step_55461 h_step_9502 h_step_23585
    refine ⟨Γ × Γ, aux_sym_1256.aux_sym_352 (aux_decl_574 g V) V, w ⊞₂ g • w, h_step_22154.2, fun h hh => ?_,
      fun g' => (h_step_49945 (A.aux_sym_81 Q) V w δ h_step_23585.1 hfix aux_sym_4717).2 g g' h_step_22154.1, ?_⟩
    · have hA : aux_decl_574 h (aux_decl_574 g V) = aux_decl_574 g V := congrArg (fun F : aux_sym_1797 → Γ × Γ => fun ω => (F ω).1) hh
      have hB : aux_decl_574 h V = V := congrArg (fun F : aux_sym_1797 → Γ × Γ => fun ω => (F ω).2) hh
      have hw : h • w = w := hfix h hB
      have h_step_41195 : h • g • w = g • w := by
        have hc := hfix (g⁻¹ * h * g) (by
          change aux_decl_574 g⁻¹ (aux_decl_574 h (aux_decl_574 g V)) = V
          rw [hA]; exact funext fun ω => congrArg V (g.1.symm_apply_apply ω))
        rw [mul_smul, mul_smul, inv_smul_eq_iff] at hc
        exact hc
      calc h • (w ⊞₂ g • w) = h • w ⊞₂ h • (g • w) := AuxStruct53.aux_eq_lem_10995 (A.aux_sym_81 Q) h w (g • w)
        _ = w ⊞₂ g • w := by rw [hw, h_step_41195]
    · have aux_sym_903 := aux_sym_10020.dist_lem_19 (A.auxDef_6224 Q y) (g • A.auxDef_6224 Q y) w (g • w)
      have aux_sym_8407 := _root_.dist_smul g (A.auxDef_6224 Q y) w
      have aux_sym_9805 := dist_triangle (A.auxDef_6224 Q (y ⊞₂ g • y)) (A.auxDef_6224 Q y ⊞₂ g • A.auxDef_6224 Q y) (w ⊞₂ g • w)
      linarith
  ·
    obtain ⟨-, -, h_step_19766⟩ := hT S y (h • y) h_step_16022 (aux_lem_1427 S h_step_16022 h)
    obtain ⟨P, h_step_42658, ⟨Γ, V, x, h_step_23585, hfix, aux_sym_4717, hdist⟩, -, -, h_step_33282, -⟩ :=
      hK.aux_sym_7923 (hK.and h_step_19722 h_step_19766) h_step_4520
    rw [h_step_27897 P h] at h_step_33282
    have hx := (h_step_49945 (A.aux_sym_81 P) V x δ h_step_23585.1 hfix aux_sym_4717).1 h
    have a1 := dist_triangle4 (A.auxDef_6224 P y) x (h • x) (h • A.auxDef_6224 P y)
    have aux_sym_8407 := _root_.dist_smul h x (A.auxDef_6224 P y)
    have aux_sym_6691 := dist_comm x (A.auxDef_6224 P y)
    linarith

end aux_sym_5167.aux_sym_10058.AuxNs4887

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020

namespace AuxNs6281

private theorem aux_lem_4296 {L : Type*} [aux_sym_7861 L] (u v : aux_sym_6440 L) :
    u.aux_sym_2728 ⊞₂ v.aux_sym_2728 = (u ⊞₂ v).aux_sym_2728 := by
  rw [aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_eq_lem_14433, aux_sym_10020.aux_sym_7494, aux_sym_6440.aux_eq_lem_14433, aux_sym_10020.aux_sym_7494,
    aux_sym_6440.aux_eq_lem_752, aux_sym_6440.aux_eq_lem_2289, neg_add_rev]

private theorem aux_le_lem_943 {A : AuxStruct6} (g : aux_sym_4202) (y : A.M.F) :
    aux_sym_10020.aux_sym_2804 (y ⊞₂ g • y).aux_sym_2728 ≤ 2 * aux_sym_10020.aux_sym_2804 y.aux_sym_2728 := by
  have hg : dist (g • y).aux_sym_2728 0 = dist y.aux_sym_2728 0 := by
    change dist (A.toAuxStruct53.aux_sym_192 g y).aux_sym_2728 0 = _
    rw [aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_sym_2728, A.toAuxStruct53.aux_eq_lem_14757]
    change dist (A.toAuxStruct53.aux_sym_192 g (y.aux_sym_366 (-y.aux_sym_181))) 0 = _
    calc _ = dist (A.toAuxStruct53.aux_sym_192 g (y.aux_sym_366 (-y.aux_sym_181))) (A.toAuxStruct53.aux_sym_192 g 0) := by
          rw [A.toAuxStruct53.aux_sym_4690]
      _ = _ := (A.toAuxStruct53.aux_lem_11934 g).dist_eq _ _
  have hb := aux_sym_10020.dist_lem_19 y.aux_sym_2728 (g • y).aux_sym_2728 0 0
  rw [aux_sym_10020.aux_sym_4274] at hb
  unfold aux_sym_10020.aux_sym_2804
  rw [← aux_lem_4296]
  linarith

private theorem aux_eq_lem_15188 (δ : ℝ) (j : ℕ) :
    2 * (√2 * δ) / √2 ^ j = 2 * (2 * δ / √2 ^ (j + 1)) := by
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : √2 ≠ 0 := by positivity
  have hq : √2 ^ j ≠ 0 := by positivity
  have e : 2 * δ / (√2 ^ j * √2) = √2 * δ / √2 ^ j := by
    rw [div_eq_div_iff (by positivity) hq]
    linear_combination (-(δ * √2 ^ j)) * hs
  rw [pow_succ, e]
  ring

end AuxNs6281

open AuxNs6281 in
theorem aux_lem_22196 : auxDef_4121 := by
  intro hT h_step_49945 A n S I Φ j₀ h a₀ a₁ a' μ hΦ ha₀ ha₁ ha' hμ j
  have c0 : 0 ≤ S.c₀ := S.aux_sym_8186.nonneg
  have aux_sym_3325 : 0 ≤ S.aux_sym_9945 := by unfold AuxNs218.aux_sym_9945; positivity
  have aux_sym_1558 : 0 ≤ S.aux_sym_79 := Real.sqrt_nonneg _
  induction j with
  | zero =>
    intro y ρ D δ e m hy hρ hD hsym hδ he hm
    obtain ⟨aux_sym_10730, ly, aux_sym_2073⟩ := hy
    simp only [pow_zero, one_mul] at hρ hD
    push_cast at hm
    have low : S.AuxNs1402 y := ⟨aux_sym_10730, ly.mono hρ, by linarith⟩
    have aux_sym_4717 := (h_step_49945 S I y δ e m low hsym).2 (by linarith)
    have hε : 0 ≤ 2 * δ + 2 * e + S.aux_sym_79 := by linarith
    have hle := hΦ.le y _ low hε fun l => aux_sym_4717 (h l)
    have aux_sym_5336 : a₁ * (2 * δ + 2 * e + S.aux_sym_79) ≤ a₁ * (2 * δ + 2 * (e + S.aux_sym_79)) :=
      mul_le_mul_of_nonneg_left (by linarith) ha₁
    simp only [pow_zero, div_one, Nat.cast_zero, zero_mul, add_zero]
    linarith
  | succ j ih =>
    intro y ρ D δ e m hy hρ hD hsym hδ he hm
    obtain ⟨aux_sym_10730, ly, aux_sym_2073⟩ := hy
    have aux_sym_1531 : 0 ≤ A.D y := A.aux_sym_3481 aux_sym_10730
    have h_step_49983 : ρ ≤ S.aux_sym_4644 := le_trans (Nat.le_mul_of_pos_left ρ (by positivity)) hρ
    have h_step_18911 : 2 ^ j * (2 * ρ) ≤ S.aux_sym_4644 := by rw [← mul_assoc, ← pow_succ]; exact hρ
    have hpj : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have aux_sym_8433 : 2 ^ j * ((2 * D + S.aux_sym_9945) + S.aux_sym_9945) ≤ S.aux_sym_9049 := by
      have e2 : (2 : ℝ) ^ j * ((2 * D + S.aux_sym_9945) + S.aux_sym_9945) = 2 ^ (j + 1) * (D + S.aux_sym_9945) := by ring
      rw [e2]; exact hD
    have h_step_48837 : D + S.aux_sym_9945 ≤ S.aux_sym_9049 := by nlinarith
    have low : S.AuxNs1402 y := ⟨aux_sym_10730, ly.mono h_step_49983, by linarith⟩
    obtain ⟨⟨g, hoff, h_step_33385⟩, -⟩ := h_step_49945 S I y δ e m low hsym
    have fg : A.AuxNs1526 (g • y) := aux_sym_10730.aux_sym_192 g
    have aux_sym_6360 : aux_sym_10033.AuxNs2652 (g • y) ρ := AuxNs1028.AuxNs2793.aux_lem_1490 ly g
    have Dg : A.D (g • y) = A.D y := A.aux_eq_lem_5493 g aux_sym_10730
    have h_step_8496 : S.AuxNs1402 (g • y) := ⟨fg, aux_sym_6360.mono h_step_49983, by rw [Dg]; exact low.2.2⟩
    obtain ⟨hDz, -⟩ := hT S y (g • y) low h_step_8496
    have hb := hΦ.box y (g • y) low h_step_8496
    have hi := hΦ.inv g y hoff low
    have aux_sym_7392 : aux_sym_10033.AuxNs2652 (y ⊞₂ g • y) (2 * ρ) := by rw [two_mul]; exact ly.box aux_sym_6360
    have aux_sym_1382 : A.D (y ⊞₂ g • y) ≤ 2 * D + S.aux_sym_9945 := by linarith
    have aux_sym_7719 : 0 ≤ 2 * e + S.aux_sym_79 := by linarith
    have aux_sym_5513 : 0 ≤ √2 * δ := mul_nonneg (Real.sqrt_nonneg 2) hδ
    push_cast at hm ⊢
    have hm' : m + S.aux_sym_5341 + ((j : ℝ) + 1) * S.aux_sym_5341 < S.card := by linarith
    have IH := ih (y ⊞₂ g • y) (2 * ρ) (2 * D + S.aux_sym_9945) (√2 * δ) (2 * e + S.aux_sym_79) (m + S.aux_sym_5341)
      ⟨aux_sym_10730.box fg, aux_sym_7392, aux_sym_1382⟩ h_step_18911 aux_sym_8433 h_step_33385 aux_sym_5513 aux_sym_7719 hm'
    rw [aux_eq_lem_15188] at IH
    set q := 2 * δ / √2 ^ (j + 1)
    set Y := aux_sym_10020.aux_sym_2804 y.aux_sym_2728
    have hY : 0 ≤ Y := aux_sym_10020.aux_sym_6881 _
    have hc : 0 ≤ a₀ + j * a' := add_nonneg ha₀ (mul_nonneg (Nat.cast_nonneg j) ha')
    have aux_sym_5336 : (a₀ + j * a') * aux_sym_10020.aux_sym_2804 (y ⊞₂ g • y).aux_sym_2728 ≤ (a₀ + j * a') * (2 * Y) :=
      mul_le_mul_of_nonneg_left (aux_le_lem_943 g y) hc
    have aux_sym_5555 : 0 ≤ a' * Y := mul_nonneg ha' hY
    nlinarith

end aux_sym_5167.aux_sym_10058.AuxNs4887

end

end
