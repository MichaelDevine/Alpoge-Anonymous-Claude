import Proofs.MvPolynomial.MvpolyPolyIdealEqZero6
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleIff8
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank2

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace AuxNs5875.aux_sym_8996
open Matrix Complex aux_sym_6671 AuxNs1671 Filter Topology AuxNs1671.AuxNs6218 AuxNs1671.L AuxNs1671.aux_sym_1764
open aux_sym_9078.F (aux_sym_4243)
open aux_sym_9078.aux_sym_5475 (AuxNs14)
open aux_sym_2832 (co aux_sym_9323)
open aux_sym_2832.aux_sym_5475 (complexFinsetProdDef_5 aux_sym_8103)
open MvPolynomial (eval aeval)
open aux_sym_3620 (AuxNs781)
theorem mvpoly_complex_ne_zero_lem_29 (he : ∀ R, ∃ h, aux_sym_4729.K.AuxNs3201.AuxNs106 ℂ R h) (fill : aux_sym_9078.mvpolyIdealComplexDef_48) {G : aux_sym_298.AuxStruct92} {m : Type} [Fintype m] (U : aux_sym_298.AuxNs2909 G m) {P} (zc : aux_sym_298.mvpolyIdealComplexDef_7 U P)
    (hc : IsPreconnected U.Ω) {v₀} (m₀ : v₀ ∈ U.Ω) {Ψ} (t : aux_sym_298.AuxNs5212 U Ψ) : ∃ c, ∀ φ, aux_sym_3254 U.Ω U.x Ψ φ → ∀ v ∈ U.Ω, φ v ≠ 0 →
      ∃ R : MvPolynomial m ℂ, R.totalDegree ≤ c ∧ eval (U.x v) R ≠ 0 ∧ ∀ v' ∈ U.Ω, φ v' = 0 → eval (U.x v') R = 0 := by
  have cl : ∀ φ, aux_sym_3254 U.Ω U.x Ψ φ → ∃ P' : Ideal (MvPolynomial (Option m) ℂ), P'.IsPrime ∧
      MvPolynomial.zeroLocus ℂ P' = Set.range (aux_decl_598 (U.Ω.domRestrict U.x) (U.Ω.domRestrict φ)) := fun φ ⟨p1, p2, C, aux_sym_838⟩ => by
    obtain ⟨U', -, u1, aux_sym_8753, P', u, aux_sym_10939⟩ := aux_sym_298.P.aux_sym_3407 fill G _ U P U.Γ φ zc hc le_rfl (by rw [Subgroup.subgroupOf_self]; infer_instance) p1
      (fun γ u v m => p2 v m _ (U.aux_sym_940 γ u v m).1 (U.aux_sym_940 γ u v m).2.symm) fun β xl => aux_iff_lem_1872.1 (aux_lem_7908
        ((ex aux_sym_212).smul_mem (aux_iff_lem_1872.2 (t β xl)) (C : ℂ)) fun u _ m => (aux_sym_838 _ (xl.2.1 m)).trans (by
          rw [Pi.smul_apply, norm_smul, norm_real]; gcongr; exact le_abs_self C))
    exact ⟨P', u, by rw [aux_sym_10939, u1, aux_sym_8753, Set.image_eq_range]; rfl⟩
  have off : ∀ φ, aux_sym_3254 U.Ω U.x Ψ φ → ∀ s (v : U.Ω), φ v ≠ s → aux_decl_598 (U.Ω.domRestrict U.x) (fun _ => s) v ∉
      Set.range (aux_decl_598 (U.Ω.domRestrict U.x) (U.Ω.domRestrict φ)) := fun φ p s v n ⟨v', e⟩ =>
    n ((p.2.1 _ v'.2 _ v.2 (funext fun j => congrFun e (some j))).trans (congrFun e none))
  obtain ⟨N, r⟩ := aux_sym_3790 U.isOpen (y := U.x) (Ψ := Ψ) fun φ p => by
    obtain ⟨P', -, e⟩ := cl φ p
    obtain ⟨R, i, n⟩ : ∃ R ∈ P', _ := by
      simpa only [← e, MvPolynomial.mem_zeroLocus_iff, not_forall, exists_prop] using off φ p (φ v₀ + 1) ⟨v₀, m₀⟩ (by simp)
    exact ⟨_, R, le_rfl, fun v => e.ge ⟨v, rfl⟩ R i, _, _, n⟩
  refine (aux_sym_23 (U.Ω.domRestrict U.x) he N).imp fun c h φ p v i n => by_contra fun u => ?_
  obtain ⟨P', q, e⟩ := cl φ p
  refine off φ p 0 ⟨v, i⟩ n (h _ P' q e (r φ p) _ fun R d z => by_contra fun w => ?_)
  have ev : ∀ x, eval x (aeval (fun o => Option.elim o 0 MvPolynomial.X) R) = eval (fun o => Option.elim o 0 x) R := fun x =>
    (aux_sym_2832.eval_eq_lem_132 _ _ _).trans (congrArg (eval · R) (funext (Option.rec (map_zero _) fun _ => MvPolynomial.eval_X _)))
  exact u ⟨_, (aux_sym_4729.K.AuxNs3201.mvpoly_aeval_le_lem_14 (Option.rec (by simp) fun _ => (MvPolynomial.totalDegree_X _).le) R).trans d, (ev _).trans_ne w,
    fun v' i' y => (ev _).trans (by have := z ⟨v', i'⟩; rw [← y] at this ⊢; exact this)⟩
variable {n g r M : ℕ} {B : AuxNs6218 g} {κ : Type} [Fintype κ] {θ : aux_sym_3583 B.D.n ℝ → κ → ℂ} {D : aux_sym_2482 n} {μ₀ : aux_sym_3583 n ℂ} {𝔲 : aux_sym_2832.Sub r}
  (aux_sym_1524 : auxDef_11238) (fx : auxDef_13417) (im : linearMapComplexNormDef) (h₀ : μ₀ ∈ aux_sym_8060 D) (e : AuxNs79 D μ₀ r B 𝔲) (a : AuxStruct182) (y : AuxStruct44) (aux_sym_9054 : auxDef_4243) {Γ : Subgroup (aux_sym_5527 n)}
  (gp : e.subgroupDef_3 M Γ) {c h_step_4764 h_step_6179} (aux_sym_1573 : aux_sym_2832.aux_sym_8606 g M c h_step_4764) (b : B.D.Base M θ h_step_6179) (k : ℕ) (s : Finset (aux_sym_3583 n ℚ)) {G : aux_sym_298.AuxStruct92} {Φ π}
  (h : aux_sym_1905 M (e.σ '' aux_sym_94 D μ₀) G Φ π)
include aux_sym_1524 fx im h₀ a y aux_sym_9054 gp aux_sym_1573 b h in
theorem complex_eventually_ne_zero_lem_4 (he : ∀ R, ∃ h, aux_sym_4729.K.AuxNs3201.AuxNs106 ℂ R h) (aux_sym_10669 : aux_sym_924) (M0 : 0 < M) {𝒯} (aux_sym_5355 : aux_sym_9078.F.AuxNs400 (B.X r) (aux_sym_2838 (co M) θ) 𝒯)
    (aux_sym_8367 : aux_sym_9078.F.auxDef_14139 (B.X r) (aux_sym_4243 (aux_sym_2838 (co M) θ)) (aux_sym_1032 M (e.σ '' aux_sym_94 D μ₀))) : ∀ᶠ d in atTop, ∀ f : aux_sym_3583 n ℚ → aux_sym_2504 D μ₀ → ℂ,
      (∀ χ ∈ s, AuxNs2025 D μ₀ Γ k χ (f χ)) → ∀ p F, AuxNs564 D μ₀ p F → ∑ χ ∈ s, f χ F ≠ 0 → ∃ P, AuxNs781 Set.univ d P ∧
        eval (aux_sym_2838 (co M) θ (e.σ p)) P ≠ 0 ∧ ∀ μ F, AuxNs564 D μ₀ μ F → ∑ χ ∈ s, f χ F = 0 → eval (aux_sym_2838 (co M) θ (e.σ μ)) P = 0 := by
  have X := fun μ m => h.im.2 ⟨μ, m, rfl⟩
  refine (eventually_all.2 fun c₀ => eventually_all.2 fun 𝒰 => eventually_imp_distrib_left.2 fun
    ⟨c0, U, o, p₀, m₀, h_step_41578⟩ => ?_).mono fun d (u : ∀ c₀ 𝒰, (c₀ ∈ 𝒰 ∧ ∃ U, Loc θ Φ c₀ 𝒰 U ∧ ∃ p ∈ aux_sym_94 D μ₀, e.σ p ∈ complexFinsetProdDef_5 (B.X r) (aux_sym_2838 (co M) θ) 𝒰) →
      ∀ f, _ → ∀ p F, _ → _ → e.σ p ∈ complexFinsetProdDef_5 (B.X r) (aux_sym_2838 (co M) θ) 𝒰 → _) f f1 p F m z =>
        let ⟨c₀, 𝒰, c0, aux_sym_6979, un⟩ := aux_sym_4795 a y aux_sym_10669 M0 aux_sym_1573 b aux_sym_5355 (X p m.1)
        u c₀ 𝒰 ⟨c0, (un _ G Φ π h aux_sym_8367).imp fun _ o => ⟨o, p, m.1, aux_sym_6979⟩⟩ f f1 p F m z aux_sym_6979
  have g1 : ∀ μ ∈ aux_sym_94 D μ₀, e.σ μ ∈ complexFinsetProdDef_5 (B.X r) (aux_sym_2838 (co M) θ) 𝒰 → ∃ v ∈ U.Ω, Φ v = e.σ μ ∧ U.x v = aux_sym_8103 (aux_sym_2838 (co M) θ) c₀ 𝒰 (e.σ μ) :=
    fun μ m i => let ⟨v, l, l'⟩ := h.im.1.ge ⟨μ, m, rfl⟩
      ⟨v, o.om.ge ⟨l, l'.symm.subst (motive := (· ∈ _)) i⟩, l', (congrFun o.x v).trans (congrArg _ l')⟩
  obtain ⟨v₀, n₀, -⟩ := g1 p₀ m₀ h_step_41578
  obtain ⟨P, zc⟩ := o.aux_sym_1794 ⟨v₀, n₀⟩
  obtain ⟨Ψ, t, q⟩ := complex_norm_iff_of_finset_lem aux_sym_1524 fx im h₀ e a y aux_sym_9054 gp aux_sym_1573 b k s h c0 o
  obtain ⟨N, w⟩ := mvpoly_complex_ne_zero_lem_29 he a.G.f.fld_1734 U zc o.conn n₀ t
  refine (eventually_ge_atTop ((1 + 𝒰.card) * (N + 1))).mono fun d l f f1 p F m z aux_sym_6979 => ?_
  obtain ⟨φ, aux_sym_1323, aux_sym_1492⟩ := q f f1
  obtain ⟨v, i, e1, e2⟩ := g1 p m.1 aux_sym_6979
  obtain ⟨R, r1, r2, aux_sym_1252⟩ := w φ aux_sym_1323 v i (mt (aux_sym_1492 v i p F m e1).1 z)
  obtain ⟨Q, aux_sym_7167, aux_sym_4350⟩ := mvpoly_complex_iff_of_finset_lem_3 (B.X r) (aux_sym_2838 (co M) θ) c0 r1
  refine ⟨Q, ⟨⟨_, l, aux_sym_7167⟩, fun _ => trivial⟩, (aux_sym_4350 _ aux_sym_6979.1).2 ⟨aux_sym_6979, e2 ▸ r2⟩, fun μ F m z => by_contra fun u => ?_⟩
  obtain ⟨u1, aux_sym_8753⟩ := (aux_sym_4350 _ (X μ m.1)).1 u
  obtain ⟨v, i, e1, e2⟩ := g1 μ m.1 u1
  exact aux_sym_8753 (e2 ▸ aux_sym_1252 v i ((aux_sym_1492 v i μ F m e1).2 z))
end AuxNs5875.aux_sym_8996
