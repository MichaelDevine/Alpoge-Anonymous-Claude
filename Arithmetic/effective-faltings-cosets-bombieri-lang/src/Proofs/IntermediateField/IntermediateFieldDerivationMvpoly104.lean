module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace53
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationIff2
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq30
public import Proofs.MvPolynomial.MvpolyAlgHomSubalgebraEq
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly107
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq32

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs5236
open MvPolynomial aux_sym_5167.V.aux_sym_7037

namespace AuxNs123

variable (S : AuxNs1802)

def aux_sym_9076 (θ : S.k) (a : MvPolynomial (Option (Fin (S.r + 1))) ℤ) : MvPolynomial (Fin (S.r + 1)) S.E :=
  aeval (fun i : Option (Fin (S.r + 1)) => i.elim (C (algebraMap S.k S.E θ)) X) a

theorem aeval_of_mvpoly_lem_96 (θ : S.k) {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (z : Fin (S.r + 1) → L) (a : MvPolynomial (Option (Fin (S.r + 1))) ℤ) :
    aeval z (aux_sym_9076 S θ a) = aeval (fun i => i.elim (algebraMap S.k L θ) z) a := by
  rw [aux_sym_9076, ← AlgHom.restrictScalars_apply ℤ (aeval z), comp_aeval_apply]
  refine congrArg (fun w => aeval w a) (funext fun i => ?_)
  cases i with
  | none => simp [IsScalarTower.algebraMap_apply S.k S.E L]
  | some l => simp

theorem derivation_of_alg_hom_lem_2 {K₀ Ω : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (ι : K₀ →ₐ[S.E] Ω) (P₀ : S.G.AuxStruct13 K₀)
    {D : Derivation S.E K₀ K₀} (hD : AuxNs2099 (fun U : Derivation S.E K₀ K₀ => S.derivationDef_128 U P₀) D)
    {D' : Derivation S.E Ω Ω} (hD' : ∀ c, D' (ι c) = ι (D c)) :
    AuxNs2099 (fun V : Derivation S.E Ω Ω => S.derivationDef_128 V (S.G.map S.homogeneous (ι.restrictScalars S.k) P₀)) D' := by
  set W := Submodule.span Ω (Set.range fun (U : Derivation S.E K₀ K₀) (_ : Unit) a => ι (S.derivationDef_128 U P₀ a))
  have key : ∀ v ∈ W, (fun i a => D' (v i a)) ∈ W := by
    intro v aux_sym_6589
    induction aux_sym_6589 using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨U, rfl⟩ := hx
      obtain ⟨U', hU'⟩ := hD U
      refine Submodule.subset_span ⟨U', funext fun _ => funext fun a => ?_⟩
      rw [hD']
      exact congrArg ι (congrFun hU' a).symm
    | zero =>
      convert W.zero_mem using 1
      funext i a
      simp
    | add x y _ _ hx hy =>
      convert W.add_mem hx hy using 1
      funext i a
      simp
    | smul c x hxW hx =>
      convert W.add_mem (W.smul_mem c hx) (W.smul_mem (D' c) hxW) using 1
      funext i a
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Derivation.leibniz]
      ring
  intro V
  have hV : (fun _ : Unit => S.derivationDef_128 V (S.G.map S.homogeneous (ι.restrictScalars S.k) P₀)) ∈ W :=
    (S.derivation_submodule_iff_of_alg_hom_lem ι (fun _ : Unit => P₀) _).1 ⟨V, fun _ => rfl⟩
  obtain ⟨V', hV'⟩ := (S.derivation_submodule_iff_of_alg_hom_lem ι (fun _ : Unit => P₀) _).2 (key _ hV)
  exact ⟨V', funext fun a => (congrFun (hV' ()) a).symm⟩

end AuxNs123

theorem aux_lem_23496 (S : AuxNs1802) {g : ℕ} {θ : S.k} {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P : S.G.AuxStruct13 Ω} {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → Ω} (C : IntermediateField S.E Ω) (Γ : S.AuxNs5504 g θ P o ξ C)
    {H : AddSubgroup (S.G.AuxStruct13 S.E)} (hH : H ≤ S.aux_sym_9847 P) (aux_sym_2075 : AuxNs53 H)
    {a b : MvPolynomial (Option (Fin (S.r + 1))) ℤ} {f : Ω} (hf : f ∈ C)
    (hab : f * aeval (fun i => i.elim (algebraMap S.k Ω θ) ξ) b = aeval (fun i => i.elim (algebraMap S.k Ω θ) ξ) a)
    {p : S.G.AuxStruct13 S.E} {x y : Fin (S.r + 1) → S.E} (hp : p.AuxNs346 x) (hx : AuxNs2546 S.E ξ x)
    {s : S.G.AuxStruct13 S.E} (hs : s ∈ H) (hy : (p + s).AuxNs346 y) (hyo : y o = 1)
    (hbx : aeval (fun i => i.elim (algebraMap S.k S.E θ) x) b ≠ 0)
    (hby : aeval (fun i => i.elim (algebraMap S.k S.E θ) y) b ≠ 0) :
    aeval (fun i => i.elim (algebraMap S.k S.E θ) x) a / aeval (fun i => i.elim (algebraMap S.k S.E θ) x) b =
      aeval (fun i => i.elim (algebraMap S.k S.E θ) y) a / aeval (fun i => i.elim (algebraMap S.k S.E θ) y) b := by
  classical
  obtain ⟨K₀, P₀, hgen, hP₀⟩ := S.aux_lem_2460 P
  have h_step_41060 := hgen
  obtain ⟨o', aux_sym_444, h_step_21128, h_step_54391, -⟩ := h_step_41060
  have h_step_49514 : P.AuxNs346 fun l => K₀.val (aux_sym_444 l) := by
    rw [← hP₀]
    exact S.G.aux_lem_17408 S.homogeneous (K₀.val.restrictScalars S.k) h_step_54391
  obtain ⟨u, -, h_step_53878⟩ := h_step_49514.aux_lem_11091 Γ.aux_sym_10975
  have hu1 : 1 = u * K₀.val (aux_sym_444 o) := by
    have h := congrFun h_step_53878 o
    rwa [Γ.aux_sym_9201.2.1] at h
  have h_step_3832 : aux_sym_444 o ≠ 0 := fun h0 => by simp [h0] at hu1
  set h_step_30717 : Fin (S.r + 1) → K₀ := fun l => aux_sym_444 l / aux_sym_444 o with h_step_18930
  have h_step_17685 : (fun l => K₀.val (h_step_30717 l)) = ξ := by
    funext l
    have h1 : ξ l = u * K₀.val (aux_sym_444 l) := congrFun h_step_53878 l
    have aux_sym_8036 : K₀.val (aux_sym_444 o) ≠ 0 := (map_ne_zero _).2 h_step_3832
    rw [h_step_18930, map_div₀, div_eq_iff aux_sym_8036, h1]
    linear_combination K₀.val (aux_sym_444 l) * hu1
  have h_step_8995 : P₀.AuxNs346 h_step_30717 := by
    convert h_step_54391.smul (inv_ne_zero h_step_3832) using 1
    funext l
    simp [h_step_18930, div_eq_inv_mul]
  have h_step_42692 : h_step_30717 o = 1 := div_self h_step_3832
  have hcoe : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, K₀.val (aeval h_step_30717 q) = aeval ξ q := fun q => by
    rw [comp_aeval_apply, h_step_17685]
  set a' := AuxNs123.aux_sym_9076 S θ a
  set b' := AuxNs123.aux_sym_9076 S θ b
  have h_step_55713 : aeval ξ b' ≠ 0 := fun h => hbx (by rw [← AuxNs123.aeval_of_mvpoly_lem_96]; exact hx _ h)
  have hfab : f = aeval ξ a' / aeval ξ b' := by
    rw [eq_div_iff h_step_55713, AuxNs123.aeval_of_mvpoly_lem_96, AuxNs123.aeval_of_mvpoly_lem_96]
    exact hab
  set f₀ : K₀ := aeval h_step_30717 a' / aeval h_step_30717 b' with h_step_40736
  have hf₀ : K₀.val f₀ = f := by rw [h_step_40736, map_div₀, hcoe, hcoe, hfab]
  obtain ⟨CK, hN, hCK⟩ :=
    AuxNs1822.intermediate_field_lem_22 (k := S.k) (ω := S.ω) (E := S.E) (K := K₀) S.closed h_step_21128
  have h_step_48668 : ∀ U : Derivation S.E K₀ K₀, S.derivationDef_128 U P₀ = AuxNs1822.derivationLinearMapFinsetDef_2 (E := S.E) S.ω o' aux_sym_444 U :=
    fun U => funext fun a => S.G.aux_lem_11449 S.homogeneous a _ h_step_54391 h_step_21128
  have h_step_12634 : ∀ D : Derivation S.E K₀ K₀,
      AuxNs2099 (AuxNs1822.derivationLinearMapFinsetDef_2 (E := S.E) S.ω o' aux_sym_444) D → D f₀ = 0 := by
    intro D hD
    have h_step_38058 : AuxNs2099 (fun U : Derivation S.E K₀ K₀ => S.derivationDef_128 U P₀) D := by
      intro U
      obtain ⟨U', hU'⟩ := hD U
      exact ⟨U', by simpa only [h_step_48668] using hU'⟩
    obtain ⟨D', hD'⟩ := IntermediateFieldDerivationNs38.derivation_alg_hom_eq_lem_13 (E := S.E) (C := K₀) (K := Ω) D
    have hst := AuxNs123.derivation_of_alg_hom_lem_2 S K₀.val P₀ h_step_38058 (D' := D') fun c => hD' c
    rw [hP₀] at hst
    have hu : ∀ i, D' (algebraMap C Ω (Γ.u i)) = 0 := (Γ.stationary D').1 hst
    have aux_sym_9176 : D' f = 0 :=
      IntermediateFieldDerivationNs38.eq_zero_of_intermediate_field_derivation_lem_14 (D'.restrictScalars ℚ)
        (by rintro _ ⟨j, rfl⟩; exact hu j) ((Γ.closure f).1 ⟨⟨f, hf⟩, rfl⟩)
    have h1 := hD' f₀
    rw [show algebraMap K₀ Ω f₀ = K₀.val f₀ from rfl, hf₀, aux_sym_9176] at h1
    exact (algebraMap K₀ Ω).injective (h1.symm.trans (map_zero _).symm)
  have h_step_6168 : f₀ ∈ CK := hCK f₀ h_step_12634
  have hstab : S.aux_sym_9847 P = S.aux_sym_9847 P₀ := by
    rw [← hP₀, AuxNs1802.aux_sym_9847, AuxNs1802.aux_sym_9847, S.eq_of_alg_hom_lem_17]
  have hHs : H ≤ S.aux_sym_9847 P₀ := hstab ▸ hH
  obtain ⟨T, hT⟩ := AuxNs1802.AuxNs48.aux_lem_14754 S hgen
  set τ : K₀ →ₐ[S.E] K₀ := (T (.ofAdd ⟨s, hHs hs⟩) : K₀ →ₐ[S.E] K₀)
  have hτ : S.G.map S.homogeneous (τ.restrictScalars S.k) P₀ = P₀ + S.const K₀ s := hT ⟨s, hHs hs⟩
  have h_step_26793 : τ f₀ = f₀ :=
    AuxNs3120.eq_of_intermediate_field_derivation_lem_2 S hgen hHs aux_sym_2075 h_step_21128 h_step_54391 CK hN hs τ hτ f₀ h_step_6168
  have hrel : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval h_step_30717 q = 0 → eval x q = 0 := fun q hq => by
    rw [← aeval_eq_eval]
    exact hx q (by rw [← hcoe, hq, map_zero])
  have h_step_22186 : eval x b' ≠ 0 := by rwa [← aeval_eq_eval, AuxNs123.aeval_of_mvpoly_lem_96]
  have h_step_38545 : eval y b' ≠ 0 := by rwa [← aeval_eq_eval, AuxNs123.aeval_of_mvpoly_lem_96]
  have key := AuxNs3120.eval_eq_of_mvpoly_alg_hom_lem_2 S h_step_8995 h_step_42692 τ hτ h_step_26793 hp hrel hy hyo h_step_22186 h_step_38545
  simp only [← aeval_eq_eval, a', b', AuxNs123.aeval_of_mvpoly_lem_96] at key
  exact key

end AuxNs3019.AuxNs3294.AuxNs5236
