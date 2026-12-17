import Proofs.MvPolynomial.MvpolyMatrixDetDefs13
import Proofs.MvPolynomial.MvpolyMatrixDetNeZero8
import Proofs.MvPolynomial.MvpolyPolyMatrixMem13

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.A
open Matrix Complex aux_sym_6671 Filter Topology Metric MvPolynomial AuxNs6218 Function
open aux_sym_9078.aux_sym_5475 (aux_sym_6959 sym aux_sym_1184 matrixDef_329 aux_sym_1133 AuxNs1017 aux_sym_7206)

theorem aux_sym_6061 (j : aux_sym_10635) {G : ℕ} {m : Type} [Fintype m] {U : aux_sym_9078.aux_sym_5475.AuxNs2909 G m} {v1} {C : aux_sym_9078.aux_sym_5475.AuxNs4271 U v1} (h : aux_sym_2832.aux_sym_5475.aux_sym_142 U C) {Γ}
    (e : U.Γ = Γ) : ∃ ε : Γ →* ℤˣ, ∀ γ : Γ, ∀ v ∈ U.Ω, C.aux_sym_5986 (aux_sym_9078.aux_sym_5475.auxDef_2809 γ.1 v) = ((ε γ : ℤ) : ℂ) • (aux_sym_9078.aux_sym_5475.aux_sym_2041 ℂ γ.1 * C.aux_sym_5986 v) := by
  subst e
  by_cases z : ∀ v ∈ U.Ω, C.aux_sym_5986 v = 0
  · exact ⟨1, fun γ v aux_sym_6589 => by rw [z _ (U.aux_sym_940 γ γ.2 v aux_sym_6589).1, z v aux_sym_6589, mul_zero, smul_zero]⟩
  simp only [not_forall] at z
  obtain ⟨v, aux_sym_6589, n⟩ := z
  have : ∀ γ : U.Γ, ∃ ε : ℤˣ, ∀ v ∈ U.Ω, C.aux_sym_5986 (aux_sym_9078.aux_sym_5475.auxDef_2809 γ.1 v) = ((ε : ℤ) : ℂ) • (aux_sym_9078.aux_sym_5475.aux_sym_2041 ℂ γ.1 * C.aux_sym_5986 v) := fun γ => by
    obtain ⟨s, s1, s2⟩ := h.sign γ γ.2
    rcases mul_self_eq_one_iff.1 ((sq s).symm.trans s1) with rfl | rfl
    exacts [⟨1, by simpa using s2⟩, ⟨-1, by simpa using s2⟩]
  choose ε e using this
  have mu : ∀ γ δ : aux_sym_9078.aux_sym_5458 G, aux_sym_9078.aux_sym_5475.aux_sym_2041 ℂ (γ * δ) = aux_sym_9078.aux_sym_5475.aux_sym_2041 ℂ γ * aux_sym_9078.aux_sym_5475.aux_sym_2041 ℂ δ := fun _ _ =>
    Matrix.map_mul (f := Int.castRingHom ℂ)
  refine ⟨MonoidHom.mk' ε fun γ δ => ?_, e⟩
  have := e (γ * δ) v aux_sym_6589
  rw [Subgroup.coe_mul, (((j.aux_sym_4079 _ _).2 _ (U.aux_sym_8917 δ δ.2 v aux_sym_6589)).2.2.2 _).2, e γ _ (U.aux_sym_940 δ δ.2 v aux_sym_6589).1, e δ v aux_sym_6589, mul_smul_comm,
    smul_smul, ← mul_assoc, ← mu] at this
  refine Units.ext (Int.cast_injective (α := ℂ) ((smul_left_injective ℂ (fun z => n ?_) this).symm.trans (Int.cast_mul _ _).symm))
  rw [← one_mul (C.aux_sym_5986 v), ← Matrix.map_one _ Int.cast_zero Int.cast_one, ← mul_zero (aux_sym_9078.aux_sym_5475.aux_sym_2041 ℂ (γ.1 * δ.1)⁻¹), ← z, ← mul_assoc, ← mu,
    inv_mul_cancel]
  rfl

section
variable {a b m m' : Type} [Fintype a] [Fintype b] [Fintype m] [Fintype m']
theorem complex_deriv_injective_of_analytic_lem {x : (a → ℂ) → m → ℂ} {x' : (b → ℂ) → m' → ℂ} {f : a → m} {f' : b → m'} {v : a ⊕ b → ℂ}
    (h : AnalyticAt ℂ x (v ∘ .inl)) (h' : AnalyticAt ℂ x' (v ∘ .inr)) (i : Injective (fderiv ℂ (fun y p => x y (f p)) (v ∘ .inl)))
    (i' : Injective (fderiv ℂ (fun y p => x' y (f' p)) (v ∘ .inr))) :
    Injective (fderiv ℂ (fun (y : a ⊕ b → ℂ) p => Sum.elim (x (y ∘ .inl)) (x' (y ∘ .inr)) (Sum.map f f' p)) v) := fun w w' e => by
  rw [fderiv_pi fun p => (analyticAt_pi_iff.1 (complex_analytic_of_norm_lem_2 (of_complex_lem_155 _ h) (of_complex_lem_155 _ h')) _).differentiableAt] at e
  replace h := analyticAt_pi_iff.1 h
  replace h' := analyticAt_pi_iff.1 h'
  rw [fderiv_pi fun p => (h _).differentiableAt] at i
  rw [fderiv_pi fun p => (h' _).differentiableAt] at i'
  rw [← Sum.elim_comp_inl_inr w, ← Sum.elim_comp_inl_inr w', i (_root_.funext fun p => (complex_deriv_eq_of_analytic_lem_3 _ (h _) w).symm.trans
    ((congrFun e (.inl p)).trans (complex_deriv_eq_of_analytic_lem_3 _ (h _) w'))), i' (_root_.funext fun p => (complex_deriv_eq_of_analytic_lem_3 _ (h' _) w).symm.trans
    ((congrFun e (.inr p)).trans (complex_deriv_eq_of_analytic_lem_3 _ (h' _) w')))]
end
theorem of_complex_lem_65 {d d' : Type} {W W'} {ξ : (d → ℂ) → d → ℂ} {aux_sym_444 : (d' → ℂ) → d' → ℂ} {φ : (d → ℂ) → ℂ} {ι : d → d'}
    (i : Injective ι) (h : AuxNs1017 W ξ φ) (e : ∀ v ∈ W', v ∘ ι ∈ W ∧ aux_sym_444 v ∘ ι = ξ (v ∘ ι)) : AuxNs1017 W' aux_sym_444 fun v => φ (v ∘ ι) :=
  h.elim fun P p => ⟨P.map (rename ι).toRingHom, (Polynomial.map_ne_zero_iff (rename_injective ι i)).2 p.1, fun v aux_sym_6589 => by
    rw [← p.2 _ (e v aux_sym_6589).1, aux_sym_7206, aux_sym_7206, Polynomial.map_map, ← (e v aux_sym_6589).2]
    exact congrArg (fun f => (P.map f).eval _) (RingHom.ext fun _ => eval_rename _ _ _)⟩
theorem of_complex_lem_719 {E d : Type} {W : Set E} {ξ : E → d → ℂ} : AuxNs1017 W ξ fun _ => 0 :=
  ⟨Polynomial.X, Polynomial.X_ne_zero, fun _ _ => by simp [aux_sym_7206]⟩

section
variable {g r L M M' : ℕ} {B : AuxNs6218 g} {G : AuxNs4042 B r L M} {m₁ m : Type} [Fintype m₁] [Fintype m]
  {U₁ : aux_sym_9078.aux_sym_5475.AuxNs2909 (g + r) m₁} (mu : aux_sym_2832.aux_sym_5475.aux_sym_9311 U₁) (aux_sym_9676 : U₁.Γ = aux_sym_2832.aux_sym_5353 g r L)
  {a ρ aux_sym_4952 aux_sym_2464 h₁ h₂} (aux_sym_6690 : aux_sym_298.AuxNs2921 G.c M a ρ aux_sym_4952 aux_sym_2464) {U : aux_sym_298.AuxNs2909 ⟨Fin G.c.N, Fin B.D.n, B.D.aux_sym_5807 M, G.c.Ω, a, ρ, aux_sym_4952, aux_sym_2464, B.D.aux_sym_68 B.D.y₀, G.c.op.1, h₁, h₂⟩ m}
  (hΓ : U.Γ = ⊤)
theorem aux_sym_119 {a b : Type} : Continuous fun p : (a → ℂ) × (b → ℂ) => Sum.elim p.1 p.2 :=
  continuous_pi fun i => i.rec (fun i => (continuous_apply i).comp continuous_fst) fun i => (continuous_apply i).comp continuous_snd
theorem aux_decl_385 {a b : Type} [Fintype a] [Fintype b] {s t} (h : IsOpen s) (h' : IsOpen t) :
    IsOpen {v : a ⊕ b → ℂ | v ∘ .inl ∈ s ∧ v ∘ .inr ∈ t} := (h.preimage (aux_sym_3178 Sum.inl).continuous).inter (h'.preimage (aux_sym_3178 Sum.inr).continuous)
include mu aux_sym_6690 in
theorem ac (γ : aux_sym_298.aux_sym_5458 G.aux_sym_3431) {v : aux_sym_298.complexDef_360 G.aux_sym_3431} (h : v ∘ .inl ∈ U₁.Ω ∧ v ∘ .inr ∈ U.Ω) :
    aux_sym_298.auxDef_2809 γ v = Sum.elim (aux_sym_9078.aux_sym_5475.auxDef_2809 γ.1.1 (v ∘ .inl)) (aux_sym_298.auxDef_2809 (g := ⟨_, _, _, _, a, ρ, aux_sym_4952, aux_sym_2464, _, G.c.op.1, h₁, h₂⟩) γ.2 (v ∘ .inr)) :=
  have m := U.aux_sym_8917 1 (one_mem _) _ h.2
  (aux_sym_4863 G γ ⟨mu.mem _ h.1, m⟩).trans (congrArg (Sum.elim _) ((aux_sym_298.aux_eq_lem_5262 _ m).trans (aux_sym_6690.1 _ _).1).symm)
def aux_decl_220 : aux_sym_298.AuxNs2909 G.aux_sym_3431 (m₁ ⊕ m) where
  Γ := ⊤
  Ω := {v | v ∘ .inl ∈ U₁.Ω ∧ v ∘ .inr ∈ U.Ω}
  x v := Sum.elim (U₁.x (v ∘ .inl)) (U.x (v ∘ .inr))
  isOpen := aux_decl_385 U₁.isOpen U.isOpen
  aux_sym_8917 _ _ v h := ⟨mu.mem _ h.1, U.aux_sym_8917 1 (one_mem _) _ h.2⟩
  aux_sym_940 γ _ v h := by
    rw [ac mu aux_sym_6690 γ h]
    have aux_sym_8407 := U₁.aux_sym_940 _ (aux_sym_9676.ge γ.1.2) _ h.1
    have aux_sym_6691 := U.aux_sym_940 γ.2 (hΓ.ge trivial) _ h.2
    exact ⟨⟨aux_sym_8407.1, aux_sym_6691.1⟩, congrArg₂ Sum.elim aux_sym_8407.2 aux_sym_6691.2⟩
  aux_sym_5420 v h := complex_analytic_of_norm_lem_2 (of_complex_lem_155 _ (U₁.aux_sym_5420 _ h.1)) (of_complex_lem_155 _ (U.aux_sym_5420 _ h.2))
  aux_sym_8220 v h := (U₁.aux_sym_8220 _ h.1).elim fun _ i₁ => (U.aux_sym_8220 _ h.2).elim fun _ i₂ => ⟨_, complex_deriv_injective_of_analytic_lem (U₁.aux_sym_5420 _ h.1) (U.aux_sym_5420 _ h.2) i₁ i₂⟩
  proper K hK := by
    obtain ⟨K₁, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := U₁.proper _ (hK.image (aux_sym_3178 Sum.inl).continuous)
    obtain ⟨K₂, aux_sym_9087, aux_sym_7089, aux_sym_4226⟩ := U.proper _ (hK.image (aux_sym_3178 Sum.inr).continuous)
    refine ⟨_, ?_, (aux_sym_6691.prod aux_sym_7089).image aux_sym_119, fun v h k => ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨aux_sym_8407 hp.1, aux_sym_9087 hp.2⟩
    · obtain ⟨γ, c1, c2⟩ := aux_sym_5404 _ h.1 ⟨_, k, rfl⟩
      obtain ⟨δ, -, aux_sym_10146⟩ := aux_sym_4226 _ h.2 ⟨_, k, rfl⟩
      exact ⟨(⟨γ, aux_sym_9676.le c1⟩, δ), trivial, (_, _), ⟨c2, aux_sym_10146⟩, (ac mu aux_sym_6690 (⟨γ, aux_sym_9676.le c1⟩, δ) h).symm⟩
theorem aux_lem_28878 (sep : aux_sym_298.AuxNs163 U) : aux_sym_298.AuxNs163 (aux_decl_220 mu aux_sym_9676 aux_sym_6690 hΓ) := fun v h v' h' e => by
  obtain ⟨γ, c1, c2⟩ := mu.sep _ h.1 _ h'.1 (congrArg (· ∘ Sum.inl) e)
  obtain ⟨δ, -, aux_sym_10146⟩ := sep _ h.2 _ h'.2 (congrArg (· ∘ Sum.inr) e)
  exact ⟨(⟨γ, aux_sym_9676.le c1⟩, δ), trivial, (Sum.elim_comp_inl_inr v').symm.trans ((congrArg₂ Sum.elim c2 aux_sym_10146).trans
    (ac mu aux_sym_6690 (⟨γ, aux_sym_9676.le c1⟩, δ) h).symm)⟩
theorem aux_exists_lem_93 {P₁ P} (hP₁ : aux_sym_2832.aux_sym_5475.mvpolyIdealComplexDef_7 U₁ P₁) (hP : aux_sym_298.mvpolyIdealComplexDef_7 U P) (cn : IsPreconnected U.Ω) (ne : (aux_decl_220 mu aux_sym_9676 aux_sym_6690 hΓ).Ω.Nonempty) : ∃ P, aux_sym_298.mvpolyIdealComplexDef_7 (aux_decl_220 mu aux_sym_9676 aux_sym_6690 hΓ) P := by
  set V := aux_decl_220 mu aux_sym_9676 aux_sym_6690 hΓ
  refine ⟨vanishingIdeal ℂ (V.x '' V.Ω), ⟨(Ideal.ne_top_iff_one _).2 fun h => ne.elim fun v aux_sym_6589 =>
    one_ne_zero ((map_one _).symm.trans (h _ ⟨v, aux_sym_6589, rfl⟩)), fun {p q} h => or_iff_not_imp_left.2 fun n => ?_⟩,
    Set.ext fun y => ⟨fun h => ?_, fun h p hp => hp _ h⟩⟩
  · have pc : IsPreconnected V.Ω := by
      convert (mu.conn.prod cn).image _ aux_sym_119.continuousOn
      exact Set.ext fun v => ⟨fun h => ⟨(_, _), h, Sum.elim_comp_inl_inr v⟩, by rintro ⟨p, hp, rfl⟩; exact hp⟩
    have aux_sym_5420 : ∀ p : MvPolynomial _ ℂ, AnalyticOnNhd ℂ (fun v => aeval (V.x v) p) V.Ω := fun p v aux_sym_6589 =>
      AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.1 (V.aux_sym_5420 v aux_sym_6589)) p
    simp only [mem_vanishingIdeal_iff, Set.forall_mem_image, not_forall, map_mul] at n h ⊢
    obtain ⟨v, aux_sym_6589, n⟩ := n
    exact (aux_sym_5420 q).eqOn_zero_of_preconnected_of_eventuallyEq_zero pc aux_sym_6589 ((((aux_sym_5420 p v aux_sym_6589).continuousAt.eventually_ne n).and
      (V.isOpen.mem_nhds aux_sym_6589)).mono fun y hy => (mul_eq_zero.1 (h hy.2)).resolve_left hy.1)
  · obtain ⟨v₁, aux_sym_8407, aux_sym_6691⟩ := hP₁.2.le (show y ∘ .inl ∈ _ from fun p hp => (aeval_rename _ _ _).symm.trans (h _ (by
      rintro _ ⟨v, aux_sym_6589, rfl⟩
      exact (aeval_rename _ _ _).trans (hP₁.2.ge ⟨_, aux_sym_6589.1, rfl⟩ p hp))))
    obtain ⟨v₂, aux_sym_5404, aux_sym_9087⟩ := hP.2.le (show y ∘ .inr ∈ _ from fun p hp => (aeval_rename _ _ _).symm.trans (h _ (by
      rintro _ ⟨v, aux_sym_6589, rfl⟩
      exact (aeval_rename _ _ _).trans (hP.2.ge ⟨_, aux_sym_6589.2, rfl⟩ p hp))))
    exact ⟨Sum.elim v₁ v₂, ⟨aux_sym_8407, aux_sym_5404⟩, (congrArg₂ Sum.elim aux_sym_6691 aux_sym_9087).trans (Sum.elim_comp_inl_inr y)⟩
def aux_decl_444 {c₀} (X : aux_sym_2832.aux_sym_5475.AuxStruct68 g r M' L c₀) {v₁ v₂} (m1 : v₁ ∈ X.U.Ω) (C : aux_sym_298.AuxNs4271 U v₂) (h_step_20912 : C.μ = 1) (h_step_37178 : ∀ γ, ∀ v ∈ U.Ω, C.aux_sym_5986 (aux_sym_298.auxDef_2809 γ v) = aux_sym_298.aux_sym_2041 ℂ γ * C.aux_sym_5986 v)
    (hε : ∀ γ : aux_sym_2832.aux_sym_5353 g r L, ∀ v ∈ X.U.Ω, X.C.aux_sym_5986 (aux_sym_9078.aux_sym_5475.auxDef_2809 γ.1 v) = ((G.ε γ : ℤ) : ℂ) • (aux_sym_9078.aux_sym_5475.aux_sym_2041 ℂ γ.1 * X.C.aux_sym_5986 v)) :
    aux_sym_298.AuxNs4271 (aux_decl_220 X.mu X.aux_sym_9676 aux_sym_6690 hΓ) (Sum.elim v₁ v₂) where
  aux_sym_5986 v := fromBlocks (X.C.aux_sym_5986 (v ∘ .inl)) 0 0 (C.aux_sym_5986 (v ∘ .inr))
  μ := 1
  f := Sum.map X.C.f C.f
  W := {v | v ∘ .inl ∈ X.C.W ∧ v ∘ .inr ∈ C.W}
  B := Sum.elim (fun k v => fromBlocks (X.C.B k (v ∘ .inl)) 0 0 0) fun k v => fromBlocks 0 0 0 (C.B k (v ∘ .inr))
  complex_fld_14 := aux_lem_16150 (fun i k _ h => of_complex_lem_155 _ (X.C.complex_fld_14 i k _ h.1)) fun i k _ h => of_complex_lem_155 _ (C.complex_fld_14 i k _ h.2)
  aux_sym_2144 γ _ v h := ⟨1, one_ne_zero, by
    rw [one_smul, aux_eq_lem_12101, aux_sym_7797, ac X.mu aux_sym_6690 γ h, smul_mul_assoc, ← hε _ _ h.1, ← (aux_sym_6690.1 γ.2 0).2]
    exact congrArg _ (h_step_37178 _ _ h.2)⟩
  flag v h := by
    have aux_sym_8407 := X.C.flag _ h.1
    have aux_sym_6691 : _ * aux_sym_2464.map _ * _ * _ = _ := C.flag _ h.2
    rw [(aux_sym_6690.2 _).2] at aux_sym_6691
    change (1 - fromBlocks _ 0 0 _) * G.aux_sym_2464.map _ * _ * fromBlocks _ 0 0 _ = 0
    rw [(G.hT v).2, aux_lem_479, aux_lem_479, aux_sym_7797, aux_sym_7797, aux_sym_7797, aux_sym_6691, ← fromBlocks_toBlocks (X.C.aux_sym_5986 _), aux_sym_8407]
    simp [fromBlocks_multiply]
  isOpen := aux_decl_385 X.C.isOpen C.isOpen
  mem := ⟨X.full.all.1.ge m1, C.mem⟩
  sub _ h := ⟨X.C.sub h.1, C.sub h.2⟩
  aux_sym_7565 _ h := complex_deriv_injective_of_analytic_lem (X.U.aux_sym_5420 _ (X.C.sub h.1)) (U.aux_sym_5420 _ (C.sub h.2)) (X.C.aux_sym_7565 _ h.1) (C.aux_sym_7565 _ h.2)
  complex_fld_19 := analyticOnNhd_const
  ne _ h := ⟨one_ne_zero, (det_fromBlocks_zero₂₁ _ _ _).trans_ne (mul_ne_zero (X.C.ne _ h.1).2 (C.ne _ h.2).2)⟩
  complex_fld_8 k := k.rec (fun k => aux_lem_16150 (fun i l _ h => of_complex_lem_155 _ (X.C.complex_fld_8 k i l _ h.1)) fun _ _ => analyticOnNhd_const)
    fun k => aux_lem_16150 (fun _ _ => analyticOnNhd_const) fun i l _ h => of_complex_lem_155 _ (C.complex_fld_8 k i l _ h.2)
  conn v h w := by
    have aux_sym_8407 := X.C.conn _ h.1 (w ∘ .inl)
    have aux_sym_6691 := C.conn _ h.2 (w ∘ .inr)
    simp only [h_step_20912, X.full.all.2, Pi.one_apply, _root_.inv_one, one_smul] at aux_sym_8407 aux_sym_6691 ⊢
    rw [aux_eq_lem_1236, show aux_sym_1133 ℂ (fun y => X.C.aux_sym_5986 (y ∘ .inl)) v w = _ from
      (Matrix.ext fun i k => complex_deriv_eq_of_analytic_lem_3 _ (X.C.complex_fld_14 i k _ (X.C.sub h.1)) w).trans aux_sym_8407, show aux_sym_1133 ℂ (fun y => C.aux_sym_5986 (y ∘ .inr)) v w = _ from
      (Matrix.ext fun i k => complex_deriv_eq_of_analytic_lem_3 _ (C.complex_fld_14 i k _ (C.sub h.2)) w).trans aux_sym_6691, ← aux_sym_7797, Fintype.sum_sum_type]
    simp only [← complex_deriv_eq_of_analytic_lem_3 _ (analyticAt_pi_iff.1 (X.U.aux_sym_5420 _ (X.C.sub h.1)) _), ← complex_deriv_eq_of_analytic_lem_3 _ (analyticAt_pi_iff.1 (U.aux_sym_5420 _ (C.sub h.2)) _)]
    congr 1
    ext (i | i) (k | k) <;> simp [Matrix.sum_apply, aux_decl_220]
  aux_sym_9447 := by
    rintro (l | l)
    exacts [of_complex_lem_65 Sum.inl_injective (X.C.aux_sym_9447 l) fun _ h => ⟨h.1, rfl⟩, of_complex_lem_65 Sum.inr_injective (C.aux_sym_9447 l) fun _ h => ⟨h.2, rfl⟩]
  aux_sym_5550 := by
    rintro (k | k) (i | i) (l | l)
    exacts [of_complex_lem_65 Sum.inl_injective (X.C.aux_sym_5550 k i l) fun _ h => ⟨h.1, rfl⟩, of_complex_lem_719, of_complex_lem_719, of_complex_lem_719, of_complex_lem_719, of_complex_lem_719, of_complex_lem_719,
      of_complex_lem_65 Sum.inr_injective (C.aux_sym_5550 k i l) fun _ h => ⟨h.2, rfl⟩]
end

theorem aux_sym_2543 (a : AuxStruct182) (x : AuxStruct44) (j : aux_sym_10635) : complexOptionDef_7 := by
  intro g r L M M' B c₀ X κ _ θ 𝒯 k₀ hM h3 hB z hz m1 n0
  obtain ⟨ε, hε⟩ := aux_sym_6061 j X.full X.aux_sym_9676
  obtain ⟨G, rfl⟩ := aux_lem_4839 a x j g r L M B ε
  obtain ⟨a₂, ρ₂, aux_sym_4952, aux_sym_2464, aux_sym_6690, h₁, h₂⟩ := aux_sym_522 G.c M
  obtain ⟨T, hT, 𝒰, s1, s2, aux_sym_7098⟩ := aux_sym_298.aux_decl_429 hB.model hz.2 n0
  obtain ⟨U, hΓ, h_step_54887, hx, sep, cn, zc, im⟩ := x.ub B.D G.c M a₂ ρ₂ aux_sym_4952 aux_sym_2464 h₁ h₂ aux_sym_6690 κ θ 𝒯 hM hB T hT 𝒰 s1 k₀ s2
  have aux_sym_8152 := G.c.bij.2 _ hz.2
  have aux_sym_1112 : G.c.cd z.2 ∈ U.Ω := h_step_54887 ▸ ⟨aux_sym_8152.1, by rwa [Set.mem_preimage, aux_sym_8152.2.1]⟩
  obtain ⟨P, hP⟩ := zc ⟨_, aux_sym_1112⟩
  obtain ⟨f, hf⟩ := im _ aux_sym_1112
  have hU : ∀ v ∈ U.Ω, θ (G.c.pt v) k₀ ≠ 0 ∧ ∀ k, U.x v (some k) = aux_sym_9078.F.aux_sym_138 θ k₀ (G.c.pt v) k := fun v aux_sym_6589 =>
    ⟨Finset.prod_ne_zero_iff.1 (h_step_54887.subset aux_sym_6589).2.2 _ s2, fun k => by rw [hx]; rfl⟩
  obtain ⟨C, aux_sym_2158, h_step_20912, h_step_37178⟩ := complex_deriv_ne_zero_lem_12 x.ch x.aut j.aux_sym_1837 x.mod x.aux_sym_3870 B.D G.c M a₂ ρ₂ aux_sym_4952 aux_sym_2464 h₁ h₂ aux_sym_6690 κ θ 𝒯 U P k₀ f hM h3 hB hP hU _ aux_sym_1112 hf
  exact ⟨G, aux_decl_220 X.mu X.aux_sym_9676 aux_sym_6690 hΓ, _, aux_decl_444 aux_sym_6690 hΓ X m1 C h_step_20912 h_step_37178 hε, Prod.ext (aux_sym_9078.aux_sym_5475.aux_eq_lem_13595 hz.1.1) aux_sym_8152.2.1, rfl, aux_lem_28878 X.mu X.aux_sym_9676 aux_sym_6690 hΓ sep,
    aux_exists_lem_93 X.mu X.aux_sym_9676 aux_sym_6690 hΓ X.aux_sym_1794 hP cn ⟨Sum.elim (aux_sym_1184 z.1) (G.c.cd z.2), m1, aux_sym_1112⟩, fun v h => ⟨h.1, rfl, hU _ h.2⟩,
    fun p => ⟨f p, congrArg Sum.inr (congrFun aux_sym_2158 p)⟩, fun p => rfl, fun v h => ⟨_, show (1 : ℂ)⁻¹ • _ = _ by rw [_root_.inv_one, one_smul]; rfl⟩⟩
end AuxNs1671.A
