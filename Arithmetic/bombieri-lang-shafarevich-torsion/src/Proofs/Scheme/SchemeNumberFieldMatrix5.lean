import Proofs.NumberField.NumberFieldMatrixFinrank28
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix3
import Proofs.MvPolynomial.MvpolyMatrixRingHom9
import Proofs.Matrix.MatrixLinearMapRingHom13
import Proofs.Matrix.MatrixDetRingHomExists
import Proofs.Scheme.SchemeRingHomAlgHomLe2
set_option autoImplicit false

namespace aux_sym_3085.P.AuxNs6227
open AuxNs1944 aux_sym_2950.T AuxNs2092.K aux_sym_1701 aux_sym_9917 aux_sym_4240 aux_sym_4240.aux_sym_7528 Matrix CategoryTheory AlgebraicGeometry aux_sym_3085.P.AuxNs6341
variable {g h : ℕ}

theorem aux_sym_9845 {J : Type} [Fintype J] {Λ : AddSubgroup (Fin g → ℂ)} {X : (Fin g → ℂ) → J → ℂ} (aux_sym_4982 : aux_sym_5356 (RingHom.id ℂ) Λ X) : aux_sym_995 Λ X := by
  intro I _ β ⟨d, n0, aux_sym_9551⟩ p p0 p' h_step_50053 h
  obtain ⟨K, aux_sym_1123, hK⟩ := aux_sym_4982.aux_sym_1588
  have co : AuxStruct5 (ι := fun _ : Unit => J) Set.univ fun _ => X := by
    refine ⟨isOpen_univ, isPreconnected_univ, fun _ => aux_sym_5420 aux_sym_4982.diff, fun u _ _ => aux_sym_4982.ne u, ⟨K, aux_sym_1123, Set.subset_univ _, fun u _ => ?_⟩, fun u _ v r => ?_⟩
    · obtain ⟨w, m, l⟩ := hK u
      exact ⟨w, m, fun _ => (aux_sym_4982.inj _ _).2 l⟩
    · obtain ⟨c, r⟩ := r ()
      exact aux_sym_4982.aux_sym_8220 u v c r
  obtain ⟨S, hS⟩ := AuxStruct5.mvpoly_ring_hom_iff_of_compact_lem_2 (ι := fun _ : Bool => J ⊕ I) (f := fun b z => aux_sym_78 (X z) (β z) b) co (fun b => aux_sym_5420 (complex_deriv_lem_49 aux_sym_4982.diff d b))
    (fun u _ => aux_lem_6948 (aux_sym_4982.ne u) (n0 u)) ⟨K, aux_sym_1123, Set.subset_univ _, fun u _ => by
      obtain ⟨w, m, l⟩ := hK u
      have := aux_sym_9551 w _ l
      rw [add_sub_cancel] at this
      exact ⟨w, m, complex_iff_lem_68.2 ⟨(aux_sym_4982.inj _ _).2 l, this⟩, fun _ => (aux_sym_4982.inj _ _).2 l⟩⟩
  obtain ⟨z, -, hz⟩ := (hS (aux_sym_78 p p') (aux_lem_6948 p0 h_step_50053)).1 fun c m hm => by
    obtain ⟨m', a, a'⟩ := pull m c
    exact (a p p').symm.trans (h m' fun z s s' => (a' _ _ s s').trans
      ((hS (aux_sym_78 (X z) (β z)) (aux_lem_6948 (aux_sym_4982.ne z) (n0 z))).2 ⟨z, trivial, fun _ => ⟨1, (one_smul _ _).symm⟩⟩ (fun b => c b * cond b s s') m hm))
  exact ⟨z, complex_iff_lem_68.1 hz⟩

theorem ext {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ} (o : aux_sym_4990 Ω) (o' : aux_sym_4990 W) {f : aux_sym_9092 (Fin g) → aux_sym_9092 (Fin h)} (l : matrixComplexDef_58 Ω W f) :
    ∃ (L : V (Fin g) →ₗ[ℝ] V (Fin h)) (N : Matrix (Fin h) (Fin g) ℂ), (∀ a, L (aux_sym_152 a) = aux_sym_152 (f a)) ∧ ∀ b, aux_sym_5201 W (L b) = N *ᵥ aux_sym_5201 Ω b := by
  obtain ⟨N, hN⟩ := l
  obtain ⟨P, hP⟩ := AuxNs292.aux_sym_68 o
  obtain ⟨P', hP'⟩ := AuxNs292.aux_sym_68 o'
  have k : ∀ b, P' ((P'.symm.toLinearMap ∘ₗ N.mulVecLin.restrictScalars ℝ ∘ₗ P.toLinearMap) b) = N *ᵥ aux_sym_5201 Ω b := fun b =>
    (P'.apply_symm_apply _).trans (congrArg (N *ᵥ ·) (hP b).symm)
  exact ⟨_, N, fun a => P'.injective ((k _).trans ((hN a).symm.trans (hP' _))), fun b => (hP' _).trans (k b)⟩

theorem eq_of_ring_hom_complex_lem_65 {K : AuxStruct297} (A : AuxNs4256 K) {e : Q →+* ℂ} {σ : ℂ ≃+* ℂ} (k : ∀ z ∈ K, σ (e z) = e z) (γ : AuxNs181 K) (r : ∀ z, σ (e z) = e (γ.1 z)) (P : AuxNs372.AuxStruct92 A) :
    aux_sym_4629 A k (AuxNs372.aux_sym_3628.map A e rfl P) = AuxNs372.aux_sym_3628.map A e rfl (γ • P) := by
  refine AuxNs372.aux_sym_3628.ext ?_
  show Spec.map (CommRingCat.ofHom (σ : ℂ →+* ℂ)) ≫ Spec.map (CommRingCat.ofHom e) ≫ P.aux_decl_92 = Spec.map (CommRingCat.ofHom e) ≫ Spec.map (CommRingCat.ofHom (γ.1 : Q →+* Q)) ≫ P.aux_decl_92
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
    show (σ : ℂ →+* ℂ).comp e = e.comp (γ.1 : Q →+* Q) from RingHom.ext r]

theorem aux_sym_389 (aux_sym_1707 : complexDef_511) {K : aux_decl_563} [NumberField K] {A : aux_sym_5167.aux_sym_6953.AuxNs6036 K} {m : ℕ} (c : AuxNs43 A m) {e : Q →+* ℂ} {Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ}
    {j : V (Fin A.dim) →+ AuxStruct232 (aux_sym_7835 A) e} (t : aux_sym_1065 (aux_sym_7835 A) Ω j) : Function.Surjective j ∧ ∃ Θ : (Fin A.dim → ℂ) → Fin m → ℂ, Differentiable ℂ Θ ∧ (∀ z, Θ z ≠ 0) ∧
      (∀ a a', j a = j a' → ∃ κ : ℂ, Θ (aux_sym_5201 Ω a) = κ • Θ (aux_sym_5201 Ω a')) ∧ ∀ (σ : ℂ ≃+* ℂ) (k : ∀ z ∈ K, σ (e z) = e z) a a', aux_sym_2788 σ (Θ (aux_sym_5201 Ω a)) (Θ (aux_sym_5201 Ω a')) ↔ aux_sym_4629 (aux_sym_7835 A) k (j a) = j a' := by
  obtain ⟨U, t', u, N₀, x, d₀, hj⟩ := t.exp
  let mem : AuxStruct232 (aux_sym_7835 A) e → Fin m → Prop := fun P j => ⊤ ≤ P.aux_decl_92 ⁻¹ᵁ c.U j
  let val : AuxStruct232 (aux_sym_7835 A) e → Fin m → Fin m → ℂ := fun P j i => AuxNs372.ev P.aux_decl_92 (c.U j) (c.s j i)
  have h0 : ∀ P, ∃ j, mem P j := fun P => AuxNs1038.aux_sym_5928 P.aux_decl_92 c.U c.cover
  have h1 : ∀ P j, mem P j → val P j j = 1 := fun P j p => (congrArg (AuxNs372.ev P.aux_decl_92 (c.U j)) (c.self j)).trans (AuxNs1038.aux_sym_5830 P.aux_decl_92 _ p)
  have h2 : ∀ P j i, mem P j → val P j i ≠ 0 → mem P i := fun P j i p n => AuxNs1038.aux_sym_2598 P.aux_decl_92 p (c.s j i) n (c.inf i j)
  have h3 : ∀ P i j k, mem P i → mem P j → val P j k = val P j i * val P i k := fun P i j k p q =>
    c.mul ℂ (e.comp (algebraMap K Q)) P i j k p q
  have h4 : ∀ P P' j, mem P j → mem P' j → (∀ i, val P j i = val P' j i) → P = P' := fun P P' j p q h =>
    c.inj ℂ (e.comp (algebraMap K Q)) P P' j p q h
  obtain ⟨-, N, -, -, Λ, H, ϑ, -, dt, -, -, -, -, -, -, -, aux_sym_6746, -, t2, -, aux_sym_8421⟩ :=
    AuxNs1038.tor aux_sym_1707 u (AuxNs372.aux_lem_14224 K (aux_sym_7835 A) U t' _ u x) mem val h0 h1 h2 h3 h4 fun j i => x.aux_sym_5811 (c.U j) (c.s j i)
  have aux_sym_9739 : ∀ a i, mem (j a) i → ∃ κ : ℂ, κ ≠ 0 ∧ ϑ (N⁻¹ *ᵥ (N₀ *ᵥ aux_sym_5201 Ω a)) = κ • val (j a) i := fun a i => by
    have := aux_sym_8421 (N⁻¹ *ᵥ (N₀ *ᵥ aux_sym_5201 Ω a)) i
    rwa [mulVec_mulVec _ N, mul_nonsing_inv _ dt.isUnit, one_mulVec, ← hj] at this
  refine ⟨fun P => ?_, fun z => ϑ (N⁻¹ *ᵥ (N₀ *ᵥ z)), aux_sym_6746.diff.comp ((aux_lem_27881 _).comp (aux_lem_27881 _)), fun _ => t2 _,
    fun a a' o => (aux_sym_7086 (σ := .refl ℂ) h0 h1 h2 h4 aux_sym_9739 (S := id) (fun _ _ p => ⟨p, fun _ => rfl⟩) a a').2 o,
    fun σ k => aux_sym_7086 h0 h1 h2 h4 aux_sym_9739 (S := aux_sym_4629 (aux_sym_7835 A) k) fun P i p => (AuxNs1038.aux_sym_970 (aux_sym_7835 A) (σ : ℂ →+* ℂ) _ P (U := c.U i) p).imp_right fun q l => q (c.s i l)⟩
  obtain ⟨w, rfl⟩ := x.surj P
  obtain ⟨z, rfl⟩ := AuxNs1038.aux_sym_625 d₀ w
  obtain ⟨P, hP⟩ := AuxNs292.aux_sym_68 t.sg
  exact ⟨P.symm z, by rw [hj, hP, P.apply_symm_apply]⟩

end aux_sym_3085.P.AuxNs6227
