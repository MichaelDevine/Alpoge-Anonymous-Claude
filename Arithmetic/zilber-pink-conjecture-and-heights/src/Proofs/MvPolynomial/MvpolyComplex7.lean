import Proofs.MvPolynomial.MvpolyComplexFinset8
import Proofs.Matrix.MatrixSubmoduleLinearMap113

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.T
open aux_sym_6671 aux_sym_6671.aux_sym_2902 aux_sym_6671.aux_sym_2902.aux_sym_6279 AuxNs6218
open aux_sym_9078 (aux_sym_5591)
open aux_sym_9078.F (aux_sym_223 aux_sym_4243)
open aux_sym_2832 (aux_sym_2836 co aux_decl_215)

theorem of_complex_lem_892 {κ : Type} (v : κ → ℂ) : aux_sym_5591 v v := ⟨1, one_ne_zero, (one_smul _ _).symm⟩
theorem aux_sym_5657 (a : AuxStruct182) (x : AuxStruct44) {g r M : ℕ} {𝔲 : aux_sym_2832.Sub r} {B : AuxNs6218 g} {B₂ : AuxNs6218 (g + g)} {e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n}
    (aux_sym_9551 : auxDef_688 e) (aux_sym_9946 : 3 ∣ M) {𝒮 h_step_3401} (aux_sym_9404 : aux_sym_2832.DetComplexDerivStruct g r M 𝒮) (h_step_20042 : aux_sym_2832.DetComplexDerivStruct (g + g) (r + r) M h_step_3401) (𝒟 : aux_sym_2832.AuxNs462 g r M 𝔲)
    (h_step_169 : aux_sym_2832.AuxNs462 (g + g) (r + r) M (aux_sym_8753 𝔲)) {κ κ₂ : Type} [Fintype κ] [Fintype κ₂] {θ : aux_sym_3583 B.D.n ℝ → κ → ℂ} {Θ : aux_sym_3583 B₂.D.n ℝ → κ₂ → ℂ}
    {𝒯 h_step_6179} (b : B.D.Base M θ 𝒯) (b₂ : B₂.D.Base M Θ h_step_6179) (W) :
    aux_sym_223 (B.X r ×ˢ B.X r) (aux_sym_4243 fun p => aux_sym_5862 (AuxNs6218.aux_sym_2838 𝒟.θ θ p.1) (AuxNs6218.aux_sym_2838 𝒟.θ θ p.2)) W ↔
      aux_sym_223 (B.X r ×ˢ B.X r) (aux_sym_4243 fun p => AuxNs6218.aux_sym_2838 h_step_169.θ Θ (aux_sym_4775 e p.1 p.2)) W := by
  obtain ⟨π₁, π₂, hπ, aux_sym_6786⟩ := (a.b.hB1 g r).2 g r M
  have n0 : ∀ T ∈ aux_sym_2832.aux_sym_10858 g r, 𝒟.θ T ≠ 0 := 𝒟.model.ne
  have sp : ∀ T ∈ aux_sym_2832.aux_sym_10858 g r, ∀ Z ∈ aux_sym_2832.aux_sym_179 (aux_decl_215 g 𝔲) T, aux_sym_5591 (𝒟.θ T) (𝒟.θ Z) := fun T t Z u => (𝒟.sep T t Z u.1).2 (aux_sym_2832.aux_mem_lem_2483 _ u)
  have h_step_50367 : ∀ T ∈ aux_sym_2832.aux_sym_10858 _ _, ∀ Z ∈ aux_sym_2832.aux_sym_179 (aux_decl_215 (g + g) (aux_sym_8753 𝔲)) T, aux_sym_5591 (h_step_169.θ T) (h_step_169.θ Z) := fun T t Z u =>
    (h_step_169.sep T t Z u.1).2 (aux_sym_2832.aux_mem_lem_2483 _ u)
  have n1 := fun p (h : p ∈ B.X r ×ˢ B.X r) => aux_sym_2832.C.aux_lem_29386 aux_sym_9404 h.1.1
  have aux_sym_6544 := fun p (h : p ∈ B.X r ×ˢ B.X r) => aux_sym_2832.C.aux_lem_29386 aux_sym_9404 h.2.1
  have aux_sym_1186 := fun p (h : p ∈ B.X r ×ˢ B.X r) => aux_sym_591 (b.model.ne _ h.1.2) (b.model.ne _ h.2.2)
  have aux_sym_9735 := fun p (h : p ∈ B.X r ×ˢ B.X r) => (aux_lem_21984 aux_sym_9551).2 h
  have aux_sym_9071 : ∀ p ∈ B.X r ×ˢ B.X r, co M (aux_sym_2836 p.1.1 p.2.1) ≠ 0 := fun p h => aux_sym_2832.C.aux_lem_29386 (T := aux_sym_2836 p.1.1 p.2.1) h_step_20042 (aux_sym_9735 p h).1
  have aux_sym_9878 : ∀ p ∈ B.X r ×ˢ B.X r, Θ (aux_sym_5035 e p.1.2 p.2.2) ≠ 0 := fun p h => b₂.model.ne _ (aux_sym_9735 p h).2
  have aux_sym_5336 := fun p h => And.intro (n1 p h) (aux_sym_591 (n0 _ h.2.1) (aux_sym_1186 p h))
  have aux_sym_5555 := fun p h => And.intro (aux_sym_6544 p h) (aux_sym_591 (n1 p h) (aux_sym_1186 p h))
  have aux_sym_3657 := fun p (h : p ∈ B.X r ×ˢ B.X r) => And.intro h.1.2 (And.intro h.2.2 (aux_sym_591 (n1 p h) (aux_sym_6544 p h)))
  have aux_sym_9236 := fun p (h : p ∈ B.X r ×ˢ B.X r) => And.intro h.1.1 (aux_sym_591 (aux_sym_6544 p h) (aux_sym_1186 p h))
  have aux_sym_4183 := fun p (h : p ∈ B.X r ×ˢ B.X r) => And.intro h.2.1 (aux_sym_591 (n0 _ h.1.1) (aux_sym_1186 p h))
  refine ⟨fun c => ?_, fun c => ?_⟩
  · have c1 := aux_lem_29706 𝒟 (fun p : B.P r × B.P r => p.1.1)
      (ψ := fun p : B.P r × B.P r => aux_sym_5862 (𝒟.θ p.2.1) (aux_sym_5862 (θ p.1.2) (θ p.2.2))) aux_sym_5336
      (aux_sym_429 c (fun s => (s.1.1, s.2.1, s.1.2, s.2.2)) fun p i => by simp only [aux_sym_5862, AuxNs6218.aux_sym_2838]; ring)
    have c2 := aux_lem_29706 𝒟 (fun p : B.P r × B.P r => p.2.1)
      (ψ := fun p : B.P r × B.P r => aux_sym_5862 (co M p.1.1) (aux_sym_5862 (θ p.1.2) (θ p.2.2))) aux_sym_5555
      (aux_sym_429 c1 (fun s => (s.2.1, s.1, s.2.2)) fun p i => by simp only [aux_sym_5862]; ring)
    have aux_sym_10146 := of_complex_lem_152 x aux_sym_9551 aux_sym_9946 b b₂ (fun p : B.P r × B.P r => p.1.2) (fun p => p.2.2)
      (ψ := fun p : B.P r × B.P r => aux_sym_5862 (co M p.1.1) (co M p.2.1)) aux_sym_3657
      (aux_sym_429 c2 (fun s => (s.2.2, s.2.1, s.1)) fun p i => by simp only [aux_sym_5862]; ring)
    refine aux_decl_209 a.l a.b.hB1 h_step_169 (fun p : B.P r × B.P r => aux_sym_2836 p.1.1 p.2.1)
      (ψ := fun p : B.P r × B.P r => Θ (aux_sym_5035 e p.1.2 p.2.2)) (fun p h => ⟨(aux_sym_9735 p h).1, aux_sym_9878 p h⟩)
      (fun p h T t => ?_) (aux_sym_5283 (φ := fun p : B.P r × B.P r => aux_sym_5862 (co M p.1.1) (co M p.2.1))
        (aux_sym_429 aux_sym_10146 Prod.swap fun p i => mul_comm _ _)
        fun p h => ⟨aux_sym_9071 p h, aux_sym_9878 p h, ?_⟩)
    · have m := (aux_sym_9434.1 c).1 h
      obtain ⟨Z, u, Z', u', rfl⟩ := (aux_iff_lem_1302 a.l 𝒟.symm m.1.1 m.2.1).1 t
      have := of_complex_lem_365 (of_complex_lem_365 (sp _ m.1.1 _ u) (of_complex_lem_892 (θ p.1.2))) (of_complex_lem_365 (sp _ m.2.1 _ u') (of_complex_lem_892 (θ p.2.2)))
      exact ⟨((Z, p.1.2), (Z', p.2.2)), aux_mem_lem_1626 c h ⟨⟨u.1, m.1.2⟩, u'.1, m.2.2⟩ this, rfl, rfl⟩
    · obtain ⟨u, hu⟩ := (aux_sym_9404.off _ h.1.1).2 none
      obtain ⟨u', hu'⟩ := (aux_sym_9404.off _ h.2.1).2 none
      refine ⟨1 + 1, fun q => co M q.1.1 (none, u) * co M q.2.1 (none, u'), mul_ne_zero hu hu', fun k => ?_⟩
      obtain ⟨i, aux_sym_7635, aux_sym_4725⟩ := aux_sym_6786 k.1 (none, u') (.inr rfl)
      obtain ⟨j, aux_sym_7167, aux_sym_4350⟩ := aux_sym_6786 (none, u) k.2 (.inl rfl)
      exact ⟨MvPolynomial.X i * MvPolynomial.X j, (MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_X _ _), fun q w => by
        simp only [map_mul, MvPolynomial.eval_X, hπ _ w.1.1 _ w.2.1, aux_sym_7635, aux_sym_4725, aux_sym_7167, aux_sym_4350, aux_sym_5862]; ring⟩
  · have s := (aux_sym_9434.1 c).1
    have st : ∀ p ∈ W, ∀ Z ∈ aux_sym_2832.aux_sym_179 (aux_decl_215 g 𝔲) p.1.1, ∀ Z' ∈ aux_sym_2832.aux_sym_179 (aux_decl_215 g 𝔲) p.2.1, ((Z, p.1.2), (Z', p.2.2)) ∈ W := fun p h Z u Z' u' =>
      have t := (aux_iff_lem_1302 a.l 𝒟.symm (s h).1.1 (s h).2.1).2 ⟨Z, u, Z', u', rfl⟩
      have q := of_complex_lem_365 (h_step_50367 (aux_sym_2836 p.1.1 p.2.1) (aux_sym_9735 p (s h)).1 _ t) (of_complex_lem_892 (Θ (aux_sym_297 e p.1.2 p.2.2)))
      aux_mem_lem_1626 c h ⟨⟨u.1, (s h).1.2⟩, u'.1, (s h).2.2⟩ q
    have c1 := aux_lem_29706 h_step_169 (fun p : B.P r × B.P r => aux_sym_2836 p.1.1 p.2.1)
      (ψ := fun p : B.P r × B.P r => Θ (aux_sym_5035 e p.1.2 p.2.2)) (fun p h => ⟨aux_sym_9071 p h, aux_sym_9878 p h⟩) c
    have c2 := of_complex_lem_702 x aux_sym_9551 aux_sym_9946 b b b₂ (fun p : B.P r × B.P r => p.1.2) (fun p => p.2.2)
      (ψ := fun p : B.P r × B.P r => aux_sym_5862 (co M p.1.1) (co M p.2.1)) aux_sym_3657
      (aux_sym_9758 c1 id (fun i => (i.2, π₁ i.1, π₂ i.1)) s fun p h => ⟨h, fun i => by
        simp only [aux_sym_5862, id, hπ _ h.1.1 _ h.2.1]; ring, Iff.rfl⟩)
    have aux_sym_10146 := aux_decl_209 a.l a.b.hB1 𝒟 (fun p : B.P r × B.P r => p.1.1)
      (ψ := fun p : B.P r × B.P r => aux_sym_5862 (co M p.2.1) (aux_sym_5862 (θ p.1.2) (θ p.2.2))) aux_sym_9236
      (fun p h T t => ⟨_, st p h T t _ (aux_sym_2832.aux_mem_lem_1481 _ (s h).2.1), rfl, rfl⟩)
      (aux_sym_429 c2 (fun i => (i.2.1, i.2.2, i.1)) fun p i => by simp only [aux_sym_5862]; ring)
    have aux_sym_10046 := aux_decl_209 a.l a.b.hB1 𝒟 (fun p : B.P r × B.P r => p.2.1)
      (ψ := fun p : B.P r × B.P r => aux_sym_5862 (𝒟.θ p.1.1) (aux_sym_5862 (θ p.1.2) (θ p.2.2))) aux_sym_4183
      (fun p h T t => ⟨_, st p h _ (aux_sym_2832.aux_mem_lem_1481 _ (s h).1.1) T t, rfl, rfl⟩)
      (aux_sym_429 aux_sym_10146 (fun i => (i.2.1, i.1, i.2.2)) fun p i => by simp only [aux_sym_5862]; ring)
    exact aux_sym_429 aux_sym_10046 (fun i => ((i.2.1, i.2.2.1), i.1, i.2.2.2)) fun p i => by simp only [aux_sym_5862, AuxNs6218.aux_sym_2838]; ring
end AuxNs1671.T
