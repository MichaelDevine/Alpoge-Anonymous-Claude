import Proofs.Derivation.DerivationMvpolySubmodule18
import Proofs.MvPolynomial.MvpolyLinearMapComplex7

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs6332.aux_sym_10287
open aux_sym_6671 MvPolynomial aux_sym_4729.K Metric Filter Topology
open aux_sym_9078 (aux_sym_5591)
open AuxNs2739 (aux_eq_lem_1749 eq_of_complex_lem_806)
variable {B κ μ : Type} {k : ℕ} {a : μ → MvPolynomial κ ℂ}

theorem aux_lem_10049 {X : Set B} (θ : B → κ → ℂ) {y} (m : y ∈ X) : θ y ∈ aux_sym_10149 X θ := ⟨y, m, 1, one_ne_zero, (one_smul _ _).symm⟩
theorem eq_of_complex_lem_24 {D : AuxStruct54} (c : aux_sym_298.AuxStruct68 D) (p : aux_sym_3583 D.n ℝ → μ → ℂ) : aux_sym_10149 D.X p = aux_sym_10149 c.Ω fun v => p (c.pt v) := Set.ext fun _ =>
  ⟨fun ⟨y, m, h⟩ => ⟨c.cd y, (c.bij.2 y m).1, by simpa only [(c.bij.2 y m).2.1] using h⟩, fun ⟨v, m, h⟩ => ⟨_, (c.bij.1 v m).1, h⟩⟩

section
variable [Fintype κ] [Fintype μ] [DecidableEq κ] {N : ℕ} {Ω : Set (Fin N → ℂ)} {θ : (Fin N → ℂ) → κ → ℂ} {γ : ℂ → μ × aux_sym_5412 κ k → ℂ}
theorem aux_sym_3635 (aux_sym_5420 : DifferentiableOn ℂ θ Ω) (d : DifferentiableOn ℂ γ (ball 0 1)) :
    DifferentiableOn ℂ (fun p : ℂ × (Fin N → ℂ) => AuxNs283 (aux_decl_444 (γ p.1)) (θ p.2)) (ball 0 1 ×ˢ Ω) := differentiableOn_pi.2 fun m => by
  have e : ∀ (w : aux_sym_5412 κ k) (x : κ → ℂ), ∏ i, x i ^ (w i).1 = eval x (∏ i, X i ^ (w i).1) := fun w x => by simp
  simp only [AuxNs283, aux_decl_444, eval_sum_eq_lem_15]
  refine .fun_sum fun w _ => .mul ((differentiableOn_pi.1 d (m, w)).comp differentiableOn_fst fun _ h => h.1) ?_
  exact ((AnalyticOnNhd.eval_mvPolynomial _).differentiableOn.comp (aux_sym_5420.comp differentiableOn_snd fun _ h => h.2)
    fun _ _ => Set.mem_univ _).congr fun p _ => e w _
theorem aux_sym_216 (aux_sym_8265 : auxDef_9343) (aux_sym_5923 : auxDef_12274) (o : IsOpen Ω) (aux_sym_2926 : Bornology.IsBounded Ω) (aux_sym_5420 : DifferentiableOn ℂ θ Ω) (aux_sym_6987 : complexDef_2 Ω θ) (aux_sym_5270 : 0 < k)
    {Y' : Set (μ → ℂ)} (z : 0 ∉ Y') (d : DifferentiableOn ℂ γ (ball 0 1)) (g : ∀ t ∈ ball (0 : ℂ) 1, aux_sym_8606 (aux_sym_10149 Ω θ) Y' k (aux_decl_444 (γ t)))
    (L : complex_aux_2 Ω fun v => AuxNs283 (aux_decl_444 (γ 0)) (θ v)) {x} (m : x ∈ aux_sym_10149 Ω θ) :
    ∃ e : ℂ, HasDerivAt (fun t => AuxNs283 (aux_decl_444 (γ t)) x) (e • AuxNs283 (aux_decl_444 (γ 0)) x) 0 := by
  obtain ⟨v, m, s, s0, rfl⟩ := m
  have aux_sym_6713 := g 0 (mem_ball_self one_pos)
  have E := (eq_of_complex_lem_806 aux_sym_6713.hom aux_sym_5270 Ω θ).symm.trans aux_sym_6713.im
  have im : ∀ t ∈ ball (0 : ℂ) 1, ∀ v ∈ Ω, AuxNs283 (aux_decl_444 (γ t)) (θ v) ∈ Y' := fun t u v m => (g t u).im.le ⟨_, aux_lem_10049 θ m, rfl⟩
  have aux_sym_3724 := aux_sym_3635 aux_sym_5420 d
  have h_step_16833 : complexDef_2 Ω fun v => AuxNs283 (aux_decl_444 (γ 0)) (θ v) := fun v m v' m' p => by
    obtain ⟨f, f1, f2, aux_sym_2616⟩ := aux_sym_6987 v m v' m' (aux_sym_6713.inj _ (aux_lem_10049 θ m) _ (aux_lem_10049 θ m') p)
    exact ⟨f, f1, f2, fun w o => ⟨(aux_sym_2616 w o).1, AuxNs2739.aux_lem_29780 aux_sym_6713.hom (aux_sym_2616 w o).2⟩⟩
  have nz : ∀ v ∈ Ω, AuxNs283 (aux_decl_444 (γ 0)) (θ v) ≠ 0 := fun v m q => z (by rw [← q]; exact im 0 (mem_ball_self one_pos) v m)
  obtain ⟨ε, h'⟩ := aux_sym_5923 N μ Ω _ o aux_sym_2926 aux_sym_3724 (aux_sym_8265 N μ Ω _ o L h_step_16833) (fun v m => ⟨nz v m, fun t u => E.ge (im t u v m)⟩) v m
  have d0 : DifferentiableAt ℂ (fun t => AuxNs283 (aux_decl_444 (γ t)) (θ v)) 0 :=
    (aux_sym_3724.comp (f := fun t : ℂ => (t, v)) (differentiableOn_id.prodMk (differentiableOn_const v)) fun _ u => ⟨u, m⟩).differentiableAt
      (ball_mem_nhds 0 one_pos)
  refine ⟨ε, ?_⟩
  rw [aux_eq_lem_1749 aux_sym_6713.hom, smul_comm]
  exact ((d0.hasDerivAt.congr_deriv h').const_smul (s ^ k)).congr_of_eventuallyEq
    (mem_of_superset (ball_mem_nhds 0 one_pos) fun t u => aux_eq_lem_1749 (g t u).hom s _)
end

theorem aux_sym_8430 (aux_sym_1771 : aux_sym_298.auxDef_11976) (aux_sym_7933 : complexDef_657) (l1 : mvpolyComplexDef_14) (aux_sym_8265 : auxDef_9343) (aux_sym_5923 : auxDef_12274) (aux_sym_8474 : mvpolyComplexDef_11) (aux_sym_4091 : auxDef_2806) : auxDef_13383 := by
  intro D M κ _ θ 𝒯 M0 aux_sym_7414 B μ _ k a₀ aux_sym_5270 h aux_sym_1850 R b n n' l y y'
  classical
  obtain ⟨c, -⟩ := aux_sym_1771 D
  obtain ⟨aux_sym_5420, li, aux_sym_6987⟩ := aux_sym_7933 D M κ θ 𝒯 M0 aux_sym_7414 B c
  have aux_sym_795 : AuxNs262 c.Ω (fun v => θ (c.pt v)) fun v => AuxNs283 a₀ (θ (c.pt v)) := fun v m =>
    let ⟨u, t, e, P, p1, p2, aux_sym_838⟩ := aux_sym_1850 _ (c.bij.1 v m).1; ⟨u, t, e, P, p1, p2, fun w o => aux_sym_838 _ (c.bij.1 w o).1⟩
  obtain ⟨g₀, L⟩ := l1 _ κ μ c.Ω _ k a₀ c.op.1 aux_sym_5420 li aux_sym_5270 h aux_sym_795
  rw [eq_of_complex_lem_24 c θ] at y
  rw [eq_of_complex_lem_24 c fun y => AuxNs283 a₀ (θ y)] at y'
  have z : 0 ∉ aux_sym_10149 c.Ω fun v => AuxNs283 a₀ (θ (c.pt v)) := fun ⟨v, m, s, s0, e⟩ => smul_ne_zero s0 (aux_sym_795 v m).1 e.symm
  obtain ⟨a, a1, a2⟩ := small aux_sym_8474 aux_sym_4091 b n n' l y y' z g₀ fun γ d g x m =>
    aux_sym_216 aux_sym_8265 aux_sym_5923 c.op.1 c.op.2.2.1 aux_sym_5420.differentiableOn aux_sym_6987 aux_sym_5270 z d g (L _ (g 0 (mem_ball_self one_pos))) m
  exact ⟨a, a1, fun y m => a2 _ ((eq_of_complex_lem_24 c θ).le (aux_lem_10049 θ m))⟩

end aux_sym_4729.AuxNs6332.aux_sym_10287
