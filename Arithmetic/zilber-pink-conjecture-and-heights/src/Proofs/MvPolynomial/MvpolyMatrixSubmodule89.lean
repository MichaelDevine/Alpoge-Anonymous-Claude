import Proofs.Matrix.MatrixFilterDistEq
import Proofs.MvPolynomial.MvpolyMatrixDetLt3

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace AuxNs1671.aux_sym_1764
open Matrix Complex aux_sym_6671 Filter Topology AuxNs6218 AuxNs1671.L
open aux_sym_9078 (aux_sym_3628 aux_sym_5591)
open aux_sym_9078.F (aux_sym_4243)
open aux_sym_9078.aux_sym_5475 (AuxNs14)
open aux_sym_2832 (co aux_sym_267 aux_sym_9323 aux_sym_10858)
open aux_sym_2832.aux_sym_5475 (complexFinsetProdDef_5 aux_sym_8103)
variable {n g r M : ℕ} {B : AuxNs6218 g} {κ : Type} [Fintype κ] {θ : aux_sym_3583 B.D.n ℝ → κ → ℂ} {D : aux_sym_2482 n} {μ₀ : aux_sym_3583 n ℂ} {𝔲 : aux_sym_2832.Sub r}
theorem _root_.AuxNs5269.aux_lem_13440 {aux_sym_6518 : ℕ} (lb : AuxNs5269.aux_sym_1288 aux_sym_6518) (a : AuxStruct182) (y : AuxStruct44) (aux_sym_10669 : aux_sym_924) (d : auxDef_4049) (t : auxDef_6380) (lc : compactDef_2) (aux_sym_1403 : AuxNs5269.auxDef_4306 aux_sym_6518) (aux_sym_10135 : AuxNs5269.finrankSubfieldComplexDef aux_sym_6518) (al : AuxNs5269.auxDef_11638 aux_sym_6518) (aux_sym_3558 : AuxNs3028) (aux_sym_1524 : auxDef_11238)
    (aux_sym_6886 : auxDef_8653) (aux_sym_9054 : auxDef_4243) (fx : auxDef_13417) (im : linearMapComplexNormDef) : AuxNs5269.auxDef_11117 aux_sym_6518 := fun g => AuxNs893.AuxNs873.mono (AuxNs893.AuxNs873.aux_decl_400 (AuxNs893.AuxNs873.aux_decl_400 (lb.good g) (aux_sym_1403 g))
      (AuxNs893.AuxNs873.aux_decl_400 (aux_sym_10135 g) (AuxNs893.AuxNs873.aux_decl_400 (al g) (AuxNs5269.aux_sym_1285 lb a d aux_sym_10135 al g)))) fun M M0 ⟨⟨⟨c, h_step_4764, aux_sym_1573⟩, aux_sym_1403⟩, aux_sym_10135, al, a0⟩ r 𝔲 𝒟 aux_sym_7414 B κ _ θ h_step_6179 b
        n D μ₀ e Γ h₀ gp W cl => by
  have aux_sym_9404 := a.b.aux_sym_9596 g r M c h_step_4764 aux_sym_1573
  obtain ⟨-, aux_sym_1403⟩ := aux_sym_1403 r 𝔲 𝒟 aux_sym_7414 B κ θ h_step_6179 b
  obtain ⟨⟨𝒯, aux_sym_5355⟩, aux_sym_10135, -⟩ := aux_sym_10135 r 𝔲 𝒟 aux_sym_7414 B κ θ h_step_6179 b
  have top : aux_sym_108 D μ₀ ⊤ = aux_sym_94 D μ₀ := Set.ext fun μ => and_iff_left (aux_sym_6671.L.aux_sym_4674.2 fun _ => trivial)
  obtain ⟨ad, un, aux_sym_8790⟩ := (aux_sym_3558 n D μ₀ h₀ g r B 𝔲 e).2.2.1 ⊤ (fun _ _ _ _ => trivial) μ₀ (top.ge (mem_connectedComponentIn h₀))
  have aux_sym_10648 : aux_sym_5787 (e.aux_sym_6587 ⊤) (e.σ μ₀) := ⟨ad.1.aux_sym_9307 a.l, aux_sym_6671.L.aux_lem_4423 ad.2⟩
  obtain ⟨G, Φ, π, aux_sym_7426⟩ := aux_sym_3431 a y d t lc aux_sym_10669.aux_sym_4350 M0 aux_sym_7414 aux_sym_10648
  obtain ⟨⟨T₁, s₁, z₁⟩, -⟩ := (al r 𝔲 𝒟 aux_sym_7414 B κ θ h_step_6179 b _ _ aux_sym_10648 (un le_top)).1
  have aux_sym_8367 := (a0 r 𝔲 𝒟 aux_sym_7414 B κ θ h_step_6179 b _ _ aux_sym_10648).1
  rw [aux_sym_8790, top] at aux_sym_7426 z₁ aux_sym_8367
  have X := fun μ m => aux_sym_7426.im.2 ⟨μ, m, rfl⟩
  have st := (((aux_sym_6886 n D μ₀ h₀ Γ gp.1).1 W).1 cl).2
  obtain ⟨T, s, w⟩ := cl
  have wd : W ⊆ aux_sym_94 D μ₀ := fun μ m => (w.le m).1
  have p1 : ∀ x ∈ B.X r, ∀ z ∈ B.X r, z ∈ aux_sym_1032 M {x} → aux_sym_5591 (aux_sym_2838 𝒟.θ θ x) (aux_sym_2838 𝒟.θ θ z) := fun x m z m' i => (aux_sym_1403 x m z m').2
    (aux_subset_lem_64 (W' := aux_sym_179 _ x) (Set.singleton_subset_iff.2 ⟨aux_sym_2832.aux_mem_lem_1481 _ m.1, aux_lem_4089 m, by simp⟩) i)
  have p2 : ∀ μ ∈ W, ∀ μ' ∈ aux_sym_94 D μ₀, aux_sym_5591 (aux_sym_2838 𝒟.θ θ (e.σ μ)) (aux_sym_2838 𝒟.θ θ (e.σ μ')) → μ' ∈ W := fun μ m μ' m' i =>
    st.le ⟨μ, m, (gp.2.2 μ (wd m) μ' m').2.1 ((aux_sym_1403 _ (X μ (wd m)) _ (X μ' m')).1 i)⟩
  let V := {z ∈ B.X r | ∃ μ ∈ W, aux_sym_5591 (aux_sym_2838 𝒟.θ θ (e.σ μ)) (aux_sym_2838 𝒟.θ θ z)}
  have aux_sym_838 : ∀ z ∈ V, ∃ μ ∈ W, z ∈ aux_sym_1032 M {e.σ μ} := fun z ⟨m, μ, i, j⟩ => by
    obtain ⟨γ, u, δ, v, _, ⟨μ', m', rfl⟩, k⟩ := z₁.ge ⟨m, fun f k => (aux_sym_2832.aux_lem_28813 (s₁ k) j).2 ((z₁.le (aux_mem_lem_2483 ⟨μ, wd i, rfl⟩)).2 f k)⟩
    exact ⟨μ', p2 μ i μ' m' (of_complex_lem_578 j (of_complex_lem_145 (p1 _ (X μ' m') z m ⟨γ, u, δ, v, _, rfl, k⟩))), γ, u, δ, v, _, rfl, k⟩
  suffices h : ∀ z ∈ B.X r, (∀ f ∈ {f ∈ aux_sym_4243 (aux_sym_2838 (co M) θ) | ∀ z ∈ V, f z = 0}, f z = 0) → z ∈ V by
    obtain ⟨T', s', w'⟩ := ((aux_sym_10135 ⊤).1 V).2 ⟨⟨_, fun _ m => m.1, Set.ext fun z => ⟨fun m => ⟨m.1, fun f i => i.2 z m⟩, fun m => h z m.1 m.2⟩⟩,
      fun x ⟨m, μ, i, j⟩ z k => ⟨aux_mem_lem_1151 k, μ, i, of_complex_lem_578 j ((aux_sym_1403 x m z (aux_mem_lem_1151 k)).2 (aux_mem_lem_2483 k))⟩⟩
    refine ⟨(· ∘ e.σ) '' T', Set.image_subset_iff.2 fun f m => ?_, Set.ext fun μ => ⟨fun m => ⟨wd m, Set.forall_mem_image.2
      (w'.le ⟨X μ (wd m), μ, m, 1, one_ne_zero, (one_smul _ _).symm⟩).2⟩, fun m => ?_⟩⟩
    · obtain ⟨k, P, i, -, rfl⟩ := s' m
      exact ⟨k, P, i, fun _ => trivial, rfl⟩
    · obtain ⟨-, μ', i, j⟩ := w'.ge ⟨X μ m.1, Set.forall_mem_image.1 m.2⟩
      exact p2 μ' i μ m.1 j
  intro z m h
  obtain ⟨T₀, s₀, z₀⟩ := aux_sym_8367.1
  obtain ⟨γ, u, δ, v, _, ⟨p, m', rfl⟩, k⟩ := z₀.ge ⟨m, fun f i => h f ⟨s₀ i, fun z j => let ⟨μ, k, l⟩ := aux_sym_838 z j
    (z₀.le (aux_subset_lem_64 (Set.singleton_subset_iff.2 (Set.mem_image_of_mem _ (wd k))) l)).2 f i⟩⟩
  replace k : z ∈ aux_sym_1032 M {e.σ p} := ⟨γ, u, δ, v, _, rfl, k⟩
  refine ⟨m, p, w.ge ⟨m', fun F h_step_43354 => ?_⟩, p1 _ (X p m') z m k⟩
  obtain ⟨j, S', f, f1, f2⟩ := s h_step_43354
  obtain ⟨c₀, 𝒰, c0, aux_sym_6979, un⟩ := aux_sym_4795 a y aux_sym_10669 M0 aux_sym_1573 b aux_sym_5355 (X p m')
  obtain ⟨U, o⟩ := un _ G Φ π aux_sym_7426 aux_sym_8367
  obtain ⟨φ, g1, -, g2, aux_sym_8244⟩ := aux_decl_26 a aux_sym_1524 aux_sym_9054 fx im h₀ e gp le_rfl y.lv aux_sym_9404 b (fun χ m => (f1 χ m).1) c₀
  replace g1 : ∀ μ ∈ aux_sym_94 D μ₀, e.σ μ ∈ complexFinsetProdDef_5 (B.X r) (aux_sym_2838 (co M) θ) 𝒰 → (φ (e.σ μ) = 0 ↔ F μ = 0) ∧ ∃ v ∈ U.Ω, Φ v = e.σ μ := fun μ m i =>
    let ⟨_, l, _⟩ := (fx n D μ₀ h₀ g r B 𝔲 e μ m).2
    let ⟨v, l', l''⟩ := aux_sym_7426.im.1.ge ⟨μ, m, rfl⟩
    ⟨(g1 μ _ l (Finset.prod_ne_zero_iff.1 i.2 _ c0)).trans (f2 μ _ l).symm, v, o.om.ge ⟨l', l''.symm.subst (motive := (· ∈ _)) i⟩, l''⟩
  replace g2 : ∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v = U.x v' → φ (Φ v') = φ (Φ v) := fun v m v' m' i => by
    obtain ⟨μ, l, e1⟩ := aux_sym_7426.im.1.le ⟨v, (o.om.le m).1, rfl⟩
    obtain ⟨μ', l', e2⟩ := aux_sym_7426.im.1.le ⟨v', (o.om.le m').1, rfl⟩
    obtain ⟨γ, u, s, s0, rfl⟩ := (gp.2.2 μ l μ' l').1.1 (by rw [e1, e2]; exact o.sep v m v' m' i)
    obtain rfl : s = 0 := S.eq_zero_of_linear_map_lem_18 fun φ => (Submodule.mem_bot ℚ).1 (aux_sym_6671.L.aux_sym_4674.1 s0 φ)
    rw [← e1, ← e2, aux_sym_6671.L.aux_eq_zero_lem_1359, add_zero, mul_one, g2 γ u μ l]
  obtain ⟨h1, v, m₁, e1⟩ := g1 p m' aux_sym_6979
  obtain ⟨P, zc⟩ := o.aux_sym_1794 ⟨v, m₁⟩
  obtain ⟨aux_sym_8244, aux_sym_10718⟩ := aux_sym_8244 _ G Φ π 𝒰 U subset_rfl aux_sym_7426 c0 o
  obtain ⟨U', -, u1, aux_sym_8753, P', -, aux_sym_10939⟩ := aux_sym_298.P.aux_sym_3407 a.G.f.fld_1734 G _ U P U.Γ _ zc o.conn le_rfl (by rw [Subgroup.subgroupOf_self]; infer_instance)
    aux_sym_8244 (fun γ u v m => g2 v m _ (U.aux_sym_940 γ u v m).1 (U.aux_sym_940 γ u v m).2.symm) aux_sym_10718
  rw [u1, aux_sym_8753] at aux_sym_10939
  obtain ⟨v', m₂, e2⟩ := (Set.ext_iff.1 aux_sym_10939 fun o => Option.elim o 0 (U.x v)).1 <| MvPolynomial.mem_zeroLocus_iff.2 fun R i => by_contra fun c => by
    have ev : ∀ x, MvPolynomial.eval x (MvPolynomial.bind₁ (fun o => Option.elim o 0 MvPolynomial.X) R) =
        MvPolynomial.eval (fun o => Option.elim o 0 x) R := fun x => (aux_sym_2832.eval_eq_lem_132 _ _ _).trans (congrArg (MvPolynomial.eval · R)
          (funext (Option.rec (map_zero _) fun _ => MvPolynomial.eval_X _)))
    obtain ⟨f, l, l'⟩ := (aux_sym_2832.aux_sym_5475.aux_lem_31745 _ _ (B.X r) (aux_sym_2838 (co M) θ) 𝒰 c₀ c0).1
      (MvPolynomial.bind₁ (fun o => Option.elim o 0 MvPolynomial.X) R)
    simp only [ev] at l'
    refine (l' _ (X p m')).2 ⟨aux_sym_6979, by rw [← e1, ← show U.x v = aux_sym_8103 _ _ _ (Φ v) from congrFun o.x v]; exact c⟩
      ((aux_sym_2832.aux_lem_28813 l (aux_lem_12755 y aux_sym_9404 b (X p m') k).1).1 (h f ⟨l, fun z j => ?_⟩))
    obtain ⟨μ, j, j'⟩ := aux_sym_838 z j
    refine (aux_sym_2832.aux_lem_28813 l (aux_lem_12755 y aux_sym_9404 b (X μ (wd j)) j').1).2 (by_contra fun c => ?_)
    obtain ⟨c, c'⟩ := (l' _ (X μ (wd j))).1 c
    obtain ⟨h2, v', m₂, e2⟩ := g1 μ (wd j) c
    exact c' (MvPolynomial.mem_zeroLocus_iff.1 ((Set.ext_iff.1 aux_sym_10939 _).2 ⟨v', m₂, congrArg₂ (fun a b o => Option.elim o a b)
      ((congrArg φ e2).trans (h2.2 ((w.le j).2 F h_step_43354))) ((congrFun o.x v').trans (congrArg _ e2))⟩) R i)
  exact h1.1 (((congrArg φ e1).symm.trans (g2 v' m₂ v m₁ (funext fun j => congrFun e2 (some j)))).trans (congrFun e2 none))
end AuxNs1671.aux_sym_1764
end
