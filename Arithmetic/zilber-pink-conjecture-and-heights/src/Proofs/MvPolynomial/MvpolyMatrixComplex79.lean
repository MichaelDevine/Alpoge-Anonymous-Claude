import Proofs.Scheme.SchemeNumberFieldMvpoly10
import Proofs.MvPolynomial.MvpolyMatrixRingHomEq23

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace AuxNs1671.J
open aux_sym_6671 AuxNs1671.L AuxNs6218 aux_sym_9078.F Module Matrix Metric Filter Topology MvPolynomial
open aux_sym_9078 (aux_sym_5591 aux_sym_8435 mvpolyComplexDistDef_12 aux_sym_3628)
open aux_sym_2832 (aux_decl_215)
open aux_sym_2832.N (complex_lem_354 complex_dist_lem_6 complex_dist_iff_lem aux_sym_50 of_complex_lem_867 aux_lem_19921 of_complex_lem_780 aux_sym_4359)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : AuxNs6218 g} {𝔲 : aux_sym_2832.Sub r} {x : ℂ → B.P r} {l k : B.L r} {p z : B.P r}
set_option maxHeartbeats 800000 in
theorem _root_.AuxNs5269.aux_lem_19165 {aux_sym_6518 : ℕ} (lb : AuxNs5269.aux_sym_1288 aux_sym_6518) (a : AuxStruct182) (x₀ : AuxStruct44) (aux_sym_8424 : auxDef_6380) (l1 : finrankDef_40) (aux_sym_1247 : convexMvpolyDetDef) (aux_sym_2187 : complexEventuallyNhdsDef_6) (aux_sym_1403 : AuxNs5269.auxDef_4306 aux_sym_6518) (as : AuxNs5269.complexDistDef_27 aux_sym_6518) (al : AuxNs5269.auxDef_11638 aux_sym_6518) : AuxNs5269.complexDistDef_17 aux_sym_6518 := fun g =>
    AuxNs893.AuxNs873.mono (AuxNs893.AuxNs873.aux_decl_400 (AuxNs893.AuxNs873.aux_decl_400 (lb.good g) (al g)) (AuxNs893.AuxNs873.aux_decl_400 (as g) (aux_sym_1403 g)))
    fun M _ ⟨⟨⟨c, 𝒯, hg⟩, al⟩, as, aux_sym_1403⟩ r 𝔲 D h3 B κ _ θ h_step_53088 hb V Z x₁ hV hx hO aux_sym_5944 hr => by
  obtain ⟨c₀, hc⟩ := ((a.b.aux_sym_9596 g r M c 𝒯 hg).off _ hO.1).2 none
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 (D.aux_sym_82 hO.1)
  obtain ⟨j₀, hj⟩ := Function.ne_iff.1 (hb.model.ne _ (hx.2.2.1 0 (mem_ball_self one_pos)))
  obtain ⟨⟨_, m⟩, -⟩ := aux_sym_1403 r 𝔲 D h3 B κ θ h_step_53088 hb
  replace al := al r 𝔲 D h3 B κ θ h_step_53088 hb
  have c1 := aux_sym_2832.N.of_complex_lem_331 a.b hx.1 M
  obtain ⟨x, hT, e0, h1, h_step_54981, h4⟩ := complex_dist_of_eventually_lem x₀ aux_sym_2187 hx (P := fun p => ((aux_sym_2832.co M p.1 (none, c₀) ≠ 0 ∧ aux_sym_2832.aux_sym_176 D.α (aux_sym_2832.co M p.1) i₀ ≠ 0) ∧
    θ p.2 j₀ ≠ 0) ∧ (∀ i, aux_sym_2832.aux_sym_176 Z.β (aux_sym_2832.co M p.1) i ≠ 0 ∧ aux_sym_2832.aux_sym_176 Z.β' (aux_sym_2832.co M p.1) i ≠ 0) ∧ p ∈ V ∧ p.1 ∈ Z.Z)
    ((((aux_lem_19921 c1 hc).and (aux_lem_19921 (of_complex_lem_780 c1 D.α) hi)).and (aux_lem_19921 (of_complex_lem_657 hx hb) hj)).and
      ((eventually_all.2 fun i => (aux_lem_19921 (of_complex_lem_780 c1 Z.β) (hO.2 i).1).and (aux_lem_19921 (of_complex_lem_780 c1 Z.β') (hO.2 i).2)).and
        (eventually_of_mem (ball_mem_nhds _ one_pos) aux_sym_5944)))
  have n0 : ∀ t ∈ ball (0 : ℂ) 1, aux_sym_2838 (aux_sym_2832.co M) θ (x t) ((none, c₀), j₀) ≠ 0 ∧ aux_sym_2838 D.θ θ (x t) (i₀, j₀) ≠ 0 := fun t h =>
    ⟨mul_ne_zero (h1 t h).1.1.1 (h1 t h).1.2, mul_ne_zero (h1 t h).1.1.2 (h1 t h).1.2⟩
  obtain ⟨l, a1, a2, a3⟩ := as h3 r B κ θ h_step_53088 hb x _ hT fun t h => (n0 t h).1
  rw [e0] at hr ⊢
  have c2 := aux_sym_2832.N.of_complex_lem_331 a.b hT.1 M
  have aux_sym_10146 : aux_sym_8435 fun t => aux_sym_2838 D.θ θ (x t) := fun i => (of_complex_lem_780 c2 D.α i.1).fun_mul (of_complex_lem_657 hT hb i.2)
  replace c2 : aux_sym_8435 fun t => aux_sym_2838 (aux_sym_2832.co M) θ (x t) := fun i => (c2 i.1).fun_mul (of_complex_lem_657 hT hb i.2)
  obtain ⟨W, aux_sym_3055, aux_sym_2416, aux_sym_9490, aux_sym_4648⟩ := aux_sym_2832.N.complex_dist_mem_of_finset_lem a.G m aux_sym_10146 fun t h => ⟨aux_mem_lem_668 hT t h, (n0 t h).2⟩
  have aux_sym_10046 : aux_sym_8435 fun t => aux_sym_138 (aux_sym_2838 D.θ θ) (i₀, j₀) (x t) := fun i => (aux_sym_10146 i).fun_div (aux_sym_10146 _) fun t h => (n0 t h).2
  have aux_sym_4544 : aux_sym_8435 fun t => aux_sym_138 (aux_sym_2838 (aux_sym_2832.co M) θ) ((none, c₀), j₀) (x t) := fun i => (c2 i).fun_div (c2 _) fun t h => (n0 t h).1
  have h_step_39768 := (a.G.f.fld_1842 _ _ _ _ _ aux_sym_10046 aux_sym_4544 aux_sym_4648).2 fun j => aux_sym_2832.N.mvpoly_poly_ne_zero_lem_6 a.k aux_sym_10046 (f := fun t => aux_sym_138 (aux_sym_2838 (aux_sym_2832.co M) θ) ((none, c₀), j₀) (x t) j)
    (fun _ => aux_sym_4544 j) fun t ht => aux_sym_2832.N.of_complex_lem_278 (x := aux_sym_2838 D.θ θ (x t)) (n0 t ht).2 (of_complex_lem_965 (h1 t ht).1.1.2 (h1 t ht).1.2
      (((a.b.fld_1274 g r M c 𝒯 hg 𝔲 D).2 Z _ ⟨hT.1.2 t ht, (h1 t ht).2.1⟩).2.2.1 (h1 t ht).2.2.2) _ j)
  have aux_sym_6135 := a3 _ _ (of_complex_dist_lem_5 a aux_sym_1247 hT a1 a2) h_step_39768
  have aux_sym_6438 := a3 _ _ (h_step_54981 _ (hr l a1 (h4 _ _ a1 a2))) h_step_39768
  have L := (l1 g r B).2
  have nm := fun p h => ((L _ p).1 ((l1 g r B).1 𝔲 D.symm p h).1).1
  have aux_sym_4711 := fun p h => (al _ p (nm p h) le_sup_right).2
  have m0 := aux_sym_4359 aux_sym_3055.1 aux_sym_2416
  obtain ⟨n1, aux_sym_6544⟩ := aux_eq_lem_9041 a D.symm a1
  obtain ⟨aux_sym_1186, aux_sym_9071⟩ := aux_eq_lem_9041 a D.symm (aux_sym_8084 a a1 (nm _ m0)).1
  have aux_sym_9878 := aux_le_lem_5516 l1 aux_sym_1186 (aux_sym_8084 a n1 (nm _ m0)).1 (aux_subset_lem_144 ⟨le_inf (sup_le_sup_left inf_le_left _) (sup_le le_sup_right inf_le_right), le_rfl⟩)
  have aux_sym_6223 := aux_sym_2832.aux_le_lem_2017 (inf_le_inf_left (aux_decl_215 g 𝔲) (inf_le_left (a := l) (b := aux_sym_2974 𝔲 (x 0))).1) (x 0).1
  refine ⟨W, aux_sym_3055, aux_sym_2416, aux_sym_9490 V hV fun t h => (h1 t h).2.2.1, by omega, fun τ hτ => ?_⟩
  obtain ⟨γ, u, δ, v, z, w, e⟩ := aux_sym_9490 _ (al _ _ n1 le_sup_left).1.1 (fun t h => aux_mem_lem_2483 (aux_subset_lem_144 (l := l) (k := (aux_decl_215 g 𝔲 ⊔ l.1, l.2)) ⟨le_sup_right, le_rfl⟩ (a2 t h))) hτ
  have aux_sym_9923 := ((((L _ _).2 n1).2.2.1 z w).2.2.2 𝔲 le_sup_left)
  have h_step_30105 := (aux_eq_lem_825 aux_sym_8424 l1 D.symm (aux_sym_2832.aux_sym_9218 a.l u) (aux_sym_10111 x₀.lv _ h3 v) (((L _ _).2 n1).2.1 w)).2.2
  have h_step_11793 := aux_sym_4711 τ (aux_sym_4359 aux_sym_3055.1 hτ)
  have h_step_132 := aux_sym_4711 _ m0
  rw [← show τ = aux_sym_192 γ δ z from e] at h_step_30105
  simp only [aux_sym_251]
  omega
end AuxNs1671.J
end
