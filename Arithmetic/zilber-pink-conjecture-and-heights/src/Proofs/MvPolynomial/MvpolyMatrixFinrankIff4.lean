import Proofs.Matrix.MatrixFinrankSubmoduleMem5
import Proofs.Finrank.FinrankComplexIUnionEq
import Proofs.Matrix.MatrixFinrankSubmoduleEq8
import Proofs.MvPolynomial.MvpolyMatrixSubmodule62

set_option autoImplicit false
noncomputable section
namespace AuxNs1671
open aux_sym_6671 aux_sym_6671.L AuxNs1671.L AuxNs6218 aux_sym_9078.F Module Matrix Metric Filter Topology
open aux_sym_9078 (aux_sym_5591)
open aux_sym_2832 (AuxNs1460.mono AuxNs1460.aux_decl_400)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : AuxNs6218 g} {𝔲 : aux_sym_2832.Sub r}

theorem aux_lem_8873 (a : AuxStruct182) (aux_sym_3798 : auxDef_4049) (aux_sym_4960 : aux_sym_2832.aux_sym_7288.aux_sym_9860 𝔲) {x z : B.P r} (h : x ∈ B.X r) :
    z ∈ aux_sym_179 (aux_sym_2832.aux_decl_215 g 𝔲, ⊥) x ↔ z.1 ∈ aux_sym_2832.aux_sym_179 (aux_sym_2832.aux_decl_215 g 𝔲) x.1 ∧ z.2 = x.2 := and_congr_right fun w => by
  have nu := (((a.l.fld_1691 g r).2.2 _ h.1).2.2.2.2.2 𝔲 aux_sym_4960).2.1
  have aux_sym_3389 : aux_decl_220 B (aux_sym_2832.aux_decl_215 g 𝔲) ≤ ⊥ := fun c hc => B.aux_sym_10830.1 (((LieSubalgebra.mem_bot _).1
    (aux_le_lem_7343 a (aux_le_lem_9372 ((aux_le_lem_1375 a nu.2.1).1.trans aux_eq_lem_6371.le) hc))).trans (map_zero _).symm)
  have aux_sym_7858 := sub_eq_zero.1 (aux_lem_2528.le (aux_sym_2070.2 aux_sym_3389 ((aux_eq_lem_559 (B := B) a aux_sym_3798 nu).2.2 _ w).2))
  refine ⟨fun u => funext fun i => ?_, fun e => ?_⟩
  · exact (aux_eq_lem_11551 i).symm.trans ((congrFun (sub_eq_zero.1 (aux_lem_2528.le u.2)) _).trans (aux_eq_lem_11551 i))
  · rw [show B.aux_decl_311 z = B.aux_decl_311 x from congrArg₂ (aux_sym_2902.aux_sym_297 B.e) aux_sym_7858 e]; exact ⟨aux_lem_4089 h, by simp⟩
theorem aux_le_lem_1857 (a : AuxStruct182) (𝔩 : aux_sym_9078.Lie (g + r)) : aux_sym_2832.aux_decl_215 g ⊥ ≤ 𝔩 := LieSubalgebra.lieSpan_le.2 (by
  rintro _ ⟨S, u, rfl⟩
  rw [show S = 0 from u]; simp)
theorem aux_sym_1285 (a : AuxStruct182) (aux_sym_3798 : auxDef_4049) (aux_sym_10135 : finrankSubfieldComplexDef) (al : auxDef_11638) : complexDef_191 fun _ r M _ _ B _ _ θ => ∀ (l : B.L r) x, aux_sym_5787 l x →
    auxDef_14139 (B.X r) (aux_sym_4243 (aux_sym_2838 (aux_sym_2832.co M) θ)) (aux_sym_1032 M (aux_sym_179 l x)) ∧ dim (B.X r) (aux_sym_4243 (aux_sym_2838 (aux_sym_2832.co M) θ)) (aux_sym_1032 M (aux_sym_179 l x)) = aux_sym_5355 l x := fun g =>
  AuxNs1460.mono (AuxNs1460.aux_decl_400 (AuxNs1460.aux_decl_400 (aux_sym_10135 g) (al g)) (a.b.fld_2600 g)) fun M _ ⟨⟨aux_sym_10135, al⟩, mu⟩ r _ _ h3 B κ _ θ 𝒯 b l x n => by
    obtain ⟨𝒟⟩ := mu r ⊥ fun S u => by rw [show S = 0 from u]; exact isSymm_zero
    have e : aux_sym_223 (B.X r) (aux_sym_4243 (aux_sym_2838 𝒟.θ θ)) = aux_sym_223 (B.X r) (aux_sym_4243 (aux_sym_2838 (aux_sym_2832.co M) θ)) := funext fun W => propext
      ((((aux_sym_10135 r _ 𝒟 h3 B κ θ 𝒯 b).2.1 ⊤).1 W).trans (and_iff_left_of_imp fun c p u z v => by
        have hp := aux_sym_2832.N.aux_sym_4359 c u
        obtain ⟨v1, v2⟩ := (aux_lem_8873 a aux_sym_3798 𝒟.symm hp).1 v
        obtain ⟨S, s1, s2⟩ := (((a.l.fld_1691 g r).2.2 _ hp.1).2.2.2.2.2 _ 𝒟.symm).2.2.2.le v1
        have : S = 0 := by simpa [aux_sym_2832.aux_sym_9204] using s1
        rwa [show z = p from Prod.ext (by rw [s2, this]; simp [aux_sym_2832.aux_sym_161]) v2]))
    have e1 : auxDef_14139 (B.X r) (aux_sym_4243 (aux_sym_2838 𝒟.θ θ)) = auxDef_14139 (B.X r) (aux_sym_4243 (aux_sym_2838 (aux_sym_2832.co M) θ)) := by unfold aux_sym_9078.F.auxDef_14139; rw [e]
    have e2 : dim (B.X r) (aux_sym_4243 (aux_sym_2838 𝒟.θ θ)) = dim (B.X r) (aux_sym_4243 (aux_sym_2838 (aux_sym_2832.co M) θ)) := by unfold aux_sym_9078.F.dim aux_sym_9078.F.aux_decl_20; rw [e1]
    simpa only [e1, e2, finrank_bot, add_zero] using al r _ 𝒟 h3 B κ θ 𝒯 b l x n (aux_le_lem_1857 a _)
open MvPolynomial in
theorem aux_lem_15671 (G : aux_sym_2832.AuxStruct184) (k : aux_sym_2832.aux_sym_6675) {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ} {𝒯} (m : AuxNs400 X θ 𝒯) :
    ∃ t : Finset ℂ, ∀ K : Subfield ℂ, IsAlgClosed K → ↑t ⊆ (K : Set ℂ) → ∀ p ∈ X, auxDef_14139 X (aux_sym_4243 θ) (aux_decl_367 X θ K p) ∧
      dim X (aux_sym_4243 θ) (aux_decl_367 X θ K p) = aux_sym_2832.aux_sym_332 K (θ p) := by
  classical
  choose s hs using fun c => IsNoetherian.noetherian (aux_sym_3151 θ c X)
  refine ⟨Finset.univ.biUnion fun c => (s c).biUnion fun P => P.support.image fun j => P.coeff j, fun K hK ht p hp => ?_⟩
  have n := m.ne p hp
  obtain ⟨c, hc⟩ := Function.ne_iff.1 n
  obtain ⟨p1, p2, aux_sym_838⟩ := G.f.aux_sym_1201 κ K (aux_sym_138 θ c p)
  have ev : ∀ j (F : MvPolynomial κ ℂ), F.IsHomogeneous j → (eval (aux_sym_138 θ c p) F = 0 ↔ eval (θ p) F = 0) := fun j F h => by
    rw [aux_sym_2832.aux_lem_31831, aux_sym_2832.aux_lem_5346 h, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero hc))]
  have e : aux_decl_106 X θ (mvpolyIdealComplexDef_8 K (aux_sym_138 θ c p)) = aux_decl_367 X θ K p := Set.ext fun τ => and_congr_right fun _ =>
    ⟨fun h => by rintro _ ⟨j, F, a, b, rfl⟩ z; exact h F (Ideal.subset_span ⟨b, (ev j F a).2 z⟩) j a, fun h Q a j b =>
      Submodule.span_induction (p := fun Q _ => eval (θ τ) Q = 0) (fun F u => h _ ⟨j, F, u.1, u.2.1, rfl⟩ ((ev j F u.1).1 u.2.2)) (map_zero _)
        (fun _ _ _ _ a b => by rw [map_add, a, b, add_zero]) (fun c _ _ a => by rw [smul_eval, a, mul_zero]) (p2 Q a j b)⟩
  obtain ⟨T, t1, t2⟩ := m.aux_sym_4076 p hp
  obtain ⟨aux_sym_1323, aux_sym_1492⟩ := (((G.f.fld_710 _ _ X θ 𝒯 m).2 c).2 (mvpolyIdealComplexDef_8 K (aux_sym_138 θ c p)) ((hs c).ge.trans (Submodule.span_mono fun P u =>
    ⟨fun j => (em (P.coeff j = 0)).elim (fun z => z ▸ K.zero_mem) fun z => ht (by
        simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.coe_image]
        exact ⟨c, by simp, P, u, j, mem_support_iff.2 z, rfl⟩),
      (hs c).le (Submodule.subset_span u) _ ⟨p, ⟨hp, hc⟩, rfl⟩⟩))).2 (p1 hK) ⟨T, t1, fun u => by
    have : eval (aux_sym_138 θ c p) (∏ i ∈ T, MvPolynomial.X i) = 0 :=
      (show mvpolyIdealComplexDef_8 K (aux_sym_138 θ c p) ≤ RingHom.ker (eval _) from Ideal.span_le.2 fun P h => h.2) u
    simp only [map_prod, eval_X, aux_sym_138] at this
    exact Finset.prod_ne_zero_iff.2 (fun i hi => div_ne_zero (Finset.prod_ne_zero_iff.1 t2 i hi) hc) this⟩
  rw [e] at aux_sym_1323 aux_sym_1492
  refine ⟨aux_sym_1323, eq_of_forall_le_iff fun j => ?_⟩
  rw [(G.f.fld_1818 _ _ X θ 𝒯 m).2 _ c aux_sym_1323 ⟨p, aux_sym_2832.mem_of_complex_lem_189 _ _ hp, hc⟩, aux_sym_1492, (G.f.fld_917 _ _ (p1 hK)).1, (k.hRK _ _ K _ _ n n).1 c hc]
  exact exists_congr fun i => aux_sym_838 j i

theorem aux_lem_8878 (a : AuxStruct182) (x₀ : AuxStruct44) (aux_sym_3798 : auxDef_4049) (aux_sym_1247 : convexMvpolyDetDef) (aux_sym_1403 : auxDef_4306) : auxDef_11621 := by
  classical
  intro aux_sym_8424 l1 aux_sym_2187 aux_sym_10135 al aux_sym_6643 ge g
  refine AuxNs1460.mono (AuxNs1460.aux_decl_400 (AuxNs1460.aux_decl_400 (AuxNs1460.aux_decl_400 (aux_sym_10135 g) (al g)) (AuxNs1460.aux_decl_400 (aux_sym_6643 g) (ge g))) (AuxNs1460.aux_decl_400 (aux_sym_1403 g) (aux_sym_1285 a aux_sym_3798 aux_sym_10135 al g))) ?_
  rintro M M0 ⟨⟨⟨aux_sym_10135, al⟩, aux_sym_6643, ge⟩, aux_sym_1403, a0⟩ r 𝔲 𝒟 h3 B κ _ θ 𝒯 b V hV
  obtain ⟨⟨h_step_43110, m₀⟩, aux_sym_10135, -⟩ := aux_sym_10135 r 𝔲 𝒟 h3 B κ θ 𝒯 b
  obtain ⟨⟨h_step_4764, m₁⟩, sep⟩ := aux_sym_1403 r 𝔲 𝒟 h3 B κ θ 𝒯 b
  replace al := al r 𝔲 𝒟 h3 B κ θ 𝒯 b
  replace a0 := a0 r 𝔲 𝒟 h3 B κ θ 𝒯 b
  have n₀ := (a.G.f.fld_1818 _ _ _ _ _ m₀).1
  have n₁ := (a.G.f.fld_1818 _ _ _ _ _ m₁).1
  obtain ⟨-, cp, h_step_23182, h_step_19148, -⟩ := a.G.f.fld_1254 _ _ _ n₀
  obtain ⟨int, -, -, h_step_41443, st⟩ := a.G.f.fld_1254 _ _ _ n₁
  obtain ⟨t₀, g₀⟩ := aux_lem_15671 a.G a.k m₀
  obtain ⟨t₁, g₁⟩ := aux_lem_15671 a.G a.k m₁
  have fd : ∀ Y, aux_sym_223 (B.X r) (aux_sym_4243 (aux_sym_2838 𝒟.θ θ)) Y → ∃ K : Subfield ℂ, (K : Set ℂ).Countable ∧ aux_sym_223 (B.X r) (mvpolyComplexCoeffDef_14 (aux_sym_2838 𝒟.θ θ) K) Y ∧
      IsAlgClosed K ∧ ↑t₀ ⊆ (K : Set ℂ) ∧ ↑t₁ ⊆ (K : Set ℂ) := fun Y h => by
    obtain ⟨s, c⟩ := ((a.G.f.fld_560 _ _ _ _).1 Y h).1
    obtain ⟨_, _, K, -, aux_sym_5555, aux_sym_3657, -, -, aux_sym_7150⟩ := aux_sym_2832.subfield_complex_mem_of_finset_lem_2 (s ∪ (t₀ ∪ t₁))
    simp only [Finset.coe_union, Set.union_subset_iff] at aux_sym_7150
    exact ⟨K, Set.countable_coe_iff.1 aux_sym_3657, aux_sym_2832.of_complex_lem_416 (Subfield.closure_le.2 aux_sym_7150.1) c, aux_sym_5555, aux_sym_7150.2⟩
  have du : ∀ W Y, auxDef_14139 (B.X r) (aux_sym_4243 (aux_sym_2838 (aux_sym_2832.co M) θ)) W → aux_sym_223 (B.X r) (aux_sym_4243 (aux_sym_2838 𝒟.θ θ)) Y → W ⊆ Y → ∃ W',
      auxDef_14139 (B.X r) (aux_sym_4243 (aux_sym_2838 𝒟.θ θ)) W' ∧ W ⊆ W' ∧ W' ⊆ Y ∧
        dim (B.X r) (aux_sym_4243 (aux_sym_2838 (aux_sym_2832.co M) θ)) W ≤ dim (B.X r) (aux_sym_4243 (aux_sym_2838 𝒟.θ θ)) W' + finrank ℚ 𝔲 := fun W Y w y s => by
    obtain ⟨K, aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236, aux_sym_4183⟩ := fd Y y
    obtain ⟨q, aux_sym_1323, aux_sym_1492⟩ := (a.G.f.fld_1557 _ _ _ _ _ m₀).1 W K w aux_sym_5336
    have hq := (aux_sym_1492 aux_sym_1323).1
    refine ⟨_, (g₁ K aux_sym_3657 aux_sym_4183 q hq).1, aux_sym_1492.trans (aux_sym_2832.aux_lem_18486 (((aux_sym_10135 K).1 _).1 (aux_sym_2832.aux_lem_14958 _ _ _ q)).1 (aux_sym_2832.mem_of_complex_lem_189 _ _ hq)), aux_sym_2832.aux_lem_18486 aux_sym_5555 (s aux_sym_1323), ?_⟩
    rw [(g₁ K aux_sym_3657 aux_sym_4183 q hq).2]
    exact ((h_step_19148 _ _ aux_sym_1492).trans (g₀ K aux_sym_3657 aux_sym_9236 q hq).2.le).trans ((aux_sym_10135 K).2 q hq).2.1
  have eq₁ : ∀ W W', auxDef_14139 (B.X r) (aux_sym_4243 (aux_sym_2838 𝒟.θ θ)) W → auxDef_14139 (B.X r) (aux_sym_4243 (aux_sym_2838 𝒟.θ θ)) W' → W ⊆ W' →
      dim (B.X r) (aux_sym_4243 (aux_sym_2838 𝒟.θ θ)) W' ≤ dim (B.X r) (aux_sym_4243 (aux_sym_2838 𝒟.θ θ)) W → W = W' := fun W W' u v s d =>
    by_contra fun ne => absurd ((st W u).2 W' v (s.ssubset_of_ne ne)) (not_lt.2 d)
  obtain ⟨c1, c2⟩ := cp V (((aux_sym_10135 ⊤).1 V).1 hV.1).1
  choose! 𝒰 u1 aux_sym_8753 using ge r 𝔲 𝒟 h3 B κ θ 𝒯 b
  refine ⟨_, c1.biUnion fun Y y => u1 Y y.1.1, fun W w => ?_⟩
  obtain ⟨Z₀, z₀⟩ := (aux_sym_6643 r 𝔲 𝒟 h3 B κ θ 𝒯 b).1.2 W w.1
  have d₀ := aux_eq_lem_8918 a.G.f.fld_1254 n₁ z₀
  obtain ⟨⟨l₀, y₀, aux_sym_7014, aux_sym_619, rfl⟩, aux_sym_2634⟩ := z₀.1
  obtain ⟨K, aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236, aux_sym_4183⟩ := fd W w.1.1
  obtain ⟨p, p1, p2⟩ := (a.G.f.fld_1557 _ _ _ _ _ m₁).1 W K w.1 aux_sym_5336
  have hp := (p2 p1).1
  have nu := fun x h => ((l1 g r B).1 𝔲 𝒟.symm x h).2.1
  obtain ⟨p', aux_sym_9003, aux_sym_6212⟩ := (a.G.f.fld_1557 _ _ _ _ _ m₀).1 _ K (a0 _ p (nu p hp)).1 aux_sym_5336
  have hp' := (aux_sym_6212 aux_sym_9003).1
  have par := (sep p hp p' hp').2 aux_sym_9003
  have aux_sym_2337 : aux_sym_179 (aux_sym_2832.aux_decl_215 g 𝔲, ⊥) p' ⊆ aux_decl_367 (B.X r) (aux_sym_2838 (aux_sym_2832.co M) θ) K p' := fun z u => aux_sym_6212 (by
    have hz := (((l1 g r B).2 _ _).2 (nu p' hp')).2.1 u
    obtain ⟨s, s0, e⟩ := par
    obtain ⟨s', h_step_51066, e'⟩ := (sep p' hp' z hz).2 (aux_mem_lem_2483 u)
    exact (sep p hp z hz).1 ⟨s' * s, mul_ne_zero h_step_51066 s0, by rw [e', e, mul_smul]⟩)
  obtain ⟨s₀, e₀⟩ := g₀ K aux_sym_3657 aux_sym_9236 p' hp'
  have e₁ := ((aux_sym_10135 K).2 p' hp').2.2 aux_sym_2337
  have e₂ := (h_step_41443 _ _ (p2.trans (aux_sym_2832.eq_of_complex_lem_786 K par).ge)).trans (g₁ K aux_sym_3657 aux_sym_4183 p' hp').2.le
  have aux_sym_10936 := aux_sym_2832.aux_lem_18486 (((aux_sym_10135 K).1 W).1 aux_sym_5555).1 (aux_sym_2832.N.aux_lem_14402 aux_sym_5555 p1 hp' par)
  obtain ⟨Y, aux_sym_2778, y2⟩ := (h_step_23182 _ c1 fun Y y => y.1.1.1).2 _ s₀ ((aux_sym_10936.trans w.2.1).trans c2.le)
  obtain ⟨W₁, v1, v2, v3⟩ := aux_le_lem_9893 a.G.f.fld_1254 n₀ (aux_sym_10315 M ⊥) s₀ y2
  obtain ⟨l, m, x, n, le⟩ := aux_sym_8753 Y aux_sym_2778.1.1 W₁ v2
  have d₁ := aux_eq_lem_8918 a.G.f.fld_1254 n₀ le
  have d₂ := aux_le_lem_1790 (X := B.X r) (𝓕 := aux_sym_4243 (aux_sym_2838 (aux_sym_2832.co M) θ)) (aux_sym_1043 := aux_sym_10315 M ⊥) ⟨l₀, y₀, aux_sym_7014, aux_le_lem_1857 a _, rfl⟩ (aux_sym_10936.trans aux_sym_2634)
  have ul : aux_sym_2832.aux_decl_215 g 𝔲 ≤ l.1 := by
    obtain ⟨⟨Ω, Φ, f1, f2, aux_sym_2616, aux_sym_9157, aux_sym_3991, aux_sym_2362, -⟩, -⟩ := aux_sym_1247 g r B _ p' (nu p' hp')
    obtain ⟨_, ⟨⟨γ, δ⟩, ⟨i, d⟩, rfl⟩, h⟩ := aux_sym_2187 g r B _ Ω Φ ((fun q : aux_sym_9078.aux_sym_5458 (g + r) × aux_sym_5527 B.D.n => aux_sym_192 q.1 q.2 '' aux_sym_179 l x) ''
      {q | aux_sym_2832.AuxNs3229 q.1 ∧ q.2 ∈ B.D.aux_sym_5807 3}) f1 (f2.isConnected ⟨0, aux_sym_2616⟩) aux_sym_2362 (aux_sym_3991.le.trans (((l1 g r B).2 _ _).2 (nu p' hp')).2.1)
      ((Set.to_countable _).image _) (by
        rintro _ ⟨⟨γ, δ⟩, ⟨i, d⟩, rfl⟩
        obtain ⟨η, -, -, -, t⟩ := (aux_sym_8424 g r B).1 γ i δ d
        obtain ⟨l', -, -, -, t⟩ := t l
        exact ⟨l', _, (t x n).1, (t x n).2.2.1⟩)
      ⟨0, aux_sym_2616, (f1.eventually_mem aux_sym_2616).mono fun w hw => by
        obtain ⟨γ, i, δ, d, z, q, e⟩ := le.1.2 (v1 (aux_sym_2337 (aux_sym_3991.le ⟨w, hw, rfl⟩)))
        exact ⟨_, ⟨(γ, δ), ⟨aux_sym_2832.aux_sym_9218 a.l i, aux_sym_10111 x₀.lv _ h3 d⟩, rfl⟩, z, q, e.symm⟩⟩
    obtain ⟨η, -, -, -, t⟩ := (aux_sym_8424 g r B).1 γ i δ d
    obtain ⟨l', c, -, -, t⟩ := t l
    have h' := (aux_sym_3991.ge.trans h).trans (t x n).2.2.1.le
    obtain ⟨aux_sym_7167, aux_sym_4350, -⟩ := (a.l.fld_256 g r _ _ (t x n).1.1).2.1 p'.1 (h' (((l1 g r B).2 _ _).2 (nu p' hp')).1).1
    have ev := (aux_iff_lem_1812 a (nu p' hp').1 aux_sym_7167).1 fun T u => aux_sym_4350.ge (h' (a := (T, p'.2)) ((aux_lem_8873 a aux_sym_3798 𝒟.symm hp').2 ⟨u, rfl⟩)).1
    refine (aux_sym_2832.aux_lem_4573 a.G a.l (aux_sym_2832.aux_lem_7420 a.l i) (aux_sym_2832.aux_lem_2776 γ c)).2.1 𝔲 fun A hA => ?_
    obtain ⟨S, s1, rfl⟩ := ((a.l.aux_sym_1008 g r).2.2.1 𝔲 A).1 hA
    exact (a.l.fld_256 g r _ _ aux_sym_7167).2.2.2.2 S (ev (aux_sym_2832.N.complex_le_lem_8 a.l 𝒟.symm hp'.1
      ⟨aux_sym_2832.aux_sym_267 (aux_sym_2832.aux_sym_4062 S), Submodule.subset_span ⟨S, s1, by ext; simp [aux_sym_2832.aux_sym_267, aux_sym_2832.aux_sym_4062]⟩, rfl⟩))
  obtain ⟨W', aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ := du W₁ _ v2.1 (int _ _ hV.1 (al l x n ul).1.1) (Set.subset_inter (v2.2.1.trans aux_sym_2778.1.2) le.1.2)
  obtain ⟨W'', aux_sym_7089, -, aux_sym_4226, aux_sym_3940⟩ := du _ _ s₀ (int _ _ w.1.1 aux_sym_8407.1) (Set.subset_inter aux_sym_10936 (v1.trans aux_sym_6691))
  have h_step_40029 : W ⊆ W' := (eq₁ _ _ aux_sym_7089 w.1 (aux_sym_4226.trans Set.inter_subset_left) (by omega)).ge.trans (aux_sym_4226.trans Set.inter_subset_right)
  have d₃ := aux_le_lem_1790 (X := B.X r) (𝓕 := aux_sym_4243 (aux_sym_2838 𝒟.θ θ)) (aux_sym_1043 := aux_sym_10315 M 𝔲) ⟨l, x, n, ul, rfl⟩ (aux_sym_5404.trans Set.inter_subset_right)
  have f1 := (al l x n ul).2
  have f2 := (al l₀ y₀ aux_sym_7014 aux_sym_619).2
  have aux_sym_2616 := (a0 l x n).2
  have aux_sym_9157 := (a0 l₀ y₀ aux_sym_7014).2
  have aux_sym_3991 := (d₁.ge.trans v3).trans d₂
  obtain rfl : W = W' := by_contra fun ne => by
    have := (d₀.ge.trans_lt (w.2.2 W' aux_sym_8407 (h_step_40029.ssubset_of_ne ne) (aux_sym_5404.trans Set.inter_subset_left))).trans_le d₃
    omega
  refine ⟨l, Set.mem_biUnion aux_sym_2778 m, x, n, ul, ?_⟩
  rw [← eq₁ _ _ (al l₀ y₀ aux_sym_7014 aux_sym_619).1 (al l x n ul).1 (z₀.2 ⟨⟨l, x, n, ul, rfl⟩, aux_sym_5404.trans Set.inter_subset_right⟩) (by omega)]
  exact z₀
end AuxNs1671
