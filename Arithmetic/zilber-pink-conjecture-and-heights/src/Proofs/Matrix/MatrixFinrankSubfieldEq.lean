import Proofs.Matrix.MatrixSubmoduleFinset5
import Proofs.MvPolynomial.MvpolyMatrixFinrankIff4

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.aux_sym_305
open Matrix aux_sym_6671 AuxNs1671 Set Module
open AuxNs1671.AuxNs6218 hiding up
open aux_sym_9078 (aux_sym_5591)
open aux_sym_9078.F (aux_sym_4243 AuxNs400 AuxStruct322 aux_decl_367)
open aux_sym_2832.aux_sym_220 (aux_sym_840 aux_lem_14402)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n g r M : ℕ} {D : aux_sym_2482 n} {μ₀ : aux_sym_3583 n ℂ} {B : AuxNs6218 g} {𝔲 : aux_sym_2832.Sub r} {Γ : Subgroup (aux_sym_5527 n)}

theorem aux_sym_2835 {A : Type} {X : Set A} {𝓕 𝓖 : Set (A → ℂ)} (e : aux_sym_9078.F.aux_sym_223 X 𝓕 = aux_sym_9078.F.aux_sym_223 X 𝓖) :
    aux_sym_9078.F.auxDef_14139 X 𝓕 = aux_sym_9078.F.auxDef_14139 X 𝓖 ∧ aux_sym_9078.F.dim X 𝓕 = aux_sym_9078.F.dim X 𝓖 ∧ (AuxStruct322 X 𝓖 → AuxStruct322 X 𝓕) := by
  have e1 : aux_sym_9078.F.auxDef_14139 X 𝓕 = aux_sym_9078.F.auxDef_14139 X 𝓖 := by unfold aux_sym_9078.F.auxDef_14139; rw [e]
  have e2 : aux_sym_9078.F.aux_decl_20 X 𝓕 = aux_sym_9078.F.aux_decl_20 X 𝓖 := by unfold aux_sym_9078.F.aux_decl_20; rw [e1]
  exact ⟨e1, by unfold aux_sym_9078.F.dim; rw [e2], fun n => ⟨by rw [e]; exact n.empty, by rw [e]; exact n.union, by rw [e]; exact n.wf,
    by rw [e2]; exact n.bdd⟩⟩
theorem aux_sym_10402 (e : AuxNs79 D μ₀ r B 𝔲) : ∀ μ ∈ AuxNs1671.aux_sym_94 D μ₀, e.σ μ ∈ B.X r := fun μ u => ((e.pt μ _).1 ⟨u, rfl⟩).1
theorem aux_sym_5862 : AuxNs1671.aux_sym_108 D μ₀ ⊤ = AuxNs1671.aux_sym_94 D μ₀ := sep_eq_self_iff_mem_true.2 fun _ _ => aux_sym_6671.L.aux_sym_4674.2 fun _ => trivial
theorem aux_sym_110 (aux_sym_6886 : auxDef_8653) (p : μ₀ ∈ AuxNs1671.aux_sym_8060 D) (e : AuxNs79 D μ₀ r B 𝔲) (gp : e.subgroupDef_3 M Γ) {κ : Type} [Fintype κ] {θ : B.P r → κ → ℂ} {𝒯}
    (aux_sym_5355 : AuxNs400 (B.X r) θ 𝒯) (par : ∀ x ∈ B.X r, ∀ z ∈ B.X r, aux_sym_5591 (θ x) (θ z) ↔ z ∈ AuxNs6218.aux_sym_1032 M (aux_sym_179 (aux_sym_2832.aux_decl_215 g 𝔲, ⊥) x))
    (sf : ∀ x ∈ B.X r, x ∈ aux_sym_179 (aux_sym_2832.aux_decl_215 g 𝔲, ⊥) x) (cS : aux_sym_9078.F.aux_sym_223 (B.X r) (aux_sym_4243 θ) (AuxNs6218.aux_sym_1032 M (e.σ '' AuxNs1671.aux_sym_94 D μ₀)))
    (aux_sym_1796 : ∀ W, aux_sym_9078.F.aux_sym_223 (AuxNs1671.aux_sym_94 D μ₀) (aux_sym_4243 fun μ => θ (e.σ μ)) W → aux_sym_9078.F.aux_sym_223 (AuxNs1671.aux_sym_94 D μ₀) (aux_sym_4913 D μ₀) W)
    (aux_sym_1389 : ∀ W, aux_sym_9078.F.aux_sym_223 (AuxNs1671.aux_sym_94 D μ₀) (AuxNs1671.aux_sym_4531 D μ₀ Γ) W → aux_sym_9078.F.aux_sym_223 (AuxNs1671.aux_sym_94 D μ₀) (aux_sym_4243 fun μ => θ (e.σ μ)) W) :
    AuxNs400 (AuxNs1671.aux_sym_94 D μ₀) (fun μ => θ (e.σ μ)) 𝒯 ∧
      aux_sym_9078.F.aux_sym_223 (AuxNs1671.aux_sym_94 D μ₀) (AuxNs1671.aux_sym_4531 D μ₀ Γ) = aux_sym_9078.F.aux_sym_223 (AuxNs1671.aux_sym_94 D μ₀) (aux_sym_4243 fun μ => θ (e.σ μ)) := by
  have m := aux_sym_10402 e
  have hl := (((aux_sym_6886 _ D μ₀ p Γ gp.1).1 (AuxNs1671.aux_sym_94 D μ₀)).1 ⟨∅, empty_subset _, by simp⟩).2
  refine ⟨⟨fun μ u => aux_sym_5355.ne _ (m μ u), fun μ u => aux_sym_5355.aux_sym_4076 _ (m μ u), fun x x0 x1 aux_sym_9368 => ?_⟩, funext fun W => propext ⟨aux_sym_1389 W, fun c =>
    ((aux_sym_6886 _ D μ₀ p Γ gp.1).1 W).2 ⟨aux_sym_1796 W c, Subset.antisymm (fun y ⟨x, u, q⟩ =>
      have v := hl.le ⟨x, aux_sym_840 c u, q⟩
      (aux_lem_14402 c (aux_sym_840 c u) v ((par _ (m x (aux_sym_840 c u)) _ (m y v)).2 ((gp.2.2 x (aux_sym_840 c u) y v).2.2 q))).2 u)
        fun x u => ⟨x, u, AuxStruct23.aux_sym_1001 x⟩⟩⟩⟩
  obtain ⟨τ, t, s, s0, rfl⟩ := aux_sym_5355.image x x0 x1 fun k P h z => aux_sym_9368 k P h fun μ u => z _ (m μ u)
  obtain ⟨T, T1, aux_sym_1183⟩ := cS
  have o : τ ∈ AuxNs6218.aux_sym_1032 M (e.σ '' AuxNs1671.aux_sym_94 D μ₀) := aux_sym_1183.ge ⟨t, fun f v => by
    obtain ⟨k, P, h, -, rfl⟩ := T1 v
    have := aux_sym_9368 k P h fun μ u => (aux_sym_1183.le (aux_mem_lem_2483 ⟨μ, u, rfl⟩)).2 _ v
    rwa [aux_sym_2832.aux_lem_5346 h, mul_eq_zero, or_iff_right (pow_ne_zero _ s0)] at this⟩
  obtain ⟨γ, b, δ, b', _, ⟨μ, u, rfl⟩, q⟩ := o
  obtain ⟨s', h_step_51066, e'⟩ := (par _ (m μ u) _ t).2 ⟨γ, b, δ, b', _, sf _ (m μ u), q⟩
  exact ⟨μ, u, s * s', mul_ne_zero s0 h_step_51066, by rw [e', mul_smul]⟩
theorem aux_sym_6727 : aux_sym_2832.aux_sym_7288.aux_sym_9860 (⊥ : aux_sym_2832.Sub r) := fun S u => by rw [show S = 0 from u]; exact isSymm_zero
def auxDef_3464 (a : AuxStruct182) (e : AuxNs79 D μ₀ r B 𝔲) : AuxNs79 D.aux_decl_417 μ₀ r B ⊥ :=
  ⟨e.ρ, e.α, e.σ, ⟨aux_sym_6727, fun _ => ⟨fun h => ⟨0, zero_mem _, ((LieSubalgebra.mem_bot _).1 (aux_le_lem_1857 a ⊥ h)).trans (map_zero _).symm⟩,
    fun ⟨x, u, h⟩ => by rw [h, show x = 0 from u, map_zero]; exact zero_mem _⟩⟩, e.aux_sym_1028, e.inj, e.pt, e.col, e.aux_sym_5846⟩
theorem aux_sym_8219 (a : AuxStruct182) (aux_sym_3798 : auxDef_4049) {x z : B.P r} (hp : x ∈ B.X r) (v : z ∈ aux_sym_179 (aux_sym_2832.aux_decl_215 g (⊥ : aux_sym_2832.Sub r), ⊥) x) : z = x := by
  obtain ⟨v1, v2⟩ := (aux_lem_8873 a aux_sym_3798 aux_sym_6727 hp).1 v
  obtain ⟨S, s1, s2⟩ := (((a.l.fld_1691 g r).2.2 _ hp.1).2.2.2.2.2 _ aux_sym_6727).2.2.2.le v1
  have : S = 0 := by simpa [aux_sym_2832.aux_sym_9204] using s1
  exact Prod.ext (by rw [s2, this]; simp [aux_sym_2832.aux_sym_161]) v2

theorem aux_sym_3462 (a : AuxStruct182) (aux_sym_3798 : auxDef_4049) (aux_sym_10261 : auxDef_369) (l1 : finrankDef_40) (emb : auxDef_6233) (h_step_21256 : AuxNs3028) (aux_sym_6886 : auxDef_8653) (grp : auxDef_14198) (aux_sym_1796 : auxDef_8021) (aux_sym_1389 : auxDef_11117)
    (mod : auxDef_4306) (alg : auxDef_11638) (aux_sym_10135 : finrankSubfieldComplexDef) (p : μ₀ ∈ AuxNs1671.aux_sym_8060 D) : ∃ Γ₀, AuxNs1671.AuxNs326 D μ₀ Γ₀ ∧
      AuxStruct322 (AuxNs1671.aux_sym_94 D μ₀) (AuxNs1671.aux_sym_4531 D μ₀ Γ₀) ∧ AuxStruct322 (AuxNs1671.aux_sym_94 D μ₀) (AuxNs1671.aux_sym_4531 D.aux_decl_417 μ₀ Γ₀) ∧ ∃ c, ∀ W,
        aux_sym_9078.F.aux_sym_223 (AuxNs1671.aux_sym_94 D μ₀) (AuxNs1671.aux_sym_4531 D μ₀ Γ₀) W → aux_sym_9078.F.auxDef_14139 (AuxNs1671.aux_sym_94 D μ₀) (AuxNs1671.aux_sym_4531 D.aux_decl_417 μ₀ Γ₀) W →
          aux_sym_9078.F.dim (AuxNs1671.aux_sym_94 D μ₀) (AuxNs1671.aux_sym_4531 D.aux_decl_417 μ₀ Γ₀) W = aux_sym_9078.F.dim (AuxNs1671.aux_sym_94 D μ₀) (AuxNs1671.aux_sym_4531 D μ₀ Γ₀) W + c := by
  classical
  obtain ⟨g, r, B, 𝔲, ⟨e⟩⟩ := emb n D μ₀ p
  obtain ⟨M, M0, h⟩ := AuxStruct23.aux_sym_5807 (AuxStruct23.aux_sym_5807 (AuxStruct23.aux_sym_5807 (aux_sym_10135 g) (grp n D μ₀ p g r B 𝔲 e)) (AuxStruct23.aux_sym_5807 (aux_sym_1796 g) (aux_sym_1389 g)))
    (AuxStruct23.aux_sym_5807 (AuxStruct23.aux_sym_5807 (mod g) (alg g)) (a.b.fld_2600 g))
  have aux_sym_9946 := dvd_mul_right 3 M
  obtain ⟨⟨⟨aux_sym_10135, Γ₀, gp⟩, aux_sym_1796, aux_sym_1389⟩, ⟨mod, alg⟩, mu⟩ := h _ (mul_pos three_pos M0) (dvd_mul_left M 3)
  obtain ⟨_, θ, 𝒯, bs⟩ := aux_sym_10261 B.D _ (mul_pos three_pos M0) aux_sym_9946
  obtain ⟨l1, aux_sym_1247⟩ := l1 g r B
  have sf := fun 𝔲 y x h => ((aux_sym_1247 _ _).2 (l1 𝔲 y x h).2.1).1
  have K : ∀ (D : aux_sym_2482 n) 𝔲 (e : AuxNs79 D μ₀ r B 𝔲) (𝒟 : aux_sym_2832.AuxNs462 g r (3 * M) 𝔲), μ₀ ∈ AuxNs1671.aux_sym_8060 D → e.subgroupDef_3 (3 * M) Γ₀ →
      ((∃ 𝒯, AuxNs400 (AuxNs1671.aux_sym_94 D μ₀) (fun μ => aux_sym_2838 𝒟.θ θ (e.σ μ)) 𝒯) ∧
        aux_sym_9078.F.aux_sym_223 (AuxNs1671.aux_sym_94 D μ₀) (AuxNs1671.aux_sym_4531 D μ₀ Γ₀) = aux_sym_9078.F.aux_sym_223 (AuxNs1671.aux_sym_94 D μ₀) (aux_sym_4243 fun μ => aux_sym_2838 𝒟.θ θ (e.σ μ))) ∧
      ∀ μ ∈ AuxNs1671.aux_sym_94 D μ₀, aux_sym_179 (aux_sym_2832.aux_decl_215 g 𝔲, ⊥) (e.σ μ) ⊆ e.σ '' AuxNs1671.aux_sym_94 D μ₀ := fun D 𝔲 e 𝒟 p gp => by
    obtain ⟨⟨h_step_53088, aux_sym_5355⟩, par⟩ := mod r 𝔲 𝒟 aux_sym_9946 B _ _ _ bs
    have d3 := (h_step_21256 n D μ₀ p g r B 𝔲 e).2.2.1 ⊤ fun _ _ _ _ => trivial
    rw [aux_sym_5862] at d3
    obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := d3 μ₀ (mem_connectedComponentIn p)
    have cS := (alg r 𝔲 𝒟 aux_sym_9946 B _ _ _ bs _ _ ((aux_sym_1247 _ _).1 aux_sym_5336).1 (aux_sym_5555 le_top)).1.1
    rw [aux_sym_3657] at cS
    obtain ⟨aux_sym_1323, aux_sym_1492⟩ := aux_sym_110 aux_sym_6886 p e gp aux_sym_5355 par (sf 𝔲 e.aux_sym_4960.1) cS (aux_sym_1796 r 𝔲 𝒟 aux_sym_9946 B _ _ _ bs n D μ₀ e Γ₀ p gp)
      (aux_sym_1389 r 𝔲 𝒟 aux_sym_9946 B _ _ _ bs n D μ₀ e Γ₀ p gp)
    refine ⟨⟨⟨_, aux_sym_1323⟩, aux_sym_1492⟩, fun μ u => ?_⟩
    obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := d3 μ u
    have := (((aux_sym_1247 _ _).2 (l1 𝔲 e.aux_sym_4960.1 _ (aux_sym_10402 e μ u)).2.1).2.2.2 _ ((aux_sym_1247 _ _).1 aux_sym_5336).1).2.1
    rw [inf_eq_left.2 (show (aux_sym_2832.aux_decl_215 g 𝔲, ⊥) ≤ e.aux_sym_6587 ⊤ from ⟨aux_sym_5555 le_top, bot_le⟩)] at this
    exact this.le.trans (inter_subset_right.trans aux_sym_3657.le)
  have m := aux_sym_10402 e
  obtain ⟨𝒟⟩ := mu r 𝔲 e.aux_sym_4960.1
  obtain ⟨h_step_40998⟩ := mu r ⊥ aux_sym_6727
  obtain ⟨⟨⟨h_step_4764, m₁⟩, e₁⟩, w₁⟩ := K D 𝔲 e 𝒟 p gp
  obtain ⟨⟨⟨h_step_43110, m₀⟩, e₀⟩, -⟩ := K D.aux_decl_417 ⊥ (auxDef_3464 a e) h_step_40998 p ⟨gp.1, gp.2.1, fun μ u μ' u' => ⟨(gp.2.2 μ u μ' u').1,
    (Eq.to_iff (congrArg (fun Z => e.σ μ' ∈ AuxNs6218.aux_sym_1032 (3 * M) Z) (eq_singleton_iff_unique_mem.2
      ⟨sf ⊥ aux_sym_6727 _ (m μ u), fun z v => aux_sym_8219 a aux_sym_3798 (m μ u) v⟩))).trans (gp.2.2 μ u μ' u').1⟩⟩
  change AuxNs400 (AuxNs1671.aux_sym_94 D μ₀) (fun μ => aux_sym_2838 h_step_40998.θ θ (e.σ μ)) h_step_43110 at m₀
  change aux_sym_9078.F.aux_sym_223 (AuxNs1671.aux_sym_94 D μ₀) (AuxNs1671.aux_sym_4531 D.aux_decl_417 μ₀ Γ₀) = aux_sym_9078.F.aux_sym_223 (AuxNs1671.aux_sym_94 D μ₀) (aux_sym_4243 fun μ => aux_sym_2838 h_step_40998.θ θ (e.σ μ)) at e₀
  refine ⟨Γ₀, gp.1, (aux_sym_2835 e₁).2.2 (a.G.f.fld_1818 _ _ _ _ _ m₁).1, (aux_sym_2835 e₀).2.2 (a.G.f.fld_1818 _ _ _ _ _ m₀).1, finrank ℚ 𝔲, fun W c w => ?_⟩
  have hl := (((aux_sym_6886 _ D μ₀ p Γ₀ gp.1).1 W).1 c).2
  rw [(aux_sym_2835 e₀).1] at w
  rw [e₁] at c
  rw [(aux_sym_2835 e₀).2.1, (aux_sym_2835 e₁).2.1]
  obtain ⟨t₀, g₀⟩ := aux_lem_15671 a.G a.k m₀
  obtain ⟨t₁, g₁⟩ := aux_lem_15671 a.G a.k m₁
  obtain ⟨s, c'⟩ := ((a.G.f.fld_560 _ _ _ _).1 W c).1
  obtain ⟨_, _, K, -, aux_sym_5555, aux_sym_3657, -, -, aux_sym_7150⟩ := aux_sym_2832.subfield_complex_mem_of_finset_lem_2 (s ∪ (t₀ ∪ t₁))
  simp only [Finset.coe_union, Set.union_subset_iff] at aux_sym_7150
  obtain ⟨q, aux_sym_1323, aux_sym_1492⟩ := (a.G.f.fld_1557 _ _ _ _ _ m₀).1 W K w (Set.countable_coe_iff.1 aux_sym_3657)
  have hq := (aux_sym_1492 aux_sym_1323).1
  obtain ⟨aux_sym_4884, aux_sym_6486⟩ := (aux_sym_10135 r 𝔲 𝒟 aux_sym_9946 B _ _ _ bs).2.1 K
  obtain ⟨aux_sym_10036, aux_sym_3210⟩ := (aux_sym_10135 r ⊥ h_step_40998 aux_sym_9946 B _ _ _ bs).2.1 K
  have lo : ∀ {κ : Type} (Θ : B.P r → κ → ℂ), ∀ μ ∈ AuxNs1671.aux_sym_94 D μ₀,
      μ ∈ aux_decl_367 (AuxNs1671.aux_sym_94 D μ₀) (fun μ => Θ (e.σ μ)) K q ↔ e.σ μ ∈ aux_decl_367 (B.X r) Θ K (e.σ q) := fun Θ μ u =>
    ⟨fun h => ⟨m μ u, by rintro _ ⟨k, P, p1, p2, rfl⟩ z; exact h.2 _ ⟨k, P, p1, p2, rfl⟩ z⟩,
      fun h => ⟨u, by rintro _ ⟨k, P, p1, p2, rfl⟩ z; exact h.2 _ ⟨k, P, p1, p2, rfl⟩ z⟩⟩
  have i0 := aux_sym_2832.aux_lem_18486 ((aux_sym_10036 _).2 ⟨aux_sym_2832.aux_lem_14958 _ _ _ (e.σ q), fun x u z v => (aux_sym_8219 a aux_sym_3798 u.1 v).symm ▸ u⟩) (aux_sym_2832.mem_of_complex_lem_189 _ _ (m q hq))
  have aux_sym_7635 := aux_sym_2832.aux_lem_18486 ((aux_sym_4884 _).1 (aux_sym_2832.aux_lem_14958 _ _ _ (e.σ q))).1 (aux_sym_2832.mem_of_complex_lem_189 _ _ (m q hq))
  have j : aux_decl_367 (AuxNs1671.aux_sym_94 D μ₀) (fun μ => aux_sym_2838 h_step_40998.θ θ (e.σ μ)) K q ⊆ aux_decl_367 (AuxNs1671.aux_sym_94 D μ₀) (fun μ => aux_sym_2838 𝒟.θ θ (e.σ μ)) K q :=
    fun μ u => (lo _ μ u.1).2 (aux_sym_7635 (i0 ((lo _ μ u.1).1 u)))
  have j' := aux_sym_2832.aux_lem_18486 (aux_sym_2832.of_complex_lem_416 (Subfield.closure_le.2 aux_sym_7150.1) c') aux_sym_1323
  have r1 := (aux_sym_6486 _ (m q hq)).2.2 fun z v => by
    obtain ⟨μ, u, rfl⟩ := w₁ q hq v
    exact i0 ((lo _ μ u).1 (aux_sym_1492 (hl.le ⟨q, aux_sym_1323, (gp.2.2 q hq μ u).2.1 (aux_mem_lem_2483 v)⟩)))
  have aux_sym_6612 := aux_sym_3210 _ (m q hq)
  have d0 := (g₀ K aux_sym_5555 aux_sym_7150.2.1 q hq).2
  have d1 := (g₁ K aux_sym_5555 aux_sym_7150.2.2 q hq).2
  rw [← aux_sym_1492.antisymm (j.trans j')] at d0
  rw [← (aux_sym_1492.trans j).antisymm j'] at d1
  rw [finrank_bot, add_zero] at aux_sym_6612
  exact d0.trans ((aux_sym_6612.1.antisymm aux_sym_6612.2.1).trans (r1.trans (congrArg (· + _) d1.symm)))

end AuxNs5875.aux_sym_305
