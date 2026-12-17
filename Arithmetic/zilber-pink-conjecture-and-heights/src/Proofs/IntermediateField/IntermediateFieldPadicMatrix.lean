import Proofs.IntermediateField.IntermediateFieldPadicPoly3

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs2111.A
open Matrix Complex PadicInt
open aux_sym_7836 (AuxNs5604)

theorem aux_lem_30158 (aux_sym_1818 : primeComplexDef_7) (tor : H.auxDef_11570) (aux_sym_1734 : AuxNs5964.auxDef_13856) (good : AuxNs5964.auxDef_1748) (aux_sym_8331 : primeDef_57) (aux_sym_9226 : auxDef_14146) (aux_sym_8472 : auxDef_5913) (S : aux_sym_10109)
    (cyc : G.primeDef_170 S) (h_step_8809 : aux_sym_4504.primeComplexDef S) (con : auxDef_7877 S) : mvpolyAevalDef_98 S := fun D aux_sym_10991 y k aux_sym_7472 r aux_sym_6612 => by
  obtain ⟨g, c, ζ, z, h_step_8809⟩ := h_step_8809 D aux_sym_10991
  obtain ⟨c', ζ', z', con⟩ := con D aux_sym_10991
  obtain ⟨K', c'', _, c0, cyc⟩ := cyc D aux_sym_10991 g.𝔱 _ ⟨g.aux_sym_7269.1, fun b => (g.aux_sym_7269.2.1 b).trans
    (forall₂_congr fun a _ => by rw [L.aux_eq_lem_10312, neg_eq_zero])⟩
  have le : D.aux_decl_364 D.y₀ ≤ g.𝔱 := sInf_le g.aux_sym_7269.1.2
  have cm : D.aux_sym_3590 D.y₀ := ⟨g.aux_sym_7269.1.1, Submodule.span_eq_bot.2 (by
    rintro _ ⟨a, ha, b, hb, rfl⟩; exact (g.aux_sym_7269.2.1 a).1 (le ha) b (le hb))⟩
  obtain ⟨K₁, -, aux_sym_4889, -, hK₁, -⟩ := tor D _ cm
  obtain ⟨K, _, h_step_55577, h_step_55842⟩ : ∃ K : Top.aux_sym_6424, FiniteDimensional ℚ K ∧ K₁ ≤ K ∧ K' ≤ K := ⟨K₁ ⊔ K', inferInstance, le_sup_left, le_sup_right⟩
  have hK := fun i j => And.imp (@h_step_55577 _) (@h_step_55577 _) (hK₁ i j)
  obtain ⟨k₀, h₀, -⟩ := (good D (S.C D)).2 _ cm
  obtain ⟨N, aux_sym_3759, aux_sym_1573⟩ := (good D (S.C D)).1 k y aux_sym_7472
  haveI := aux_sym_7472.2.1; haveI := h₀.2.1
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {ζ, ζ'}) :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ (rfl | rfl); exacts [z.isIntegral, z'.isIntegral])
  obtain ⟨p, v, nd, one, fx⟩ := aux_sym_1734 (k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'}) _ 1 (r * N * (c + c' + c'' + 2).factorial)
    inferInstance le_rfl (fun _ _ => rfl) (by positivity)
  haveI hp : Fact p.Prime := ⟨v.hp.1⟩
  have aux_sym_7269 : c + c' + c'' + 2 < p := not_le.1 fun h => nd (((Nat.Prime.dvd_factorial hp.out).2 h).mul_left _)
  have aux_sym_7331 : ∀ a ∈ ({ζ, ζ'} : Set ℂ), a ∈ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'} := fun a h =>
    (le_sup_right : _ ≤ k ⊔ k₀ ⊔ K ⊔ _) (IntermediateField.subset_adjoin _ _ h)
  have l1 : k ≤ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'} := le_sup_of_le_left (le_sup_of_le_left le_sup_left)
  have aux_sym_1247 : k₀ ≤ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'} := le_sup_of_le_left (le_sup_of_le_left le_sup_right)
  have aux_sym_2187 : K ≤ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'} := le_sup_of_le_left le_sup_right
  obtain ⟨e, rfl, eg⟩ := h_step_8809 p v (by omega) one.1 (fx _ (aux_sym_7331 _ (.inl rfl)))
  obtain ⟨u, aux_sym_6921, aux_sym_2527⟩ := aux_sym_9226.1 p e.toLoc
  have aux_sym_9569 : aux_sym_4191 u e.w := fun x => by rw [aux_sym_6921]; exact e.aux_sym_3482 x
  have aux_sym_5923 : ∀ a ∈ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'}, a ∈ u.j.range := fun a ha =>
    aux_sym_4391 aux_sym_1818 u (by omega) (by rw [aux_sym_6921]; exact one.2 a ha)
  have aux_sym_2718 : ∀ a ∈ k ⊔ k₀ ⊔ K ⊔ IntermediateField.adjoin ℚ {ζ, ζ'}, a ∈ u.K := fun a ha => by
    obtain ⟨b, rfl⟩ := aux_sym_5923 a ha; exact (u.hj b).1
  obtain ⟨aux_sym_4141, aux_sym_3644⟩ := aux_sym_8331 p D.n (by omega)
  obtain ⟨θ, t, -⟩ := (aux_sym_8472 D (S.C D) p aux_sym_4141 aux_sym_3644).1 u y ⟨aux_sym_7472.1, aux_sym_2718 _ (l1 aux_sym_7472.2.2.1), fun i j => aux_sym_2718 _ (l1 (aux_sym_7472.2.2.2 i j))⟩
  obtain ⟨aux_sym_10320, t₀, -⟩ := (aux_sym_8472 D (S.C D) p aux_sym_4141 aux_sym_3644).1 u _ ⟨h₀.1, aux_sym_2718 _ (aux_sym_1247 h₀.2.2.1), fun i j => aux_sym_2718 _ (aux_sym_1247 (h₀.2.2.2 i j))⟩
  obtain ⟨ε, cyc⟩ : ∃ ε : ℤˣ, ∀ σ ∈ u.G ∅, ∀ (z : ℤ_[p]ˣ) (a : aux_sym_5046 D.n ℤ_[p]), complexDef_562 σ z → aux_sym_7954 (S.C D) σ D.y₀ D.y₀ a → (aux_decl_331 a).map u.j =
      1 + (u.j z.1.1 ^ ε.1 - 1) • D.aux_sym_68 D.y₀ + (u.j z.1.1 ^ (-ε.1) - 1) • D.pm D.y₀ := ⟨-1, fun σ h z a c m => by
    simpa using cyc p u (Nat.not_dvd_of_pos_of_lt c0 (by omega)) (aux_sym_6921 ▸ one.mono (h_step_55842.trans aux_sym_2187)) σ h z a c m⟩
  have e₀ : aux_sym_10320 = (-ε) • I • aux_sym_135 D.y₀ := by
    obtain ⟨-, ρ, mk, aux_sym_5381, a⟩ := t₀
    obtain ⟨p1, p2, aux_sym_838, aux_sym_2364, aux_sym_7726⟩ := aux_sym_3763 h₀.1
    have f := fun σ h => cyc σ h _ _ (aux_lem_20580 σ) (mk σ h)
    have m1 := fun i j => aux_sym_5923 _ (aux_sym_2187 (hK i j).1)
    have aux_sym_1112 := fun i j => aux_sym_5923 _ (aux_sym_2187 (hK i j).2)
    have aux_sym_3055 := wt aux_sym_3644 u aux_sym_5381 _ ε m1 fun σ h => by simp only [f σ h, mul_add, mul_smul_comm, p1, p2, mul_one]; module
    have aux_sym_2416 := wt aux_sym_3644 u aux_sym_5381 _ (-ε) aux_sym_1112 fun σ h => by simp only [f σ h, mul_add, mul_smul_comm, aux_sym_838, aux_sym_2364, mul_one]; module
    have aux_sym_9490 := wt aux_sym_3644 u aux_sym_5381 (1 - D.aux_sym_68 D.y₀ - D.pm D.y₀) 0 (fun i j => sub_mem (sub_mem (by
      rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]) (m1 i j)) (aux_sym_1112 i j)) fun σ h => by
        simp only [f σ h, mul_add, mul_smul_comm, sub_mul, p1, p2, aux_sym_838, aux_sym_2364, mul_one, one_mul, zpow_zero]; module
    apply L.aux_injective_lem_139 (connectedComponentIn_subset _ _ h₀.1)
    rw [← a, Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ, L.aux_sym_8511, L.aux_sym_8511]
    rw [sub_mul, sub_mul, one_mul, aux_sym_3055, aux_sym_2416] at aux_sym_9490
    show _ = _ • I • D.aux_sym_905 D.y₀
    rw [← aux_sym_7726]; push_cast at aux_sym_9490 ⊢
    linear_combination (norm := module) aux_sym_9490
  obtain ⟨-, h, -, ⟨i, ch, -⟩, -⟩ := e.aux_sym_9828.aux_sym_6874.2
  refine ⟨p, hp, u.j, θ, -ε, fun d => nd ((d.mul_right _).mul_right _), fun Q q => ?_, fun k' Q f v => ?_⟩
  · rw [← e₀]
    exact con p u e.w aux_sym_4141 Q _ y aux_sym_10320 θ (by omega) (by rw [aux_sym_6921]; exact one.1) (aux_sym_5923 _ (aux_sym_7331 _ (.inr rfl))) aux_sym_9569 aux_sym_3644 q ⟨i, ch⟩
      (aux_sym_7285 aux_sym_9569 (by rw [aux_sym_6921]; exact aux_sym_1573 p _ (fun d => nd ((d.mul_left _).mul_right _)) ⟨one.1, fun a h => one.2 a (l1 h)⟩)) t₀ t
  · obtain ⟨-, ρ, mk, aux_sym_5381, a⟩ := t
    obtain ⟨x, x1, aux_sym_9368⟩ := aux_sym_4504.aux_lem_10096 k'
    have s : u.G {x} ⊆ u.G ∅ := fun σ h => ⟨h.1, h.2.1, fun _ h => absurd h (Finset.notMem_empty _)⟩
    rw [← a]
    exact aux_sym_3644.loc u {x} ρ Q ⟨aux_sym_299 u x1, aux_sym_5381.2.1, fun σ h τ h' => aux_sym_5381.2.2.1 σ (s h) τ (s h'), fun η h =>
      let ⟨b, aux_sym_8407, aux_sym_6691⟩ := aux_sym_5381.2.2.2 η h; ⟨b, aux_sym_8407, fun σ h => aux_sym_6691 σ (s h)⟩⟩
      fun σ h => v σ _ (aux_sym_9368 σ (h.2.2 x (Finset.mem_singleton_self _))) (mk σ (s h))

end aux_sym_6671.AuxNs2111.A
