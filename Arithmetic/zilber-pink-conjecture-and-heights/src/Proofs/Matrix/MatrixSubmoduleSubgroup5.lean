import Proofs.MvPolynomial.MvpolyPolyMatrixEq70
set_option autoImplicit false
namespace AuxNs383.aux_sym_5238
open Matrix Set AuxNs383.AuxNs4960 AuxNs383.aux_sym_5538 AuxNs383.aux_sym_2533
open aux_sym_9078 (aux_sym_3628 AuxNs196 Lie aux_sym_108 aux_sym_5808 aux_sym_472 aux_sym_5355 aux_decl_364 aux_sym_1032 complexDef_327)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem aux_lem_18295 (g : ℕ) : Countable (Lie g) := by
  have : Countable (AuxNs196 g ℚ) := inferInstanceAs (Countable (Fin g ⊕ Fin g → Fin g ⊕ Fin g → ℚ))
  have : Countable (Submodule ℚ (AuxNs196 g ℚ)) := Function.Surjective.countable
    (f := fun s : Finset (AuxNs196 g ℚ) => Submodule.span ℚ (s : Set (AuxNs196 g ℚ))) fun U => IsNoetherian.noetherian U
  exact LieSubalgebra.toSubmodule_injective.countable

theorem aux_sym_4494 (o : Top.aux_sym_4831) (hF : aux_sym_9078.mvpolyIdealComplexDef_48) (H : AuxNs1785.aux_sym_10496) (mod : aux_sym_9078.auxDef_229) (p2 : aux_sym_9078.F.aux_sym_3199) (del : AuxNs2791) (cl : aux_sym_5538) (dom : AuxNs3028)
    (main : AuxNs305) (g : ℕ) (𝔥 : Lie g) (G : Type) [Group G] (a : G → aux_sym_3628 g → aux_sym_3628 g) (j : G → aux_sym_3628 g → ℂ) (w : ℕ)
    (d : aux_sym_2482 𝔥 a j w) (Λ : Subgroup G) (fin : Λ.FiniteIndex) : aux_sym_9078.F.AuxStruct322 (aux_sym_108 𝔥) (aux_sym_4531 𝔥 a j w Λ) ∧
    ∀ τ ∈ aux_sym_108 𝔥, AuxNs6434 (aux_sym_108 𝔥) (aux_sym_4531 𝔥 a j w Λ) (AuxNs5216 𝔥 a Λ) (fun p q => ∃ γ ∈ Λ, q = a γ p) (aux_sym_5355 𝔥 τ) := by
  obtain ⟨M, m0, hM⟩ := (o.zp g).aux_decl_400 (Top.aux_sym_4392 o.l1 o.aux_sym_1247 del d)
  obtain ⟨⟨𝒯, l, hN, hS, -⟩, hs⟩ := hM M m0 dvd_rfl
  obtain ⟨G₀, st⟩ := hs 𝒯 l
  obtain ⟨Λ₀, le, Δ, P⟩ := aux_sym_357 st fin
  have zp := fun τ t => main g 𝔥 G a j w d τ t _ ((((o.l1 g).1 τ t.1).2.2.2.2 _).2 rfl)
  obtain ⟨τ₀, t₀⟩ := d.ne
  have inv := (o.a2 g M 𝒯 l).2.2.2.2.2.1
  obtain ⟨aux_sym_7769, aux_sym_10007⟩ := aux_decl_44 (D := aux_sym_108 𝔥) (S := aux_sym_1032 (aux_sym_472 g M) (aux_sym_108 𝔥)) (𝓕' := aux_sym_4531 𝔥 a j w ⊤) o.n1 hN
    (of_complex_finset_lem_10 p2 (mod g M 𝒯 l)) (hS.1 _ ⟨𝔥, d.ne, rfl⟩).1 (fun x u => ⟨1, one_mem _, x, u, aux_sym_324.symm⟩)
    (fun _ ⟨s, u, y, v, e⟩ => ⟨y, v, fun Z z => ⟨fun b => (inv Z z).subset ⟨s⁻¹, inv_mem u, _, b, by
      rw [e, aux_sym_2533.aux_eq_lem_11418 _ v.1]⟩, fun b => (inv Z z).subset ⟨s, u, y, b, e⟩⟩⟩)
    aux_lem_22276 aux_lem_10443 fun W h => ((cl g 𝔥 G a j w G₀ M 𝒯 st ⊤ le_top W).1 h).1
  have c := AuxNs334 d P.aux_sym_9307 P.fin
  have n := c.aux_sym_3806 aux_sym_7769 (zp τ₀ t₀).1.2.2.2.1.bddAbove
  have := aux_lem_18295 g
  have aux_sym_7098 : aux_sym_9078.F.auxDef_10868 (aux_sym_108 𝔥) (aux_sym_4531 𝔥 a j w Λ₀) (AuxNs5216 𝔥 a Λ₀) := aux_sym_218 (c.gen o.n1 n aux_sym_10007)
    ((countable_range fun 𝔨 : Lie g => aux_decl_279 a Λ₀ (aux_sym_108 𝔨)).mono fun _ h => h.imp fun _ e => e.2.2.symm) (by
      rintro _ ⟨𝔨, aux_sym_5336, ⟨x, aux_sym_5555⟩, rfl⟩
      obtain ⟨h_step_22272, aux_sym_8407, aux_sym_6691⟩ := (o.aux_sym_9088 g x).1 𝔨 aux_sym_5555
      obtain ⟨aux_sym_5404, aux_sym_9087, -⟩ := (o.aux_sym_9088 g x).2.1 h_step_22272 aux_sym_8407
      have aux_sym_7089 := Top.aux_lem_11839 aux_sym_5336
      rw [← aux_sym_6691, aux_sym_9087] at aux_sym_7089 ⊢
      exact aux_sym_6591 hF H st P aux_sym_5404 aux_sym_7089) fun p u => by
      obtain ⟨m1, aux_sym_1112⟩ := (o.aux_sym_3490 g).2.2.2.2 p u.1
      have aux_sym_9946 : ∀ 𝔨 : Lie g, p ∈ aux_sym_108 𝔨 → aux_decl_364 p ≤ 𝔨 := fun 𝔨 ⟨_, Y, v, y⟩ =>
        aux_sym_1112 𝔨 ((((o.l1 g).1 p u.1).2.2.2.2 Y).1 y ▸ v)
      have aux_sym_3185 := (((o.aux_sym_9088 g p).2.1 _ m1).2.2.2.1 p).2 m1
      refine ⟨aux_decl_279 a Λ₀ (aux_sym_108 (aux_decl_364 p)), ⟨⟨_, aux_sym_9946 𝔥 u, ⟨p, aux_sym_3185⟩, rfl⟩, 1, one_mem _, p, aux_sym_3185, (d.mul p u).1.symm⟩, ?_⟩
      rintro _ ⟨⟨𝔨, aux_sym_5336, -, rfl⟩, γ, v, x, t, e⟩ _ ⟨δ, v', y, t', rfl⟩
      obtain ⟨h_step_22272, -, b⟩ := dom g 𝔥 G a j w d γ 𝔨 aux_sym_5336
      obtain ⟨z, t'', rfl⟩ := b.ge (Top.aux_lem_11839 (aux_sym_9946 h_step_22272 (b.le ⟨x, t, e.symm⟩)) t')
      exact ⟨δ * γ, mul_mem v' v, z, t'', (aux_lem_16729 d _ _ (Top.aux_lem_11839 aux_sym_5336 t'')).symm⟩
  have op := c.opt o.n1 n (fun S h γ _ => aux_lem_29841 d dom P.aux_sym_9307 h γ) (aux_lem_31090 d le_top) aux_sym_7098 (zp τ₀ t₀).2.1
  obtain ⟨aux_sym_1323, aux_sym_1492, aux_sym_4257, aux_sym_9620, aux_sym_4065⟩ := o.q _ G a Λ (aux_sym_108 𝔥) (aux_sym_4531 𝔥 a j w Λ₀) (aux_sym_4531 𝔥 a j w Λ) _ (AuxNs5216 𝔥 a Λ) n
    (of_subgroup_lem_24 d Λ) (fun W h => ⟨(c.aux_sym_6762 W h).1.subset fun _ ⟨γ, _, e⟩ => ⟨γ, trivial, e⟩, fun γ _ => c.mv W h γ⟩)
    (aux_lem_25990 d P.aux_sym_9307 P.fin le) (fun S h γ _ => aux_lem_29841 d dom P.aux_sym_9307 h γ) (aux_lem_31090 d le) aux_sym_7098
  have hu : ∀ W, aux_decl_443 (fun p q => ∃ γ ∈ Λ, q = a γ p) W = aux_decl_279 a Λ W := fun W => Set.ext fun _ =>
    ⟨fun ⟨x, u, γ, v, e⟩ => ⟨γ, v, x, u, e⟩, fun ⟨γ, v, x, u, e⟩ => ⟨x, u, γ, v, e⟩⟩
  refine ⟨aux_sym_1323, fun τ t => ⟨⟨fun x u => ?_, fun W h => (hu W).trans ((aux_lem_25990 d P.aux_sym_9307 P.fin le W).1 h).2, aux_sym_9620.1, ?_, aux_sym_9620.2⟩,
    aux_sym_4065 op, o.aux_sym_6544 _ _ _ _ aux_sym_1323 aux_sym_9620 (aux_sym_4065 op)⟩⟩
  · obtain ⟨aux_sym_8407, aux_sym_6691, -⟩ := (o.aux_sym_9088 g x).2.2.2 u.1
    have s := singleton_subset_iff.2 u
    rw [hu, ← aux_lem_10835 d le s, ← aux_sym_6691]
    exact aux_sym_1492 _ (aux_sym_6591 hF H st P aux_sym_8407 (aux_sym_6691.le.trans s))
  · rw [show aux_decl_20 _ _ _ = _ from aux_sym_4257.trans
      (aux_eq_lem_3999 c.cl o.n1 n c.act c.aux_sym_6762 (aux_subset_lem_46 c.act subset_rfl)).symm]
    exact (zp τ t).1.2.2.2.1

end AuxNs383.aux_sym_5238
