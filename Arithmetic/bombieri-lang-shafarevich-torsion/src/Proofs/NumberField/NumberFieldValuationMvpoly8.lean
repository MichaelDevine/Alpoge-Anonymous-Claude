import Proofs.NumberField.NumberFieldMvpolySubmoduleEq3
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuationIff2
set_option autoImplicit false

namespace aux_sym_7646.C
open MvPolynomial hiding funext
open NumberField IsDedekindDomain aux_sym_4033 Module aux_sym_7646.B
open AuxNs1971 in
theorem aux_lem_8290 : AuxStruct259 → numberFieldFinrankIdealDef_15 := by
  classical
  intro o
  have k := o.toAuxStruct3.toAuxStruct206.toAuxStruct246
  obtain ⟨aux_sym_7622, aux_sym_10316, aux_sym_3555⟩ := o.fld_1881
  obtain ⟨cf, c₁, g1⟩ := o.fld_2451
  have ad := fun f g a b => ((o.fld_1204 f g).2 a b).1
  have cp := ad _ _ c₁ (ad _ _ aux_sym_10316 ((o.fld_1204 _ _).2 (Computable.const 2) ((o.fld_1204 _ _).2 (ad _ _ aux_sym_10316 (Computable.const 1)) Computable.id).2.2.1).2.1)
  obtain ⟨C, aux_sym_6769, hC⟩ : ∃ C : ℕ → ℕ, Computable C ∧ ∀ σ, cf σ + (aux_sym_7622 σ + 2 * (aux_sym_7622 σ + 1) ^ σ) = C σ := ⟨_, cp, fun _ => rfl⟩
  refine ⟨C, aux_sym_6769, fun σ N n d K _ _ S I hσ hI => ?_⟩
  obtain ⟨aux_sym_10448, cut, gt, red⟩ := hI
  obtain ⟨aux_sym_6630, aux_sym_3555⟩ := aux_sym_3555 σ
  replace g1 := g1 σ N (le_self_add.trans hσ) K
  replace hC := hC σ
  generalize aux_sym_7622 σ = D at aux_sym_6630 aux_sym_3555 hC
  generalize cf σ = c at g1 hC
  generalize C σ = c' at hC ⊢
  have aux_sym_9569 := Nat.pow_le_pow_right D.succ_pos (le_self_add.trans hσ)
  obtain ⟨-, D1, -⟩ := AuxNs6148.aux_sym_2804 S
  obtain ⟨aux_sym_7635, aux_sym_4725⟩ := o.aux_sym_10284.2 K
  have m₀ : AuxNs6188 n d 0 0 I := ⟨cut, aux_sym_10448.integral, 0, fun _ _ => 1, fun _ _ => by simpa using isHomogeneous_one _ _, fun k _ φ x a b =>
    (aux_sym_10448.smooth k φ x a b).elim fun w h => ⟨w, 1, h.1, h.2, one_ne_zero, fun _ _ => by simp⟩⟩
  have m₁ := ((o.aux_sym_8186 N n K I).1 d 0 0 m₀).2.2 D ((le_add_self.trans hσ).trans aux_sym_6630)
  obtain ⟨q, F, hF⟩ := aux_sym_425 I D
  have a := fun j => (hF _).1 (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨T, hT⟩ := aux_sym_1704 k a (alg_hom_eq_lem_29 k o.aux_sym_9916 m₁ a fun f p => aux_sym_4680 ((hF f).2 p)).2.1
  obtain ⟨S₀, h₀⟩ := AuxNs6148.aux_sym_90 T
  have ch : ∀ v : HeightOneSpectrum (𝓞 K), ∃ g : GL (Fin N) K, (v ∉ S₀ → g = 1) ∧ (v ∉ S → P (N - (n + 1)) D (v.valuation K).valuationSubring (move g I)) := fun v => by
    by_cases m : v ∈ S₀ ∧ v ∉ S
    · obtain ⟨g, h⟩ := red v m.2
      have : IsDiscreteValuationRing (v.valuation K).valuationSubring := inferInstance
      obtain ⟨q, G, e⟩ := aux_sym_425 ((move g I).comap (map (v.valuation K).valuationSubring.subtype)) D
      exact ⟨g, fun h => (h m.1).elim, fun _ => ⟨q, G, fun j => (e _).1 (Submodule.subset_span ⟨j, rfl⟩),
        (aux_sym_3555 N n d 0 0 K _ _ hσ ((k.fld_939 N n 0 0 K I g).2 d m₀) h q G this e).1⟩⟩
    · exact ⟨1, fun _ => rfl, fun h => by rw [(k.move N K I 1).1]; exact hT _ (h₀ v fun s => m ⟨s, h⟩)⟩
  choose g aux_sym_9003 aux_sym_6212 using ch
  obtain ⟨γ, t, t0, aux_sym_4070, ht⟩ := g1 S₀ g aux_sym_9003
  obtain ⟨G, hG⟩ := aux_sym_5587.aux_decl_210 (D := D) (c := c') ((Nat.mul_le_mul_left 2 aux_sym_9569).trans (le_add_self.trans (le_add_self.trans hC.le))) (move γ I)
  have aux_sym_5862 := ValuationSubring.mem_top (K := K)
  obtain ⟨G₀, rfl, e₀⟩ := hG ⊤
  have m₂ := (k.fld_939 N n 0 0 K I γ).2 D m₁
  obtain ⟨e, -, f, pr⟩ := alg_hom_eq_lem_29 k o.aux_sym_9916 m₂ (G := aux_sym_10091 (⊤ : ValuationSubring K).subtype G₀)
    (fun j => ((e₀ _).1 (Submodule.subset_span ⟨j, rfl⟩)).imp id fun h => h.map _) fun f h => by
      obtain ⟨f, rfl⟩ := map_surjective (⊤ : ValuationSubring K).subtype (fun x => ⟨⟨x, aux_sym_5862 x⟩, rfl⟩) f
      rw [((k.gen N _ _ G₀).2.2.2 K _).1]
      exact Ideal.mem_map_of_mem _ (aux_sym_4680 ((e₀ f).2 ⟨h.1, h.2.of_map (ValuationSubring.subtype_injective _)⟩))
  obtain ⟨R, _, _, x, aux_sym_6690, aux_sym_7125, ge⟩ := o.fld_577 N n D K _ _ f (pr _)
  refine ⟨D, le_self_add.trans (le_add_self.trans hC.le), γ, t, _, t0, aux_sym_4070.trans ((o.aux_sym_9467 c c' _ _ 0 _ _ finrank_pos D1).2.2.1 (le_self_add.trans hC.le) le_rfl le_rfl), e, m₂,
    ⟨f, R, _, _, x, aux_sym_6690, aux_sym_7125, ge, gt R _ (aux_sym_5926 k e aux_sym_6690)⟩, fun O u => ?_⟩
  obtain ⟨p1, aux_sym_838⟩ := AuxNs6148.aux_sym_111 _ u
  obtain ⟨G₁, b, e₁⟩ := hG O
  refine ⟨G₁, b, P.aux_decl_128 k (D := D) (I := move γ I) ?_ fun f h => aux_sym_4680 ((e₁ f).2 h)⟩
  obtain rfl | ⟨v, rfl⟩ := aux_sym_7635 O
  · exact (hT _ fun x _ => aux_sym_5862 x).aux_sym_192 k fun _ _ => ⟨aux_sym_5862 _, aux_sym_5862 _⟩
  have mm := fun x => (Valuation.mem_valuationSubring_iff (v.valuation K) x).2
  rw [← mul_inv_cancel_left (g v) γ, ← (k.move N K I (g v)).2.2.1]
  refine (aux_sym_6212 v fun m => aux_sym_4725 S v m aux_sym_838).aux_sym_192 k fun i j => ⟨mm _ (ht v i j).1, ?_⟩
  rw [mul_inv_rev, inv_inv]
  exact AuxNs6148.aux_lem_7641 _ p1 (mm _ (ht v i j).2)
end aux_sym_7646.C
