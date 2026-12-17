import Proofs.General.AuxDefs36

namespace aux_sym_5167.AuxNs2369.aux_sym_126
open CategoryTheory AlgebraicGeometry AuxNs409 AuxStruct314

theorem AuxNs3474.pow {X : Scheme.{0}} [IsIntegral X] {z : X} {f : X.functionField} (h : AuxNs5534 z f) (n : ℕ) :
    AuxNs5534 z (f ^ n) := ⟨pow_ne_zero _ h.1, pow_mem h.2.1 _, by rw [← inv_pow]; exact pow_mem h.2.2 _⟩

open AuxNs3474 in
theorem AuxNs3474 : auxDef_1599 := by
  intro b v Φ c f O hc hf a hO
  have : ∀ y, ∃ m > 0, ∃ (W : Φ.X.Opens) (V : Φ.T.Opens), y ∈ W ∧ ∀ k > 0, ∃ η : Φ.K, W ≤ O y ∧ W ≤ Φ.π ⁻¹ᵁ V ∧
      IsAffineOpen V ∧ (∀ z ∈ W, AuxNs5534 z (η / c z ^ (m * k)) ∧ AuxNs5534 z (f y / f z)) ∧ ∀ z, Φ.π z ∈ V →
        η / c z ^ (m * k) ∈ aux_sym_5398 z ∧ η / c z ^ (m * k) * (f y / f z) ∈ aux_sym_5398 z := fun y => by
    obtain ⟨O', h1, h2, h3⟩ := eventually_nhds_iff.1 ((hf y).and ((O y).2.mem_nhds (hO y)))
    obtain ⟨m, hm, V', s, hV', u, r⟩ := a ⟨O', h2⟩ y h3
    obtain ⟨V, hV, aux_sym_6617, le⟩ := exists_isAffineOpen_mem_and_subset hV'
    have hc' : auxDef_7880 fun z => c z ^ m := fun y => (hc y).mono fun z e => by rw [← div_pow]; exact pow e m
    obtain ⟨N, hN, k⟩ := v Φ.X (Φ.π ⁻¹ᵁ V) _ f s (f y) (QuasiCompact.isCompact_preimage _ V.2 hV.isCompact) hc' hf
      fun z hz => ⟨(r z (le hz)).1, fun e => (h1 z ((r z (le hz)).2 e)).1.2.1⟩
    have : ∀ᶠ z in nhds y, Φ.π z ∈ V ∧ AuxNs5534 z (s / c z ^ m) := by
      filter_upwards [(Φ.π ⁻¹ᵁ V).2.mem_nhds aux_sym_6617, hc' y, ((b.fld_1671 Φ.X).1 _).2.1.mem_nhds u] with z p e e'
      rw [← div_mul_div_cancel₀ (a := s) (div_ne_zero_iff.1 e.1).1]
      exact ⟨p, mul_ne_zero e'.1 e.1, mul_mem e'.2.1 e.2.1, by rw [mul_inv]; exact mul_mem e'.2.2 e.2.2⟩
    obtain ⟨W, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := eventually_nhds_iff.1 this
    have o := fun z hz => h1 z ((r z (le (aux_sym_5336 z hz).1)).2 (aux_sym_5336 z hz).2)
    refine ⟨m * N, mul_pos hm hN, ⟨W, aux_sym_5555⟩, V, aux_sym_3657, fun j hj => ⟨s ^ (N * j), fun z hz => (o z hz).2,
      fun z hz => (aux_sym_5336 z hz).1, hV, fun z hz => ?_, fun z hz => ?_⟩⟩ <;> rw [mul_assoc, pow_mul (c z), ← div_pow]
    · exact ⟨pow (aux_sym_5336 z hz).2 _, (o z hz).1⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hj.ne'
      refine ⟨pow_mem (r z (le hz)).1 _, ?_⟩
      rw [mul_add_one, pow_add, mul_assoc]
      exact mul_mem (pow_mem (r z (le hz)).1 _) (k z hz)
  choose m hm W V hW h using this
  have := QuasiCompact.compactSpace_of_compactSpace (Φ.π ≫ Φ.b)
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun y => (W y : Set Φ.X)) fun y => (W y).2.mem_nhds (hW y)
  have pos : 0 < ∏ y ∈ t, m y := Finset.prod_pos fun y _ => hm y
  choose k hk using fun i => Finset.dvd_prod_of_mem m (t.equivFin.symm i).2
  choose η hη using fun i => h (t.equivFin.symm i) (k i) (Nat.pos_of_mul_pos_left (hk i ▸ pos))
  refine ⟨_, pos, t.card, fun i => t.equivFin.symm i, fun i => W _, fun i => V _, η, top_le_iff.1 fun z _ => ?_,
    fun i => hk i ▸ hη i⟩
  obtain ⟨x, hx, hz⟩ := Set.mem_iUnion₂.1 (ht.ge (Set.mem_univ z))
  exact TopologicalSpace.Opens.mem_iSup.2 ⟨t.equivFin ⟨x, hx⟩, by simpa using hz⟩

end aux_sym_5167.AuxNs2369.aux_sym_126
