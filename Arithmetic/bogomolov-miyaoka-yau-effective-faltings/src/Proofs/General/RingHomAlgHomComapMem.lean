import Proofs.Derivation.DerivationPolyRingHomNeZero
import Proofs.Scheme.SchemeLocalRingRingHom3

namespace aux_sym_5167.AuxNs99
open CategoryTheory AlgebraicGeometry AuxNs2369 AuxNs6202

namespace AuxNs2571

theorem aux_mem_lem_1669 {F : Type} [Field F] [CharZero F] (M : AuxNs4790 F) (y : M.X) (q : ℚ) : (q : F) ∈ M.AuxStruct4 y := by
  obtain ⟨h1, h2, -⟩ := AuxNs5522 ℚ M.X M.b ⊤ trivial
  exact ⟨_, (h2 _).1 (h1 q) y trivial, eq_ratCast (M.ι.comp (aux_sym_391 M.b)) q⟩

theorem comap_of_ring_hom_lem_10 {F F' : Type} [Field F] [Field F'] (i : F →+* F') {M : AuxNs4790 F} {M' : AuxNs4790 F'}
    (π : M'.X ⟶ M.X) {y : M'.X}
    (h : ∀ a, AuxNs6202.aux_decl_367 M' y (π.stalkMap y a) = i (AuxNs6202.aux_decl_367 M (π y) a)) {W : ValuationSubring F'}
    (hW : AuxNs188 M' W y) : AuxNs188 M (W.comap i) (π y) := by
  refine ⟨fun x hx => ?_, fun x hx h1 => ?_⟩ <;> obtain ⟨a, rfl⟩ := (aux_lem_8092 M).1 hx
  · exact hW.1 ((aux_lem_8092 M').2 ⟨_, h a⟩)
  · have h2 := eq_of_ring_hom_lem_336 W i h1
    obtain ⟨a', ha'⟩ := (aux_lem_8092 M').1 (hW.2 _ ((aux_lem_8092 M').2 ⟨_, h a⟩) h2)
    have h0 : i (AuxNs6202.aux_decl_367 M (π y) a) ≠ 0 := fun e => by simp [e] at h2
    have hu : IsUnit (π.stalkMap y a) := .of_mul_eq_one a' (aux_injective_lem_337 M' y (by
      rw [map_mul, ha', h, mul_inv_cancel₀ h0, map_one]))
    obtain ⟨u, hu⟩ := (isUnit_of_map_unit (π.stalkMap y).hom a hu).exists_right_inv
    refine (aux_lem_8092 M).2 ⟨u, eq_inv_of_mul_eq_one_right ?_⟩
    rw [← map_mul, hu, map_one]

end AuxNs2571
open AuxNs2571

theorem aux_lem_19950 (h : AuxStruct258) : derivationDef_84 := by
  intro K L _ _ _ _ _ _ m Q d k A
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  obtain ⟨j₀, aux_sym_1391, -⟩ := A.cover ⊤ fun _ => trivial
  obtain ⟨T, V, hV, -⟩ := (h.projective K).1 _ A.ρ (Function.ne_iff.2 ⟨j₀, (A.ne j₀ aux_sym_1391).1⟩)
  obtain ⟨X, U, hU, -⟩ := (h.projective L).1 _ (aux_sym_271 A) (Function.ne_iff.2 ⟨_, aux_sym_10820 A aux_sym_1391 false⟩)
  replace hV := fun j hj => hV j (A.ne j hj).1
  replace hU : ∀ j ∈ A.J, ∀ b, X.AuxStruct170 (U (j, ⟨j, .inr b⟩)) ((A.Δ j).ring (aux_sym_172 A.ρ j) b) := fun j hj b =>
    aux_eq_lem_13311 A hj b ▸ hU _ (aux_sym_10820 A hj b)
  choose W hW using aux_lem_25855 X
  have aux_sym_5928 (y : X.X) : ∃ j ∈ A.J, ∃ b, (A.Δ j).ring (aux_sym_172 A.ρ j) b ≤ (W y).toSubring := by
    obtain ⟨j, hj, le⟩ := A.cover ((W y).comap (algebraMap K L)) fun q => by
      rw [ValuationSubring.mem_comap, map_ratCast]
      exact (hW y).1 (aux_mem_lem_1669 X y q)
    exact ⟨j, hj, aux_lem_21301 (A.good j hj) _ le⟩
  obtain ⟨π, hπ, compat⟩ := ((h.projective K).2 T).2 L (algebraMap K L) X fun y => by
    obtain ⟨j, hj, b, le⟩ := aux_sym_5928 y
    refine ⟨_, _, hV j hj, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    exact ((hU j hj b).2.2.2 y).1 ((hW y).aux_sym_208 (hU j hj b) le) (alg_hom_mem_of_subring_lem ha)
  have dom (y : X.X) := comap_of_ring_hom_lem_10 (algebraMap K L) π (compat y) (hW y)
  refine ⟨⟨X, T, π, V, fun j b => U (j, ⟨j, .inr b⟩), fun j hj => ⟨hV j hj, hU j hj, ?_⟩, fun t => ?_, compat,
    fun y => ?_⟩⟩
  · have back (b) : U (j, ⟨j, .inr b⟩) ≤ π ⁻¹ᵁ V j := fun y hy =>
      (dom y).aux_sym_208 (hV j hj) fun a ha => (hW y).1 (((hU j hj b).2.2.2 y).1 hy (alg_hom_mem_of_subring_lem ha))
    refine le_antisymm (fun y hy => ?_) (sup_le (back _) (back _))
    obtain ⟨b, le⟩ := aux_lem_21301 (A.good j hj) (W y) fun a ha => (dom y).1 (((hV j hj).2.2.2 _).1 hy ha)
    have := (hW y).aux_sym_208 (hU j hj b) le
    cases b
    · exact .inl this
    · exact .inr this
  · obtain ⟨W', hW'⟩ := aux_lem_25855 T t
    obtain ⟨j, hj, le⟩ := A.cover W' fun q => hW'.1 (aux_mem_lem_1669 T t q)
    exact ⟨j, hj, hW'.aux_sym_208 (hV j hj) le⟩
  · obtain ⟨j, hj, b, le⟩ := aux_sym_5928 y
    obtain ⟨c, hc, le'⟩ := aux_sym_2419 (A.good j hj) _ le
    obtain ⟨O, hO, h_step_27837⟩ := ((h.projective L).2 X).1 _ _ (hU j hj b) _ (aux_mem_lem_1622 (A.good j hj) hc)
      ((A.good j hj).aux_sym_7565 b c hc).2.1.ne
    rw [subring_eq_lem_7 (A.good j hj) hc] at h_step_27837
    exact ⟨j, hj, b, c, hc, O, (hW y).aux_sym_208 h_step_27837 le', hO, h_step_27837⟩

end aux_sym_5167.AuxNs99
