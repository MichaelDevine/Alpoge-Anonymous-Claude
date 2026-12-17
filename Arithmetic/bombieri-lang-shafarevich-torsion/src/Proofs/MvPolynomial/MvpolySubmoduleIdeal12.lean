import Proofs.General.AuxDefs10
set_option autoImplicit false

namespace aux_sym_7646.D
open MvPolynomial IsLocalRing
theorem AuxNs6134.on {N : ℕ} {A B k : Type} [CommRing A] [CommRing B] [Field k] (ψ : A →+* B) (J : Ideal (aux_sym_123 N A)) (φ : B →+* k) (x : Fin N → k) : aux_sym_7508 (J.map (map ψ)) φ x ↔ aux_sym_7508 J (φ.comp ψ) x :=
  and_congr_right fun _ => (Ideal.map_le_iff_le_comap (f := map ψ) (I := J) (K := RingHom.ker (eval₂Hom φ x))).trans (forall₂_congr fun f _ => Eq.congr_left (eval₂_map ψ x φ f))
theorem aux_lem_16774 : AuxStruct216 → submoduleIdealCardDef → submoduleRingHomDef_3 → idealRingHomDef_19 → auxDef_3958 → auxDef_2988 → idealDef_35 := by
  rintro o aux_sym_6786 ⟨c, -, hc⟩ aux_sym_3081 cut ge N d
  replace hc := hc (N + d)
  generalize c (N + d) = D at hc
  have aux_sym_6630 : d ≤ D := (Nat.le_add_left d N).trans hc.1
  refine ⟨D, fun n a b K _ _ I m => ⟨((o.aux_sym_8186 N n K I).1 d a b m).2.2 _ aux_sym_6630, fun O ⟨g, aux_sym_10448⟩ => ⟨g, ?_⟩⟩⟩
  have m' : AuxNs6188 n d a b (move g I) := (o.fld_939 N n a b K I g).2 d m
  obtain ⟨G, e⟩ := (aux_sym_6786 N D K O (move g I)).1
  have g1 := fun j => (e (G j)).1 (Submodule.subset_span ⟨j, rfl⟩)
  have u : Ideal.span {f | f ∈ (move g I).comap (map O.subtype) ∧ f.IsHomogeneous D} = gen G := le_antisymm
    (Ideal.span_le.2 fun f v => Submodule.span_subset_span O _ _ ((e f).2 v)) (Ideal.span_mono (Set.range_subset_iff.2 g1))
  obtain ⟨rk, on⟩ := hc.2 N n d a b K O _ le_rfl m' aux_sym_10448 _ G e
  obtain ⟨aux_sym_8407, -, aux_sym_6691, -⟩ := (o.gen N O _ G).2.2.2 _ (residue O)
  have st := cut N n d a b K O _ m' aux_sym_10448 _ D G g1 (aux_sym_3081 N n _ _ _ (aux_sym_10091 (residue O) G) (((o.aux_sym_8186 N n O _).2 aux_sym_10448).2.1 _ (residue O)) (fun j => Ideal.mem_map_of_mem _ (g1 j).1) ((aux_sym_6691 _).1 rk)
    fun k _ φ x h => (AuxNs6134.on _ _ φ x).2 (on k φ x ((AuxNs6134.on _ _ φ x).1 (aux_sym_8407 ▸ h)))).2
  refine ⟨fun f => ?_, aux_sym_10448.integral, ge N n D a b K O _ (((o.aux_sym_8186 N n K _).1 d a b m').2.2 _ aux_sym_6630) aux_sym_10448 _ G (fun j => (g1 j).2) rk st⟩
  rw [u]
  exact (SetLike.ext_iff.1 st f).symm
end aux_sym_7646.D
