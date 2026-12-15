import Proofs.CoreArithmetic.DCoreArithmeticStruct316
set_option autoImplicit false

namespace ProjectiveVarieties.D
open MvPolynomial IsLocalRing
theorem MatrixLinearNs2604.on {N : ℕ} {A B k : Type} [CommRing A] [CommRing B] [Field k] (ψ : A →+* B) (J : Ideal (CombinatoricsGraphNs8 N A)) (φ : B →+* k) (x : Fin N → k) : ArtinGaloisNs2186 (J.map (map ψ)) φ x ↔ ArtinGaloisNs2186 J (φ.comp ψ) x :=
  and_congr_right fun _ => (Ideal.map_le_iff_le_comap (f := map ψ) (I := J) (K := RingHom.ker (eval₂Hom φ x))).trans (forall₂_congr fun f _ => Eq.congr_left (eval₂_map ψ x φ f))
theorem matrix_linear_eq_lem_7156 : CoreArithmeticStruct316 → IsIdealSubmoduleCardIffPred → IsSubmoduleIffPred30 → IsIdealMemPred20 → IsArtinGaloisMemPred18 → IsArtinGaloisExistsPred102 → IsIdealExistsPred20 := by
  rintro o mvpoly_poly_ideal_mem_lem_34 ⟨c, -, hc⟩ linear_recurrence_eq_zero_of_submodule_matrix_lem_4 cut ge N d
  replace hc := hc (N + d)
  generalize c (N + d) = D at hc
  have core_arithmetic_lt_lem_528 : d ≤ D := (Nat.le_add_left d N).trans hc.1
  refine ⟨D, fun n a b K _ _ I m => ⟨((o.witt_subspace_eq_of_mvpoly_poly_lem_350 N n K I).1 d a b m).2.2 _ core_arithmetic_lt_lem_528, fun O ⟨g, matrix_linear_le_lem_2338⟩ => ⟨g, ?_⟩⟩⟩
  have m' : IsModel n d a b (move g I) := (o.val_fld_2112 N n a b K I g).2 d m
  obtain ⟨G, e⟩ := (mvpoly_poly_ideal_mem_lem_34 N D K O (move g I)).1
  have g1 := fun j => (e (G j)).1 (Submodule.subset_span ⟨j, rfl⟩)
  have u : Ideal.span {f | f ∈ (move g I).comap (map O.subtype) ∧ f.IsHomogeneous D} = gen G := le_antisymm
    (Ideal.span_le.2 fun f v => Submodule.span_subset_span O _ _ ((e f).2 v)) (Ideal.span_mono (Set.range_subset_iff.2 g1))
  obtain ⟨rk, on⟩ := hc.2 N n d a b K O _ le_rfl m' matrix_linear_le_lem_2338 _ G e
  obtain ⟨mvpoly_poly_eq_lem_1986, -, polynomial_rings_eq_lem_4406, -⟩ := (o.gen N O _ G).2.2.2 _ (residue O)
  have st := cut N n d a b K O _ m' matrix_linear_le_lem_2338 _ D G g1 (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 N n _ _ _ (complexAnalyticDef_134 (residue O) G) (((o.witt_subspace_eq_of_mvpoly_poly_lem_350 N n O _).2 matrix_linear_le_lem_2338).2.1 _ (residue O)) (fun j => Ideal.mem_map_of_mem _ (g1 j).1) ((polynomial_rings_eq_lem_4406 _).1 rk)
    fun k _ φ x h => (MatrixLinearNs2604.on _ _ φ x).2 (on k φ x ((MatrixLinearNs2604.on _ _ φ x).1 (mvpoly_poly_eq_lem_1986 ▸ h)))).2
  refine ⟨fun f => ?_, matrix_linear_le_lem_2338.integral, ge N n D a b K O _ (((o.witt_subspace_eq_of_mvpoly_poly_lem_350 N n K _).1 d a b m').2.2 _ core_arithmetic_lt_lem_528) matrix_linear_le_lem_2338 _ G (fun j => (g1 j).2) rk st⟩
  rw [u]
  exact (SetLike.ext_iff.1 st f).symm
end ProjectiveVarieties.D
