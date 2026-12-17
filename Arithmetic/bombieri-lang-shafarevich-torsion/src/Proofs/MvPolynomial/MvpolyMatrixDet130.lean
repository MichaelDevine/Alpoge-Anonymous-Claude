import Proofs.General.AuxDefs10
import Proofs.MvPolynomial.MvpolyMatrixDetEq21

set_option autoImplicit false
open MvPolynomial IsLocalRing aux_sym_7646.W
namespace aux_sym_7646.D
theorem aux_lem_30356 : AuxStruct216 → auxDef_210 → submoduleRingHomDef_3 := by
  rintro o -
  have lw := o.aux_sym_8186
  obtain ⟨c, cc, h⟩ := o.fld_1367
  refine ⟨c, cc, fun σ => ⟨(h σ).1, fun N n d a b K _ _ O I s m aux_sym_10448 q G hG => ?_⟩⟩
  have key : ∀ (k : Type) [Field k] (φ : O →+* k) x, aux_sym_7508 (gen G) φ x → aux_sym_7508 (I.comap (map O.subtype)) φ x ∧
      ∃ (ι : Fin (N - (n + 1)) → Fin q) (κ : Fin (N - (n + 1)) → Fin N), eval₂ φ x (aux_sym_14 G ι κ) ≠ 0 := by
    intro k _ φ x hx
    obtain ⟨L, _, aux_sym_9065, _, O', f, y, hf, hy⟩ := aux_sym_5247.aux_sym_195 O φ x
    have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
    have h_step_13270 : aux_decl_279 I = I := by
      have e : I = aux_decl_279 (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) := Ideal.ext m.cut
      exact ((congrArg aux_decl_279 e).trans (o.sat N K _).2.1).trans e.symm
    have m' : AuxNs6188 n d a b (I.map (map (algebraMap K L))) := by
      have := ((o.sat N K I).2.2.2.2.2.2 L (algebraMap K L)).2.2.2.2 n d a b m
      rwa [(o.field N K L I).2.1, h_step_13270] at this
    have cl := (o.closure N K L O O' f I hf).2
    have r := (h σ).2 N n d a b L O' _ s m' (by rw [cl]; exact ((lw N n O _).2 aux_sym_10448).2.1 O' f) aux_sym_9065 y
    rw [cl] at r
    have ev : ∀ g, eval₂ (residue O') y (map f g) = 0 ↔ eval₂ φ x g = 0 := fun g => by rw [eval₂_map]; exact hy g
    have aux_sym_4243 : ∀ g ∈ (I.comap (map O.subtype)).map (map f), g.IsHomogeneous (c σ) → ∃ u : Fin q → O', ∑ j, u j • map f (G j) = g := fun g hg d' =>
      aux_sym_5247.aux_sym_4531 f (fun p hp => (hG _).2 ⟨by
        rw [Ideal.mem_comap, ← aux_sym_5247.aux_lem_15158]
        exact ((lw N n K I).1 d a b m).2.1 _ hp _, homogeneousComponent_isHomogeneous ..⟩) hg d'
    have aux_sym_3129 : y ≠ 0 := fun e => hx.1 (funext fun i => by
      have := hy (X i)
      rw [eval₂_X, eval₂_X, e] at this
      exact this.1 rfl)
    obtain ⟨on, G', κ, hG', aux_sym_6281⟩ := r aux_sym_3129 fun g hg d' => by
      obtain ⟨u, rfl⟩ := aux_sym_4243 g hg d'
      rw [eval₂_sum]
      exact Finset.sum_eq_zero fun j _ => by rw [smul_eq_C_mul, eval₂_mul, (ev _).2 (hx.2 _ (Ideal.subset_span ⟨j, rfl⟩)), mul_zero]
    refine ⟨⟨hx.1, fun g hg => (ev g).1 (on.2 _ (Ideal.mem_map_of_mem _ hg))⟩, ?_⟩
    choose u hu using fun j => aux_sym_4243 _ (hG' j).1 (hG' j).2
    obtain ⟨ι, hι⟩ := aux_sym_5247.aux_sym_6674 (fun i l => residue O' (u i l)) (fun l j => eval₂ ((residue O').comp f) y (pderiv (κ j) (G l))) fun e => aux_sym_6281 (by
      refine (aux_sym_5247.aux_sym_970 (residue O') y G' id κ).trans (Eq.trans (congrArg Matrix.det (Matrix.ext fun i j => ?_)) e)
      rw [Matrix.of_apply, Matrix.of_apply, id, ← hu i]
      exact aux_sym_5247.aux_sym_201 f (residue O') y (u i) G (κ j))
    exact ⟨ι, κ, fun e => hι ((aux_sym_5247.aux_sym_970 ((residue O').comp f) y G ι κ).symm.trans ((hy (aux_sym_14 G ι κ)).2 e))⟩
  exact ⟨fun k _ φ x hx => (key k φ x hx).2, fun k _ _ x hx => (key k _ x hx).1⟩

end aux_sym_7646.D
