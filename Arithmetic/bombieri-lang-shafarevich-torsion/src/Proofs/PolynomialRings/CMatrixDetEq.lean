import Proofs.PolynomialRings.CPolynomialRingsEq
set_option autoImplicit false

namespace ProjectiveVarieties.C
open MvPolynomial SmoothHypersurfaces ProjectiveVarieties.E

theorem CoreArithmeticNs2394.matrix_det_eq_lem_252 (o : PolynomialRingsStruct340) {N c : ℕ} {k J : Type} [Field k] [IsAlgClosed k] [Fintype J] {G : J → CombinatoricsGraphNs8 N k} (s : IdealStruct78 c G) (f : CombinatoricsGraphNs8 N k) :
    f ∈ IsAbsExistsPred10 (gen G) ↔ ∀ x, ArtinGaloisNs1088 G x → eval x f = 0 :=
  ⟨fun m x p => (((o.sat N k _).2.2.2.1 k (RingHom.id k) x).1.2 (((o.gen N k J G).1 k _ x).1.2 p)).2 f m,
    fun h => o.radical N c k J G s f k (RingHom.id k) fun x p => h x (((o.gen N k J G).1 k _ x).1.1 p)⟩

theorem ideal_eq_lem_480 : PolynomialRingsStruct340 → IsPrimeIffPred8 := by
  intro o N d k J _ _ _ _ G _ c s
  simp only [IsTotDegExistsPred2, ← CoreArithmeticNs2394.matrix_det_eq_lem_252 o s]
  refine ⟨fun p _ => ⟨by_contra fun n => p.ne_top ((Ideal.eq_top_iff_one _).2 ((CoreArithmeticNs2394.matrix_det_eq_lem_252 o s 1).2 fun x q => (n ⟨x, q⟩).elim)), fun a b _ _ => p.mem_or_mem⟩,
    fun h => ⟨fun t => (h 0).1.elim fun x q => one_ne_zero ((map_one (eval x)).symm.trans ((CoreArithmeticNs2394.matrix_det_eq_lem_252 o s 1).1 (t.ge trivial) x q)),
      fun {a b} => (h _).2 a b (le_max_left _ _) (le_max_right _ _)⟩⟩
end ProjectiveVarieties.C
