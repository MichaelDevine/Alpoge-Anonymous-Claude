import Proofs.General.AuxDefs32

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs4943
open aux_sym_6463.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate

section
variable {A B B' : Type} [CommRing A] [CommRing B] [CommRing B']

def aux_sym_2598 (f : A →+* B) (x y : B) : A[X][Y] →+* B := eval₂RingHom (eval₂RingHom f x) y

theorem eq_of_poly_ring_hom_lem_17 (g : B →+* B') (f : A →+* B) (x y : B) (G : A[X][Y]) :
    g (aux_sym_2598 f x y G) = aux_sym_2598 (g.comp f) (g x) (g y) G := by
  have : g.comp (aux_sym_2598 f x y) = aux_sym_2598 (g.comp f) (g x) (g y) := by ext <;> simp [aux_sym_2598]
  exact congr($this G)

theorem eq_of_poly_ring_hom_lem_34 (g : B →+* B') (f : A →+* B) (x y : B') (G : A[X][Y]) :
    aux_sym_2598 g x y (G.map (mapRingHom f)) = aux_sym_2598 (g.comp f) x y G := by
  have : (aux_sym_2598 g x y).comp (mapRingHom (mapRingHom f)) = aux_sym_2598 (g.comp f) x y := by ext <;> simp [aux_sym_2598]
  exact congr($this G)

theorem alg_hom_eq_of_poly_lem_9 [Algebra A B] (x y : B) (G : A[X][Y]) : aevalAeval x y G = aux_sym_2598 (algebraMap A B) x y G := by
  have : (aevalAeval x y : A[X][Y] →ₐ[A] B).toRingHom = aux_sym_2598 (algebraMap A B) x y := by ext <;> simp [aux_sym_2598]
  exact congr($this G)

theorem alg_hom_eq_of_poly_ring_hom_lem [Algebra B B'] (f : A →+* B) (x y : B') (G : A[X][Y]) :
    aevalAeval x y (G.map (mapRingHom f)) = aux_sym_2598 ((algebraMap B B').comp f) x y G := by rw [alg_hom_eq_of_poly_lem_9, eq_of_poly_ring_hom_lem_34]

theorem poly_alg_hom_eq_lem_40 [Algebra A B] (x y : B) (G : A[X][Y]) :
    aevalAeval x y G = (G.map (aeval x : A[X] →ₐ[A] B).toRingHom).eval y := by
  rw [alg_hom_eq_of_poly_lem_9, eval_map]; rfl

end

theorem aux_lem_14276 {F : Type} [Field F] (U : ValuationSubring F) {p : F[X]} {z : F} (h0 : p ≠ 0) (h : ∀ i, p.coeff i ∈ U)
    (hl : p.leadingCoeff⁻¹ ∈ U) (hz : p.eval z = 0) : z ∈ U := by
  have m := monic_mul_leadingCoeff_inv h0
  obtain ⟨q, e, -, hq⟩ := lifts_and_degree_eq_and_monic (f := algebraMap U F)
    ((lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, mul_mem (h i) hl⟩, (coeff_mul_C _ _ _).symm⟩) m
  obtain ⟨w, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := U) (K := F) (x := z)
    ⟨q, hq, by rw [← eval_map, e]; simp [hz]⟩
  exact w.2

variable {K L : Type} [Field K] [Field L] [Algebra K L] {x y : L}

def toAuxStruct17 (x : L) : K[X] →+* K⟮x⟯ := (aeval (AdjoinSimple.gen K x)).toRingHom

theorem alg_hom_aeval_eq_of_poly_lem_20 (p : K[X]) : algebraMap K⟮x⟯ L (toAuxStruct17 x p) = aeval x p :=
  (aeval_algebraMap_apply L (AdjoinSimple.gen K x) p).symm

theorem aux_injective_lem_349 (h : Transcendental K x) : Function.Injective (toAuxStruct17 (K := K) x) := fun a b e =>
  transcendental_iff_injective.1 h (by rw [← alg_hom_aeval_eq_of_poly_lem_20, ← alg_hom_aeval_eq_of_poly_lem_20, e])

theorem aeval_eq_of_poly_lem_23 (G : K[X][Y]) : aeval y (G.map (toAuxStruct17 x)) = aevalAeval x y G := by
  rw [poly_alg_hom_eq_lem_40, aeval_def, eval₂_map, eval_map]
  congr 1
  exact RingHom.ext alg_hom_aeval_eq_of_poly_lem_20

theorem aux_eq_lem_5778 (h : K⟮x, y⟯ = ⊤) : K⟮x⟯⟮y⟯ = ⊤ :=
  restrictScalars_injective K (by rw [adjoin_simple_adjoin_simple, h, restrictScalars_top])

theorem finrank_le_lem (top : K⟮x, y⟯ = ⊤) (tr : Transcendental K x) {p : K[X][Y]} (h0 : p ≠ 0)
    (h : aevalAeval x y p = 0) : finrank K⟮x⟯ L ≤ p.natDegree := by
  have n : p.map (toAuxStruct17 x) ≠ 0 := (Polynomial.map_ne_zero_iff (aux_injective_lem_349 tr)).2 h0
  have r : aeval y (p.map (toAuxStruct17 x)) = 0 := by rw [aeval_eq_of_poly_lem_23, h]
  have i : IsIntegral K⟮x⟯ y := IsAlgebraic.isIntegral ⟨_, n, r⟩
  rw [← finrank_top', ← aux_eq_lem_5778 top, adjoin.finrank i, ← natDegree_map_eq_of_injective (aux_injective_lem_349 tr) p]
  exact natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ n r)

theorem of_poly_finrank_lem_2 (top : K⟮x, y⟯ = ⊤) (tr : Transcendental K x) {G p : K[X][Y]} (m : G.Monic)
    (hd : G.natDegree = finrank K⟮x⟯ L) (hG : aevalAeval x y G = 0) (h : aevalAeval x y p = 0) : G ∣ p := by
  rw [← modByMonic_eq_zero_iff_dvd m]
  by_contra n
  have r : aevalAeval x y (p %ₘ G) = 0 := by
    rw [modByMonic_eq_sub_mul_div, map_sub, map_mul, h, hG]; simp
  exact (natDegree_lt_natDegree n (degree_modByMonic_lt p m)).not_ge (hd ▸ finrank_le_lem top tr n r)

theorem aux_ne_zero_lem_520 [IsAlgClosed K] [aux_sym_6047 K L] (tr : Transcendental K x) (y : L) :
    ∃ H : K[X][Y], H ≠ 0 ∧ aevalAeval x y H = 0 := by
  obtain ⟨_, _, _, _, e⟩ := poly_alg_hom_eq_lem_54 tr
  have := aux_lem_9664 tr
  obtain ⟨H, h0, h⟩ := (IsFractionRing.isAlgebraic_iff K[X] K⟮x⟯ L).2 (Algebra.IsAlgebraic.isAlgebraic y)
  refine ⟨H, h0, ?_⟩
  rw [poly_alg_hom_eq_lem_40, eval_map, ← h, aeval_def]
  congr 1
  exact RingHom.ext fun p => (e p).symm

theorem aux_lem_23535 (tr : Transcendental K x) : Transcendental K x⁻¹ := fun h => tr (IsAlgebraic.inv_iff.1 h)

theorem aux_lem_29426 [IsAlgClosed K] [aux_sym_6047 K L] (tr : Transcendental K x) (Q : aux_sym_360 K L) (hx : Q.1 x ≤ 1) (hy : Q.1 y ≤ 1) :
    ∃ w, Q.1 w = 1 ∧ ∀ P : aux_sym_360 K L, P.1 x ≤ 1 → P.1 w ≤ 1 ∧ P.1 (w * y) ≤ 1 := by
  rcases eq_or_ne y 0 with rfl | aux_sym_3129
  · exact ⟨1, by simp⟩
  obtain ⟨o, ho⟩ := aux_lem_5192 (aux_lem_23535 tr) 0
  have ho' : 1 < o.1 x := by
    rw [map_zero, sub_zero, map_inv₀, inv_lt_one₀ ((Valuation.pos_iff _).2 (aux_ne_zero_lem_1015 tr))] at ho; exact ho
  obtain ⟨N, -, hN⟩ := exp_le_lem_21 (k := K) (F := L)
  set D : aux_sym_4569 K L := (N + (aux_sym_3308 K y)⁻.degree) • aux_sym_283 o - (aux_sym_3308 K y)⁻
  have hD : ∀ P : aux_sym_360 K L, P.1 x ≤ 1 → D P = - (P.aux_sym_61 y)⁻ := fun P hP => by
    have : o ≠ P := fun e => ho'.not_ge (e ▸ hP)
    simp [D, this, negPart_def, aux_eq_lem_1001]
  obtain ⟨w, hw, e⟩ := hN D (by simp [D]) Q
  refine ⟨w, by rw [e, hD Q hx, negPart_eq_zero.2 ((Q.aux_lem_29087 y).2 hy)]; rfl, fun P hP => ?_⟩
  have := exp_iff_lem_10.1 hw P
  rw [hD P hP] at this
  refine ⟨this.trans ?_, ?_⟩
  · rw [← WithZero.exp_zero, WithZero.exp_le_exp]; simp
  · rw [map_mul, P.aux_eq_lem_12141 aux_sym_3129]
    refine (mul_le_mul_left this _).trans ?_
    rw [← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp, negPart_def]
    omega

end aux_sym_5167.AuxNs99.AuxNs4943
