module
public import Proofs.MatrixLinear.LogCotangentPolynomialRingsEqPart3

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace PolynomialRingsNs1118
variable {T : PolynomialRingsNs1094 ρ} {t : ℕ} {E : PolynomialRingsNs1118 T t}

def IsPolynomialRingsIffPred10 (r t : ℕ) (c : Fin (cardDef_44 r t + 1)) : Prop :=
  (index r t c).2.1 = (index r t c).1 ∧ (index r t c).2.2 = none

theorem polynomial_rings_iff_lem_530 (c : Fin (cardDef_44 r t + 1)) :
    IsPolynomialRingsIffPred10 r t c ↔ ∃ b, c = (index r t).symm (b, b, none) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(index r t c).1, (index r t).injective ?_⟩
    rw [Equiv.apply_symm_apply]
    exact Prod.ext rfl (Prod.ext h1 h2)
  · rintro ⟨b, rfl⟩
    simp [IsPolynomialRingsIffPred10]

namespace PolynomialRingsNs66
variable (D : E.PolynomialRingsNs66) {n : ℕ} {ρ' : Fin n → MvPolynomial (Fin (cardDef_44 r t + 1)) k}

def ArtinGaloisNs1958 {R : Type} [CommRing R] [Algebra k R] (P : E.ArtinGaloisNs1088 R) (c : Fin (cardDef_44 r t + 1))
    (y : Fin (cardDef_44 r t + 1) → R) : Prop :=
  (IsPolynomialRingsIffPred10 r t c ∨ Subsingleton R) ∧ ∃ (x : Fin (r + 1) → R) (u : Fin t → Rˣ) (h : T.ArtinGaloisNs1958 (E.proj P) (index r t c).1 x),
    P = D.sec (index r t c).1 R ⟨x, T.matrix_linear_iff_lem_538 h⟩ + E.convexMeasureDef_208 (.ofMul u) ∧ y = D.combinatorics_graph_eq_of_finrank_lem (index r t c).1 x u

private theorem polynomial_rings_eq_lem_6768 {R : Type} [CommRing R] [Algebra k R] {P : E.ArtinGaloisNs1088 R} {b : Fin (r + 1)}
    {x : Fin (r + 1) → R} (h : T.ArtinGaloisNs1958 (E.proj P) b x) :
    ∃ u : Fin t → Rˣ, P = D.sec b R ⟨x, T.matrix_linear_iff_lem_538 h⟩ + E.convexMeasureDef_208 (.ofMul u) := by
  have h0 : E.proj (P - D.sec b R ⟨x, T.matrix_linear_iff_lem_538 h⟩) = 0 := by
    rw [map_sub, T.ext (D.prop_fld_1938 b R ⟨x, T.matrix_linear_iff_lem_538 h⟩) h, sub_self]
  obtain ⟨u, hu⟩ := (E.exact _).1 h0
  exact ⟨Additive.toMul u, by rw [ofMul_toMul, hu]; abel⟩

private theorem polynomial_rings_prop_lem_954 {R : Type} [CommRing R] [Algebra k R] {P : E.ArtinGaloisNs1088 R} {c : Fin (cardDef_44 r t + 1)}
    {b : Fin (r + 1)} {x : Fin (r + 1) → R} {u : Fin t → Rˣ} (hc : IsPolynomialRingsIffPred10 r t c ∨ Subsingleton R)
    (hb : (index r t c).1 = b) (h : T.ArtinGaloisNs1958 (E.proj P) b x) (hP : P = D.sec b R ⟨x, T.matrix_linear_iff_lem_538 h⟩ + E.convexMeasureDef_208 (.ofMul u)) :
    D.ArtinGaloisNs1958 P c (D.combinatorics_graph_eq_of_finrank_lem b x u) := by
  subst hb
  exact ⟨hc, x, u, h, hP, rfl⟩

private theorem polynomial_rings_eq_lem_1790 {R : Type} [CommRing R] [Algebra k R] {Q : T.ArtinGaloisNs1088 R} {b : Fin (r + 1)}
    {x : Fin (r + 1) → R} (h : T.ArtinGaloisNs1958 Q b x) (u : Fin t → Rˣ) (l : Fin (r + 1)) :
    D.combinatorics_graph_eq_of_finrank_lem b x u ((index r t).symm (b, l, none)) = x l := by
  simp only [combinatorics_graph_eq_of_finrank_lem, Equiv.apply_symm_apply, polynomial_rings_eq_lem_5470, mul_one, D.prop_fld_78 b R Q x h]

private theorem polynomial_rings_eq_lem_6210 {R : Type} [CommRing R] [Algebra k R] {Q : T.ArtinGaloisNs1088 R} {b : Fin (r + 1)}
    {x : Fin (r + 1) → R} (h : T.ArtinGaloisNs1958 Q b x) (u : Fin t → Rˣ) (j : Fin t) :
    D.combinatorics_graph_eq_of_finrank_lem b x u ((index r t).symm (b, b, some (j, true))) = u j := by
  simp only [combinatorics_graph_eq_of_finrank_lem, Equiv.apply_symm_apply, D.prop_fld_78 b R Q x h, (T.matrix_linear_iff_lem_538 h).1, absDef_584, one_mul]

private theorem polynomial_rings_eq_lem_3574 {R : Type} [CommRing R] [Algebra k R] {Q : T.ArtinGaloisNs1088 R} {b b' : Fin (r + 1)}
    {x x' : Fin (r + 1) → R} (hx : T.ArtinGaloisNs1958 Q b x) (hx' : T.ArtinGaloisNs1958 Q b' x') {u u' : Fin t → Rˣ}
    (h : D.sec b R ⟨x, T.matrix_linear_iff_lem_538 hx⟩ + E.convexMeasureDef_208 (.ofMul u) = D.sec b' R ⟨x', T.matrix_linear_iff_lem_538 hx'⟩ + E.convexMeasureDef_208 (.ofMul u')) :
    D.combinatorics_graph_eq_of_finrank_lem b x u = x b' ^ (D.N + 1) • D.combinatorics_graph_eq_of_finrank_lem b' x' u' := by
  have hd : D.sec b R ⟨x, T.matrix_linear_iff_lem_538 hx⟩ - D.sec b' R ⟨x', T.matrix_linear_iff_lem_538 hx'⟩ = E.convexMeasureDef_208 (.ofMul (u' / u)) := by
    rw [ofMul_div, map_sub, sub_eq_sub_iff_add_eq_add, h, add_comm]
  have hxx := T.prop_fld_2234 hx hx'
  funext c
  have hp : absDef_584 u' (index r t c).2.2 = absDef_584 (u' / u) (index r t c).2.2 * absDef_584 u (index r t c).2.2 := by
    rw [← polynomial_rings_eq_lem_3378, div_mul_cancel]
  simp only [combinatorics_graph_eq_of_finrank_lem, Pi.smul_apply, smul_eq_mul]
  rw [D.prop_fld_158 b b' R Q x x' hx hx' _ hd, hp, congrFun hxx (index r t c).2.1, Pi.smul_apply, smul_eq_mul]
  ring

section
variable (hT : ∀ j, T.IsChart j) (hV : D.WittSubspaceVanishingNs2 ρ') (hC : D.CutOutInWeight ρ')
include hT hV hC

theorem polynomial_rings_eq_zero_lem_250 {R : Type} [CommRing R] [Algebra k R] {P : E.ArtinGaloisNs1088 R} {j x} (h : D.ArtinGaloisNs1958 P j x) :
    x j = 1 ∧ ∀ i, aeval x (ρ' i) = 0 := by
  obtain ⟨hc, x0, u, h0, -, rfl⟩ := h
  refine ⟨?_, hV R _ x0 u (T.matrix_linear_iff_lem_538 h0).1 (T.matrix_linear_iff_lem_538 h0).2⟩
  rcases hc with hc | hc
  · have hj : j = (index r t).symm ((index r t j).1, (index r t j).1, none) :=
      (index r t).injective (by rw [Equiv.apply_symm_apply]; exact Prod.ext rfl (Prod.ext hc.1 hc.2))
    have h2 := D.polynomial_rings_eq_lem_1790 h0 u (index r t j).1
    rw [← hj] at h2
    rw [h2, (T.matrix_linear_iff_lem_538 h0).1]
  · exact Subsingleton.elim _ _

theorem polynomial_rings_prop_lem_842 {R : Type} [CommRing R] [Algebra k R] [Nontrivial R] {P : E.ArtinGaloisNs1088 R} {j x} (h : D.ArtinGaloisNs1958 P j x) :
    IsPolynomialRingsIffPred10 r t j :=
  h.1.resolve_right (not_subsingleton R)

theorem polynomial_rings_prop_lem_500 {R : Type} [CommRing R] [Algebra k R] {j} {x : Fin (cardDef_44 r t + 1) → R}
    (hj : IsPolynomialRingsIffPred10 r t j) (h1 : x j = 1) (h0 : ∀ i, aeval x (ρ' i) = 0) : ∃ P : E.ArtinGaloisNs1088 R, D.ArtinGaloisNs1958 P j x := by
  obtain ⟨b, rfl⟩ := (polynomial_rings_iff_lem_530 j).1 hj
  obtain ⟨x0, u, hb, hρ, rfl⟩ := hC R b x h1 h0
  have h_step_hyp_7254 : T.ArtinGaloisNs1958 (E.proj (D.sec b R ⟨x0, hb, hρ⟩ + E.convexMeasureDef_208 (.ofMul u))) b x0 := by
    rw [map_add, (E.exact (E.convexMeasureDef_208 (.ofMul u))).2 ⟨_, rfl⟩, add_zero]
    exact D.prop_fld_1938 b R _
  exact ⟨_, D.polynomial_rings_prop_lem_954 (Or.inl hj) (congrArg Prod.fst (Equiv.apply_symm_apply _ _)) h_step_hyp_7254 rfl⟩

theorem polynomial_rings_eq_lem_5064 {R : Type} [CommRing R] [Algebra k R] {P Q : E.ArtinGaloisNs1088 R} {j x} (hP : D.ArtinGaloisNs1958 P j x) (hQ : D.ArtinGaloisNs1958 Q j x) :
    P = Q := by
  obtain ⟨-, x0, u, h0, hP, rfl⟩ := hP
  obtain ⟨-, x1, u1, h1, hQ, hxy⟩ := hQ
  have hx : x0 = x1 := funext fun l => by
    have := congrFun hxy ((index r t).symm ((index r t j).1, l, none))
    rwa [D.polynomial_rings_eq_lem_1790 h0 u, D.polynomial_rings_eq_lem_1790 h1 u1] at this
  subst hx
  have hu : u = u1 := funext fun m => Units.ext (by
    have := congrFun hxy ((index r t).symm ((index r t j).1, (index r t j).1, some (m, true)))
    rwa [D.polynomial_rings_eq_lem_6210 h0 u, D.polynomial_rings_eq_lem_6210 h1 u1] at this)
  subst hu
  exact hP.trans hQ.symm

theorem polynomial_rings_eq_lem_1678 {R : Type} [CommRing R] [Algebra k R] {P : E.ArtinGaloisNs1088 R} {i j x y} (hx : D.ArtinGaloisNs1958 P j x)
    (hy : D.ArtinGaloisNs1958 P i y) : x = x i • y := by
  have hy1 := (D.polynomial_rings_eq_zero_lem_250 hT hV hC hy).1
  obtain ⟨-, x0, u, h0, hP0, rfl⟩ := hx
  obtain ⟨-, x1, u1, h1, hP1, rfl⟩ := hy
  rw [D.polynomial_rings_eq_lem_3574 h0 h1 (hP0.symm.trans hP1), Pi.smul_apply, hy1, smul_eq_mul, mul_one]

theorem polynomial_rings_prop_lem_920 {R : Type} [CommRing R] [Algebra k R] {P : E.ArtinGaloisNs1088 R} {i j x} {u : R} (hi : IsPolynomialRingsIffPred10 r t i)
    (hx : D.ArtinGaloisNs1958 P j x) (hu : u * x i = 1) : D.ArtinGaloisNs1958 P i (u • x) := by
  obtain ⟨-, x0, w, h0, hP0, rfl⟩ := hx
  obtain ⟨b', rfl⟩ := (polynomial_rings_iff_lem_530 i).1 hi
  have hib : index r t ((index r t).symm (b', b', none)) = (b', b', none) := Equiv.apply_symm_apply _ _
  have hxi : D.combinatorics_graph_eq_of_finrank_lem (index r t j).1 x0 w ((index r t).symm (b', b', none)) = x0 b' ^ (D.N + 1) := by
    simp only [combinatorics_graph_eq_of_finrank_lem, hib, D.mvpoly_poly_eq_fld, polynomial_rings_eq_lem_5470, mul_one, map_pow, aeval_X]
    ring
  rw [hxi] at hu
  have h1 := T.smul (hT b') h0 (show u * x0 b' ^ D.N * x0 b' = 1 by rw [← hu]; ring)
  obtain ⟨abelianHeightsDef_260, hP1⟩ := D.polynomial_rings_eq_lem_6768 h1
  rw [D.polynomial_rings_eq_lem_3574 h0 h1 (hP0.symm.trans hP1), smul_smul, hu, one_smul]
  exact D.polynomial_rings_prop_lem_954 (Or.inl hi) (congrArg Prod.fst hib) h1 hP1

theorem polynomial_rings_eq_lem_1540 {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) {P : E.ArtinGaloisNs1088 R}
    {j x} (h : D.ArtinGaloisNs1958 P j x) : D.ArtinGaloisNs1958 (E.map f P) j fun l => f (x l) := by
  obtain ⟨hc, x0, u, h0, hP, rfl⟩ := h
  have h1 : T.ArtinGaloisNs1958 (E.proj (E.map f P)) (index r t j).1 fun l => f (x0 l) := by
    rw [E.proj_map]
    exact T.abelian_heights_iff_lem_144 f h0
  have hP1 : E.map f P = D.sec (index r t j).1 S ⟨_, T.matrix_linear_iff_lem_538 h1⟩ +
      E.convexMeasureDef_208 (.ofMul fun m => Units.map (f : R →* S) (u m)) := by
    conv_lhs => rw [hP, map_add, E.prop_fld_874, D.prop_fld_1934 _ R S f _ ⟨_, T.matrix_linear_iff_lem_538 h1⟩ fun l => rfl]
  have hc' : IsPolynomialRingsIffPred10 r t j ∨ Subsingleton S := hc.imp id fun hR =>
    subsingleton_of_zero_eq_one (by simpa using congrArg f (@Subsingleton.elim R hR 0 1))
  have hu : ∀ ε, absDef_584 (fun m => Units.map (f : R →* S) (u m)) ε = f (absDef_584 u ε) :=
    polynomial_rings_eq_lem_4494 (f : R →+* S) u
  convert D.polynomial_rings_prop_lem_954 hc' rfl h1 hP1 using 1
  funext c
  simp only [combinatorics_graph_eq_of_finrank_lem, map_mul, hu]
  rw [comp_aeval_apply]

theorem polynomial_rings_exists_lem_348 {L : Type} [Field L] [Algebra k L] (P : E.ArtinGaloisNs1088 L) : ∃ j x, D.ArtinGaloisNs1958 P j x := by
  obtain ⟨b, x0, h0⟩ := T.cover (E.proj P)
  obtain ⟨u, hP⟩ := D.polynomial_rings_eq_lem_6768 h0
  exact ⟨_, _, D.polynomial_rings_prop_lem_954 (Or.inl ((polynomial_rings_iff_lem_530 _).2 ⟨b, rfl⟩))
    (congrArg Prod.fst (Equiv.apply_symm_apply _ _)) h0 hP⟩

theorem ideal_iff_lem_76 {R : Type} [CommRing R] [Algebra k R] (P : E.ArtinGaloisNs1088 R) (j) : ∃ I : Ideal R,
    ∀ (S : Type) [CommRing S] [Algebra k S] (f : R →ₐ[k] S), (∃ y, D.ArtinGaloisNs1958 (E.map f P) j y) ↔ I.map f = ⊤ := by
  by_cases hj : IsPolynomialRingsIffPred10 r t j
  · obtain ⟨I, hI⟩ := T.isOpen (E.proj P) (index r t j).1
    refine ⟨I, fun S _ _ f => ?_⟩
    rw [← hI S f]
    constructor
    · rintro ⟨y, -, x0, u, h0, -, -⟩
      rw [E.proj_map] at h0
      exact ⟨x0, h0⟩
    · rintro ⟨x0, h0⟩
      rw [← E.proj_map] at h0
      obtain ⟨u, hP⟩ := D.polynomial_rings_eq_lem_6768 h0
      exact ⟨_, D.polynomial_rings_prop_lem_954 (Or.inl hj) rfl h0 hP⟩
  · refine ⟨⊥, fun S _ _ f => ?_⟩
    rw [Ideal.map_bot]
    constructor
    · rintro ⟨y, hc, -⟩
      haveI := hc.resolve_left hj
      exact (Ideal.eq_top_iff_one _).2 (by rw [Subsingleton.elim (1 : S) 0]; exact zero_mem _)
    · intro htop
      haveI : Subsingleton S := subsingleton_of_zero_eq_one (Ideal.mem_bot.1 ((Ideal.eq_top_iff_one _).1 htop)).symm
      obtain ⟨I, hI⟩ := T.isOpen (E.proj (E.map f P)) (index r t j).1
      obtain ⟨x0, h0⟩ := (hI S (AlgHom.id k S)).2
        ((Ideal.eq_top_iff_one _).2 (by rw [Subsingleton.elim (1 : S) 0]; exact zero_mem _))
      rw [T.map_id] at h0
      obtain ⟨u, hP⟩ := D.polynomial_rings_eq_lem_6768 h0
      exact ⟨_, D.polynomial_rings_prop_lem_954 (Or.inr inferInstance) rfl h0 hP⟩

end

def group (hT : ∀ j, T.IsChart j) (hV : D.WittSubspaceVanishingNs2 ρ') (hC : D.CutOutInWeight ρ') : PolynomialRingsNs1094 ρ' where
  ArtinGaloisNs1088 := E.ArtinGaloisNs1088
  map := E.map
  map_id := E.map_id
  map_map := E.map_map
  IsChart := IsPolynomialRingsIffPred10 r t
  ArtinGaloisNs1958 := D.ArtinGaloisNs1958
  matrix_linear_iff_lem_538 := D.polynomial_rings_eq_zero_lem_250 hT hV hC
  schemes_curves_mem_lem_198 := D.polynomial_rings_prop_lem_842 hT hV hC
  schemes_curves_exists_lem_120 := D.polynomial_rings_prop_lem_500 hT hV hC
  ext := D.polynomial_rings_eq_lem_5064 hT hV hC
  prop_fld_2234 := D.polynomial_rings_eq_lem_1678 hT hV hC
  smul := D.polynomial_rings_prop_lem_920 hT hV hC
  abelian_heights_iff_lem_144 := D.polynomial_rings_eq_lem_1540 hT hV hC
  cover := D.polynomial_rings_exists_lem_348 hT hV hC
  isOpen := D.ideal_iff_lem_76 hT hV hC

end PolynomialRingsNs66
end PolynomialRingsNs1118
end Corollaries.LogCotangent
