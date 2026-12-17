module
public import Proofs.MvPolynomial.MvpolySubmoduleIdealEq17

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace AuxNs3328
variable {T : AuxNs3260 ρ} {t : ℕ} {E : AuxNs3328 T t}

def auxDef_2129 (r t : ℕ) (c : Fin (cardDef_61 r t + 1)) : Prop :=
  (index r t c).2.1 = (index r t c).1 ∧ (index r t c).2.2 = none

theorem aux_iff_lem_1951 (c : Fin (cardDef_61 r t + 1)) :
    auxDef_2129 r t c ↔ ∃ b, c = (index r t).symm (b, b, none) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(index r t c).1, (index r t).injective ?_⟩
    rw [Equiv.apply_symm_apply]
    exact Prod.ext rfl (Prod.ext h1 h2)
  · rintro ⟨b, rfl⟩
    simp [auxDef_2129]

namespace AuxNs260
variable (D : E.AuxNs260) {n : ℕ} {ρ' : Fin n → MvPolynomial (Fin (cardDef_61 r t + 1)) k}

def aux_sym_6738 {R : Type} [CommRing R] [Algebra k R] (P : E.aux_sym_3628 R) (c : Fin (cardDef_61 r t + 1))
    (y : Fin (cardDef_61 r t + 1) → R) : Prop :=
  (auxDef_2129 r t c ∨ Subsingleton R) ∧ ∃ (x : Fin (r + 1) → R) (u : Fin t → Rˣ) (h : T.aux_sym_6738 (E.proj P) (index r t c).1 x),
    P = D.sec (index r t c).1 R ⟨x, T.aux_sym_4737 h⟩ + E.aux_sym_2624 (.ofMul u) ∧ y = D.aux_sym_313 (index r t c).1 x u

private theorem aux_eq_lem_15181 {R : Type} [CommRing R] [Algebra k R] {P : E.aux_sym_3628 R} {b : Fin (r + 1)}
    {x : Fin (r + 1) → R} (h : T.aux_sym_6738 (E.proj P) b x) :
    ∃ u : Fin t → Rˣ, P = D.sec b R ⟨x, T.aux_sym_4737 h⟩ + E.aux_sym_2624 (.ofMul u) := by
  have h0 : E.proj (P - D.sec b R ⟨x, T.aux_sym_4737 h⟩) = 0 := by
    rw [map_sub, T.ext (D.fld_2431 b R ⟨x, T.aux_sym_4737 h⟩) h, sub_self]
  obtain ⟨u, hu⟩ := (E.exact _).1 h0
  exact ⟨Additive.toMul u, by rw [ofMul_toMul, hu]; abel⟩

private theorem aux_lem_15240 {R : Type} [CommRing R] [Algebra k R] {P : E.aux_sym_3628 R} {c : Fin (cardDef_61 r t + 1)}
    {b : Fin (r + 1)} {x : Fin (r + 1) → R} {u : Fin t → Rˣ} (hc : auxDef_2129 r t c ∨ Subsingleton R)
    (hb : (index r t c).1 = b) (h : T.aux_sym_6738 (E.proj P) b x) (hP : P = D.sec b R ⟨x, T.aux_sym_4737 h⟩ + E.aux_sym_2624 (.ofMul u)) :
    D.aux_sym_6738 P c (D.aux_sym_313 b x u) := by
  subst hb
  exact ⟨hc, x, u, h, hP, rfl⟩

private theorem aux_eq_lem_4247 {R : Type} [CommRing R] [Algebra k R] {Q : T.aux_sym_3628 R} {b : Fin (r + 1)}
    {x : Fin (r + 1) → R} (h : T.aux_sym_6738 Q b x) (u : Fin t → Rˣ) (l : Fin (r + 1)) :
    D.aux_sym_313 b x u ((index r t).symm (b, l, none)) = x l := by
  simp only [aux_sym_313, Equiv.apply_symm_apply, aux_eq_lem_12209, mul_one, D.fld_98 b R Q x h]

private theorem aux_eq_lem_13840 {R : Type} [CommRing R] [Algebra k R] {Q : T.aux_sym_3628 R} {b : Fin (r + 1)}
    {x : Fin (r + 1) → R} (h : T.aux_sym_6738 Q b x) (u : Fin t → Rˣ) (j : Fin t) :
    D.aux_sym_313 b x u ((index r t).symm (b, b, some (j, true))) = u j := by
  simp only [aux_sym_313, Equiv.apply_symm_apply, D.fld_98 b R Q x h, (T.aux_sym_4737 h).1, aux_sym_10923, one_mul]

private theorem aux_eq_lem_8007 {R : Type} [CommRing R] [Algebra k R] {Q : T.aux_sym_3628 R} {b b' : Fin (r + 1)}
    {x x' : Fin (r + 1) → R} (hx : T.aux_sym_6738 Q b x) (hx' : T.aux_sym_6738 Q b' x') {u u' : Fin t → Rˣ}
    (h : D.sec b R ⟨x, T.aux_sym_4737 hx⟩ + E.aux_sym_2624 (.ofMul u) = D.sec b' R ⟨x', T.aux_sym_4737 hx'⟩ + E.aux_sym_2624 (.ofMul u')) :
    D.aux_sym_313 b x u = x b' ^ (D.N + 1) • D.aux_sym_313 b' x' u' := by
  have hd : D.sec b R ⟨x, T.aux_sym_4737 hx⟩ - D.sec b' R ⟨x', T.aux_sym_4737 hx'⟩ = E.aux_sym_2624 (.ofMul (u' / u)) := by
    rw [ofMul_div, map_sub, sub_eq_sub_iff_add_eq_add, h, add_comm]
  have hxx := T.fld_2793 hx hx'
  funext c
  have hp : aux_sym_10923 u' (index r t c).2.2 = aux_sym_10923 (u' / u) (index r t c).2.2 * aux_sym_10923 u (index r t c).2.2 := by
    rw [← eq_of_option_lem_34, div_mul_cancel]
  simp only [aux_sym_313, Pi.smul_apply, smul_eq_mul]
  rw [D.fld_179 b b' R Q x x' hx hx' _ hd, hp, congrFun hxx (index r t c).2.1, Pi.smul_apply, smul_eq_mul]
  ring

section
variable (hT : ∀ j, T.AuxStruct170 j) (hV : D.AuxNs5088 ρ') (hC : D.AuxNs200 ρ')
include hT hV hC

theorem aeval_eq_zero_lem_16 {R : Type} [CommRing R] [Algebra k R] {P : E.aux_sym_3628 R} {j x} (h : D.aux_sym_6738 P j x) :
    x j = 1 ∧ ∀ i, aeval x (ρ' i) = 0 := by
  obtain ⟨hc, x0, u, h0, -, rfl⟩ := h
  refine ⟨?_, hV R _ x0 u (T.aux_sym_4737 h0).1 (T.aux_sym_4737 h0).2⟩
  rcases hc with hc | hc
  · have hj : j = (index r t).symm ((index r t j).1, (index r t j).1, none) :=
      (index r t).injective (by rw [Equiv.apply_symm_apply]; exact Prod.ext rfl (Prod.ext hc.1 hc.2))
    have h2 := D.aux_eq_lem_4247 h0 u (index r t j).1
    rw [← hj] at h2
    rw [h2, (T.aux_sym_4737 h0).1]
  · exact Subsingleton.elim _ _

theorem aux_lem_13345 {R : Type} [CommRing R] [Algebra k R] [Nontrivial R] {P : E.aux_sym_3628 R} {j x} (h : D.aux_sym_6738 P j x) :
    auxDef_2129 r t j :=
  h.1.resolve_right (not_subsingleton R)

theorem exists_of_aeval_lem {R : Type} [CommRing R] [Algebra k R] {j} {x : Fin (cardDef_61 r t + 1) → R}
    (hj : auxDef_2129 r t j) (h1 : x j = 1) (h0 : ∀ i, aeval x (ρ' i) = 0) : ∃ P : E.aux_sym_3628 R, D.aux_sym_6738 P j x := by
  obtain ⟨b, rfl⟩ := (aux_iff_lem_1951 j).1 hj
  obtain ⟨x0, u, hb, hρ, rfl⟩ := hC R b x h1 h0
  have h_step_6366 : T.aux_sym_6738 (E.proj (D.sec b R ⟨x0, hb, hρ⟩ + E.aux_sym_2624 (.ofMul u))) b x0 := by
    rw [map_add, (E.exact (E.aux_sym_2624 (.ofMul u))).2 ⟨_, rfl⟩, add_zero]
    exact D.fld_2431 b R _
  exact ⟨_, D.aux_lem_15240 (Or.inl hj) (congrArg Prod.fst (Equiv.apply_symm_apply _ _)) h_step_6366 rfl⟩

theorem aux_eq_lem_11290 {R : Type} [CommRing R] [Algebra k R] {P Q : E.aux_sym_3628 R} {j x} (hP : D.aux_sym_6738 P j x) (hQ : D.aux_sym_6738 Q j x) :
    P = Q := by
  obtain ⟨-, x0, u, h0, hP, rfl⟩ := hP
  obtain ⟨-, x1, u1, h1, hQ, hxy⟩ := hQ
  have hx : x0 = x1 := funext fun l => by
    have := congrFun hxy ((index r t).symm ((index r t j).1, l, none))
    rwa [D.aux_eq_lem_4247 h0 u, D.aux_eq_lem_4247 h1 u1] at this
  subst hx
  have hu : u = u1 := funext fun m => Units.ext (by
    have := congrFun hxy ((index r t).symm ((index r t j).1, (index r t j).1, some (m, true)))
    rwa [D.aux_eq_lem_13840 h0 u, D.aux_eq_lem_13840 h1 u1] at this)
  subst hu
  exact hP.trans hQ.symm

theorem aux_eq_lem_3979 {R : Type} [CommRing R] [Algebra k R] {P : E.aux_sym_3628 R} {i j x y} (hx : D.aux_sym_6738 P j x)
    (hy : D.aux_sym_6738 P i y) : x = x i • y := by
  have hy1 := (D.aeval_eq_zero_lem_16 hT hV hC hy).1
  obtain ⟨-, x0, u, h0, hP0, rfl⟩ := hx
  obtain ⟨-, x1, u1, h1, hP1, rfl⟩ := hy
  rw [D.aux_eq_lem_8007 h0 h1 (hP0.symm.trans hP1), Pi.smul_apply, hy1, smul_eq_mul, mul_one]

theorem aux_lem_14514 {R : Type} [CommRing R] [Algebra k R] {P : E.aux_sym_3628 R} {i j x} {u : R} (hi : auxDef_2129 r t i)
    (hx : D.aux_sym_6738 P j x) (hu : u * x i = 1) : D.aux_sym_6738 P i (u • x) := by
  obtain ⟨-, x0, w, h0, hP0, rfl⟩ := hx
  obtain ⟨b', rfl⟩ := (aux_iff_lem_1951 i).1 hi
  have hib : index r t ((index r t).symm (b', b', none)) = (b', b', none) := Equiv.apply_symm_apply _ _
  have hxi : D.aux_sym_313 (index r t j).1 x0 w ((index r t).symm (b', b', none)) = x0 b' ^ (D.N + 1) := by
    simp only [aux_sym_313, hib, D.mvpoly_fld_6, aux_eq_lem_12209, mul_one, map_pow, aeval_X]
    ring
  rw [hxi] at hu
  have h1 := T.smul (hT b') h0 (show u * x0 b' ^ D.N * x0 b' = 1 by rw [← hu]; ring)
  obtain ⟨aux_sym_3055, hP1⟩ := D.aux_eq_lem_15181 h1
  rw [D.aux_eq_lem_8007 h0 h1 (hP0.symm.trans hP1), smul_smul, hu, one_smul]
  exact D.aux_lem_15240 (Or.inl hi) (congrArg Prod.fst hib) h1 hP1

theorem of_alg_hom_lem_56 {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) {P : E.aux_sym_3628 R}
    {j x} (h : D.aux_sym_6738 P j x) : D.aux_sym_6738 (E.map f P) j fun l => f (x l) := by
  obtain ⟨hc, x0, u, h0, hP, rfl⟩ := h
  have h1 : T.aux_sym_6738 (E.proj (E.map f P)) (index r t j).1 fun l => f (x0 l) := by
    rw [E.proj_map]
    exact T.aux_sym_8828 f h0
  have hP1 : E.map f P = D.sec (index r t j).1 S ⟨_, T.aux_sym_4737 h1⟩ +
      E.aux_sym_2624 (.ofMul fun m => Units.map (f : R →* S) (u m)) := by
    conv_lhs => rw [hP, map_add, E.alg_hom_fld_16, D.fld_2428 _ R S f _ ⟨_, T.aux_sym_4737 h1⟩ fun l => rfl]
  have hc' : auxDef_2129 r t j ∨ Subsingleton S := hc.imp id fun hR =>
    subsingleton_of_zero_eq_one (by simpa using congrArg f (@Subsingleton.elim R hR 0 1))
  have hu : ∀ ε, aux_sym_10923 (fun m => Units.map (f : R →* S) (u m)) ε = f (aux_sym_10923 u ε) :=
    eq_of_ring_hom_option_lem_6 (f : R →+* S) u
  convert D.aux_lem_15240 hc' rfl h1 hP1 using 1
  funext c
  simp only [aux_sym_313, map_mul, hu]
  rw [comp_aeval_apply]

theorem aux_exists_lem_237 {L : Type} [Field L] [Algebra k L] (P : E.aux_sym_3628 L) : ∃ j x, D.aux_sym_6738 P j x := by
  obtain ⟨b, x0, h0⟩ := T.cover (E.proj P)
  obtain ⟨u, hP⟩ := D.aux_eq_lem_15181 h0
  exact ⟨_, _, D.aux_lem_15240 (Or.inl ((aux_iff_lem_1951 _).2 ⟨b, rfl⟩))
    (congrArg Prod.fst (Equiv.apply_symm_apply _ _)) h0 hP⟩

theorem ideal_alg_hom_iff_lem_3 {R : Type} [CommRing R] [Algebra k R] (P : E.aux_sym_3628 R) (j) : ∃ I : Ideal R,
    ∀ (S : Type) [CommRing S] [Algebra k S] (f : R →ₐ[k] S), (∃ y, D.aux_sym_6738 (E.map f P) j y) ↔ I.map f = ⊤ := by
  by_cases hj : auxDef_2129 r t j
  · obtain ⟨I, hI⟩ := T.isOpen (E.proj P) (index r t j).1
    refine ⟨I, fun S _ _ f => ?_⟩
    rw [← hI S f]
    constructor
    · rintro ⟨y, -, x0, u, h0, -, -⟩
      rw [E.proj_map] at h0
      exact ⟨x0, h0⟩
    · rintro ⟨x0, h0⟩
      rw [← E.proj_map] at h0
      obtain ⟨u, hP⟩ := D.aux_eq_lem_15181 h0
      exact ⟨_, D.aux_lem_15240 (Or.inl hj) rfl h0 hP⟩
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
      obtain ⟨u, hP⟩ := D.aux_eq_lem_15181 h0
      exact ⟨_, D.aux_lem_15240 (Or.inr inferInstance) rfl h0 hP⟩

end

def group (hT : ∀ j, T.AuxStruct170 j) (hV : D.AuxNs5088 ρ') (hC : D.AuxNs200 ρ') : AuxNs3260 ρ' where
  aux_sym_3628 := E.aux_sym_3628
  map := E.map
  map_id := E.map_id
  map_map := E.map_map
  AuxStruct170 := auxDef_2129 r t
  aux_sym_6738 := D.aux_sym_6738
  aux_sym_4737 := D.aeval_eq_zero_lem_16 hT hV hC
  aux_sym_4741 := D.aux_lem_13345 hT hV hC
  aux_sym_4273 := D.exists_of_aeval_lem hT hV hC
  ext := D.aux_eq_lem_11290 hT hV hC
  fld_2793 := D.aux_eq_lem_3979 hT hV hC
  smul := D.aux_lem_14514 hT hV hC
  aux_sym_8828 := D.of_alg_hom_lem_56 hT hV hC
  cover := D.aux_exists_lem_237 hT hV hC
  isOpen := D.ideal_alg_hom_iff_lem_3 hT hV hC

end AuxNs260
end AuxNs3328
end AuxNs3019.AuxNs3294
