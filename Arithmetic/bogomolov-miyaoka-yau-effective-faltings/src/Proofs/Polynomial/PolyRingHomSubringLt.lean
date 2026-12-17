module
public import Proofs.Polynomial.PolyRingHomFinset8
public import Proofs.Polynomial.PolyTraceRingHomEq2
public import Proofs.MvPolynomial.MvpolyPolyRingHomLe8

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {s : AuxNs1294} {R S : Type} [CommRing R] [CommRing S]

theorem AuxNs1294.aux_lt_lem_867 (s : AuxNs1294) (η : s.auxDef_1933) : 0 < s.auxDef_922 η := by
  rcases η with c | v
  · simp [AuxNs1294.auxDef_922]
  · simpa [AuxNs1294.auxDef_922] using s.β.d_pos

theorem AuxNs1294.aux_lem_12650 (s : AuxNs1294) (η : s.auxDef_1933) : s.σ.auxDef_1669 * s.auxDef_922 η < s.auxDef_3911 := by
  have hd := s.β.d_pos
  rcases η with c | v
  · simp only [AuxNs1294.auxDef_922, AuxNs1294.auxDef_3911, Sum.elim_inl, mul_one]
    have := Nat.mul_le_mul_left s.σ.auxDef_1669 hd
    omega
  · simp [AuxNs1294.auxDef_922, AuxNs1294.auxDef_3911]

namespace AuxNs1848

variable (b : AuxNs1848 s R) (f : R →+* S)

theorem aux_eq_lem_865 (c : s.σ.Γ) : (b.ringHomDef_94 f).aux_sym_4716 c = (b.aux_sym_4716 c).map (mapRingHom f) :=
  AuxNs38.eq_of_ring_hom_lem_14 f b.core c

theorem aux_eq_lem_6479 (c : s.σ.Γ) (t : s.σ.aux_sym_4509) : (b.ringHomDef_94 f).aux_sym_1845 c t = (b.aux_sym_1845 c t).map (mapRingHom f) :=
  AuxNs38.eq_of_ring_hom_lem_207 f b.core c t

theorem aux_eq_lem_16441 (i : Fin s.β.r) : (b.ringHomDef_94 f).aux_sym_42 i = f (b.aux_sym_42 i) := rfl

theorem aux_eq_lem_9404 (q : aux_sym_5642 (Fin s.β.r)) : (b.ringHomDef_94 f).aux_sym_177 q = f (b.aux_sym_177 q) := by
  simp only [aux_sym_177, aux_eq_lem_16441, map_mul, map_sub]
  rfl

theorem aux_eq_lem_2691 (η : s.auxDef_1933) : (b.ringHomDef_94 f).auxDef_6200 η = (b.auxDef_6200 η).map f := by
  rcases η with c | v
  · simp [auxDef_6200]
  · simp only [auxDef_6200, Sum.elim_inr]
    exact AuxNs4401.eq_of_ring_hom_lem_428 f b.branch

theorem aux_eq_lem_11793 (η : s.auxDef_1933) : (b.ringHomDef_94 f).aux_decl_415 η = f (b.aux_decl_415 η) := by
  rcases η with c | v
  · simp [aux_decl_415]
  · rfl

theorem aux_eq_lem_15421 (η : s.auxDef_1933) : (b.ringHomDef_94 f).aux_sym_91 η = f (b.aux_sym_91 η) := by
  rcases η with c | v
  · simp [aux_sym_91]
  · simp only [aux_sym_91, Sum.elim_inr, aux_eq_lem_16441, map_sub]

theorem aux_eq_lem_7434 (η : s.auxDef_1933) : (b.ringHomDef_94 f).aux_sym_8676 η = f (b.aux_sym_8676 η) := by
  rcases η with c | v
  · simp [aux_sym_8676]
  · rfl

theorem aux_eq_lem_7837 (η : s.auxDef_1933) : (b.ringHomDef_94 f).aux_sym_4650 η = (b.aux_sym_4650 η).map f := by
  simp only [aux_sym_4650, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C, aux_eq_lem_7434,
    aux_eq_lem_2691, aux_eq_lem_11793]

theorem aux_eq_lem_13974 (η : s.auxDef_1933) :
    (b.ringHomDef_94 f).aux_sym_6956 η = (b.aux_sym_6956 η).map (mapRingHom f) := by
  rcases η with c | v
  · simp only [aux_sym_6956, aux_eq_lem_865, derivative_map, Polynomial.map_pow]
  · have hr : (b.ringHomDef_94 f).aux_sym_177 = fun q => f (b.aux_sym_177 q) := funext (aux_eq_lem_9404 b f)
    simp only [aux_sym_6956, hr, eq_of_ring_hom_lem_299, aux_eq_lem_7837, Polynomial.map_C, coe_mapRingHom,
      Polynomial.map_comp]

theorem aux_eq_lem_13408 (sc : auxDef_12251 s.σ.g → R) (η : s.auxDef_1933) :
    (b.ringHomDef_94 f).aux_sym_288 (fun i => f (sc i)) η = (b.aux_sym_288 sc η).ringHomDef_94 f := by
  simp only [aux_sym_288, AuxNs3029.ringHomDef_94, aux_eq_lem_865, aux_eq_lem_2691, aux_eq_lem_11793, aux_eq_lem_15421,
    aux_eq_lem_7434, AuxNs3029.mk.injEq, true_and]
  refine ⟨rfl, funext fun c => ?_, trivial⟩
  rcases c with i | _ | _
  · simp [aux_eq_lem_6479, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C]
    rfl
  · simp [Polynomial.map_mul, Polynomial.map_C]
  · simp [aux_eq_lem_13974, Polynomial.map_mul, Polynomial.map_C]

theorem aux_eq_lem_13451 (sc : auxDef_12251 s.σ.g → R) (η : s.auxDef_1933) : (b.aux_sym_288 sc η).aux_sym_4650 = b.aux_sym_4650 η := rfl

theorem eq_of_ring_hom_lem_47 {T : Type} [CommRing T] (g : S →+* T) : (b.ringHomDef_94 f).ringHomDef_94 g = b.ringHomDef_94 (g.comp f) := by
  simp only [ringHomDef_94, RingHom.comp_apply, Polynomial.map_map, mapRingHom_comp]

theorem aux_lem_31578 (c : s.σ.Γ) : AuxNs5820 s.σ.auxDef_1669 (b.aux_sym_4716 c) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨Subsingleton.elim _ _, by simp [Subsingleton.elim (b.aux_sym_4716 c) 0]⟩
  · exact of_poly_lem_180 (AuxNs38.poly_lem_7 _ _) (AuxNs38.poly_eq_lem_143 _ _)

theorem aux_lem_20263 (η : s.auxDef_1933) : AuxNs5820 (s.auxDef_922 η) (b.auxDef_6200 η) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨Subsingleton.elim _ _, by simp [Subsingleton.elim (b.auxDef_6200 η) 0]⟩
  rcases η with c | v
  · exact of_poly_lem_180 monic_X (by simp [auxDef_6200, AuxNs1294.auxDef_922])
  · exact of_poly_lem_180 (AuxNs4401.poly_lem_52 _) (AuxNs4401.poly_eq_lem_63 _)

theorem subring_eq_lem_6 : ∃ Z : Set R, Z.Finite ∧ ∀ A : Subring R, Z ⊆ A →
    ∃ b' : AuxNs1848 s A, b'.ringHomDef_94 A.subtype = b := by
  refine ⟨Set.range b.core ∪ Set.range b.branch ∪
      Set.range (fun p : Σ k : AuxNs175 s.σ.g, Fin (auxDef_6044 s.σ.g k.1) × auxDef_43 (k.1 * s.σ.auxDef_1669 ^ 2) =>
        b.left p.1 p.2.1 p.2.2) ∪ {b.U, b.aux_sym_7085, b.q, b.aux_sym_4614} ∪
      ⋃ η, polyCoeffDef_23 (b.aux_sym_9082 η) ∪ coeffDef_19 (b.denom η) ∪ coeffDef_19 (b.fld_1956 η), ?_, fun A hA => ?_⟩
  · exact ((((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.toFinite _)).union (Set.finite_iUnion fun η =>
        ((of_poly_lem_76 _).union (of_poly_lem_269 _)).union (of_poly_lem_269 _))
  choose cof h_step_26664 using fun η => poly_eq_of_subring_lem (A := A) (q := b.aux_sym_9082 η) fun x hx =>
    hA (Or.inr (Set.mem_iUnion.2 ⟨η, Or.inl (Or.inl hx)⟩))
  choose den hden using fun η => aux_eq_lem_14136 (A := A) (q := b.denom η) fun x hx =>
    hA (Or.inr (Set.mem_iUnion.2 ⟨η, Or.inl (Or.inr hx)⟩))
  choose aux_sym_7314 hwit using fun η => aux_eq_lem_14136 (A := A) (q := b.fld_1956 η) fun x hx =>
    hA (Or.inr (Set.mem_iUnion.2 ⟨η, Or.inr hx⟩))
  refine ⟨⟨fun l => ⟨b.core l, hA (Or.inl (Or.inl (Or.inl (Or.inl ⟨l, rfl⟩))))⟩,
    fun l => ⟨b.branch l, hA (Or.inl (Or.inl (Or.inl (Or.inr ⟨l, rfl⟩))))⟩,
    fun k a c => ⟨b.left k a c, hA (Or.inl (Or.inl (Or.inr ⟨⟨k, a, c⟩, rfl⟩)))⟩,
    ⟨b.U, hA (Or.inl (Or.inr (Or.inl rfl)))⟩, ⟨b.aux_sym_7085, hA (Or.inl (Or.inr (Or.inr (Or.inl rfl))))⟩,
    ⟨b.q, hA (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩,
    ⟨b.aux_sym_4614, hA (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))⟩, cof, den, aux_sym_7314, b.fld_462⟩, ?_⟩
  simp only [ringHomDef_94, h_step_26664, hden, hwit]
  rfl

variable {b}

theorem aux_lem_11303 (h : AuxNs4401.AuxNs364 b.branch b.core) (sc : auxDef_12251 s.σ.g → R) (η : s.auxDef_1933) :
    (b.aux_sym_288 sc η).AuxNs1637 s.σ.auxDef_1669 (s.auxDef_922 η) := by
  refine ⟨b.aux_lem_31578 _, b.aux_lem_20263 η, ?_⟩
  rcases η with c | v
  · simp [aux_sym_288, aux_sym_91, aux_sym_8676]
  · exact h.inverse _ _ (Ne.symm v.2.1)

private theorem aux_lem_11786 (η : s.auxDef_1933) :
    (b.aux_sym_9082 η * (derivative (b.aux_sym_4716 (s.auxDef_10157 η)) ^ s.σ.auxDef_1669 * C (derivative (b.auxDef_6200 η))) -
      C (C (b.aux_sym_91 η)) * b.aux_sym_6956 η * C ((b.denom η).comp (b.aux_sym_4650 η))).map (mapRingHom f) =
    (b.ringHomDef_94 f).aux_sym_9082 η * (derivative ((b.ringHomDef_94 f).aux_sym_4716 (s.auxDef_10157 η)) ^ s.σ.auxDef_1669 *
      C (derivative ((b.ringHomDef_94 f).auxDef_6200 η))) - C (C ((b.ringHomDef_94 f).aux_sym_91 η)) * (b.ringHomDef_94 f).aux_sym_6956 η *
      C (((b.ringHomDef_94 f).denom η).comp ((b.ringHomDef_94 f).aux_sym_4650 η)) := by
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, coe_mapRingHom,
    derivative_map, aux_eq_lem_865, aux_eq_lem_2691, aux_eq_lem_15421, aux_eq_lem_13974, aux_eq_lem_7837,
    Polynomial.map_comp]
  rfl

theorem AuxNs5487.map (h : b.AuxNs5487) : (b.ringHomDef_94 f).AuxNs5487 := by
  refine ⟨h.core.map f, h.branch.map f, fun k => (h.independent k).map f, ?_, ?_, fun η => (h.nonzero η).map f,
    fun η => ?_⟩
  · change f b.U * f b.aux_sym_7085 = 1
    rw [← map_mul, h.fld_1939, map_one]
  · change f b.q * f b.aux_sym_4614 = 1
    rw [← map_mul, h.fld_2027, map_one]
  · have := Polynomial.map_dvd (mapRingHom f) (h.aux_sym_9082 η)
    rw [aux_lem_11786, ← aux_eq_lem_865] at this
    exact this

private theorem ne_zero_of_ring_hom_lem_9 {Ω : Type*} {T : Ω → Type} [∀ o, CommRing (T o)]
    {f : ∀ o, R →+* T o} (hf : AuxNs2235 f) :
    ∃ o : {r : R // r ≠ 0} → Ω, AuxNs2235 fun r => f (o r) := by
  have hex : ∀ r : {r : R // r ≠ 0}, ∃ o, f o r.1 ≠ 0 := fun r =>
    not_forall.1 fun hr => r.2 (hf _ hr)
  choose o ho using hex
  refine ⟨o, fun r hr => ?_⟩
  by_contra h0
  exact ho ⟨r, h0⟩ (hr ⟨r, h0⟩)

theorem AuxNs5487.of_ring_hom_lem_44 {Ω : Type*} {T : Ω → Type} [∀ o, CommRing (T o)] {f : ∀ o, R →+* T o}
    (hf : AuxNs2235 f) (h : ∀ o, (b.ringHomDef_94 (f o)).AuxNs5487) : b.AuxNs5487 := by
  obtain ⟨o, ho⟩ := ne_zero_of_ring_hom_lem_9 hf
  refine ⟨?_, ?_, fun k => ?_, ?_, ?_, fun η => ?_, fun η => ?_⟩
  · exact (AuxNs38.aux_lem_13298 (ι := s.σ.AuxInd2) id).of_ring_hom_lem_44 _ ho (x := b.core) fun r => (h (o r)).core
  · exact (AuxNs4401.aux_lem_1444 (ι := s.σ.AuxInd2 ⊕ s.β.CoeffInd) Sum.inl Sum.inr).of_ring_hom_lem_44 _ ho
      (x := Sum.elim b.core b.branch) fun r => (h (o r)).branch
  · exact (AuxNs38.aux_lem_18147 (ι := s.σ.AuxInd2 ⊕ Fin (auxDef_6044 s.σ.g k.1) × auxDef_43 (k.1 * s.σ.auxDef_1669 ^ 2))
      (fun a => s.basis ⟨k, a⟩) Sum.inl fun a q => Sum.inr (a, q)).of_ring_hom_lem_44 _ ho
      (x := Sum.elim b.core fun p => b.left k p.1 p.2) fun r => (h (o r)).independent k
  · refine hf.eq fun o => ?_
    rw [map_mul, map_one]
    exact (h o).fld_1939
  · refine hf.eq fun o => ?_
    rw [map_mul, map_one]
    exact (h o).fld_2027
  · exact hf.of_poly_lem_214 fun o => (h o).nonzero η
  · refine hf.polynomial.aux_sym_148 (AuxNs38.poly_lem_7 _ _) fun o => ?_
    rw [aux_lem_11786, ← aux_eq_lem_865]
    exact (h o).aux_sym_9082 η

end AuxNs1848

end aux_sym_5167.aux_sym_3096
