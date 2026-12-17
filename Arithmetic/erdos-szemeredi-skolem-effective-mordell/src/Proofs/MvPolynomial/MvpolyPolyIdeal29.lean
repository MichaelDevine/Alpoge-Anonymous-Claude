module
public import Proofs.Polynomial.PolyFinsetCoeff5
public import Proofs.Polynomial.PolyAlgHomFinsetEq2
public import Proofs.MvPolynomial.MvpolyFinsetCoeff12
public import Proofs.Polynomial.PolyRingHomSubalgebra

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096
open aux_sym_5167.V.aux_sym_7037 Polynomial
open scoped Polynomial.Bivariate

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]

def AuxNs3129 (ν : AuxStruct2 R) (s : ℕ) (π : R →+* A) (φ : R →+* B) : Prop := ∀ r, ν.size r ≤ s → φ r = 0 → π r = 0

private def polyFinsetCoeffDef_3 (n : ℕ) (P : R[X]) : R[X] := X ^ n + ∑ j ∈ Finset.range n, C (P.coeff j) * X ^ j

private theorem coeff_lt_of_poly_lem_3 (n k : ℕ) (P : R[X]) :
    (polyFinsetCoeffDef_3 n P).coeff k = (if k = n then 1 else 0) + if k < n then P.coeff k else 0 := by
  simp only [polyFinsetCoeffDef_3, coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq,
    Finset.mem_range]

private theorem of_poly_lem_139 (n : ℕ) (P : R[X]) : AuxNs5820 n (polyFinsetCoeffDef_3 n P) := by
  refine ⟨by simp [coeff_lt_of_poly_lem_3], ?_⟩
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  simp [coeff_lt_of_poly_lem_3, show k ≠ n by omega, show ¬k < n by omega]

private theorem eq_of_poly_ring_hom_lem_9 {S : Type} [CommRing S] (f : R →+* S) {n : ℕ} {P : R[X]} (hm : AuxNs5820 n (P.map f)) :
    (polyFinsetCoeffDef_3 n P).map f = P.map f := by
  ext k
  rw [coeff_map, coeff_lt_of_poly_lem_3, coeff_map]
  rcases lt_trichotomy k n with hk | rfl | hk
  · simp [hk, hk.ne]
  · rw [← coeff_map, hm.1]
    simp
  · rw [← coeff_map, coeff_eq_zero_of_natDegree_lt (hm.2.trans_lt hk)]
    simp [hk.ne', show ¬k < n by omega]

private theorem sum_eq_of_poly_ring_hom_lem_2 {S : Type} [CommRing S] (f : R →+* S) {d : ℕ} (L : auxDef_43 d → R)
    (u : R[X][Y]) : ∑ q, f (L q) * polyCoeffDef_55 d (u.map (mapRingHom f)) q = f (∑ q, L q * polyCoeffDef_55 d u q) := by
  simp [polyCoeffDef_55, coeff_map, map_sum]

private theorem eq_of_ring_hom_lem_2 {S : Type} [CommRing S] (f : R →+* S) (p : Prop) [Decidable p] :
    f (if p then 1 else 0) = if p then 1 else 0 := by
  split_ifs <;> simp

namespace AuxNs3129

variable {ν : AuxStruct2 R} {π : R →+* A} {φ : R →+* B}

theorem mono {s s' : ℕ} (h : AuxNs3129 ν s π φ) (hs : s' ≤ s) : AuxNs3129 ν s' π φ := fun r hr => h r (hr.trans hs)

variable {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i j b n : ℕ}
include hG

theorem aux_decl_44 (h : AuxNs3129 ν (G^[j] b) π φ) (hij : i ≤ j) : AuxNs3129 ν (G^[i] b) π φ :=
  h.mono (hG.aux_sym_3857 hij le_rfl)

theorem eq (h : AuxNs3129 ν (G^[i + 1] b) π φ) {x y : R} (hx : ν.size x ≤ G^[i] b) (hy : ν.size y ≤ G^[i] b)
    (hxy : φ x = φ y) : π x = π y := by
  have hxy' := h (x - y) (ν.aux_lem_490 hG hx hy) (by rw [map_sub, hxy, sub_self])
  rwa [map_sub, sub_eq_zero] at hxy'

theorem aux_decl_80 (h : AuxNs3129 ν (G^[i + 1] b) π φ) : AuxNs3129 ν.aux_decl_80 (G^[i] b) (mapRingHom π) (mapRingHom φ) := by
  intro p hp hφ
  ext k
  rw [coe_mapRingHom, coeff_map, coeff_zero]
  refine h _ (ν.aux_le_lem_10105 hG hp k) ?_
  have hk := congrArg (fun r : B[X] => r.coeff k) hφ
  simpa [coeff_map] using hk

theorem aux_lem_9633 (h : AuxNs3129 ν (G^[i + 2] b) π φ) {p q : R[X]} (hp : ν.aux_decl_80.size p ≤ G^[i] b)
    (hq : ν.aux_decl_80.size q ≤ G^[i] b) (hpq : p.map φ = q.map φ) : p.map π = q.map π := by
  have hk := (h.aux_decl_80 hG (i := i + 1)).eq hG hp hq (by simpa using hpq)
  simpa using hk

theorem poly_le_lem_3 (h : AuxNs3129 ν (G^[i + 1] b) π φ) {q : R[X]} (hq : ν.aux_decl_80.size q ≤ G^[i] b)
    (hn : (q.map φ).natDegree ≤ n) : (q.map π).natDegree ≤ n := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero] at hn ⊢
  intro N hN
  rw [coeff_map]
  refine h _ (ν.aux_le_lem_10105 hG hq N) ?_
  rw [← coeff_map]
  exact hn N hN

theorem of_poly_lem_288 (h : AuxNs3129 ν (G^[i + 2] b) π φ) {q : R[X]} (hq : ν.aux_decl_80.size q ≤ G^[i] b)
    (hn : AuxNs5820 n (q.map φ)) : AuxNs5820 n (q.map π) := by
  refine ⟨?_, (h.aux_decl_44 hG (i := i + 1) (by omega)).poly_le_lem_3 hG hq hn.2⟩
  have hk := h.eq hG (i := i + 1) (ν.aux_le_lem_10105 hG hq n) (ν.aux_sym_95 hG) (by rw [← coeff_map, hn.1, map_one])
  rw [coeff_map, hk, map_one]

theorem of_poly_lem_214 (h : AuxNs3129 ν (G^[i + 3] b) π φ) {l q : R[X]} (hl : ν.aux_decl_80.size l ≤ G^[i] b)
    (hq : ν.aux_decl_80.size q ≤ G^[i] b) (hn : AuxNs6744 n (l.map φ) (q.map φ)) :
    AuxNs6744 n (l.map π) (q.map π) := by
  unfold AuxNs6744 at hn ⊢
  rw [← Polynomial.map_mul, coeff_map] at hn ⊢
  have hk := h.eq hG (i := i + 2) (ν.aux_le_lem_10105 hG (ν.aux_decl_80.aux_sym_351 hG hl hq) n) (ν.aux_sym_95 hG) (by rw [hn, map_one])
  rw [hk, map_one]

theorem of_poly_lem_108 (h : AuxNs3129 ν (G^[i + 9] b) π φ) {P E : R[X]} (hm : P.Monic) (hP : ν.aux_decl_80.size P ≤ G^[i] b)
    (hE : ν.aux_decl_80.size E ≤ G^[i] b) (hd : P.map φ ∣ E.map φ) : P.map π ∣ E.map π := by
  have hk := h.aux_decl_80 hG (i := i + 8) (E %ₘ P) (ν.aux_le_lem_7101 hG hE hP) (by
    rw [coe_mapRingHom, map_modByMonic _ hm]
    exact (modByMonic_eq_zero_iff_dvd (hm.map _)).2 hd)
  rw [coe_mapRingHom, map_modByMonic _ hm] at hk
  exact (modByMonic_eq_zero_iff_dvd (hm.map _)).1 hk

theorem of_poly_lem_168 (h : AuxNs3129 ν (G^[i + 14] b) π φ) {P E : R[X]} (hm : AuxNs5820 n (P.map φ)) (hn : n ≤ G^[i] b)
    (hP : ν.aux_decl_80.size P ≤ G^[i] b) (hE : ν.aux_decl_80.size E ≤ G^[i] b) (hd : P.map φ ∣ E.map φ) :
    P.map π ∣ E.map π := by
  have hπ : AuxNs5820 n (P.map π) := (h.aux_decl_44 hG (i := i + 2) (by omega)).of_poly_lem_288 hG hP hm
  have hP' : ν.aux_decl_80.size (polyFinsetCoeffDef_3 n P) ≤ G^[i + 2] b := by
    refine ν.le_of_poly_coeff_lem_19 hG (i := i + 1) ((of_poly_lem_139 n P).2.trans (hG.up hn (by omega))) fun k => ?_
    rw [coeff_lt_of_poly_lem_3]
    rcases lt_trichotomy k n with hk | rfl | hk
    · simpa [hk, hk.ne] using ν.aux_le_lem_10105 hG hP k
    · simp
    · simp [hk.ne', show ¬k < n by omega]
  have hd' := (h.aux_decl_44 hG (i := i + 11) (by omega)).of_poly_lem_108 hG (i := i + 2) (of_poly_lem_139 n P).aux_decl_332 hP'
    (hG.up hE (by omega)) (by rwa [eq_of_poly_ring_hom_lem_9 φ hm])
  rwa [eq_of_poly_ring_hom_lem_9 π hπ] at hd'

theorem of_poly_lem_42 (h : AuxNs3129 ν (G^[i + 10] b) π φ) {P E : R[X][Y]} (hm : P.Monic) (hP : ν.aux_sym_3472.size P ≤ G^[i] b)
    (hE : ν.aux_sym_3472.size E ≤ G^[i] b) (hd : P.map (mapRingHom φ) ∣ E.map (mapRingHom φ)) :
    P.map (mapRingHom π) ∣ E.map (mapRingHom π) := by
  exact (h.aux_decl_80 hG (i := i + 9)).of_poly_lem_108 hG hm hP hE hd

theorem aux_lem_441 (h : AuxNs3129 ν (G^[i + 6] b) π φ) {α : Type} [DecidableEq α] {d : ℕ} {L : α → auxDef_43 d → R}
    {v : α → R[X][Y]} (hd : d ≤ G^[i] b) (hL : ∀ a t, ν.size (L a t) ≤ G^[i] b)
    (aux_sym_6589 : ∀ a, ν.aux_sym_3472.size (v a) ≤ G^[i] b)
    (hφ : AuxNs4957 (fun a t => φ (L a t)) fun a => (v a).map (mapRingHom φ)) :
    AuxNs4957 (fun a t => π (L a t)) fun a => (v a).map (mapRingHom π) := by
  intro a c
  have hcard : (Finset.univ : Finset (auxDef_43 d)).card ≤ G^[i + 4] b :=
    hG.up (hG.finset_card_le_lem_81 (hG.card_le_lem_87 hd)) (by omega)
  have hx : ν.size (∑ q, L a q * polyCoeffDef_55 d (v c) q) ≤ G^[i + 5] b :=
    ν.aux_lem_504 hG (i := i + 4) hcard fun q _ => ν.aux_sym_351 hG (i := i + 3) (hG.up (hL a q) (by omega))
      (hG.up (ν.aux_le_lem_9052 hG (aux_sym_6589 c) q) (by omega))
  have hy : ν.size (if a = c then (1 : R) else 0) ≤ G^[i + 5] b := ν.aux_le_lem_6902 hG (ν.aux_sym_95 hG) (ν.aux_le_lem_111 hG)
  have hxy := h.eq hG (i := i + 5) hx hy (by rw [← sum_eq_of_poly_ring_hom_lem_2, eq_of_ring_hom_lem_2]; exact hφ a c)
  show ∑ q, π (L a q) * polyCoeffDef_55 d ((v c).map (mapRingHom π)) q = if a = c then 1 else 0
  rw [sum_eq_of_poly_ring_hom_lem_2, hxy, eq_of_ring_hom_lem_2]

end AuxNs3129

section Relations
variable {ι : Type} (t : ι → B) (s : ℕ)

def mvpolyAevalDef_101 : Set (MvPolynomial ι ℤ) := {q | aux_sym_388 s q ∧ MvPolynomial.aeval t q = 0}

theorem mvpoly_ideal_eq_zero_lem : ∀ q ∈ Ideal.span (mvpolyAevalDef_101 t s), MvPolynomial.aeval t q = 0 := by
  intro q hq
  have hle : Ideal.span (mvpolyAevalDef_101 t s) ≤ RingHom.ker (MvPolynomial.aeval t : MvPolynomial ι ℤ →ₐ[ℤ] B) :=
    Ideal.span_le.2 fun r hr => RingHom.mem_ker.2 hr.2
  exact RingHom.mem_ker.1 (hle hq)

theorem mvpoly_ideal_lem_3 : AuxNs3129 (mvpolyDef_84 ι) s (Ideal.Quotient.mk (Ideal.span (mvpolyAevalDef_101 t s)))
    (MvPolynomial.aeval t : MvPolynomial ι ℤ →ₐ[ℤ] B).toRingHom := by
  intro r hr hφ
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨iff_of_mvpoly_lem_32.1 hr, hφ⟩)

end Relations

end aux_sym_5167.aux_sym_3096
