module
public import Proofs.Polynomial.PolyLe2
public import Proofs.Polynomial.PolyTraceRingHom4
public import Proofs.WittVector.WittIntermediateFieldPoly2
import all Proofs.WittVector.WittIntermediateFieldPoly2

@[expose] public section

noncomputable section

open aux_sym_4249 aux_sym_6463.V AuxNs4718 Polynomial IntermediateField Module aux_sym_5167.aux_sym_3096.AuxNs2295 aux_sym_5167.V.aux_sym_7037
open scoped WithZero Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {s : AuxNs1294} {A : Type} [CommRing A] {u : AuxNs1848 s A} {P : AuxNs484 A} {c c' : s.σ.Γ} {e : ℕ}
  {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b : ℕ}
include hG

private theorem le_of_poly_lem_101 {l : ℕ} {Q : A[X][Y]} (hQ : (auxDef_12916 A).aux_sym_3472.size Q ≤ G^[l] b) :
    auxDef_811 Q ≤ G^[l + 2] b := by
  have h1 : Q.natDegree ≤ G^[l] b := (auxDef_12916 A).aux_decl_80.poly_le_lem_3 hG hQ
  have h2 : (Q.support.sup fun k => (Q.coeff k).natDegree) ≤ G^[l + 1] b := Finset.sup_le fun k _ => by
    have := (auxDef_12916 A).aux_decl_80.aux_le_lem_10105 hG hQ k
    rwa [poly_eq_lem_38] at this
  exact hG.aux_sym_266 (i := l + 1) (hG.up h1 (by omega)) h2

theorem AuxNs484.AuxNs5487.prime_le_lem_2 (h : P.AuxNs5487 u c c' e) (he₀ : 0 < e) (he : e ≤ G^[i] b)
    (hs : s.AuxNs5898 (G^[i] b)) (hu : u.AuxNs5898 (auxDef_12916 A) (G^[i] b)) (hP : P.AuxNs5898 (auxDef_12916 A) (G^[i] b)) :
    ∃ k ≤ G^[i + 50] b, ∀ (p : ℕ) [Fact p.Prime] (j j' : auxDef_13761 s.σ.g) (m : ℕ), j.1.1 * m + j'.1.1 = p + 1 →
      ∃ r ∈ submoduleDef_114 p (P.aux_sym_69 u c e) (k * p), ∀ (x : AuxNs2342 p A) (C : AuxNs4184 u x),
        C.auxDef_4657 j j' m = r x := by
  classical
  set N : auxDef_13761 s.σ.g → A[X][Y] := fun j => u.aux_sym_1845 c (s.basis j) %ₘ u.aux_sym_4716 c with hN
  have hE := hu.aux_le_lem_1197 hG hs c
  have h_step_3918 : ∀ j, auxDef_811 (N j) ≤ G^[i + 20] b := fun j =>
    le_of_poly_lem_101 hG ((auxDef_12916 A).aux_decl_80.aux_le_lem_7101 hG (hu.aux_le_lem_2444 hG hs c (s.basis j)) hE)
  have h_step_24047 : auxDef_811 (u.aux_sym_4716 c) ≤ G^[i + 20] b := hG.up (le_of_poly_lem_101 hG hE) (by omega)
  have hnum : auxDef_811 P.num ≤ G^[i + 20] b := hG.up (le_of_poly_lem_101 hG hP.num) (by omega)
  have hden : auxDef_811 P.den ≤ G^[i + 20] b := hG.up (le_of_poly_lem_101 hG hP.den) (by omega)
  have hpc : auxDef_811 P.fld_2484 ≤ G^[i + 20] b := hG.up (le_of_poly_lem_101 hG hP.fld_2484) (by omega)
  have hwc : auxDef_811 P.fld_918 ≤ G^[i + 20] b :=
    hG.up (le_of_poly_lem_101 hG hP.fld_918) (by omega)
  have hn : P.n.natDegree ≤ G^[i + 20] b := by
    have := hP.poly
    rw [poly_eq_lem_38] at this
    exact hG.up this (by omega)
  have ha : P.a.natDegree ≤ G^[i + 20] b := by
    have := hP.inverse
    rw [poly_eq_lem_38] at this
    exact hG.up this (by omega)
  have hpn : (P.polyCoeffDef_32 ^ e).natDegree ≤ G^[i + 20] b := by
    have := (auxDef_12916 A).aux_decl_80.aux_sym_32 hG (hP.aux_le_lem_363 hG) (hG.up he (by omega))
    rw [poly_eq_lem_38] at this
    exact hG.up this (by omega)
  have aux_sym_1538 : 1 ≤ G^[i + 20] b := hG.aux_sym_95
  have hk : 14 * (G^[i + 20] b * (G^[i + 20] b + 1) ^ 2) + 1 ≤ G^[i + 50] b := by
    have h1 : G^[i + 20] b + 1 ≤ G^[i + 21] b := hG.aux_le_lem_105 le_rfl
    have h2 : (G^[i + 20] b + 1) ^ 2 ≤ G^[i + 22] b := by
      rw [sq]
      exact hG.aux_sym_351 h1 h1
    have h3 : G^[i + 20] b * (G^[i + 20] b + 1) ^ 2 ≤ G^[i + 23] b :=
      hG.aux_sym_351 (i := i + 22) (hG.up le_rfl (by omega)) h2
    have h4 : 14 * (G^[i + 20] b * (G^[i + 20] b + 1) ^ 2) ≤ G^[i + 24] b :=
      hG.aux_sym_351 (i := i + 23) (hG.aux_le_lem_107 (i := i + 21) (by norm_num)) h3
    exact hG.up (hG.aux_le_lem_105 h4) (by omega)
  generalize G^[i + 20] b = d at h_step_3918 h_step_24047 hnum hden hpc hwc hn ha hpn aux_sym_1538 hk
  refine ⟨14 * (d * (d + 1) ^ 2) + 1, hk, fun p _ j j' m hm => ?_⟩
  set Z := P.aux_sym_69 u c e with h_step_28647
  by_cases aux_sym_8036 : IsEmpty (AuxNs2342 p A)
  · exact ⟨0, zero_mem _, fun x => aux_sym_8036.elim x⟩
  have : Nonempty (AuxNs2342 p A) := not_isEmpty_iff.1 aux_sym_8036
  obtain ⟨g, hg0, hg1, hgt⟩ := ring_hom_eq_of_prime_lem_3 p A
  set Φ := submoduleDef_138 p Z with hΦ
  have hZ2 : ∀ {Q : A[X][Y]}, polyCoeffDef_23 Q ⊆ polyCoeffDef_23 (u.aux_sym_4716 c) ∪ polyCoeffDef_23 P.num ∪ polyCoeffDef_23 P.den ∪
      polyCoeffDef_23 P.fld_2484 ∪ polyCoeffDef_23 P.fld_918 ∪ coeffDef_19 P.n ∪ coeffDef_19 P.a ∪
        coeffDef_19 (P.polyCoeffDef_32 ^ e) ∪ ⋃ i, polyCoeffDef_23 (u.aux_sym_1845 c (s.basis i) %ₘ u.aux_sym_4716 c) → polyCoeffDef_23 Q ⊆ Z :=
    fun hQ => hQ.trans (Set.subset_insert _ _)
  have aux_sym_1266 : ∀ {q : A[X]}, coeffDef_19 q ⊆ polyCoeffDef_23 (u.aux_sym_4716 c) ∪ polyCoeffDef_23 P.num ∪ polyCoeffDef_23 P.den ∪
      polyCoeffDef_23 P.fld_2484 ∪ polyCoeffDef_23 P.fld_918 ∪ coeffDef_19 P.n ∪ coeffDef_19 P.a ∪
        coeffDef_19 (P.polyCoeffDef_32 ^ e) ∪ ⋃ i, polyCoeffDef_23 (u.aux_sym_1845 c (s.basis i) %ₘ u.aux_sym_4716 c) → coeffDef_19 q ⊆ Z :=
    fun hQ => hQ.trans (Set.subset_insert _ _)
  have h_step_1054 : ∀ a ∈ Z, aux_decl_236 p a ∈ Φ.F d 0 := fun a ha => by
    rw [hΦ, aux_iff_lem_211]
    exact aux_lem_8859 subset_rfl (by omega) (aux_mem_lem_2674 ha)
  have hZc : ∀ a ∈ Z, (wittRingHomCoeffDef.comp g) a ∈ Φ.F d 0 := fun a ha => by
    rw [RingHom.comp_apply, hg0]
    exact h_step_1054 a ha
  have h_step_10824 : ∀ a ∈ Z, g a ∈ (Φ.aux_decl_826 p).F d 0 := fun a ha => by
    refine AuxNs6441.aux_iff_lem_1776.2 ⟨by rw [hg0]; exact h_step_1054 a ha, ?_⟩
    rw [hg1, show ((p : ℤ) * d) = ((p * d : ℕ) : ℤ) by push_cast; ring, hΦ, aux_iff_lem_211]
    exact aux_lem_8859 subset_rfl (by nlinarith) (aux_mem_lem_266 ha)
  set D := P.ringHomDef_7 u c e g with h_step_7547
  have h_step_40784 : D.G.Monic := (AuxNs38.poly_lem_7 u.core c).map _
  have hm' : D.m.Monic := (h.aux_sym_9797.aux_decl_332.pow e).map _
  have hD : D.AuxNs2282 Φ d := by
    refine ⟨of_poly_ring_hom_lem_20 h_step_10824 (hZ2 ?_) (by omega), of_poly_ring_hom_lem_20 h_step_10824 (hZ2 ?_) (by omega),
      of_poly_ring_hom_lem_20 h_step_10824 (hZ2 ?_) (by omega), of_poly_ring_hom_lem_4 hZc (aux_sym_1266 ?_) (by omega),
      of_poly_ring_hom_lem_4 hZc (aux_sym_1266 ?_) (by omega), of_poly_ring_hom_lem_4 hZc (aux_sym_1266 ?_) (by omega),
      of_poly_ring_hom_lem_20 hZc (hZ2 ?_) (by omega)⟩ <;> intro a ha <;> simp only [Set.mem_union] <;> tauto
  have h_step_16038 : ∀ i, Φ.AuxNs2282 d ((N i).map (mapRingHom (aux_decl_236 p))) := fun i =>
    of_poly_ring_hom_lem_20 h_step_1054 (hZ2 fun a ha => Set.mem_union_right _ (Set.mem_iUnion.2 ⟨i, ha⟩)) (h_step_3918 i)
  have hPb : Φ.AuxNs2282 d (P.fld_2484.map (mapRingHom (aux_decl_236 p))) :=
    of_poly_ring_hom_lem_20 h_step_1054 (hZ2 fun a ha => by simp only [Set.mem_union]; tauto) (by omega)
  set B := (P.polyDef_16 u c j j' m (p + 1)).map (mapRingHom (aux_decl_236 p)) with h_step_18648
  have hB : B ∈ (Φ.aux_sym_3472 d).F (m * (d * (d + 1) ^ 2) + d * (d + 1) ^ 2 + (p + 1) * (d * (d + 1) ^ 2)) 0 := by
    have h1 := (Φ.aux_sym_3472 d).mul_mem ((Φ.aux_sym_3472 d).mul_mem ((Φ.aux_sym_3472 d).aux_lem_26 (h_step_16038 j).mem_of_poly_lem_30 m)
      (h_step_16038 j').mem_of_poly_lem_30) ((Φ.aux_sym_3472 d).aux_lem_26 hPb.mem_of_poly_lem_30 (p + 1))
    rw [h_step_18648, AuxNs484.polyDef_16, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_pow]
    exact (Φ.aux_sym_3472 d).aux_mem_lem_26 h1 (le_of_eq (by push_cast; ring)) (by simp)
  have hr := AuxNs580.aux_sym_1144 hD h_step_40784 hm' hB (p + 1)
  have hp2 := (Fact.out : p.Prime).two_le
  have h_step_28542 : 4 ≤ j.1.1 := (Finset.mem_Icc.1 j.1.2).1
  have h_step_53195 : 4 * m ≤ p + 1 := (Nat.mul_le_mul_right m h_step_28542).trans (by omega)
  have hmp : (m : ℤ) + p + 2 ≤ 4 * p := by omega
  have hD0 : (0 : ℤ) ≤ (d : ℤ) * ((d : ℤ) + 1) ^ 2 := by positivity
  have hr' : D.aux_sym_42 B (p + 1) ∈ Φ.F ((14 * (d * (d + 1) ^ 2) * p : ℕ) : ℤ) 1 := by
    refine Φ.aux_mem_lem_26 hr ?_ le_rfl
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hmp hD0]
  rw [hΦ, aux_iff_lem_211] at hr'
  refine ⟨D.aux_sym_42 B (p + 1), aux_lem_8859 subset_rfl (le_of_eq (by ring)) hr', fun x C => ?_⟩
  rw [h.aux_eq_lem_10362 he₀ C hm]
  set ev := Pi.evalRingHom (fun _ : AuxNs2342 p A => aux_sym_1256.aux_sym_7932 p) x with aux_sym_398
  have hz : ev.comp (wittRingHomCoeffDef.comp g) = wittRingHomCoeffDef.comp x.auxDef_48 := by
    rw [x.aux_eq_lem_15469]
    refine RingHom.ext fun a => ?_
    simp [aux_sym_398, hg0, AuxNs2342.aux_sym_269, WittVector.constantCoeff_apply]
  have hgx : (aux_decl_402 ev).comp g = x.auxDef_48 := hgt x
  have h_step_14152 : D.aux_decl_402 ev = P.ringHomDef_7 u c e x.auxDef_48 := by
    simp only [h_step_7547, AuxNs580.aux_decl_402, AuxNs484.ringHomDef_7, ringHomDef_71, Polynomial.map_map, mapRingHom_comp, hgx, hz]
  have h_step_24503 : B.map (mapRingHom ev) = (P.polyDef_16 u c j j' m (p + 1)).map (mapRingHom x.aux_sym_269) := by
    rw [h_step_18648, Polynomial.map_map, mapRingHom_comp]
    rfl
  change _ = ev (D.aux_sym_42 B (p + 1))
  rw [AuxNs580.eq_of_ring_hom_lem_333 D h_step_40784 hm' ev B (p + 1), h_step_14152, h_step_24503]

end aux_sym_5167.aux_sym_3096
