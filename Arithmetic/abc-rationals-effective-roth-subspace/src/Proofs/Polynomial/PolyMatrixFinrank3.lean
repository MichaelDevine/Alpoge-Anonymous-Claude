import Mathlib
import Proofs.Polynomial.PolyRingHomFinset13

noncomputable section

namespace aux_sym_4781

open Polynomial

section
variable {R : Type} [CommRing R]

def auxDef_1025 (a N : ℕ) : ℕ := (N - 1 + 1) * (a * N + 1) + (2 * N + 1) * (2 * a * N + 1)

def auxDef_12864 (a N : ℕ) : ℕ := (N - 1 + 1) * (a * N + 1) + (N - 1 + 1) * (a * N + 1)

def polyMatrixDef_7 (a N : ℕ) (G : R[X][X]) :
    Matrix (Fin ((3 * N + 1) * (3 * a * N + 1))) (Fin (auxDef_1025 a N)) R := fun o c =>
  auxDef_1910
    (Fin.addCases (motive := fun _ => R[X][X])
      (fun aux_sym_1945 => polyDef_202 G (aux_decl_703 (auxDef_7119 (N - 1) (a * N) aux_sym_1945)))
      (fun aux_sym_4323 => -(G * aux_decl_703 (auxDef_7119 (2 * N) (2 * a * N) aux_sym_4323))) c)
    (auxDef_7119 (3 * N) (3 * a * N) o)

def polyMatrixDef (a N : ℕ) (G : R[X][X]) :
    Matrix (Fin ((2 * N + 1) * (2 * a * N + 1))) (Fin (auxDef_12864 a N)) R := fun o c =>
  auxDef_1910
    (Fin.addCases (motive := fun _ => R[X][X])
      (fun aux_sym_822 => aux_decl_703 (auxDef_7119 (N - 1) (a * N) aux_sym_822) * G)
      (fun aux_sym_1371 => aux_decl_703 (auxDef_7119 (N - 1) (a * N) aux_sym_1371) * derivative G) c)
    (auxDef_7119 (2 * N) (2 * a * N) o)

theorem poly_of_ring_hom_lem {S : Type} [CommRing S] (ψ : R[X] →+* S[X]) {m n : ℕ} (f₁ : Fin m → R[X][X])
    (f₂ : Fin n → R[X][X]) (c : Fin (m + n)) :
    (Fin.addCases (motive := fun _ => R[X][X]) f₁ f₂ c).map ψ =
      Fin.addCases (motive := fun _ => S[X][X]) (fun i => (f₁ i).map ψ) (fun i => (f₂ i).map ψ)
        c := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) c <;> simp

theorem eq_of_poly_ring_hom_lem_45 {K : Type} [CommRing K] (φ : R →+* K) (a N : ℕ) (G : R[X][X]) :
    (polyMatrixDef_7 a N G).map φ = polyMatrixDef_7 a N (G.map (mapRingHom φ)) := by
  ext o c
  simp only [Matrix.map_apply, polyMatrixDef_7]
  rw [← eq_of_poly_ring_hom_lem_39]
  erw [poly_of_ring_hom_lem]
  simp only [of_poly_ring_hom_lem_35, eq_of_ring_hom_lem_179, Polynomial.map_neg, Polynomial.map_mul]

theorem of_poly_ring_hom_lem {K : Type} [CommRing K] (φ : R →+* K) (a N : ℕ)
    (G : R[X][X]) :
    (polyMatrixDef a N G).map φ =
      polyMatrixDef a N (G.map (mapRingHom φ)) := by
  ext o c
  simp only [Matrix.map_apply, polyMatrixDef]
  rw [← eq_of_poly_ring_hom_lem_39]
  erw [poly_of_ring_hom_lem]
  simp only [eq_of_ring_hom_lem_179, Polynomial.map_mul, derivative_map]

theorem matrix_of_poly_lem_3 (a N : ℕ) (G : R[X][X]) (v : Fin (auxDef_1025 a N) → R)
    (o : Fin ((3 * N + 1) * (3 * a * N + 1))) :
    (polyMatrixDef_7 a N G).mulVec v o =
      auxDef_1910 (polyDef_202 G (polyDef_64 (N - 1) (a * N) (2 * N) (2 * a * N) v) -
          G * polyDef_108 (N - 1) (a * N) (2 * N) (2 * a * N) v)
        (auxDef_7119 (3 * N) (3 * a * N) o) := by
  change ∑ c : Fin ((N - 1 + 1) * (a * N + 1) + (2 * N + 1) * (2 * a * N + 1)),
    polyMatrixDef_7 a N G o c * v c = _
  rw [Fin.sum_univ_add]
  simp only [polyMatrixDef_7, Fin.addCases_left, Fin.addCases_right, polyDef_64, polyDef_108,
    polySumDef_28, sum_eq_of_poly_finset_lem_13, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib,
    eq_of_poly_lem_90, sum_eq_of_poly_finset_lem_7, eq_of_poly_lem_142, mul_left_comm G, eq_of_poly_lem_103]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => by ring

theorem matrix_of_poly_lem_2 (a N : ℕ) (G : R[X][X])
    (v : Fin (auxDef_12864 a N) → R) (o : Fin ((2 * N + 1) * (2 * a * N + 1))) :
    (polyMatrixDef a N G).mulVec v o =
      auxDef_1910 (polyDef_64 (N - 1) (a * N) (N - 1) (a * N) v * G +
          polyDef_108 (N - 1) (a * N) (N - 1) (a * N) v * derivative G)
        (auxDef_7119 (2 * N) (2 * a * N) o) := by
  change ∑ c : Fin ((N - 1 + 1) * (a * N + 1) + (N - 1 + 1) * (a * N + 1)),
    polyMatrixDef a N G o c * v c = _
  rw [Fin.sum_univ_add]
  simp only [polyMatrixDef, Fin.addCases_left, Fin.addCases_right, polyDef_64,
    polyDef_108, polySumDef_28, Finset.sum_mul, mul_assoc, eq_of_poly_lem_90, sum_eq_of_poly_finset_lem_7]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_ <;> rw [eq_of_poly_lem_103, mul_comm]

end

private theorem of_poly_lem_141 {R : Type} [CommRing R] {A T : ℕ} {u : R[X][X]}
    (h : AuxNs2401 A T u) : AuxNs2401 (A - 1) T (derivative u) :=
  ⟨(natDegree_derivative_le u).trans (Nat.sub_le_sub_right h.1 1), h.aux_lem_224.2⟩

section
variable {K : Type} [Field K]
variable {a N : ℕ} {G : K[X][X]}

theorem of_poly_lem_181 (hG : AuxNs2401 N (a * N) G) {u w : K[X][X]}
    (hu : AuxNs2401 (N - 1) (a * N) u) (hw : AuxNs2401 (2 * N) (2 * a * N) w) :
    AuxNs2401 (3 * N) (3 * a * N) (polyDef_202 G u - G * w) := by
  have hg := hG.aux_lem_224
  have hu' : AuxNs2401 (2 * N) (2 * a * N) (auxDef_413 G u) :=
    ((hg.mul hu.aux_decl_487).mono (by omega) (by ring_nf; rfl)).aux_sym_60
      ((hG.aux_decl_487.mul hu.aux_lem_224).mono (by omega) (by ring_nf; rfl))
  have hg' : AuxNs2401 (2 * N) (2 * a * N) (auxDef_413 G (derivative G)) :=
    ((hg.mul hg.aux_decl_487).mono (by omega) (by ring_nf; rfl)).aux_sym_60
      ((hG.aux_decl_487.mul hg.aux_lem_224).mono (by omega) (by ring_nf; rfl))
  exact (((hg.mul hu').mono (by omega) (by ring_nf; rfl)).aux_sym_60
    ((hu.mul hg').mono (by omega) (by ring_nf; rfl))).aux_sym_60
      ((hG.mul hw).mono (by omega) (by ring_nf; rfl))

theorem of_poly_lem_37 (hG : AuxNs2401 N (a * N) G) {x y : K[X][X]}
    (hx : AuxNs2401 (N - 1) (a * N) x) (hy : AuxNs2401 (N - 1) (a * N) y) :
    AuxNs2401 (2 * N) (2 * a * N) (x * G + y * derivative G) :=
  ((hx.mul hG).mono (by omega) (by ring_nf; rfl)).add
    ((hy.mul hG.aux_lem_224).mono (by omega) (by ring_nf; rfl))

theorem matrix_iff_lem_20 (hG : AuxNs2401 N (a * N) G)
    (v : Fin (auxDef_1025 a N) → K) :
    (polyMatrixDef_7 a N G).mulVec v = 0 ↔
      polyDef_214 G (polyDef_64 (N - 1) (a * N) (2 * N) (2 * a * N) v)
        (polyDef_108 (N - 1) (a * N) (2 * N) (2 * a * N) v) := by
  refine ⟨fun h => sub_eq_zero.mp ?_, fun h => funext fun o => ?_⟩
  · refine eq_zero_of_poly_lem_25 (of_poly_lem_181 hG (aux_lem_11514 v)
      (aux_lem_30821 v)) fun o => ?_
    rw [← matrix_of_poly_lem_3, h, Pi.zero_apply]
  · rw [matrix_of_poly_lem_3, sub_eq_zero.mpr h, poly_eq_zero_lem_22, Pi.zero_apply]

theorem matrix_iff_lem_16 (hG : AuxNs2401 N (a * N) G)
    (v : Fin (auxDef_12864 a N) → K) :
    (polyMatrixDef a N G).mulVec v = 0 ↔
      polyDef_64 (N - 1) (a * N) (N - 1) (a * N) v * G +
        polyDef_108 (N - 1) (a * N) (N - 1) (a * N) v * derivative G = 0 := by
  refine ⟨fun h => ?_, fun h => funext fun o => ?_⟩
  · refine eq_zero_of_poly_lem_25 (of_poly_lem_37 hG (aux_lem_11514 v)
      (aux_lem_30821 v)) fun o => ?_
    rw [← matrix_of_poly_lem_2, h, Pi.zero_apply]
  · rw [matrix_of_poly_lem_2, h, poly_eq_zero_lem_22, Pi.zero_apply]

theorem finrank_linear_map_eq_of_matrix_lem {m n : ℕ} (M : Matrix (Fin m) (Fin n) K) :
    M.rank + Module.finrank K (LinearMap.ker M.mulVecLin) = n := by
  rw [Matrix.rank, LinearMap.finrank_range_add_finrank_ker, Module.finrank_fin_fun]

theorem finrank_le_of_submodule_lin_indep_lem {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (p : Submodule K V) {x y : V} (hx : x ∈ p) (hy : y ∈ p) (hli : LinearIndependent K ![x, y]) :
    2 ≤ Module.finrank K p := by
  have h := Submodule.finrank_mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr
    (Fin.forall_fin_two.mpr ⟨hx, hy⟩)) : Submodule.span K (Set.range ![x, y]) ≤ p)
  rwa [finrank_span_eq_card hli, Fintype.card_fin] at h

theorem finrank_le_of_submodule_lem {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (p : Submodule K V) {x : V} (hx : x ∈ p) (h0 : x ≠ 0) : 1 ≤ Module.finrank K p := by
  have h := Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
  rwa [finrank_span_singleton h0] at h

end

theorem poly_ring_hom_ne_zero_lem_2 :
    ∀ (a N : ℕ) (R : Type) [CommRing R] (G : R[X][X]) (K : Type) [Field K] (φ : R →+* K), 1 ≤ N →
      AuxNs2401 N (a * N) (G.map (mapRingHom φ)) →
      ((∀ u w : K[X][X], AuxNs2401 (N - 1) (a * N) u → AuxNs2401 (2 * N) (2 * a * N) w →
        polyDef_214 (G.map (mapRingHom φ)) u w →
          w = 0 ∧ ∃ c : K, u = C (C c) * derivative (G.map (mapRingHom φ))) →
        auxDef_1025 a N ≤ ((polyMatrixDef_7 a N G).map φ).rank + 1) ∧
      (derivative (G.map (mapRingHom φ)) ≠ 0 → ∀ u w : K[X][X], AuxNs2401 (N - 1) (a * N) u →
        AuxNs2401 (2 * N) (2 * a * N) w →
        polyDef_214 (G.map (mapRingHom φ)) u w → (w ≠ 0 ∨ ∀ c : K, u ≠ C (C c) * derivative
          (G.map (mapRingHom φ))) →
        ((polyMatrixDef_7 a N G).map φ).rank + 2 ≤ auxDef_1025 a N) ∧
      ((∀ x y : K[X][X], AuxNs2401 (N - 1) (a * N) x → AuxNs2401 (N - 1) (a * N) y →
          x * G.map (mapRingHom φ) + y * derivative (G.map (mapRingHom φ)) = 0 → x = 0 ∧ y = 0) →
        auxDef_12864 a N ≤ ((polyMatrixDef a N G).map φ).rank) ∧
      (∀ x y : K[X][X], AuxNs2401 (N - 1) (a * N) x → AuxNs2401 (N - 1) (a * N) y →
        x * G.map (mapRingHom φ) + y * derivative (G.map (mapRingHom φ)) = 0 → (x ≠ 0 ∨ y ≠ 0) →
        ((polyMatrixDef a N G).map φ).rank < auxDef_12864 a N) := by
  intro a N R _ G K _ φ _ hG
  rw [eq_of_poly_ring_hom_lem_45, of_poly_ring_hom_lem]
  set H := G.map (mapRingHom φ)
  have h_step_52195 := finrank_linear_map_eq_of_matrix_lem (polyMatrixDef_7 a N H)
  have h_step_38917 := finrank_linear_map_eq_of_matrix_lem (polyMatrixDef a N H)
  have aux_sym_3937 : ∀ v, v ∈ LinearMap.ker (polyMatrixDef_7 a N H).mulVecLin ↔
      polyDef_214 H (polyDef_64 (N - 1) (a * N) (2 * N) (2 * a * N) v)
        (polyDef_108 (N - 1) (a * N) (2 * N) (2 * a * N) v) := fun v => by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, matrix_iff_lem_20 hG]
  have aux_sym_9183 : ∀ v, v ∈ LinearMap.ker (polyMatrixDef a N H).mulVecLin ↔
      polyDef_64 (N - 1) (a * N) (N - 1) (a * N) v * H +
        polyDef_108 (N - 1) (a * N) (N - 1) (a * N) v * derivative H = 0 := fun v => by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, matrix_iff_lem_16 hG]
  have hg := of_poly_lem_141 hG
  set g : Fin (auxDef_1025 a N) → K :=
    aux_sym_8723 (N - 1) (a * N) (2 * N) (2 * a * N) (derivative H) 0
  have h_step_31541 : g ∈ LinearMap.ker (polyMatrixDef_7 a N H).mulVecLin := by
    refine (aux_sym_3937 g).mpr ?_
    rw [eq_of_poly_lem_218 _ hg, eq_of_poly_lem_27 _ poly_lem_80, polyDef_214,
      eq_zero_of_poly_lem_36, mul_zero]
  refine ⟨fun h => ?_, fun hd u w hu hw hR aux_sym_8036 => ?_, fun h => ?_, fun x y hx hy hxy aux_sym_8036 => ?_⟩
  · have hle : LinearMap.ker (polyMatrixDef_7 a N H).mulVecLin ≤ K ∙ g := fun v aux_sym_6589 => by
      obtain ⟨hw0, c, hc⟩ := h _ _ (aux_lem_11514 v) (aux_lem_30821 v) ((aux_sym_3937 v).mp aux_sym_6589)
      have e := aux_eq_lem_6966 (A := N - 1) (T := a * N) (A' := 2 * N)
        (T' := 2 * a * N) v
      rw [hc, hw0, ← mul_zero (C (C c)), ← eq_of_poly_lem_75] at e
      exact Submodule.mem_span_singleton.mpr ⟨c, e⟩
    have := (Submodule.finrank_mono hle).trans (finrank_span_le_card ({g} : Set _))
    simp only [Set.toFinset_singleton, Finset.card_singleton] at this
    omega
  · set p : Fin (auxDef_1025 a N) → K := aux_sym_8723 (N - 1) (a * N) (2 * N) (2 * a * N) u w
    have aux_sym_6589 : p ∈ LinearMap.ker (polyMatrixDef_7 a N H).mulVecLin :=
      (aux_sym_3937 p).mpr (by rwa [eq_of_poly_lem_218 _ hu, eq_of_poly_lem_27 _ hw])
    have hli : LinearIndependent K ![p, g] := by
      refine linearIndependent_fin2.mpr ⟨fun h0 => hd ?_, fun c hc => ?_⟩
      · exact (eq_of_poly_lem_101 hg poly_lem_80 poly_lem_80 poly_lem_80
          (h0.trans poly_eq_zero_lem_5.symm)).1
      · have huw := eq_of_poly_lem_101 (hg.aux_lem_207 c) (poly_lem_80.aux_lem_207 c) hu hw
          ((eq_of_poly_lem_75 c _ _).symm.trans hc)
        rcases aux_sym_8036 with h | h
        · exact h (huw.2.symm.trans (mul_zero _))
        · exact h c huw.1.symm
    have := finrank_le_of_submodule_lin_indep_lem _ aux_sym_6589 h_step_31541 hli
    omega
  · have hbot : LinearMap.ker (polyMatrixDef a N H).mulVecLin = ⊥ := by
      refine eq_bot_iff.mpr fun v aux_sym_6589 => (Submodule.mem_bot K).mpr ?_
      obtain ⟨hx0, hy0⟩ := h _ _ (aux_lem_11514 v) (aux_lem_30821 v) ((aux_sym_9183 v).mp aux_sym_6589)
      have e := aux_eq_lem_6966 (A := N - 1) (T := a * N) (A' := N - 1)
        (T' := a * N) v
      rw [hx0, hy0, poly_eq_zero_lem_5] at e
      exact e.symm
    rw [hbot, finrank_bot] at h_step_38917
    omega
  · set q : Fin (auxDef_12864 a N) → K := aux_sym_8723 (N - 1) (a * N) (N - 1) (a * N) x y
    have aux_sym_6589 : q ∈ LinearMap.ker (polyMatrixDef a N H).mulVecLin :=
      (aux_sym_9183 q).mpr (by rwa [eq_of_poly_lem_218 _ hx, eq_of_poly_lem_27 _ hy])
    have aux_sym_10642 : q ≠ 0 := fun h0 => by
      obtain ⟨rfl, rfl⟩ := eq_of_poly_lem_101 hx hy poly_lem_80 poly_lem_80
        (h0.trans poly_eq_zero_lem_5.symm)
      simp at aux_sym_8036
    have := finrank_le_of_submodule_lem _ aux_sym_6589 aux_sym_10642
    omega

end aux_sym_4781
