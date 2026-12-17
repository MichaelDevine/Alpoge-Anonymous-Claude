import Proofs.NumberField.NumberFieldPlacePoly21

noncomputable section

open NumberField Module Polynomial

namespace aux_sym_5167.aux_sym_7962.aux_sym_6479
open aux_sym_279

theorem prod_eq_of_poly_lem_4 {K : Type} [Field K] {f : K[X]} (hm : f.Monic) (hs : f.Splits) {d : ℕ}
    (hd : f.natDegree = d) : ∃ α : Fin d → K, f = ∏ i, (X - C (α i)) := by
  have hlen : f.roots.toList.length = d := by
    rw [Multiset.length_toList, ← hs.natDegree_eq_card_roots, hd]
  subst hlen
  refine ⟨fun i => f.roots.toList[(i : ℕ)], ?_⟩
  rw [Fin.prod_univ_fun_getElem f.roots.toList fun a => X - C a, ← Multiset.prod_coe, ← Multiset.map_coe,
    Multiset.coe_toList]
  exact hs.eq_prod_roots_of_monic hm

theorem of_poly_alg_hom_lem_10 {R K : Type} [CommRing R] [Field K] [Algebra R K] {f : R[X]} (hm : f.Monic) {d : ℕ}
    {α : Fin d → K} (h : f.map (algebraMap R K) = ∏ i, (X - C (α i))) : polyProdDef_14 f α := by
  rw [polyProdDef_14, hm.leadingCoeff, map_one, C_1, one_mul, h]

theorem aux_eq_lem_3452 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ) (u : R) :
    (aux_sym_104 n u).map φ = aux_sym_104 n (φ u) := by
  simp [aux_sym_104, Polynomial.map_pow]

variable {F : Type} [Field F] [NumberField F]

theorem aux_le_lem_86 (w : FinitePlace F) (k : ℕ) : w k ≤ 1 :=
  IsNonarchimedean.apply_natCast_le_one (f := w) (apply_nonneg w 1 |>.trans' (map_zero w).le) (map_one w) w.add_le

theorem eq_of_place_lem_98 (w : FinitePlace F) (n j : ℕ) (h : w (2 * n : ℕ) = 1) : w (n * 2 ^ j) = 1 := by
  have h₁ := aux_le_lem_86 w 2
  have h₂ := aux_le_lem_86 w n
  rw [Nat.cast_mul, map_mul] at h
  have h₃ : w (2 : ℕ) = 1 := by nlinarith [apply_nonneg w ((2 : ℕ) : F), apply_nonneg w (n : F)]
  rw [h₃, one_mul] at h
  rw [Nat.cast_ofNat] at h₃
  rw [map_mul, map_pow, h, h₃, one_pow, one_mul]

end aux_sym_5167.aux_sym_7962.aux_sym_6479
