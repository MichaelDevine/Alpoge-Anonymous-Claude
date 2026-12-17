module

public import Proofs.Matrix.MatrixAlgHomZmod3

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs124.AuxNs2469

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833.ZmodPrimeNs6

open Classical in
theorem zmod_finset_le_of_prime_lem_2 (w : aux_sym_9833.AuxNs1686) (P : Nat.Primes) [Fact (P : ℕ).Prime] {k : ℕ} (ν : Fin k → ℤ) (s : ℤ)
    (zc : OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F) (aux_sym_3429 : (w.core P).W'.M.F) {b : ℝ}
    (hwit : b ≤ aux_sym_6129 (aux_sym_312 (P : ℕ) (insert OnePoint.infty
        (Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))) zc
        (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) aux_sym_3429)
    (z : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F) {δ δ' : ℝ}
    (hz : ∀ v, dist (z (auxDef_5004 P ν v)) ((w.core P).aux_decl_62 (zc (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))) ≤ δ)
    (hzi : dist (z OnePoint.infty) ((w.core P).aux_decl_62 (zc OnePoint.infty)) ≤ δ)
    (y : (w.A.res P).M.F) (hy : dist y ((w.core P).aux_decl_62 aux_sym_3429) ≤ δ') :
    b - ((k + 1) * δ * aux_sym_2804 y + δ' * ∑ v ∈ insert OnePoint.infty
        (Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))), aux_sym_2804 (zc v)) ≤
      aux_sym_6129 (aux_sym_10283 (P : ℕ) (insert OnePoint.infty (Finset.univ.image (auxDef_5004 P ν))) z
        ((s : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))) y := by
  set C : Finset (OnePoint (ZMod (P : ℕ))) := insert OnePoint.infty
    (Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) with h_step_29206
  set aux_sym_10933 : Finset (OnePoint (aux_sym_7243 P)) := insert OnePoint.infty (Finset.univ.image (auxDef_5004 P ν)) with h_step_35146
  set r := aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ) (K := aux_sym_7243 P) with hr
  have hinj : Function.Injective r := r.injective
  have hinv : ∀ x, Function.invFun r (r x) = x := fun x => Function.leftInverse_invFun hinj x
  have h_step_52044 : ∀ v, r (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = auxDef_5004 P ν v := fun v => by
    rw [hr, zmod_eq_of_prime_lem]; rfl
  have h_step_45136 : r OnePoint.infty = OnePoint.infty := by rw [hr]; simp [aux_sym_4249.aux_sym_1256.aux_sym_138]
  have hC : C.map r = aux_sym_10933 := by
    rw [h_step_29206, h_step_35146, Finset.map_insert, h_step_45136, Finset.map_eq_image, Finset.image_image]
    congr 1
  set z' : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F := fun t => (w.core P).aux_decl_62 (zc (Function.invFun r t)) with hz'
  have hs : r (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = ((s : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) := by
    rw [hr, zmod_eq_of_prime_lem]
  have e1 : aux_sym_6129 (aux_sym_312 (P : ℕ) C zc (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) aux_sym_3429 =
      aux_sym_6129 (aux_sym_10283 (P : ℕ) aux_sym_10933 z' ((s : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))) ((w.core P).aux_decl_62 aux_sym_3429) := by
    rw [AuxNs4.eq_of_zmod_prime_lem_8 w P C zc _ aux_sym_3429, hC, hs]
  have aux_sym_6035 : 0 ≤ δ := dist_nonneg.trans hzi
  have aux_sym_6898 : 0 ≤ δ' := dist_nonneg.trans hy
  have aux_sym_10268 : ∀ t ∈ aux_sym_10933, dist (z t) (z' t) ≤ δ := by
    intro t ht
    rw [h_step_35146, Finset.mem_insert, Finset.mem_image] at ht
    rcases ht with rfl | ⟨v, -, rfl⟩
    · have : z' OnePoint.infty = (w.core P).aux_decl_62 (zc OnePoint.infty) := by
        rw [hz', ← h_step_45136]; beta_reduce; rw [hinv]
      rw [this]; exact hzi
    · have : z' (auxDef_5004 P ν v) = (w.core P).aux_decl_62 (zc (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) := by
        rw [hz', ← h_step_52044 v]; beta_reduce; rw [hinv]
      rw [this]; exact hz v
  have hcard : (aux_sym_10933.card : ℝ) ≤ k + 1 := by
    have h1 : aux_sym_10933.card ≤ (Finset.univ.image (auxDef_5004 P ν)).card + 1 := Finset.card_insert_le _ _
    have h2 : (Finset.univ.image (auxDef_5004 P ν)).card ≤ k := by
      simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin k))) (f := auxDef_5004 P ν)
    exact_mod_cast (h1.trans (by omega))
  have hlip : dist (aux_sym_10283 (P : ℕ) aux_sym_10933 z ((s : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)))
      (aux_sym_10283 (P : ℕ) aux_sym_10933 z' ((s : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))) ≤ (k + 1) * δ := by
    refine (dist_sum_le_lem_6 _ _ _ _ _).trans ?_
    calc ∑ t ∈ aux_sym_10933, dist (z t) (z' t) ≤ ∑ _t ∈ aux_sym_10933, δ := Finset.sum_le_sum aux_sym_10268
      _ = aux_sym_10933.card * δ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k + 1) * δ := mul_le_mul_of_nonneg_right hcard aux_sym_6035
  have hn' : aux_sym_2804 (aux_sym_10283 (P : ℕ) aux_sym_10933 z' ((s : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))) ≤ ∑ v ∈ C, aux_sym_2804 (zc v) := by
    refine (sum_le_lem_265 _ _ _ _).trans (le_of_eq ?_)
    rw [← hC, Finset.sum_map]
    refine Finset.sum_congr rfl fun v _ => ?_
    show aux_sym_2804 ((w.core P).aux_decl_62 (zc (Function.invFun r (r v)))) = aux_sym_2804 (zc v)
    rw [hinv]
    exact (Core.aux_eq_lem_14581 (w.core P) (zc v) (zc v)).2
  have m1 := aux_le_lem_3977 y (aux_sym_10283 (P : ℕ) aux_sym_10933 z ((s : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)))
    (aux_sym_10283 (P : ℕ) aux_sym_10933 z' ((s : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)))
  have aux_sym_1112 := aux_le_lem_3977 (aux_sym_10283 (P : ℕ) aux_sym_10933 z' ((s : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))) y ((w.core P).aux_decl_62 aux_sym_3429)
  rw [aux_sym_876 y, aux_sym_876 y] at m1
  have a1 := neg_abs_le (aux_sym_6129 (aux_sym_10283 (P : ℕ) aux_sym_10933 z ((s : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))) y -
    aux_sym_6129 (aux_sym_10283 (P : ℕ) aux_sym_10933 z' ((s : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))) y)
  have a2 := neg_abs_le (aux_sym_6129 (aux_sym_10283 (P : ℕ) aux_sym_10933 z' ((s : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))) y -
    aux_sym_6129 (aux_sym_10283 (P : ℕ) aux_sym_10933 z' ((s : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))) ((w.core P).aux_decl_62 aux_sym_3429))
  have hny := aux_sym_6881 y
  have aux_sym_8407 : aux_sym_2804 y * dist (aux_sym_10283 (P : ℕ) aux_sym_10933 z ((s : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)))
      (aux_sym_10283 (P : ℕ) aux_sym_10933 z' ((s : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))) ≤ aux_sym_2804 y * ((k + 1) * δ) :=
    mul_le_mul_of_nonneg_left hlip hny
  have aux_sym_6691 : aux_sym_2804 (aux_sym_10283 (P : ℕ) aux_sym_10933 z' ((s : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))) * dist y ((w.core P).aux_decl_62 aux_sym_3429) ≤
      (∑ v ∈ C, aux_sym_2804 (zc v)) * δ' :=
    mul_le_mul hn' hy dist_nonneg ((aux_sym_6881 _).trans hn')
  rw [e1] at hwit
  nlinarith

end aux_sym_10207.AuxNs124.AuxNs2469
