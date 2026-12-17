import Proofs.NumberField.NumberFieldPlaceValuation20
import Proofs.NumberField.NumberFieldPolyFinrank30

noncomputable section

namespace aux_sym_5167.AuxNs2095

open NumberField IsDedekindDomain Height Module aux_sym_5167.aux_sym_6426 aux_sym_5167.aux_sym_6426.Field aux_sym_5167.AuxNs899 aux_sym_5167.AuxNs1900

namespace AuxNs2232

open aux_sym_5167.AuxNs3564

theorem aux_lem_10337 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_9748 (x * y) = aux_sym_9748 x + aux_sym_9748 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [aux_sym_9748, ← WithZero.coe_mul, WithZero.coe_ne_zero, ↓reduceDIte,
    WithZero.unzero_coe, toAdd_mul]
  change -((ofLex (Multiplicative.toAdd a)).2 + (ofLex (Multiplicative.toAdd b)).2) = _
  ring

theorem aux_eq_lem_11043 {x : Γ} (hx : x ≠ 0) (n : ℕ) : aux_sym_9748 (x ^ n) = n * aux_sym_9748 x := by
  induction n with
  | zero => simp [aux_sym_9748]; rfl
  | succ n ih =>
    rw [pow_succ, aux_lem_10337 (pow_ne_zero n hx) hx, ih]
    push_cast
    ring

theorem aux_le_lem_3760 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h_step_13788 : aux_sym_6360 x = 0) (h_step_18595 : aux_sym_6360 y = 0)
    (h : x ≤ y) : aux_sym_9748 y ≤ aux_sym_9748 x := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [aux_sym_6360, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at h_step_13788 h_step_18595
  simp only [aux_sym_9748, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  rcases h with h | h
  · linarith
  · linarith [h.2]

theorem aux_eq_lem_989 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (u : Fin 4 → R) :
    f (auxDef_523 u) = auxDef_523 (f ∘ u) := by
  simp [auxDef_523, aux_sym_3862, map_ofNat]

end AuxNs2232

theorem AuxNs2232 : complexDef_14 := by
  intro h_step_43160 h_step_21574 L _ _ N a hN hC hg hM hP
  obtain ⟨hsum, aux_sym_8036, hoff⟩ := hP
  have ha : ∀ i, a i ≠ 0 := fun i h => aux_sym_8036 i (by simp [h]; omega)
  have key := h_step_43160 L (fun i => a i ^ N) hC hg hsum aux_sym_8036 hoff ?_ ?_
  · obtain ⟨j, hj⟩ := h_step_21574 _ _ key
    refine ⟨j, ?_⟩
    apply (algebraMap L (AlgebraicClosure L)).injective
    rw [map_zero, AuxNs2232.aux_eq_lem_989]
    exact hj
  · obtain ⟨i, j, h⟩ := hM
    exact ⟨i, j, by rw [← div_pow]; exact h.pow (by omega)⟩
  · intro v aux_sym_6589 _ i
    obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => v (a i ^ N))
    have hle : v (a i ^ N) ≤ v (a m ^ N) := hm ▸ Finset.le_sup (f := fun i => v (a i ^ N))
      (Finset.mem_univ i)
    have aux_sym_10642 : ∀ k, v (a k) ≠ 0 := fun k => (Valuation.ne_zero_iff v).mpr (ha k)
    have h1 := AuxNs2232.aux_le_lem_3760 (by rw [map_pow]; exact pow_ne_zero _ (aux_sym_10642 i))
      (by rw [map_pow]; exact pow_ne_zero _ (aux_sym_10642 m)) (aux_sym_6589.1 _) (aux_sym_6589.1 _) hle
    rw [map_pow, map_pow, AuxNs2232.aux_eq_lem_11043 (aux_sym_10642 i), AuxNs2232.aux_eq_lem_11043 (aux_sym_10642 m)] at h1
    have he : aux_sym_61 v (fun i => a i ^ N) i =
        N * (AuxNs3564.aux_sym_9748 (v (a i)) - AuxNs3564.aux_sym_9748 (v (a m))) := by
      show AuxNs3564.aux_sym_9748 (v (a i ^ N)) - AuxNs3564.aux_sym_9748 (Finset.univ.sup fun k => v (a k ^ N)) = _
      rw [hm, map_pow, map_pow, AuxNs2232.aux_eq_lem_11043 (aux_sym_10642 i), AuxNs2232.aux_eq_lem_11043 (aux_sym_10642 m)]
      ring
    have hN' : (7 : ℤ) ≤ N := by exact_mod_cast hN
    have hd : 0 ≤ AuxNs3564.aux_sym_9748 (v (a i)) - AuxNs3564.aux_sym_9748 (v (a m)) := by nlinarith
    show aux_sym_61 v (fun i => a i ^ N) i = 0 ∨ 7 ≤ aux_sym_61 v (fun i => a i ^ N) i
    rw [he]
    rcases hd.eq_or_lt with h | h
    · left; rw [← h, mul_zero]
    · right; nlinarith

end aux_sym_5167.AuxNs2095
