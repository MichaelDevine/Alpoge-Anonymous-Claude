module

public import Proofs.Matrix.MatrixLogFinsetLe2
import Proofs.Measure.MeasureIntegralMatrixEq4
import Proofs.Matrix.MatrixEnnrealEqZero

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace aux_sym_4249
namespace AuxNs6798
open aux_sym_10020 aux_sym_279 aux_sym_10033 AuxStruct26.Sub
variable {A : aux_sym_279} {k : ℕ} (E : AuxNs3693 A k) {P : Nat.Primes} {E' E'' : AuxStruct29 (A.res P).M k}

theorem aux_eq_lem_3410 (h : E.AuxNs3959 P E') (h' : E.AuxNs3959 P E'') : E' = E'' := by
  obtain ⟨g, _, _, z, R, _⟩ := E'
  obtain ⟨g', _, _, z', R', _⟩ := E''
  obtain rfl : g = g' := funext fun v => (h.1 v).trans (h'.1 v).symm
  obtain rfl : z = z' := funext fun v => (h.2.1 v).trans (h'.2.1 v).symm
  obtain rfl : R = R' := h.2.2.trans h'.2.2.symm
  rfl

theorem aux_eq_lem_6193 (h : E.AuxNs3959 P E') : E'.aux_sym_5734 = E.aux_sym_5734 := by rw [AuxStruct29.aux_sym_5734, h.2.2, AuxStruct29.aux_sym_5734]

theorem aux_lem_26122 (h : E.AuxNs3959 P E') {p : ℤ × ℤ} (hp : E'.aux_sym_10349 (p.1, p.2)) : E.aux_sym_10349 (aux_sym_154 p) := by
  refine ⟨fun h₀ => hp.1 ?_, fun v h₀ => hp.2 v ?_⟩
  · obtain ⟨h₁, h₂⟩ : p.1 = 0 ∧ p.2 = 0 := by simpa [aux_sym_154, Prod.ext_iff] using h₀
    simp [h₁, h₂]
  · have int : E.aux_sym_9587 v 0 0 * p.1 + E.aux_sym_9587 v 0 1 * p.2 = 0 := by
      simp only [AuxStruct29.aux_sym_378, E.cast, aux_sym_154, Matrix.map_apply] at h₀
      exact_mod_cast h₀
    simpa [AuxStruct29.aux_sym_378, h.1] using congrArg (Int.cast : ℤ → aux_sym_7243 P) int

def aux_sym_3781 (E' : AuxStruct29 (A.res P).M k) (e : ℕ) : ℝ := aux_sym_3844.aux_sym_6360 (E'.aux_decl_973 e) - aux_sym_3844.aux_sym_6360 (E.aux_decl_973 e)

theorem aux_le_lem_10636 (h : E.AuxNs3959 P E') (e : ℕ) : 0 ≤ aux_sym_3781 E E' e :=
  sub_nonneg.2 (A.aux_sym_9838 P (E.aux_decl_973 e) ▸ aux_sym_3844.aux_le_lem_1915 (aux_le_lem_9334 E h e))

open Classical in
def aux_sym_3986 (P : Nat.Primes) : ℝ :=
  if h : ∃ E', E.AuxNs3959 P E' then ∑ j ∈ Finset.range (2 * E.aux_sym_5734), aux_sym_3781 E h.choose (j + 1) else 0

theorem finset_sum_eq_lem_163 (h : E.AuxNs3959 P E') : aux_sym_3986 E P = ∑ j ∈ Finset.range (2 * E.aux_sym_5734), aux_sym_3781 E E' (j + 1) := by
  have ex : ∃ E', E.AuxNs3959 P E' := ⟨E', h⟩
  rw [aux_sym_3986, dite_eq_left ex, aux_eq_lem_3410 E ex.choose_spec h]

theorem aux_sym_9086 (P : Nat.Primes) : 0 ≤ aux_sym_3986 E P := by
  rw [aux_sym_3986]
  split_ifs with h
  exacts [Finset.sum_nonneg fun j _ => aux_le_lem_10636 E h.choose_spec _, le_rfl]

theorem aux_lem_3925 (d : AuxNs273 A) (P : Nat.Primes) :
    aux_sym_3986 E P ≤ ∑ j ∈ Finset.range (2 * E.aux_sym_5734), A.aux_sym_9836 P (aux_decl_425 E (j + 1)) (aux_decl_34 E (j + 1)) := by
  rw [aux_sym_3986]
  split_ifs with h
  exacts [Finset.sum_le_sum fun j _ => aux_le_lem_8828 E d h.choose_spec _,
    Finset.sum_nonneg fun j _ => ENNReal.toReal_nonneg]

theorem aux_eq_lem_14687 (h : E.AuxNs3959 P E') {p : ℚ × ℚ} {p' : aux_sym_7243 P × aux_sym_7243 P} (hp : p ≠ 0) (hp' : p' ≠ 0) :
    aux_sym_2804 (E'.aux_sym_228.aux_sym_347 p') ^ 2 = aux_sym_2804 (E.aux_sym_228.aux_sym_347 p) ^ 2 + 2 * aux_sym_3986 E P := by
  have below := E.finset_sum_mem_lem_51 hp
  have above := E'.finset_sum_mem_lem_51 hp'
  simp only [aux_eq_lem_6193 E h, h.2.1, aux_eq_lem_3563, (A.res P).mass] at above
  rw [A.mass] at below
  simp only [finset_sum_eq_lem_163 E h, aux_sym_3781, Finset.sum_sub_distrib]
  linarith

theorem aux_le_lem_2621 (h : E.AuxNs3959 P E') (p : ℤ × ℤ) (e : ℕ) :
    AuxStruct315.rel ((E'.aux_decl_973 e).map (aux_sym_8762 ((p.1 : aux_sym_7243 P), (p.2 : aux_sym_7243 P)) e) : (A.res P).M.Sub Unit)
      (A.red P ((E.aux_decl_973 e).map (aux_sym_8762 (aux_sym_154 p) e))) ≤ aux_sym_3781 E E' e := by
  have low := (A.aux_sym_8319 P (aux_sym_8762 p e) (E.aux_decl_973 e)).1
  rw [show aux_sym_9362 ℚ (aux_sym_8762 p e) = aux_sym_8762 (aux_sym_154 p) e from eq_of_ring_hom_lem_368 (Int.castRingHom ℚ) p e,
    show aux_sym_9362 (aux_sym_7243 P) (aux_sym_8762 p e) = aux_sym_8762 ((p.1 : aux_sym_7243 P), (p.2 : aux_sym_7243 P)) e from
      eq_of_ring_hom_lem_368 (Int.castRingHom (aux_sym_7243 P)) p e] at low
  refine (AuxStruct315.aux_le_lem_9646 _ low).trans ?_
  rw [← aux_sym_3844.aux_eq_lem_6490, aux_sym_3781, ← A.aux_sym_9838 P (E.aux_decl_973 e), ← aux_sym_3844.aux_eq_lem_7888 (aux_le_lem_9334 E h e)]
  exact ENNReal.toReal_mono (aux_sym_3844.aux_ne_lem_71 _ _) (AuxStruct318.aux_le_lem_1306 _ _ _ _)

theorem aux_eq_lem_7220 {K : Type} [Field K] {M : aux_sym_3844.{0} K} (D : AuxStruct29 M k) {p : K × K} (hp : D.aux_sym_10349 p) (j : ℕ) :
    (D.aux_sym_347 p).step (D.aux_sym_5734 - j) = (D.aux_decl_973 (j + 1)).map (aux_sym_8762 p (j + 1)) := by
  have idx : D.aux_sym_204 (D.aux_sym_5734 - j) = j + 1 := by
    rw [AuxStruct29.aux_sym_204, show (D.aux_sym_5734 - j : ℝ) = ((D.aux_sym_5734 - j : ℤ) : ℝ) by push_cast; rfl, Int.ceil_intCast]
    omega
  rw [D.aux_eq_lem_9223 hp]
  exact congrArg (fun e => (D.aux_decl_973 e).map (aux_sym_8762 p e)) idx

theorem dist_lem_5 (h : E.AuxNs3959 P E') {p : ℤ × ℤ} (hp' : E'.aux_sym_10349 (p.1, p.2)) :
    dist (A.auxDef_6224 P (E.aux_sym_347 (aux_sym_154 p))) (E'.aux_sym_347 (p.1, p.2)) ^ 2 ≤ 4 * E.aux_sym_5734 * aux_sym_3986 E P := by
  have hp := aux_lem_26122 E h hp'
  have hx : AuxNs3783 (E'.aux_sym_347 (p.1, p.2)) 1 E.aux_sym_5734 :=
    aux_iff_lem_984.2 (aux_eq_lem_6193 E h ▸ E'.aux_eq_lem_13012 hp' ▸ E'.aux_lem_3719 hp'.1)
  have hy : AuxNs3783 (A.auxDef_6224 P (E.aux_sym_347 (aux_sym_154 p))) 1 E.aux_sym_5734 :=
    aux_lem_4015 P (aux_iff_lem_984.2 (E.aux_eq_lem_13012 hp ▸ E.aux_lem_3719 hp.1))
  have mean : (E'.aux_sym_347 (p.1, p.2)).aux_sym_181 = (A.auxDef_6224 P (E.aux_sym_347 (aux_sym_154 p))).aux_sym_181 := by
    rw [aux_eq_lem_3563, ← E.aux_eq_lem_13012 hp, ← E'.aux_eq_lem_13012 hp', E.sum_eq_lem_765 hp.1, E'.sum_eq_lem_765 hp'.1]
    simp only [h.2.1, aux_eq_lem_3563]
  have l1 : ∫ a, AuxStruct315.rel ((E'.aux_sym_347 (p.1, p.2)).step a) ((A.auxDef_6224 P (E.aux_sym_347 (aux_sym_154 p))).step a) ≤ aux_sym_3986 E P := by
    rw [integral_finset_eq_lem_2 one_pos (r := E.aux_sym_5734) (fun a => by rw [← hx.1, ← hy.1])
      (fun a ha => AuxStruct315.aux_sym_7315 (by rw [hy.aux_sym_7862.low a (mul_one (E.aux_sym_5734 : ℝ) ▸ ha)]; exact le_top))
      (fun a ha => AuxStruct315.aux_sym_7315 (by rw [hx.2.2 a (mul_one (E.aux_sym_5734 : ℝ) ▸ ha)]; exact bot_le))]
    simp only [one_mul, mul_one]
    rw [finset_sum_eq_lem_166 _ fun a => AuxStruct315.rel ((E'.aux_sym_347 (p.1, p.2)).step a) ((A.auxDef_6224 P (E.aux_sym_347 (aux_sym_154 p))).step a), finset_sum_eq_lem_163 E h]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [aux_sym_4084, aux_eq_lem_7220 E.toAuxStruct29 hp, ← aux_eq_lem_6193 E h, aux_eq_lem_7220 E' hp']
    exact aux_le_lem_2621 E h p _
  have law := (aux_sym_6440.integral_dist_le_lem_3 hx.aux_sym_7862 hy.aux_sym_7862).1
  rw [aux_sym_6440.integral_eq_lem_40 mean, dist_comm] at law
  nlinarith [mul_le_mul_of_nonneg_left l1 (E.aux_sym_5734.cast_nonneg (α := ℝ))]

end AuxNs6798
end aux_sym_4249
