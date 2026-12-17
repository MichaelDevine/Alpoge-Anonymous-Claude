module

public import Proofs.NumberField.NumberFieldPolyFinrank25
public import Proofs.Polynomial.PolyLocalization
public import Proofs.Polynomial.PolyZmodPrime6
public import Proofs.Prime.PrimeMod9
public import Proofs.Polynomial.PolyRingHom

@[expose] public section

namespace AuxNs3019.AuxNs1893

open Polynomial aux_sym_5167.V.aux_sym_7037

private theorem aux_lem_31389 {c a b m : ℤ} (h : primeDef_137 c m) :
    primeDef_137 (c * a * b) m := fun p hp aux_sym_6094 h_step_5827 =>
  h p hp aux_sym_6094 fun hpc => h_step_5827 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpc _) _)

private theorem of_poly_lem_105 {K : Type*} [Field K] {g : K[X]} (hg : g.Separable)
    (a : K) {b : K} (hb : b ≠ 0) : (g.comp (C a + C b * X)).Separable := by
  rw [Polynomial.Separable, derivative_comp]
  have h : IsCoprime (g.comp (C a + C b * X)) ((derivative g).comp (C a + C b * X)) :=
    IsCoprime.map hg (compRingHom (C a + C b * X))
  have hu : IsUnit (derivative (C a + C b * X)) := by simpa using hb
  exact ((isCoprime_mul_unit_left_left hu _ _).2 h.symm).symm

private theorem aux_lem_13573 {G G' : ℕ → ℕ} (hG : Lift G G') (h_step_51110 : polyEvalDef_13 G) :
    AuxNs5601 G' := by
  intro r hr f aux_sym_6822 hfd hsq
  have h_step_35702 : G r ≤ G' r := hG.le (i := 1) (by simp) (by norm_num)
  have h_step_23810 : r < G' r := (hG.1.aux_sym_117 r).trans_le h_step_35702
  have aux_sym_706 : f ≠ 0 := by
    rintro rfl
    rw [natDegree_zero] at hfd
    omega
  obtain ⟨c, s, g, hc, hs, hg, rfl⟩ := AuxNs3808.aux_lem_3575 f aux_sym_706
  have hc0 : c ≠ 0 := hc.ne_zero
  have hu : (c : ℚ) * s ^ 2 ≠ 0 := mul_ne_zero (by exact_mod_cast hc0) (pow_ne_zero _ hs)
  have hgd : g.natDegree = r := by
    rwa [natDegree_C_mul hu, natDegree_map_eq_of_injective (RingHom.injective_int _)] at hfd
  have hgs : (g.map (Int.castRingHom ℚ)).Separable := aux_sym_6822.of_mul_right
  have h_step_14301 (n : ℕ) (hn : n < G' r) : IsSquare (c * g.eval (n : ℤ)) := by
    obtain ⟨y, hy⟩ := hsq n hn
    rw [← Rat.isSquare_intCast_iff]
    refine ⟨y / s, ?_⟩
    rw [eval_mul, eval_C, ← Int.cast_natCast, eval_intCast_map, eq_intCast] at hy
    push_cast
    field_simp
    linear_combination hy
  have h_step_36781 : c ∣ (r.factorial : ℤ) :=
    AuxNs3808.aux_lem_30890 r (G' r) c g hc hg hgd.le h_step_23810 h_step_14301
  refine h_step_51110 r g c hg (by omega) hgd.le
    (AuxNs3808.aux_lem_5418 g (by omega) hgs) hc0 h_step_36781 fun i hi => ?_
  by_cases hgi : g.eval (i : ℤ) = 0
  · exact Or.inl hgi
  · exact Or.inr (aux_lem_31389
      (AuxNs3808.aux_lem_16712 c _ hgi (h_step_14301 i (by omega))))

theorem aux_lem_5360 : auxDef_9100 := by
  intro G G' hG h_step_51110
  have hsq := aux_lem_13573 hG h_step_51110
  refine ⟨hsq, fun g hg aux_sym_8921 a b hb aux_sym_1515 => hsq 3 (by norm_num) _ (of_poly_lem_105 hg a hb)
    ?_ fun i hi => by simpa [eval_comp] using aux_sym_1515 i hi⟩
  rw [natDegree_comp, aux_sym_8921, mul_eq_left₀ (by norm_num)]
  compute_degree!

end AuxNs3019.AuxNs1893
