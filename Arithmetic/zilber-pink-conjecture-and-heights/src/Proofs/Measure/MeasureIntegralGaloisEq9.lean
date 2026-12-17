module
public import Proofs.Measure.MeasureIntegrableGalois3
public import Proofs.NumberField.NumberFieldPolyMatrix35
public import Proofs.Matrix.MatrixIdealRingHomEq2
public import Proofs.Measure.MeasureIntegrableIntegralLe35
public import Proofs.Measure.MeasureIntegrableIntegralEq46
public import Proofs.Measure.MeasurableMeasureIntegrableEq41
public import Proofs.Measure.MeasurableMeasureIntegrableEq43

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 AuxNs355 aux_sym_1256

namespace MeasureIntegralNs32
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

theorem eq_of_ring_hom_lem_454 {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (x : A × A) (e : ℕ) :
    (aux_sym_10033.aux_sym_8762 x e).map φ = aux_sym_10033.aux_sym_8762 (φ x.1, φ x.2) e := by
  ext i j
  simp [aux_sym_10033.aux_sym_8762, map_mul, map_pow]

theorem le_of_matrix_lem_84 {K : Type} [CommRing K] {M : aux_sym_3844.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι K) {A B : M.Sub ι} (hAB : A ≤ B) :
    aux_sym_3844.aux_sym_6360 (B.map t) - aux_sym_3844.aux_sym_6360 (A.map t) ≤ aux_sym_3844.aux_sym_6360 B - aux_sym_3844.aux_sym_6360 A := by
  have hA := aux_sym_3844.eq_of_matrix_lem_354 t A
  have hB := aux_sym_3844.eq_of_matrix_lem_354 t B
  have hK : aux_sym_3844.aux_sym_6360 (A ⊓ AuxStruct26.Sub.aux_sym_254 t ⊥) ≤ aux_sym_3844.aux_sym_6360 (B ⊓ AuxStruct26.Sub.aux_sym_254 t ⊥) :=
    aux_sym_3844.aux_sym_4351.monotone (inf_le_inf_right _ hAB)
  linarith

theorem aux_lem_26122 {k : ℕ} (E : h.AuxNs4061 k) (p : aux_sym_360 L) (E' : aux_sym_10033.AuxStruct29 (h.A.res p.1.P).M k)
    (hE : E.AuxNs3959 p E') (q : 𝓞 L × 𝓞 L) (hq : E'.aux_sym_10349 (p.1.ι q.1, p.1.ι q.2)) :
    E.aux_sym_10349 ((q.1 : L), (q.2 : L)) := by
  obtain ⟨h0, aux_sym_6589⟩ := hq
  refine ⟨fun h' => h0 ?_, fun v aux_sym_10642 => aux_sym_6589 v ?_⟩
  · have h1 : (q.1 : L) = 0 := congrArg Prod.fst h'
    have h2 : (q.2 : L) = 0 := congrArg Prod.snd h'
    have h_step_48525 : q.1 = 0 := by exact_mod_cast h1
    have h2' : q.2 = 0 := by exact_mod_cast h2
    simp [h_step_48525, h2']
  · have hc : (((E.aux_sym_9587 v 0 0 * q.1 + E.aux_sym_9587 v 0 1 * q.2 : 𝓞 L)) : L) = 0 := by
      have := aux_sym_10642
      simp only [aux_sym_10033.AuxStruct29.aux_sym_378, E.cast v, toF, Matrix.map_apply] at this
      push_cast
      exact this
    have hz : E.aux_sym_9587 v 0 0 * q.1 + E.aux_sym_9587 v 0 1 * q.2 = 0 := by exact_mod_cast hc
    have := congrArg p.1.ι hz
    simp only [aux_sym_10033.AuxStruct29.aux_sym_378, hE.1 v, Matrix.map_apply]
    simpa [map_add, map_mul] using this

theorem aux_le_lem_2020 {k : ℕ} (E : h.AuxNs4061 k) (p : aux_sym_360 L) (E' : aux_sym_10033.AuxStruct29 (h.A.res p.1.P).M k)
    (hE : E.AuxNs3959 p E') (q : 𝓞 L × 𝓞 L) (n : ℕ) :
    AuxStruct315.rel ((E'.aux_decl_973 n).map (aux_sym_10033.aux_sym_8762 (p.1.ι q.1, p.1.ι q.2) n))
        ((h.res p).red ((E.aux_decl_973 n).map (aux_sym_10033.aux_sym_8762 ((q.1 : L), (q.2 : L)) n))) ≤
      aux_sym_3844.aux_sym_6360 (E'.aux_decl_973 n) - aux_sym_3844.aux_sym_6360 (E.aux_decl_973 n) := by
  have aux_sym_6910 : (h.res p).red (AuxNs6798.lam E.z E.R) = AuxNs6798.lam E'.z E.R := by
    simp only [AuxNs6798.lam, aux_sym_5890.aux_eq_lem_7621]
    congr 1
    funext i
    rw [hE.2.1]
    simp only [AuxStruct6.auxDef_6224, aux_sym_5890.auxDef_6224, aux_sym_6440.aux_sym_824]
  have hΓ := eq_of_matrix_det_lem_82 (algebraMap (𝓞 L) L) E.toAuxStruct29 E.aux_sym_9587 (fun v => E.cast v) E.one n
  have h_step_55945 := eq_of_matrix_det_lem_82 p.1.ι E' E.aux_sym_9587 hE.1 E.one n
  rw [hE.2.2] at h_step_55945
  have h_step_23599 : (h.res p).red (E.aux_decl_973 n) ≤ E'.aux_decl_973 n := by
    rw [hΓ, h_step_55945, ← aux_sym_6910]
    exact aux_sym_5890.le_of_matrix_lem_131 (h.res p) _ _
  have aux_sym_398 : toF (aux_sym_10033.aux_sym_8762 q n) = aux_sym_10033.aux_sym_8762 ((q.1 : L), (q.2 : L)) n := eq_of_ring_hom_lem_454 _ q n
  have h_step_33668 : (aux_sym_10033.aux_sym_8762 q n).map p.1.ι = aux_sym_10033.aux_sym_8762 (p.1.ι q.1, p.1.ι q.2) n := eq_of_ring_hom_lem_454 _ q n
  have hJX : ((h.res p).red (E.aux_decl_973 n)).map (aux_sym_10033.aux_sym_8762 (p.1.ι q.1, p.1.ι q.2) n) ≤
      (h.res p).red ((E.aux_decl_973 n).map (aux_sym_10033.aux_sym_8762 ((q.1 : L), (q.2 : L)) n)) := by
    rw [← aux_sym_398, ← h_step_33668]
    exact (h.res p).aux_sym_8319 _ _
  have hJY : ((h.res p).red (E.aux_decl_973 n)).map (aux_sym_10033.aux_sym_8762 (p.1.ι q.1, p.1.ι q.2) n) ≤
      (E'.aux_decl_973 n).map (aux_sym_10033.aux_sym_8762 (p.1.ι q.1, p.1.ι q.2) n) := AuxStruct26.Sub.aux_lem_91 _ h_step_23599
  have hlen := le_of_matrix_lem_84 (aux_sym_10033.aux_sym_8762 (p.1.ι q.1, p.1.ι q.2) n) h_step_23599
  rw [(h.res p).aux_sym_9838] at hlen
  have hmono := aux_sym_3844.aux_sym_4351.monotone (le_inf hJY hJX)
  simp only [AuxStruct315.rel, aux_sym_3844.aux_eq_lem_4150]
  linarith

theorem dist_finset_le_lem_6 {k : ℕ} (E : h.AuxNs4061 k) (p : aux_sym_360 L) (E' : aux_sym_10033.AuxStruct29 (h.A.res p.1.P).M k)
    (hE : E.AuxNs3959 p E') (q : 𝓞 L × 𝓞 L) (hq : E'.aux_sym_10349 (p.1.ι q.1, p.1.ι q.2)) :
    dist (h.auxDef_6224 p (E.aux_sym_347 ((q.1 : L), (q.2 : L)))) (E'.aux_sym_347 (p.1.ι q.1, p.1.ι q.2)) ^ 2 ≤
      4 * E.aux_sym_5734 * ∑ e ∈ Finset.Icc 1 (2 * E.aux_sym_5734), (aux_sym_3844.aux_sym_6360 (E'.aux_decl_973 e) - aux_sym_3844.aux_sym_6360 (E.aux_decl_973 e)) := by
  have hoff := aux_lem_26122 h E p E' hE q hq
  have h_step_10213 : E'.aux_sym_5734 = E.aux_sym_5734 := by
    unfold aux_sym_10033.AuxStruct29.aux_sym_5734
    rw [hE.2.2]
  have hidx : ∀ a, E'.aux_sym_204 a = E.aux_sym_204 a := fun a => by
    unfold aux_sym_10033.AuxStruct29.aux_sym_204
    rw [h_step_10213]
  have hXs : ∀ a, (h.auxDef_6224 p (E.aux_sym_347 ((q.1 : L), (q.2 : L)))).step a =
      (h.res p).red ((E.aux_decl_973 (E.aux_sym_204 a)).map (aux_sym_10033.aux_sym_8762 ((q.1 : L), (q.2 : L)) (E.aux_sym_204 a))) := fun a => by
    simp only [AuxStruct6.auxDef_6224, aux_sym_5890.auxDef_6224, aux_sym_6440.aux_sym_824]
    rw [E.aux_eq_lem_9223 hoff a]
  have h_step_28320 : ∀ a, (E'.aux_sym_347 (p.1.ι q.1, p.1.ι q.2)).step a =
      (E'.aux_decl_973 (E.aux_sym_204 a)).map (aux_sym_10033.aux_sym_8762 (p.1.ι q.1, p.1.ι q.2) (E.aux_sym_204 a)) := fun a => by
    rw [E'.aux_eq_lem_9223 hq a, hidx a]
  have h_step_25124 : aux_sym_6440.AuxNs381 (E.aux_sym_347 ((q.1 : L), (q.2 : L))) E.aux_sym_5734 := by
    rw [← E.aux_eq_lem_13012 hoff]
    exact aux_sym_10033.aux_lem_3694 (E.aux_lem_3719 hoff.1)
  have hWY : aux_sym_6440.AuxNs381 (E'.aux_sym_347 (p.1.ι q.1, p.1.ι q.2)) E.aux_sym_5734 := by
    rw [← h_step_10213, ← E'.aux_eq_lem_13012 hq]
    exact aux_sym_10033.aux_lem_3694 (E'.aux_lem_3719 hq.1)
  have h_step_1574 : ∀ a, (h.auxDef_6224 p (E.aux_sym_347 ((q.1 : L), (q.2 : L)))).step a =
      (h.res p).red ((E.aux_sym_347 ((q.1 : L), (q.2 : L))).step a) := fun a => by
    simp only [AuxStruct6.auxDef_6224, aux_sym_5890.auxDef_6224, aux_sym_6440.aux_sym_824]
  have h_step_50407 : aux_sym_6440.AuxNs381 (h.auxDef_6224 p (E.aux_sym_347 ((q.1 : L), (q.2 : L)))) E.aux_sym_5734 := by
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · rw [h_step_1574, h_step_25124.low a ha, aux_sym_5890.aux_eq_lem_6236]
    · rw [h_step_1574, h_step_25124.high a ha, aux_sym_5890.aux_eq_lem_6033]
  have h_step_47938 : (E'.aux_sym_347 (p.1.ι q.1, p.1.ι q.2)).aux_sym_181 = (h.auxDef_6224 p (E.aux_sym_347 ((q.1 : L), (q.2 : L)))).aux_sym_181 := by
    rw [← E'.aux_eq_lem_13012 hq, E'.sum_eq_lem_765 hq.1]
    simp only [AuxStruct6.auxDef_6224, aux_sym_5890.auxDef_6224, aux_sym_6440.aux_eq_lem_4859]
    rw [← E.aux_eq_lem_13012 hoff, E.sum_eq_lem_765 hoff.1]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hE.2.1 v]
    simp only [AuxStruct6.auxDef_6224, aux_sym_5890.auxDef_6224, aux_sym_6440.aux_eq_lem_4859]
  set G : ℕ → ℝ := fun n => AuxStruct315.rel ((E'.aux_decl_973 n).map (aux_sym_10033.aux_sym_8762 (p.1.ι q.1, p.1.ι q.2) n))
    ((h.res p).red ((E.aux_decl_973 n).map (aux_sym_10033.aux_sym_8762 ((q.1 : L), (q.2 : L)) n))) with h_step_15761
  have hG : ∀ a, AuxStruct315.rel ((E'.aux_sym_347 (p.1.ι q.1, p.1.ι q.2)).step a)
      ((h.auxDef_6224 p (E.aux_sym_347 ((q.1 : L), (q.2 : L)))).step a) = G (E.aux_sym_204 a) := fun a => by
    rw [hXs, h_step_28320]
  have hint : ∫ a, AuxStruct315.rel ((E'.aux_sym_347 (p.1.ι q.1, p.1.ι q.2)).step a)
      ((h.auxDef_6224 p (E.aux_sym_347 ((q.1 : L), (q.2 : L)))).step a) =
      1 * ∑ i ∈ Finset.Ioc (-(E.aux_sym_5734 : ℤ)) E.aux_sym_5734, G (E.aux_sym_204 ((i : ℝ) * 1)) := by
    rw [integral_finset_eq_lem_2 one_pos (r := E.aux_sym_5734)]
    · simp only [hG]
    · intro a
      rw [hG, hG]
      congr 1
      unfold aux_sym_10033.AuxStruct29.aux_sym_204
      simp [Int.ceil_intCast]
    · intro a ha
      have ha' : a ≤ -(E.aux_sym_5734 : ℝ) := by linarith
      rw [hWY.low a ha', h_step_50407.low a ha']
      simp [AuxStruct315.rel]
    · intro a ha
      have ha' : a > (E.aux_sym_5734 : ℝ) := by linarith
      rw [hWY.high a ha']
      simp [AuxStruct315.rel]
  have h_step_24894 : ∀ i : ℤ, E.aux_sym_204 ((i : ℝ) * 1) = ((E.aux_sym_5734 : ℤ) - i + 1).toNat := fun i => by
    unfold aux_sym_10033.AuxStruct29.aux_sym_204
    simp [Int.ceil_intCast]
  have hsum : ∑ i ∈ Finset.Ioc (-(E.aux_sym_5734 : ℤ)) E.aux_sym_5734, G (E.aux_sym_204 ((i : ℝ) * 1)) ≤
      ∑ e ∈ Finset.Icc 1 (2 * E.aux_sym_5734), (aux_sym_3844.aux_sym_6360 (E'.aux_decl_973 e) - aux_sym_3844.aux_sym_6360 (E.aux_decl_973 e)) := by
    calc ∑ i ∈ Finset.Ioc (-(E.aux_sym_5734 : ℤ)) E.aux_sym_5734, G (E.aux_sym_204 ((i : ℝ) * 1))
        ≤ ∑ i ∈ Finset.Ioc (-(E.aux_sym_5734 : ℤ)) E.aux_sym_5734, (aux_sym_3844.aux_sym_6360 (E'.aux_decl_973 ((E.aux_sym_5734 : ℤ) - i + 1).toNat) -
            aux_sym_3844.aux_sym_6360 (E.aux_decl_973 ((E.aux_sym_5734 : ℤ) - i + 1).toNat)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [h_step_24894]
          exact aux_le_lem_2020 h E p E' hE q _
      _ = ∑ e ∈ Finset.Icc 1 (2 * E.aux_sym_5734), (aux_sym_3844.aux_sym_6360 (E'.aux_decl_973 e) - aux_sym_3844.aux_sym_6360 (E.aux_decl_973 e)) := by
          refine Finset.sum_nbij' (fun i => ((E.aux_sym_5734 : ℤ) - i + 1).toNat) (fun e => (E.aux_sym_5734 : ℤ) + 1 - e)
            ?_ ?_ ?_ ?_ ?_
          · intro i hi
            simp only [Finset.mem_Ioc, Finset.mem_Icc, Finset.mem_coe] at hi ⊢
            omega
          · intro e he
            simp only [Finset.mem_Ioc, Finset.mem_Icc, Finset.mem_coe] at he ⊢
            omega
          · intro i hi
            simp only [Finset.mem_Ioc, Finset.mem_coe] at hi
            omega
          · intro e he
            simp only [Finset.mem_Icc, Finset.mem_coe] at he
            omega
          · intro i _
            rfl
  have h_step_47087 : (0 : ℝ) ≤ E.aux_sym_5734 := Nat.cast_nonneg _
  rw [dist_comm]
  calc dist (E'.aux_sym_347 (p.1.ι q.1, p.1.ι q.2)) (h.auxDef_6224 p (E.aux_sym_347 ((q.1 : L), (q.2 : L)))) ^ 2
      ≤ 2 * E.aux_sym_5734 * ∫ x, |x.1 - x.2| ∂aux_sym_6440.aux_decl_825 (E'.aux_sym_347 (p.1.ι q.1, p.1.ι q.2))
          (h.auxDef_6224 p (E.aux_sym_347 ((q.1 : L), (q.2 : L)))) := (aux_sym_6440.integral_dist_le_lem_3 hWY h_step_50407).1
    _ = 2 * E.aux_sym_5734 * (2 * (1 * ∑ i ∈ Finset.Ioc (-(E.aux_sym_5734 : ℤ)) E.aux_sym_5734, G (E.aux_sym_204 ((i : ℝ) * 1)))) := by
      rw [aux_sym_6440.integral_eq_lem_40 h_step_47938, hint]
    _ ≤ 2 * E.aux_sym_5734 * (2 * (1 * ∑ e ∈ Finset.Icc 1 (2 * E.aux_sym_5734), (aux_sym_3844.aux_sym_6360 (E'.aux_decl_973 e) - aux_sym_3844.aux_sym_6360 (E.aux_decl_973 e)))) := by
      gcongr
    _ = 4 * E.aux_sym_5734 * ∑ e ∈ Finset.Icc 1 (2 * E.aux_sym_5734), (aux_sym_3844.aux_sym_6360 (E'.aux_decl_973 e) - aux_sym_3844.aux_sym_6360 (E.aux_decl_973 e)) := by ring

end MeasureIntegralNs32

end aux_sym_9833.Field
