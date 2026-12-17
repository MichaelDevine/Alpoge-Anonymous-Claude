import Proofs.MvPolynomial.MvpolyPolyComplex15
import Proofs.MvPolynomial.MvpolyPolyLaurentNeZero2

noncomputable section

open Set Filter Topology Metric Polynomial

namespace aux_sym_5167.aux_sym_7962.aux_sym_3661.AuxNs672
open AuxNs362
open AuxNs5459 (AuxStruct22 aux_sym_1914)

theorem of_complex_norm_lem_4 {X ι : Type} [TopologicalSpace X] [Fintype ι] {n : ℕ} {V : aux_sym_2191 X n} {f : X → ℂ}
    {F : ι → X → ℂ} (hf : V.aux_sym_8435 f) (hF : ∀ i, V.AuxNs3221 (F i)) (h : ∀ x ∈ V.Ω, ‖f x‖ ≤ ∑ i, ‖F i x‖) :
    V.AuxNs3221 f := by
  obtain ⟨a, C, -, hb⟩ := mvpoly_norm_le_of_complex_lem_6 hF
  refine ⟨hf, a, Fintype.card ι * C, fun x hx => (mul_le_mul_of_nonneg_left (h x hx) (by positivity)).trans ?_⟩
  rw [Finset.mul_sum, mul_assoc, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun i _ => hb i x hx

variable {B : Type} [TopologicalSpace B] {k d : ℕ} {U : aux_sym_2191 B 1} {u : B → AuxNs1909 k d} {Q : MvPolynomial (Fin 2) ℂ}

theorem mvpoly_of_complex_lem {f : B → ℂ} (hf : U.AuxNs3221 f)
    (h : (mvpolyComplexEvalDef_17 U u (MvPolynomial.rename (fun _ => 0) U.Δ * Q)).aux_sym_8435 fun z => f z.1) :
    (mvpolyComplexEvalDef_17 U u (MvPolynomial.rename (fun _ => 0) U.Δ * Q)).AuxNs3221 fun z => f z.1 := by
  obtain ⟨a, C, hC, hb⟩ := (mvpoly_eventually_le_lem_2 hf).exists
  obtain ⟨K, hK, hQ⟩ := AuxNs362.norm_eval_le_of_complex_lem Q
  refine of_mvpoly_norm_lem h (a := a) (m := a * (U.Δ.totalDegree + 1) + Q.totalDegree * a) (C := C * K ^ a) fun z hz => ?_
  have h1 := hb z.1 hz.1
  have h2 := aux_le_lem_1223 ![U.p z.1 0, z.2.1]
  have h3 := hQ ![U.p z.1 0, z.2.1]
  have h4 := aux_sym_6697 (U.p z.1)
  rw [eq_of_complex_lem_77] at h2
  have h5 := h4.trans h2
  change ‖MvPolynomial.eval ![U.p z.1 0, z.2.1] (_ * _)‖ ^ a * ‖f z.1‖ ≤ _ * (1 + aux_sym_1914 ![U.p z.1 0, z.2.1]) ^ _
  rw [map_mul, mvpoly_eval_eq_of_complex_lem_18, eq_of_complex_lem_77, norm_mul, mul_pow, mul_right_comm, pow_add, mul_mul_mul_comm, pow_mul _ _ a,
    ← mul_pow]
  exact mul_le_mul (h1.trans (by gcongr)) (by gcongr) (by positivity) (by positivity)

theorem of_mvpoly_complex_lem_53 {Δ : MvPolynomial (Fin 2) ℂ} (hk : 0 < k) (h : (mvpolyComplexEvalDef_17 U u Δ).aux_sym_8435 fun z => z.2.2)
    (hu : ∀ p, (mvpolyComplexEvalDef_17 U u Δ).AuxNs3221 fun z => (u z.1).1 p) : (mvpolyComplexEvalDef_17 U u Δ).AuxNs3221 fun z => z.2.2 := by
  have hT : (mvpolyComplexEvalDef_17 U u Δ).AuxNs3221 fun z => z.2.1 :=
    aux_lem_3531 (mvpoly_eval_of_complex_lem_5 (MvPolynomial.X 1)) fun z _ => MvPolynomial.eval_X 1
  refine of_complex_norm_lem_4 (ι := Option (Option (AuxStruct7 k))) (F := fun o z => o.elim 1 fun o =>
    o.elim (z.2.1 ^ (k + 1)) fun p => (u z.1).1 p * z.2.1 ^ (p.1.1 : ℕ)) h ?_ fun z hz => ?_
  · rintro (_ | _ | p)
    exacts [of_complex_lem_250 1, aux_lem_28605 hT _, aux_lem_8303 (hu p) (aux_lem_28605 hT _)]
  · simpa [Fintype.sum_option] using AuxNs5282.norm_sum_le_of_complex_lem_26 hk hz.2.2

end aux_sym_5167.aux_sym_7962.aux_sym_3661.AuxNs672
