import Proofs.CoreArithmetic.PolynomialRingsNs1682MatrixLinearEq

noncomputable section

namespace Arithmetic2.PolynomialRingsNs1682

open Arithmetic2.ArtinGaloisNs2112

theorem combinatorics_graph_eq_lem_5162 {L K : Type} [Field L] [Field K] [Algebra L K] {p : ℕ} (m : ℕ)
    (a f : K) (τ : Fin p → K) :
    poly_eq_lem_2 m (a • V.SchemeSetting.wedgeD L p τ) f = power_2 L m τ (f * a ^ m) := by
  have h := (PiTensorProduct.tprod K :
    MultilinearMap K (fun _ : Fin m => ⋀[K]^p Ω[K⁄L]) _).map_smul_univ
    (fun _ => a) (fun _ => V.SchemeSetting.wedgeD L p τ)
  beta_reduce at h
  simp only [poly_eq_lem_2, power_2]
  rw [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_smul]

theorem combinatorics_graph_eq_lem_2338 : IsCoreArithmeticEqPred758 := by
  intro centre val_fld_2418 artin_galois_eq_lem_3644 core_arithmetic_eq_lem_936 val_fld_2846 L K _ _ _ _ X Δ n hΔ
  have : CharZero L := (algebraMap L ℂ).charZero
  rw [(artin_galois_eq_lem_3644 L K X Δ n hΔ).1]
  apply not_congr
  constructor
  · rintro ⟨p, m, τ, f, hp, hind, h_le_hyp_1552⟩
    exact ⟨p, m, V.SchemeSetting.wedgeD L p τ, f, hp, hind, h_le_hyp_1552⟩
  · rintro ⟨p, m, ω, f, hp, hind, h_le_hyp_1552⟩
    have diff_on_diff_exists_lem_8 : ∀ i (O : ValuationSubring K), (∀ a : L, algebraMap L K a ∈ O) →
        IsSumProdExistsPred O (poly_eq_lem_2 m ω (f i)) := by
      intro i O hO
      obtain ⟨b, q, hq, hsub⟩ := centre L K X O hO
      obtain ⟨z, ι, matrix_det_le_of_cont_lem, hT⟩ := h_le_hyp_1552 i b q hq
      exact (val_fld_2846 L K p m O _).2 X Δ hO
        (val_fld_2418 L K X Δ n p m b q z ι _ O hΔ.2.2.1 matrix_det_le_of_cont_lem hT hsub)
    obtain ⟨a, ha⟩ := core_arithmetic_eq_lem_936 L K p m ω f ⟨X⟩ hind diff_on_diff_exists_lem_8
    have key : ∀ i, poly_eq_lem_2 m ω (f i) = power_2 L m (fun j : Fin p => f j.succ / f 0) (f i * a ^ m) :=
      fun i => by rw [ha]; exact combinatorics_graph_eq_lem_5162 m a (f i) _
    have h_eq_hyp_9734 : (fun i => power_2 L m (fun j : Fin p => f j.succ / f 0) (f i * a ^ m)) =
        fun i => poly_eq_lem_2 m ω (f i) := funext fun i => (key i).symm
    refine ⟨p, m, fun j : Fin p => f j.succ / f 0, fun i => f i * a ^ m, hp, ?_, ?_⟩
    · rw [h_eq_hyp_9734]
      exact hind
    · intro i b q hq
      obtain ⟨z, ι, matrix_det_le_of_cont_lem, hT⟩ := h_le_hyp_1552 i b q hq
      exact ⟨z, ι, matrix_det_le_of_cont_lem, key i ▸ hT⟩

end Arithmetic2.PolynomialRingsNs1682
