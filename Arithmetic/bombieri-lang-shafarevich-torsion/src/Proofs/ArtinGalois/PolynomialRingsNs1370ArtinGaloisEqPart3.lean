import Proofs.MatrixLinear.PolynomialRingsNs1370MvpolyPolyLin
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs2890.PolynomialRingsNs1370
open MvPolynomial IntermediateField PolynomialRingsNs
open ArtinGaloisNs3042 (linear_recurrence_le_lem)
variable {κ : Type} [Field κ]

theorem artin_galois_eq_lem_2722 {A : MatrixLinearNs2040 κ 2} {m : ℕ} (h : A.IsHomogeneous m) : PolynomialRingsNs2090 (rename Sum.inl A) (m, 0) := fun d hd => by
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ _ _ hd
  rw [← h hu, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index_inj Sum.inl_injective]
  simp [Finsupp.sum, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
theorem artin_galois_eq_lem_3340 {f : ArtinGaloisNs82 κ 2} {Y : Set (MatrixLinearNs848 → κ)} (h : MatrixLinearNs278 f) (hd : LinearRecurrenceNs12 Y) (hf : FinrankStruct108 f Y) : False := by
  obtain ⟨l, m, A, ψ, convexMeasureDef_642, d2, hA, li, h⟩ := h
  have ev : ∀ (y : Fin 3 → κ) (s : Fin 2 → κ), CoreArithmeticNs1934 {X (.inr 1) * rename Sum.inl (A 0) - X (.inr 0) * rename Sum.inl (A 1)} y s ↔
      s 1 * eval y (A 0) - s 0 * eval y (A 1) = 0 := fun y s => by
    simp only [CoreArithmeticNs1934, Finset.mem_singleton, forall_eq]
    rw [map_sub, map_mul, map_mul, aeval_X, aeval_X, aeval_rename, aeval_rename]; rfl
  have e : ∀ (y : Fin 3 → κ) i, eval ((f.pow l).matrix_linear_exists_lem_20 y) (A i) = ψ.matrix_linear_exists_lem_20 (fun i => eval y (A i)) i := fun y i =>
    ((f.pow l).matrix_linear_eq_lem_7390 y _).symm.trans ((congrArg _ (h i)).trans (aeval_bind₁ _ _ _))
  have z : ψ.matrix_linear_exists_lem_20 (0 : Fin 2 → κ) = 0 := by simpa [ψ.d_pos.ne'] using ψ.artin_galois_eq_lem_66 (0 : κ) 0
  have k : ∀ c : Fin 2 → κ, c ≠ 0 → ¬ ∀ z ∈ Y, ∑ i, c i * eval (z ∘ Sum.inl) (A i) = 0 := fun c c0 h => by
    obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := hd (∑ i, c i • A i) (PolynomialRingsNs232.tot_deg_eq_lem_24 ((homogeneousSubmodule _ κ m).sum_mem fun i _ =>
      Submodule.smul_mem _ _ (hA i)) fun e => c0 (funext (Fintype.linearIndependent_iff.1 li c e))).1
    exact matrix_linear_ne_zero_lem_38 (((map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => smul_eval _ _ _)).trans (h z matrix_linear_mem_lem_1776))
  rcases hf l ψ {X (.inr 1) * rename Sum.inl (A 0) - X (.inr 0) * rename Sum.inl (A 1)} (fun i => rename Sum.inl (A i)) _
    ⟨⟨convexMeasureDef_642, d2⟩, fun P hP => ⟨_, Finset.mem_singleton.1 hP ▸ (weightedHomogeneousSubmodule κ _ _).sub_mem
    ((isWeightedHomogeneous_X κ _ (Sum.inr 1)).mul (artin_galois_eq_lem_2722 (hA 0))) ((isWeightedHomogeneous_X κ _ (Sum.inr 0)).mul (artin_galois_eq_lem_2722 (hA 1)))⟩,
    fun y s h => by
      rw [ev] at h ⊢
      rw [e, e]
      rcases eq_or_ne s 0 with rfl | s0
      · rw [z]; simp
      obtain ⟨c, hc⟩ : ∃ c : κ, (fun i => eval y (A i)) = c • s := by
        by_cases s1 : s 1 = 0
        · have : s 0 ≠ 0 := fun s2 => s0 (funext (Fin.forall_fin_two.2 ⟨s2, s1⟩))
          exact ⟨eval y (A 0) / s 0, funext (Fin.forall_fin_two.2 ⟨by simp [this], by simpa [s1, this] using h⟩)⟩
        · exact ⟨eval y (A 1) / s 1, funext (Fin.forall_fin_two.2 ⟨by
            rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff s1]; linear_combination h, by simp [s1]⟩)⟩
      rw [hc, ψ.artin_galois_eq_lem_66, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      ring, fun y h s => by
      have a0 := (ev _ _).1 (h ![0, 1])
      have a1 := (ev _ _).1 (h ![1, 0])
      rw [e, e] at a0 a1
      have := congrFun (ψ.prop_fld_1726 (fun i => eval y (A i)) (Fin.forall_fin_two.2
        ⟨show ψ.matrix_linear_exists_lem_20 _ 0 = 0 by simpa using a0, show ψ.matrix_linear_exists_lem_20 _ 1 = 0 by simpa using a1⟩))
      rw [ev, show eval y (A 0) = 0 from this 0, show eval y (A 1) = 0 from this 1]; simp⟩ (fun i => artin_galois_eq_lem_2722 (hA i)) (fun z _ => by
      rw [ev, eval_rename, eval_rename, mul_comm, sub_self]) with h | ⟨c, c0, h⟩
  · exact k ![1, 0] (by simp) fun z hz => by simpa using (ev _ _).1 (h z hz ![0, 1])
  · exact k c c0 fun z hz => (Finset.sum_congr rfl fun i _ => congrArg _ (eval_rename _ _ _).symm).trans (h z hz)

end ArtinGaloisNs2890.PolynomialRingsNs1370
