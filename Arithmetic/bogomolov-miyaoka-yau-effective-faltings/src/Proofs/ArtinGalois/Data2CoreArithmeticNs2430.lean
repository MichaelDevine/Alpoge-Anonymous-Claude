import Proofs.ArtinGalois.Data2SumProdStruct
import Proofs.ArtinGalois.Data2WittSubspaceLe

noncomputable section

namespace Arithmetic2.Parshin.Data2

open Module CoreArithmeticNs3662 IntermediateField LinearRecurrenceNs8 CoreArithmeticNs48 Filter DynamicalSetting Val
open scoped Classical NNReal

structure CoreArithmeticNs2430 (g n : ℕ) : Type 1 where
  (F K : Type)
  [i₁ : Field F]
  [i₂ : NumberField F]
  [i₃ : Algebra F ArtinGaloisStruct462]
  [i₄ : Field K]
  [i₅ : Algebra ArtinGaloisStruct462 K]
  [i₆ : MatrixLinearNs232 ArtinGaloisStruct462 K]
  C : Plane F K n
  genus : genus ArtinGaloisStruct462 K = g

attribute [instance] CoreArithmeticNs2430.i₁ CoreArithmeticNs2430.i₂ CoreArithmeticNs2430.i₃ CoreArithmeticNs2430.i₄ CoreArithmeticNs2430.i₅ CoreArithmeticNs2430.i₆

theorem artin_galois_eq_lem_6442 {v : AbsoluteValue ArtinGaloisStruct462 ℝ} (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) {L N : ℕ} (h : L ≤ N)
    (h1 : v (N.factorial : ArtinGaloisStruct462) = 1) : v (L.factorial : ArtinGaloisStruct462) = 1 := by
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial h
  have le (n : ℕ) : v (n : ArtinGaloisStruct462) ≤ 1 := core_arithmetic_eq_lem_15176.apply_natCast_le_one_of_isNonarchimedean (by simp) (by simp)
  rw [hc, Nat.cast_mul, map_mul] at h1
  nlinarith [le L.factorial, le c, v.nonneg (L.factorial : ArtinGaloisStruct462), v.nonneg (c : ArtinGaloisStruct462)]

theorem matrix_linear_le_lem_1594 : IsMatrixLinearEqPred1262 := by
  intro hp IsMatrixLinearExistsPred212 sp artin_galois_mem_lem_526 deriv_norm_integral_le_lem_2 mvpoly_poly_tot_deg_exists_lem_18 cl g n n₀ n₁ hg h₀ h₁
  suffices h : ∃ N : ℕ, ∀ c : CoreArithmeticNs2430 g n, ∃ (L : ℕ) (X : Frame ArtinGaloisStruct462 c.K) (s : ℕ) (b : Fin s → ArtinGaloisStruct462)
      (e : ∀ w, Fin (dim g w) → c.K), ArtinGaloisNs22 g n₀ n₁ N L c.C.z X b e ∧ ConvexMeasurePermNs c.C g n₀ n₁ N X b e N by
    obtain ⟨N, h⟩ := h
    exact ⟨N, N, N.cast_nonneg, fun F K _ _ _ _ _ _ C hC => h ⟨F, K, C, hC⟩⟩
  by_contra hc
  rw [not_exists] at hc
  choose c hc using fun N => not_forall.mp (hc N)
  obtain ⟨k₀, F₀, _, _, _, _, _, φ, Φ, z₀, a₀, hl, hz₀, hz, halg⟩ := sp.card_exists_fld ℕ (hyperfilter ℕ) ArtinGaloisStruct462 (fun i => (c i).K)
    (fun i => (c i).C.z) (fun i => (c i).C.G) n (Fin (n + 1) × Fin (n + 1)) (fun t i => (c i).C.G.coeff (box t))
    (fun i => (c i).C.CombinatoricsGraphNs350) fun μ h0 h1 => by
      obtain ⟨t, rfl⟩ := coeff_le_lem_132 μ h0 h1
      exact ⟨t, fun _ => rfl⟩
  have : IsAlgClosed k₀ := MatrixLinearNs232.val_fld_182 F₀
  obtain ⟨σ, hσ⟩ := sp.card_le_lem_860 ℕ _ k₀ F₀ ArtinGaloisStruct462 _ φ Φ hl
  obtain ⟨N, L, X₀, s, b, e, hex, hf⟩ := artin_galois_mem_lem_526 k₀ F₀ z₀ g n₀ n₁ hz₀ (fun X₀ => by
    obtain ⟨X, hX⟩ := sp.frames ℕ _ k₀ F₀ ArtinGaloisStruct462 _ φ Φ hl X₀
    obtain ⟨i, hi⟩ := (sp.canon ℕ _ k₀ F₀ ArtinGaloisStruct462 _ φ Φ hl X₀ X σ hX hσ).2.2.exists
    exact hi.symm.trans (c i).genus) hg h₀ h₁
  obtain ⟨X, hX⟩ := sp.frames ℕ _ k₀ F₀ ArtinGaloisStruct462 _ φ Φ hl X₀
  obtain ⟨C₁, hC₁⟩ := cl ℕ _ k₀ φ _ a₀ hl.const halg _ F₀ _ Φ X₀ X g n₀ n₁ N L z₀ s b e rfl hl hX hf
  obtain ⟨C₂, hC₂⟩ := IsMatrixLinearExistsPred212.artinGaloisDef_1076 ℕ _ k₀ φ _ a₀ hl.const halg _ b
  obtain ⟨i, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98⟩ := (hz.and <| hC₁.and <| hC₂.and <|
    (deriv_norm_integral_le_lem_2 ℕ _ k₀ F₀ ArtinGaloisStruct462 _ φ Φ hl X₀ X σ hX hσ g n₀ n₁ N L z₀ s b e hf).and <|
    ((sp.val_fld_442 ℕ _ k₀ F₀ ArtinGaloisStruct462 _ φ Φ hl X₀ X σ hX hσ s b).2 hex).and <|
    (polynomial_rings_eventually_lem_32 C₁).and <| (polynomial_rings_eventually_lem_32 C₂).and (polynomial_rings_eventually_lem_32 N)).exists
  rw [funext h1.1] at h4
  rw [funext h1.2] at h2 h3
  have hN : N ≤ i := by exact_mod_cast h_dvd_hyp_98
  have h_eq_hyp_1048 := h4.mono hN
  obtain ⟨r1, r2⟩ := mvpoly_poly_tot_deg_exists_lem_18 n _ _ (c i).C g n₀ n₁ N L _ s _ _ h4 h5
  obtain ⟨t1, t2⟩ := coeff_le_lem_92 hp (c i).C (box (n := n))
  have le (C : ℝ) (hC : C ≤ i) : C * (ht (fun t => (c i).C.G.coeff (box (n := n) t)) + 1) ≤ i * ((c i).C.H + 1) :=
    mul_le_mul hC (by linarith) (by linarith) (by positivity)
  obtain ⟨M, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩ := h2 (c i).F fun t => (h1.2 t).symm ▸ (c i).C.rat _
  exact hc i ⟨L, _, s, _, _, h_eq_hyp_1048, h4.branch, h_eq_hyp_1048.card, h4.ne, r1, r2, h3.trans (le _ h7), M, m1,
    log_sum_prod_exists_lem.trans (mul_le_mul_of_nonneg_left (le _ core_arithmetic_eq_lem_23628) (by positivity)),
    fun v core_arithmetic_eq_lem_15176 h => abelian_heights_eq_lem_2914 v core_arithmetic_eq_lem_15176 (artin_galois_eq_lem_6442 core_arithmetic_eq_lem_15176 h_eq_hyp_1048.coreArithmeticDef_826.2 h)⟩

end Arithmetic2.Parshin.Data2
