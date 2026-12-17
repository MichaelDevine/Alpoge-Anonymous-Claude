import Proofs.WittVector.WittMvpolySubmodule8
import Proofs.WittVector.WittMvpolyRingHomEq13

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_5167.E.AuxNs5223 (auxDef_1121 aux_sym_6521 aux_sym_10288 aux_sym_9925 auxDef_11057 aux_sym_8476 wittDef_24 algHomDef_25 aux_decl_148 of_prime_lem_65 eq_of_prime_lem_51 of_prime_lem_158 witt_eq_of_prime_lem_5
  aux_eq_lem_3724 aux_eq_lem_16380 coeff_eq_zero_of_prime_lem)

namespace AuxNs6774

variable {ι : Type} {s : ℕ}

theorem eval_eq_of_mvpoly_ring_hom_lem_9 {R S : Type} [CommSemiring R] [CommRing S] (f : R →+* S) (w : ι → ℕ) (E : ℕ)
    (U : MvPolynomial ι R) (hE : ∀ a ∈ U.support, Finsupp.weight w a ≤ E) (pt : auxDef_1121 ι Unit s → S)
    (b : ℕ → S) (hb : ∀ k, b k * pt aux_sym_6521 ^ k = 1) :
    eval₂ f (fun l => pt (Sum.inl l) * b (w l)) U = b E * eval₂ f pt (aux_decl_569 (s := s) w E U) := by
  classical
  have h1 : pt aux_sym_6521 * b 1 = 1 := by rw [mul_comm, ← pow_one (pt aux_sym_6521), hb]
  have hu : IsUnit (pt aux_sym_6521) := ⟨⟨pt aux_sym_6521, b 1, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
  conv_lhs => rw [U.as_sum]
  rw [aux_decl_569, eval₂_sum, eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hle : Finsupp.weight w a ≤ E := hE a ha
  have hm : ∀ i, b (w i) ^ (a i) * pt aux_sym_6521 ^ (a i * w i) = 1 := fun i => by
    rw [mul_comm (a i), pow_mul, ← mul_pow, hb, one_pow]
  have hL : (a.prod fun i k => b (w i) ^ k) * pt aux_sym_6521 ^ Finsupp.weight w a = 1 := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    simp only [smul_eq_mul]
    rw [← Finset.prod_pow_eq_pow_sum, Finsupp.prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => hm i
  have hR : b E * pt aux_sym_6521 ^ (E - Finsupp.weight w a) * pt aux_sym_6521 ^ Finsupp.weight w a = 1 := by
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hle, hb]
  have key : (a.prod fun i k => b (w i) ^ k) = b E * pt aux_sym_6521 ^ (E - Finsupp.weight w a) :=
    (hu.pow _).mul_right_cancel (hL.trans hR.symm)
  rw [monomial_add_single, ← rename_monomial, eval₂_mul, eval₂_rename, eval₂_pow, eval₂_X, eval₂_monomial,
    eval₂_monomial]
  simp only [mul_pow, Function.comp_apply]
  rw [Finsupp.prod_mul, key]
  ring

theorem witt_mvpoly_of_alg_hom_lem (p : ℕ) [Fact p.Prime] {K : Type} [Field K]
    {σ τ : Type} (g : MvPolynomial σ K →ₐ[K] MvPolynomial τ K) :
    (WittVector.map (p := p) g.toRingHom).comp (WittVector.map (C : K →+* MvPolynomial σ K)) =
      WittVector.map (C : K →+* MvPolynomial τ K) := by
  refine RingHom.ext fun x => WittVector.ext fun m => ?_
  simp only [RingHom.comp_apply, WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  exact g.commutes _

end AuxNs6774

open AuxNs6774 in
theorem aux_lem_25206 : AuxNs6774 := by
  intro ι κ _ _ n s k hn τ u p _ ρ E hE i j hj
  constructor
  · have aux_sym_6778 : ∀ x y : WittVector p (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : auxDef_1121 ι Unit s => n)),
        WittVector.truncate n x = WittVector.truncate n y → x.coeff j = y.coeff j := by
      intro x y hxy
      have := congrArg (fun z => z.coeff ⟨j, hj⟩) hxy
      simpa only [WittVector.coeff_truncate] using this
    apply aux_sym_6778
    have h_step_55675 : ∀ l : ι, WittVector.truncate n (WittVector.map (algHomDef_25 (s := s) (φ := Unit) p (aux_sym_1256.aux_sym_7932 p) n k τ).toRingHom
        (aux_sym_3790 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) l)) =
        WittVector.truncate n (auxDef_11057 (s := s) (φ := Unit) p (aux_sym_1256.aux_sym_7932 p) n (Sum.inl l)) *
          WittVector.truncate n (aux_sym_9925 (s := s) (φ := Unit) p (aux_sym_1256.aux_sym_7932 p) n (aux_sym_10288 n k τ l)) := by
      intro l
      rw [← map_mul, of_prime_lem_65]
      refine TruncatedWittVector.ext fun m => ?_
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
      have hm : (aux_sym_3790 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) l).coeff m = X ⟨(l, (m : ℕ)), m.isLt⟩ := by
        simp [aux_sym_3790, m.isLt]
      rw [hm, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, algHomDef_25, ev]
      exact aeval_X _ _
    calc WittVector.truncate n (WittVector.map (algHomDef_25 (s := s) (φ := Unit) p (aux_sym_1256.aux_sym_7932 p) n k τ).toRingHom
          (wittMvpolyEvalDef_5 p n ρ i))
        = eval₂ ((WittVector.truncate n).comp (WittVector.map C))
            (fun l => WittVector.truncate n (auxDef_11057 (s := s) (φ := Unit) p (aux_sym_1256.aux_sym_7932 p) n (Sum.inl l)) *
              WittVector.truncate n (aux_sym_9925 (s := s) (φ := Unit) p (aux_sym_1256.aux_sym_7932 p) n (aux_sym_10288 n k τ l))) (ρ i) := by
          rw [wittMvpolyEvalDef_5, eval₂_comp_left, eval₂_comp_left, witt_mvpoly_of_alg_hom_lem]
          simp only [Function.comp_def, h_step_55675]
      _ = WittVector.truncate n (aux_sym_9925 (s := s) (φ := Unit) p (aux_sym_1256.aux_sym_7932 p) n (E i)) *
            eval₂ ((WittVector.truncate n).comp (WittVector.map C))
              (⇑(WittVector.truncate n) ∘ auxDef_11057 (s := s) (φ := Unit) p (aux_sym_1256.aux_sym_7932 p) n)
              (aux_decl_569 (s := s) (aux_sym_10288 n k τ) (E i) (ρ i)) :=
          eval_eq_of_mvpoly_ring_hom_lem_9 _ (aux_sym_10288 n k τ) (E i) (ρ i) (hE i)
            (⇑(WittVector.truncate n) ∘ auxDef_11057 p (aux_sym_1256.aux_sym_7932 p) n)
            (fun aux_sym_2730 => WittVector.truncate n (aux_sym_9925 p (aux_sym_1256.aux_sym_7932 p) n aux_sym_2730))
            (fun aux_sym_2730 => by
              simp only [Function.comp_apply, eq_of_prime_lem_51]
              exact witt_eq_of_prime_lem_5 p n hn aux_sym_2730)
      _ = _ := by rw [map_mul, eval₂_comp_left]
  · have h1 : ∀ m, 0 < m → (1 : WittVector p (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : auxDef_1121 ι Unit s => n))).coeff m = 0 := by
      intro m h
      exact WittVector.one_coeff_eq_of_pos p _ m h
    have hd : ∀ m, (1 : WittVector p (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : auxDef_1121 ι Unit s => n))).coeff m = 0 ∨
        (wittDef_24 (ι := ι) (φ := Unit) (s := s) p (aux_sym_1256.aux_sym_7932 p) n).coeff m = 0 := by
      intro m
      rcases Nat.eq_zero_or_pos m with rfl | h
      · exact Or.inr (coeff_eq_zero_of_prime_lem p _ n)
      · exact Or.inl (h1 m h)
    have aux_sym_5060 : ∀ l : auxDef_1121 ι Unit s, WittVector.map (aux_sym_8476 (aux_sym_1256.aux_sym_7932 p) n hn).toRingHom
        (aux_sym_3790 p (fun _ : auxDef_1121 ι Unit s => n) (aux_sym_1256.aux_sym_7932 p) l) = auxDef_11057 p (aux_sym_1256.aux_sym_7932 p) n l := by
      intro l
      rcases l with l | (v | q)
      · rw [of_prime_lem_65]
        refine WittVector.ext fun m => ?_
        rw [WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        simp only [aux_sym_3790, WittVector.coeff_mk]
        by_cases hm : m < n
        · rw [dif_pos hm]
          exact aux_eq_lem_16380 _ n hn _ (fun h => by
            have := congrArg (fun v : aux_sym_384 (fun _ : auxDef_1121 ι Unit s => n) => v.1.1) h
            simp [aux_sym_6521, aux_decl_148] at this)
        · rw [dif_neg hm, map_zero]
      · cases v
        change _ = 1 + wittDef_24 p (aux_sym_1256.aux_sym_7932 p) n
        refine WittVector.ext fun m => ?_
        rw [WittVector.map_coeff, WittVector.coeff_add_of_disjoint (h := hd), AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe]
        simp only [aux_sym_3790, wittDef_24, WittVector.coeff_mk]
        rcases Nat.eq_zero_or_pos m with rfl | hm0
        · rw [dif_pos hn, WittVector.one_coeff_zero, dif_neg (by omega), add_zero]
          exact aux_eq_lem_3724 _ n hn
        · rw [h1 m hm0, zero_add]
          by_cases hm : m < n
          · rw [dif_pos hm, dif_pos ⟨hm0, hm⟩]
            exact aux_eq_lem_16380 _ n hn _ (fun h => by
              have := congrArg (fun v : aux_sym_384 (fun _ : auxDef_1121 ι Unit s => n) => v.1.2) h
              simp [aux_decl_148] at this
              omega)
          · rw [dif_neg hm, dif_neg (by omega), map_zero]
      · rw [of_prime_lem_158]
        refine WittVector.ext fun m => ?_
        rw [WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        simp only [aux_sym_3790, WittVector.coeff_mk]
        by_cases hm : m < n
        · rw [dif_pos hm]
          exact aux_eq_lem_16380 _ n hn _ (fun h => by
            have := congrArg (fun v : aux_sym_384 (fun _ : auxDef_1121 ι Unit s => n) => v.1.1) h
            simp [aux_sym_6521, aux_decl_148] at this)
        · rw [dif_neg hm, map_zero]
    have hr : wittMvpolyEvalDef_5 p n (auxDef_2074 (s := s) n k τ E ρ u) (Sum.inl i) =
        eval₂ (WittVector.map C) (aux_sym_3790 p (fun _ : auxDef_1121 ι Unit s => n) (aux_sym_1256.aux_sym_7932 p))
          (aux_decl_569 (s := s) (aux_sym_10288 n k τ) (E i) (ρ i)) := rfl
    have hc : aux_sym_8476 (aux_sym_1256.aux_sym_7932 p) n hn ((wittMvpolyEvalDef_5 p n (auxDef_2074 (s := s) n k τ E ρ u) (Sum.inl i)).coeff j) =
        (WittVector.map (aux_sym_8476 (aux_sym_1256.aux_sym_7932 p) n hn).toRingHom
          (wittMvpolyEvalDef_5 p n (auxDef_2074 (s := s) n k τ E ρ u) (Sum.inl i))).coeff j :=
      (WittVector.map_coeff _ _ _).symm
    rw [hc, hr, eval₂_comp_left, witt_mvpoly_of_alg_hom_lem]
    simp only [Function.comp_def, aux_sym_5060]

end aux_sym_5167.aux_sym_10058.AuxNs5223
