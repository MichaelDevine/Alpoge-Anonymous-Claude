import Proofs.WittVector.WittMvpolySubmodule113
import Proofs.WittVector.WittMvpolySubmoduleEq54
import Proofs.WittVector.WittMvpolyRingHom45
import Proofs.WittVector.WittMvpolySubmodule106

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_5167.E.AuxNs5223 (auxDef_1121 aux_sym_6521 aux_sym_10288 aux_sym_9925 auxDef_11057 aux_sym_8476 wittDef_24 algHomDef_25 aux_decl_148 of_prime_lem_65 eq_of_prime_lem_51 of_prime_lem_158
  witt_eq_of_prime_lem_5
  aux_eq_lem_3724 aux_eq_lem_16380 coeff_eq_zero_of_prime_lem)

namespace AuxNs6774

variable {ι : Type} {s : ℕ}

theorem eval_eq_of_mvpoly_ring_hom_lem_9 {R S : Type} [CommSemiring R] [CommRing S] (f : R →+* S)
    (w : ι → ℕ) (E : ℕ)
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
  rw [monomial_add_single, ← rename_monomial, eval₂_mul, eval₂_rename, eval₂_pow, eval₂_X,
      eval₂_monomial,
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
    have h_step_55675 : ∀ l : ι, WittVector.truncate n
        (WittVector.map (algHomDef_25 (s := s) (φ := Unit) p (aux_sym_1256.aux_sym_7932 p) n k τ).toRingHom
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
    calc WittVector.truncate n (WittVector.map
          (algHomDef_25 (s := s) (φ := Unit) p (aux_sym_1256.aux_sym_7932 p) n k τ).toRingHom
          (wittMvpolyEvalDef_5 p n ρ i))
        = eval₂ ((WittVector.truncate n).comp (WittVector.map C))
            (fun l => WittVector.truncate n
                (auxDef_11057 (s := s) (φ := Unit) p (aux_sym_1256.aux_sym_7932 p) n (Sum.inl l)) *
              WittVector.truncate n (aux_sym_9925 (s := s) (φ := Unit) p (aux_sym_1256.aux_sym_7932 p) n (aux_sym_10288 n k τ l)))
                  (ρ i) := by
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
  · have h1 : ∀ m, 0 < m → (1 : WittVector p (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : auxDef_1121 ι Unit s => n))).coeff
        m = 0 := by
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
        rw [WittVector.map_coeff, WittVector.coeff_add_of_disjoint (h := hd),
            AlgHom.toRingHom_eq_coe,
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
    have hc : aux_sym_8476 (aux_sym_1256.aux_sym_7932 p) n hn
        ((wittMvpolyEvalDef_5 p n (auxDef_2074 (s := s) n k τ E ρ u) (Sum.inl i)).coeff j) =
        (WittVector.map (aux_sym_8476 (aux_sym_1256.aux_sym_7932 p) n hn).toRingHom
          (wittMvpolyEvalDef_5 p n (auxDef_2074 (s := s) n k τ E ρ u) (Sum.inl i))).coeff j :=
      (WittVector.map_coeff _ _ _).symm
    rw [hc, hr, eval₂_comp_left, witt_mvpoly_of_alg_hom_lem]
    simp only [Function.comp_def, aux_sym_5060]

end aux_sym_5167.aux_sym_10058.AuxNs5223

end

end

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_5167.E.AuxNs5223.AuxNs6853

namespace AuxNs6797

theorem witt_ring_hom_of_prime_lem_2 {ι : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (n k : ℕ) (τ : ι → ℝ) (m : ℕ)
    (c : WittVector p (aux_sym_1256.aux_sym_7932 p)) :
    aux_sym_6310.aux_sym_3264 (aux_sym_3532 (ι := ι) (φ := Unit) (s := s) p (aux_sym_1256.aux_sym_7932 p) n k τ) 0 m
      (WittVector.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p)
          (fun _ : aux_sym_5167.E.AuxNs5223.auxDef_1121 ι Unit s => n)) c) := by
  have hk : ∀ x : aux_sym_1256.aux_sym_7932 p, algebraMap (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p)
      (fun _ : aux_sym_5167.E.AuxNs5223.auxDef_1121 ι Unit s => n)) x ∈
      (aux_sym_3532 (ι := ι) (φ := Unit) (s := s) p (aux_sym_1256.aux_sym_7932 p) n k τ).F 0 := by
    intro x
    change _ ∈ weightedHomogeneousSubmodule _ _ _
    rw [mem_weightedHomogeneousSubmodule, MvPolynomial.algebraMap_eq]
    exact isWeightedHomogeneous_C _ _
  exact aux_sym_6310.aux_sym_3264.aux_sym_2745 hk c

end AuxNs6797

open AuxNs6797 in
theorem aux_lem_17234 : AuxNs6797 := by
  intro ι κ _ _ n s k τ u p _ ρ E hE i j _
  apply aux_mem_lem_454
  have key : aux_sym_6310.aux_sym_3264 (aux_sym_3532 (ι := ι) (φ := Unit) (s := s) p (aux_sym_1256.aux_sym_7932 p) n k τ) (E i : ℤ) j
      (wittMvpolyEvalDef_5 p n (auxDef_2074 (s := s) n k τ E ρ u) (Sum.inl i)) := by
    simp only [wittMvpolyEvalDef_5, auxDef_2074, aux_decl_569]
    rw [← coe_eval₂Hom, map_sum]
    refine aux_sym_6310.aux_sym_3264.aux_sym_39 fun a ha => ?_
    rw [coe_eval₂Hom, eval₂_monomial, Finsupp.prod]
    refine ((witt_ring_hom_of_prime_lem_2 p n k τ j _).mul (prod_of_witt_lem_2 _ _ _ (fun v => (aux_sym_5167.E.AuxNs5223.aux_sym_6459 n k τ v : ℤ))
      fun v _ => aux_lem_10328 p _ n k τ v j)).aux_lem_439 ?_
    rw [zero_add, finsupp_sum_eq_lem_9, finsupp_eq_lem_48 (φ := Unit) (s := s) n k τ _ a
        (hE i a ha)]
  have h := key j le_rfl
  rw [Nat.cast_mul, Nat.cast_pow]
  exact h

end aux_sym_5167.aux_sym_10058.AuxNs5223

end

end

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_10514 aux_sym_10514.AuxNs4199 aux_sym_5167.E.AuxNs5223.WittMvpolyNs5
open aux_sym_5167.E.AuxNs5223 (auxDef_1121 aux_sym_6521 aux_sym_6686 aux_sym_10288 aux_sym_1369 aux_sym_2376 auxDef_260 algHomDef_25 submoduleDef_14 submoduleDef_113 aux_sym_8476 AuxNs5244 mvpolyPrimeDef_26 primeCoeffDef_2 wittPrimeFinsetDef_5 auxDef_6463
  aux_sym_9925 auxDef_11057)

theorem aux_lem_13029 : auxDef_8648 := by
  classical
  intro hH hΦ hB _ hP hR ι κ _ _ n s k hn aux_sym_10046 τ u p _ ρ E hτ hρ
  rintro _ ⟨B, aux_sym_6184, rfl⟩ A hA
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have law := hH ι Unit (m + 1) s k hn τ p (aux_sym_1256.aux_sym_7932 p)
  have h_step_40700 := fun l => aux_sym_5167.E.AuxNs5223.AuxNs1286.aux_sym_420 (m + 1) k τ l (hτ l).2
  have hw : ∀ i, ∀ a ∈ (ρ i).support, Finsupp.weight (aux_sym_10288 (m + 1) k τ) a ≤ E i :=
      fun i => (hρ i).2.1
  obtain ⟨dA, h_step_17490⟩ := (hΦ ι Unit (m + 1) s k hn τ p (aux_sym_1256.aux_sym_7932 p) A).2.2.1 k
      (((m + 1 + 1) * k ^ 2 : ℕ) * k) hA
    (aux_sym_6919.2 fun a ha => (aux_lem_31732 (ω' := fun _ => (((m + 1 + 1) * k ^ 2 : ℕ) : ℝ))
      (fun l => Nat.cast_le.2 (h_step_40700 l)) a).trans (by
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (aux_sym_6919.1 hA a ha)
            (Nat.cast_nonneg _))
        simp only [aux_sym_377, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Pi.one_apply,
            nsmul_eq_mul]
        exact Finset.sum_congr rfl fun v _ => by ring))
  have fac := aux_lem_6728 (r := wittMvpolyEvalDef_5 p (m + 1) (auxDef_2074 (s := s) (m + 1) k τ E ρ u))
      (c := k * ((m + 1 + 1) * k ^ 2))
    (fun i => (hρ i).2.2.trans (le_of_eq (by ring)))
    (fun i => hB ι Unit (m + 1) s k τ p (aux_sym_1256.aux_sym_7932 p) (E i)) (hR ι κ (m + 1) s k τ u p ρ E hw)
  have phi := hP ι κ (m + 1) s k hn τ u p ρ E hw
  have aux_sym_7415 : k * ((m + 1 + 1) * k ^ 2) * (2 * k) + (m + 1 + 1) * k ^ 2 * k + 3 * ((m + 1) * k) ≤
      auxDef_6463 (m + 1) k := by
    have aux_sym_9569 : ∀ a ≤ 5, (m + 2) * k ^ a ≤ (m + 2) * k ^ 5 := fun a ha =>
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk ha)
    have h2 := aux_sym_9569 4 (by norm_num)
    have h3 := aux_sym_9569 3 (by norm_num)
    have h4 := aux_sym_9569 1 (by norm_num)
    rw [auxDef_6463, aux_sym_6686]
    nlinarith
  have aux_sym_7269 : 2 * k ≤ aux_sym_1369 k := by
    have := Nat.le_self_pow (show 8 ≠ 0 by norm_num) k
    rw [aux_sym_1369]
    omega
  generalize algHomDef_25 (s := s) (φ := Unit) p (aux_sym_1256.aux_sym_7932 p) (m + 1) k τ = Φ at dA h_step_17490 phi ⊢
  generalize hz : (Sum.elim (fun i => aux_sym_9925 (ι := ι) (φ := Unit) (s := s) p (aux_sym_1256.aux_sym_7932 p)
      (m + 1) (E i))
    fun i => WittVector.map (aux_sym_8476 (aux_sym_1256.aux_sym_7932 p) (m + 1) m.succ_pos).toRingHom
      (wittMvpolyEvalDef_5 p (m + 1) (auxDef_2074 (s := s) (m + 1) k τ E ρ u) (.inl i))) = z at fac
  have e : Φ (ev (aux_sym_1256.aux_sym_7932 p) _ (wittMvpolyEvalDef_5 p (m + 1) ρ) B) =
      ev (aux_sym_1256.aux_sym_7932 p) (fun _ : κ ⊕ κ => m + 1) z
      (ev (aux_sym_1256.aux_sym_7932 p) _ (fun i => aux_sym_3790 p (fun _ : κ ⊕ κ => m + 1) (aux_sym_1256.aux_sym_7932 p) (.inl i) *
        aux_sym_3790 p (fun _ : κ ⊕ κ => m + 1) (aux_sym_1256.aux_sym_7932 p) (.inr i)) B) := by
    rw [aux_eq_lem_16167, aux_eq_lem_16167]
    refine DFunLike.congr_fun (aux_eq_lem_8218 fun i => ?_) B
    have t := fun y => witt_lem_63 (K := aux_sym_1256.aux_sym_7932 p) (dep := fun _ : κ ⊕ κ => m + 1) z y
    have t1 := aux_sym_6310.witt_coeff_iff_lem_4.2 fun j hj => (phi i j (Nat.lt_succ_of_le hj)).1
    have t2 : WittVector.truncate (m + 1) (z (.inr i)) = WittVector.truncate (m + 1)
        (eval₂ (WittVector.map C) (auxDef_11057 p (aux_sym_1256.aux_sym_7932 p) (m + 1))
          (aux_decl_569 (s := s) (aux_sym_10288 (m + 1) k τ) (E i) (ρ i))) :=
      aux_sym_6310.witt_coeff_iff_lem_4.2 fun j hj => by rw [← hz]; exact (phi i j (Nat.lt_succ_of_le hj)).2
    refine t1.trans ?_
    simp only [aux_sym_3628.map] at t ⊢
    rw [map_mul, map_mul, map_mul, t, t, t2, ← hz]
    rfl
  obtain ⟨Z, aux_sym_5944⟩ : ∃ Z : Submodule (aux_sym_1256.aux_sym_7932 p)
      (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : auxDef_1121 ι Unit s => m + 1), ∀ X, X ∈ Z ↔
      X * Φ A ∈ submoduleDef_45 p _ _ (aux_sym_2376 (m + 1) k τ) (auxDef_6463 (m + 1) k) ∧
          auxDef_260 p _ (m + 1) k hn τ (auxDef_6463 (m + 1) k) (X * Φ A) ∈
        aux_sym_8787 p _ (m + 1) (aux_sym_1369 k) (wittMvpolyEvalDef_5 p (m + 1) (auxDef_2074 (s := s) (m + 1) k τ E ρ u)) *
          submoduleDef_45 p _ _ 1 (2 * (auxDef_6463 (m + 1) k : ℝ)) :=
    ⟨(submoduleDef_45 p _ _ (aux_sym_2376 (m + 1) k τ) (auxDef_6463 (m + 1) k) ⊓
      (aux_sym_8787 p _ (m + 1) (aux_sym_1369 k) (wittMvpolyEvalDef_5 p (m + 1) (auxDef_2074 (s := s) (m + 1) k τ E ρ u)) *
        submoduleDef_45 p _ _ 1 (2 * (auxDef_6463 (m + 1) k : ℝ))).comap ({
          toFun := auxDef_260 p _ (m + 1) k hn τ (auxDef_6463 (m + 1) k)
          map_add' := fun F G => (law _ 0 F G).2.2.1
          map_smul' := fun c F => (law _ 0 F F).2.2.2.1 c } : _ →ₗ[aux_sym_1256.aux_sym_7932 p] _)).comap
      (LinearMap.mulRight _ (Φ A)), fun _ => Iff.rfl⟩
  rw [AlgHom.toLinearMap_apply, map_mul, ← aux_sym_5944, e]
  refine AuxNs4199.aux_mem_lem_23 _ fun a ha => ?_
  have lo := aux_iff_lem_1923.1 (aux_mem_lem_764 aux_sym_6184).1 a ha
  have hi := aux_sym_6919.1 (aux_mem_lem_764 aux_sym_6184).2 a ha
  obtain ⟨N, β, a', e1, e2, aux_sym_7858, aux_sym_755, aux_sym_6595, aux_sym_8197⟩ := fac a
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have aux_sym_5270 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have n1 : (N : ℝ) / (p : ℝ) ^ m ≤ (k * ((m + 1 + 1) * k ^ 2) : ℕ) * ((2 : ℕ) * (k : ℝ)) :=
    ((div_le_iff₀ hp).2 aux_sym_755).trans (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _))
  have n0 : 0 ≤ (N : ℝ) / (p : ℝ) ^ m := by positivity
  have aux_sym_6544 := mul_le_mul_of_nonneg_left hi m0
  have aux_sym_9102 := (Nat.cast_le (α := ℝ)).2 aux_sym_7415
  have aux_sym_1323 : (0 : ℝ) ≤ (m + 1 + 1) * k ^ 2 * k := by positivity
  have aux_sym_1492 : (0 : ℝ) ≤ m * k := by positivity
  push_cast at n1 aux_sym_6544 aux_sym_9102 dA h_step_17490 hi
  obtain ⟨N', hN'⟩ : ∃ N', p ^ m * auxDef_6463 (m + 1) k = N + N' := Nat.exists_eq_add_of_le (by
    have : (N : ℝ) ≤ auxDef_6463 (m + 1) k * (p : ℝ) ^ m := (div_le_iff₀ hp).1 (by linarith)
    rw [mul_comm]
    exact_mod_cast this)
  have aux_sym_1186 : (N' : ℝ) / (p : ℝ) ^ m = auxDef_6463 (m + 1) k - N / (p : ℝ) ^ m := by
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hp.ne', add_comm, mul_comm]
    exact_mod_cast hN'.symm
  have aux_sym_3055 := aux_mem_lem_337 e2
  have aux_sym_2416 : β * Φ A ∈ submoduleDef_45 p _ _ (aux_sym_2376 (m + 1) k τ) (N' / (p : ℝ) ^ m) :=
      aux_le_lem_3160 (by linarith) (aux_sym_3570 aux_sym_6595 dA)
  rw [aux_sym_5944, e1, mul_assoc]
  refine ⟨aux_le_lem_3160 (by linarith) (aux_sym_3570 (aux_iff_lem_748.1 aux_sym_3055) aux_sym_2416), ?_⟩
  rw [auxDef_260, Nat.add_sub_cancel, hN', (law N N' _ _).1 aux_sym_3055 (aux_iff_lem_748.2 aux_sym_2416),
      (law N 0 0 _).2.2.2.2.2.2.2.2 e2]
  refine Submodule.mul_mem_mul ⟨monomial a' 1,
      ⟨aux_iff_lem_1923.2 fun x hx => ?_, aux_sym_6919.2 fun x hx => ?_⟩, rfl⟩
    (aux_le_lem_3160 ?_ ((law N' 0 _ 0).2.2.2.2.2.1 _ (aux_sym_3570 aux_sym_8197 h_step_17490)))
  · rwa [Finset.mem_singleton.1 (support_monomial_subset hx), aux_sym_7858]
  · rw [Finset.mem_singleton.1 (support_monomial_subset hx), aux_sym_7858]
    refine ((aux_lem_31732 (fun l => ?_) a).trans hi).trans (by exact_mod_cast aux_sym_7269)
    unfold aux_sym_5845
    split_ifs <;> simp
  · rw [Nat.add_sub_cancel]
    linarith

end aux_sym_5167.aux_sym_10058.AuxNs5223

end

end
