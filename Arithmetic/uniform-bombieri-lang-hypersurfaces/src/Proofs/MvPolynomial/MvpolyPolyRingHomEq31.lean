module
public import Proofs.MvPolynomial.MvpolyPolyAlgHomMem3
public import Proofs.MvPolynomial.MvpolyPolyMatrixEq52
public import Proofs.MvPolynomial.MvpolyPolyMatrixEq53
public import Proofs.MvPolynomial.MvpolyPrimeFinsetMem3
public import Proofs.Polynomial.PolyPowerSeriesSubmodule2
public import Proofs.MvPolynomial.MvpolySubringComplex

@[expose] public section
namespace AuxNs3019

open UpperHalfPlane MvPolynomial

private theorem mvpoly_poly_eq_lem_16 {ι : Type*} (a : MvPolynomial ι ℂ) :
    (MvPolynomial.optionEquivLeft ℂ ι).symm (Polynomial.C a) = MvPolynomial.rename some a := by
  induction a using MvPolynomial.induction_on with
  | C x => simp [MvPolynomial.optionEquivLeft_symm_C_C]
  | add a b ha hb => rw [Polynomial.C_add, map_add, map_add, ha, hb]
  | mul_X a i ha =>
    rw [Polynomial.C_mul, map_mul, map_mul, ha, MvPolynomial.optionEquivLeft_symm_C_X,
      MvPolynomial.rename_X]

private theorem mvpoly_complex_mem_of_poly_lem {ι κ : Type*} (Q : Polynomial (MvPolynomial κ ℤ))
    (φ : MvPolynomial κ ℤ →+* MvPolynomial ι ℂ) :
    (MvPolynomial.optionEquivLeft ℂ ι).symm (Q.map φ) =
      ∑ n ∈ Q.support, MvPolynomial.rename some (φ (Q.coeff n)) * MvPolynomial.X none ^ n := by
  conv_lhs => rw [Q.as_sum_support_C_mul_X_pow]
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, map_sum, map_mul, map_pow, mvpoly_poly_eq_lem_16,
    MvPolynomial.optionEquivLeft_symm_X]


theorem mvpoly_complex_mem_of_ring_hom_lem {ι : Type*} (p l : ℕ) [Fact p.Prime] (hl : l.Prime)
    {σ : ℂ ≃+* ℂ} (hσ : σ (zmodComplexDef_20 p) = zmodComplexDef_20 p ^ l) (s : Finset ι) {A : ℕ}
    {F H : ι → ℍ → ℂ} {c : ι → ℕ → ℂ} (hc : ∀ i ∈ s, ∀ n, c i n ∈ aux_sym_540 p)
    (hF : ∀ i ∈ s, AuxNs6266 p (l * A) (F i) (c i))
    (hH : ∀ i ∈ s, AuxNs6266 p (l * A) (H i) fun n => σ (c i n)) :
    AuxNs826 p (subringComplexDef_7 (aux_sym_540 p) l) fun τ =>
      ∏ j : Fin l, (MvPolynomial.X none - ∑ i ∈ s, MvPolynomial.X (some i) *
          MvPolynomial.C (F i (ofComplex (((τ : ℂ) + p * (j : ℕ)) / l)))) -
        (MvPolynomial.X none ^ l -
          ∑ i ∈ s, MvPolynomial.X (some i) ^ l * MvPolynomial.C (H i τ)) := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have h_step_17229 : 0 < l := hl.pos
  have hR : ∀ x ∈ aux_sym_540 p, ∀ y ∈ (aux_sym_540 p).toAddSubgroup,
      x * y ∈ (aux_sym_540 p).toAddSubgroup := fun x hx y hy => (aux_sym_540 p).mul_mem hx hy
  have hM : ∀ x ∈ aux_sym_540 p, ∀ y ∈ subringComplexDef_7 (aux_sym_540 p) l,
      x * y ∈ subringComplexDef_7 (aux_sym_540 p) l := fun x hx y hy => mem_of_complex_lem_174 hx hy
  obtain ⟨Q, hQ⟩ := mvpoly_poly_exists_of_prime_lem l hl
  obtain ⟨Φ, hΦ⟩ := mvpoly_sum_mem_of_prime_lem l hl s
  obtain ⟨g, hg⟩ : ∃ g : ι → ℕ → ℍ → ℂ,
      ∀ i r, g i r = if i ∈ s then complexSumDef_52 p A l r (c i) else 0 := ⟨_, fun _ _ => rfl⟩
  have hgs : ∀ i ∈ s, ∀ r, g i r = complexSumDef_52 p A l r (c i) := fun i hi r => by simp [hg, hi]
  have hgx : ∀ i r, AuxNs3300 p (aux_sym_540 p).toAddSubgroup (g i r) := by
    intro i r
    by_cases hi : i ∈ s
    · rw [hgs i hi]
      exact ⟨A, fun n => c i (l * n + r), fun n => hc i hi _,
        of_complex_lem_939 hp h_step_17229 (hF i hi) r⟩
    · simp only [hg, hi, ↓reduceIte]
      exact AuxNs3300.const (zero_mem _)
  obtain ⟨G, hG⟩ : ∃ G : ℍ → Fin l → MvPolynomial ι ℂ,
      ∀ τ r, G τ r = ∑ i ∈ s, MvPolynomial.X i * MvPolynomial.C (g i r τ) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℍ → Fin l → MvPolynomial ι ℂ, ∀ τ r, Ψ τ r =
      MvPolynomial.eval₂ (Int.castRingHom _)
        (fun i => MvPolynomial.X i * MvPolynomial.C (g i r τ)) Φ :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ι → ℍ → ℂ, ∀ i τ, E i τ =
      ∑ r : Fin l, Function.Periodic.qParam p τ ^ (r : ℕ) *
        (g i r τ ^ l - complexSumDef_52 p A l r (fun n => σ (c i n)) (aux_sym_10341 l none τ)) :=
    ⟨_, fun _ _ => rfl⟩
  have h_step_48548 : ∀ r, AuxNs826 p (aux_sym_540 p).toAddSubgroup fun τ => G τ r := by
    intro r
    simp only [hG]
    exact AuxNs826.aux_sym_39 s fun i _ =>
      AuxNs826.mul hp hR (mvpoly_lem_126 i) (mvpoly_complex_lem_10 (hgx i r))
  have h_step_14307 : AuxNs826 p (aux_sym_540 p).toAddSubgroup fun τ =>
      (MvPolynomial.C (Function.Periodic.qParam p τ) : MvPolynomial ι ℂ) :=
    mvpoly_complex_lem_10 (of_subring_complex_lem_7 _)
  have aux_sym_6200 : AuxNs826 p (aux_sym_540 p).toAddSubgroup fun τ =>
      ∑ n ∈ Q.support, MvPolynomial.rename some (MvPolynomial.eval₂ (Int.castRingHom _)
        (fun k => Option.elim k (MvPolynomial.C (Function.Periodic.qParam p τ)) (G τ))
        (Q.coeff n)) *
        MvPolynomial.X none ^ n := by
    refine AuxNs826.aux_sym_39 _ fun n _ => AuxNs826.mul hp hR ?_
      (AuxNs826.pow hp (mvpoly_lem_126 none) n)
    refine AuxNs826.rename (Option.some_injective _) (AuxNs826.eval₂ hp (Q.coeff n)
      (h := fun k τ => Option.elim k (MvPolynomial.C (Function.Periodic.qParam p τ)) (G τ)) ?_)
    rintro (_ | r)
    · exact h_step_14307
    · exact h_step_48548 r
  have aux_sym_4620 : AuxNs826 p (aux_sym_540 p).toAddSubgroup fun τ =>
      MvPolynomial.rename some (∑ r : Fin l,
        MvPolynomial.C (Function.Periodic.qParam p τ) ^ (r : ℕ) * Ψ τ r) := by
    refine AuxNs826.rename (Option.some_injective _) (AuxNs826.aux_sym_39 _ fun r _ =>
      AuxNs826.mul hp hR (AuxNs826.pow hp h_step_14307 r) ?_)
    simp only [hΨ]
    exact AuxNs826.eval₂ hp Φ fun i =>
      AuxNs826.mul hp hR (mvpoly_lem_126 i) (mvpoly_complex_lem_10 (hgx i r))
  have h_step_9502 : ∀ i ∈ s, AuxNs3300 p (subringComplexDef_7 (aux_sym_540 p) l) (E i) := by
    intro i hi
    have : E i = fun τ => E i τ := rfl
    rw [this]
    simp only [hE]
    refine AuxNs3300.aux_sym_39 _ fun r _ => AuxNs3300.mul hp (I := (aux_sym_540 p).toAddSubgroup)
      (fun x hx y hy => mem_of_complex_lem_174 hx hy)
      (AuxNs3300.pow hp (of_subring_complex_lem_7 _) r) ?_
    rw [hgs i hi]
    exact AuxNs3300.of_ring_hom_prime_lem_4 p l hl hσ (fun n => hc i hi (l * n + r))
      (of_complex_lem_939 hp h_step_17229 (hF i hi) r) (of_complex_lem_939 hp h_step_17229 (hH i hi) r)
  have hfin := (((AuxNs826.mvpoly_complex_lem_13 l (aux_sym_6200.aux_sym_60 aux_sym_4620)).aux_sym_60 (AuxNs826.aux_sym_39 s fun i hi =>
    AuxNs826.mul hp hM (AuxNs826.pow hp (mvpoly_lem_126 (some i)) l)
      (mvpoly_complex_lem_10 (h_step_9502 i hi)))))
  convert hfin using 1
  funext τ
  have aux_sym_8200 := mvpoly_complex_mem_of_finset_lem_5 hp h_step_17229 s hF τ
  have h_step_9901 : (fun r : Fin l => ∑ i ∈ s, MvPolynomial.X i *
      MvPolynomial.C (complexSumDef_52 p A l r (c i) τ)) = G τ := by
    funext r
    rw [hG]
    exact Finset.sum_congr rfl fun i hi => by rw [hgs i hi]
  rw [h_step_9901, mvpoly_poly_lem_61 hQ] at aux_sym_8200
  have aux_sym_5406 : ∀ r : Fin l, G τ r ^ l =
      ∑ i ∈ s, MvPolynomial.X i ^ l * MvPolynomial.C (g i r τ ^ l) + l * Ψ τ r := by
    intro r
    have := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom (MvPolynomial ι ℂ))
      fun i => MvPolynomial.X i * MvPolynomial.C (g i r τ)) hΦ
    simpa [hG, hΨ, map_sum, mul_pow] using this
  have hk : ((aux_sym_10341 l none τ : ℍ) : ℂ) = l * τ := by
    have aux_sym_6739 : 0 < ((l : ℂ) * τ).im := by
      simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr h_step_17229 : (0 : ℝ) < l) τ.im_pos
    simp only [aux_sym_10341]
    rw [ofComplex_apply_of_im_pos aux_sym_6739]
  have h_step_4272 : ∀ i ∈ s, H i τ = ∑ r : Fin l, Function.Periodic.qParam p τ ^ (r : ℕ) *
      complexSumDef_52 p A l r (fun n => σ (c i n)) (aux_sym_10341 l none τ) := by
    intro i hi
    have h1 := (hH i hi).complex_exp_eq_lem_4 hp h_step_17229 (aux_sym_10341 l none τ) 0
    have h2 : ofComplex ((((aux_sym_10341 l none τ : ℍ) : ℂ) + p * ((0 : ℕ) : ℂ)) / l) = τ := by
      simp [hk, h_step_17229.ne', ofComplex_apply]
    have h3 : Function.Periodic.qParam ((l : ℝ) * p) (aux_sym_10341 l none τ) =
        Function.Periodic.qParam p τ := by
      simp only [Function.Periodic.qParam, hk]
      congr 1
      push_cast
      have hl' : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h_step_17229.ne'
      have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
      rw [div_eq_div_iff (mul_ne_zero hl' hp') hp']
      ring
    rw [h2] at h1
    rw [h1]
    simp [h3]
  have h_step_24262 : ∀ i ∈ s, E i τ = ∑ r : Fin l, Function.Periodic.qParam p τ ^ (r : ℕ) * g i r τ ^ l -
      H i τ := by
    intro i hi
    rw [hE, h_step_4272 i hi, ← Finset.sum_sub_distrib]
    simp only [mul_sub]
  have hsum : MvPolynomial.rename some (∑ r : Fin l,
      MvPolynomial.C (Function.Periodic.qParam p τ) ^ (r : ℕ) * G τ r ^ l) =
      ∑ i ∈ s, MvPolynomial.X (some i) ^ l * MvPolynomial.C (∑ r : Fin l,
        Function.Periodic.qParam p τ ^ (r : ℕ) * g i r τ ^ l) +
      (l : MvPolynomial (Option ι) ℂ) * MvPolynomial.rename some (∑ r : Fin l,
        MvPolynomial.C (Function.Periodic.qParam p τ) ^ (r : ℕ) * Ψ τ r) := by
    simp only [aux_sym_5406, mul_add, Finset.sum_add_distrib, map_add, Finset.mul_sum, map_sum, map_mul,
      map_pow, map_natCast, MvPolynomial.rename_X, MvPolynomial.rename_C]
    rw [Finset.sum_comm]
    refine congrArg₂ (· + ·) ?_ ?_
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by ring
    · exact Finset.sum_congr rfl fun r _ => by ring
  rw [aux_sym_8200, map_add, map_sub, map_mul, map_pow, map_natCast, MvPolynomial.optionEquivLeft_symm_X,
    mvpoly_poly_eq_lem_16, hsum, mvpoly_complex_mem_of_poly_lem, MvPolynomial.coe_eval₂Hom]
  have h_step_38999 : ∑ i ∈ s, MvPolynomial.X (some i) ^ l * MvPolynomial.C (E i τ) =
      ∑ i ∈ s, MvPolynomial.X (some i) ^ l * MvPolynomial.C (∑ r : Fin l,
        Function.Periodic.qParam p τ ^ (r : ℕ) * g i r τ ^ l) -
      ∑ i ∈ s, MvPolynomial.X (some i) ^ l * MvPolynomial.C (H i τ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i hi => by rw [h_step_24262 i hi, map_sub, mul_sub]
  rw [h_step_38999]
  ring

end AuxNs3019
